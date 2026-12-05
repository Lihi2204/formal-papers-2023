module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.DTMC
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Spectral, Padded-Submatrix, and BSCC Measure-Theoretic Tools

This module collects the reusable matrix-spectral and path-measure tools needed to reduce
`PCTL*(◇,□)` model checking on a finite DTMC to an invertible integer linear system on the
separated Vardi–Wolper product:

* `padSubmatrix` and `det_padSubmatrix`: zero-reindexing determinant reduction for submatrices.
* `perronRoot_transpose`, `perronRoot_le_one_of_pow_colSum_le`,
  `perronRoot_eq_one_iff_det_one_sub_eq_zero`, and `perronRoot_lt_one_of_substochastic_strict`.
* `mulVec_eq_zero_of_no_singular_scc`: uniqueness of the zero fixed point when every SCC is
  non-singular (`det(I - P_C) ≠ 0`).
* `measure_le_smul_of_cylinder_le`: finite measure comparison from cylinder bounds via Cantor-space
  outer regularity (`PiNat.metricSpace`).
* `prob_shiftInvariant_eq_zero_or_one_of_inBSCC`: 0–1 law for measurable shift-invariant events on
  any finite BSCC of a DTMC.
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset
open scoped ENNReal NNReal Matrix

/-! ### Padded Submatrix Determinant -/

/-- Pad a submatrix restricted to `P` with `1`s on the diagonal outside `P` and `0`s elsewhere,
preserving the determinant without reindexing. -/
@[expose] def padSubmatrix {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (P : ι → Prop) [DecidablePred P] (A : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => if P i then (if P j then A i j else 0) else (if i = j then 1 else 0)

theorem padSubmatrix_apply {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (P : ι → Prop) [DecidablePred P] (A : Matrix ι ι R) (i j : ι) :
    padSubmatrix P A i j =
      if P i then (if P j then A i j else 0) else (if i = j then 1 else 0) := rfl

/-- The determinant of `padSubmatrix P A` equals the determinant of the principal submatrix of `A`
indexed by `{i // P i}`. -/
theorem det_padSubmatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : ι → Prop) [DecidablePred P] (A : Matrix ι ι R) :
    (padSubmatrix P A).det = (A.submatrix (Subtype.val : {i // P i} → ι) Subtype.val).det := by
  let e : {i // P i} ⊕ {i // ¬ P i} ≃ ι := Equiv.sumCompl P
  have hblk : (padSubmatrix P A).submatrix e e =
      Matrix.fromBlocks (A.submatrix (Subtype.val : {i // P i} → ι) Subtype.val) 0 0 1 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [padSubmatrix, e, i.2, j.2]
      | inr j =>
        simp [padSubmatrix, e, i.2, j.2]
    | inr i =>
      cases y with
      | inl j =>
        have hne : (i : ι) ≠ (j : ι) := fun h => i.2 (h ▸ j.2)
        simp [padSubmatrix, e, i.2, hne]
      | inr j =>
        by_cases hij : (i : ι) = (j : ι)
        · simp [padSubmatrix, e, j.2, Matrix.one_apply, Subtype.ext_iff, hij]
        · simp [padSubmatrix, e, i.2, Subtype.ext_iff, hij]
  rw [← Matrix.det_submatrix_equiv_self e (padSubmatrix P A), hblk,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-! ### Perron–Frobenius Spectral Lemmas -/

/-- An irreducible real matrix has a strictly positive right Perron eigenvector for `A.perronRoot`.
-/
theorem exists_pos_perron_eigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ A *ᵥ w = A.perronRoot • w := by
  classical
  obtain ⟨r, hr_pos, w, hw_pos, hAw⟩ := hA.exists_mulVec_eq_smul
  have hr : A.perronRoot = r := Matrix.perronRoot_eq_of_isIrreducible_mulVec hA hr_pos.le hw_pos hAw
  exact ⟨w, hw_pos, hr.symm ▸ hAw⟩

/-- The Perron root of an irreducible real matrix is invariant under transposition. -/
theorem perronRoot_transpose {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    Aᵀ.perronRoot = A.perronRoot := by
  obtain ⟨w, hw_pos, hAw⟩ := exists_pos_perron_eigenvector hA
  obtain ⟨y, hy_pos, hAy⟩ := exists_pos_perron_eigenvector hA.transpose
  have hdot : Aᵀ.perronRoot * (∑ i : ι, y i * w i) = A.perronRoot * (∑ i : ι, y i * w i) := by
    calc Aᵀ.perronRoot * (∑ i : ι, y i * w i)
        = ∑ i : ι, (Aᵀ *ᵥ y) i * w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := congrFun hAy i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          rw [hi]; ring
      _ = ∑ j : ι, y j * (A *ᵥ w) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = A.perronRoot * (∑ j : ι, y j * w j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := congrFun hAw j
          simp only [Pi.smul_apply, smul_eq_mul] at hj
          rw [hj]; ring
  have hsum_pos : 0 < ∑ i : ι, y i * w i := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hy_pos i).le (hw_pos i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hy_pos i₀) (hw_pos i₀)⟩
  exact mul_right_cancel₀ hsum_pos.ne' hdot

/-- If `A` is irreducible and all column sums of all positive powers `A ^ r` are uniformly bounded
by a constant `C`, then `A.perronRoot ≤ 1`. -/
theorem perronRoot_le_one_of_pow_colSum_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {C : ℝ}
    (hcol : ∀ r ≥ 1, ∀ j : ι, ∑ i : ι, (A ^ r) i j ≤ C) :
    A.perronRoot ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set M : ℝ := max C 0 + 1
  have hpow_lt : ∀ r ≥ 1, A.perronRoot ^ r < M := by
    intro r hr
    have hrow : ∀ j : ι, ∑ i : ι, (Aᵀ ^ r) j i < M := by
      intro j
      have htr : (Aᵀ ^ r) = (A ^ r)ᵀ := (Matrix.transpose_pow A r).symm
      rw [htr]
      have hle : ∑ i : ι, (A ^ r) i j ≤ C := hcol r hr j
      have hCM : C < M := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
      exact lt_of_le_of_lt hle hCM
    have hlt := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := Aᵀ) (fun i j => hA.1 j i)
      (by omega : 0 < r) hrow
    rwa [perronRoot_transpose hA] at hlt
  have htend : Filter.Tendsto (fun r : ℕ => A.perronRoot ^ r) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt
  obtain ⟨r, hr⟩ := (Filter.tendsto_atTop.mp htend M).exists_forall_of_atTop
  have hge := hr (max r 1) (le_max_left r 1)
  have hlt := hpow_lt (max r 1) (le_max_right r 1)
  linarith

/-- For an irreducible nonnegative matrix `B` with `B.perronRoot ≤ 1`,
`B.perronRoot = 1` holds if and only if `det (1 - B) = 0`. -/
theorem perronRoot_eq_one_iff_det_one_sub_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {B : Matrix ι ι ℝ} (hB : B.IsIrreducible) (hle : B.perronRoot ≤ 1) :
    B.perronRoot = 1 ↔ (1 - B).det = 0 := by
  have hnonneg : ∀ i j, 0 ≤ B i j := hB.1
  constructor
  · intro h1
    obtain ⟨w, hw_pos, hBw⟩ := exists_pos_perron_eigenvector hB
    rw [h1, one_smul] at hBw
    have hw_ne : w ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have := hw_pos i₀
      rw [h0, Pi.zero_apply] at this
      exact lt_irrefl 0 this
    have hker : (1 - B) *ᵥ w = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBw, sub_self]
    by_contra hdet
    have hzero : (1 - B).det • w = 0 := by
      have h1' : (1 - B).adjugate *ᵥ ((1 - B) *ᵥ w) = (1 - B).det • w := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hker, Matrix.mulVec_zero] at h1'
      exact h1'.symm
    rcases smul_eq_zero.mp hzero with hd | hw0
    · exact hdet hd
    · exact hw_ne hw0
  · intro hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hBv : B *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
      exact hv_ker.symm
    obtain ⟨y, hy_pos, hBy⟩ := exists_pos_perron_eigenvector hB.transpose
    rw [perronRoot_transpose hB] at hBy
    let a : ι → ℝ := fun i => |v i|
    have ha_le : ∀ i : ι, a i ≤ (B *ᵥ a) i := by
      intro i
      have hvi : v i = ∑ j : ι, B i j * v j := by
        simpa [Matrix.mulVec, dotProduct] using (congrFun hBv i).symm
      calc a i = |∑ j : ι, B i j * v j| := by simp only [a, hvi]
        _ ≤ ∑ j : ι, |B i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : ι, B i j * a j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hnonneg i j)]
    have hdot_le : ∑ i : ι, y i * a i ≤ B.perronRoot * ∑ i : ι, y i * a i := by
      calc ∑ i : ι, y i * a i
          ≤ ∑ i : ι, y i * (B *ᵥ a) i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha_le i) (hy_pos i).le
        _ = ∑ j : ι, (Bᵀ *ᵥ y) j * a j := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : ι, (B.perronRoot * y j) * a j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := congrFun hBy j
            simp only [Pi.smul_apply, smul_eq_mul] at hj
            rw [hj]
        _ = B.perronRoot * ∑ j : ι, y j * a j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_pos : 0 < ∑ i : ι, y i * a i := by
      have hex : ∃ i : ι, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hy_pos i).le (abs_nonneg (v i)))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hy_pos i₀) (abs_pos.mpr hi₀)⟩
    have hge : 1 ≤ B.perronRoot := by nlinarith
    exact le_antisymm hle hge

/-- An irreducible substochastic matrix with at least one row sum strictly less than `1` has
Perron root strictly less than `1`. -/
theorem perronRoot_lt_one_of_substochastic_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsIrreducible)
    (hrow : ∀ i : ι, ∑ j : ι, Q i j ≤ 1)
    (hstrict : ∃ i₀ : ι, ∑ j : ι, Q i₀ j < 1) :
    Q.perronRoot < 1 := by
  obtain ⟨y, hy_pos, hQy⟩ := exists_pos_perron_eigenvector hQ.transpose
  rw [perronRoot_transpose hQ] at hQy
  obtain ⟨i₀, hi₀⟩ := hstrict
  have hlt : ∑ i : ι, y i * (∑ j : ι, Q i j) < ∑ i : ι, y i := by
    have h1 : ∀ i : ι, y i * (∑ j : ι, Q i j) ≤ y i * 1 := fun i =>
      mul_le_mul_of_nonneg_left (hrow i) (hy_pos i).le
    have h2 : y i₀ * (∑ j : ι, Q i₀ j) < y i₀ * 1 :=
      mul_lt_mul_of_pos_left hi₀ (hy_pos i₀)
    simpa only [mul_one] using Finset.sum_lt_sum (fun i _ => h1 i) ⟨i₀, Finset.mem_univ i₀, h2⟩
  have heq : ∑ i : ι, y i * (∑ j : ι, Q i j) = Q.perronRoot * ∑ j : ι, y j := by
    calc ∑ i : ι, y i * (∑ j : ι, Q i j)
        = ∑ j : ι, (Qᵀ *ᵥ y) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : ι, Q.perronRoot * y j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hQy j
      _ = Q.perronRoot * ∑ j : ι, y j := (Finset.mul_sum _ _ _).symm
  have hy_sum_pos : 0 < ∑ j : ι, y j := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun j _ => (hy_pos j).le) ⟨j₀, Finset.mem_univ j₀, hy_pos j₀⟩
  nlinarith

/-! ### Non-Singular SCC Fixed-Point Uniqueness -/

/-- Any nonempty finite set equipped with a preorder has a maximal element (if `a ≼ b` in the set,
then `b ≼ a`). -/
theorem exists_maximal_in_finset_preorder {α : Type*} (R : α → α → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, R u v → R v u := by
  classical
  let reachSet : α → Finset α := fun x => S.filter (fun y => R x y)
  obtain ⟨u, huS, hmin⟩ := S.exists_min_image (fun x => (reachSet x).card) hS
  refine ⟨u, huS, fun v hvS huv => ?_⟩
  have hsub : reachSet v ⊆ reachSet u := by
    intro w hw
    simp only [reachSet, Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, htrans u v w huv hw.2⟩
  have heq : reachSet v = reachSet u :=
    Finset.eq_of_subset_of_card_le hsub (hmin v hvS)
  have hu_mem : u ∈ reachSet u := Finset.mem_filter.mpr ⟨huS, hrefl u⟩
  rw [← heq] at hu_mem
  exact (Finset.mem_filter.mp hu_mem).2

/-- If `W` is a union of SCCs of a nonnegative matrix `P`, every SCC `C ⊆ W` satisfies
`(padSubmatrix (· ∈ C) (1 - P)).det ≠ 0`, and `x` is a fixed vector of `P` restricted to `W`, then
`x` vanishes identically on `W`. -/
theorem mulVec_eq_zero_of_no_singular_scc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j) (W : Set ι) [DecidablePred (· ∈ W)]
    (hW_scc : ∀ u ∈ W, ∀ v,
      Relation.ReflTransGen (fun a b => 0 < P a b) u v →
      Relation.ReflTransGen (fun a b => 0 < P a b) v u → v ∈ W)
    (hdet : ∀ u ∈ W,
      (@padSubmatrix ι ℝ _ _ _
        (fun v => Relation.ReflTransGen (fun a b => 0 < P a b) u v ∧
          Relation.ReflTransGen (fun a b => 0 < P a b) v u)
        (Classical.decPred _) (1 - P)).det ≠ 0)
    (x : ι → ℝ) (hx : ∀ u ∈ W, x u = ∑ v ∈ Finset.univ.filter (· ∈ W), P u v * x v) :
    ∀ u ∈ W, x u = 0 := by
  classical
  let reach := Relation.ReflTransGen (fun a b => 0 < P a b)
  by_contra hne
  push Not at hne
  let S : Finset ι := Finset.univ.filter (fun u => u ∈ W ∧ x u ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨u, huW, hxu⟩ := hne
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huW, hxu⟩⟩
  obtain ⟨u₀, hu₀S, hmax⟩ := exists_maximal_in_finset_preorder reach
    (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ h1 h2 => h1.trans h2) S hS
  have hu₀W : u₀ ∈ W := (Finset.mem_filter.mp hu₀S).2.1
  have hxu₀ : x u₀ ≠ 0 := (Finset.mem_filter.mp hu₀S).2.2
  let C : Set ι := {v | reach u₀ v ∧ reach v u₀}
  have hC_sub_W : ∀ v ∈ C, v ∈ W := fun v hv => hW_scc u₀ hu₀W v hv.1 hv.2
  let xC : C → ℝ := fun u => x u.1
  have hxC_ne : xC ≠ 0 := by
    intro h0
    have hu₀C : u₀ ∈ C := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    have := congrFun h0 ⟨u₀, hu₀C⟩
    exact hxu₀ this
  have hxC_ker : ((1 - P).submatrixClass C) *ᵥ xC = 0 := by
    have hsub_eq : (1 - P).submatrixClass C = 1 - P.submatrixClass C := by
      ext ⟨u, _⟩ ⟨v, _⟩
      simp [Matrix.submatrixClass_apply, Matrix.one_apply, Subtype.ext_iff]
    rw [hsub_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
    funext ⟨u, huC⟩
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.mulVec, dotProduct,
      Matrix.submatrixClass_apply, xC]
    rw [hx u (hC_sub_W u huC)]
    have hsplit : ∑ v ∈ Finset.univ.filter (· ∈ W), P u v * x v =
        ∑ v ∈ Finset.univ.filter (· ∈ C), P u v * x v := by
      symm
      refine Finset.sum_subset (fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact hC_sub_W v hv) ?_
      intro v hvW hvnotC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvW hvnotC
      by_cases hPpos : 0 < P u v
      · have hu₀v : reach u₀ v := huC.1.tail hPpos
        by_cases hxv : x v = 0
        · simp [hxv]
        · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvW, hxv⟩
          have hvu₀ : reach v u₀ := hmax v hvS hu₀v
          exact False.elim (hvnotC ⟨hu₀v, hvu₀⟩)
      · have hP0 : P u v = 0 := le_antisymm (not_lt.mp hPpos) (hP u v)
        simp [hP0]
    rw [hsplit]
    exact Finset.sum_subtype (p := (· ∈ C)) (Finset.univ.filter (· ∈ C))
      (fun v => by simp) (fun v => P u v * x v)
  have hdet0 : ((1 - P).submatrixClass C).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨xC, hxC_ne, hxC_ker⟩
  have hpad : (padSubmatrix (fun v => reach u₀ v ∧ reach v u₀) (1 - P)).det = 0 := by
    rw [det_padSubmatrix]
    exact hdet0
  exact hdet u₀ hu₀W (by convert hpad)

/-! ### Cylinder Measure Comparison and BSCC 0–1 Law -/

/-- If `ν (Cylinder ρ) ≤ K * μ (Cylinder ρ)` for every cylinder prefix `ρ` on a finite state
space `S`, then `ν E ≤ K * μ E` for every subset `E ⊆ ℕ → S`. -/
theorem measure_le_smul_of_cylinder_le {S : Type*} [Finite S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {ν μ : Measure (ℕ → S)} [IsFiniteMeasure μ] (K : ℝ≥0)
    (hcyl : ∀ (m : ℕ) (ρ : Fin (m + 1) → S),
      ν (DTMC.Cylinder ρ) ≤ (K : ℝ≥0∞) * μ (DTMC.Cylinder ρ))
    (E : Set (ℕ → S)) :
    ν E ≤ (K : ℝ≥0∞) * μ E := by
  classical
  have : Fintype S := Fintype.ofFinite S
  by_cases hK0 : K = 0
  · subst hK0
    have huniv : (Set.univ : Set (ℕ → S)) =
        ⋃ s : S, DTMC.Cylinder (fun _ : Fin 1 => s) := by
      ext π
      simp only [Set.mem_univ, Set.mem_iUnion, DTMC.mem_cylinder_iff, true_iff]
      exact ⟨π 0, fun i => by rw [Fin.eq_zero i]; rfl⟩
    have hν0 : ν Set.univ = 0 := by
      rw [huniv]
      refine le_antisymm ((measure_iUnion_le _).trans ?_) zero_le
      have h0 : ∀ s : S, ν (DTMC.Cylinder (fun _ : Fin 1 => s)) = 0 := fun s =>
        le_antisymm (by simpa using hcyl 0 (fun _ => s)) zero_le
      simp [h0]
    have hE0 : ν E = 0 := le_antisymm ((measure_mono (Set.subset_univ E)).trans hν0.le) zero_le
    simp [hE0]
  · let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    let : MetricSpace (ℕ → S) := PiNat.metricSpace
    have hcyl_of_open : ∀ {U : Set (ℕ → S)}, IsOpen U → ∀ π ∈ U,
        ∃ m : ℕ, DTMC.Cylinder (fun i : Fin (m + 1) => π i.1) ⊆ U := by
      intro U hU π hπU
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU π hπU
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr_pos (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨m, fun π' hπ' => hball ?_⟩
      rw [Metric.mem_ball]
      have hagree : ∀ i < m + 1, π' i = π i := fun i hi => hπ' ⟨i, hi⟩
      have hdist : dist π' π ≤ (1 / 2 : ℝ) ^ (m + 1) :=
        PiNat.mem_cylinder_iff_dist_le.mp fun i hi => hagree i hi
      have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      exact lt_of_le_of_lt (hdist.trans hpow_le) hm
    have : BorelSpace S := ⟨by
      ext s
      simp [DiscreteMeasurableSpace.forall_measurableSet,
        MeasurableSpace.measurableSet_generateFrom, isOpen_discrete]⟩
    have : BorelSpace (ℕ → S) := ⟨by
      apply le_antisymm
      · exact pi_le_borel_pi
      · refine MeasurableSpace.generateFrom_le fun U hU => ?_
        have hU_eq : U = ⋃ (p : Σ m : ℕ, Fin (m + 1) → S),
            if DTMC.Cylinder p.2 ⊆ U then DTMC.Cylinder p.2 else ∅ := by
          ext π
          simp only [Set.mem_iUnion]
          constructor
          · intro hπU
            obtain ⟨m, hm⟩ := hcyl_of_open hU π hπU
            refine ⟨⟨m, fun i : Fin (m + 1) => π i.1⟩, ?_⟩
            dsimp only
            rw [ite_eq_left_iff.mpr fun h => absurd hm h]
            intro i; rfl
          · rintro ⟨⟨m, ρ⟩, hmem⟩
            split_ifs at hmem with hsub
            · exact hsub hmem
            · exact False.elim hmem
        rw [hU_eq]
        exact MeasurableSet.iUnion fun p => by
          split_ifs
          · exact DTMC.measurableSet_cylinder p.2
          · exact MeasurableSet.empty⟩
    have : Measure.Regular μ := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
    have hopen : ∀ U : Set (ℕ → S), IsOpen U → ν U ≤ (K : ℝ≥0∞) * μ U := by
      intro U hU
      let isMin : (Σ m : ℕ, Fin (m + 1) → S) → Prop := fun p =>
        DTMC.Cylinder p.2 ⊆ U ∧
        ∀ m' (hm : m' < p.1), ¬ DTMC.Cylinder (fun i : Fin (m' + 1) => p.2 ⟨i.1, by omega⟩) ⊆ U
      let I := {p : Σ m : ℕ, Fin (m + 1) → S // isMin p}
      have hU_eq : U = ⋃ p : I, DTMC.Cylinder p.1.2 := by
        ext π
        simp only [Set.mem_iUnion]
        constructor
        · intro hπU
          have hex : ∃ m : ℕ, DTMC.Cylinder (fun i : Fin (m + 1) => π i.1) ⊆ U :=
            hcyl_of_open hU π hπU
          let m₀ := Nat.find hex
          have hm₀ : DTMC.Cylinder (fun i : Fin (m₀ + 1) => π i.1) ⊆ U := Nat.find_spec hex
          have hmin : isMin ⟨m₀, fun i : Fin (m₀ + 1) => π i.1⟩ := by
            refine ⟨hm₀, fun m' hm' => ?_⟩
            exact Nat.find_min hex hm'
          refine ⟨⟨⟨m₀, fun i : Fin (m₀ + 1) => π i.1⟩, hmin⟩, ?_⟩
          intro i; rfl
        · rintro ⟨p, hp⟩
          exact p.2.1 hp
      have hdisj : Pairwise (Function.onFun Disjoint fun p : I => DTMC.Cylinder p.1.2) := by
        intro p₁ p₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro π h1 h2
        rcases lt_trichotomy p₁.1.1 p₂.1.1 with hlt | heq | hgt
        · have hpre : (fun i : Fin (p₁.1.1 + 1) => p₂.1.2 ⟨i.1, by omega⟩) = p₁.1.2 := by
            funext i
            exact (h2 ⟨i.1, by omega⟩).symm.trans (h1 i)
          exact p₂.2.2 p₁.1.1 hlt (hpre ▸ p₁.2.1)
        · apply hne
          cases p₁ with
          | mk a ha =>
            cases p₂ with
            | mk b hb =>
              cases a with
              | mk m₁ ρ₁ =>
                cases b with
                | mk m₂ ρ₂ =>
                  dsimp only at heq h1 h2 ⊢
                  subst heq
                  exact Subtype.ext (Sigma.ext rfl
                    (heq_of_eq (funext fun i => (h1 i).symm.trans (h2 i))))
        · have hpre : (fun i : Fin (p₂.1.1 + 1) => p₁.1.2 ⟨i.1, by omega⟩) = p₂.1.2 := by
            funext i
            exact (h1 ⟨i.1, by omega⟩).symm.trans (h2 i)
          exact p₁.2.2 p₂.1.1 hgt (hpre ▸ p₂.2.1)
      rw [hU_eq, measure_iUnion hdisj (fun p => DTMC.measurableSet_cylinder p.1.2),
        measure_iUnion hdisj (fun p => DTMC.measurableSet_cylinder p.1.2), ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun p => hcyl p.1.1 p.1.2
    have hKne0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK0
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hKne0) (Or.inl ENNReal.coe_ne_top),
      Set.measure_eq_iInf_isOpen E μ]
    refine le_iInf fun U => le_iInf fun hEU => le_iInf fun hU => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hKne0) (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact (measure_mono hEU).trans (hopen U hU)

/-- **0–1 Law on a Finite BSCC**: any measurable shift-invariant path event has probability `0` or
`1` from every state of a BSCC. -/
theorem prob_shiftInvariant_eq_zero_or_one_of_inBSCC {S AP : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) {s₀ : S} (hs₀ : M.InBSCC s₀)
    {E : Set (ℕ → S)} (hE_meas : MeasurableSet E) (hE_inv : DTMC.shiftPath ⁻¹' E = E) :
    M.prob s₀ E = 0 ∨ M.prob s₀ E = 1 := by
  classical
  let B : Finset S := Finset.univ.filter (fun u => M.GraphReach s₀ u)
  have hs₀B : s₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, Relation.ReflTransGen.refl⟩
  have hB_closed : ∀ u ∈ B, ∀ v, M.StepRel u v → v ∈ B := fun u hu v huv => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.tail huv
  have hB_reach : ∀ u ∈ B, ∀ v ∈ B, M.GraphReach u v := fun u hu v hv => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact (hs₀ u hu).trans hv
  have hharm : ∀ u ∈ B, M.prob u E = ∑ v ∈ B, M.trans u v * M.prob v E := by
    intro u hu
    have hpre := M.prob_preimage_shift u hE_meas
    rw [hE_inv] at hpre
    rw [hpre]
    symm
    refine Finset.sum_subset (Finset.subset_univ B) fun v _ hvB => ?_
    have hzero : M.trans u v = 0 := by
      by_contra hne
      have hpos : 0 < M.trans u v := lt_of_le_of_ne (M.trans_nonneg u v) (Ne.symm hne)
      exact hvB (hB_closed u hu v hpos)
    simp [hzero]
  have hrowB : ∀ u ∈ B, ∑ v ∈ B, M.trans u v = 1 := by
    intro u hu
    rw [← M.trans_sum_one u]
    refine Finset.sum_subset (Finset.subset_univ B) fun v _ hvB => ?_
    by_contra hne
    have hpos : 0 < M.trans u v := lt_of_le_of_ne (M.trans_nonneg u v) (Ne.symm hne)
    exact hvB (hB_closed u hu v hpos)
  obtain ⟨u_max, hu_maxB, hmax⟩ := B.exists_max_image (fun u => M.prob u E) ⟨s₀, hs₀B⟩
  set c : ℝ := M.prob u_max E
  have hconst_step : ∀ u ∈ B, M.prob u E = c → ∀ v, M.StepRel u v → M.prob v E = c := by
    intro u huB huc v huv
    have hvB : v ∈ B := hB_closed u huB v huv
    have hle : M.prob v E ≤ c := hmax v hvB
    by_contra hne
    have hlt : M.prob v E < c := lt_of_le_of_ne hle hne
    have hsum_lt : ∑ w ∈ B, M.trans u w * M.prob w E < ∑ w ∈ B, M.trans u w * c := by
      refine Finset.sum_lt_sum (fun w hw =>
        mul_le_mul_of_nonneg_left (hmax w hw) (M.trans_nonneg u w))
        ⟨v, hvB, mul_lt_mul_of_pos_left hlt huv⟩
    rw [← hharm u huB, huc, ← Finset.sum_mul, hrowB u huB, one_mul] at hsum_lt
    exact lt_irrefl c hsum_lt
  have hconst : ∀ u ∈ B, M.prob u E = c := by
    intro u huB
    have hru : M.GraphReach u_max u := hB_reach u_max hu_maxB u huB
    induction hru with
    | refl => rfl
    | @tail b d hru_b hbd ih =>
      have hbB : b ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu_maxB ⊢
        exact hu_maxB.trans hru_b
      exact hconst_step b hbB (ih hbB) d hbd
  have hc_nonneg : 0 ≤ c := M.prob_nonneg u_max E
  have hsuf_inv : ∀ m : ℕ, (fun π : ℕ → S => DTMC.suffixPath π m) ⁻¹' E = E := by
    intro m
    induction m with
    | zero =>
      ext π
      simp [DTMC.suffixPath_zero]
    | succ m ih =>
      have hcomp : (fun π : ℕ → S => DTMC.suffixPath π (m + 1)) =
          (fun π => DTMC.suffixPath π m) ∘ DTMC.shiftPath := by
        funext π r
        simp only [Function.comp_apply, DTMC.suffixPath_apply, DTMC.shiftPath_apply]
        congr 1; omega
      rw [hcomp, Set.preimage_comp, ih, hE_inv]
  let μ₁ : Measure (ℕ → S) := (M.pathMeasure s₀).restrict E
  let μ₂ : Measure (ℕ → S) := ENNReal.ofReal c • M.pathMeasure s₀
  have hcyl_eq : ∀ (m : ℕ) (ρ : Fin (m + 1) → S),
      μ₁ (DTMC.Cylinder ρ) = μ₂ (DTMC.Cylinder ρ) := by
    intro m ρ
    simp only [μ₁, μ₂, Measure.restrict_apply (DTMC.measurableSet_cylinder ρ),
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hfac := M.pathMeasure_cylinder_inter_suffixPath s₀ ρ hE_meas
    rw [hsuf_inv m] at hfac
    rw [hfac]
    by_cases h0 : M.pathMeasure s₀ (DTMC.Cylinder ρ) = 0
    · simp [h0]
    · rw [M.pathMeasure_cylinder s₀ ρ] at h0
      by_cases hρ0 : ρ 0 = s₀
      · simp only [hρ0, ↓reduceIte] at h0
        have hstep_pos : ∀ j : Fin m, M.StepRel (ρ j.castSucc) (ρ j.succ) := by
          intro j
          by_contra hnot
          have htr0 : M.trans (ρ j.castSucc) (ρ j.succ) = 0 :=
            le_antisymm (not_lt.mp hnot) (M.trans_nonneg _ _)
          apply h0
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [htr0])
        have hreach_last : ∀ r (hr : r ≤ m), M.GraphReach s₀ (ρ ⟨r, by omega⟩) := by
          intro r hr
          induction r with
          | zero =>
            have : ρ ⟨0, by omega⟩ = s₀ := hρ0
            rw [this]; exact Relation.ReflTransGen.refl
          | succ r ihr =>
            have hs := hstep_pos ⟨r, by omega⟩
            exact (ihr (by omega)).tail hs
        have hlastB : ρ (Fin.last m) ∈ B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_last m le_rfl⟩
        have hmeas_last : M.pathMeasure (ρ (Fin.last m)) E = ENNReal.ofReal c := by
          rw [← hconst (ρ (Fin.last m)) hlastB, DTMC.prob_eq_toReal,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [hmeas_last, mul_comm]
      · simp [hρ0] at h0
  have : IsFiniteMeasure μ₁ := inferInstance
  have : IsFiniteMeasure μ₂ :=
    ⟨by
      simp only [μ₂, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hle1 : μ₁ E ≤ ((1 : ℝ≥0) : ℝ≥0∞) * μ₂ E :=
    measure_le_smul_of_cylinder_le 1 (fun m ρ => by simp [hcyl_eq m ρ]) E
  have hle2 : μ₂ E ≤ ((1 : ℝ≥0) : ℝ≥0∞) * μ₁ E :=
    measure_le_smul_of_cylinder_le 1 (fun m ρ => by simp [hcyl_eq m ρ]) E
  have hEq : μ₁ E = μ₂ E := le_antisymm (by simpa using hle1) (by simpa using hle2)
  simp only [μ₁, μ₂, Measure.restrict_apply hE_meas, Set.inter_self, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hEq
  have hcs₀ : M.prob s₀ E = c := hconst s₀ hs₀B
  have hsq : c = c * c := by
    have hto := congrArg ENNReal.toReal hEq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg, ← DTMC.prob_eq_toReal, hcs₀] at hto
    exact hto
  rw [hcs₀]
  have hfac : c * (c - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hc0 | hc1
  · exact Or.inl hc0
  · exact Or.inr (by linarith)

end Papers.arxiv_2306_05806
