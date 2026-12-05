module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Mondal, K. C. Sivakumar, "A short
   survey of $Z$-matrices and new results on the subclass of $F_0$-matrices", arXiv:2305.05547,
   https://arxiv.org/abs/2305.05547v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_05547/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2305_05547.Defs
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Section 2 Foundations, Ostrowski, Fan's Shift, and Section 5 (`arXiv:2305.05547`)

This module provides shared helper lemmas for $Z$-matrices, principal submatrices, Perron roots,
and bordered determinants, together with the Section 2 stochastic $M$-matrix examples, Ostrowski's
inequality (Theorem 2.1), inverse $M$-matrix characterization, Fan's shift theorem and converse,
$N_0$-matrix adjugate/inverse sign and block-irreducibility results, and the Section 5
reverse-Ostrowski example from Samir Mondal and K. C. Sivakumar, *"A short survey of $Z$-matrices
and new results on the subclass of $F_0$-matrices"* (`arXiv:2305.05547v1`).

## Main results

* `isMMatrix_of_card_le_one`, `isMMatrix_fin_two_of_nonneg`,
  `isMMatrix_of_isZMatrix_of_principalMinor_nonneg`, `det_borderedMatrix_eq`,
  `det_borderedMatrix_eq_zero_iff`: shared $M$-matrix and Schur-complement bordered determinant
  helpers.
* `isNonsingularMMatrix_smul_one_sub_of_rowStochastic`,
  `isSingularMMatrix_one_sub_of_rowStochastic`: $M$-matrix examples from stochastic matrices
  (`main.tex:139`).
* `ostrowski_inv_entrywiseAbs_le_comparisonMatrix_inv`: Ostrowski's inequality (Theorem 2.1,
  `main.tex:150-153`).
* `isInverseMMatrix_iff_isNonsingularMMatrix_inv`: characterization of inverse $M$-matrices
  (`main.tex:157`).
* `comparisonMatrix_eq_self_of_isF0Matrix`,
  `comparisonMatrix_inv_le_entrywiseAbs_inv_of_isF0Matrix`,
  `section5ExampleMatrix_reverse_ostrowski`: Section 5 reverse-Ostrowski example and $F_0$-matrix
  observation (`main.tex:964-988`).
* `isNonsingularMMatrix_sub_one_iff`: Fan's shift theorem and its converse (`main.tex:159`).
* `adjugate_apply_nonneg_of_isMMatrix_compl_pair`, `IsN0Matrix.adjugate_nonneg`,
  `IsN0Matrix.inv_nonpos`, `IsN0Matrix.isBlockIrreducible`: $N_0$-matrix sign and irreducibility
  properties (`main.tex:169`).
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace Papers.arxiv_2305_05547

/-! ### 1. Shared helpers for $Z$-matrix shifts, principal minors, and bordered determinants -/

section Helpers

private theorem isUnit_of_mul_eq_one_mat {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B : Matrix ι ι R} (hAB : A * B = 1) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩

/-- Any $Z$-matrix `A` can be shifted by some `α > 0` so that `α • 1 - A` is entrywise
nonnegative. -/
theorem exists_shift_nonneg_of_isZMatrix {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (α • (1 : Matrix ι ι ℝ) - A).IsEntrywiseNonneg := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨1 + ∑ i : ι, |A i i|, by positivity, ?_⟩
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hle : |A i i| ≤ ∑ k : ι, |A k k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (A k k)) (Finset.mem_univ i)
    have habs : A i i ≤ |A i i| := le_abs_self _
    linarith
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
      zero_sub, neg_nonneg]
    exact (Matrix.isZMatrix_iff.mp hZ) hij

/-- Every principal submatrix of a $Z$-matrix is a $Z$-matrix. -/
theorem principalSubmatrix_isZMatrix {ι : Type*} {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix)
    (s : Finset ι) : (principalSubmatrix A s).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [principalSubmatrix_apply]
  exact (Matrix.isZMatrix_iff.mp hZ) (fun h ↦ hij (Subtype.ext h))

/-- Every principal submatrix of an entrywise nonnegative matrix is entrywise nonnegative. -/
theorem principalSubmatrix_isEntrywiseNonneg {ι : Type*} {B : Matrix ι ι ℝ}
    (hB : B.IsEntrywiseNonneg) (s : Finset ι) :
    (principalSubmatrix B s).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun r c ↦ by rw [principalSubmatrix_apply]; exact hB r.1 c.1

/-- `principalSubmatrix` commutes with `α • 1 - B`. -/
theorem principalSubmatrix_smul_one_sub {ι : Type*} [DecidableEq ι]
    {α : ℝ} (B : Matrix ι ι ℝ) (s : Finset ι) :
    principalSubmatrix (α • (1 : Matrix ι ι ℝ) - B) s =
      α • (1 : Matrix s s ℝ) - principalSubmatrix B s := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
    simp [hij, hne]

/-- `principalSubmatrix` commutes with `A + t • 1`. -/
theorem principalSubmatrix_add_smul_one {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) (s : Finset ι) :
    principalSubmatrix (A + t • (1 : Matrix ι ι ℝ)) s =
      principalSubmatrix A s + t • (1 : Matrix s s ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ι) ≠ (j : ι) := fun h ↦ hij (Subtype.ext h)
    simp [hij, hne]

/-- A principal minor of `principalSubmatrix A s` is a principal minor of `A`. -/
theorem principalMinor_principalSubmatrix {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (s : Finset ι) (u : Finset s) :
    (principalSubmatrix A s).principalMinor u =
      A.principalMinor (u.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [principalSubmatrix_def]
  exact Matrix.principalMinor_submatrix A ⟨Subtype.val, Subtype.val_injective⟩ u

/-- The $1 \times 1$ principal minor indexed by `{k}` equals the diagonal entry `A k k`. -/
theorem principalMinor_singleton {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (k : ι) : A.principalMinor {k} = A k k := by
  rw [Matrix.principalMinor_def]
  have : Unique ({k} : Finset ι) :=
    ⟨⟨⟨k, Finset.mem_singleton_self k⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  rw [Matrix.det_unique]
  have hdef : (default : ({k} : Finset ι)).1 = k :=
    Finset.mem_singleton.mp (default : ({k} : Finset ι)).2
  simp only [Matrix.submatrix_apply, hdef]

/-- If `α • 1 - B` is an $M$-matrix with `0 ≤ α` and `B ≥ 0`, then `perronRoot B ≤ α`. -/
theorem perronRoot_le_of_isMMatrix_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 ≤ α) {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg)
    (hM : (α • (1 : Matrix ι ι ℝ) - B).IsMMatrix) :
    Matrix.perronRoot B ≤ α := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rwa [Matrix.perronRoot_eq_zero_of_isEmpty]
  by_contra hlt
  push Not at hlt
  have hε : 0 < (Matrix.perronRoot B - α) / 2 := by linarith
  have hshift : ((α • (1 : Matrix ι ι ℝ) - B) +
      ((Matrix.perronRoot B - α) / 2) • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix :=
    (Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2 _ hε
  have hrew : (α • (1 : Matrix ι ι ℝ) - B) +
      ((Matrix.perronRoot B - α) / 2) • (1 : Matrix ι ι ℝ) =
      ((α + Matrix.perronRoot B) / 2) • (1 : Matrix ι ι ℝ) - B := by
    ext i j; simp; ring
  rw [hrew] at hshift
  have hγ : 0 < (α + Matrix.perronRoot B) / 2 := by linarith [Matrix.perronRoot_nonneg B]
  have hρ : Matrix.perronRoot B < (α + Matrix.perronRoot B) / 2 :=
    ((Matrix.tfae_perronRoot_lt hB hγ).out 2 1).mp hshift
  linarith

/-- Monotonicity of `perronRoot` under inclusion of principal submatrices of an entrywise
nonnegative matrix. -/
theorem perronRoot_principalSubmatrix_mono {ι : Type*}
    {B : Matrix ι ι ℝ} (hB : B.IsEntrywiseNonneg) {s t : Finset ι} (hst : s ⊆ t) :
    Matrix.perronRoot (principalSubmatrix B s) ≤ Matrix.perronRoot (principalSubmatrix B t) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set γ : ℝ := Matrix.perronRoot (principalSubmatrix B t) + ε
  have hγ : 0 < γ := add_pos_of_nonneg_of_pos (Matrix.perronRoot_nonneg _) hε
  have hBt : (principalSubmatrix B t).IsEntrywiseNonneg := principalSubmatrix_isEntrywiseNonneg hB t
  have hBs : (principalSubmatrix B s).IsEntrywiseNonneg := principalSubmatrix_isEntrywiseNonneg hB s
  have hMt : (γ • (1 : Matrix t t ℝ) - principalSubmatrix B t).IsNonsingularMMatrix :=
    ((Matrix.tfae_perronRoot_lt hBt hγ).out 1 2).mp (by linarith)
  let f : s → t := fun x ↦ ⟨x.1, hst x.2⟩
  have hf : Function.Injective f :=
    fun x y h ↦ Subtype.ext (congrArg (Subtype.val : t → ι) h)
  have hsub : (γ • (1 : Matrix t t ℝ) - principalSubmatrix B t).submatrix f f =
      γ • (1 : Matrix s s ℝ) - principalSubmatrix B s := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [f]
    · simp [f, hrc, hf.ne hrc]
  have hMs : (γ • (1 : Matrix s s ℝ) - principalSubmatrix B s).IsNonsingularMMatrix :=
    hsub ▸ hMt.submatrix_of_injective hf
  have hlt : Matrix.perronRoot (principalSubmatrix B s) < γ :=
    ((Matrix.tfae_perronRoot_lt hBs hγ).out 2 1).mp hMs
  exact hlt.le

/-- A $Z$-matrix whose principal minors are all nonnegative is an $M$-matrix. -/
theorem isMMatrix_of_isZMatrix_of_principalMinor_nonneg {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hmin : ∀ s : Finset ι, 0 ≤ A.principalMinor s) :
    A.IsMMatrix := by
  rw [Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hZ, fun ε hε ↦ ?_⟩
  rw [Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hZ.add (by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp [Matrix.one_apply_ne hij]), ?_⟩
  rw [Matrix.isPMatrix_iff]
  intro s _
  rw [Matrix.principalMinor_def, ← principalSubmatrix_def, principalSubmatrix_add_smul_one]
  have hdiag : (ε • (1 : Matrix s s ℝ)) = Matrix.diagonal (fun _ : s ↦ ε) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.det_add_diagonal]
  have hterm_nonneg : ∀ u : Finset s,
      0 ≤ (∏ _i ∈ u, ε) * (principalSubmatrix A s).principalMinor uᶜ := fun u ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hε.le)
      (by rw [principalMinor_principalSubmatrix]; exact hmin _)
  have huniv_pos : 0 < (∏ _i ∈ (Finset.univ : Finset s), ε) *
      (principalSubmatrix A s).principalMinor (Finset.univ : Finset s)ᶜ := by
    simp only [Finset.compl_univ, Matrix.principalMinor_empty, mul_one, Finset.prod_const,
      Finset.card_univ]
    exact pow_pos hε _
  exact lt_of_lt_of_le huniv_pos
    (Finset.single_le_sum (fun u _ ↦ hterm_nonneg u) (Finset.mem_univ Finset.univ))

/-- Any $0 \times 0$ or $1 \times 1$ matrix with nonnegative diagonal entries is an $M$-matrix. -/
theorem isMMatrix_of_card_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hcard : Fintype.card κ ≤ 1) (hdiag : ∀ i, 0 ≤ A i i) :
    A.IsMMatrix := by
  have hsub : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hZ : A.IsZMatrix :=
    Matrix.isZMatrix_iff.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  refine isMMatrix_of_isZMatrix_of_principalMinor_nonneg hZ fun s ↦ ?_
  by_cases hs : s = ∅
  · subst hs; rw [Matrix.principalMinor_empty]; exact zero_le_one
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hs_eq : s = {i} := by ext j; simp [Subsingleton.elim j i, hi]
    rw [hs_eq, principalMinor_singleton]
    exact hdiag i

/-- A $2 \times 2$ $Z$-matrix with nonnegative diagonal entries and nonnegative determinant is an
$M$-matrix. -/
theorem isMMatrix_fin_two_of_nonneg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hZ : A.IsZMatrix) (h00 : 0 ≤ A 0 0) (h11 : 0 ≤ A 1 1) (hdet : 0 ≤ A.det) :
    A.IsMMatrix := by
  refine isMMatrix_of_isZMatrix_of_principalMinor_nonneg hZ fun s ↦ ?_
  have hcard : s.card ≤ 2 := by simpa using Finset.card_le_univ s
  rcases Nat.le_iff_lt_or_eq.mp hcard with hlt | h2
  · have h01 : s.card = 0 ∨ s.card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Matrix.principalMinor_empty]; exact zero_le_one
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
      rw [principalMinor_singleton]
      fin_cases k
      · exact h00
      · exact h11
  · have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h2)
    let e : {x : Fin 2 // x ∈ (Finset.univ : Finset (Fin 2))} ≃ Fin 2 :=
      Equiv.subtypeUnivEquiv Finset.mem_univ
    have hsub : A.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 2)) → Fin 2) Subtype.val =
        A.submatrix e e := rfl
    rw [huniv, Matrix.principalMinor_def, hsub, Matrix.det_submatrix_equiv_self e A]
    exact hdet

/-- A nested principal submatrix `principalSubmatrix (principalSubmatrix A s) u` is an $M$-matrix
whenever the flattened principal submatrix of `A` is an $M$-matrix. -/
theorem isMMatrix_principalSubmatrix_principalSubmatrix {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} {s : Finset ι} {u : Finset s}
    (h : (principalSubmatrix A (u.map ⟨Subtype.val, Subtype.val_injective⟩)).IsMMatrix) :
    (principalSubmatrix (principalSubmatrix A s) u).IsMMatrix := by
  let e : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let eqv : u ≃ (u.map e : Finset ι) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun x ↦ by
        have hmem : x.1.1 ∈ u.map e := Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
        exact Subtype.ext (Subtype.ext (Finset.mem_map.mp hmem).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
  have hsub_eq : principalSubmatrix (principalSubmatrix A s) u =
      (principalSubmatrix A (u.map e)).submatrix eqv eqv := by
    ext r c
    simp [principalSubmatrix_apply, eqv]
  rw [hsub_eq, Matrix.isMMatrix_submatrix_equiv_iff]
  exact h

/-- Schur-complement determinant formula for a bordered matrix (`main.tex:311`): when `A` is
invertible, `det (borderedMatrix A b c d) = A.det * (d - c ⬝ᵥ (A⁻¹ *ᵥ b))`. -/
theorem det_borderedMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (b c : ι → ℝ) (d : ℝ) :
    (borderedMatrix A b c d).det = A.det * (d - c ⬝ᵥ (A⁻¹ *ᵥ b)) := by
  have : Invertible A := hA.invertible
  rw [borderedMatrix_def, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    invOf_eq_nonsing_inv, dotProduct, Matrix.mulVec]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A bordered matrix with invertible leading block `A` is singular if and only if
`d = c ⬝ᵥ (A⁻¹ *ᵥ b)` (`main.tex:311`). -/
theorem det_borderedMatrix_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (b c : ι → ℝ) (d : ℝ) :
    (borderedMatrix A b c d).det = 0 ↔ d = c ⬝ᵥ (A⁻¹ *ᵥ b) := by
  rw [det_borderedMatrix_eq hA b c d]
  have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  simp [hdet, sub_eq_zero]

/-- Every $N_0$-matrix acts on a nonempty index type (an empty matrix has determinant `1`). -/
theorem IsN0Matrix.nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) : Nonempty ι := by
  obtain ⟨_, hdet, _⟩ := isN0Matrix_iff.mp hA
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have h1 : A.det = 1 := Matrix.det_isEmpty
  linarith

end Helpers

/-! ### 2. Stochastic matrix $M$-matrix examples (`main.tex:139`) -/

section StochasticExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Section 2 (`main.tex:139`): if `B` is entrywise nonnegative with all row sums equal to `1` and
`s > 1`, then `s • 1 - B` is a nonsingular $M$-matrix, witnessed by the all-ones vector `e` with
`(s • 1 - B) *ᵥ e = (s - 1) • e > 0`. -/
theorem isNonsingularMMatrix_smul_one_sub_of_rowStochastic {B : Matrix ι ι ℝ}
    (hB_nn : B.IsEntrywiseNonneg) (hrow : ∀ i, ∑ j, B i j = 1) {s : ℝ} (hs : 1 < s) :
    (s • (1 : Matrix ι ι ℝ) - B).IsNonsingularMMatrix ∧
      ∀ i, ((s • (1 : Matrix ι ι ℝ) - B) *ᵥ fun _ ↦ (1 : ℝ)) i = s - 1 := by
  have hmul : ∀ i, ((s • (1 : Matrix ι ι ℝ) - B) *ᵥ fun _ ↦ (1 : ℝ)) i = s - 1 := by
    intro i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, hrow i]
  refine ⟨?_, hmul⟩
  have hpos : 0 < s := by linarith
  have hρ : Matrix.perronRoot B < s := by
    refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hB_nn hpos (w := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) (fun i ↦ ?_)
    simp [Matrix.mulVec, dotProduct, hrow i, hs]
  exact ((Matrix.tfae_perronRoot_lt hB_nn hpos).out 1 2).mp hρ

/-- Section 2 (`main.tex:139`): if `B` is entrywise nonnegative on a nonempty index set with all
row sums equal to `1`, then `1 - B` is a singular $M$-matrix with `(1 - B) *ᵥ 1 = 0`. -/
theorem isSingularMMatrix_one_sub_of_rowStochastic [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB_nn : B.IsEntrywiseNonneg) (hrow : ∀ i, ∑ j, B i j = 1) :
    ((1 : Matrix ι ι ℝ) - B).IsSingularMMatrix ∧
      ((1 : Matrix ι ι ℝ) - B) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hZ : ((1 : Matrix ι ι ℝ) - B).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, neg_nonpos]
    exact hB_nn i j
  have hmul : ((1 : Matrix ι ι ℝ) - B) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, hrow i]
  exact ⟨hZ.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, hmul⟩,
    hmul⟩

end StochasticExamples

/-! ### 3. Ostrowski's inequality, inverse $M$-matrices, and Section 5 examples -/

section OstrowskiAndSection5

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 2.1** (`\label{ostr}`, `main.tex:150-153`, Ostrowski 1937): if `A` is an invertible
$H$-matrix over `ℂ`, then `|A⁻¹| ≤ (ℳ_A)⁻¹` entrywise. -/
theorem ostrowski_inv_entrywiseAbs_le_comparisonMatrix_inv {A : Matrix ι ι ℂ} (hA : A.IsHMatrix) :
    ∀ i j, A⁻¹.entrywiseAbs i j ≤ A.comparisonMatrix⁻¹ i j :=
  fun i j ↦ hA.entrywiseAbs_inv_le i j

/-- Section 2 (`main.tex:157`): a real square matrix `A` is an inverse $M$-matrix if and only if
`A` is invertible and `A⁻¹` is a nonsingular $M$-matrix. -/
theorem isInverseMMatrix_iff_isNonsingularMMatrix_inv {A : Matrix ι ι ℝ} :
    IsInverseMMatrix A ↔ IsUnit A ∧ A⁻¹.IsNonsingularMMatrix := by
  rw [isInverseMMatrix_iff]
  constructor
  · rintro ⟨hu, hnn, hM⟩
    refine ⟨hu, ?_⟩
    obtain ⟨α, hα, hN⟩ := exists_shift_nonneg_of_isZMatrix hM.isZMatrix
    have hrew : A⁻¹ = α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A⁻¹) := by
      ext i j; simp
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
    have hu_inv : IsUnit A⁻¹ := isUnit_of_mul_eq_one_mat (Matrix.nonsing_inv_mul A hdet)
    have hinv_nn : (A⁻¹)⁻¹.IsEntrywiseNonneg := by
      rwa [Matrix.nonsing_inv_nonsing_inv A hdet]
    have hcond : IsUnit (α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A⁻¹)) ∧
        (α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A⁻¹))⁻¹.IsEntrywiseNonneg := by
      rw [← hrew]
      exact ⟨hu_inv, hinv_nn⟩
    rw [hrew]
    exact ((Matrix.tfae_perronRoot_lt hN hα).out 3 2).mp hcond
  · rintro ⟨hu, hM⟩
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
    refine ⟨hu, ?_, hM.isMMatrix⟩
    have hnn : (A⁻¹)⁻¹.IsEntrywiseNonneg := hM.isEntrywiseNonneg_inv
    rwa [Matrix.nonsing_inv_nonsing_inv A hdet] at hnn

/-- Section 5 (`main.tex:986`): every $F_0$-matrix coincides with its comparison matrix,
`ℳ_A = A`. -/
theorem comparisonMatrix_eq_self_of_isF0Matrix {A : Matrix ι ι ℝ} (hA : IsF0Matrix A) :
    A.comparisonMatrix = A :=
  Matrix.comparisonMatrix_eq_self_of_isZMatrix (isF0Matrix_iff.mp hA).2.1 hA.diag_nonneg

/-- Section 5 (`main.tex:987`): for any $F_0$-matrix `A`, the reverse-Ostrowski inequality
`(ℳ_A)⁻¹ ≤ |A⁻¹|` holds trivially entrywise. -/
theorem comparisonMatrix_inv_le_entrywiseAbs_inv_of_isF0Matrix {A : Matrix ι ι ℝ}
    (hA : IsF0Matrix A) (i j : ι) :
    A.comparisonMatrix⁻¹ i j ≤ A⁻¹.entrywiseAbs i j := by
  rw [comparisonMatrix_eq_self_of_isF0Matrix hA, Matrix.entrywiseAbs_apply, Real.norm_eq_abs]
  exact le_abs_self _

/-- Section 5 concrete $3 \times 3$ example (`main.tex:964-969`):
$A = \begin{pmatrix} 3 & -2 & -2 \\ -2 & -1 & -1 \\ -2 & -1 & 0 \end{pmatrix}$. -/
def section5ExampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![3, -2, -2], ![-2, -1, -1], ![-2, -1, 0]]

/-- Definitional expansion of `section5ExampleMatrix`. -/
theorem section5ExampleMatrix_def :
    section5ExampleMatrix = ![![(3 : ℝ), -2, -2], ![-2, -1, -1], ![-2, -1, 0]] := by
  rfl

/-- `section5ExampleMatrix` is a $Z$-matrix (`main.tex:964-969`). -/
theorem section5ExampleMatrix_isZMatrix : section5ExampleMatrix.IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [section5ExampleMatrix_def]

/-- `section5ExampleMatrix` is not an $F_0$-matrix because its `(1, 1)` diagonal entry is `-1 < 0`
(`main.tex:969`). -/
theorem not_isF0Matrix_section5ExampleMatrix : ¬ IsF0Matrix section5ExampleMatrix := by
  intro hF
  have h11 : 0 ≤ section5ExampleMatrix 1 1 := hF.diag_nonneg 1
  norm_num [section5ExampleMatrix_def] at h11

/-- The comparison matrix of `section5ExampleMatrix` (`main.tex:975-980`). -/
theorem comparisonMatrix_section5ExampleMatrix :
    section5ExampleMatrix.comparisonMatrix =
      ![![(3 : ℝ), -2, -2], ![-2, 1, -1], ![-2, -1, 0]] := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.comparisonMatrix_apply_self]
    fin_cases i <;> norm_num [section5ExampleMatrix_def]
  · rw [Matrix.comparisonMatrix_apply_ne _ hij]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [section5ExampleMatrix_def]

/-- Explicit inverse of `section5ExampleMatrix.comparisonMatrix` (`main.tex:981-986`). -/
theorem comparisonMatrix_section5ExampleMatrix_inv :
    IsUnit section5ExampleMatrix.comparisonMatrix ∧
      section5ExampleMatrix.comparisonMatrix⁻¹ =
        (1 / 15 : ℝ) • ![![(1 : ℝ), -2, -4], ![-2, 4, -7], ![-4, -7, 1]] := by
  rw [comparisonMatrix_section5ExampleMatrix]
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![![3, -2, -2], ![-2, 1, -1], ![-2, -1, 0]]
  let N₀ : Matrix (Fin 3) (Fin 3) ℝ := ![![1, -2, -4], ![-2, 4, -7], ![-4, -7, 1]]
  have hMN : M * ((1 / 15 : ℝ) • N₀) = 1 := by
    rw [Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [M, N₀] <;> norm_num
  exact ⟨isUnit_of_mul_eq_one_mat hMN, Matrix.inv_eq_right_inv hMN⟩

/-- Exact inverse of `section5ExampleMatrix`:
$A^{-1} = \frac{1}{7}\begin{pmatrix} 1 & -2 & 0 \\ -2 & 4 & -7 \\ 0 & -7 & 7 \end{pmatrix}$.
(Corrects the unscaled third row/column typo in `main.tex:969-974`.) -/
theorem section5ExampleMatrix_inv :
    IsUnit section5ExampleMatrix ∧
      section5ExampleMatrix⁻¹ =
        (1 / 7 : ℝ) • ![![(1 : ℝ), -2, 0], ![-2, 4, -7], ![0, -7, 7]] := by
  let N₀ : Matrix (Fin 3) (Fin 3) ℝ := ![![1, -2, 0], ![-2, 4, -7], ![0, -7, 7]]
  have hAN : section5ExampleMatrix * ((1 / 7 : ℝ) • N₀) = 1 := by
    rw [Matrix.mul_smul]
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [section5ExampleMatrix_def, N₀] <;> norm_num
  exact ⟨isUnit_of_mul_eq_one_mat hAN, Matrix.inv_eq_right_inv hAN⟩

/-- Verification of the arithmetic typo in `main.tex:969-974`: the printed matrix
$\frac{1}{7}\begin{pmatrix} 1 & -2 & 0 \\ -2 & 4 & -1 \\ 0 & -1 & 1 \end{pmatrix}$ is not the
inverse of `section5ExampleMatrix`. -/
theorem section5ExampleMatrix_inv_ne_paperFormula :
    section5ExampleMatrix⁻¹ ≠
      (1 / 7 : ℝ) • ![![(1 : ℝ), -2, 0], ![-2, 4, -1], ![0, -1, 1]] := by
  intro heq
  have h12 := congrFun (congrFun heq 1) 2
  rw [section5ExampleMatrix_inv.2] at h12
  norm_num at h12

/-- Section 5 (`main.tex:986`): `section5ExampleMatrix` satisfies the reverse-Ostrowski inequality
`(ℳ_A)⁻¹ ≤ |A⁻¹|` entrywise. -/
theorem section5ExampleMatrix_reverse_ostrowski (i j : Fin 3) :
    section5ExampleMatrix.comparisonMatrix⁻¹ i j ≤ section5ExampleMatrix⁻¹.entrywiseAbs i j := by
  rw [Matrix.entrywiseAbs_apply, Real.norm_eq_abs, comparisonMatrix_section5ExampleMatrix_inv.2,
    section5ExampleMatrix_inv.2]
  fin_cases i <;> fin_cases j <;> norm_num

end OstrowskiAndSection5

/-! ### 4. Fan's shift theorem and converse (`main.tex:159`) -/

section FanShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is a nonsingular $M$-matrix if and only if `A` is a $Z$-matrix,
invertible, and has entrywise nonnegative inverse. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  constructor
  · intro hA
    exact ⟨hA.isZMatrix, hA.isUnit, hA.isEntrywiseNonneg_inv⟩
  · rintro ⟨hZ, hu, hnn⟩
    obtain ⟨α, hα, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
    have hrew : A = α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A) := by
      ext i j; simp
    have hcond : IsUnit (α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A)) ∧
        (α • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - A))⁻¹.IsEntrywiseNonneg := by
      rw [← hrew]
      exact ⟨hu, hnn⟩
    rw [hrew]
    exact ((Matrix.tfae_perronRoot_lt hN hα).out 3 2).mp hcond

/-- Section 2 (`main.tex:159`, Fan; Chatterjee–Sivakumar 2019; Kalauch–Sivakumar):
`A - 1` is a nonsingular $M$-matrix if and only if `A` is invertible and both `A` and `1 - A⁻¹`
are nonsingular $M$-matrices. -/
theorem isNonsingularMMatrix_sub_one_iff {A : Matrix ι ι ℝ} :
    (A - 1).IsNonsingularMMatrix ↔
      IsUnit A ∧ A.IsNonsingularMMatrix ∧ (1 - A⁻¹).IsNonsingularMMatrix := by
  constructor
  · intro hSub
    have hA : A.IsNonsingularMMatrix := by
      have hrew : A = (A - 1) + Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hrew]
      exact hSub.add_diagonal (fun _ ↦ zero_le_one)
    have huA : IsUnit A := hA.isUnit
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp huA
    have hdetS : IsUnit (A - 1).det := (Matrix.isUnit_iff_isUnit_det (A - 1)).mp hSub.isUnit
    refine ⟨huA, hA, ?_⟩
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
    have hZ : (1 - A⁻¹).IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      intro i j hij
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub, neg_nonpos]
      exact hA.inv_nonneg i j
    have hprod : (1 - A⁻¹) * (A * (A - 1)⁻¹) = 1 := by
      calc (1 - A⁻¹) * (A * (A - 1)⁻¹)
          = ((1 - A⁻¹) * A) * (A - 1)⁻¹ := by rw [Matrix.mul_assoc]
        _ = (A - 1) * (A - 1)⁻¹ := by rw [sub_mul, one_mul, Matrix.nonsing_inv_mul A hdetA]
        _ = 1 := Matrix.mul_nonsing_inv (A - 1) hdetS
    have hinv_eq : (1 - A⁻¹)⁻¹ = 1 + (A - 1)⁻¹ := by
      rw [Matrix.inv_eq_right_inv hprod]
      calc A * (A - 1)⁻¹ = ((A - 1) + 1) * (A - 1)⁻¹ := by congr 1; abel
        _ = (A - 1) * (A - 1)⁻¹ + 1 * (A - 1)⁻¹ := add_mul _ _ _
        _ = 1 + (A - 1)⁻¹ := by rw [Matrix.mul_nonsing_inv (A - 1) hdetS, one_mul]
    refine ⟨hZ, isUnit_of_mul_eq_one_mat hprod, ?_⟩
    rw [hinv_eq, Matrix.isEntrywiseNonneg_iff]
    intro i j
    have h1 : (0 : ℝ) ≤ (1 : Matrix ι ι ℝ) i j := by
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]; exact zero_le_one
      · rw [Matrix.one_apply_ne hij]
    have h2 : 0 ≤ (A - 1)⁻¹ i j := hSub.inv_nonneg i j
    change 0 ≤ (1 : Matrix ι ι ℝ) i j + (A - 1)⁻¹ i j
    linarith
  · rintro ⟨huA, hA, hOneSub⟩
    have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp huA
    have hdetO : IsUnit (1 - A⁻¹).det := (Matrix.isUnit_iff_isUnit_det (1 - A⁻¹)).mp hOneSub.isUnit
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg]
    have hZ : (A - 1).IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      intro i j hij
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
      exact (Matrix.isZMatrix_iff.mp hA.isZMatrix) hij
    have hfac : A - 1 = A * (1 - A⁻¹) := by
      rw [mul_sub, mul_one, Matrix.mul_nonsing_inv A hdetA]
    have hprod : (A - 1) * ((1 - A⁻¹)⁻¹ * A⁻¹) = 1 := by
      rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - A⁻¹),
        Matrix.mul_nonsing_inv (1 - A⁻¹) hdetO, one_mul, Matrix.mul_nonsing_inv A hdetA]
    have hinv_eq : (A - 1)⁻¹ = (1 - A⁻¹)⁻¹ * A⁻¹ := Matrix.inv_eq_right_inv hprod
    refine ⟨hZ, isUnit_of_mul_eq_one_mat hprod, ?_⟩
    rw [hinv_eq, Matrix.isEntrywiseNonneg_iff]
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hOneSub.inv_nonneg i k) (hA.inv_nonneg k j)

end FanShift

/-! ### 5. Adjugate nonnegativity and $N_0$-matrix sign and irreducibility (`main.tex:169`) -/

section AdjugateAndN0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replacing column `i` of a matrix whose row `j` is `Pi.single i 1` by `Pi.single j 1`
preserves the determinant. -/
private theorem det_updateCol_piSingle_of_row_eq_piSingle {M : Matrix ι ι ℝ} {i j : ι}
    (hrow : ∀ c, M j c = (Pi.single i (1 : ℝ) : ι → ℝ) c) :
    (M.updateCol i (Pi.single j (1 : ℝ) : ι → ℝ)).det = M.det := by
  let L : Matrix ι ι ℝ :=
    1 - Matrix.of fun r c ↦ if r ≠ j ∧ c = j then M r i else 0
  have hLM : L * M = M.updateCol i (Pi.single j (1 : ℝ) : ι → ℝ) := by
    ext r c
    rw [Matrix.mul_apply, Matrix.updateCol_apply]
    have hLrow : ∀ k, L r k = (1 : Matrix ι ι ℝ) r k - (if r ≠ j ∧ k = j then M r i else 0) :=
      fun _ ↦ rfl
    simp_rw [hLrow, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k : ι, (1 : Matrix ι ι ℝ) r k * M k c = M r c := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    rw [h1]
    by_cases hrj : r = j
    · subst hrj
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
        sub_zero]
      by_cases hci : c = i
      · subst hci; simp [hrow c]
      · simp [hci]
    · have h2 : ∑ k : ι, (if r ≠ j ∧ k = j then M r i else 0) * M k c = M r i * M j c := by
        rw [Finset.sum_eq_single j]
        · simp [hrj]
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h2, hrow c]
      by_cases hci : c = i
      · subst hci; simp [hrj]
      · simp [hci]
  have hLdet : L.det = 1 := by
    have hzero : ∀ r ∉ ({j}ᶜ : Finset ι), ∀ c ∈ ({j}ᶜ : Finset ι), L r c = 0 := by
      intro r hr c hc
      have hrj : r = j := by simpa using hr
      have hcj : c ≠ j := by simpa using hc
      subst hrj
      simp [L, Matrix.one_apply_ne hcj.symm]
    rw [Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero hzero]
    have h1 : L.principalMinor {j}ᶜ = 1 := by
      rw [Matrix.principalMinor_def]
      have hsub : L.submatrix (Subtype.val : ({j}ᶜ : Finset ι) → ι) Subtype.val =
          (1 : Matrix ({j}ᶜ : Finset ι) ({j}ᶜ : Finset ι) ℝ) := by
        ext r c
        have hcne : (c : ι) ≠ j := Finset.notMem_singleton.mp (Finset.mem_compl.mp c.2)
        by_cases hrc : r = c
        · subst hrc; simp [L, hcne]
        · have hne : (r : ι) ≠ (c : ι) := fun h ↦ hrc (Subtype.ext h)
          simp [L, hrc, hne, hcne]
      rw [hsub, Matrix.det_one]
    have h2 : L.principalMinor ({j}ᶜ)ᶜ = 1 := by
      rw [compl_compl, Matrix.principalMinor_def]
      have hsub : L.submatrix (Subtype.val : ({j} : Finset ι) → ι) Subtype.val =
          (1 : Matrix ({j} : Finset ι) ({j} : Finset ι) ℝ) := by
        ext r c
        have hr : (r : ι) = j := Finset.mem_singleton.mp r.2
        have hc : (c : ι) = j := Finset.mem_singleton.mp c.2
        have hrc : r = c := Subtype.ext (hr.trans hc.symm)
        subst hrc
        simp [L, hr]
      rw [hsub, Matrix.det_one]
    rw [h1, h2, one_mul]
  rw [← hLM, Matrix.det_mul, hLdet, one_mul]

/-- If `A` is a $Z$-matrix, `i ≠ j`, and the complementary principal submatrix
`principalSubmatrix A ({i, j}ᶜ)` is an $M$-matrix, then `0 ≤ A.adjugate i j`. -/
theorem adjugate_apply_nonneg_of_isMMatrix_compl_pair {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) {i j : ι} (hij : i ≠ j)
    (hM : (principalSubmatrix A ({i, j} : Finset ι)ᶜ).IsMMatrix) :
    0 ≤ A.adjugate i j := by
  have hshift : ∀ ε : ℝ, 0 < ε → 0 ≤ (A + ε • (1 : Matrix ι ι ℝ)).adjugate i j := by
    intro ε hε
    let B : Matrix ι ι ℝ := A + ε • (1 : Matrix ι ι ℝ)
    let D : Matrix ι ι ℝ := Matrix.of fun r c ↦
      if r = j then (if c = j then 1 else 0)
      else if c = i then (if r = i then 1 else 0)
      else B r c
    have hDZ : D.IsZMatrix := by
      rw [Matrix.isZMatrix_iff]
      intro r c hrc
      by_cases hrj : r = j
      · subst hrj; simp [D, hrc.symm]
      · by_cases hci : c = i
        · subst hci; simp [D, hrj, hrc]
        · simp only [D, Matrix.of_apply, hrj, ↓reduceIte, hci, B, Matrix.add_apply,
            Matrix.smul_apply, Matrix.one_apply_ne hrc, smul_eq_mul, mul_zero, add_zero]
          exact (Matrix.isZMatrix_iff.mp hZ) hrc
    have hDP : D.IsPMatrix := by
      rw [Matrix.isPMatrix_iff]
      intro s _
      have hdrop_j : ∀ t : Finset ι, D.principalMinor t = D.principalMinor (t.erase j) := by
        intro t
        by_cases hj : j ∈ t
        · let s' : Finset t := {⟨j, hj⟩}ᶜ
          have hzero : ∀ r ∉ s', ∀ c ∈ s',
              (D.submatrix (Subtype.val : t → ι) Subtype.val) r c = 0 := by
            intro r hr c hc
            have hrj : r = ⟨j, hj⟩ := by simpa [s'] using hr
            have hcj : c ≠ ⟨j, hj⟩ := by simpa [s'] using hc
            have hcj' : (c : ι) ≠ j := fun h ↦ hcj (Subtype.ext h)
            subst hrj
            simp [D, hcj']
          rw [Matrix.principalMinor_def,
            Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero hzero]
          have h1 : (D.submatrix (Subtype.val : t → ι) Subtype.val).principalMinor s' =
              D.principalMinor (t.erase j) := by
            rw [← principalSubmatrix_def, principalMinor_principalSubmatrix]
            congr 1
            ext x
            simp only [s', Finset.mem_map, Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨y, hyt⟩, hne, rfl⟩
              exact ⟨fun h ↦ hne (Subtype.ext h), hyt⟩
            · rintro ⟨hxj, hxt⟩
              exact ⟨⟨x, hxt⟩, fun h ↦ hxj (congrArg Subtype.val h), rfl⟩
          have h2 : (D.submatrix (Subtype.val : t → ι) Subtype.val).principalMinor s'ᶜ = 1 := by
            simp only [s', compl_compl, Matrix.principalMinor_def]
            have hsub : ((D.submatrix (Subtype.val : t → ι) Subtype.val).submatrix
                (Subtype.val : ({⟨j, hj⟩} : Finset t) → t) Subtype.val) =
                (1 : Matrix ({⟨j, hj⟩} : Finset t) ({⟨j, hj⟩} : Finset t) ℝ) := by
              ext r c
              have hr : r.1 = ⟨j, hj⟩ := Finset.mem_singleton.mp r.2
              have hc : c.1 = ⟨j, hj⟩ := Finset.mem_singleton.mp c.2
              have hrc : r = c := Subtype.ext (hr.trans hc.symm)
              subst hrc
              simp [D, hr]
            rw [hsub, Matrix.det_one]
          rw [h1, h2, mul_one]
        · rw [Finset.erase_eq_of_notMem hj]
      have hdrop_i : ∀ t : Finset ι, j ∉ t → D.principalMinor t = D.principalMinor (t.erase i) := by
        intro t hjt
        by_cases hi : i ∈ t
        · let s' : Finset t := {⟨i, hi⟩}
          have hzero : ∀ r ∉ s', ∀ c ∈ s',
              (D.submatrix (Subtype.val : t → ι) Subtype.val) r c = 0 := by
            intro r hr c hc
            have hri : r ≠ ⟨i, hi⟩ := by simpa [s'] using hr
            have hci : c = ⟨i, hi⟩ := by simpa [s'] using hc
            have hri' : (r : ι) ≠ i := fun h ↦ hri (Subtype.ext h)
            have hrj' : (r : ι) ≠ j := fun h ↦ hjt (h ▸ r.2)
            subst hci
            simp [D, hrj', hri']
          rw [Matrix.principalMinor_def,
            Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero hzero]
          have h1 : (D.submatrix (Subtype.val : t → ι) Subtype.val).principalMinor s' = 1 := by
            rw [Matrix.principalMinor_def]
            have hsub : ((D.submatrix (Subtype.val : t → ι) Subtype.val).submatrix
                (Subtype.val : s' → t) Subtype.val) = (1 : Matrix s' s' ℝ) := by
              ext r c
              have hr : r.1 = ⟨i, hi⟩ := Finset.mem_singleton.mp r.2
              have hc : c.1 = ⟨i, hi⟩ := Finset.mem_singleton.mp c.2
              have hrc : r = c := Subtype.ext (hr.trans hc.symm)
              subst hrc
              simp [D, hr, hij]
            rw [hsub, Matrix.det_one]
          have h2 : (D.submatrix (Subtype.val : t → ι) Subtype.val).principalMinor s'ᶜ =
              D.principalMinor (t.erase i) := by
            rw [← principalSubmatrix_def, principalMinor_principalSubmatrix]
            congr 1
            ext x
            simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase,
              s', Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨y, hyt⟩, hne, rfl⟩
              exact ⟨fun h ↦ hne (Subtype.ext h), hyt⟩
            · rintro ⟨hxi, hxt⟩
              exact ⟨⟨x, hxt⟩, fun h ↦ hxi (congrArg Subtype.val h), rfl⟩
          rw [h1, h2, one_mul]
        · rw [Finset.erase_eq_of_notMem hi]
      rw [hdrop_j s, hdrop_i (s.erase j) (Finset.notMem_erase j s)]
      set u : Finset ι := (s.erase j).erase i
      have hu_sub : u ⊆ ({i, j} : Finset ι)ᶜ := by
        intro x hx
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        exact ⟨hx1.1, hx2.1⟩
      have hDu : D.principalMinor u = B.principalMinor u := by
        rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
        congr 1
        ext r c
        have hr := hu_sub r.2
        have hc := hu_sub c.2
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr hc
        simp [D, hr.2, hc.1]
      rw [hDu]
      rcases u.eq_empty_or_nonempty with h_empty | h_ne
      · rw [h_empty, Matrix.principalMinor_empty]; exact zero_lt_one
      · have hBM : (principalSubmatrix B ({i, j} : Finset ι)ᶜ).IsNonsingularMMatrix := by
          rw [principalSubmatrix_add_smul_one]
          exact (Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2 ε hε
        let u' : Finset (({i, j} : Finset ι)ᶜ : Finset ι) := Finset.univ.filter fun x ↦ x.1 ∈ u
        have hu'_ne : u'.Nonempty := by
          obtain ⟨x, hx⟩ := h_ne
          exact ⟨⟨x, hu_sub hx⟩, by simp [u', hx]⟩
        have hpos := hBM.isPMatrix.principalMinor_pos hu'_ne
        have heq : (principalSubmatrix B ({i, j} : Finset ι)ᶜ).principalMinor u' =
            B.principalMinor u := by
          rw [principalMinor_principalSubmatrix]
          congr 1
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, u',
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, hu_sub hx⟩, hx, rfl⟩
        rwa [heq] at hpos
    have hDM : D.IsNonsingularMMatrix :=
      Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hDZ, hDP⟩
    have hDadj_nn : 0 ≤ D.adjugate i j := by
      have hdet_pos : 0 < D.det := hDM.det_pos
      have hinv_nn : 0 ≤ D⁻¹ i j := hDM.inv_nonneg i j
      have hinv_eq : D⁻¹ i j = D.det⁻¹ * D.adjugate i j := by
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
        simp [Ring.inverse_eq_inv']
      have hmul : 0 ≤ D.det * (D.det⁻¹ * D.adjugate i j) :=
        mul_nonneg hdet_pos.le (hinv_eq ▸ hinv_nn)
      rwa [← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul] at hmul
    have hadj_eq : D.adjugate i j = B.adjugate i j := by
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
      conv_lhs =>
        rw [← det_updateCol_piSingle_of_row_eq_piSingle (i := i) (j := j) (fun c ↦ by simp)]
      conv_rhs =>
        rw [← det_updateCol_piSingle_of_row_eq_piSingle (i := i) (j := j) (fun c ↦ by simp)]
      congr 1
      ext r c
      by_cases hci : c = i
      · subst hci; simp
      · by_cases hrj : r = j
        · subst hrj; simp [hci]
        · simp [D, hrj, hci]
    rwa [← hadj_eq]
  have hcont : Continuous fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).adjugate i j := by
    simp_rw [Matrix.adjugate_apply]
    refine Continuous.matrix_det ?_
    refine continuous_matrix fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp only [Matrix.updateRow_self]; exact continuous_const
    · simp only [Matrix.updateRow_ne hrj, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
  have hlim : Tendsto (fun t : ℝ ↦ (A + t • (1 : Matrix ι ι ℝ)).adjugate i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (A.adjugate i j)) := by
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hshift t ht)

/-- Section 2 (`main.tex:169`): every $N_0$-matrix has entrywise nonnegative adjugate. -/
theorem IsN0Matrix.adjugate_nonneg {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) (i j : ι) :
    0 ≤ A.adjugate i j := by
  obtain ⟨hZ, _, hsub⟩ := isN0Matrix_iff.mp hA
  by_cases hij : i = j
  · subst hij
    have hdiag : A.adjugate i i = A.principalMinor {i}ᶜ := by
      have hupd : (A.updateRow i (Pi.single i (1 : ℝ))).det = A.principalMinor {i}ᶜ := by
        let M := A.updateRow i (Pi.single i (1 : ℝ))
        have hzero : ∀ r ∉ ({i}ᶜ : Finset ι), ∀ c ∈ ({i}ᶜ : Finset ι), M r c = 0 := by
          intro r hr c hc
          have hri : r = i := by simpa using hr
          have hci : c ≠ i := by simpa using hc
          subst hri
          simp [M, hci]
        rw [Matrix.det_eq_principalMinor_mul_principalMinor_compl_of_block_zero hzero]
        have hm1 : M.principalMinor {i}ᶜ = A.principalMinor {i}ᶜ := by
          rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
          congr 1; ext r c
          have hri : (r : ι) ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp r.2)
          simp [M, hri]
        have hm2 : M.principalMinor ({i}ᶜ)ᶜ = 1 := by
          rw [compl_compl, Matrix.principalMinor_def]
          have hsub1 : M.submatrix (Subtype.val : ({i} : Finset ι) → ι) Subtype.val =
              (1 : Matrix ({i} : Finset ι) ({i} : Finset ι) ℝ) := by
            ext r c
            have hr : (r : ι) = i := Finset.mem_singleton.mp r.2
            have hc : (c : ι) = i := Finset.mem_singleton.mp c.2
            have hrc : r = c := Subtype.ext (hr.trans hc.symm)
            subst hrc
            simp [M, hr]
          rw [hsub1, Matrix.det_one]
        rw [hm1, hm2, mul_one]
      rw [Matrix.adjugate_apply, hupd]
    rw [hdiag, ← det_principalSubmatrix]
    have hne : ({i}ᶜ : Finset ι) ≠ Finset.univ := by
      intro h
      have := Finset.mem_univ i
      rw [← h] at this
      simp at this
    exact (hsub {i}ᶜ hne).det_nonneg
  · have hne : ({i, j}ᶜ : Finset ι) ≠ Finset.univ := by
      intro h
      have := Finset.mem_univ i
      rw [← h] at this
      simp at this
    exact adjugate_apply_nonneg_of_isMMatrix_compl_pair hZ hij (hsub {i, j}ᶜ hne)

/-- Section 2 (`main.tex:169`): every $N_0$-matrix has entrywise nonpositive inverse. -/
theorem IsN0Matrix.inv_nonpos {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) (i j : ι) :
    A⁻¹ i j ≤ 0 := by
  have hdet : A.det < 0 := (isN0Matrix_iff.mp hA).2.1
  have hadj : 0 ≤ A.adjugate i j := hA.adjugate_nonneg i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  simp only [Ring.inverse_eq_inv']
  exact mul_nonpos_of_nonpos_of_nonneg (_root_.inv_nonpos.mpr hdet.le) hadj

/-- Section 2 (`main.tex:169`): every $N_0$-matrix is block-irreducible. -/
theorem IsN0Matrix.isBlockIrreducible {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) :
    A.IsBlockIrreducible := by
  obtain ⟨_, hdet, hsub⟩ := isN0Matrix_iff.mp hA
  rw [Matrix.isBlockIrreducible_iff]
  refine ⟨hA.nonempty, fun hred ↦ ?_⟩
  obtain ⟨s, hs_ne, hs_univ, hprod⟩ :=
    hred.exists_det_eq_principalMinor_mul_principalMinor_compl
  have hsc_univ : sᶜ ≠ Finset.univ := by
    intro h
    obtain ⟨x, hx⟩ := hs_ne
    have : x ∈ sᶜ := h.symm ▸ Finset.mem_univ x
    exact (Finset.mem_compl.mp this) hx
  have h1 : 0 ≤ A.principalMinor s := by
    rw [← det_principalSubmatrix]; exact (hsub s hs_univ).det_nonneg
  have h2 : 0 ≤ A.principalMinor sᶜ := by
    rw [← det_principalSubmatrix]; exact (hsub sᶜ hsc_univ).det_nonneg
  have hnn : 0 ≤ A.det := hprod ▸ mul_nonneg h1 h2
  linarith

end AdjugateAndN0

end Papers.arxiv_2305_05547
