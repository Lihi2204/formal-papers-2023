module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794,
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2305_19794.GeneralLinearGroup
public import TauCeti.Geometry.Lie.Functor
import PaperLib.Analysis.Matrix.RealExponential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.FinCases

/-!
# Connected Identity Component, Affine Monoid, and Non-Square General Linear Group

Formalizes Section 7.1 (labeled Section 9 in `DKSTP-2.tex`,
lines 2506–2582 and Figure `Fig. 8.1` lines 2637–2660) of Daizhan Cheng, *From DK-STP to
Non-square General Linear Algebras and General Linear Groups*, `arXiv:2305.19794v2`, under standard
Lean axioms.

## Main declarations

* `circleUnitsPosSet`, `isPathConnected_circleUnitsPosSet`,
  `connectedComponentIn_circleUnitsSet_zero`, `exists_neg_det_circleUnitsSet`: exact
  identification of the identity connected component `M^0_{m\times n, +}` of `M^0_{m\times n}` and
  disconnectedness of `M^0_{m\times n}` when `1 \le m, 1 \le n`.
* `CircleUnitsPos`, `CircleUnitsPos.range_toCircleUnits_eq_connectedComponent`,
  `AffineCircleMonoid`, `AffineCircleMonoid.piMonoidEquiv`: connected Lie group `g^0_{m\times n}`
  and affine monoid `g^a_{m\times n} = \pi(g_{m\times n})`.
* `NonSquareGL`, `NonSquareGL.piEquiv`, `NonSquareGL.piDiffeomorph`, `NonSquareGL.piMorphism`,
  `NonSquareGL.Exp`, `NonSquareGL.Exp_eq_piEquiv_circleExpPos`: the non-square general linear Lie
  group `\mathrm{GL}(m\times n, \mathbb{R})`, isomorphism `\pi`, commutative triangle
  `\mathrm{Exp} = \pi \circ E_0` (`Fig. 8.1`), smoothness, and range vs.
  two-exponential generation.
* `NonSquareGL.conj_coordMatrix`, `circleMul_conj_eq`: explicit conjugation identity in
  `\mathrm{GL}(m\times n, \mathbb{R})`.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open scoped ContDiff Manifold Topology

/-! ### 1. Positive-determinant identity component of `M^0_{m×n}` -/

section PosDetComponent

private lemma continuous_finset_sum_real {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_real {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_det_one_add_sqRestrict (m n : ℕ) :
    Continuous fun A : Fin m → Fin n → ℝ ↦ (1 + sqRestrict (Matrix.of A)).det := by
  have hM : Continuous fun A : Fin m → Fin n → ℝ ↦
      fun i j ↦ (1 + sqRestrict (Matrix.of A)) i j := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.add_apply, Matrix.one_apply, sqRestrict_def, Matrix.mul_apply,
      Matrix.of_apply]
    refine continuous_const.add (continuous_finset_sum_real _ _ fun l _ ↦ ?_)
    have hfl : Continuous fun A : Fin m → Fin n → ℝ ↦ A i l :=
      (continuous_apply l).comp (continuous_apply i)
    exact hfl.mul continuous_const
  have hdet : Continuous fun M : Fin m → Fin m → ℝ ↦ (Matrix.of M).det := by
    have hfun : (fun M : Fin m → Fin m → ℝ ↦ (Matrix.of M).det) =
        fun M ↦ ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M (σ i) i := by
      ext M; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    refine continuous_finset_sum_real _ _ fun σ _ ↦ continuous_const.mul ?_
    exact continuous_finset_prod_real Finset.univ _ fun i _ ↦
      (continuous_apply i).comp (continuous_apply (σ i))
  exact hdet.comp hM

/-- Open positive-determinant subset
`{A \in M_{m\times n}(\mathbb{R}) \mid \det(I_m + \Pi_A) > 0}`. -/
def circleUnitsPosSet (m n : ℕ) : Set (Fin m → Fin n → ℝ) :=
  {A | 0 < (1 + sqRestrict (Matrix.of A)).det}

theorem mem_circleUnitsPosSet_iff {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    A ∈ circleUnitsPosSet m n ↔ 0 < (1 + sqRestrict (Matrix.of A)).det := Iff.rfl

theorem zero_mem_circleUnitsPosSet (m n : ℕ) :
    (0 : Fin m → Fin n → ℝ) ∈ circleUnitsPosSet m n := by
  have h0 : Matrix.of (0 : Fin m → Fin n → ℝ) = 0 := Matrix.ext fun _ _ ↦ rfl
  simp [circleUnitsPosSet, h0]

theorem circleUnitsPosSet_subset_circleUnitsSet (m n : ℕ) :
    circleUnitsPosSet m n ⊆ circleUnitsSet m n := by
  intro A h
  rw [mem_circleUnitsPosSet_iff] at h
  rw [mem_circleUnitsSet_iff]
  exact h.ne'

theorem isOpen_circleUnitsPosSet (m n : ℕ) : IsOpen (circleUnitsPosSet m n) :=
  isOpen_lt continuous_const (continuous_det_one_add_sqRestrict m n)

/-- Path-connectedness of `circleUnitsPosSet m n` for all `m, n : ℕ`. -/
theorem isPathConnected_circleUnitsPosSet (m n : ℕ) :
    IsPathConnected (circleUnitsPosSet m n) := by
  refine ⟨0, zero_mem_circleUnitsPosSet m n, fun A hA ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hA0 : A = 0 := Subsingleton.elim _ _
    subst hA0
    exact JoinedIn.refl (zero_mem_circleUnitsPosSet 0 n)
  by_cases hn0 : n = 0
  · subst hn0
    have hA0 : A = 0 := Subsingleton.elim _ _
    subst hA0
    exact JoinedIn.refl (zero_mem_circleUnitsPosSet m 0)
  have : NeZero m := ⟨hm0⟩
  have : NeZero n := ⟨hn0⟩
  rcases le_total m n with hmn | hnm
  · obtain ⟨u, hu⟩ := isUnit_bridgeLeft_mul_self_of_le (F := ℝ) hmn
    let R : Matrix (Fin m) (Fin n) ℝ :=
      ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) * bridgeLeft m n ℝ
    have hR : sqRestrict R = 1 := by
      rw [sqRestrict_def, Matrix.mul_assoc, ← hu]
      exact u.inv_mul
    let M : Matrix (Fin m) (Fin m) ℝ := 1 + sqRestrict (Matrix.of A)
    obtain ⟨γ, hγ⟩ := (Matrix.isPathConnected_posDet (ι := Fin m)).joinedIn
      (1 : Matrix (Fin m) (Fin m) ℝ) (by simp) M hA
    let Q : unitInterval → Matrix (Fin m) (Fin n) ℝ := fun t ↦
      (t : ℝ) • (Matrix.of A - sqRestrict (Matrix.of A) * R) + (γ t - 1) * R
    let P : unitInterval → Fin m → Fin n → ℝ := fun t i j ↦ Q t i j
    refine ⟨⟨⟨P, ?_⟩, ?_, ?_⟩, fun t ↦ ?_⟩
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [P, Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.sub_apply]
      refine (continuous_subtype_val.mul continuous_const).add ?_
      refine continuous_finset_sum_real _ _ fun k _ ↦ ?_
      exact ((((continuous_apply k).comp (continuous_apply i)).comp γ.continuous).sub
        continuous_const).mul continuous_const
    · ext i j
      simp only [P, Q, Set.Icc.coe_zero, zero_smul, γ.source, sub_self, Matrix.zero_mul,
        add_zero, Matrix.zero_apply, Pi.zero_apply]
    · ext i j
      simp only [P, Q, Set.Icc.coe_one, one_smul, γ.target, M, add_sub_cancel_left,
        Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply]
      ring
    · have hmat : Matrix.of (P t) = Q t := Matrix.ext fun _ _ ↦ rfl
      have hsq : 1 + sqRestrict (Matrix.of (P t)) = γ t := by
        rw [hmat]
        dsimp only [Q]
        have hA_R : sqRestrict (sqRestrict (Matrix.of A) * R) = sqRestrict (Matrix.of A) := by
          rw [sqRestrict_def, Matrix.mul_assoc, ← sqRestrict_def, hR, Matrix.mul_one]
        have hγ_R : sqRestrict ((γ t - 1) * R) = γ t - 1 := by
          rw [sqRestrict_def, Matrix.mul_assoc, ← sqRestrict_def, hR, Matrix.mul_one]
        rw [sqRestrict_add, sqRestrict_smul, sqRestrict_sub, hA_R, hγ_R, sub_self, smul_zero,
          zero_add, add_sub_cancel]
      change 0 < (1 + sqRestrict (Matrix.of (P t))).det
      rw [hsq]
      exact hγ t
  · obtain ⟨v, hv⟩ := isUnit_bridgeLeft_mul_self_of_ge (F := ℝ) hnm
    let L : Matrix (Fin m) (Fin n) ℝ :=
      bridgeLeft m n ℝ * ((v⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)
    have hL : bridgeLeft n m ℝ * L = 1 := by
      rw [← Matrix.mul_assoc, ← hv]
      exact v.mul_inv
    let N : Matrix (Fin n) (Fin n) ℝ := 1 + bridgeLeft n m ℝ * Matrix.of A
    have hN : 0 < N.det := by
      have hdet : (1 + sqRestrict (Matrix.of A)).det = N.det := by
        simpa [sqRestrict_def, N] using
          Matrix.det_one_add_mul_comm (Matrix.of A) (bridgeLeft n m ℝ)
      rwa [← hdet]
    obtain ⟨γ, hγ⟩ := (Matrix.isPathConnected_posDet (ι := Fin n)).joinedIn
      (1 : Matrix (Fin n) (Fin n) ℝ) (by simp) N hN
    let Q : unitInterval → Matrix (Fin m) (Fin n) ℝ := fun t ↦
      (t : ℝ) • (Matrix.of A - L * (bridgeLeft n m ℝ * Matrix.of A)) + L * (γ t - 1)
    let P : unitInterval → Fin m → Fin n → ℝ := fun t i j ↦ Q t i j
    refine ⟨⟨⟨P, ?_⟩, ?_, ?_⟩, fun t ↦ ?_⟩
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      simp only [P, Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.sub_apply]
      refine (continuous_subtype_val.mul continuous_const).add ?_
      refine continuous_finset_sum_real _ _ fun k _ ↦ ?_
      exact continuous_const.mul
        ((((continuous_apply j).comp (continuous_apply k)).comp γ.continuous).sub
          continuous_const)
    · ext i j
      simp only [P, Q, Set.Icc.coe_zero, zero_smul, γ.source, sub_self, Matrix.mul_zero,
        add_zero, Matrix.zero_apply, Pi.zero_apply]
    · ext i j
      simp only [P, Q, Set.Icc.coe_one, one_smul, γ.target, N, add_sub_cancel_left,
        Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply]
      ring
    · have hmat : Matrix.of (P t) = Q t := Matrix.ext fun _ _ ↦ rfl
      have hprod : 1 + bridgeLeft n m ℝ * Matrix.of (P t) = γ t := by
        rw [hmat]
        dsimp only [Q]
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, hL,
          Matrix.one_mul, sub_self, smul_zero, zero_add, ← Matrix.mul_assoc, hL, Matrix.one_mul,
          add_sub_cancel]
      have hdet : (1 + sqRestrict (Matrix.of (P t))).det = (γ t).det := by
        rw [sqRestrict_def, Matrix.det_one_add_mul_comm, hprod]
      change 0 < (1 + sqRestrict (Matrix.of (P t))).det
      rw [hdet]
      exact hγ t

/-- Exact identification of the connected component of `0` in `M^0_{m\times n}` with
`circleUnitsPosSet m n`. -/
theorem connectedComponentIn_circleUnitsSet_zero (m n : ℕ) :
    connectedComponentIn (circleUnitsSet m n) 0 = circleUnitsPosSet m n := by
  apply Set.Subset.antisymm
  · have hopen_pos : IsOpen (circleUnitsPosSet m n) := isOpen_circleUnitsPosSet m n
    have hopen_neg : IsOpen {A : Fin m → Fin n → ℝ | (1 + sqRestrict (Matrix.of A)).det < 0} :=
      isOpen_lt (continuous_det_one_add_sqRestrict m n) continuous_const
    have hsub : connectedComponentIn (circleUnitsSet m n) 0 ⊆
        circleUnitsPosSet m n ∪ {A | (1 + sqRestrict (Matrix.of A)).det < 0} := by
      refine (connectedComponentIn_subset _ _).trans fun A hA ↦ ?_
      rw [mem_circleUnitsSet_iff] at hA
      rcases lt_or_gt_of_ne hA with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
    have hne : (connectedComponentIn (circleUnitsSet m n) 0 ∩ circleUnitsPosSet m n).Nonempty :=
      ⟨0, mem_connectedComponentIn (zero_mem_circleUnitsSet m n), zero_mem_circleUnitsPosSet m n⟩
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen_pos hopen_neg
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ ?_) hsub hne
    rw [mem_circleUnitsPosSet_iff] at h1
    exact lt_asymm h1 h2
  · exact (isPathConnected_circleUnitsPosSet
      m n).isConnected.isPreconnected.subset_connectedComponentIn
      (zero_mem_circleUnitsPosSet m n) (circleUnitsPosSet_subset_circleUnitsSet m n)

/-- Whenever `1 ≤ m` and `1 ≤ n`, `M^0_{m\times n}` contains an element with negative determinant
`\det(I_m + \Pi_A) = -1 < 0`, so `M^0_{m\times n}` has two connected components. -/
theorem exists_neg_det_circleUnitsSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ A : Fin m → Fin n → ℝ, A ∈ circleUnitsSet m n ∧ A ∉ circleUnitsPosSet m n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rcases le_total m n with hmn | hnm
  · obtain ⟨u, hu⟩ := isUnit_bridgeLeft_mul_self_of_le (F := ℝ) hmn
    let R : Matrix (Fin m) (Fin n) ℝ :=
      ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) * bridgeLeft m n ℝ
    have hR : sqRestrict R = 1 := by
      rw [sqRestrict_def, Matrix.mul_assoc, ← hu]; exact u.inv_mul
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.reflectDiag ⟨0, hm⟩
    let A : Matrix (Fin m) (Fin n) ℝ := (D - 1) * R
    have h1A : 1 + sqRestrict A = D := by
      rw [sqRestrict_def, show A = (D - 1) * R from rfl, Matrix.mul_assoc, ← sqRestrict_def,
        hR, Matrix.mul_one, add_sub_cancel]
    have hdet : (1 + sqRestrict (Matrix.of fun i j ↦ A i j)).det = -1 := by
      have heq : (Matrix.of fun i j ↦ A i j) = A := Matrix.ext fun _ _ ↦ rfl
      rw [heq, h1A, Matrix.det_reflectDiag]
    refine ⟨fun i j ↦ A i j, ?_, ?_⟩
    · rw [mem_circleUnitsSet_iff, hdet]; norm_num
    · rw [mem_circleUnitsPosSet_iff, hdet]; norm_num
  · obtain ⟨v, hv⟩ := isUnit_bridgeLeft_mul_self_of_ge (F := ℝ) hnm
    let L : Matrix (Fin m) (Fin n) ℝ :=
      bridgeLeft m n ℝ * ((v⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)
    have hL : bridgeLeft n m ℝ * L = 1 := by
      rw [← Matrix.mul_assoc, ← hv]; exact v.mul_inv
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.reflectDiag ⟨0, hn⟩
    let A : Matrix (Fin m) (Fin n) ℝ := L * (D - 1)
    have hdet : (1 + sqRestrict (Matrix.of fun i j ↦ A i j)).det = -1 := by
      have heq : (Matrix.of fun i j ↦ A i j) = A := Matrix.ext fun _ _ ↦ rfl
      rw [heq, sqRestrict_def, Matrix.det_one_add_mul_comm]
      have hprod : 1 + bridgeLeft n m ℝ * A = D := by
        rw [show A = L * (D - 1) from rfl, ← Matrix.mul_assoc, hL, Matrix.one_mul,
          add_sub_cancel]
      rw [hprod, Matrix.det_reflectDiag]
    refine ⟨fun i j ↦ A i j, ?_, ?_⟩
    · rw [mem_circleUnitsSet_iff, hdet]; norm_num
    · rw [mem_circleUnitsPosSet_iff, hdet]; norm_num

end PosDetComponent

/-! ### 2. Connected Lie group `g^0_{m×n}` (`CircleUnitsPos`) and affine monoid `g^a_{m×n}` -/

section CircleUnitsPosAndAffine

/-- The connected identity component `g^0_{m\times n}` of `M^0_{m\times n}`, consisting of
`A \in M_{m\times n}(\mathbb{R})` with `\det(I_m + \Pi_A) > 0` (`(9.10)` repaired). -/
@[ext] structure CircleUnitsPos (m n : ℕ) where
  /-- Underlying `m × n` real matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- Positive-determinant invariant `\det(I_m + \Pi_A) > 0`. -/
  det_pos : 0 < (1 + sqRestrict toMatrix).det

theorem CircleUnitsPos.toMatrix_injective (m n : ℕ) :
    Function.Injective
      (CircleUnitsPos.toMatrix : CircleUnitsPos m n → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ h ↦ CircleUnitsPos.ext h

/-- Coordinate map from `CircleUnitsPos m n` to `Fin m → Fin n → ℝ`. -/
def CircleUnitsPos.coord {m n : ℕ} (A : CircleUnitsPos m n) : Fin m → Fin n → ℝ :=
  fun i j ↦ A.toMatrix i j

theorem CircleUnitsPos.coord_def {m n : ℕ} (A : CircleUnitsPos m n) :
    A.coord = fun i j ↦ A.toMatrix i j := by rfl

@[simp, grind =] theorem CircleUnitsPos.coord_apply {m n : ℕ} (A : CircleUnitsPos m n)
    (i : Fin m) (j : Fin n) : A.coord i j = A.toMatrix i j := by rfl

theorem CircleUnitsPos.coord_injective (m n : ℕ) :
    Function.Injective (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) :=
  fun _ _ h ↦ CircleUnitsPos.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)

noncomputable instance (m n : ℕ) : Group (CircleUnitsPos m n) where
  one := ⟨0, by simp [sqRestrict_zero]⟩
  mul A B := ⟨circleMul A.toMatrix B.toMatrix, by
    rw [one_add_sqRestrict_circleMul, Matrix.det_mul]
    exact mul_pos A.det_pos B.det_pos⟩
  inv A := ⟨circleInv A.toMatrix, by
    have hu : IsUnit (1 + sqRestrict A.toMatrix) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr A.det_pos.ne')
    have hmul : (1 + sqRestrict A.toMatrix) * (1 + sqRestrict (circleInv A.toMatrix)) = 1 := by
      rw [← one_add_sqRestrict_circleMul, circleMul_circleInv_of_isUnit hu, sqRestrict_zero,
        add_zero]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    have hinv : (1 + sqRestrict (circleInv A.toMatrix)).det =
        (1 + sqRestrict A.toMatrix).det⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [hinv]
    exact inv_pos.mpr A.det_pos⟩
  mul_assoc _ _ _ := CircleUnitsPos.ext (circleMul_assoc _ _ _)
  one_mul _ := CircleUnitsPos.ext (zero_circleMul _)
  mul_one _ := CircleUnitsPos.ext (circleMul_zero _)
  inv_mul_cancel A := CircleUnitsPos.ext <| circleInv_circleMul_of_isUnit <|
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr A.det_pos.ne')

instance (m n : ℕ) : Nonempty (CircleUnitsPos m n) := ⟨1⟩

@[simp, grind =] theorem CircleUnitsPos.toMatrix_one {m n : ℕ} :
    (1 : CircleUnitsPos m n).toMatrix = 0 := by rfl

@[simp, grind =] theorem CircleUnitsPos.toMatrix_mul {m n : ℕ} (A B : CircleUnitsPos m n) :
    (A * B).toMatrix = circleMul A.toMatrix B.toMatrix := by rfl

@[simp, grind =] theorem CircleUnitsPos.toMatrix_inv {m n : ℕ} (A : CircleUnitsPos m n) :
    (A⁻¹).toMatrix = circleInv A.toMatrix := by rfl

/-- Canonical monoid inclusion `CircleUnitsPos m n →* CircleUnits m n`. -/
def CircleUnitsPos.toCircleUnits {m n : ℕ} : CircleUnitsPos m n →* CircleUnits m n where
  toFun A := ⟨A.toMatrix, A.det_pos.ne'⟩
  map_one' := CircleUnits.ext rfl
  map_mul' _ _ := CircleUnits.ext rfl

@[simp, grind =] theorem CircleUnitsPos.toMatrix_toCircleUnits {m n : ℕ}
    (A : CircleUnitsPos m n) : (A.toCircleUnits).toMatrix = A.toMatrix := by rfl

@[simp, grind =] theorem CircleUnitsPos.coord_toCircleUnits {m n : ℕ} (A : CircleUnitsPos m n) :
    (A.toCircleUnits).coord = A.coord := by
  ext i j; simp [CircleUnits.coord_apply, CircleUnitsPos.coord_apply]

theorem CircleUnitsPos.toCircleUnits_injective (m n : ℕ) :
    Function.Injective (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) :=
  fun _ _ h ↦ CircleUnitsPos.ext (congrArg CircleUnits.toMatrix h)

instance (m n : ℕ) : TopologicalSpace (CircleUnitsPos m n) :=
  TopologicalSpace.induced CircleUnitsPos.coord inferInstance

instance (m n : ℕ) : T2Space (CircleUnitsPos m n) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, CircleUnitsPos.coord_injective m n⟩

private noncomputable def circleUnitsPosHomeomorphSet (m n : ℕ) :
    CircleUnitsPos m n ≃ₜ circleUnitsPosSet m n where
  toFun A := ⟨A.coord, by
    have h : Matrix.of A.coord = A.toMatrix := Matrix.ext fun i j ↦ A.coord_apply i j
    rw [mem_circleUnitsPosSet_iff, h]
    exact A.det_pos⟩
  invFun A := ⟨Matrix.of A.1, A.2⟩
  left_inv A := CircleUnitsPos.ext (Matrix.ext fun i j ↦ (A.coord_apply i j).symm)
  right_inv A := Subtype.ext (funext fun i ↦ funext fun j ↦
    CircleUnitsPos.coord_apply (⟨Matrix.of A.1, A.2⟩ : CircleUnitsPos m n) i j)
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr <| by
    change Continuous fun A : circleUnitsPosSet m n ↦
      (⟨Matrix.of A.1, A.2⟩ : CircleUnitsPos m n).coord
    have heq : (fun A : circleUnitsPosSet m n ↦
        (⟨Matrix.of A.1, A.2⟩ : CircleUnitsPos m n).coord) = Subtype.val := by
      funext A; ext i j
      exact CircleUnitsPos.coord_apply (⟨Matrix.of A.1, A.2⟩ : CircleUnitsPos m n) i j
    rw [heq]; exact continuous_subtype_val

/-- Open embedding of `CircleUnitsPos m n` into `Fin m → Fin n → ℝ`. -/
theorem CircleUnitsPos.isOpenEmbedding_coord (m n : ℕ) :
    Topology.IsOpenEmbedding (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) := by
  have hcomp : (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) =
      Subtype.val ∘ (circleUnitsPosHomeomorphSet m n :
        CircleUnitsPos m n → circleUnitsPosSet m n) := by
    funext A; rfl
  rw [hcomp]
  exact (isOpen_circleUnitsPosSet m n).isOpenEmbedding_subtypeVal.comp
    (circleUnitsPosHomeomorphSet m n).isOpenEmbedding

noncomputable instance (m n : ℕ) : ChartedSpace (Fin m → Fin n → ℝ) (CircleUnitsPos m n) :=
  (CircleUnitsPos.isOpenEmbedding_coord m n).singletonChartedSpace

noncomputable instance (m n : ℕ) :
    IsManifold 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (CircleUnitsPos m n) :=
  (CircleUnitsPos.isOpenEmbedding_coord m n).isManifold_singleton

theorem CircleUnitsPos.contMDiff_coord (m n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
      (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) :=
  contMDiff_isOpenEmbedding (CircleUnitsPos.isOpenEmbedding_coord m n)

private lemma CircleUnitsPos.comp_coord_toCircleUnits (m n : ℕ) :
    (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ∘
      (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) =
      CircleUnitsPos.coord :=
  funext CircleUnitsPos.coord_toCircleUnits

private lemma CircleUnitsPos.continuous_toCircleUnits (m n : ℕ) :
    Continuous (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) := by
  rw [(CircleUnits.isOpenEmbedding_coord m n).isEmbedding.continuous_iff,
    CircleUnitsPos.comp_coord_toCircleUnits]
  exact (CircleUnitsPos.isOpenEmbedding_coord m n).continuous

theorem CircleUnitsPos.isEmbedding_toCircleUnits (m n : ℕ) :
    Topology.IsEmbedding
      (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) := by
  exact Topology.IsEmbedding.of_comp (CircleUnitsPos.continuous_toCircleUnits m n)
    (CircleUnits.isOpenEmbedding_coord m n).continuous
    (by
      rw [CircleUnitsPos.comp_coord_toCircleUnits]
      exact (CircleUnitsPos.isOpenEmbedding_coord m n).isEmbedding)

/-- Smooth Lie group structure on `CircleUnitsPos m n` (`g^0_{m\times n}`). -/
noncomputable instance (m n : ℕ) :
    LieGroup 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (CircleUnitsPos m n) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding (CircleUnitsPos.isOpenEmbedding_coord m n)
    have hfun : (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
        (fun p : CircleUnitsPos m n × CircleUnitsPos m n ↦ p.1 * p.2) =
        (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ∘
          (fun p : CircleUnits m n × CircleUnits m n ↦ p.1 * p.2) ∘
            (fun p ↦ (p.1.toCircleUnits, p.2.toCircleUnits)) := by
      funext p; ext i j
      simp [CircleUnits.coord_apply, CircleUnitsPos.coord_apply]
    have hto : ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
        (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) := by
      apply ContMDiff.of_comp_isOpenEmbedding (CircleUnits.isOpenEmbedding_coord m n)
      rw [CircleUnitsPos.comp_coord_toCircleUnits]
      exact CircleUnitsPos.contMDiff_coord m n
    have hpair : ContMDiff
        (𝓘(ℝ, Fin m → Fin n → ℝ).prod 𝓘(ℝ, Fin m → Fin n → ℝ))
        (𝓘(ℝ, Fin m → Fin n → ℝ).prod 𝓘(ℝ, Fin m → Fin n → ℝ)) ∞
        (fun p : CircleUnitsPos m n × CircleUnitsPos m n ↦
          (p.1.toCircleUnits, p.2.toCircleUnits)) :=
      (hto.comp contMDiff_fst).prodMk (hto.comp contMDiff_snd)
    rw [hfun]
    exact (CircleUnits.contMDiff_coord m n).comp
      ((contMDiff_mul (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := CircleUnits m n) (n := ∞)).comp hpair)
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding (CircleUnitsPos.isOpenEmbedding_coord m n)
    have hfun : (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
        (fun A : CircleUnitsPos m n ↦ A⁻¹) =
        (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ∘
          (fun A : CircleUnits m n ↦ A⁻¹) ∘ CircleUnitsPos.toCircleUnits := by
      funext A; ext i j
      simp [CircleUnits.coord_apply, CircleUnitsPos.coord_apply]
    have hto : ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
        (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) := by
      apply ContMDiff.of_comp_isOpenEmbedding (CircleUnits.isOpenEmbedding_coord m n)
      rw [CircleUnitsPos.comp_coord_toCircleUnits]
      exact CircleUnitsPos.contMDiff_coord m n
    rw [hfun]
    exact (CircleUnits.contMDiff_coord m n).comp
      ((contMDiff_inv (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := CircleUnits m n) (n := ∞)).comp hto)

instance (m n : ℕ) : PathConnectedSpace (CircleUnitsPos m n) := by
  let _ : PathConnectedSpace (circleUnitsPosSet m n) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_circleUnitsPosSet m n)
  exact Function.Surjective.pathConnectedSpace
    (circleUnitsPosHomeomorphSet m n).symm.surjective
    (circleUnitsPosHomeomorphSet m n).symm.continuous

instance (m n : ℕ) : ConnectedSpace (CircleUnitsPos m n) :=
  PathConnectedSpace.connectedSpace

/-- `CircleUnitsPos m n` maps onto the connected component of `1` in `CircleUnits m n`
(`M^0_{m\times n}`). -/
theorem CircleUnitsPos.range_toCircleUnits_eq_connectedComponent (m n : ℕ) :
    Set.range (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n) =
      connectedComponent (1 : CircleUnits m n) := by
  apply Set.Subset.antisymm
  · have hconn : IsConnected
        (Set.range (CircleUnitsPos.toCircleUnits : CircleUnitsPos m n → CircleUnits m n)) :=
      isConnected_range (CircleUnitsPos.continuous_toCircleUnits m n)
    exact hconn.isPreconnected.subset_connectedComponent ⟨1, map_one _⟩
  · intro B hB
    have hcont : Continuous (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) :=
      (CircleUnits.isOpenEmbedding_coord m n).continuous
    have himg_conn : IsConnected
        ((CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ''
          connectedComponent (1 : CircleUnits m n)) :=
      isConnected_connectedComponent.image _ hcont.continuousOn
    have h0_mem : (0 : Fin m → Fin n → ℝ) ∈
        (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ''
          connectedComponent (1 : CircleUnits m n) := by
      refine ⟨1, mem_connectedComponent, ?_⟩
      ext i j
      simp [CircleUnits.coord_apply]
    have himg_sub : (CircleUnits.coord : CircleUnits m n → Fin m → Fin n → ℝ) ''
        connectedComponent (1 : CircleUnits m n) ⊆ circleUnitsSet m n := by
      rintro _ ⟨C, _, rfl⟩
      rw [mem_circleUnitsSet_iff]
      have hof : Matrix.of C.coord = C.toMatrix := Matrix.ext fun i j ↦ C.coord_apply i j
      rw [hof]
      exact C.det_ne_zero
    have hB_img : B.coord ∈ connectedComponentIn (circleUnitsSet m n) 0 :=
      (himg_conn.isPreconnected.subset_connectedComponentIn h0_mem himg_sub) ⟨B, hB, rfl⟩
    rw [connectedComponentIn_circleUnitsSet_zero, mem_circleUnitsPosSet_iff] at hB_img
    have hof : Matrix.of B.coord = B.toMatrix := Matrix.ext fun i j ↦ B.coord_apply i j
    rw [hof] at hB_img
    exact ⟨⟨B.toMatrix, hB_img⟩, CircleUnits.ext rfl⟩

/-- Exponential map `E_0 : M_{m\times n}(\mathbb{R}) \to g^0_{m\times n}`. -/
noncomputable def circleExpPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    CircleUnitsPos m n :=
  ⟨circleExp A, det_one_add_sqRestrict_circleExp_pos A⟩

@[simp, grind =] theorem CircleUnitsPos.toMatrix_circleExpPos {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : (circleExpPos A).toMatrix = circleExp A := by rfl

/-- The affine circle monoid `g^a_{m\times n} = \pi(g_{m\times n})` (`(9.1100)`), representing
formal sums `I_{m\times n} + A` with product
`(I_{m\times n} + A) \circ (I_{m\times n} + B) = I_{m\times n} + A + B + A \ttimes B`. -/
@[ext] structure AffineCircleMonoid (m n : ℕ) (R : Type*) where
  /-- Matrix offset `A` of the formal element `I_{m\times n} + A`. -/
  coordMatrix : Matrix (Fin m) (Fin n) R

instance {m n : ℕ} {R : Type*} [CommSemiring R] : Monoid (AffineCircleMonoid m n R) where
  one := ⟨0⟩
  mul A B := ⟨circleMul A.coordMatrix B.coordMatrix⟩
  mul_assoc _ _ _ := AffineCircleMonoid.ext (circleMul_assoc _ _ _)
  one_mul _ := AffineCircleMonoid.ext (zero_circleMul _)
  mul_one _ := AffineCircleMonoid.ext (circleMul_zero _)

@[simp, grind =] theorem AffineCircleMonoid.coordMatrix_one {m n : ℕ} {R : Type*}
    [CommSemiring R] : (1 : AffineCircleMonoid m n R).coordMatrix = 0 := by rfl

@[simp, grind =] theorem AffineCircleMonoid.coordMatrix_mul {m n : ℕ} {R : Type*}
    [CommSemiring R] (A B : AffineCircleMonoid m n R) :
    (A * B).coordMatrix = circleMul A.coordMatrix B.coordMatrix := by rfl

/-- Monoid isomorphism `\pi : g_{m\times n} \xrightarrow{\sim} g^a_{m\times n}` (`(9.1100)`). -/
def AffineCircleMonoid.piMonoidEquiv (m n : ℕ) (R : Type*) [CommSemiring R] :
    CircleMonoid m n R ≃* AffineCircleMonoid m n R where
  toFun A := ⟨A.toMatrix⟩
  invFun B := ⟨B.coordMatrix⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem AffineCircleMonoid.piMonoidEquiv_apply {m n : ℕ} {R : Type*}
    [CommSemiring R] (A : CircleMonoid m n R) :
    (AffineCircleMonoid.piMonoidEquiv m n R A).coordMatrix = A.toMatrix := by rfl

/-- Monoid homomorphism `I_{m\times n} + A \mapsto I_m + \Pi_A` from `g^a_{m\times n}` into
`M_m(R)`. -/
def AffineCircleMonoid.toSqRestrictHom {m n : ℕ} {R : Type*} [CommSemiring R] :
    AffineCircleMonoid m n R →* Matrix (Fin m) (Fin m) R where
  toFun A := 1 + sqRestrict A.coordMatrix
  map_one' := by simp [sqRestrict_zero]
  map_mul' _ _ := one_add_sqRestrict_circleMul _ _

/-- Square-case monoid isomorphism `AffineCircleMonoid n n R ≃* Matrix (Fin n) (Fin n) R`
(`n ≠ 0`). -/
def AffineCircleMonoid.equivSquareMatrix {n : ℕ} [NeZero n] {R : Type*} [CommRing R] :
    AffineCircleMonoid n n R ≃* Matrix (Fin n) (Fin n) R where
  toFun A := 1 + A.coordMatrix
  invFun M := ⟨M - 1⟩
  left_inv _ := AffineCircleMonoid.ext (add_sub_cancel_left _ _)
  right_inv _ := add_sub_cancel _ _
  map_mul' A B := by
    rw [AffineCircleMonoid.coordMatrix_mul]
    simpa [sqRestrict_self] using one_add_sqRestrict_circleMul A.coordMatrix B.coordMatrix

end CircleUnitsPosAndAffine

/-! ### 3. The non-square general linear Lie group `\mathrm{GL}(m\times n, \mathbb{R})` -/

section NonSquareGLSec

/-- The non-square general linear Lie group `\mathrm{GL}(m\times n, \mathbb{R})`, modeled via the
affine shift `\pi(A) = I_{m\times n} + A` on `CircleUnitsPos m n` (`(9.12)`–`(9.13)`,
`\label{p9.9}`–`\label{p9.10}`). -/
@[ext] structure NonSquareGL (m n : ℕ) where
  /-- Affine coordinate matrix `A` representing
  `I_{m\times n} + A \in \mathrm{GL}(m\times n, \mathbb{R})`. -/
  coordMatrix : Matrix (Fin m) (Fin n) ℝ
  /-- Connectedness invariant `\det(I_m + \Pi_A) > 0`. -/
  det_pos : 0 < (1 + sqRestrict coordMatrix).det

theorem NonSquareGL.coordMatrix_injective (m n : ℕ) :
    Function.Injective (NonSquareGL.coordMatrix : NonSquareGL m n → Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ h ↦ NonSquareGL.ext h

/-- Coordinate map `I_{m\times n} + A \mapsto A` in `Fin m → Fin n → ℝ`. -/
def NonSquareGL.coord {m n : ℕ} (g : NonSquareGL m n) : Fin m → Fin n → ℝ :=
  fun i j ↦ g.coordMatrix i j

theorem NonSquareGL.coord_def {m n : ℕ} (g : NonSquareGL m n) :
    g.coord = fun i j ↦ g.coordMatrix i j := by rfl

theorem NonSquareGL.coord_injective (m n : ℕ) :
    Function.Injective (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) :=
  fun _ _ h ↦ NonSquareGL.ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)

noncomputable instance (m n : ℕ) : Group (NonSquareGL m n) where
  one := ⟨0, by simp [sqRestrict_zero]⟩
  mul g h := ⟨circleMul g.coordMatrix h.coordMatrix, by
    rw [one_add_sqRestrict_circleMul, Matrix.det_mul]
    exact mul_pos g.det_pos h.det_pos⟩
  inv g := ⟨circleInv g.coordMatrix, by
    have hu : IsUnit (1 + sqRestrict g.coordMatrix) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g.det_pos.ne')
    have hmul :
        (1 + sqRestrict g.coordMatrix) * (1 + sqRestrict (circleInv g.coordMatrix)) = 1 := by
      rw [← one_add_sqRestrict_circleMul, circleMul_circleInv_of_isUnit hu, sqRestrict_zero,
        add_zero]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    have hinv : (1 + sqRestrict (circleInv g.coordMatrix)).det =
        (1 + sqRestrict g.coordMatrix).det⁻¹ := eq_inv_of_mul_eq_one_right hdet
    rw [hinv]
    exact inv_pos.mpr g.det_pos⟩
  mul_assoc _ _ _ := NonSquareGL.ext (circleMul_assoc _ _ _)
  one_mul _ := NonSquareGL.ext (zero_circleMul _)
  mul_one _ := NonSquareGL.ext (circleMul_zero _)
  inv_mul_cancel g := NonSquareGL.ext <| circleInv_circleMul_of_isUnit <|
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g.det_pos.ne')

instance (m n : ℕ) : Nonempty (NonSquareGL m n) := ⟨1⟩

@[simp, grind =] theorem NonSquareGL.coordMatrix_one {m n : ℕ} :
    (1 : NonSquareGL m n).coordMatrix = 0 := by rfl

@[simp, grind =] theorem NonSquareGL.coordMatrix_mul {m n : ℕ} (g h : NonSquareGL m n) :
    (g * h).coordMatrix = circleMul g.coordMatrix h.coordMatrix := by rfl

@[simp, grind =] theorem NonSquareGL.coordMatrix_inv {m n : ℕ} (g : NonSquareGL m n) :
    (g⁻¹).coordMatrix = circleInv g.coordMatrix := by rfl

@[simp, grind =] theorem NonSquareGL.coord_one {m n : ℕ} :
    (1 : NonSquareGL m n).coord = 0 := by rfl

@[simp, grind =] theorem NonSquareGL.coord_apply {m n : ℕ} (g : NonSquareGL m n)
    (i : Fin m) (j : Fin n) : g.coord i j = g.coordMatrix i j := by rfl

/-- Canonical monoid inclusion `\mathrm{GL}(m\times n, \mathbb{R}) \to* g^a_{m\times n}`. -/
def NonSquareGL.toAffineCircleMonoid {m n : ℕ} :
    NonSquareGL m n →* AffineCircleMonoid m n ℝ where
  toFun g := ⟨g.coordMatrix⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Group isomorphism `\pi : g^0_{m\times n} \xrightarrow{\sim} \mathrm{GL}(m\times n, \mathbb{R})`
(`\label{p9.9}`(i), `(9.13)`). -/
def NonSquareGL.piEquiv (m n : ℕ) : CircleUnitsPos m n ≃* NonSquareGL m n where
  toFun A := ⟨A.toMatrix, A.det_pos⟩
  invFun g := ⟨g.coordMatrix, g.det_pos⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem NonSquareGL.coordMatrix_piEquiv {m n : ℕ} (A : CircleUnitsPos m n) :
    (NonSquareGL.piEquiv m n A).coordMatrix = A.toMatrix := by rfl

@[simp, grind =] theorem NonSquareGL.toMatrix_piEquiv_symm {m n : ℕ} (g : NonSquareGL m n) :
    ((NonSquareGL.piEquiv m n).symm g).toMatrix = g.coordMatrix := by rfl

@[simp, grind =] theorem NonSquareGL.coord_piEquiv {m n : ℕ} (A : CircleUnitsPos m n) :
    (NonSquareGL.piEquiv m n A).coord = A.coord := by
  ext i j; simp [NonSquareGL.coord_apply, CircleUnitsPos.coord_apply]

@[simp, grind =] theorem NonSquareGL.coord_piEquiv_symm {m n : ℕ} (g : NonSquareGL m n) :
    ((NonSquareGL.piEquiv m n).symm g).coord = g.coord := by
  ext i j; simp [CircleUnitsPos.coord_apply, NonSquareGL.coord_apply]

instance (m n : ℕ) : TopologicalSpace (NonSquareGL m n) :=
  TopologicalSpace.induced NonSquareGL.coord inferInstance

instance (m n : ℕ) : T2Space (NonSquareGL m n) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, NonSquareGL.coord_injective m n⟩

private noncomputable def nonSquareGLHomeomorphSet (m n : ℕ) :
    NonSquareGL m n ≃ₜ circleUnitsPosSet m n where
  toFun g := ⟨g.coord, by
    have h : Matrix.of g.coord = g.coordMatrix := Matrix.ext fun i j ↦ g.coord_apply i j
    rw [mem_circleUnitsPosSet_iff, h]
    exact g.det_pos⟩
  invFun A := ⟨Matrix.of A.1, A.2⟩
  left_inv g := NonSquareGL.ext (Matrix.ext fun i j ↦ (g.coord_apply i j).symm)
  right_inv A := Subtype.ext (funext fun i ↦ funext fun j ↦
    NonSquareGL.coord_apply (⟨Matrix.of A.1, A.2⟩ : NonSquareGL m n) i j)
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr <| by
    change Continuous fun A : circleUnitsPosSet m n ↦
      (⟨Matrix.of A.1, A.2⟩ : NonSquareGL m n).coord
    have heq : (fun A : circleUnitsPosSet m n ↦
        (⟨Matrix.of A.1, A.2⟩ : NonSquareGL m n).coord) = Subtype.val := by
      funext A; ext i j
      exact NonSquareGL.coord_apply (⟨Matrix.of A.1, A.2⟩ : NonSquareGL m n) i j
    rw [heq]; exact continuous_subtype_val

/-- Open embedding of `\mathrm{GL}(m\times n, \mathbb{R})` into `Fin m → Fin n → ℝ`. -/
theorem NonSquareGL.isOpenEmbedding_coord (m n : ℕ) :
    Topology.IsOpenEmbedding (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) := by
  have hcomp : (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) =
      Subtype.val ∘ (nonSquareGLHomeomorphSet m n :
        NonSquareGL m n → circleUnitsPosSet m n) := by
    funext g; rfl
  rw [hcomp]
  exact (isOpen_circleUnitsPosSet m n).isOpenEmbedding_subtypeVal.comp
    (nonSquareGLHomeomorphSet m n).isOpenEmbedding

noncomputable instance (m n : ℕ) : ChartedSpace (Fin m → Fin n → ℝ) (NonSquareGL m n) :=
  (NonSquareGL.isOpenEmbedding_coord m n).singletonChartedSpace

noncomputable instance (m n : ℕ) :
    IsManifold 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (NonSquareGL m n) :=
  (NonSquareGL.isOpenEmbedding_coord m n).isManifold_singleton

theorem NonSquareGL.contMDiff_coord (m n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
      (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) :=
  contMDiff_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord m n)

/-- Manifold differential of the coordinate map `NonSquareGL.coord` at any `x : NonSquareGL m n` is
the identity linear map. -/
theorem NonSquareGL.hasMFDerivAt_coord {m n : ℕ} (x : NonSquareGL m n) :
    HasMFDerivAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) x
      (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)) := by
  have hc : ContMDiffAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
      (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) x :=
    (NonSquareGL.contMDiff_coord m n).contMDiffAt
  refine ⟨hc.continuousAt, ?_⟩
  have hev : writtenInExtChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) x
      (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) =ᶠ[𝓝 (x.coord)] id := by
    have hopen : IsOpen (Set.range (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ)) :=
      (NonSquareGL.isOpenEmbedding_coord m n).isOpen_range
    filter_upwards [hopen.mem_nhds ⟨x, rfl⟩] with y ⟨z, hz⟩
    rw [← hz]
    change (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ)
      ((extChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) x).symm (z.coord)) = z.coord
    have hsrc : z ∈ (chartAt (Fin m → Fin n → ℝ) x).source := by
      have hs : (chartAt (Fin m → Fin n → ℝ) x).source = Set.univ :=
        OpenPartialHomeomorph.singletonChartedSpace_chartAt_source
          ((NonSquareGL.isOpenEmbedding_coord m n).toOpenPartialHomeomorph _)
          (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _
            (NonSquareGL.isOpenEmbedding_coord m n))
      rw [hs]; exact Set.mem_univ z
    have hchart : (chartAt (Fin m → Fin n → ℝ) x) z = z.coord :=
      congrFun
        ((NonSquareGL.isOpenEmbedding_coord m n).singletonChartedSpace_chartAt_eq (x := x)) z
    rw [← hchart]
    change (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ)
      ((chartAt (Fin m → Fin n → ℝ) x).symm ((chartAt (Fin m → Fin n → ℝ) x) z)) =
      (chartAt (Fin m → Fin n → ℝ) x) z
    rw [(chartAt (Fin m → Fin n → ℝ) x).left_inv hsrc]
    exact congrFun
      ((NonSquareGL.isOpenEmbedding_coord m n).singletonChartedSpace_chartAt_eq (x := x)) z
  have hid : HasFDerivAt (id : (Fin m → Fin n → ℝ) → Fin m → Fin n → ℝ)
      (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)) (extChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) x x) :=
    hasFDerivAt_id _
  have hwithin : HasFDerivWithinAt
      (writtenInExtChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) x
        (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ))
      (ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ)) (Set.range (𝓘(ℝ, Fin m → Fin n → ℝ)))
      (extChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) x x) := by
    refine hid.hasFDerivWithinAt.congr_of_eventuallyEq (hev.filter_mono inf_le_left) ?_
    change NonSquareGL.coord
      ((extChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) x).symm
        (extChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) x x)) = x.coord
    rw [(extChartAt 𝓘(ℝ, Fin m → Fin n → ℝ) x).left_inv (mem_extChartAt_source x)]
  exact hwithin

/-- Smooth Lie group structure on `\mathrm{GL}(m\times n, \mathbb{R})`. -/
noncomputable instance (m n : ℕ) :
    LieGroup 𝓘(ℝ, Fin m → Fin n → ℝ) ∞ (NonSquareGL m n) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord m n)
    have hfun : (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) ∘
        (fun p : NonSquareGL m n × NonSquareGL m n ↦ p.1 * p.2) =
        (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
          (fun p : CircleUnitsPos m n × CircleUnitsPos m n ↦ p.1 * p.2) ∘
            (fun p ↦ ((NonSquareGL.piEquiv m n).symm p.1,
              (NonSquareGL.piEquiv m n).symm p.2)) := by
      funext p; ext i j
      simp [NonSquareGL.coord_apply, CircleUnitsPos.coord_apply]
    have hcomp : (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
        (fun g : NonSquareGL m n ↦ (NonSquareGL.piEquiv m n).symm g) = NonSquareGL.coord :=
      funext NonSquareGL.coord_piEquiv_symm
    have hto : ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
        (fun g : NonSquareGL m n ↦ (NonSquareGL.piEquiv m n).symm g) := by
      apply ContMDiff.of_comp_isOpenEmbedding (CircleUnitsPos.isOpenEmbedding_coord m n)
      rw [hcomp]
      exact NonSquareGL.contMDiff_coord m n
    have hpair : ContMDiff
        (𝓘(ℝ, Fin m → Fin n → ℝ).prod 𝓘(ℝ, Fin m → Fin n → ℝ))
        (𝓘(ℝ, Fin m → Fin n → ℝ).prod 𝓘(ℝ, Fin m → Fin n → ℝ)) ∞
        (fun p : NonSquareGL m n × NonSquareGL m n ↦
          ((NonSquareGL.piEquiv m n).symm p.1, (NonSquareGL.piEquiv m n).symm p.2)) :=
      (hto.comp contMDiff_fst).prodMk (hto.comp contMDiff_snd)
    rw [hfun]
    exact (CircleUnitsPos.contMDiff_coord m n).comp
      ((contMDiff_mul (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := CircleUnitsPos m n) (n := ∞)).comp
        hpair)
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord m n)
    have hfun : (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) ∘
        (fun g : NonSquareGL m n ↦ g⁻¹) =
        (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
          (fun A : CircleUnitsPos m n ↦ A⁻¹) ∘
            (fun g : NonSquareGL m n ↦ (NonSquareGL.piEquiv m n).symm g) := by
      funext g; ext i j
      simp [NonSquareGL.coord_apply, CircleUnitsPos.coord_apply]
    have hcomp : (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
        (fun g : NonSquareGL m n ↦ (NonSquareGL.piEquiv m n).symm g) = NonSquareGL.coord :=
      funext NonSquareGL.coord_piEquiv_symm
    have hto : ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
        (fun g : NonSquareGL m n ↦ (NonSquareGL.piEquiv m n).symm g) := by
      apply ContMDiff.of_comp_isOpenEmbedding (CircleUnitsPos.isOpenEmbedding_coord m n)
      rw [hcomp]
      exact NonSquareGL.contMDiff_coord m n
    rw [hfun]
    exact (CircleUnitsPos.contMDiff_coord m n).comp
      ((contMDiff_inv (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := CircleUnitsPos m n) (n := ∞)).comp
        hto)

instance (m n : ℕ) : PathConnectedSpace (NonSquareGL m n) := by
  let _ : PathConnectedSpace (circleUnitsPosSet m n) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_circleUnitsPosSet m n)
  exact Function.Surjective.pathConnectedSpace
    (nonSquareGLHomeomorphSet m n).symm.surjective
    (nonSquareGLHomeomorphSet m n).symm.continuous

instance (m n : ℕ) : ConnectedSpace (NonSquareGL m n) :=
  PathConnectedSpace.connectedSpace

/-- Smooth diffeomorphism
`\pi : g^0_{m\times n} \xrightarrow{\sim} \mathrm{GL}(m\times n, \mathbb{R})`. -/
noncomputable def NonSquareGL.piDiffeomorph (m n : ℕ) :
    Diffeomorph 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ)
      (CircleUnitsPos m n) (NonSquareGL m n) ∞ where
  toEquiv := (NonSquareGL.piEquiv m n).toEquiv
  contMDiff_toFun := by
    apply ContMDiff.of_comp_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord m n)
    have hcomp : (NonSquareGL.coord : NonSquareGL m n → Fin m → Fin n → ℝ) ∘
        (NonSquareGL.piEquiv m n).toEquiv = CircleUnitsPos.coord :=
      funext NonSquareGL.coord_piEquiv
    rw [hcomp]
    exact CircleUnitsPos.contMDiff_coord m n
  contMDiff_invFun := by
    apply ContMDiff.of_comp_isOpenEmbedding (CircleUnitsPos.isOpenEmbedding_coord m n)
    have hcomp : (CircleUnitsPos.coord : CircleUnitsPos m n → Fin m → Fin n → ℝ) ∘
        (NonSquareGL.piEquiv m n).toEquiv.symm = NonSquareGL.coord :=
      funext NonSquareGL.coord_piEquiv_symm
    rw [hcomp]
    exact NonSquareGL.contMDiff_coord m n

/-- Smooth Lie group morphism `\pi : g^0_{m\times n} \to \mathrm{GL}(m\times n, \mathbb{R})`. -/
noncomputable def NonSquareGL.piMorphism (m n : ℕ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
      (CircleUnitsPos m n) (NonSquareGL m n) where
  toFun := NonSquareGL.piEquiv m n
  map_one' := (NonSquareGL.piEquiv m n).map_one
  map_mul' := (NonSquareGL.piEquiv m n).map_mul
  contMDiff_toFun := (NonSquareGL.piDiffeomorph m n).contMDiff_toFun

/-- Exponential map `\mathrm{Exp}(A) = I_{m\times n} + E_0(A)` into
`\mathrm{GL}(m\times n, \mathbb{R})` (`\label{p9.9}`, `Fig. 8.1`). -/
noncomputable def NonSquareGL.Exp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    NonSquareGL m n :=
  ⟨circleExp A, det_one_add_sqRestrict_circleExp_pos A⟩

@[simp, grind =] theorem NonSquareGL.coordMatrix_Exp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (NonSquareGL.Exp A).coordMatrix = circleExp A := by rfl

/-- Commutative triangle `\mathrm{Exp} = \pi \circ E_0` from `Fig. 8.1` (`\label{p9.9}`(iii)). -/
theorem NonSquareGL.Exp_eq_piEquiv_circleExpPos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    NonSquareGL.Exp A = NonSquareGL.piEquiv m n (circleExpPos A) :=
  NonSquareGL.ext <| by
    rw [NonSquareGL.coordMatrix_Exp, NonSquareGL.coordMatrix_piEquiv,
      CircleUnitsPos.toMatrix_circleExpPos]

@[simp, grind =] theorem NonSquareGL.Exp_zero {m n : ℕ} :
    NonSquareGL.Exp (0 : Matrix (Fin m) (Fin n) ℝ) = 1 :=
  NonSquareGL.ext circleExp_zero

theorem NonSquareGL.Exp_add_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (s t : ℝ) :
    NonSquareGL.Exp ((s + t) • A) = NonSquareGL.Exp (s • A) * NonSquareGL.Exp (t • A) :=
  NonSquareGL.ext (circleExp_add_smul A s t)

theorem NonSquareGL.Exp_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    NonSquareGL.Exp (-A) = (NonSquareGL.Exp A)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  exact NonSquareGL.ext (circleExp_neg_mul A)

theorem NonSquareGL.contDiff_coord_Exp (m n : ℕ) :
    ContDiff ℝ ∞ (fun A : Fin m → Fin n → ℝ ↦
      (NonSquareGL.Exp (Matrix.of A)).coord) := by
  have hfun : (fun A : Fin m → Fin n → ℝ ↦ (NonSquareGL.Exp (Matrix.of A)).coord) =
      fun A i j ↦ circleExp (Matrix.of A) i j := by
    funext A; ext i j
    rw [NonSquareGL.coord_apply, NonSquareGL.coordMatrix_Exp]
  rw [hfun]
  exact contDiff_circleExp m n

theorem NonSquareGL.contMDiff_Exp (m n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) ∞
      (fun A : Fin m → Fin n → ℝ ↦ NonSquareGL.Exp (Matrix.of A)) :=
  ContMDiff.of_comp_isOpenEmbedding (NonSquareGL.isOpenEmbedding_coord m n)
    (NonSquareGL.contDiff_coord_Exp m n).contMDiff

theorem NonSquareGL.hasDerivAt_coord_Exp_smul_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NonSquareGL.Exp (t • A)).coord) (fun i j ↦ A i j) 0 := by
  have hfun : (fun t : ℝ ↦ (NonSquareGL.Exp (t • A)).coord) =
      fun t i j ↦ circleExp (t • A) i j := by
    funext t; ext i j
    rw [NonSquareGL.coord_apply, NonSquareGL.coordMatrix_Exp]
  rw [hfun]
  exact hasDerivAt_circleExp_smul_zero A

/-- Erratum witness for `\label{p9.9}`(ii): for `m = n = 2`,
`I_{2\times 2} + \mathrm{diag}(-2, -3) \in \mathrm{GL}(2\times 2, \mathbb{R})` does not lie in
`\mathrm{range}(\mathrm{Exp})`. -/
theorem NonSquareGL.exists_notMem_range_Exp_two :
    ∃ g : NonSquareGL 2 2, g ∉ Set.range (NonSquareGL.Exp (m := 2) (n := 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -3]
  have hdet : 0 < (1 + sqRestrict A).det := by
    have h1A : 1 + sqRestrict A = Matrix.diagonal ![-1, -2] := by
      rw [sqRestrict_self]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    rw [h1A, Matrix.det_diagonal]; norm_num
  refine ⟨⟨A, hdet⟩, ?_⟩
  rintro ⟨B, hB⟩
  exact prop_9_7_not_pathConnected_component_witness.2 ⟨B, congrArg NonSquareGL.coordMatrix hB⟩

/-- Two-exponential generation in the square case (`\label{p9.9}`(ii) repaired): every element of
`\mathrm{GL}(n\times n, \mathbb{R})` (`n ≠ 0`) is a product
`\mathrm{Exp}(A) \cdot \mathrm{Exp}(B)`. -/
theorem NonSquareGL.exists_eq_Exp_mul_Exp_square {n : ℕ} [NeZero n] (g : NonSquareGL n n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, g = NonSquareGL.Exp A * NonSquareGL.Exp B := by
  have hdet : 0 < (1 + g.coordMatrix).det := by simpa [sqRestrict_self] using g.det_pos
  obtain ⟨A, B, hAB⟩ := Matrix.exists_eq_exp_mul_exp_of_det_pos_fin hdet
  refine ⟨A, B, NonSquareGL.ext ?_⟩
  have hsq : 1 + sqRestrict (NonSquareGL.Exp A * NonSquareGL.Exp B).coordMatrix =
      1 + g.coordMatrix := by
    rw [NonSquareGL.coordMatrix_mul, one_add_sqRestrict_circleMul, NonSquareGL.coordMatrix_Exp,
      NonSquareGL.coordMatrix_Exp, one_add_sqRestrict_circleExp, one_add_sqRestrict_circleExp,
      sqRestrict_self, sqRestrict_self, ← hAB]
  rw [sqRestrict_self] at hsq
  have hdiff := congrArg (· - (1 : Matrix (Fin n) (Fin n) ℝ)) hsq
  simpa only [add_sub_cancel_left] using hdiff.symm

end NonSquareGLSec

/-! ### 4. Conjugation identities in `CircleMonoid`, `CircleUnits`, and `NonSquareGL` -/

section ConjugationIdentities

theorem bridgeLeft_mul_one_add_sqRestrict {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    bridgeLeft n m R * (1 + sqRestrict A) = (1 + bridgeLeft n m R * A) * bridgeLeft n m R := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, sqRestrict_def,
    Matrix.mul_assoc]

theorem isUnit_one_add_bridgeLeft_mul_of_isUnit {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (h : IsUnit (1 + sqRestrict A)) :
    IsUnit (1 + bridgeLeft n m F * A) := by
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  rw [sqRestrict_def, Matrix.det_one_add_mul_comm] at h
  exact h

theorem one_add_bridgeLeft_mul_circleInv {m n : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin m) (Fin n) F} (h : IsUnit (1 + sqRestrict A)) :
    (1 + bridgeLeft n m F * A) * (1 + bridgeLeft n m F * circleInv A) = 1 := by
  have hdet : IsUnit (1 + sqRestrict A).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hinv : (1 + sqRestrict A) * (1 + sqRestrict A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  rw [circleInv_def, Matrix.mul_add, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← bridgeLeft_mul_one_add_sqRestrict,
    Matrix.mul_assoc (bridgeLeft n m F) (1 + sqRestrict A), hinv, Matrix.mul_one]
  abel

theorem circleMul_conj_eq {m n : ℕ} {F : Type*} [Field F]
    {g x : Matrix (Fin m) (Fin n) F} (hg : IsUnit (1 + sqRestrict g)) :
    circleMul (circleMul g x) (circleInv g) =
      (1 + sqRestrict g) * x * (1 + bridgeLeft n m F * circleInv g) := by
  have hgi : circleMul g (circleInv g) = 0 := circleMul_circleInv_of_isUnit hg
  have hsum : g + circleInv g + sqRestrict g * circleInv g = 0 := by
    simpa [circleMul_def, dkStp_eq_sqRestrict_mul] using hgi
  have hmul_sq : sqRestrict (sqRestrict g * x) = sqRestrict g * sqRestrict x := by
    rw [sqRestrict_def, Matrix.mul_assoc, ← sqRestrict_def]
  rw [circleMul_def, circleMul_def, dkStp_eq_sqRestrict_mul, dkStp_eq_sqRestrict_mul,
    sqRestrict_add, sqRestrict_add, hmul_sq, Matrix.add_mul, Matrix.add_mul]
  calc g + x + sqRestrict g * x + circleInv g +
        (sqRestrict g * circleInv g + sqRestrict x * circleInv g +
          sqRestrict g * sqRestrict x * circleInv g)
      = (g + circleInv g + sqRestrict g * circleInv g) +
          (x + sqRestrict g * x + sqRestrict x * circleInv g +
            sqRestrict g * (sqRestrict x * circleInv g)) := by
          rw [Matrix.mul_assoc (sqRestrict g) (sqRestrict x) (circleInv g)]
          abel
    _ = x + sqRestrict g * x + x * (bridgeLeft n m F * circleInv g) +
          sqRestrict g * (x * (bridgeLeft n m F * circleInv g)) := by
        rw [hsum, zero_add, sqRestrict_def x, Matrix.mul_assoc x (bridgeLeft n m F) (circleInv g)]
    _ = (1 + sqRestrict g) * x * (1 + bridgeLeft n m F * circleInv g) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel


/-- Exact coordinate formula for group conjugation in `\mathrm{GL}(m\times n, \mathbb{R})`. -/
theorem NonSquareGL.conj_coordMatrix {m n : ℕ} (g x : NonSquareGL m n) :
    (g * x * g⁻¹).coordMatrix =
      (1 + sqRestrict g.coordMatrix) * x.coordMatrix *
        (1 + bridgeLeft n m ℝ * g⁻¹.coordMatrix) := by
  have hg : IsUnit (1 + sqRestrict g.coordMatrix) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g.det_pos.ne')
  exact circleMul_conj_eq hg

theorem circleExp_conj_eq {m n : ℕ} (g : NonSquareGL m n) (B : Matrix (Fin m) (Fin n) ℝ) :
    circleMul (circleMul g.coordMatrix (circleExp B)) g⁻¹.coordMatrix =
      (1 + sqRestrict g.coordMatrix) * circleExp B *
        (1 + bridgeLeft n m ℝ * g⁻¹.coordMatrix) :=
  NonSquareGL.conj_coordMatrix g (NonSquareGL.Exp B)

end ConjugationIdentities

end Papers.arxiv_2305_19794
