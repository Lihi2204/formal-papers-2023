module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Papers.arxiv_2301_00388.KantorAlgebras

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subsection 2.1 (Part 1): Left Annihilator of $S_2$ and Case (A) Automorphisms

Formalization of the left annihilator computation, initial row-matrix constraints, and Case (A)
(`Invertible (2 : R)` and `Invertible (3 : R)`) of Subsection 2.1 (*Conservative algebra $S_2$*,
`arXiv:2301.00388v1`, lines 481–560) by Ivan Kaygorodov, Dolores Martín Barquero, and Cándido
Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.s2LeftAnnihilator`: left annihilator `R • e₄` of `S2 R`.
- `Papers.arxiv_2301_00388.s2Aut_rowMat_initial_constraints`,
  `Papers.arxiv_2301_00388.s2Aut_constraints_of_three_reg`: matrix constraints when `3` is
  regular.
- `Papers.arxiv_2301_00388.s2AutMatA`, `Papers.arxiv_2301_00388.s2AutMatGroupA`,
  `Papers.arxiv_2301_00388.s2AutMatGroupAEquivAff2`: matrix group `w(λ, μ)` and isomorphism to
  `aff2Subgroup R`.
- `Papers.arxiv_2301_00388.s2AutA`, `Papers.arxiv_2301_00388.s2AutEquivAff2CaseA`:
  Case (A) automorphisms and `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R`.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra

/-! ### 1. Shared helpers for `S2 R` automorphisms and row matrices -/

section Helpers

/-- Universal quantification over `Fin 4` split into the four indices `0, 1, 2, 3`. -/
theorem fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

/-- Extensionality for `S2 R` by checking all four basis coordinates. -/
theorem s2_ext4 {R : Type*} [CommRing R] {a b : S2 R}
    (h0 : a.toFun 0 = b.toFun 0) (h1 : a.toFun 1 = b.toFun 1)
    (h2 : a.toFun 2 = b.toFun 2) (h3 : a.toFun 3 = b.toFun 3) : a = b := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

/-- Any element of `S2 R` supported solely in the `e₄` coordinate left-annihilates `S2 R`. -/
theorem s2_row3_mul_zero {R : Type*} [CommRing R] (a b : S2 R)
    (h0 : a.toFun 0 = 0) (h1 : a.toFun 1 = 0) (h2 : a.toFun 2 = 0) : a * b = 0 := by
  apply s2_ext4 <;> simp [h0, h1, h2]

/-- Multiplicativity of `φ : NonUnitalAlgAut R A`. -/
theorem aut_map_mul {R A : Type*} [Add A] [Mul A] [SMul R A]
    (φ : NonUnitalAlgAut R A) (x y : A) : φ (x * y) = φ x * φ y := map_mul φ.toEquiv x y

/-- Zero-preservation of `φ : NonUnitalAlgAut R A`. -/
theorem aut_map_zero {R A : Type*} [CommRing R] [AddCommGroup A] [Mul A] [Module R A]
    (φ : NonUnitalAlgAut R A) : φ 0 = 0 := map_zero φ.toEquiv

/-- Negation-preservation of `φ : NonUnitalAlgAut R A`. -/
theorem aut_map_neg {R A : Type*} [CommRing R] [AddCommGroup A] [Mul A] [Module R A]
    (φ : NonUnitalAlgAut R A) (x : A) : φ (-x) = -φ x := map_neg φ.toEquiv x

/-- Scalar-preservation of `φ : NonUnitalAlgAut R A`. -/
theorem aut_map_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Mul A] [Module R A]
    (φ : NonUnitalAlgAut R A) (r : R) (x : A) : φ (r • x) = r • φ x := map_smul φ.toEquiv r x

/-- Coordinate `(φ (s2Basis R i)).toFun j` equals row-matrix entry `φ.rowMat (s2Basis R) i j`. -/
theorem s2RowMat_coord {R : Type*} [CommRing R] (φ : NonUnitalAlgAut R (S2 R))
    (i j : Fin 4) : (φ (s2Basis R i)).toFun j = φ.rowMat (s2Basis R) i j :=
  (s2Basis_repr _ _).symm.trans (NonUnitalAlgAut.rowMat_apply _ _ i j).symm

/-- The lower-right unit diagonal entry `t ∈ Rˣ` of an element `!![1, x; 0, t] ∈ aff2Subgroup R`.
-/
def aff2DiagUnit {R : Type*} [CommRing R] (h : aff2Subgroup R) : Rˣ :=
  let hm := (mem_aff2Subgroup_iff h.1).mp (SetLike.coe_mem h)
  (TauCeti.GL2Borel.diag ⟨h.1, TauCeti.GL2Borel.mem_iff.mpr hm.2⟩).2

@[simp]
theorem aff2DiagUnit_aff2Mk {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    aff2DiagUnit (aff2Mk x t) = t := by
  apply Units.ext; dsimp only [aff2DiagUnit]; rw [TauCeti.GL2Borel.diag_snd_val]; simp

theorem aff2Mk_coe_01 {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    ((aff2Mk x t : aff2Subgroup R).1 : Matrix (Fin 2) (Fin 2) R) 0 1 = x := by simp

/-- The `R`-linear endomorphism of `S2 R` whose matrix in row-convention on `s2Basis R` is `M`. -/
def s2RowLin {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    S2 R →ₗ[R] S2 R where
  toFun x := ⟨fun k ↦ ∑ i : Fin 4, x.toFun i * M i k⟩
  map_add' x y := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by ext k; simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem s2RowLin_toFun {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (x : S2 R) (k : Fin 4) : (s2RowLin M x).toFun k = ∑ i : Fin 4, x.toFun i * M i k := (rfl)

theorem s2RowLin_s2Basis_toFun {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (i k : Fin 4) : (s2RowLin M (s2Basis R i)).toFun k = M i k := by simp [s2RowLin]

theorem s2RowLin_comp {R : Type*} [CommRing R] (M N : Matrix (Fin 4) (Fin 4) R)
    (x : S2 R) : s2RowLin M (s2RowLin N x) = s2RowLin (N * M) x := by
  ext k
  simp only [s2RowLin_toFun, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem s2RowLin_one {R : Type*} [CommRing R] (x : S2 R) :
    s2RowLin (1 : Matrix (Fin 4) (Fin 4) R) x = x := by
  ext k; simp [s2RowLin, Matrix.one_apply]

/-- Basis expansion `x = ∑ i, x.toFun i • s2Basis R i` in `S2 R`. -/
theorem s2_eq_sum_basis {R : Type*} [CommRing R] (x : S2 R) :
    x = ∑ i : Fin 4, x.toFun i • s2Basis R i := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_four]

/-- Coordinate evaluation commutes with finite sums in `S2 R`. -/
theorem s2_toFun_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → S2 R)
    (k : Fin 4) : (∑ i ∈ s, f i).toFun k = ∑ i ∈ s, (f i).toFun k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Build `NonUnitalAlgAut R (S2 R)` from an invertible row matrix `M` preserving the basis
multiplication table. -/
noncomputable def s2AutOfRowMat {R : Type*} [CommRing R]
    (M N : Matrix (Fin 4) (Fin 4) R) (hMN : M * N = 1) (hNM : N * M = 1)
    (hmul : ∀ i j : Fin 4, s2RowLin M (s2Basis R i * s2Basis R j) =
      s2RowLin M (s2Basis R i) * s2RowLin M (s2Basis R j)) : NonUnitalAlgAut R (S2 R) :=
  ⟨{ toFun := s2RowLin M, invFun := s2RowLin N
     left_inv := fun x ↦ by rw [s2RowLin_comp, hMN, s2RowLin_one]
     right_inv := fun x ↦ by rw [s2RowLin_comp, hNM, s2RowLin_one]
     map_mul' := fun x y ↦ by
       conv_lhs => rw [s2_eq_sum_basis x, s2_eq_sum_basis y]
       conv_rhs => rw [s2_eq_sum_basis x, s2_eq_sum_basis y]
       simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
         map_smul, hmul]
     map_add' := (s2RowLin M).map_add, map_smul' := (s2RowLin M).map_smul }⟩

@[simp]
theorem s2AutOfRowMat_rowMat {R : Type*} [CommRing R]
    (M N : Matrix (Fin 4) (Fin 4) R) (hMN : M * N = 1) (hNM : N * M = 1)
    (hmul : ∀ i j : Fin 4, s2RowLin M (s2Basis R i * s2Basis R j) =
      s2RowLin M (s2Basis R i) * s2RowLin M (s2Basis R j)) :
    (s2AutOfRowMat M N hMN hNM hmul).rowMat (s2Basis R) = M := by
  ext i j; rw [NonUnitalAlgAut.rowMat_apply, s2Basis_repr]; exact s2RowLin_s2Basis_toFun M i j

@[simp]
theorem s2AutOfRowMat_toFun {R : Type*} [CommRing R]
    (M N : Matrix (Fin 4) (Fin 4) R) (hMN : M * N = 1) (hNM : N * M = 1)
    (hmul : ∀ i j : Fin 4, s2RowLin M (s2Basis R i * s2Basis R j) =
      s2RowLin M (s2Basis R i) * s2RowLin M (s2Basis R j))
    (x : S2 R) (k : Fin 4) :
    (s2AutOfRowMat M N hMN hNM hmul x).toFun k = ∑ i : Fin 4, x.toFun i * M i k := (rfl)

/-- Check multiplicativity of `s2RowLin M` on all `4 × 4` basis pairs using the `S2` table. -/
theorem s2RowLin_preserves_mul_of_table {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (h30 : M 3 0 = 0) (h31 : M 3 1 = 0) (h32 : M 3 2 = 0)
    (h00 : -s2RowLin M (s2Basis R 0) = s2RowLin M (s2Basis R 0) * s2RowLin M (s2Basis R 0))
    (h01 : (-3 : R) • s2RowLin M (s2Basis R 1) =
      s2RowLin M (s2Basis R 0) * s2RowLin M (s2Basis R 1))
    (h02 : s2RowLin M (s2Basis R 2) = s2RowLin M (s2Basis R 0) * s2RowLin M (s2Basis R 2))
    (h03 : (3 : R) • s2RowLin M (s2Basis R 3) =
      s2RowLin M (s2Basis R 0) * s2RowLin M (s2Basis R 3))
    (h10 : (3 : R) • s2RowLin M (s2Basis R 1) =
      s2RowLin M (s2Basis R 1) * s2RowLin M (s2Basis R 0))
    (h11 : 0 = s2RowLin M (s2Basis R 1) * s2RowLin M (s2Basis R 1))
    (h12 : (2 : R) • s2RowLin M (s2Basis R 0) =
      s2RowLin M (s2Basis R 1) * s2RowLin M (s2Basis R 2))
    (h13 : s2RowLin M (s2Basis R 2) = s2RowLin M (s2Basis R 1) * s2RowLin M (s2Basis R 3))
    (h20 : (-2 : R) • s2RowLin M (s2Basis R 2) =
      s2RowLin M (s2Basis R 2) * s2RowLin M (s2Basis R 0))
    (h21 : -s2RowLin M (s2Basis R 0) = s2RowLin M (s2Basis R 2) * s2RowLin M (s2Basis R 1))
    (h22 : (-3 : R) • s2RowLin M (s2Basis R 3) =
      s2RowLin M (s2Basis R 2) * s2RowLin M (s2Basis R 2))
    (h23 : 0 = s2RowLin M (s2Basis R 2) * s2RowLin M (s2Basis R 3)) :
    ∀ i j : Fin 4, s2RowLin M (s2Basis R i * s2Basis R j) =
      s2RowLin M (s2Basis R i) * s2RowLin M (s2Basis R j) := by
  refine fin4_forall ?_ ?_ ?_ ?_
  · refine fin4_forall (by rw [s2_e0_mul_e0, map_neg]; exact h00)
      (by rw [s2_e0_mul_e1, map_smul]; exact h01) (by rw [s2_e0_mul_e2]; exact h02)
      (by rw [s2_e0_mul_e3, map_smul]; exact h03)
  · refine fin4_forall (by rw [s2_e1_mul_e0, map_smul]; exact h10)
      (by rw [s2_e1_mul_e1, map_zero]; exact h11) (by rw [s2_e1_mul_e2, map_smul]; exact h12)
      (by rw [s2_e1_mul_e3]; exact h13)
  · refine fin4_forall (by rw [s2_e2_mul_e0, map_smul]; exact h20)
      (by rw [s2_e2_mul_e1, map_neg]; exact h21) (by rw [s2_e2_mul_e2, map_smul]; exact h22)
      (by rw [s2_e2_mul_e3, map_zero]; exact h23)
  · intro j; rw [s2_e3_mul_all, map_zero]
    exact (s2_row3_mul_zero (s2RowLin M (s2Basis R 3)) (s2RowLin M (s2Basis R j))
      (by rw [s2RowLin_s2Basis_toFun]; exact h30)
      (by rw [s2RowLin_s2Basis_toFun]; exact h31)
      (by rw [s2RowLin_s2Basis_toFun]; exact h32)).symm

/-- Extract the `(1, 1)` matrix entry of `φ` as a unit when `rowMat 1 1 * rowMat 2 2 = 1`. -/
noncomputable def s2AutUnitOfRowMat {R : Type*} [CommRing R]
    (φ : NonUnitalAlgAut R (S2 R))
    (h12 : φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 2 2 = 1) : Rˣ :=
  ⟨φ.rowMat (s2Basis R) 1 1, φ.rowMat (s2Basis R) 2 2, h12,
    mul_comm (φ.rowMat (s2Basis R) 1 1) (φ.rowMat (s2Basis R) 2 2) ▸ h12⟩

theorem s2AutUnitOfRowMat_val {R : Type*} [CommRing R] (φ : NonUnitalAlgAut R (S2 R))
    (h12 : φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 2 2 = 1) :
    (s2AutUnitOfRowMat φ h12 : R) = φ.rowMat (s2Basis R) 1 1 := (rfl)

theorem s2AutUnitOfRowMat_eq {R : Type*} [CommRing R] (φ : NonUnitalAlgAut R (S2 R))
    (h12 : φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 2 2 = 1) {l : Rˣ}
    (hl : φ.rowMat (s2Basis R) 1 1 = (l : R)) :
    s2AutUnitOfRowMat φ h12 = l :=
  Units.ext ((s2AutUnitOfRowMat_val φ h12).trans hl)

end Helpers

/-! ### 2. Left annihilator and initial row-matrix constraints -/

section LeftAnnihilator

/-- The left annihilator `{z : S2 R | ∀ y : S2 R, z * y = 0}` of `S2 R` as an `R`-submodule. -/
def s2LeftAnnihilator (R : Type*) [CommRing R] : Submodule R (S2 R) where
  carrier := {z : S2 R | ∀ y : S2 R, z * y = 0}
  zero_mem' y := zero_mul y
  add_mem' ha hb y := by rw [add_mul, ha y, hb y, add_zero]
  smul_mem' r a ha y := by rw [smul_mul_assoc, ha y, smul_zero]

theorem s2LeftAnnihilator_def (R : Type*) [CommRing R] :
    (s2LeftAnnihilator R : Set (S2 R)) = {z : S2 R | ∀ y : S2 R, z * y = 0} := (rfl)

@[simp]
theorem mem_s2LeftAnnihilator_iff {R : Type*} [CommRing R] {z : S2 R} :
    z ∈ s2LeftAnnihilator R ↔ ∀ y : S2 R, z * y = 0 := Iff.rfl

/-- Over any commutative ring `R`, the left annihilator of `S2 R` is `R • e₄`. -/
theorem s2LeftAnnihilator_eq_span (R : Type*) [CommRing R] :
    s2LeftAnnihilator R = Submodule.span R {s2Basis R 3} := by
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
  · have h0 : (z * s2Basis R 0).toFun 0 = 0 := congrArg (fun w : S2 R ↦ w.toFun 0) (hz _)
    have h1 : (z * s2Basis R 3).toFun 2 = 0 := congrArg (fun w : S2 R ↦ w.toFun 2) (hz _)
    have h2 : (z * s2Basis R 1).toFun 0 = 0 := congrArg (fun w : S2 R ↦ w.toFun 0) (hz _)
    simp only [S2.mul_toFun_zero, S2.mul_toFun_two, s2Basis_toFun, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, neg_eq_zero] at h0 h1 h2
    rw [show z = z.toFun 3 • s2Basis R 3 from s2_ext4 (by simp [h0]) (by simp [h1])
      (by simp [show z.toFun 2 = 0 by linear_combination -h2]) (by simp)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rintro z rfl y; apply s2_row3_mul_zero <;> simp

/-- Algebra automorphisms of `S2 R` preserve `s2LeftAnnihilator R`. -/
theorem NonUnitalAlgAut.map_s2LeftAnnihilator_mem {R : Type*} [CommRing R]
    (φ : NonUnitalAlgAut R (S2 R)) {z : S2 R} (hz : z ∈ s2LeftAnnihilator R) :
    φ z ∈ s2LeftAnnihilator R := fun y ↦ by
  rw [← φ.apply_inv_apply y, ← aut_map_mul, hz (φ⁻¹ y), aut_map_zero]

/-- Every `φ : NonUnitalAlgAut R (S2 R)` maps `e₄` to an invertible multiple of `e₄`. -/
theorem s2Aut_rowMat_three_eq {R : Type*} [CommRing R] (φ : NonUnitalAlgAut R (S2 R)) :
    (∀ j : Fin 4, j ≠ 3 → φ.rowMat (s2Basis R) 3 j = 0) ∧
      IsUnit (φ.rowMat (s2Basis R) 3 3) := by
  have he4 : s2Basis R 3 ∈ s2LeftAnnihilator R := by
    rw [s2LeftAnnihilator_eq_span]; exact Submodule.subset_span (Set.mem_singleton _)
  have hmem : ∀ (ψ : NonUnitalAlgAut R (S2 R)) (j : Fin 4),
      j ≠ 3 → ψ.rowMat (s2Basis R) 3 j = 0 := fun ψ j hj ↦ by
    have hspan : ψ (s2Basis R 3) ∈ Submodule.span R {s2Basis R 3} := by
      rw [← s2LeftAnnihilator_eq_span]; exact ψ.map_s2LeftAnnihilator_mem he4
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    rw [NonUnitalAlgAut.rowMat_apply, ← hc, s2Basis_repr, S2.smul_toFun, s2Basis_toFun,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj, mul_zero]
  have h1 := congrFun (congrFun (φ.rowMat_mul_inv (s2Basis R)) 3) 3
  have h2 := congrFun (congrFun (φ.rowMat_inv_mul (s2Basis R)) 3) 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq,
    hmem φ 0 (by decide), hmem φ 1 (by decide), hmem φ 2 (by decide),
    hmem φ⁻¹ 0 (by decide), hmem φ⁻¹ 1 (by decide), hmem φ⁻¹ 2 (by decide),
    zero_mul, zero_add] at h1 h2
  exact ⟨hmem φ, ⟨⟨φ.rowMat (s2Basis R) 3 3, φ⁻¹.rowMat (s2Basis R) 3 3, h1, h2⟩, rfl⟩⟩

/-- Initial row-0 equations for `φ : NonUnitalAlgAut R (S2 R)` over any commutative ring. -/
theorem s2Aut_rowMat_row0_eq_of_commRing {R : Type*} [CommRing R] (φ : NonUnitalAlgAut R (S2 R)) :
    φ.rowMat (s2Basis R) 0 1 = 0 ∧
      φ.rowMat (s2Basis R) 0 0 = φ.rowMat (s2Basis R) 0 0 * φ.rowMat (s2Basis R) 0 0 ∧
      φ.rowMat (s2Basis R) 0 2 = φ.rowMat (s2Basis R) 0 0 * φ.rowMat (s2Basis R) 0 2 ∧
      φ.rowMat (s2Basis R) 0 3 = 3 * (φ.rowMat (s2Basis R) 0 2 ^ 2) -
        3 * (φ.rowMat (s2Basis R) 0 0 * φ.rowMat (s2Basis R) 0 3) ∧
      (3 : R) * φ.rowMat (s2Basis R) 0 0 = 3 := by
  have he00 : φ (s2Basis R 0) * φ (s2Basis R 0) = -φ (s2Basis R 0) := by
    rw [← aut_map_mul, s2_e0_mul_e0, aut_map_neg]
  have hc1 := congrArg (fun z : S2 R ↦ z.toFun 1) he00
  simp only [S2.mul_toFun_one, S2.neg_toFun, s2RowMat_coord] at hc1
  have h01 : φ.rowMat (s2Basis R) 0 1 = 0 := by linear_combination hc1
  have hc0 := congrArg (fun z : S2 R ↦ z.toFun 0) he00
  have hc2 := congrArg (fun z : S2 R ↦ z.toFun 2) he00
  have hc3 := congrArg (fun z : S2 R ↦ z.toFun 3) he00
  simp only [S2.mul_toFun_zero, S2.mul_toFun_two, S2.mul_toFun_three, S2.neg_toFun,
    s2RowMat_coord, h01, mul_zero, zero_mul, add_zero, sub_zero] at hc0 hc2 hc3
  have h3d := congrArg (fun z : S2 R ↦ z.toFun 3)
    (by rw [← aut_map_mul, s2_e0_mul_e3, aut_map_smul] :
      φ (s2Basis R 0) * φ (s2Basis R 3) = (3 : R) • φ (s2Basis R 3))
  obtain ⟨h3j, h3u⟩ := s2Aut_rowMat_three_eq φ
  simp only [S2.mul_toFun_three, S2.smul_toFun, s2RowMat_coord, h3j 2 (by decide),
    mul_zero, sub_zero] at h3d
  exact ⟨h01, by linear_combination hc0, by linear_combination hc2, by linear_combination hc3,
    h3u.mul_right_cancel (by linear_combination h3d)⟩

/-- If `(3 : R)` is regular in `R`, then `f₁¹ = 1`, `f₁² = 0`, `4 * f₁⁴ = 3 * (f₁³)²`, and
`f₄⁴ ∈ Rˣ`. -/
theorem s2Aut_rowMat_initial_constraints {R : Type*} [CommRing R]
    (h3reg : ∀ x : R, (3 : R) * x = 0 → x = 0) (φ : NonUnitalAlgAut R (S2 R)) :
    (∀ j : Fin 4, j ≠ 3 → φ.rowMat (s2Basis R) 3 j = 0) ∧
      IsUnit (φ.rowMat (s2Basis R) 3 3) ∧ φ.rowMat (s2Basis R) 0 0 = 1 ∧
      φ.rowMat (s2Basis R) 0 1 = 0 ∧
      (4 : R) * φ.rowMat (s2Basis R) 0 3 = 3 * (φ.rowMat (s2Basis R) 0 2 ^ 2) := by
  obtain ⟨h3j, h3u⟩ := s2Aut_rowMat_three_eq φ
  obtain ⟨h01, _, _, h03, h30⟩ := s2Aut_rowMat_row0_eq_of_commRing φ
  have h00 : φ.rowMat (s2Basis R) 0 0 = 1 :=
    by linear_combination h3reg _ (by linear_combination h30 :
      (3 : R) * (φ.rowMat (s2Basis R) 0 0 - 1) = 0)
  rw [h00, one_mul] at h03
  exact ⟨h3j, h3u, h00, h01, by linear_combination h03⟩

/-- Zero pattern `\eqref{pattern}` for `φ.rowMat (s2Basis R)` when `3` is regular in `R`. -/
theorem s2Aut_pattern_three_reg {R : Type*} [CommRing R]
    (h3reg : ∀ x : R, (3 : R) * x = 0 → x = 0) (φ : NonUnitalAlgAut R (S2 R)) :
    φ.rowMat (s2Basis R) 0 1 = 0 ∧ φ.rowMat (s2Basis R) 2 0 = 0 ∧
      φ.rowMat (s2Basis R) 2 1 = 0 ∧ (∀ j : Fin 4, j ≠ 3 → φ.rowMat (s2Basis R) 3 j = 0) := by
  obtain ⟨h3j, h3u, _, h01, _⟩ := s2Aut_rowMat_initial_constraints h3reg φ
  have he23 : φ (s2Basis R 2) * φ (s2Basis R 3) = 0 := by
    rw [← aut_map_mul, s2_e2_mul_e3, aut_map_zero]
  have h23_2 := congrArg (fun z : S2 R ↦ z.toFun 2) he23
  have h23_3 := congrArg (fun z : S2 R ↦ z.toFun 3) he23
  simp only [S2.mul_toFun_two, S2.mul_toFun_three, S2.zero_toFun, s2RowMat_coord,
    h3j 0 (by decide), h3j 2 (by decide), mul_zero, zero_add, sub_zero] at h23_2 h23_3
  exact ⟨h01, h3reg _ (h3u.mul_right_cancel (by linear_combination h23_3)),
    h3u.mul_right_cancel (by linear_combination h23_2), h3j⟩

/-- Full algebraic constraints on `φ.rowMat (s2Basis R)` when `3` is regular in `R`. -/
theorem s2Aut_constraints_of_three_reg {R : Type*} [CommRing R]
    (h3reg : ∀ x : R, (3 : R) * x = 0 → x = 0) (φ : NonUnitalAlgAut R (S2 R)) :
    φ.rowMat (s2Basis R) 0 0 = 1 ∧ φ.rowMat (s2Basis R) 0 1 = 0 ∧
      4 * φ.rowMat (s2Basis R) 0 3 = 3 * φ.rowMat (s2Basis R) 0 2 ^ 2 ∧
      φ.rowMat (s2Basis R) 2 0 = 0 ∧ φ.rowMat (s2Basis R) 2 1 = 0 ∧
      φ.rowMat (s2Basis R) 3 0 = 0 ∧ φ.rowMat (s2Basis R) 3 1 = 0 ∧
      φ.rowMat (s2Basis R) 3 2 = 0 ∧ IsUnit (φ.rowMat (s2Basis R) 1 1) ∧
      φ.rowMat (s2Basis R) 2 2 * φ.rowMat (s2Basis R) 1 1 = 1 ∧
      φ.rowMat (s2Basis R) 3 3 = φ.rowMat (s2Basis R) 2 2 ^ 2 ∧
      2 * φ.rowMat (s2Basis R) 2 2 * φ.rowMat (s2Basis R) 1 0 = φ.rowMat (s2Basis R) 0 2 ∧
      3 * φ.rowMat (s2Basis R) 2 2 * φ.rowMat (s2Basis R) 1 2 = φ.rowMat (s2Basis R) 0 3 ∧
      φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 1 3 =
        φ.rowMat (s2Basis R) 1 0 * φ.rowMat (s2Basis R) 1 2 ∧
      2 * φ.rowMat (s2Basis R) 2 3 = 3 * φ.rowMat (s2Basis R) 0 2 * φ.rowMat (s2Basis R) 2 2 := by
  obtain ⟨h3j, _, h00, h01, h403⟩ := s2Aut_rowMat_initial_constraints h3reg φ
  obtain ⟨_, h20, h21, _⟩ := s2Aut_pattern_three_reg h3reg φ
  obtain ⟨hN01, _, hN21, hN3j⟩ := s2Aut_pattern_three_reg h3reg φ⁻¹
  have h30 := h3j 0 (by decide); have h31 := h3j 1 (by decide); have h32 := h3j 2 (by decide)
  have hMN11 : φ.rowMat (s2Basis R) 1 1 * φ⁻¹.rowMat (s2Basis R) 1 1 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_mul_inv (s2Basis R)) 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq,
      hN01, hN21, hN3j 1 (by decide)] at h
    linear_combination h
  have hNM11 : φ⁻¹.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 1 1 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_inv_mul (s2Basis R)) 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq, h01, h21, h31] at h
    linear_combination h
  have hc22 := congrArg (fun z : S2 R ↦ z.toFun 3)
    (by rw [← aut_map_mul, s2_e2_mul_e2, aut_map_smul] :
      φ (s2Basis R 2) * φ (s2Basis R 2) = (-3 : R) • φ (s2Basis R 3))
  simp only [S2.mul_toFun_three, S2.smul_toFun, s2RowMat_coord, h20, zero_mul] at hc22
  have h33 : φ.rowMat (s2Basis R) 3 3 = φ.rowMat (s2Basis R) 2 2 ^ 2 := by
    have hdiff : (3 : R) * (φ.rowMat (s2Basis R) 3 3 - φ.rowMat (s2Basis R) 2 2 ^ 2) = 0 := by
      linear_combination hc22
    exact sub_eq_zero.mp (h3reg _ hdiff)
  have he21 : φ (s2Basis R 2) * φ (s2Basis R 1) = -φ (s2Basis R 0) := by
    rw [← aut_map_mul, s2_e2_mul_e1, aut_map_neg]
  have hc21_0 := congrArg (fun z : S2 R ↦ z.toFun 0) he21
  have hc21_2 := congrArg (fun z : S2 R ↦ z.toFun 2) he21
  have hc21_3 := congrArg (fun z : S2 R ↦ z.toFun 3) he21
  simp only [S2.mul_toFun_zero, S2.mul_toFun_two, S2.mul_toFun_three, S2.neg_toFun,
    s2RowMat_coord, h20, h21, h00, mul_zero, zero_mul, neg_zero, add_zero]
    at hc21_0 hc21_2 hc21_3
  have hc11_2 := congrArg (fun z : S2 R ↦ z.toFun 2)
    (by rw [← aut_map_mul, s2_e1_mul_e1, aut_map_zero] : φ (s2Basis R 1) * φ (s2Basis R 1) = 0)
  simp only [S2.mul_toFun_two, S2.zero_toFun, s2RowMat_coord] at hc11_2
  have hc02_3 := congrArg (fun z : S2 R ↦ z.toFun 3)
    (by rw [← aut_map_mul, s2_e0_mul_e2] : φ (s2Basis R 0) * φ (s2Basis R 2) = φ (s2Basis R 2))
  simp only [S2.mul_toFun_three, s2RowMat_coord, h00, one_mul] at hc02_3
  exact ⟨h00, h01, h403, h20, h21, h30, h31, h32, ⟨⟨_, _, hMN11, hNM11⟩, rfl⟩,
    by linear_combination -hc21_0, h33, by linear_combination -hc21_2,
    by linear_combination -hc21_3, by linear_combination hc11_2, by linear_combination hc02_3⟩

end LeftAnnihilator

/-! ### 3. Case (A): `Invertible (2 : R)` and `Invertible (3 : R)` -/

section CaseA

/-- The matrix $w(\lambda, \mu)$ of equation `\eqref{tsrifeht}` in Case (A). -/
def s2AutMatA (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l : Rˣ) (m : R) : Matrix (Fin 4) (Fin 4) R :=
  let _ : Invertible (3 : R) := inferInstance
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then 1 else if j = 1 then 0 else if j = 2 then m else 3 * m ^ 2 * ⅟(2 : R) ^ 2
    else if i = 1 then
      if j = 0 then (l : R) * m * ⅟(2 : R) else if j = 1 then (l : R)
      else if j = 2 then (l : R) * m ^ 2 * ⅟(2 : R) ^ 2 else (l : R) * m ^ 3 * ⅟(2 : R) ^ 3
    else if i = 2 then
      if j = 2 then ((l⁻¹ : Rˣ) : R)
      else if j = 3 then 3 * m * ((l⁻¹ : Rˣ) : R) * ⅟(2 : R) else 0
    else if j = 3 then ((l⁻¹ : Rˣ) : R) ^ 2 else 0

theorem s2AutMatA_def (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l : Rˣ) (m : R) : s2AutMatA R l m = Matrix.of (fun i j ↦ s2AutMatA R l m i j) := rfl

@[simp]
theorem s2AutMatA_apply {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l : Rˣ) (m : R) (i j : Fin 4) :
    s2AutMatA R l m i j =
      if i = 0 then
        if j = 0 then 1 else if j = 1 then 0 else if j = 2 then m else 3 * m ^ 2 * ⅟(2 : R) ^ 2
      else if i = 1 then
        if j = 0 then (l : R) * m * ⅟(2 : R) else if j = 1 then (l : R)
        else if j = 2 then (l : R) * m ^ 2 * ⅟(2 : R) ^ 2 else (l : R) * m ^ 3 * ⅟(2 : R) ^ 3
      else if i = 2 then
        if j = 2 then ((l⁻¹ : Rˣ) : R)
        else if j = 3 then 3 * m * ((l⁻¹ : Rˣ) : R) * ⅟(2 : R) else 0
      else if j = 3 then ((l⁻¹ : Rˣ) : R) ^ 2 else 0 := (rfl)

@[simp]
theorem s2AutMatA_one (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)] :
    s2AutMatA R 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem s2AutMatA_mul {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l l' : Rˣ) (m m' : R) :
    s2AutMatA R l m * s2AutMatA R l' m' =
      s2AutMatA R (l * l') (m' + m * ((l'⁻¹ : Rˣ) : R)) := by
  have hl' : (l' : R) * ((l'⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l'
  have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, s2AutMatA_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, Units.val_mul,
      _root_.mul_inv_rev]
  all_goals (try (ring; done))
  · linear_combination -3 * m * m' * ((l'⁻¹ : Rˣ) : R) * ⅟(2 : R) * h2
  · linear_combination -((l : R) * m * ⅟(2 : R)) * hl'
  · linear_combination -(l : R) * m * m' * ⅟(2 : R) * h2 -
      (2 * (l : R) * m * m' * ⅟(2 : R) ^ 2 +
        (l : R) * m ^ 2 * ⅟(2 : R) ^ 2 * ((l'⁻¹ : Rˣ) : R)) * hl'
  · linear_combination -(3 * (l : R) * m * m' ^ 2 * ⅟(2 : R) ^ 3 +
      3 * (l : R) * m ^ 2 * m' * ((l'⁻¹ : Rˣ) : R) * ⅟(2 : R) ^ 3 +
      (l : R) * m ^ 3 * ((l'⁻¹ : Rˣ) : R) ^ 2 * ⅟(2 : R) ^ 3) * hl'

theorem s2AutMatA_mul_inv {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l : Rˣ) (m : R) : s2AutMatA R l m * s2AutMatA R l⁻¹ (-(m * (l : R))) = 1 := by
  rw [s2AutMatA_mul, mul_inv_cancel,
    show -(m * (l : R)) + m * ((((l⁻¹)⁻¹ : Rˣ)) : R) = 0 by simp [inv_inv], s2AutMatA_one]

theorem s2AutMatA_inv_mul {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l : Rˣ) (m : R) : s2AutMatA R l⁻¹ (-(m * (l : R))) * s2AutMatA R l m = 1 := by
  rw [s2AutMatA_mul, inv_mul_cancel,
    show m + -(m * (l : R)) * ((l⁻¹ : Rˣ) : R) = 0 by linear_combination -m * l.mul_inv,
    s2AutMatA_one]

private def s2AutMatAGL {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (l : Rˣ) (m : R) : GL (Fin 4) R :=
  ⟨s2AutMatA R l m, s2AutMatA R l⁻¹ (-(m * (l : R))),
    s2AutMatA_mul_inv l m, s2AutMatA_inv_mul l m⟩

/-- The subgroup of `GL (Fin 4) R` formed by the matrices `s2AutMatA R l m`. -/
def s2AutMatGroupA (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)] :
    Subgroup (GL (Fin 4) R) where
  carrier := {g | ∃ (l : Rˣ) (m : R), (g : Matrix (Fin 4) (Fin 4) R) = s2AutMatA R l m}
  mul_mem' := by
    rintro _ _ ⟨l₁, m₁, h₁⟩ ⟨l₂, m₂, h₂⟩
    exact ⟨l₁ * l₂, m₂ + m₁ * ((l₂⁻¹ : Rˣ) : R), by simp [Units.val_mul, h₁, h₂, s2AutMatA_mul]⟩
  one_mem' := ⟨1, 0, by simp⟩
  inv_mem' := by
    rintro g ⟨l, m, hg⟩
    rw [show g = s2AutMatAGL l m from Units.ext hg]; exact ⟨l⁻¹, -(m * (l : R)), rfl⟩

@[simp]
theorem mem_s2AutMatGroupA_iff {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (g : GL (Fin 4) R) :
    g ∈ s2AutMatGroupA R ↔
      ∃ (l : Rˣ) (m : R), (g : Matrix (Fin 4) (Fin 4) R) = s2AutMatA R l m := Iff.rfl

private def s2AutMatGroupUnit {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (g : s2AutMatGroupA R) : Rˣ :=
  ⟨(g.1 : Matrix (Fin 4) (Fin 4) R) 1 1, (g.1 : Matrix (Fin 4) (Fin 4) R) 2 2,
    by rcases SetLike.coe_mem g with ⟨l, m, hm⟩; simp [hm],
    by rcases SetLike.coe_mem g with ⟨l, m, hm⟩; simp [hm]⟩

private lemma s2AutMatGroupUnit_of_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (g : s2AutMatGroupA R) {l : Rˣ} {m : R}
    (hg : (g.1 : Matrix (Fin 4) (Fin 4) R) = s2AutMatA R l m) :
    s2AutMatGroupUnit g = l :=
  Units.ext (by simp [s2AutMatGroupUnit, hg])

/-- The matrix-level isomorphism $w(\lambda, \mu) \mapsto \begin{pmatrix} 1 & \mu \\ 0 &
\lambda^{-1} \end{pmatrix}$ between `s2AutMatGroupA R` and `aff2Subgroup R`. -/
def s2AutMatGroupAEquivAff2 (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)] :
    s2AutMatGroupA R ≃* aff2Subgroup R where
  toFun g := aff2Mk ((g.1 : Matrix (Fin 4) (Fin 4) R) 0 2) (s2AutMatGroupUnit g)⁻¹
  invFun h :=
    let t := aff2DiagUnit h
    ⟨s2AutMatAGL t⁻¹ ((h.1 : Matrix (Fin 2) (Fin 2) R) 0 1), ⟨t⁻¹, _, rfl⟩⟩
  left_inv := fun ⟨g, l, m, hm⟩ ↦ by
    apply Subtype.ext; apply Units.ext; dsimp only
    have hu := s2AutMatGroupUnit_of_eq ⟨g, l, m, hm⟩ hm
    have h02 : (g : Matrix (Fin 4) (Fin 4) R) 0 2 = m := by simp [hm]
    simp [s2AutMatAGL, aff2DiagUnit_aff2Mk, hu, h02, hm]
  right_inv h := by
    rcases eq_aff2Mk h with ⟨x, u, rfl⟩; apply Subtype.ext; apply Units.ext; dsimp only
    have hg : ((⟨s2AutMatAGL (aff2DiagUnit (aff2Mk x u))⁻¹
        (((aff2Mk x u).1 : Matrix (Fin 2) (Fin 2) R) 0 1),
        ⟨(aff2DiagUnit (aff2Mk x u))⁻¹, _, rfl⟩⟩ : s2AutMatGroupA R).1 :
        Matrix (Fin 4) (Fin 4) R) = s2AutMatA R u⁻¹ x := by
      simp [s2AutMatAGL]
    rw [s2AutMatGroupUnit_of_eq _ hg, inv_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [s2AutMatAGL]
  map_mul' := fun ⟨g₁, l₁, m₁, h₁⟩ ⟨g₂, l₂, m₂, h₂⟩ ↦ by
    have hu₁ := s2AutMatGroupUnit_of_eq ⟨g₁, l₁, m₁, h₁⟩ h₁
    have hu₂ := s2AutMatGroupUnit_of_eq ⟨g₂, l₂, m₂, h₂⟩ h₂
    have hm12 : ((g₁ * g₂ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
        s2AutMatA R (l₁ * l₂) (m₂ + m₁ * ((l₂⁻¹ : Rˣ) : R)) := by
      simp [Units.val_mul, h₁, h₂, s2AutMatA_mul]
    have hu12 := s2AutMatGroupUnit_of_eq
      ⟨g₁ * g₂, l₁ * l₂, m₂ + m₁ * ((l₂⁻¹ : Rˣ) : R), hm12⟩ hm12
    change aff2Mk _ _ = aff2Mk _ _ * aff2Mk _ _; rw [aff2Mk_mul]; congr 1
    · simp [hm12, h₁, h₂, hu₂]
    · rw [show (⟨g₁, l₁, m₁, h₁⟩ * ⟨g₂, l₂, m₂, h₂⟩ : s2AutMatGroupA R) =
          ⟨g₁ * g₂, l₁ * l₂, m₂ + m₁ * ((l₂⁻¹ : Rˣ) : R), hm12⟩ from rfl,
        hu12, hu₁, hu₂, _root_.mul_inv_rev, mul_comm]

theorem s2AutMatGroupAEquivAff2_apply_of_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] {g : s2AutMatGroupA R} {l : Rˣ} {m : R}
    (hg : (g.1 : Matrix (Fin 4) (Fin 4) R) = s2AutMatA R l m) :
    s2AutMatGroupAEquivAff2 R g = aff2Mk m l⁻¹ := by
  have hu := s2AutMatGroupUnit_of_eq g hg
  change aff2Mk ((g.1 : Matrix (Fin 4) (Fin 4) R) 0 2) (s2AutMatGroupUnit g)⁻¹ = aff2Mk m l⁻¹
  simp [hg, hu]

@[simp]
theorem s2AutMatGroupAEquivAff2_symm_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (x : R) (t : Rˣ) :
    (((s2AutMatGroupAEquivAff2 R).symm (aff2Mk x t)).1 : Matrix (Fin 4) (Fin 4) R) =
      s2AutMatA R t⁻¹ x := by
  change (s2AutMatAGL (aff2DiagUnit (aff2Mk x t))⁻¹ _ : Matrix (Fin 4) (Fin 4) R) =
    s2AutMatA R t⁻¹ x
  simp [s2AutMatAGL]

/-- The Case (A) automorphism of `S2 R` whose row matrix is `s2AutMatA R l m`. -/
noncomputable def s2AutA (R : Type*) [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (m : R) (l : Rˣ) : NonUnitalAlgAut R (S2 R) :=
  s2AutOfRowMat (s2AutMatA R l m) (s2AutMatA R l⁻¹ (-(m * (l : R))))
    (s2AutMatA_mul_inv l m) (s2AutMatA_inv_mul l m) (by
      have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
      have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
      refine s2RowLin_preserves_mul_of_table (s2AutMatA R l m) (by simp) (by simp) (by simp)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        apply s2_ext4
        all_goals simp only [Fin.isValue, S2.neg_toFun, S2.smul_toFun, S2.zero_toFun, neg_smul,
          S2.mul_toFun_zero, S2.mul_toFun_one, S2.mul_toFun_two, S2.mul_toFun_three,
          s2RowLin_s2Basis_toFun, s2AutMatA_apply, Fin.reduceEq, ↓reduceIte, one_ne_zero]
        all_goals (try (ring; done))
      · linear_combination -3 * m ^ 2 * (1 + 2 * ⅟(2 : R)) * h2
      · linear_combination -(l : R) * m * h2
      · linear_combination -2 * (l : R) * m ^ 2 * ⅟(2 : R) * h2
      · linear_combination -3 * (l : R) * m ^ 3 * ⅟(2 : R) ^ 2 * h2
      · linear_combination -3 * m * ((l⁻¹ : Rˣ) : R) * h2
      · linear_combination 2 * (l : R) * m * h2
      · linear_combination (l : R) * m ^ 2 * ⅟(2 : R) * h2
      · linear_combination -3 * (l : R) * m ^ 3 * ⅟(2 : R) ^ 2 * h2
      · linear_combination -2 * hl
      · linear_combination -4 * m * ⅟(2 : R) * hl - 2 * m * h2
      · linear_combination -6 * m ^ 2 * ⅟(2 : R) ^ 2 * hl
      · linear_combination -((l⁻¹ : Rˣ) : R) * hl
      · linear_combination -3 * m * ((l⁻¹ : Rˣ) : R) * ⅟(2 : R) * hl
      · linear_combination -3 * m * ((l⁻¹ : Rˣ) : R) * h2
      · linear_combination hl
      · linear_combination 2 * m * ⅟(2 : R) * hl + m * h2
      · linear_combination 3 * m ^ 2 * ⅟(2 : R) ^ 2 * hl)

@[simp]
theorem s2AutA_rowMat {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (m : R) (l : Rˣ) : (s2AutA R m l).rowMat (s2Basis R) = s2AutMatA R l m :=
  s2AutOfRowMat_rowMat _ _ _ _ _

@[simp]
theorem s2AutA_toFun {R : Type*} [CommRing R] [Invertible (2 : R)] [Invertible (3 : R)]
    (m : R) (l : Rˣ) (x : S2 R) (k : Fin 4) :
    (s2AutA R m l x).toFun k = ∑ i : Fin 4, x.toFun i * s2AutMatA R l m i k := (rfl)

/-- Every `φ : NonUnitalAlgAut R (S2 R)` in Case (A) has row matrix `s2AutMatA R l m` for unique
`(l, m)`. -/
theorem s2Aut_rowMat_eq_s2AutMatA {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (φ : NonUnitalAlgAut R (S2 R)) :
    ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = s2AutMatA R p.1 p.2 := by
  have h3reg : ∀ x : R, (3 : R) * x = 0 → x = 0 := fun x hx ↦ by
    calc x = ⅟(3 : R) * ((3 : R) * x) := by rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = 0 := by rw [hx, mul_zero]
  have h2inv : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  have h3inv : (3 : R) * ⅟(3 : R) = 1 := mul_invOf_self 3
  obtain ⟨h00, h01, h403, h20, h21, h30, h31, h32, ⟨l, hl⟩, h22_11, h33, hc21_2, hc21_3,
    hc11_2, hc02_3⟩ := s2Aut_constraints_of_three_reg h3reg φ
  set M := φ.rowMat (s2Basis R); let m : R := M 0 2
  have hli : M 1 1 * ((l⁻¹ : Rˣ) : R) = 1 := by rw [← hl]; exact Units.mul_inv l
  have h22_eq : M 2 2 = ((l⁻¹ : Rˣ) : R) := by
    rw [← one_mul ((l⁻¹ : Rˣ) : R), ← h22_11, mul_assoc, hli, mul_one]
  have hlu : (l : R) * M 2 2 = 1 := by rw [hl, mul_comm]; exact h22_11
  have h03 : M 0 3 = 3 * m ^ 2 * ⅟(2 : R) ^ 2 := by
    linear_combination ⅟(2 : R) ^ 2 * h403 - M 0 3 * (2 * ⅟(2 : R) + 1) * h2inv
  have h10 : M 1 0 = (l : R) * m * ⅟(2 : R) := by
    linear_combination (l : R) * ⅟(2 : R) * hc21_2 - 2 * ⅟(2 : R) * M 1 0 * hlu - M 1 0 * h2inv
  have h12 : M 1 2 = (l : R) * m ^ 2 * ⅟(2 : R) ^ 2 := by
    linear_combination (l : R) * ⅟(3 : R) * (hc21_3 + h03) - 3 * ⅟(3 : R) * M 1 2 * hlu -
      (M 1 2 - (l : R) * m ^ 2 * ⅟(2 : R) ^ 2) * h3inv
  have h13 : M 1 3 = (l : R) * m ^ 3 * ⅟(2 : R) ^ 3 := by
    rw [show M 1 3 = ((l⁻¹ : Rˣ) : R) * (M 1 1 * M 1 3) by
      rw [← h22_eq, ← mul_assoc, h22_11, one_mul], hc11_2, h10, h12]
    linear_combination (l : R) * m ^ 3 * ⅟(2 : R) ^ 3 * Units.inv_mul l
  have h23 : M 2 3 = 3 * m * ((l⁻¹ : Rˣ) : R) * ⅟(2 : R) := by
    linear_combination ⅟(2 : R) * hc02_3 + 3 * m * ⅟(2 : R) * h22_eq - M 2 3 * h2inv
  refine ⟨⟨l, m⟩, ?_, fun ⟨l', m'⟩ hmat ↦ Prod.ext
    (Units.ext (by simpa [M, hl] using (congrFun (congrFun hmat 1) 1).symm))
    (by simpa [M, m] using (congrFun (congrFun hmat 0) 2).symm)⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00, h01, h03, h10, ← hl, h12, h13, h20, h21, h22_eq, h23, h30, h31, h32, h33, m]

private noncomputable def s2AutCaseAUnit {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (φ : NonUnitalAlgAut R (S2 R)) : Rˣ :=
  s2AutUnitOfRowMat φ (by
    obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatA φ; rw [hmat]; simp [Units.mul_inv])

private lemma s2AutCaseAUnit_of_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] {φ : NonUnitalAlgAut R (S2 R)} {l : Rˣ} {m : R}
    (hc : φ.rowMat (s2Basis R) = s2AutMatA R l m) :
    s2AutCaseAUnit φ = l :=
  s2AutUnitOfRowMat_eq φ _ (by rw [hc, s2AutMatA_apply]; simp)

/-- In Case (A), `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R` via
$\varphi \mapsto \begin{pmatrix} 1 & -\mu\lambda \\ 0 & \lambda \end{pmatrix}$. -/
noncomputable def s2AutEquivAff2CaseA (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] : NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R where
  toFun φ := aff2Mk (-(φ.rowMat (s2Basis R) 0 2 * φ.rowMat (s2Basis R) 1 1)) (s2AutCaseAUnit φ)
  invFun h :=
    let t := aff2DiagUnit h
    s2AutA R (-((h.1 : Matrix (Fin 2) (Fin 2) R) 0 1 * ((t⁻¹ : Rˣ) : R))) t
  left_inv φ := by
    obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatA φ
    apply NonUnitalAlgAut.rowMat_inj (s2Basis R); dsimp only
    have hl := s2AutCaseAUnit_of_eq hmat
    rw [s2AutA_rowMat, aff2DiagUnit_aff2Mk, aff2Mk_coe_01, hl, hmat]; congr 1
    simp only [s2AutMatA_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination m * Units.mul_inv l
  right_inv h := by
    rcases eq_aff2Mk h with ⟨x, u, rfl⟩; apply Subtype.ext; apply Units.ext; dsimp only
    rw [aff2DiagUnit_aff2Mk, aff2Mk_coe_01]
    have hu : s2AutCaseAUnit (s2AutA R (-(x * ((u⁻¹ : Rˣ) : R))) u) = u :=
      s2AutCaseAUnit_of_eq (s2AutA_rowMat _ _)
    have h02 : (s2AutA R (-(x * ((u⁻¹ : Rˣ) : R))) u).rowMat (s2Basis R) 0 2 =
        -(x * ((u⁻¹ : Rˣ) : R)) := by rw [s2AutA_rowMat]; simp
    have h11 : (s2AutA R (-(x * ((u⁻¹ : Rˣ) : R))) u).rowMat (s2Basis R) 1 1 = (u : R) := by
      rw [s2AutA_rowMat]; simp
    rw [hu, h02, h11]; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' φ ψ := by
    obtain ⟨⟨l₁, m₁⟩, h₁, _⟩ := s2Aut_rowMat_eq_s2AutMatA φ
    obtain ⟨⟨l₂, m₂⟩, h₂, _⟩ := s2Aut_rowMat_eq_s2AutMatA ψ
    have h12 : (φ * ψ).rowMat (s2Basis R) =
        s2AutMatA R (l₁ * l₂) (m₁ + m₂ * ((l₁⁻¹ : Rˣ) : R)) := by
      rw [NonUnitalAlgAut.rowMat_mul, h₁, h₂, s2AutMatA_mul, mul_comm l₂ l₁]
    change aff2Mk _ (s2AutCaseAUnit (φ * ψ)) =
      aff2Mk _ (s2AutCaseAUnit φ) * aff2Mk _ (s2AutCaseAUnit ψ)
    rw [aff2Mk_mul, s2AutCaseAUnit_of_eq h₁, s2AutCaseAUnit_of_eq h₂, s2AutCaseAUnit_of_eq h12]
    congr 1; rw [h12, h₁, h₂]
    simp only [s2AutMatA_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Units.val_mul]
    linear_combination -(m₂ * (l₂ : R)) * Units.mul_inv l₁

@[simp]
theorem s2AutEquivAff2CaseA_symm_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (x : R) (t : Rˣ) :
    (s2AutEquivAff2CaseA R).symm (aff2Mk x t) = s2AutA R (-(x * ((t⁻¹ : Rˣ) : R))) t := by
  dsimp only [s2AutEquivAff2CaseA]; simp

@[simp]
theorem s2AutEquivAff2CaseA_s2AutA {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (m : R) (l : Rˣ) :
    s2AutEquivAff2CaseA R (s2AutA R m l) = aff2Mk (-(m * (l : R))) l := by
  apply (s2AutEquivAff2CaseA R).symm.injective
  rw [MulEquiv.symm_apply_apply, s2AutEquivAff2CaseA_symm_apply]
  congr 1; linear_combination -m * Units.mul_inv l

@[simp]
theorem s2AutEquivAff2CaseA_coe_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (φ : NonUnitalAlgAut R (S2 R)) (i j : Fin 2) :
    (((s2AutEquivAff2CaseA R φ : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then
        if j = 0 then 1
        else -(φ.rowMat (s2Basis R) 0 2 * φ.rowMat (s2Basis R) 1 1)
      else if j = 0 then 0 else φ.rowMat (s2Basis R) 1 1 := by
  change ((aff2Mk (-(φ.rowMat (s2Basis R) 0 2 * φ.rowMat (s2Basis R) 1 1))
    (s2AutCaseAUnit φ) : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) i j = _
  fin_cases i <;> fin_cases j <;> simp [s2AutCaseAUnit, s2AutUnitOfRowMat_val]

end CaseA

end Papers.arxiv_2301_00388
