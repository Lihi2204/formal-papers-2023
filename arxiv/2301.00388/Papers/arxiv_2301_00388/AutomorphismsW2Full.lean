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

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2301_00388.AutomorphismsW2
public import Papers.arxiv_2301_00388.W2FullLeftIdeals

import all Papers.arxiv_2301_00388.KantorAlgebras
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2.3 (Automorphisms of $W(2)$, Part 2): Full Characterization and $\mathbf{aut}(W(2))$

Formalization of Proposition `\label{actula}` and the automorphism group scheme isomorphism
$\mathbf{aut}(W(2)) \cong \mathbf{Aff}_2$ over fields of characteristic not $2$ or $3$, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.w2FullSpan05`, `Papers.arxiv_2301_00388.w2FullSpan05_isLeftIdeal`,
  `Papers.arxiv_2301_00388.w2FullAut_map_span05_eq_self`,
  `Papers.arxiv_2301_00388.w2FullAut_fixes_four_leftIdeals`: six-dimensional left ideal $W_2(R)$
  inside $W(2)_R$ and invariance of the four canonical left ideals.
- `Papers.arxiv_2301_00388.w2FullAutMat`, `Papers.arxiv_2301_00388.w2FullAut`,
  `Papers.arxiv_2301_00388.w2FullAutRestrictToW2`,
  `Papers.arxiv_2301_00388.w2FullAut_rowMat_eq_w2FullAutMat`: explicit $8 \times 8$ matrices
  `\eqref{actula}` and uniqueness/existence classification when `1/2, 1/3 ∈ R`.
- `Papers.arxiv_2301_00388.w2FullAutEquivW2Aut`,
  `Papers.arxiv_2301_00388.w2FullAutEquivS2Aut`,
  `Papers.arxiv_2301_00388.w2FullAutEquivAff2`,
  `Papers.arxiv_2301_00388.w2FullAutEquivAffineGroup`: group isomorphisms with
  $\mathrm{Aut}_R(W_2(R))$, $\mathrm{Aut}_R(S_2(R))$, $\mathrm{Aff}_2(R)$, and
  `TauCeti.AffineGroup R`.
- `Papers.arxiv_2301_00388.w2FullRingMap`,
  `Papers.arxiv_2301_00388.w2FullScalarExtensionEquiv`,
  `Papers.arxiv_2301_00388.w2FullAutMap`, `Papers.arxiv_2301_00388.autFunctorW2Full`,
  `Papers.arxiv_2301_00388.autFunctorW2FullIsoAff2`: scalar extension and group scheme
  isomorphism $\mathbf{aut}(W(2)) \cong \mathbf{Aff}_2$.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra

/-! ### 1. Shared helpers for `W2Full R` automorphisms and row matrices -/

section Helpers

variable {R : Type*} [CommRing R]

/-- Coordinate `(θ (w2FullBasis R i)).toFun j` equals row-matrix entry
`θ.rowMat (w2FullBasis R) i j`. -/
theorem w2FullRowMat_coord (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 8) :
    (θ (w2FullBasis R i)).toFun j = θ.rowMat (w2FullBasis R) i j :=
  (w2FullBasis_repr _ _).symm.trans (NonUnitalAlgAut.rowMat_apply _ _ i j).symm

/-- Basis expansion `x = ∑ i, x.toFun i • w2FullBasis R i` in `W2Full R`. -/
theorem w2Full_eq_sum_basis (x : W2Full R) :
    x = ∑ i : Fin 8, x.toFun i • w2FullBasis R i := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_eight]

private lemma w2Full_toFun_sum_helper {ι : Type*} (s : Finset ι) (f : ι → W2Full R) (k : Fin 8) :
    (∑ i ∈ s, f i).toFun k = ∑ i ∈ s, (f i).toFun k := by
  induction s using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]

/-- The `R`-linear endomorphism of `W2Full R` with row-convention matrix `M` on `w2FullBasis R`.
-/
def w2FullRowLin (M : Matrix (Fin 8) (Fin 8) R) : W2Full R →ₗ[R] W2Full R where
  toFun x := ⟨fun k ↦ ∑ i : Fin 8, x.toFun i * M i k⟩
  map_add' _ _ := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext k; simp [Finset.mul_sum, mul_assoc]

@[simp] theorem w2FullRowLin_toFun (M : Matrix (Fin 8) (Fin 8) R) (x : W2Full R) (k : Fin 8) :
    (w2FullRowLin M x).toFun k = ∑ i : Fin 8, x.toFun i * M i k := (rfl)

theorem w2FullRowLin_w2FullBasis_toFun (M : Matrix (Fin 8) (Fin 8) R) (i k : Fin 8) :
    (w2FullRowLin M (w2FullBasis R i)).toFun k = M i k := by simp [w2FullRowLin]

theorem w2FullRowLin_comp (M N : Matrix (Fin 8) (Fin 8) R) (x : W2Full R) :
    w2FullRowLin M (w2FullRowLin N x) = w2FullRowLin (N * M) x := by
  ext k; simp only [w2FullRowLin_toFun, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem w2FullRowLin_one (x : W2Full R) :
    w2FullRowLin (1 : Matrix (Fin 8) (Fin 8) R) x = x := by
  ext k; simp [Matrix.one_apply]

/-- Build `NonUnitalAlgAut R (W2Full R)` from an invertible row matrix `M` preserving the basis
multiplication table. -/
noncomputable def w2FullAutOfRowMat (M N : Matrix (Fin 8) (Fin 8) R) (hMN : M * N = 1)
    (hNM : N * M = 1)
    (hmul : ∀ i j : Fin 8, w2FullRowLin M (w2FullBasis R i * w2FullBasis R j) =
      w2FullRowLin M (w2FullBasis R i) * w2FullRowLin M (w2FullBasis R j)) :
    NonUnitalAlgAut R (W2Full R) :=
  ⟨{ toFun := w2FullRowLin M, invFun := w2FullRowLin N
     left_inv := fun _ ↦ by rw [w2FullRowLin_comp, hMN, w2FullRowLin_one]
     right_inv := fun _ ↦ by rw [w2FullRowLin_comp, hNM, w2FullRowLin_one]
     map_add' := (w2FullRowLin M).map_add, map_smul' := (w2FullRowLin M).map_smul
     map_mul' := fun x y ↦ by
       conv_lhs => rw [w2Full_eq_sum_basis x, w2Full_eq_sum_basis y]
       conv_rhs => rw [w2Full_eq_sum_basis x, w2Full_eq_sum_basis y]
       simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
         map_smul, hmul] }⟩

@[simp] theorem w2FullAutOfRowMat_rowMat (M N : Matrix (Fin 8) (Fin 8) R) (hMN : M * N = 1)
    (hNM : N * M = 1)
    (hmul : ∀ i j : Fin 8, w2FullRowLin M (w2FullBasis R i * w2FullBasis R j) =
      w2FullRowLin M (w2FullBasis R i) * w2FullRowLin M (w2FullBasis R j)) :
    (w2FullAutOfRowMat M N hMN hNM hmul).rowMat (w2FullBasis R) = M := by
  ext i j; rw [NonUnitalAlgAut.rowMat_apply, w2FullBasis_repr]
  exact w2FullRowLin_w2FullBasis_toFun M i j

theorem w2FullAutOfRowMat_toFun (M N : Matrix (Fin 8) (Fin 8) R) (hMN : M * N = 1)
    (hNM : N * M = 1)
    (hmul : ∀ i j : Fin 8, w2FullRowLin M (w2FullBasis R i * w2FullBasis R j) =
      w2FullRowLin M (w2FullBasis R i) * w2FullRowLin M (w2FullBasis R j))
    (x : W2Full R) (k : Fin 8) :
    (w2FullAutOfRowMat M N hMN hNM hmul x).toFun k = ∑ i : Fin 8, x.toFun i * M i k := (rfl)

end Helpers

/-! ### 2. Six-dimensional left ideal `w2FullSpan05 R` and invariance of four left ideals -/

section Span05

variable (R : Type*) [CommRing R]

/-- The six-dimensional left ideal $W_2(R) = \bigoplus_{i=0}^5 R e_i$ (paper $e_1..e_6$) inside
$W(2)_R$. -/
noncomputable def w2FullSpan05 : Submodule R (W2Full R) :=
  w2FullSpan03 R ⊔ w2FullSpan45 R

theorem w2FullSpan05_def : w2FullSpan05 R = w2FullSpan03 R ⊔ w2FullSpan45 R := (rfl)

variable {R}

private lemma castAdd_ne_six (i : Fin 6) : Fin.castAdd 2 i ≠ 6 :=
  Fin.ext_iff.not.mpr (by simp; omega)

private lemma castAdd_ne_seven (i : Fin 6) : Fin.castAdd 2 i ≠ 7 :=
  Fin.ext_iff.not.mpr (by simp; omega)

private lemma w2ToW2Full_eq_sum (y : W2 R) :
    w2ToW2Full R y = ∑ i : Fin 6, y.toFun i • w2FullBasis R (Fin.castAdd 2 i) := by
  conv_lhs => rw [w2_eq_sum_basis y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, w2ToW2Full_basis]

@[simp]
theorem w2ToW2Full_toFun_castAdd (y : W2 R) (j : Fin 6) :
    (w2ToW2Full R y).toFun (Fin.castAdd 2 j) = y.toFun j := by
  rw [w2ToW2Full_eq_sum, w2Full_toFun_sum_helper]
  simp [Function.Injective.eq_iff (Fin.castAdd_injective 6 2)]

@[simp]
theorem w2ToW2Full_toFun_six (y : W2 R) : (w2ToW2Full R y).toFun 6 = 0 := by
  rw [w2ToW2Full_eq_sum, w2Full_toFun_sum_helper]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [castAdd_ne_six i]

@[simp]
theorem w2ToW2Full_toFun_seven (y : W2 R) : (w2ToW2Full R y).toFun 7 = 0 := by
  rw [w2ToW2Full_eq_sum, w2Full_toFun_sum_helper]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [castAdd_ne_seven i]

@[simp]
theorem mem_w2FullSpan05_iff (x : W2Full R) :
    x ∈ w2FullSpan05 R ↔ x.toFun 6 = 0 ∧ x.toFun 7 = 0 := by
  rw [w2FullSpan05_def, Submodule.mem_sup]; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha' := (mem_w2FullSpan03_iff a).mp ha
    obtain ⟨_, _, _, _, hb6, hb7⟩ := (mem_w2FullSpan45_iff b).mp hb
    exact ⟨by simp [hb6]; simpa using ha' 2, by simp [hb7]; simpa using ha' 3⟩
  · rintro ⟨h6, h7⟩
    let a : W2Full R := ⟨fun k ↦ if k.1 < 4 then x.toFun k else 0⟩
    let b : W2Full R := ⟨fun k ↦ if k = 4 ∨ k = 5 then x.toFun k else 0⟩
    have ha : a ∈ w2FullSpan03 R := (mem_w2FullSpan03_iff a).mpr fun i ↦ by
      simp only [a, Fin.val_natAdd]; split_ifs <;> [omega; rfl]
    have hb : b ∈ w2FullSpan45 R := (mem_w2FullSpan45_iff b).mpr (by simp [b])
    refine ⟨a, ha, b, hb, w2Full_ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [a, b, h6, h7]

theorem w2FullSpan05_isLeftIdeal : IsLeftIdealSubmodule R (w2FullSpan05 R) := fun _ x hx ↦ by
  obtain ⟨h6, h7⟩ := (mem_w2FullSpan05_iff x).mp hx
  rw [mem_w2FullSpan05_iff]; simp [h6, h7]

variable (R) in
theorem w2FullSpan05_eq_span :
    w2FullSpan05 R =
      Submodule.span R (Set.range fun i : Fin 6 ↦ w2FullBasis R (Fin.castAdd 2 i)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨h6, h7⟩ := (mem_w2FullSpan05_iff x).mp hx
    have hsum : x = ∑ i : Fin 6, x.toFun (Fin.castAdd 2 i) • w2FullBasis R (Fin.castAdd 2 i) :=
      w2Full_ext8 (by simp [Fin.sum_univ_six]) (by simp [Fin.sum_univ_six])
        (by simp [Fin.sum_univ_six]) (by simp [Fin.sum_univ_six])
        (by simp [Fin.sum_univ_six]) (by simp [Fin.sum_univ_six])
        (by simp [Fin.sum_univ_six, h6]) (by simp [Fin.sum_univ_six, h7])
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_w2FullSpan05_iff]; simp [castAdd_ne_six i, castAdd_ne_seven i]

theorem mem_w2FullSpan05_iff_exists_w2 (x : W2Full R) :
    x ∈ w2FullSpan05 R ↔ ∃ y : W2 R, w2ToW2Full R y = x := by
  rw [mem_w2FullSpan05_iff]
  refine ⟨fun ⟨h6, h7⟩ ↦ ⟨⟨fun i ↦ x.toFun (Fin.castAdd 2 i)⟩, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hc : ∀ j : Fin 6,
        (w2ToW2Full R ⟨fun i ↦ x.toFun (Fin.castAdd 2 i)⟩).toFun (Fin.castAdd 2 j) =
          x.toFun (Fin.castAdd 2 j) := fun j ↦ w2ToW2Full_toFun_castAdd _ j
    exact w2Full_ext8 (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
      ((w2ToW2Full_toFun_six _).trans h6.symm) ((w2ToW2Full_toFun_seven _).trans h7.symm)
  · rw [← hy]; exact ⟨w2ToW2Full_toFun_six y, w2ToW2Full_toFun_seven y⟩

variable (R) in
theorem w2FullSpan05_eq_range_w2ToW2Full :
    (w2FullSpan05 R : Set (W2Full R)) = Set.range (w2ToW2Full R) := by
  ext x; exact mem_w2FullSpan05_iff_exists_w2 x

/-- Over any commutative ring `R` with `1/2, 1/3 ∈ R`, every automorphism of $W(2)_R$ maps
`w2FullSpan05 R` onto itself. -/
theorem w2FullAut_map_span05_eq_self [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan05 R) =
      w2FullSpan05 R := by
  rw [w2FullSpan05_def, Submodule.map_sup, w2FullAut_map_span03_eq_self,
    w2FullAut_map_span45_eq_self]

/-- Proposition `\label{actula}` (left-ideal invariance): when `1/2, 1/3 ∈ R`, any automorphism
of $W(2)_R$ fixes the four canonical left ideals $\bigoplus_{i=1}^4 R e_i$,
$\bigoplus_{i=1}^6 R e_i$, $R e_5 \oplus R e_6$, and $R e_7 \oplus R e_8$. -/
theorem w2FullAut_fixes_four_leftIdeals [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan03 R) =
        w2FullSpan03 R ∧
      Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan05 R) =
        w2FullSpan05 R ∧
      Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan45 R) =
        w2FullSpan45 R ∧
      Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan67 R) =
        w2FullSpan67 R :=
  ⟨w2FullAut_map_span03_eq_self θ, w2FullAut_map_span05_eq_self θ,
    w2FullAut_map_span45_eq_self θ, w2FullAut_map_span67_eq_self θ⟩

end Span05

/-! ### 3. Explicit $8 \times 8$ matrices `\eqref{actula}` and automorphisms `w2FullAut` -/

section AutMatrices

/-- The $8 \times 8$ row-convention automorphism matrix of `\eqref{actula}` over any commutative
ring `R`. -/
def w2FullAutMat (R : Type*) [CommRing R] (x : R) (t : Rˣ) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j ↦
    if hi : i.1 < 6 then
      if hj : j.1 < 6 then w2AutMat R x t ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = 6 then if j = 6 then (t : R) else 0
    else if j = 6 then (t : R) * x else if j = 7 then 1 else 0

theorem w2FullAutMat_def (R : Type*) [CommRing R] (x : R) (t : Rˣ) :
    w2FullAutMat R x t = Matrix.of (fun i j ↦ w2FullAutMat R x t i j) := (rfl)

@[simp]
theorem w2FullAutMat_apply {R : Type*} [CommRing R] (x : R) (t : Rˣ) (i j : Fin 8) :
    w2FullAutMat R x t i j =
      if hi : i.1 < 6 then
        if hj : j.1 < 6 then w2AutMat R x t ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = 6 then if j = 6 then (t : R) else 0
      else if j = 6 then (t : R) * x else if j = 7 then 1 else 0 := (rfl)

theorem w2FullAutMat_castAdd {R : Type*} [CommRing R] (x : R) (t : Rˣ) (i j : Fin 6) :
    w2FullAutMat R x t (Fin.castAdd 2 i) (Fin.castAdd 2 j) = w2AutMat R x t i j := by simp

private lemma fin8_cases_6 (k : Fin 8) :
    (∃ i : Fin 6, Fin.castAdd 2 i = k) ∨ k = 6 ∨ k = 7 := by
  by_cases hk : k.1 < 6
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · exact Or.inr (by omega)

@[simp]
theorem w2FullAutMat_one (R : Type*) [CommRing R] : w2FullAutMat R 0 1 = 1 := by
  ext i j
  rcases fin8_cases_6 i with ⟨i₀, rfl⟩ | rfl | rfl <;>
    rcases fin8_cases_6 j with ⟨j₀, rfl⟩ | rfl | rfl <;>
    simp [Matrix.one_apply]
  · simp [Function.Injective.eq_iff (Fin.castAdd_injective 6 2)]
  · simp [castAdd_ne_six i₀]
  · simp [castAdd_ne_seven i₀]
  · simp [castAdd_ne_six j₀, (castAdd_ne_six j₀).symm]
  · simp [castAdd_ne_six j₀, castAdd_ne_seven j₀, (castAdd_ne_seven j₀).symm]

theorem w2FullAutMat_mul {R : Type*} [CommRing R] (x x' : R) (t t' : Rˣ) :
    w2FullAutMat R x t * w2FullAutMat R x' t' =
      w2FullAutMat R (x + x' * ((t⁻¹ : Rˣ) : R)) (t * t') := by
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add (a := 6) (b := 2), Fin.sum_univ_two]
  have hnat0 : Fin.natAdd 6 (0 : Fin 2) = 6 := rfl
  have hnat1 : Fin.natAdd 6 (1 : Fin 2) = 7 := rfl
  rw [hnat0, hnat1]
  rcases fin8_cases_6 i with ⟨i₀, rfl⟩ | rfl | rfl <;>
    rcases fin8_cases_6 j with ⟨j₀, rfl⟩ | rfl | rfl
  · have h6 : ∀ a : Fin 6, w2FullAutMat R x t (Fin.castAdd 2 a) 6 = 0 := fun _ ↦ by simp
    have h7 : ∀ a : Fin 6, w2FullAutMat R x t (Fin.castAdd 2 a) 7 = 0 := fun _ ↦ by simp
    simp only [w2FullAutMat_castAdd, h6, h7, zero_mul, add_zero]
    rw [← Matrix.mul_apply, w2AutMat_mul]
  · simp
  · simp
  · simp [castAdd_ne_six]
  · simp [Units.val_mul]
  · simp
  · simp [castAdd_ne_six, castAdd_ne_seven]
  · suffices (t : R) * x * (t' : R) + (t' : R) * x' =
        (t : R) * (t' : R) * (x + x' * ((t⁻¹ : Rˣ) : R)) by
      simpa [castAdd_ne_six, castAdd_ne_seven, Units.val_mul]
    linear_combination -((t' : R) * x') * ht
  · simp

theorem w2FullAutMat_mul_inv {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    w2FullAutMat R x t * w2FullAutMat R (-((t : R) * x)) t⁻¹ = 1 := by
  rw [w2FullAutMat_mul, mul_inv_cancel,
    show x + -((t : R) * x) * ((t⁻¹ : Rˣ) : R) = 0 by linear_combination -x * Units.mul_inv t,
    w2FullAutMat_one]

theorem w2FullAutMat_inv_mul {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    w2FullAutMat R (-((t : R) * x)) t⁻¹ * w2FullAutMat R x t = 1 := by
  rw [w2FullAutMat_mul, inv_mul_cancel,
    show -((t : R) * x) + x * ((((t⁻¹)⁻¹ : Rˣ)) : R) = 0 by simp; ring, w2FullAutMat_one]

private lemma w2FullRowLin_w2FullAutMat_w2ToW2Full {R : Type*} [CommRing R] (x : R) (t : Rˣ)
    (y : W2 R) :
    w2FullRowLin (w2FullAutMat R x t) (w2ToW2Full R y) = w2ToW2Full R (w2Aut R x t y) := by
  ext k
  rw [w2FullRowLin_toFun, Fin.sum_univ_add (a := 6) (b := 2), Fin.sum_univ_two]
  have hnat0 : Fin.natAdd 6 (0 : Fin 2) = 6 := rfl
  have hnat1 : Fin.natAdd 6 (1 : Fin 2) = 7 := rfl
  rw [hnat0, hnat1]
  simp only [w2ToW2Full_toFun_six, w2ToW2Full_toFun_seven, zero_mul, add_zero,
    w2ToW2Full_toFun_castAdd]
  rcases fin8_cases_6 k with ⟨k₀, rfl⟩ | rfl | rfl
  · simp only [w2FullAutMat_castAdd, w2ToW2Full_toFun_castAdd, w2Aut_toFun]
  · simp
  · simp

private lemma w2FullRowLin_w2FullAutMat_coords {R : Type*} [CommRing R] (x : R) (t : Rˣ)
    (y : W2Full R) :
    let L := w2FullRowLin (w2FullAutMat R x t) y
    L.toFun 0 = y.toFun 0 + x * y.toFun 1 ∧
    L.toFun 1 = ((t⁻¹ : Rˣ) : R) * y.toFun 1 ∧
    L.toFun 2 = 2 * (t : R) * x * y.toFun 0 + (t : R) * x ^ 2 * y.toFun 1 + (t : R) * y.toFun 2 ∧
    L.toFun 3 = 3 * (t : R) ^ 2 * x ^ 2 * y.toFun 0 + (t : R) ^ 2 * x ^ 3 * y.toFun 1 +
      3 * (t : R) ^ 2 * x * y.toFun 2 + (t : R) ^ 2 * y.toFun 3 ∧
    L.toFun 4 = y.toFun 4 ∧
    L.toFun 5 = -((t : R) * x) * y.toFun 4 + (t : R) * y.toFun 5 ∧
    L.toFun 6 = (t : R) * y.toFun 6 + (t : R) * x * y.toFun 7 ∧
    L.toFun 7 = y.toFun 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices y.toFun 0 + y.toFun 1 * x = y.toFun 0 + x * y.toFun 1 by
      simpa [Fin.sum_univ_eight, w2AutMat_apply, Fin.ext_iff, -Fin.val_eq_zero_iff]
    ring
  · suffices y.toFun 1 * ((t⁻¹ : Rˣ) : R) = ((t⁻¹ : Rˣ) : R) * y.toFun 1 by
      simpa [Fin.sum_univ_eight, w2AutMat_apply, Fin.ext_iff, -Fin.val_eq_zero_iff]
    ring
  · suffices y.toFun 0 * (2 * (t : R) * x) + y.toFun 1 * ((t : R) * x ^ 2) +
        y.toFun 2 * (t : R) =
        2 * (t : R) * x * y.toFun 0 + (t : R) * x ^ 2 * y.toFun 1 + (t : R) * y.toFun 2 by
      simpa [Fin.sum_univ_eight, w2AutMat_apply, Fin.ext_iff, -Fin.val_eq_zero_iff]
    ring
  · suffices y.toFun 0 * (3 * (t : R) ^ 2 * x ^ 2) + y.toFun 1 * ((t : R) ^ 2 * x ^ 3) +
        y.toFun 2 * (3 * (t : R) ^ 2 * x) + y.toFun 3 * (t : R) ^ 2 =
        3 * (t : R) ^ 2 * x ^ 2 * y.toFun 0 + (t : R) ^ 2 * x ^ 3 * y.toFun 1 +
          3 * (t : R) ^ 2 * x * y.toFun 2 + (t : R) ^ 2 * y.toFun 3 by
      simpa [Fin.sum_univ_eight, w2AutMat_apply, Fin.ext_iff, -Fin.val_eq_zero_iff]
    ring
  · simp [Fin.sum_univ_eight, w2AutMat_apply, Fin.ext_iff, -Fin.val_eq_zero_iff]
  · suffices y.toFun 4 * -((t : R) * x) + y.toFun 5 * (t : R) =
        -((t : R) * x) * y.toFun 4 + (t : R) * y.toFun 5 by
      simpa [Fin.sum_univ_eight, w2AutMat_apply, Fin.ext_iff, -Fin.val_eq_zero_iff]
    ring
  · suffices y.toFun 6 * (t : R) + y.toFun 7 * ((t : R) * x) =
        (t : R) * y.toFun 6 + (t : R) * x * y.toFun 7 by
      simpa [Fin.sum_univ_eight]
    ring
  · simp [Fin.sum_univ_eight]

private lemma w2FullRowLin_w2FullAutMat_basis6 {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 6) = (t : R) • w2FullBasis R 6 := by
  apply w2Full_ext8 <;> rw [w2FullRowLin_w2FullBasis_toFun] <;> simp

private lemma w2FullRowLin_w2FullAutMat_basis7 {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 7) =
      ((t : R) * x) • w2FullBasis R 6 + w2FullBasis R 7 := by
  apply w2Full_ext8 <;> rw [w2FullRowLin_w2FullBasis_toFun] <;> simp

private lemma w2FullAutMat_mul_e6 {R : Type*} [CommRing R] (x : R) (t : Rˣ) (y : W2Full R) :
    w2FullRowLin (w2FullAutMat R x t) (y * w2FullBasis R 6) =
      w2FullRowLin (w2FullAutMat R x t) y *
        w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 6) := by
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  obtain ⟨c0, c1, c2, _, c4, c5, c6, c7⟩ := w2FullRowLin_w2FullAutMat_coords x t y
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
    w2FullRowLin_w2FullAutMat_coords x t (y * w2FullBasis R 6)
  rw [w2FullRowLin_w2FullAutMat_basis6]
  apply w2Full_ext8 <;>
    simp only [d0, d1, d2, d3, d4, d5, d6, d7, W2Full.mul_toFun_zero, W2Full.mul_toFun_one,
      W2Full.mul_toFun_two, W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
      W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2Full.smul_toFun, w2FullBasis_toFun,
      Fin.reduceEq, ↓reduceIte, c0, c1, c2, c4, c5, c6, c7, mul_zero, mul_one, add_zero, sub_zero]
  all_goals (try (ring; done))
  linear_combination -(y.toFun 1 * ht)

private lemma w2FullAutMat_mul_e7 {R : Type*} [CommRing R] (x : R) (t : Rˣ) (y : W2Full R) :
    w2FullRowLin (w2FullAutMat R x t) (y * w2FullBasis R 7) =
      w2FullRowLin (w2FullAutMat R x t) y *
        w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 7) := by
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  obtain ⟨c0, c1, c2, _, c4, c5, c6, c7⟩ := w2FullRowLin_w2FullAutMat_coords x t y
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
    w2FullRowLin_w2FullAutMat_coords x t (y * w2FullBasis R 7)
  rw [w2FullRowLin_w2FullAutMat_basis7]
  apply w2Full_ext8 <;>
    simp only [d0, d1, d2, d3, d4, d5, d6, d7, W2Full.mul_toFun_zero, W2Full.mul_toFun_one,
      W2Full.mul_toFun_two, W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
      W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2Full.add_toFun, W2Full.smul_toFun,
      w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte, c0, c1, c2, c4, c5, c6, c7, mul_zero, mul_one,
      add_zero, zero_add, sub_zero]
  all_goals (try (ring; done))
  linear_combination -(x * y.toFun 1 * ht)

private lemma w2FullAutMat_e6_mul {R : Type*} [CommRing R] (x : R) (t : Rˣ) (y : W2Full R) :
    w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 6 * y) =
      w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 6) *
        w2FullRowLin (w2FullAutMat R x t) y := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := w2FullRowLin_w2FullAutMat_coords x t y
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
    w2FullRowLin_w2FullAutMat_coords x t (w2FullBasis R 6 * y)
  rw [w2FullRowLin_w2FullAutMat_basis6]
  apply w2Full_ext8 <;> simp [d0, d1, d2, d3, d4, d5, d6, d7, c0, c1, c2, c3, c4, c5, c6, c7] <;>
    ring

private lemma w2FullAutMat_e7_mul {R : Type*} [CommRing R] (x : R) (t : Rˣ) (y : W2Full R) :
    w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 7 * y) =
      w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R 7) *
        w2FullRowLin (w2FullAutMat R x t) y := by
  have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := w2FullRowLin_w2FullAutMat_coords x t y
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
    w2FullRowLin_w2FullAutMat_coords x t (w2FullBasis R 7 * y)
  rw [w2FullRowLin_w2FullAutMat_basis7]
  apply w2Full_ext8 <;>
    simp only [d0, d1, d2, d3, d4, d5, d6, d7, W2Full.mul_toFun_zero, W2Full.mul_toFun_one,
      W2Full.mul_toFun_two, W2Full.mul_toFun_three, W2Full.mul_toFun_four, W2Full.mul_toFun_five,
      W2Full.mul_toFun_six, W2Full.mul_toFun_seven, W2Full.add_toFun, W2Full.smul_toFun,
      w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte, c0, c1, c2, c3, c4, c5, c6, c7, mul_zero,
      mul_one, add_zero, zero_add]
  all_goals (try (ring; done))
  linear_combination -(x * y.toFun 1 * ht)

private lemma w2FullAutMat_preserves_basis_mul {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    ∀ i j : Fin 8,
      w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R i * w2FullBasis R j) =
        w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R i) *
          w2FullRowLin (w2FullAutMat R x t) (w2FullBasis R j) := by
  intro i j
  rcases fin8_cases_6 i with ⟨i₀, rfl⟩ | rfl | rfl <;>
    rcases fin8_cases_6 j with ⟨j₀, rfl⟩ | rfl | rfl
  · rw [← w2ToW2Full_basis R i₀, ← w2ToW2Full_basis R j₀, ← map_mul (w2ToW2Full R),
      w2FullRowLin_w2FullAutMat_w2ToW2Full, w2FullRowLin_w2FullAutMat_w2ToW2Full,
      w2FullRowLin_w2FullAutMat_w2ToW2Full, aut_map_mul, map_mul (w2ToW2Full R)]
  · exact w2FullAutMat_mul_e6 x t _
  · exact w2FullAutMat_mul_e7 x t _
  · exact w2FullAutMat_e6_mul x t _
  · exact w2FullAutMat_e6_mul x t _
  · exact w2FullAutMat_e6_mul x t _
  · exact w2FullAutMat_e7_mul x t _
  · exact w2FullAutMat_e7_mul x t _
  · exact w2FullAutMat_e7_mul x t _

/-- The automorphism `w2FullAut R x t : NonUnitalAlgAut R (W2Full R)` whose row matrix is
`w2FullAutMat R x t`, valid over any commutative ring `R`. -/
noncomputable def w2FullAut (R : Type*) [CommRing R] (x : R) (t : Rˣ) :
    NonUnitalAlgAut R (W2Full R) :=
  w2FullAutOfRowMat (w2FullAutMat R x t) (w2FullAutMat R (-((t : R) * x)) t⁻¹)
    (w2FullAutMat_mul_inv x t) (w2FullAutMat_inv_mul x t) (w2FullAutMat_preserves_basis_mul x t)

@[simp]
theorem w2FullAut_rowMat {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    (w2FullAut R x t).rowMat (w2FullBasis R) = w2FullAutMat R x t :=
  w2FullAutOfRowMat_rowMat _ _ _ _ _

@[simp]
theorem w2FullAut_toFun {R : Type*} [CommRing R] (x : R) (t : Rˣ) (a : W2Full R) (k : Fin 8) :
    (w2FullAut R x t a).toFun k = ∑ i : Fin 8, a.toFun i * w2FullAutMat R x t i k := (rfl)

theorem w2FullAut_one (R : Type*) [CommRing R] : w2FullAut R 0 1 = 1 :=
  NonUnitalAlgAut.rowMat_inj (w2FullBasis R)
    (by rw [w2FullAut_rowMat, w2FullAutMat_one, NonUnitalAlgAut.rowMat_one])

theorem w2FullAut_mul {R : Type*} [CommRing R] (x x' : R) (t t' : Rˣ) :
    w2FullAut R x t * w2FullAut R x' t' =
      w2FullAut R (x' + x * ((t'⁻¹ : Rˣ) : R)) (t * t') :=
  NonUnitalAlgAut.rowMat_inj (w2FullBasis R) (by
    rw [NonUnitalAlgAut.rowMat_mul, w2FullAut_rowMat, w2FullAut_rowMat, w2FullAut_rowMat,
      w2FullAutMat_mul, mul_comm t' t])

theorem w2FullAut_inv {R : Type*} [CommRing R] (x : R) (t : Rˣ) :
    (w2FullAut R x t)⁻¹ = w2FullAut R (-((t : R) * x)) t⁻¹ :=
  inv_eq_of_mul_eq_one_left (by
    rw [w2FullAut_mul, mul_comm t⁻¹ t, mul_inv_cancel,
      show x + -((t : R) * x) * ((t⁻¹ : Rˣ) : R) = 0 by linear_combination -x * Units.mul_inv t,
      w2FullAut_one])

end AutMatrices

/-! ### 4. Restriction to $W_2$ and Proposition `\label{actula}` -/

section RestrictionAndCharacterization

private noncomputable def w2FullToW2Mat {R : Type*} [CommRing R]
    (θ : NonUnitalAlgAut R (W2Full R)) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦ θ.rowMat (w2FullBasis R) (Fin.castAdd 2 i) (Fin.castAdd 2 j)

private lemma w2ToW2Full_w2RowLin_w2FullToW2Mat {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) (y : W2 R) :
    θ (w2ToW2Full R y) = w2ToW2Full R (w2RowLin (w2FullToW2Mat θ) y) := by
  have hmem : ∀ i : Fin 6, θ (w2FullBasis R (Fin.castAdd 2 i)) ∈ w2FullSpan05 R := fun i ↦ by
    rw [← w2FullAut_map_span05_eq_self θ]
    refine Submodule.mem_map.mpr ⟨w2FullBasis R (Fin.castAdd 2 i), ?_, rfl⟩
    rw [w2FullSpan05_eq_span]; exact Submodule.subset_span ⟨i, rfl⟩
  rw [w2_eq_sum_basis y, ← NonUnitalAlgAut.coe_toEquiv θ, map_sum (w2ToW2Full R),
    map_sum θ.toEquiv, map_sum (w2RowLin (w2FullToW2Mat θ)), map_sum (w2ToW2Full R)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [NonUnitalAlgAut.coe_toEquiv, map_smul, w2ToW2Full_basis]; congr 1
  obtain ⟨h6, h7⟩ := (mem_w2FullSpan05_iff _).mp (hmem i)
  have hc : ∀ j : Fin 6, (θ (w2FullBasis R (Fin.castAdd 2 i))).toFun (Fin.castAdd 2 j) =
      (w2ToW2Full R (w2RowLin (w2FullToW2Mat θ) (w2Basis R i))).toFun (Fin.castAdd 2 j) :=
    fun j ↦ by rw [w2ToW2Full_toFun_castAdd, w2RowLin_w2Basis_toFun, w2FullRowMat_coord]; rfl
  exact w2Full_ext8 (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
    (h6.trans (w2ToW2Full_toFun_six _).symm) (h7.trans (w2ToW2Full_toFun_seven _).symm)

/-- When `1/2, 1/3 ∈ R`, restriction along `w2ToW2Full R` gives a group homomorphism
`NonUnitalAlgAut R (W2Full R) →* NonUnitalAlgAut R (W2 R)`. -/
noncomputable def w2FullAutRestrictToW2 {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] : NonUnitalAlgAut R (W2Full R) →* NonUnitalAlgAut R (W2 R) where
  toFun θ :=
    let hmap := w2ToW2Full_w2RowLin_w2FullToW2Mat (R := R)
    ⟨{ toFun := w2RowLin (w2FullToW2Mat θ), invFun := w2RowLin (w2FullToW2Mat θ⁻¹)
       left_inv := fun y ↦ w2ToW2Full_inj R (by rw [← hmap θ⁻¹ _, ← hmap θ _, θ.inv_apply_apply])
       right_inv := fun y ↦ w2ToW2Full_inj R (by rw [← hmap θ _, ← hmap θ⁻¹ _, θ.apply_inv_apply])
       map_add' := (w2RowLin _).map_add, map_smul' := (w2RowLin _).map_smul
       map_mul' := fun y₁ y₂ ↦ w2ToW2Full_inj R (by
         rw [map_mul (w2ToW2Full R), ← hmap θ y₁, ← hmap θ y₂, ← aut_map_mul,
           ← map_mul (w2ToW2Full R), hmap θ]) }⟩
  map_one' := NonUnitalAlgAut.ext (NonUnitalAlgEquiv.ext fun y ↦ w2ToW2Full_inj R (by
    change w2ToW2Full R (w2RowLin (w2FullToW2Mat 1) y) = w2ToW2Full R y
    rw [← w2ToW2Full_w2RowLin_w2FullToW2Mat 1 y]; simp))
  map_mul' θ₁ θ₂ := NonUnitalAlgAut.ext (NonUnitalAlgEquiv.ext fun y ↦ w2ToW2Full_inj R (by
    change w2ToW2Full R (w2RowLin (w2FullToW2Mat (θ₁ * θ₂)) y) =
      w2ToW2Full R (w2RowLin (w2FullToW2Mat θ₁) (w2RowLin (w2FullToW2Mat θ₂) y))
    rw [← w2ToW2Full_w2RowLin_w2FullToW2Mat, ← w2ToW2Full_w2RowLin_w2FullToW2Mat,
      ← w2ToW2Full_w2RowLin_w2FullToW2Mat]; rfl))

@[simp]
theorem w2ToW2Full_w2FullAutRestrictToW2 {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) (y : W2 R) :
    w2ToW2Full R (w2FullAutRestrictToW2 θ y) = θ (w2ToW2Full R y) :=
  (w2ToW2Full_w2RowLin_w2FullToW2Mat θ y).symm

theorem w2FullAutRestrictToW2_rowMat {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 6) :
    (w2FullAutRestrictToW2 θ).rowMat (w2Basis R) i j =
      θ.rowMat (w2FullBasis R) (Fin.castAdd 2 i) (Fin.castAdd 2 j) := by
  rw [NonUnitalAlgAut.rowMat_apply, w2Basis_repr]
  change (w2RowLin (w2FullToW2Mat θ) (w2Basis R i)).toFun j = _
  rw [w2RowLin_w2Basis_toFun, w2FullToW2Mat, Matrix.of_apply]

/-- Proposition `\label{actula}`: over any commutative ring `R` with `1/2, 1/3 ∈ R`, every
`θ : NonUnitalAlgAut R (W2Full R)` has row matrix `w2FullAutMat R x t` for a unique
`(x, t) : R × Rˣ`. -/
theorem w2FullAut_rowMat_eq_w2FullAutMat {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃! p : R × Rˣ, θ.rowMat (w2FullBasis R) = w2FullAutMat R p.1 p.2 := by
  have h3reg : ∀ r : R, 3 * r = 0 → r = 0 := fun _ hr ↦
    (isUnit_of_invertible (3 : R)).mul_right_eq_zero.mp hr
  obtain ⟨⟨x, t⟩, hsub, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg (w2FullAutRestrictToW2 θ)
  obtain ⟨μ₆, lam6, δ₇, _, hθ5, hθ6, hθ7⟩ := w2FullAut_e6_e7_eq θ
  have h55_res : (w2FullAutRestrictToW2 θ).rowMat (w2Basis R) 5 5 = (t : R) := by
    rw [hsub, w2AutMat_apply]; simp
  have h55_full : θ.rowMat (w2FullBasis R) 5 5 = (lam6 : R) := by
    rw [← w2FullRowMat_coord, hθ5]; simp
  have hlam : lam6 = t := Units.ext <| by
    change θ.rowMat (w2FullBasis R) (Fin.castAdd 2 5) (Fin.castAdd 2 5) = (lam6 : R) at h55_full
    rw [← h55_full, ← w2FullAutRestrictToW2_rowMat θ 5 5, h55_res]
  have hspan05 : ∀ i : Fin 6, θ (w2FullBasis R (Fin.castAdd 2 i)) ∈ w2FullSpan05 R := fun i ↦ by
    rw [← w2FullAut_map_span05_eq_self θ]
    refine Submodule.mem_map.mpr ⟨w2FullBasis R (Fin.castAdd 2 i), ?_, rfl⟩
    rw [w2FullSpan05_eq_span]; exact Submodule.subset_span ⟨i, rfl⟩
  have hθ2_res : (w2FullAutRestrictToW2 θ) (w2Basis R 2) =
      (t : R) • w2Basis R 2 + (3 * (t : R) ^ 2 * x) • w2Basis R 3 := by
    apply w2_ext6
    all_goals rw [w2RowMat_coord, hsub, w2AutMat_apply]; simp [Fin.isValue, Fin.reduceEq]
  have hθ2 : θ (w2FullBasis R 2) =
      (t : R) • w2FullBasis R 2 + (3 * (t : R) ^ 2 * x) • w2FullBasis R 3 := by
    have h := w2ToW2Full_w2FullAutRestrictToW2 θ (w2Basis R 2)
    rw [w2ToW2Full_basis, hθ2_res, map_add, map_smul, map_smul, w2ToW2Full_basis,
      w2ToW2Full_basis] at h
    exact h.symm
  have he72 : θ (w2FullBasis R 7) * θ (w2FullBasis R 2) + θ (w2FullBasis R 2) = 0 := by
    rw [← aut_map_mul, ← NonUnitalAlgAut.coe_toEquiv θ, ← map_add θ.toEquiv,
      show w2FullBasis R 7 * w2FullBasis R 2 + w2FullBasis R 2 = 0 by
        apply w2Full_ext8 <;> simp, map_zero]
  have hc3 := congrArg (fun z : W2Full R ↦ z.toFun 3) he72
  rw [hθ7, hθ2] at hc3
  simp only [W2Full.add_toFun, W2Full.mul_toFun_three, W2Full.smul_toFun, W2Full.zero_toFun,
    w2FullBasis_toFun, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_mul,
    one_mul, add_zero, zero_add, sub_zero] at hc3
  have hδ₇ : δ₇ = (t : R) * x :=
    sub_eq_zero.mp (t.isUnit.mul_right_eq_zero.mp (h3reg _ (by linear_combination hc3)))
  refine ⟨⟨x, t⟩, ?_, fun ⟨x', t'⟩ h' ↦ Prod.ext
    (by
      have h10 := congrFun (congrFun h' 1) 0
      have h10_sub := congrFun (congrFun hsub 1) 0
      change θ.rowMat (w2FullBasis R) (Fin.castAdd 2 1) (Fin.castAdd 2 0) =
        w2FullAutMat R x' t' (Fin.castAdd 2 1) (Fin.castAdd 2 0) at h10
      rw [← w2FullAutRestrictToW2_rowMat θ 1 0, h10_sub, w2AutMat_apply] at h10
      simpa [w2AutMat_apply, w2FullAutMat_castAdd] using h10.symm)
    (Units.ext (by
      have h66 := congrFun (congrFun h' 6) 6
      rw [← w2FullRowMat_coord, hθ6, hlam] at h66; simpa using h66.symm))⟩
  ext i j
  rcases fin8_cases_6 i with ⟨i₀, rfl⟩ | rfl | rfl <;>
    rcases fin8_cases_6 j with ⟨j₀, rfl⟩ | rfl | rfl
  · rw [← w2FullAutRestrictToW2_rowMat, hsub, w2FullAutMat_castAdd]
  · rw [← w2FullRowMat_coord]; simp [((mem_w2FullSpan05_iff _).mp (hspan05 i₀)).1]
  · rw [← w2FullRowMat_coord]; simp [((mem_w2FullSpan05_iff _).mp (hspan05 i₀)).2]
  · rw [← w2FullRowMat_coord, hθ6, hlam]; simp [castAdd_ne_six j₀, (castAdd_ne_six j₀).symm]
  · rw [← w2FullRowMat_coord, hθ6, hlam]; simp
  · rw [← w2FullRowMat_coord, hθ6, hlam]; simp
  · rw [← w2FullRowMat_coord, hθ7, hδ₇]
    simp [castAdd_ne_six j₀, castAdd_ne_seven j₀,
      (castAdd_ne_six j₀).symm, (castAdd_ne_seven j₀).symm]
  · rw [← w2FullRowMat_coord, hθ7, hδ₇]; simp
  · rw [← w2FullRowMat_coord, hθ7, hδ₇]; simp

end RestrictionAndCharacterization

/-! ### 5. Group isomorphisms (`1/2, 1/3 ∈ R`) -/

section GroupIsos

/-- When `1/2, 1/3 ∈ R`, restriction `θ ↦ θ|_{W_2(R)}` is a group isomorphism
`NonUnitalAlgAut R (W2Full R) ≃* NonUnitalAlgAut R (W2 R)`. -/
noncomputable def w2FullAutEquivW2Aut (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] : NonUnitalAlgAut R (W2Full R) ≃* NonUnitalAlgAut R (W2 R) :=
  MulEquiv.ofBijective (w2FullAutRestrictToW2 (R := R)) (by
    have h3reg : ∀ r : R, 3 * r = 0 → r = 0 := fun _ hr ↦
      (isUnit_of_invertible (3 : R)).mul_right_eq_zero.mp hr
    constructor
    · intro θ₁ θ₂ h
      obtain ⟨⟨x₁, t₁⟩, hm1, _⟩ := w2FullAut_rowMat_eq_w2FullAutMat θ₁
      obtain ⟨⟨x₂, t₂⟩, hm2, _⟩ := w2FullAut_rowMat_eq_w2FullAutMat θ₂
      have hx : x₁ = x₂ := by
        have h10 := congrFun (congrFun (congrArg (NonUnitalAlgAut.rowMat (w2Basis R)) h) 1) 0
        rw [w2FullAutRestrictToW2_rowMat, w2FullAutRestrictToW2_rowMat, hm1, hm2] at h10
        simpa [w2AutMat_apply] using h10
      have ht : t₁ = t₂ := Units.ext <| by
        have h55 := congrFun (congrFun (congrArg (NonUnitalAlgAut.rowMat (w2Basis R)) h) 5) 5
        rw [w2FullAutRestrictToW2_rowMat, w2FullAutRestrictToW2_rowMat, hm1, hm2] at h55
        simpa [w2AutMat_apply] using h55
      exact NonUnitalAlgAut.rowMat_inj (w2FullBasis R) (by rw [hm1, hm2, hx, ht])
    · intro φ
      obtain ⟨⟨x, t⟩, hmat, _⟩ := w2Aut_rowMat_eq_w2AutMat h3reg φ
      refine ⟨w2FullAut R x t, NonUnitalAlgAut.rowMat_inj (w2Basis R) ?_⟩
      ext i j; rw [w2FullAutRestrictToW2_rowMat, w2FullAut_rowMat, w2FullAutMat_castAdd, hmat])

theorem w2FullAutEquivW2Aut_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) :
    w2FullAutEquivW2Aut R θ = w2FullAutRestrictToW2 θ :=
  MulEquiv.ofBijective_apply _ _ θ

@[simp] theorem w2FullAutEquivW2Aut_w2FullAut {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (x : R) (t : Rˣ) :
    w2FullAutEquivW2Aut R (w2FullAut R x t) = w2Aut R x t := by
  apply NonUnitalAlgAut.rowMat_inj (w2Basis R); ext i j
  rw [w2FullAutEquivW2Aut_apply, w2FullAutRestrictToW2_rowMat, w2FullAut_rowMat,
    w2FullAutMat_castAdd, w2Aut_rowMat]

@[simp] theorem w2FullAutEquivW2Aut_symm_w2Aut {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (x : R) (t : Rˣ) :
    (w2FullAutEquivW2Aut R).symm (w2Aut R x t) = w2FullAut R x t := by
  rw [MulEquiv.symm_apply_eq, w2FullAutEquivW2Aut_w2FullAut]

/-- When `1/2, 1/3 ∈ R`, restriction gives a group isomorphism
`NonUnitalAlgAut R (W2Full R) ≃* NonUnitalAlgAut R (S2 R)`. -/
noncomputable def w2FullAutEquivS2Aut (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] : NonUnitalAlgAut R (W2Full R) ≃* NonUnitalAlgAut R (S2 R) :=
  (w2FullAutEquivW2Aut R).trans
    (w2AutEquivS2Aut R (isUnit_of_invertible (3 : R)) (Or.inl (isUnit_of_invertible (2 : R))))

theorem w2FullAutEquivS2Aut_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) :
    w2FullAutEquivS2Aut R θ =
      w2AutEquivS2Aut R (isUnit_of_invertible (3 : R)) (Or.inl (isUnit_of_invertible (2 : R)))
        (w2FullAutEquivW2Aut R θ) := (rfl)

/-- When `1/2, 1/3 ∈ R`, `NonUnitalAlgAut R (W2Full R) ≃* aff2Subgroup R`, compatible with
`w2AutEquivAff2` and sending `w2FullAut R x t ↦ aff2Mk x t⁻¹`. -/
noncomputable def w2FullAutEquivAff2 (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] : NonUnitalAlgAut R (W2Full R) ≃* aff2Subgroup R :=
  (w2FullAutEquivW2Aut R).trans
    (w2AutEquivAff2 R fun _ hr ↦ (isUnit_of_invertible (3 : R)).mul_right_eq_zero.mp hr)

theorem w2FullAutEquivAff2_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) :
    w2FullAutEquivAff2 R θ =
      w2AutEquivAff2 R (fun _ hr ↦ (isUnit_of_invertible (3 : R)).mul_right_eq_zero.mp hr)
        (w2FullAutEquivW2Aut R θ) := (rfl)

@[simp] theorem w2FullAutEquivAff2_w2FullAut {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (x : R) (t : Rˣ) :
    w2FullAutEquivAff2 R (w2FullAut R x t) = aff2Mk x t⁻¹ := by
  rw [w2FullAutEquivAff2_apply, w2FullAutEquivW2Aut_w2FullAut, w2AutEquivAff2_w2Aut]

@[simp] theorem w2FullAutEquivAff2_symm_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (x : R) (t : Rˣ) :
    (w2FullAutEquivAff2 R).symm (aff2Mk x t) = w2FullAut R x t⁻¹ := by
  rw [MulEquiv.symm_apply_eq, w2FullAutEquivAff2_w2FullAut, inv_inv]

@[simp] theorem w2FullAutEquivAff2_coe_apply {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) (i j : Fin 2) :
    (((w2FullAutEquivAff2 R θ : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then if j = 0 then 1 else θ.rowMat (w2FullBasis R) 1 0
      else if j = 0 then 0 else θ.rowMat (w2FullBasis R) 1 1 := by
  rw [w2FullAutEquivAff2_apply, w2AutEquivAff2_coe_apply, w2FullAutEquivW2Aut_apply,
    w2FullAutRestrictToW2_rowMat, w2FullAutRestrictToW2_rowMat]; rfl

/-- When `1/2, 1/3 ∈ R`, `NonUnitalAlgAut R (W2Full R) ≃* TauCeti.AffineGroup R`. -/
noncomputable def w2FullAutEquivAffineGroup (R : Type*) [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] : NonUnitalAlgAut R (W2Full R) ≃* TauCeti.AffineGroup R :=
  (w2FullAutEquivAff2 R).trans (aff2SubgroupEquivAffineGroup R)

end GroupIsos

/-! ### 6. Scalar extension, functor `autFunctorW2Full`, and group scheme isomorphism -/

section GroupScheme

/-- Coordinatewise pushforward of `W2Full R` along a commutative ring homomorphism `α : R →+* S`.
-/
def w2FullRingMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    W2Full R →ₙ+* W2Full S where
  toFun x := ⟨fun i ↦ α (x.toFun i)⟩
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp
  map_mul' _ _ := by ext i; fin_cases i <;> simp [map_sub, map_add, map_neg, map_mul, map_ofNat]

@[simp] theorem w2FullRingMap_toFun {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (x : W2Full R) (i : Fin 8) : (w2FullRingMap α x).toFun i = α (x.toFun i) := (rfl)

theorem w2FullRingMap_w2FullBasis {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (i : Fin 8) : w2FullRingMap α (w2FullBasis R i) = w2FullBasis S i := by
  ext j; fin_cases i <;> fin_cases j <;> simp

private def w2FullScalarLift (F R : Type*) [CommRing F] [CommRing R] [Algebra F R] :
    TensorProduct F R (W2Full F) →+ W2Full R :=
  TensorProduct.liftAddHom
    { toFun := fun r ↦
        { toFun := fun x ↦ r • w2FullRingMap (algebraMap F R) x
          map_zero' := by simp [map_zero, smul_zero]
          map_add' := fun x y ↦ by simp [map_add, smul_add] }
      map_zero' := AddMonoidHom.ext fun x ↦ by ext i; simp
      map_add' := fun r₁ r₂ ↦ AddMonoidHom.ext fun x ↦ by ext i; simp [add_mul] }
    (fun c r x ↦ by
      ext i; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, W2Full.smul_toFun,
        w2FullRingMap_toFun, Algebra.smul_def, map_mul]; ring)

/-- Canonical non-unital `R`-algebra isomorphism `R ⊗[F] W2Full F ≃ₙₐ[R] W2Full R` identifying
`W2Full R` with the scalar extension of `W2Full F` along `algebraMap F R`. -/
noncomputable def w2FullScalarExtensionEquiv (F R : Type*) [CommRing F] [CommRing R]
    [Algebra F R] : TensorProduct F R (W2Full F) ≃ₙₐ[R] W2Full R where
  toFun := w2FullScalarLift F R
  invFun y := ∑ i : Fin 8, y.toFun i ⊗ₜ[F] w2FullBasis F i
  left_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      rw [w2FullScalarLift, TensorProduct.liftAddHom_tmul]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, W2Full.smul_toFun, w2FullRingMap_toFun]
      have hstep : ∀ i : Fin 8, (r * algebraMap F R (x.toFun i)) ⊗ₜ[F] w2FullBasis F i =
            r ⊗ₜ[F] (x.toFun i • w2FullBasis F i) := fun i ↦ by
        rw [show r * algebraMap F R (x.toFun i) = x.toFun i • r by
          rw [Algebra.smul_def, mul_comm], TensorProduct.smul_tmul]
      simp_rw [hstep, ← TensorProduct.tmul_sum, ← w2Full_eq_sum_basis]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, W2Full.add_toFun, TensorProduct.add_tmul,
        Finset.sum_add_distrib, h₁, h₂]
  right_inv y := by
    ext k; simp only [map_sum, w2FullScalarLift, TensorProduct.liftAddHom_tmul,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, w2FullRingMap_w2FullBasis]
    fin_cases k <;> simp [Fin.sum_univ_eight]
  map_add' := (w2FullScalarLift F R).map_add
  map_smul' s z := by
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, w2FullScalarLift,
        TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]
    | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  map_mul' z₁ z₂ := by
    induction z₁ using TensorProduct.inductionOn with
    | tmul r₁ x₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul r₂ x₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, w2FullScalarLift,
          TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
          smul_mul_smul_comm]
      | add w₁ w₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | add w₁ w₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]

@[simp] theorem w2FullScalarExtensionEquiv_tmul (F R : Type*) [CommRing F] [CommRing R]
    [Algebra F R] (r : R) (x : W2Full F) :
    w2FullScalarExtensionEquiv F R (r ⊗ₜ[F] x) = r • w2FullRingMap (algebraMap F R) x := by
  change w2FullScalarLift F R (r ⊗ₜ[F] x) = _
  rw [w2FullScalarLift, TensorProduct.liftAddHom_tmul]; rfl

@[simp] theorem w2FullScalarExtensionEquiv_symm_apply (F R : Type*) [CommRing F] [CommRing R]
    [Algebra F R] (y : W2Full R) :
    (w2FullScalarExtensionEquiv F R).symm y =
      ∑ i : Fin 8, y.toFun i ⊗ₜ[F] w2FullBasis F i := (rfl)

/-- Base-change group homomorphism `NonUnitalAlgAut R (W2Full R) →* NonUnitalAlgAut S (W2Full S)`
induced by a ring homomorphism `α : R →+* S`, valid over arbitrary commutative rings. -/
noncomputable def w2FullAutMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    NonUnitalAlgAut R (W2Full R) →* NonUnitalAlgAut S (W2Full S) where
  toFun := w2FullAutBaseChange α
  map_one' := NonUnitalAlgAut.rowMat_inj (w2FullBasis S) (by
    rw [w2FullAutBaseChange_rowMat, NonUnitalAlgAut.rowMat_one, NonUnitalAlgAut.rowMat_one,
      Matrix.map_one α (map_zero α) (map_one α)])
  map_mul' φ ψ := NonUnitalAlgAut.rowMat_inj (w2FullBasis S) (by
    rw [NonUnitalAlgAut.rowMat_mul, w2FullAutBaseChange_rowMat, NonUnitalAlgAut.rowMat_mul,
      w2FullAutBaseChange_rowMat, w2FullAutBaseChange_rowMat, Matrix.map_mul])

@[simp] theorem w2FullAutMap_rowMat {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    (w2FullAutMap α θ).rowMat (w2FullBasis S) = (θ.rowMat (w2FullBasis R)).map α :=
  w2FullAutBaseChange_rowMat α θ

open CategoryTheory in
/-- The automorphism group functor $\mathbf{aut}(W(2)) : \mathbf{Alg}_F \to \mathbf{Grp}$
sending an `F`-algebra `R` to `NonUnitalAlgAut R (W2Full R)`. -/
noncomputable def autFunctorW2Full.{v, u} (F : Type u) [Field F] :
    CommAlgCat.{v} F ⥤ GrpCat.{v} where
  obj R := GrpCat.of (NonUnitalAlgAut R (W2Full R))
  map α := GrpCat.ofHom (w2FullAutMap α.hom.toRingHom)
  map_id R := by apply GrpCat.ext; intro φ; apply NonUnitalAlgAut.rowMat_inj (w2FullBasis R); simp
  map_comp α β := by
    apply GrpCat.ext; intro φ; apply NonUnitalAlgAut.rowMat_inj (w2FullBasis _)
    simp [Matrix.map_map]

open CategoryTheory in
/-- For a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, there is an isomorphism of group schemes
$\mathbf{aut}(W(2)) \cong \mathbf{Aff}_2$. -/
noncomputable def autFunctorW2FullIsoAff2.{v, u} (F : Type u) [Field F] (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) : autFunctorW2Full.{v, u} F ≅ aff2Functor.{v, u} F :=
  let inv2 : ∀ (T : CommAlgCat.{v} F), Invertible (2 : T) := fun T ↦
    (show IsUnit (2 : T) from by
      simpa only [map_ofNat] using IsUnit.map (algebraMap F T) (IsUnit.mk0 _ h2)).invertible
  let inv3 : ∀ (T : CommAlgCat.{v} F), Invertible (3 : T) := fun T ↦
    (show IsUnit (3 : T) from by
      simpa only [map_ofNat] using IsUnit.map (algebraMap F T) (IsUnit.mk0 _ h3)).invertible
  NatIso.ofComponents (fun R ↦ let _ := inv2 R; let _ := inv3 R; (w2FullAutEquivAff2 R).toGrpIso)
    (fun {R S} α ↦ by
      let _ := inv2 R; let _ := inv3 R; let _ := inv2 S; let _ := inv3 S
      apply GrpCat.ext; intro (θ : NonUnitalAlgAut R (W2Full R)); apply Subtype.ext
      apply Units.ext; ext i j
      change (((w2FullAutEquivAff2 S (w2FullAutMap α.hom.toRingHom θ)).1 :
        Matrix (Fin 2) (Fin 2) S) i j) =
        α.hom (((w2FullAutEquivAff2 R θ).1 : Matrix (Fin 2) (Fin 2) R) i j)
      fin_cases i <;> fin_cases j <;> simp [-NonUnitalAlgAut.rowMat_apply, w2FullAutMap_rowMat])

private noncomputable instance instInvertibleTwoRat : Invertible (2 : ℚ) :=
  invertibleOfNonzero (by norm_num)
private noncomputable instance instInvertibleThreeRat : Invertible (3 : ℚ) :=
  invertibleOfNonzero (by norm_num)

/-- Non-vacuity check over `ℚ`: `NonUnitalAlgAut ℚ (W2Full ℚ)` is non-abelian. -/
theorem w2FullAut_nonabelian_rat :
    ∃ φ ψ : NonUnitalAlgAut ℚ (W2Full ℚ), φ * ψ ≠ ψ * φ := by
  let u2 : ℚˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩
  refine ⟨w2FullAut ℚ 1 1, w2FullAut ℚ 0 u2, fun h ↦ ?_⟩
  have h10 := congrFun (congrFun (congrArg (fun ξ : NonUnitalAlgAut ℚ (W2Full ℚ) ↦
    ξ.rowMat (w2FullBasis ℚ)) h) 1) 0
  rw [NonUnitalAlgAut.rowMat_mul, NonUnitalAlgAut.rowMat_mul, w2FullAut_rowMat,
    w2FullAut_rowMat, w2FullAutMat_mul, w2FullAutMat_mul] at h10
  simp only [w2FullAutMat_apply, Fin.isValue, Fin.val_one, Nat.reduceLT, ↓reduceDIte,
    Fin.val_zero, w2AutMat_apply, Units.val_inv_eq_inv_val,
    Units.val_one, inv_one, mul_one, add_zero, zero_add, u2] at h10
  norm_num at h10

end GroupScheme

end Papers.arxiv_2301_00388
