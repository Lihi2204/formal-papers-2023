module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, Armend Salihu, "Laplace Method
   for calculate the Determinant of cubic-matrix of order 2 and order 3", arXiv:2307.00775 (v1),
   https://arxiv.org/abs/2307.00775, DOI: https://doi.org/10.55549/epstem.1566170. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00775.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# General-Order Laplace Expansion for Cubic Matrices

This module proves the general Laplace expansion identities for cubic matrices of arbitrary positive
order `n + 1` over any commutative ring `R` along all three slice families, using the unified
Laplace cofactor `laplaceCofactor A i j k = (-1)^{j + k} M_{ijk}`:

1. **Horizontal layers** (`L_1`, fixing index `i`):
   `cubicDet A = ∑ j, ∑ k, A i j k * laplaceCofactor A i j k`
   and `∑ j, ∑ k, A i j k * cofactor A i j k = (-1)^(i.val + 1) * cubicDet A`.
2. **Vertical pages** (`L_2`, fixing index `j`):
   `cubicDet A = ∑ i, ∑ k, A i j k * laplaceCofactor A i j k`.
3. **Vertical layers** (`L_3`, fixing index `k`):
   `cubicDet A = ∑ i, ∑ j, A i j k * laplaceCofactor A i j k`.

## Main declarations

* `Papers.arxiv_2307_00775.cubicDet_eq_sum_horizontalLayer`,
  `Papers.arxiv_2307_00775.cubicDet_eq_sum_horizontalMinor`: general-order `L_1` Laplace
  expansion along horizontal layer `i`.
* `Papers.arxiv_2307_00775.cubicDet_eq_sum_verticalPage`,
  `Papers.arxiv_2307_00775.cubicDet_eq_sum_verticalPageMinor`: general-order `L_2` Laplace
  expansion along vertical page `j`.
* `Papers.arxiv_2307_00775.cubicDet_eq_sum_verticalLayer`,
  `Papers.arxiv_2307_00775.cubicDet_eq_sum_verticalLayerMinor`: general-order `L_3` Laplace
  expansion along vertical layer `k`.
* `Papers.arxiv_2307_00775.sum_horizontalLayer_mul_cofactor`,
  `Papers.arxiv_2307_00775.sum_verticalPage_mul_cofactor`,
  `Papers.arxiv_2307_00775.sum_verticalLayer_mul_cofactor`: exact relationships with
  Definition 5's cofactor `C_{ijk} = (-1)^{i_1 + j_1 + k_1} M_{ijk}`.

## Source correspondence

* Section 4, boxed Laplace Expansion display: `cubicDet_eq_sum_horizontalLayer`,
  `cubicDet_eq_sum_verticalPage`, `cubicDet_eq_sum_verticalLayer`,
  `sum_horizontalLayer_mul_cofactor`, `sum_verticalPage_mul_cofactor`,
  `sum_verticalLayer_mul_cofactor`.
-/

@[expose] public section

namespace Papers.arxiv_2307_00775

open Equiv Finset

/-! ### 1. Permutation Insertion and Sign Decomposition -/

section PermSplit

/-- Insert the mapping `i ↦ j` into a permutation `σ : Perm (Fin n)`, yielding a permutation on
`Fin (n + 1)` sending `i ↦ j` and `i.succAbove a ↦ j.succAbove (σ a)`. -/
private noncomputable def insertPermAt {n : ℕ} (i j : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  match n with
  | 0 => 1
  | _ + 1 => Perm.decomposeFin'Symm j σ * (Perm.decomposeFin'Symm i 1).symm

private lemma insertPermAt_apply_self {n : ℕ} (i j : Fin (n + 1)) (σ : Perm (Fin n)) :
    insertPermAt i j σ i = j := by
  cases n with
  | zero =>
    fin_cases i; fin_cases j; rfl
  | succ m =>
    simp [insertPermAt, Perm.mul_apply, Perm.decomposeFin'Symm_symm_eq_zero,
      Perm.decomposeFin'Symm_zero]

private lemma insertPermAt_apply_succAbove {n : ℕ} (i j : Fin (n + 1)) (σ : Perm (Fin n))
    (a : Fin n) :
    insertPermAt i j σ (i.succAbove a) = j.succAbove (σ a) := by
  cases n with
  | zero =>
    exact Fin.elim0 a
  | succ m =>
    have h1 : i.succAbove a = i.succAbove ((1 : Perm (Fin (m + 1))) a) := rfl
    simp only [insertPermAt, Perm.mul_apply]
    rw [h1, Perm.decomposeFin'Symm_symm_succAbove, Perm.decomposeFin'Symm_succ]

private lemma sign_insertPermAt {n : ℕ} (i j : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm.sign (insertPermAt i j σ) = (-1) ^ (i.val + j.val) * Perm.sign σ := by
  cases n with
  | zero =>
    fin_cases i; fin_cases j
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ
    simp [insertPermAt]
  | succ m =>
    simp only [insertPermAt, map_mul, Perm.sign_symm, Perm.sign_decomposeFin'Symm,
      Perm.sign_one, one_mul, pow_add, mul_comm, mul_assoc]

private lemma insertPermAt_bijective {n : ℕ} (i : Fin (n + 1)) :
    Function.Bijective (fun p : Fin (n + 1) × Perm (Fin n) ↦ insertPermAt i p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨j₁, σ₁⟩ ⟨j₂, σ₂⟩ h
    have hj : j₁ = j₂ := by
      have h0 := DFunLike.congr_fun h i
      rwa [insertPermAt_apply_self, insertPermAt_apply_self] at h0
    subst hj
    have hσ : σ₁ = σ₂ := by
      ext a
      have ha := DFunLike.congr_fun h (i.succAbove a)
      rw [insertPermAt_apply_succAbove, insertPermAt_apply_succAbove] at ha
      exact congrArg Fin.val (Fin.succAbove_right_injective ha)
    subst hσ
    rfl
  · simp [Fintype.card_perm, Nat.factorial_succ]

private noncomputable def splitPermAt {n : ℕ} (i : Fin (n + 1)) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective _ (insertPermAt_bijective i)

/-- Inverse-adapted permutation insertion sending `i ↦ j` and `i.succAbove a ↦ j.succAbove (σ a)`,
parametrized via `(insertPermAt j i σ⁻¹)⁻¹` for vertical page expansion. -/
private noncomputable def insertPermAtPre {n : ℕ} (j i : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  (insertPermAt j i σ⁻¹)⁻¹

private lemma insertPermAtPre_apply_self {n : ℕ} (j i : Fin (n + 1)) (σ : Perm (Fin n)) :
    insertPermAtPre j i σ i = j := by
  simp only [insertPermAtPre, Perm.inv_eq_iff_eq]
  exact (insertPermAt_apply_self j i σ⁻¹).symm

private lemma insertPermAtPre_apply_succAbove {n : ℕ} (j i : Fin (n + 1)) (σ : Perm (Fin n))
    (a : Fin n) :
    insertPermAtPre j i σ (i.succAbove a) = j.succAbove (σ a) := by
  simp only [insertPermAtPre, Perm.inv_eq_iff_eq]
  have h := insertPermAt_apply_succAbove j i σ⁻¹ (σ a)
  rw [Perm.inv_def, Equiv.symm_apply_apply] at h
  exact h.symm

private lemma sign_insertPermAtPre {n : ℕ} (j i : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm.sign (insertPermAtPre j i σ) = (-1) ^ (i.val + j.val) * Perm.sign σ := by
  simp only [insertPermAtPre, Perm.sign_inv, sign_insertPermAt, add_comm j.val i.val]

private noncomputable def splitPermAtPre {n : ℕ} (j : Fin (n + 1)) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  ((Equiv.refl (Fin (n + 1))).prodCongr (Equiv.inv (Perm (Fin n)))).trans
    ((splitPermAt j).trans (Equiv.inv (Perm (Fin (n + 1)))))

private lemma splitPermAtPre_apply {n : ℕ} (j i : Fin (n + 1)) (σ : Perm (Fin n)) :
    splitPermAtPre j (i, σ) = insertPermAtPre j i σ := rfl

private lemma neg_one_pow_add_twice {R : Type*} [CommRing R] (a b c : ℕ) :
    ((-1 : R) ^ (a + b)) * ((-1 : R) ^ (a + c)) = (-1 : R) ^ (b + c) := by
  have hsq : (-1 : R) ^ (a + a) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  calc
    ((-1 : R) ^ (a + b)) * ((-1 : R) ^ (a + c))
        = ((-1 : R) ^ (a + a)) * ((-1 : R) ^ (b + c)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
    _ = (-1 : R) ^ (b + c) := by rw [hsq, one_mul]

end PermSplit

/-! ### 2. General-Order Laplace Expansions (`L_1`, `L_2`, `L_3`) -/

section GeneralLaplace

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **General-order `L_1` Laplace expansion (minor form)**: for any horizontal layer
`i : Fin (n + 1)`, `cubicDet A = ∑ j, ∑ k, (-1)^{j + k} A_{ijk} M_{ijk}`. -/
theorem cubicDet_eq_sum_horizontalMinor (A : CubicMatrix (n + 1) R) (i : Fin (n + 1)) :
    cubicDet A = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      (-1 : R) ^ (j.val + k.val) * A i j k * minor A i j k := by
  rw [cubicDet_def]
  rw [← (splitPermAt i).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm, ← (splitPermAt i).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [minor_def, cubicDet_def, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hσ : splitPermAt i (j, σ) = insertPermAt i j σ := rfl
  have hτ : splitPermAt i (k, τ) = insertPermAt i k τ := rfl
  rw [hσ, hτ, Fin.prod_univ_succAbove _ i, insertPermAt_apply_self, insertPermAt_apply_self]
  have hprod : ∏ a : Fin n,
      A (i.succAbove a) (insertPermAt i j σ (i.succAbove a))
        (insertPermAt i k τ (i.succAbove a)) =
      ∏ a : Fin n, submatrix3D A i j k a (σ a) (τ a) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [insertPermAt_apply_succAbove, insertPermAt_apply_succAbove]
    rfl
  rw [hprod, sign_insertPermAt, sign_insertPermAt]
  simp only [Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hsign : ((-1 : R) ^ (i.val + j.val) * (Perm.sign σ : R)) *
      ((-1 : R) ^ (i.val + k.val) * (Perm.sign τ : R)) =
      (-1 : R) ^ (j.val + k.val) * ((Perm.sign σ : R) * (Perm.sign τ : R)) := by
    calc
      ((-1 : R) ^ (i.val + j.val) * (Perm.sign σ : R)) *
          ((-1 : R) ^ (i.val + k.val) * (Perm.sign τ : R))
          = (((-1 : R) ^ (i.val + j.val)) * ((-1 : R) ^ (i.val + k.val))) *
              ((Perm.sign σ : R) * (Perm.sign τ : R)) := by ring
      _ = (-1 : R) ^ (j.val + k.val) * ((Perm.sign σ : R) * (Perm.sign τ : R)) := by
            rw [neg_one_pow_add_twice]
  rw [hsign]
  ring

/-- **General-order `L_1` Laplace expansion (adjusted cofactor form)**: for any horizontal layer
`i : Fin (n + 1)`, `cubicDet A = ∑ j, ∑ k, A i j k * laplaceCofactor A i j k`. -/
theorem cubicDet_eq_sum_horizontalLayer (A : CubicMatrix (n + 1) R) (i : Fin (n + 1)) :
    cubicDet A = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), A i j k * laplaceCofactor A i j k := by
  rw [cubicDet_eq_sum_horizontalMinor A i]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [laplaceCofactor_def]
  ring

/-- Exact signed relation between Definition 5's `cofactor` sum along horizontal layer `i` and
`cubicDet A`: `∑ j, ∑ k, A i j k * cofactor A i j k = (-1)^(i.val + 1) * cubicDet A`. -/
theorem sum_horizontalLayer_mul_cofactor (A : CubicMatrix (n + 1) R) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), A i j k * cofactor A i j k =
      (-1 : R) ^ (i.val + 1) * cubicDet A := by
  rw [cubicDet_eq_sum_horizontalLayer A i, mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cofactor_eq_laplaceCofactor]
  ring

/-- **General-order `L_2` Laplace expansion (minor form)**: for any vertical page
`j : Fin (n + 1)`, `cubicDet A = ∑ i, ∑ k, (-1)^{j + k} A_{ijk} M_{ijk}`. -/
theorem cubicDet_eq_sum_verticalPageMinor (A : CubicMatrix (n + 1) R) (j : Fin (n + 1)) :
    cubicDet A = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
      (-1 : R) ^ (j.val + k.val) * A i j k * minor A i j k := by
  rw [cubicDet_def]
  rw [← (splitPermAtPre j).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, ← (splitPermAt i).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [minor_def, cubicDet_def, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [splitPermAtPre_apply]
  have hτ : splitPermAt i (k, τ) = insertPermAt i k τ := rfl
  rw [hτ, Fin.prod_univ_succAbove _ i, insertPermAtPre_apply_self, insertPermAt_apply_self]
  have hprod : ∏ a : Fin n,
      A (i.succAbove a) (insertPermAtPre j i σ (i.succAbove a))
        (insertPermAt i k τ (i.succAbove a)) =
      ∏ a : Fin n, submatrix3D A i j k a (σ a) (τ a) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [insertPermAtPre_apply_succAbove, insertPermAt_apply_succAbove]
    rfl
  rw [hprod, sign_insertPermAtPre, sign_insertPermAt]
  simp only [Units.val_mul, Int.cast_mul, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hsign : ((-1 : R) ^ (i.val + j.val) * (Perm.sign σ : R)) *
      ((-1 : R) ^ (i.val + k.val) * (Perm.sign τ : R)) =
      (-1 : R) ^ (j.val + k.val) * ((Perm.sign σ : R) * (Perm.sign τ : R)) := by
    calc
      ((-1 : R) ^ (i.val + j.val) * (Perm.sign σ : R)) *
          ((-1 : R) ^ (i.val + k.val) * (Perm.sign τ : R))
          = (((-1 : R) ^ (i.val + j.val)) * ((-1 : R) ^ (i.val + k.val))) *
              ((Perm.sign σ : R) * (Perm.sign τ : R)) := by ring
      _ = (-1 : R) ^ (j.val + k.val) * ((Perm.sign σ : R) * (Perm.sign τ : R)) := by
            rw [neg_one_pow_add_twice]
  rw [hsign]
  ring

/-- **General-order `L_2` Laplace expansion (adjusted cofactor form)**: for any vertical page
`j : Fin (n + 1)`, `cubicDet A = ∑ i, ∑ k, A i j k * laplaceCofactor A i j k`. -/
theorem cubicDet_eq_sum_verticalPage (A : CubicMatrix (n + 1) R) (j : Fin (n + 1)) :
    cubicDet A = ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), A i j k * laplaceCofactor A i j k := by
  rw [cubicDet_eq_sum_verticalPageMinor A j]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [laplaceCofactor_def]
  ring

/-- **General-order `L_3` Laplace expansion (minor form)**: for any vertical layer
`k : Fin (n + 1)`, `cubicDet A = ∑ i, ∑ j, (-1)^{j + k} A_{ijk} M_{ijk}`. -/
theorem cubicDet_eq_sum_verticalLayerMinor (A : CubicMatrix (n + 1) R) (k : Fin (n + 1)) :
    cubicDet A = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (-1 : R) ^ (j.val + k.val) * A i j k * minor A i j k := by
  rw [← cubicDet_transposePageLayer A, cubicDet_eq_sum_verticalPageMinor _ k]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [transposePageLayer_apply, minor_transposePageLayer, add_comm k.val j.val]

/-- **General-order `L_3` Laplace expansion (adjusted cofactor form)**: for any vertical layer
`k : Fin (n + 1)`, `cubicDet A = ∑ i, ∑ j, A i j k * laplaceCofactor A i j k`. -/
theorem cubicDet_eq_sum_verticalLayer (A : CubicMatrix (n + 1) R) (k : Fin (n + 1)) :
    cubicDet A = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j k * laplaceCofactor A i j k := by
  rw [cubicDet_eq_sum_verticalLayerMinor A k]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laplaceCofactor_def]
  ring

/-- Exact relation between Definition 5's `cofactor` sum along vertical page `j` and
`laplaceCofactor`: each `(i, k)` term carries an extra sign `(-1)^(i.val + 1)`. -/
theorem sum_verticalPage_mul_cofactor (A : CubicMatrix (n + 1) R) (j : Fin (n + 1)) :
    ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), A i j k * cofactor A i j k =
      ∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
        (-1 : R) ^ (i.val + 1) * A i j k * laplaceCofactor A i j k := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cofactor_eq_laplaceCofactor]
  ring

/-- Exact relation between Definition 5's `cofactor` sum along vertical layer `k` and
`laplaceCofactor`: each `(i, j)` term carries an extra sign `(-1)^(i.val + 1)`. -/
theorem sum_verticalLayer_mul_cofactor (A : CubicMatrix (n + 1) R) (k : Fin (n + 1)) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), A i j k * cofactor A i j k =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (-1 : R) ^ (i.val + 1) * A i j k * laplaceCofactor A i j k := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cofactor_eq_laplaceCofactor]
  ring

end GeneralLaplace

end Papers.arxiv_2307_00775
