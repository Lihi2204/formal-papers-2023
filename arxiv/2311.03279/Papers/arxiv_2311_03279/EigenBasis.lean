module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03279.TensorAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Complex Eigenbasis, Spectral Projections, and Formal Operator Series

This module develops the complex spectral decomposition of the planar rotation derivation
`rotDeriv` ($f$) on $T((\mathbb{C}^2))$ together with formal series inversion and Neumann
series operators used to solve the recurrence system of `arXiv:2311.03279`:

- the complex eigenbasis $v_1 = \mathrm{i} e_1 + e_2$, $v_2 = -\mathrm{i} e_1 + e_2$, the
  isotropic element $q = \frac{1}{2}(v_1 \otimes v_2 + v_2 \otimes v_1)$, and the change-of-basis
  automorphism `vBasisEquiv`,
- integer word weights `wordWeight`, weight projections `weightProj`, and spectral projections
  `eigProj` ($\rho^\beta$) and `levelEigProj` ($\rho_i^\beta$), together with their eigenvalue,
  parity, orthogonality, completeness, and multiplicative convolution laws,
- formal geometric inversion `oneSubInv`, degree scaling `scaleSeries`, and alternating Neumann
  series `neumannAltSeries` for strictly degree-raising linear operators.

## Main declarations

- `Papers.arxiv_2311_03279.v1`, `Papers.arxiv_2311_03279.v2`,
  `Papers.arxiv_2311_03279.qTensor`,
  `Papers.arxiv_2311_03279.vChangeMatrix`, `Papers.arxiv_2311_03279.vChangeInvMatrix`,
  `Papers.arxiv_2311_03279.vBasisEquiv`.
- `Papers.arxiv_2311_03279.wordWeight`, `Papers.arxiv_2311_03279.weightProj`,
  `Papers.arxiv_2311_03279.eigProj`, `Papers.arxiv_2311_03279.levelEigProj`,
  `Papers.arxiv_2311_03279.rotDeriv_eigProj`, `Papers.arxiv_2311_03279.rotDeriv_sq_eigProj`,
  `Papers.arxiv_2311_03279.sum_levelEigProj_eq_homogeneousProj`,
  `Papers.arxiv_2311_03279.levelEigProj_mul_eq_sum`,
  `Papers.arxiv_2311_03279.levelEigProj_mul_right_qTensor`.
- `Papers.arxiv_2311_03279.oneSubInv`, `Papers.arxiv_2311_03279.one_sub_mul_oneSubInv`,
  `Papers.arxiv_2311_03279.oneSubInv_mul_one_sub`, `Papers.arxiv_2311_03279.scaleSeries`,
  `Papers.arxiv_2311_03279.neumannAltSeries`,
  `Papers.arxiv_2311_03279.add_apply_neumannAltSeries`,
  `Papers.arxiv_2311_03279.eq_neumannAltSeries_of_add_apply_eq`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Section 3):
  - Complex eigenbasis and spectral decomposition (preceding Lemma 3.6): `v1`, `v2`, `qTensor`,
    `vBasisEquiv`, `eigProj`, `levelEigProj`, `rotDeriv_eigProj`, `rotDeriv_sq_eigProj`,
    `sum_levelEigProj_eq_homogeneousProj`.
  - Corollary 3.7, Lemma 3.8: `levelEigProj_eq_zero_of_lt_abs`,
    `levelEigProj_eq_zero_of_odd`.
  - Lemma 3.13 (formal geometric inverse and alternating Neumann series): `oneSubInv`,
    `scaleSeries`, `neumannAltSeries`, `add_apply_neumannAltSeries`,
    `eq_neumannAltSeries_of_add_apply_eq`.
-/

@[expose] public section
noncomputable section

open TauCeti

namespace Papers.arxiv_2311_03279

private lemma coeff_sub {R : Type*} [AddCommGroup R] (w : FreeMonoid (Fin 2))
    (a b : WordSeries (Fin 2) R) :
    WordSeries.coeff w (a - b) = WordSeries.coeff w a - WordSeries.coeff w b := by
  rw [sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg, ← sub_eq_add_neg]

private lemma coeff_sum_finset {R α : Type*} [Semiring R] (s : Finset α)
    (f : α → WordSeries (Fin 2) R) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

/-! ### 1. Complex Eigenbasis and Eigenspace Projections -/

/-- First complex eigenvector $v_1 = \mathrm{i} e_1 + e_2$ of $f$ with eigenvalue $\mathrm{i}$. -/
def v1 : ComplexTensorSeries := Complex.I • e1C + e2C

/-- Second complex eigenvector $v_2 = -\mathrm{i} e_1 + e_2$ of $f$ with eigenvalue
$-\mathrm{i}$. -/
def v2 : ComplexTensorSeries := (-Complex.I) • e1C + e2C

/-- The complex isotropic degree-$2$ tensor $q = \frac{1}{2}(v_1 \otimes v_2 + v_2 \otimes v_1)$. -/
def qTensor : ComplexTensorSeries := ((1 : ℂ) / 2) • (v1 * v2 + v2 * v1)

theorem v1_def : v1 = Complex.I • e1C + e2C := rfl
theorem v2_def : v2 = (-Complex.I) • e1C + e2C := rfl
theorem qTensor_def : qTensor = ((1 : ℂ) / 2) • (v1 * v2 + v2 * v1) := rfl

@[simp] theorem rotDeriv_v1 : rotDeriv ℂ v1 = Complex.I • v1 := by
  rw [v1_def, map_add, map_smul, e1C_def, e2C_def, rotDeriv_X_zero, rotDeriv_X_one]
  ext w
  simp only [WordSeries.coeff_add, WordSeries.coeff_smul, WordSeries.coeff_neg, smul_eq_mul]
  linear_combination -WordSeries.coeff w (WordSeries.X 0) * Complex.I_sq

@[simp] theorem rotDeriv_v2 : rotDeriv ℂ v2 = (-Complex.I) • v2 := by
  rw [v2_def, map_add, map_smul, e1C_def, e2C_def, rotDeriv_X_zero, rotDeriv_X_one]
  ext w
  simp only [WordSeries.coeff_add, WordSeries.coeff_smul, WordSeries.coeff_neg, smul_eq_mul]
  linear_combination -WordSeries.coeff w (WordSeries.X 0) * Complex.I_sq

/-- Expression of $e_1$ in the complex eigenbasis: $e_1 = -\frac{\mathrm{i}}{2}(v_1 - v_2)$. -/
theorem e1C_eq_v1_v2 : e1C = (-(Complex.I / 2)) • (v1 - v2) := by
  ext w
  rw [WordSeries.coeff_smul, coeff_sub, v1_def, v2_def]
  simp only [WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul]
  linear_combination WordSeries.coeff w e1C * Complex.I_sq

/-- Expression of $e_2$ in the complex eigenbasis: $e_2 = \frac{1}{2}(v_1 + v_2)$. -/
theorem e2C_eq_v1_v2 : e2C = ((1 : ℂ) / 2) • (v1 + v2) := by
  ext w
  simp only [v1_def, v2_def, WordSeries.coeff_smul, WordSeries.coeff_add, smul_eq_mul]
  ring

/-- Identification of the isotropic tensor: $e_1 \otimes e_1 + e_2 \otimes e_2 = q$. -/
theorem isoTensorC_eq_qTensor : isoTensorC = qTensor := by
  rw [isoTensorC_def, qTensor_def, e1C_eq_v1_v2, e2C_eq_v1_v2]
  ext w
  simp only [WordSeries.coeff_add, WordSeries.coeff_mul, WordSeries.coeff_smul, coeff_sub,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  linear_combination ((1 : ℂ) / 4 *
    (WordSeries.coeff p.1 v1 * WordSeries.coeff p.2 v1 +
      WordSeries.coeff p.1 v2 * WordSeries.coeff p.2 v2 -
      WordSeries.coeff p.1 v1 * WordSeries.coeff p.2 v2 -
      WordSeries.coeff p.1 v2 * WordSeries.coeff p.2 v1)) * Complex.I_sq

/-- Change-of-basis matrix sending $(e_1, e_2)$ to $(v_1, v_2)$. -/
def vChangeMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.I
    | 0, 1 => -Complex.I
    | 1, 0 => 1
    | 1, 1 => 1

/-- Inverse change-of-basis matrix sending $(v_1, v_2)$ back to $(e_1, e_2)$. -/
def vChangeInvMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(Complex.I / 2)
    | 0, 1 => (1 : ℂ) / 2
    | 1, 0 => Complex.I / 2
    | 1, 1 => (1 : ℂ) / 2

theorem vChangeMatrix_def :
    vChangeMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Complex.I
      | 0, 1 => -Complex.I
      | 1, 0 => 1
      | 1, 1 => 1 := rfl

theorem vChangeInvMatrix_def :
    vChangeInvMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -(Complex.I / 2)
      | 0, 1 => (1 : ℂ) / 2
      | 1, 0 => Complex.I / 2
      | 1, 1 => (1 : ℂ) / 2 := rfl

@[simp] theorem vChangeMatrix_mul_inv : vChangeMatrix * vChangeInvMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [vChangeMatrix_def, vChangeInvMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply_eq]
  · linear_combination -Complex.I_sq
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · rw [Matrix.one_apply_ne (by decide)]; ring
  · ring

@[simp] theorem vChangeInvMatrix_mul : vChangeInvMatrix * vChangeMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [vChangeMatrix_def, vChangeInvMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.one_apply_eq]
  · linear_combination -((1 : ℂ) / 2) * Complex.I_sq
  · rw [Matrix.one_apply_ne (by decide)]; linear_combination ((1 : ℂ) / 2) * Complex.I_sq
  · rw [Matrix.one_apply_ne (by decide)]; linear_combination ((1 : ℂ) / 2) * Complex.I_sq
  · linear_combination -((1 : ℂ) / 2) * Complex.I_sq

/-- The $\mathbb{C}$-algebra automorphism of $T((\mathbb{C}^2))$ sending standard basis words to
$(v_1, v_2)$-eigenbasis words. -/
def vBasisEquiv : ComplexTensorSeries ≃ₐ[ℂ] ComplexTensorSeries :=
  AlgEquiv.ofAlgHom (tensorExtend vChangeMatrix) (tensorExtend vChangeInvMatrix)
    (by rw [← tensorExtend_mul_matrix, vChangeMatrix_mul_inv, tensorExtend_one_matrix])
    (by rw [← tensorExtend_mul_matrix, vChangeInvMatrix_mul, tensorExtend_one_matrix])

/-- Unfolding of `vBasisEquiv` via `tensorExtend vChangeMatrix`. -/
theorem vBasisEquiv_apply (a : ComplexTensorSeries) :
    vBasisEquiv a = tensorExtend vChangeMatrix a := rfl

/-- Unfolding of `vBasisEquiv.symm` via `tensorExtend vChangeInvMatrix`. -/
theorem vBasisEquiv_symm_apply (a : ComplexTensorSeries) :
    vBasisEquiv.symm a = tensorExtend vChangeInvMatrix a := rfl

@[simp] theorem vBasisEquiv_X_zero : vBasisEquiv (WordSeries.X (0 : Fin 2)) = v1 := by
  rw [vBasisEquiv_apply, tensorExtend_X, Fin.sum_univ_two]
  simp [vChangeMatrix_def, v1_def, e1C_def, e2C_def]

@[simp] theorem vBasisEquiv_X_one : vBasisEquiv (WordSeries.X (1 : Fin 2)) = v2 := by
  rw [vBasisEquiv_apply, tensorExtend_X, Fin.sum_univ_two]
  simp [vChangeMatrix_def, v2_def, e1C_def, e2C_def]

@[simp] theorem vBasisEquiv_symm_v1 : vBasisEquiv.symm v1 = WordSeries.X (0 : Fin 2) := by
  rw [← vBasisEquiv_X_zero, vBasisEquiv.symm_apply_apply]

@[simp] theorem vBasisEquiv_symm_v2 : vBasisEquiv.symm v2 = WordSeries.X (1 : Fin 2) := by
  rw [← vBasisEquiv_X_one, vBasisEquiv.symm_apply_apply]

/-- Integer weight $\mathrm{count}_0(w) - \mathrm{count}_1(w)$ of a binary word $w$. -/
def wordWeight (w : FreeMonoid (Fin 2)) : ℤ :=
  (w.toList.count (0 : Fin 2) : ℤ) - (w.toList.count (1 : Fin 2) : ℤ)

theorem wordWeight_def (w : FreeMonoid (Fin 2)) :
    wordWeight w = (w.toList.count (0 : Fin 2) : ℤ) - (w.toList.count (1 : Fin 2) : ℤ) := rfl

private lemma list_count_zero_add_one (l : List (Fin 2)) :
    l.count (0 : Fin 2) + l.count (1 : Fin 2) = l.length := by
  induction l with
  | nil => simp
  | cons x _ ih => fin_cases x <;> simp <;> omega

@[simp] theorem wordWeight_one : wordWeight 1 = 0 := by simp [wordWeight_def]

@[simp] theorem wordWeight_mul (u v : FreeMonoid (Fin 2)) :
    wordWeight (u * v) = wordWeight u + wordWeight v := by
  simp only [wordWeight_def, FreeMonoid.toList_mul, List.count_append, Nat.cast_add]; ring

@[simp] theorem wordWeight_of_zero : wordWeight (FreeMonoid.of (0 : Fin 2)) = 1 := by
  simp [wordWeight_def]

@[simp] theorem wordWeight_of_one : wordWeight (FreeMonoid.of (1 : Fin 2)) = -1 := by
  simp [wordWeight_def]

/-- The magnitude of the weight of a word does not exceed its length. -/
theorem abs_wordWeight_le (w : FreeMonoid (Fin 2)) :
    |wordWeight w| ≤ (w.toList.length : ℤ) := by
  have h := list_count_zero_add_one w.toList
  rw [wordWeight_def, abs_le]; omega

/-- For every binary word $w$, the difference $|w| - \mathrm{weight}(w)$ is even. -/
theorem even_length_sub_wordWeight (w : FreeMonoid (Fin 2)) :
    Even ((w.toList.length : ℤ) - wordWeight w) := by
  have h := list_count_zero_add_one w.toList
  exact ⟨w.toList.count (1 : Fin 2), by rw [wordWeight_def]; omega⟩

/-- Coordinate projection onto binary words of weight `β`. -/
def weightProj (β : ℤ) : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries where
  toFun a := WordSeries.mk fun w ↦ if wordWeight w = β then WordSeries.coeff w a else 0
  map_add' a b := by ext w; simp [ite_add_zero]
  map_smul' c a := by ext w; simp

theorem weightProj_def (β : ℤ) (a : ComplexTensorSeries) :
    weightProj β a =
      WordSeries.mk fun w ↦ if wordWeight w = β then WordSeries.coeff w a else 0 := rfl

@[simp] theorem coeff_weightProj (β : ℤ) (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) :
    WordSeries.coeff w (weightProj β a) =
      if wordWeight w = β then WordSeries.coeff w a else 0 := by
  rw [weightProj_def, WordSeries.coeff_mk]

/-- Spectral projection $\rho^\beta$ onto the $\beta\mathrm{i}$-eigenspace of `rotDeriv ℂ`. -/
def eigProj (β : ℤ) : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries :=
  vBasisEquiv.toLinearMap ∘ₗ weightProj β ∘ₗ vBasisEquiv.symm.toLinearMap

theorem eigProj_def (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β a = vBasisEquiv (weightProj β (vBasisEquiv.symm a)) := rfl

/-- Level-$i$ spectral projection $\rho_i^\beta = \mathcal{H}_i \circ \rho^\beta$. -/
def levelEigProj (i : ℕ) (β : ℤ) : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries :=
  WordSeries.homogeneousProj ℂ (Fin 2) i ∘ₗ eigProj β

theorem levelEigProj_def (i : ℕ) (β : ℤ) (a : ComplexTensorSeries) :
    levelEigProj i β a = WordSeries.homogeneousProj ℂ (Fin 2) i (eigProj β a) := rfl

private lemma coeff_X_mul_of (j : Fin 2) (u : FreeMonoid (Fin 2)) (c : ComplexTensorSeries) :
    WordSeries.coeff (FreeMonoid.of j * u) (WordSeries.X j * c) = WordSeries.coeff u c := by
  classical
  rw [WordSeries.coeff_mul, Finset.sum_eq_single (FreeMonoid.of j, u)]
  · simp
  · intro p hp hne
    have hm := Finset.mem_mulAntidiagonal.mp hp
    have hp1 : p.1 ≠ FreeMonoid.of j := fun h ↦ by
      rw [h] at hm
      exact hne (Prod.ext h (mul_left_cancel hm))
    simp [hp1]
  · simp

private lemma coeff_mul_X_of (j : Fin 2) (u : FreeMonoid (Fin 2)) (c : ComplexTensorSeries) :
    WordSeries.coeff (u * FreeMonoid.of j) (c * WordSeries.X j) = WordSeries.coeff u c := by
  classical
  rw [WordSeries.coeff_mul, Finset.sum_eq_single (u, FreeMonoid.of j)]
  · simp
  · intro p hp hne
    have hm := Finset.mem_mulAntidiagonal.mp hp
    have hp2 : p.2 ≠ FreeMonoid.of j := fun h ↦ by
      rw [h] at hm
      exact hne (Prod.ext (mul_right_cancel hm) h)
    simp [hp2]
  · simp

private lemma weightProj_X_mul (j : Fin 2) (β : ℤ) (b : ComplexTensorSeries) :
    weightProj β (WordSeries.X j * b) =
      WordSeries.X j * weightProj (β - wordWeight (FreeMonoid.of j)) b := by
  classical
  ext w; rw [coeff_weightProj]
  by_cases h : ∃ u, w = FreeMonoid.of j * u
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_X_mul_of, coeff_X_mul_of, coeff_weightProj, wordWeight_mul]
    have hiff : wordWeight (FreeMonoid.of j) + wordWeight u = β ↔
        wordWeight u = β - wordWeight (FreeMonoid.of j) := by omega
    by_cases hw : wordWeight u = β - wordWeight (FreeMonoid.of j)
    · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
    · rw [ite_eq_right (mt hiff.mp hw), ite_eq_right hw]
  · have hzero : ∀ c : ComplexTensorSeries, WordSeries.coeff w (WordSeries.X j * c) = 0 :=
      fun c ↦ by
        rw [WordSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : p.1 ≠ FreeMonoid.of j := fun h1 ↦
          h ⟨p.2, (Finset.mem_mulAntidiagonal.mp hp).symm.trans (by rw [h1])⟩
        simp [hne]
    rw [hzero, hzero, ite_self]

private lemma weightProj_mul_X (j : Fin 2) (β : ℤ) (b : ComplexTensorSeries) :
    weightProj β (b * WordSeries.X j) =
      weightProj (β - wordWeight (FreeMonoid.of j)) b * WordSeries.X j := by
  classical
  ext w; rw [coeff_weightProj]
  by_cases h : ∃ u, w = u * FreeMonoid.of j
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_mul_X_of, coeff_mul_X_of, coeff_weightProj, wordWeight_mul]
    have hiff : wordWeight u + wordWeight (FreeMonoid.of j) = β ↔
        wordWeight u = β - wordWeight (FreeMonoid.of j) := by omega
    by_cases hw : wordWeight u = β - wordWeight (FreeMonoid.of j)
    · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
    · rw [ite_eq_right (mt hiff.mp hw), ite_eq_right hw]
  · have hzero : ∀ c : ComplexTensorSeries, WordSeries.coeff w (c * WordSeries.X j) = 0 :=
      fun c ↦ by
        rw [WordSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hne : p.2 ≠ FreeMonoid.of j := fun h2 ↦
          h ⟨p.1, (Finset.mem_mulAntidiagonal.mp hp).symm.trans (by rw [h2])⟩
        simp [hne]
    rw [hzero, hzero, ite_self]

@[simp] theorem eigProj_v1_mul (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β (v1 * a) = v1 * eigProj (β - 1) a := by
  rw [eigProj_def, eigProj_def, map_mul, vBasisEquiv_symm_v1, weightProj_X_mul,
    wordWeight_of_zero, map_mul, vBasisEquiv_X_zero]

@[simp] theorem eigProj_v2_mul (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β (v2 * a) = v2 * eigProj (β + 1) a := by
  rw [eigProj_def, eigProj_def, map_mul, vBasisEquiv_symm_v2, weightProj_X_mul,
    wordWeight_of_one, sub_neg_eq_add, map_mul, vBasisEquiv_X_one]

@[simp] theorem eigProj_qTensor_mul (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β (qTensor * a) = qTensor * eigProj β a := by
  rw [qTensor_def, smul_mul_assoc, add_mul, map_smul, map_add, mul_assoc, mul_assoc,
    eigProj_v1_mul, eigProj_v2_mul, eigProj_v2_mul, eigProj_v1_mul]
  simp only [sub_add_cancel, add_sub_cancel_right, ← mul_assoc, ← add_mul, ← smul_mul_assoc]

@[simp] theorem eigProj_mul_qTensor (β : ℤ) (a : ComplexTensorSeries) :
    eigProj β (a * qTensor) = eigProj β a * qTensor := by
  have hv1 : ∀ γ b, eigProj γ (b * v1) = eigProj (γ - 1) b * v1 := fun γ b ↦ by
    rw [eigProj_def, eigProj_def, map_mul, vBasisEquiv_symm_v1, weightProj_mul_X,
      wordWeight_of_zero, map_mul, vBasisEquiv_X_zero]
  have hv2 : ∀ γ b, eigProj γ (b * v2) = eigProj (γ + 1) b * v2 := fun γ b ↦ by
    rw [eigProj_def, eigProj_def, map_mul, vBasisEquiv_symm_v2, weightProj_mul_X,
      wordWeight_of_one, sub_neg_eq_add, map_mul, vBasisEquiv_X_one]
  rw [qTensor_def, mul_smul_comm, mul_add, map_smul, map_add, ← mul_assoc, ← mul_assoc,
    hv2, hv1, hv1, hv2]
  simp only [add_sub_cancel_right, sub_add_cancel, mul_assoc, ← mul_add, ← mul_smul_comm]

@[simp] theorem eigProj_one (β : ℤ) :
    eigProj β (1 : ComplexTensorSeries) = if β = 0 then 1 else 0 := by
  rw [eigProj_def, map_one]
  have hw : weightProj β (1 : ComplexTensorSeries) = if β = 0 then 1 else 0 := by
    classical
    ext w; rw [coeff_weightProj]
    by_cases hβ : β = 0
    · subst hβ; rw [ite_eq_left rfl]
      by_cases hw1 : w = 1
      · subst hw1; simp
      · simp [hw1]
    · rw [ite_eq_right hβ, WordSeries.coeff_zero]
      by_cases hw1 : w = 1
      · subst hw1; simp [Ne.symm hβ]
      · simp [hw1]
  rw [hw]; split_ifs <;> simp

/-- Orthogonality and idempotence of spectral projections $\rho^\alpha \circ \rho^\beta$. -/
@[simp] theorem eigProj_eigProj (α β : ℤ) (a : ComplexTensorSeries) :
    eigProj α (eigProj β a) = if α = β then eigProj β a else 0 := by
  rw [eigProj_def, eigProj_def, vBasisEquiv.symm_apply_apply]
  have hwp : weightProj α (weightProj β (vBasisEquiv.symm a)) =
      if α = β then weightProj β (vBasisEquiv.symm a) else 0 := by
    ext w; rw [coeff_weightProj, coeff_weightProj]
    by_cases hαβ : α = β
    · subst hαβ; rw [ite_eq_left rfl, coeff_weightProj]; split_ifs <;> rfl
    · rw [ite_eq_right hαβ, WordSeries.coeff_zero]
      split_ifs with h1 h2
      · exact (hαβ (h1.symm.trans h2)).elim
      · rfl
      · rfl
  rw [hwp]; split_ifs <;> simp

/-- Homogeneous projections commute with `eigProj`. -/
theorem levelEigProj_comm (i : ℕ) (β : ℤ) (a : ComplexTensorSeries) :
    levelEigProj i β a = eigProj β (WordSeries.homogeneousProj ℂ (Fin 2) i a) := by
  rw [levelEigProj_def, eigProj_def, eigProj_def, vBasisEquiv_apply, vBasisEquiv_apply,
    tensorExtend_homogeneousProj]
  congr 1
  have hwp : WordSeries.homogeneousProj ℂ (Fin 2) i (weightProj β (vBasisEquiv.symm a)) =
      weightProj β (WordSeries.homogeneousProj ℂ (Fin 2) i (vBasisEquiv.symm a)) := by
    ext w
    rw [WordSeries.coeff_homogeneousProj, coeff_weightProj, coeff_weightProj,
      WordSeries.coeff_homogeneousProj]
    split_ifs <;> rfl
  rw [hwp, vBasisEquiv_symm_apply, vBasisEquiv_symm_apply, tensorExtend_homogeneousProj]

/-- $\rho_i^\beta$ vanishes whenever $|\beta| > i$. -/
theorem levelEigProj_eq_zero_of_lt_abs {i : ℕ} {β : ℤ} (h : (i : ℤ) < |β|)
    (a : ComplexTensorSeries) : levelEigProj i β a = 0 := by
  rw [levelEigProj_def, eigProj_def, vBasisEquiv_apply, tensorExtend_homogeneousProj,
    ← vBasisEquiv_apply]
  have hzero : WordSeries.homogeneousProj ℂ (Fin 2) i (weightProj β (vBasisEquiv.symm a)) = 0 := by
    ext w
    rw [WordSeries.coeff_homogeneousProj, coeff_weightProj, WordSeries.coeff_zero]
    split_ifs with hlen hwt
    · have habs := abs_wordWeight_le w; rw [hlen, hwt] at habs; omega
    · rfl
    · rfl
  rw [hzero, map_zero]

/-- $\rho_i^\beta$ vanishes whenever $i - \beta$ is odd. -/
theorem levelEigProj_eq_zero_of_odd {i : ℕ} {β : ℤ} (h : ¬ Even ((i : ℤ) - β))
    (a : ComplexTensorSeries) : levelEigProj i β a = 0 := by
  rw [levelEigProj_def, eigProj_def, vBasisEquiv_apply, tensorExtend_homogeneousProj,
    ← vBasisEquiv_apply]
  have hzero : WordSeries.homogeneousProj ℂ (Fin 2) i (weightProj β (vBasisEquiv.symm a)) = 0 := by
    ext w
    rw [WordSeries.coeff_homogeneousProj, coeff_weightProj, WordSeries.coeff_zero]
    split_ifs with hlen hwt
    · have hev := even_length_sub_wordWeight w; rw [hlen, hwt] at hev; exact (h hev).elim
    · rfl
    · rfl
  rw [hzero, map_zero]

/-- Completeness of the spectral decomposition at homogeneous level $i$. -/
theorem sum_levelEigProj_eq_homogeneousProj (i : ℕ) (a : ComplexTensorSeries) :
    ∑ β ∈ Finset.Icc (-(i : ℤ)) i, levelEigProj i β a =
      WordSeries.homogeneousProj ℂ (Fin 2) i a := by
  have hinner : ∑ β ∈ Finset.Icc (-(i : ℤ)) i,
      WordSeries.homogeneousProj ℂ (Fin 2) i (weightProj β (vBasisEquiv.symm a)) =
      WordSeries.homogeneousProj ℂ (Fin 2) i (vBasisEquiv.symm a) := by
    ext w; rw [coeff_sum_finset, WordSeries.coeff_homogeneousProj]
    by_cases hw : w.toList.length = i
    · rw [ite_eq_left hw, Finset.sum_eq_single (wordWeight w)]
      · simp [hw]
      · intro β _ hβ; simp [hw, Ne.symm hβ]
      · intro hnot
        have habs := abs_wordWeight_le w; rw [hw, abs_le] at habs
        exact (hnot (Finset.mem_Icc.mpr habs)).elim
    · rw [ite_eq_right hw]; exact Finset.sum_eq_zero fun β _ ↦ by simp [hw]
  calc
    ∑ β ∈ Finset.Icc (-(i : ℤ)) i, levelEigProj i β a
      = ∑ β ∈ Finset.Icc (-(i : ℤ)) i,
          vBasisEquiv
            (WordSeries.homogeneousProj ℂ (Fin 2) i (weightProj β (vBasisEquiv.symm a))) :=
        Finset.sum_congr rfl fun β _ ↦ by
          rw [levelEigProj_def, eigProj_def, vBasisEquiv_apply, tensorExtend_homogeneousProj,
            ← vBasisEquiv_apply]
    _ = vBasisEquiv (WordSeries.homogeneousProj ℂ (Fin 2) i (vBasisEquiv.symm a)) := by
          rw [← map_sum, hinner]
    _ = WordSeries.homogeneousProj ℂ (Fin 2) i a := by
          rw [vBasisEquiv_apply, ← tensorExtend_homogeneousProj, ← vBasisEquiv_apply,
            vBasisEquiv.apply_symm_apply]

/-- Eigenvalue equation $f(\rho^\beta(a)) = \beta\mathrm{i}\,\rho^\beta(a)$. -/
theorem rotDeriv_eigProj (β : ℤ) (a : ComplexTensorSeries) :
    rotDeriv ℂ (eigProj β a) = ((β : ℂ) * Complex.I) • eigProj β a := by
  let diagI : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Complex.I
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -Complex.I
  have hcomm : vChangeMatrix * diagI = jMatrix ℂ * vChangeMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vChangeMatrix_def, jMatrix_def, diagI, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : ∀ b : ComplexTensorSeries,
      tensorDeriv diagI (weightProj β b) = ((β : ℂ) * Complex.I) • weightProj β b := fun b ↦ by
    ext w
    rw [coeff_tensorDeriv, WordSeries.coeff_smul, coeff_weightProj, smul_eq_mul]
    have hsum : ∑ k : Fin w.toList.length, ∑ c : Fin 2,
        diagI (w.toList[k]) c *
          WordSeries.coeff (FreeMonoid.ofList (w.toList.set k.1 c)) (weightProj β b) =
        (∑ k : Fin w.toList.length, diagI (w.toList[k]) (w.toList[k])) *
          WordSeries.coeff w (weightProj β b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (w.toList[k])]
      · rw [show FreeMonoid.ofList (w.toList.set k.1 (w.toList[k])) = w from
          FreeMonoid.ext (by simp)]
      · intro c _ hc
        generalize hw : w.toList[k] = x at hc ⊢
        fin_cases x <;> fin_cases c <;> simp_all [diagI]
      · simp
    rw [hsum, coeff_weightProj]
    have htr : ∑ k : Fin w.toList.length, diagI (w.toList[k]) (w.toList[k]) =
        (wordWeight w : ℂ) * Complex.I := by
      have hlist : ∀ l : List (Fin 2),
          (l.map fun x ↦ diagI x x).sum =
            ((l.count (0 : Fin 2) : ℂ) - (l.count (1 : Fin 2) : ℂ)) * Complex.I := fun l ↦ by
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, ih]
          fin_cases x <;> simp [diagI] <;> ring
      have hfin : ∑ k : Fin w.toList.length, diagI (w.toList[k]) (w.toList[k]) =
          (w.toList.map fun x ↦ diagI x x).sum := by
        rw [← Fin.sum_ofFn]; congr 1
        exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [hfin, hlist, wordWeight_def]; push_cast; rfl
    rw [htr]
    by_cases hw : wordWeight w = β <;> simp [hw]
  rw [eigProj_def, vBasisEquiv_apply, rotDeriv_def,
    ← tensorExtend_tensorDeriv_comm vChangeMatrix diagI (jMatrix ℂ) hcomm, hdiag, map_smul]

/-- Second-order eigenvalue equation $f^2(\rho^\beta(a)) = -\beta^2 \rho^\beta(a)$. -/
theorem rotDeriv_sq_eigProj (β : ℤ) (a : ComplexTensorSeries) :
    rotDeriv ℂ (rotDeriv ℂ (eigProj β a)) = (-((β : ℂ) ^ 2)) • eigProj β a := by
  rw [rotDeriv_eigProj, map_smul, rotDeriv_eigProj, smul_smul]
  congr 1
  linear_combination ((β : ℂ) ^ 2) * Complex.I_sq

/-- Half-turn rotation $-I_2$ acts on $\rho^\beta(a)$ by the parity sign $(-1)^{|\beta|}$. -/
theorem tensorExtend_neg_one_eigProj (β : ℤ) (a : ComplexTensorSeries) :
    tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℂ) (eigProj β a) =
      (-1 : ℂ) ^ β.natAbs • eigProj β a := by
  have hcomm : (-1 : Matrix (Fin 2) (Fin 2) ℂ) * vChangeMatrix =
      vChangeMatrix * (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  have hwp : tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℂ) (weightProj β (vBasisEquiv.symm a)) =
      (-1 : ℂ) ^ β.natAbs • weightProj β (vBasisEquiv.symm a) := by
    ext w
    rw [tensorExtend_neg_one_coeff, WordSeries.coeff_smul, coeff_weightProj, smul_eq_mul]
    by_cases hw : wordWeight w = β
    · rw [ite_eq_left hw]
      obtain ⟨k, hk⟩ := hw ▸ even_length_sub_wordWeight w
      have hpar : Even w.toList.length ↔ Even β.natAbs := by
        rw [← Int.even_natCast, Int.natAbs_even]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - k, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + k, by omega⟩⟩
      have hpow : (-1 : ℂ) ^ w.toList.length = (-1 : ℂ) ^ β.natAbs := by
        by_cases he : Even w.toList.length
        · rw [he.neg_one_pow, (hpar.mp he).neg_one_pow]
        · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow,
            (Nat.not_even_iff_odd.mp (mt hpar.mpr he)).neg_one_pow]
      rw [hpow]
    · simp [hw]
  calc
    tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℂ) (eigProj β a)
      = ((tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℂ)).comp (tensorExtend vChangeMatrix))
          (weightProj β (vBasisEquiv.symm a)) := rfl
    _ = ((tensorExtend vChangeMatrix).comp (tensorExtend (-1 : Matrix (Fin 2) (Fin 2) ℂ)))
          (weightProj β (vBasisEquiv.symm a)) := by
          rw [← tensorExtend_mul_matrix, hcomm, tensorExtend_mul_matrix]
    _ = (-1 : ℂ) ^ β.natAbs • eigProj β a := by
          simp only [AlgHom.comp_apply, hwp, map_smul, eigProj_def, vBasisEquiv_apply]

/-- Multiplicative grading of the spectral projections
$\rho^\gamma(\rho^\alpha(a)\rho^\beta(b))$. -/
theorem eigProj_mul_eigProj (α β γ : ℤ) (a b : ComplexTensorSeries) :
    eigProj γ (eigProj α a * eigProj β b) =
      if α + β = γ then eigProj α a * eigProj β b else 0 := by
  have hwp : ∀ x y : ComplexTensorSeries,
      weightProj γ (weightProj α x * weightProj β y) =
        if α + β = γ then weightProj α x * weightProj β y else 0 := fun x y ↦ by
    ext w
    by_cases h : α + β = γ
    · subst h; rw [ite_eq_left rfl, coeff_weightProj, WordSeries.coeff_mul]
      by_cases hw : wordWeight w = α + β
      · rw [ite_eq_left hw]
      · rw [ite_eq_right hw]
        refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
        have hlen := congrArg wordWeight (Finset.mem_mulAntidiagonal.mp hp)
        rw [wordWeight_mul] at hlen
        by_cases h1 : wordWeight p.1 = α
        · simp [h1, show wordWeight p.2 ≠ β by omega]
        · simp [h1]
    · rw [ite_eq_right h, coeff_weightProj, WordSeries.coeff_zero]
      by_cases hw : wordWeight w = γ
      · rw [ite_eq_left hw, WordSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlen := congrArg wordWeight (Finset.mem_mulAntidiagonal.mp hp)
        rw [wordWeight_mul] at hlen
        by_cases h1 : wordWeight p.1 = α
        · simp [h1, show wordWeight p.2 ≠ β by omega]
        · simp [h1]
      · rw [ite_eq_right hw]
  rw [eigProj_def, eigProj_def, eigProj_def, ← map_mul vBasisEquiv, vBasisEquiv.symm_apply_apply,
    hwp]
  split_ifs <;> simp

/-- Convolution formula for `levelEigProj n β (a * b)`. -/
theorem levelEigProj_mul_eq_sum (n : ℕ) (β : ℤ) (a b : ComplexTensorSeries) :
    levelEigProj n β (a * b) =
      ∑ k ∈ Finset.range (n + 1), ∑ γ ∈ Finset.Icc (-(k : ℤ)) k,
        levelEigProj k γ a * levelEigProj (n - k) (β - γ) b := by
  rw [levelEigProj_comm, homogeneousProj_mul_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sum_levelEigProj_eq_homogeneousProj k a,
    ← sum_levelEigProj_eq_homogeneousProj (n - k) b, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ δ : ℤ,
      eigProj β (levelEigProj k γ a * levelEigProj (n - k) δ b) =
        if γ + δ = β then levelEigProj k γ a * levelEigProj (n - k) δ b else 0 := fun δ ↦ by
    rw [levelEigProj_comm k γ a, levelEigProj_comm (n - k) δ b, eigProj_mul_eigProj]
  simp_rw [hterm]
  by_cases hmem : β - γ ∈ Finset.Icc (-((n - k : ℕ) : ℤ)) (n - k : ℕ)
  · rw [Finset.sum_eq_single (β - γ)]
    · simp
    · intro δ _ _; rw [ite_eq_right (by omega)]
    · intro hnot; exact (hnot hmem).elim
  · rw [Finset.sum_eq_zero fun δ hδ ↦ ite_eq_right (fun _ ↦ hmem (by convert hδ using 1; omega))]
    have hlt : ((n - k : ℕ) : ℤ) < |β - γ| := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
      rw [lt_abs]; rcases hmem with h1 | h2 <;> [right; left] <;> omega
    rw [levelEigProj_eq_zero_of_lt_abs hlt, mul_zero]

/-- Right multiplication by $q$ shifts homogeneous degree by $2$ and preserves weight $\beta$. -/
theorem levelEigProj_mul_right_qTensor (n : ℕ) (β : ℤ) (a : ComplexTensorSeries) :
    levelEigProj (n + 2) β (a * qTensor) = levelEigProj n β a * qTensor := by
  have hqdeg : ∀ m, WordSeries.homogeneousProj ℂ (Fin 2) m qTensor =
      if m = 2 then qTensor else 0 := fun m ↦ by
    rw [← isoTensorC_eq_qTensor, isoTensorC_def, map_add]
    have hmul : ∀ j : Fin 2,
        WordSeries.homogeneousProj ℂ (Fin 2) m
          (WordSeries.X j * WordSeries.X j : ComplexTensorSeries) =
        if m = 2 then WordSeries.X j * WordSeries.X j else 0 := fun j ↦ by
      rw [homogeneousProj_mul_eq_sum]
      by_cases hm : m = 2
      · subst hm; rw [ite_eq_left rfl, Finset.sum_eq_single 1]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      · rw [ite_eq_right hm]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = 1
        · subst hk; simp [show m - 1 ≠ 1 by omega]
        · simp [hk]
    rw [e1C_def, e2C_def, hmul 0, hmul 1]; split_ifs <;> simp
  rw [levelEigProj_def, eigProj_mul_qTensor, homogeneousProj_mul_eq_sum, Finset.sum_eq_single n]
  · simp [hqdeg 2, levelEigProj_def]
  · intro k hk _
    have hne : n + 2 - k ≠ 2 := by have := Finset.mem_range.mp hk; omega
    simp [hqdeg (n + 2 - k), hne]
  · simp

/-! ### 2. Formal Geometric Inversion, Degree Scaling, and Neumann Series -/

section FormalInverseAndScaling

variable {R : Type*} [CommRing R]

/-- Formal geometric inverse $(1 - x)^{-1} = \sum_{k=0}^\infty x^k$ in `WordSeries (Fin 2) R`. -/
def oneSubInv (x : WordSeries (Fin 2) R) : WordSeries (Fin 2) R :=
  WordSeries.mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (x ^ k)

theorem oneSubInv_def (x : WordSeries (Fin 2) R) :
    oneSubInv x =
      WordSeries.mk fun w ↦
        ∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (x ^ k) := rfl

@[simp] theorem coeff_oneSubInv (w : FreeMonoid (Fin 2)) (x : WordSeries (Fin 2) R) :
    WordSeries.coeff w (oneSubInv x) =
      ∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (x ^ k) := by
  rw [oneSubInv_def, WordSeries.coeff_mk]

@[simp] theorem constantCoeff_oneSubInv (x : WordSeries (Fin 2) R) :
    WordSeries.constantCoeff (oneSubInv x) = 1 := by
  rw [WordSeries.constantCoeff_apply, coeff_oneSubInv, FreeMonoid.toList_one, List.length_nil,
    Finset.sum_range_one, pow_zero]
  simp

private lemma coeff_mul_oneSubInv {x : WordSeries (Fin 2) R} (hx : WordSeries.constantCoeff x = 0)
    (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (x * oneSubInv x) =
      ∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (x ^ (k + 1)) := by
  rw [WordSeries.coeff_mul]
  have hext : ∀ p ∈ Finset.mulAntidiagonal w,
      WordSeries.coeff p.1 x * WordSeries.coeff p.2 (oneSubInv x) =
        WordSeries.coeff p.1 x *
          ∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff p.2 (x ^ k) := fun p hp ↦ by
    congr 1; rw [coeff_oneSubInv]
    have hlen := congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length)
      (Finset.mem_mulAntidiagonal.mp hp)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    exact WordSeries.coeff_pow_eq_zero_of_length_lt hx (by omega)
  rw [Finset.sum_congr rfl hext]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← WordSeries.coeff_mul, ← pow_succ']

private lemma coeff_oneSubInv_mul {x : WordSeries (Fin 2) R} (hx : WordSeries.constantCoeff x = 0)
    (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (oneSubInv x * x) =
      ∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (x ^ (k + 1)) := by
  rw [WordSeries.coeff_mul]
  have hext : ∀ p ∈ Finset.mulAntidiagonal w,
      WordSeries.coeff p.1 (oneSubInv x) * WordSeries.coeff p.2 x =
        (∑ k ∈ Finset.range (w.toList.length + 1), WordSeries.coeff p.1 (x ^ k)) *
          WordSeries.coeff p.2 x := fun p hp ↦ by
    congr 1; rw [coeff_oneSubInv]
    have hlen := congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length)
      (Finset.mem_mulAntidiagonal.mp hp)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [Finset.mem_range, not_lt] at hnot
    exact WordSeries.coeff_pow_eq_zero_of_length_lt hx (by omega)
  rw [Finset.sum_congr rfl hext]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← WordSeries.coeff_mul, ← pow_succ]

/-- Right-inverse identity $(1 - x) \cdot \mathrm{oneSubInv}(x) = 1$ for zero-constant series. -/
theorem one_sub_mul_oneSubInv {x : WordSeries (Fin 2) R} (hx : WordSeries.constantCoeff x = 0) :
    (1 - x) * oneSubInv x = 1 := by
  ext w
  rw [sub_mul, one_mul, coeff_sub, coeff_oneSubInv, coeff_mul_oneSubInv hx,
    ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ WordSeries.coeff w (x ^ k)) (w.toList.length + 1), pow_zero,
    WordSeries.coeff_pow_eq_zero_of_length_lt hx (Nat.lt_succ_self _), sub_zero]

/-- Left-inverse identity $\mathrm{oneSubInv}(x) \cdot (1 - x) = 1$ for zero-constant series. -/
theorem oneSubInv_mul_one_sub {x : WordSeries (Fin 2) R} (hx : WordSeries.constantCoeff x = 0) :
    oneSubInv x * (1 - x) = 1 := by
  ext w
  rw [mul_sub, mul_one, coeff_sub, coeff_oneSubInv, coeff_oneSubInv_mul hx,
    ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ WordSeries.coeff w (x ^ k)) (w.toList.length + 1), pow_zero,
    WordSeries.coeff_pow_eq_zero_of_length_lt hx (Nat.lt_succ_self _), sub_zero]

/-- Solving $(1 - x) y = z$ uniquely as $y = \mathrm{oneSubInv}(x) \cdot z$ when
$\mathrm{const}(x) = 0$. -/
theorem eq_oneSubInv_mul_of_mul_eq {x y z : WordSeries (Fin 2) R}
    (hx : WordSeries.constantCoeff x = 0) (h : (1 - x) * y = z) :
    y = oneSubInv x * z := by
  rw [← h, ← mul_assoc, oneSubInv_mul_one_sub hx, one_mul]

/-- Degree-scaling $R$-algebra endomorphism multiplying degree-$n$ components by $c^n$. -/
def scaleSeries (c : R) : WordSeries (Fin 2) R →ₐ[R] WordSeries (Fin 2) R :=
  tensorExtend (c • (1 : Matrix (Fin 2) (Fin 2) R))

theorem scaleSeries_def (c : R) :
    scaleSeries c = tensorExtend (c • (1 : Matrix (Fin 2) (Fin 2) R)) := rfl

@[simp] theorem coeff_scaleSeries (c : R) (w : FreeMonoid (Fin 2)) (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (scaleSeries c a) = c ^ w.toList.length * WordSeries.coeff w a :=
  tensorExtend_smul_one_coeff c w a

/-- Degree scaling commutes with formal geometric inversion. -/
theorem scaleSeries_oneSubInv (c : R) (x : WordSeries (Fin 2) R) :
    scaleSeries c (oneSubInv x) = oneSubInv (scaleSeries c x) := by
  ext w
  rw [coeff_scaleSeries, coeff_oneSubInv, coeff_oneSubInv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← coeff_scaleSeries, map_pow]

/-- Degree scaling commutes with homogeneous degree projections. -/
theorem scaleSeries_homogeneousProj (c : R) (n : ℕ) (a : WordSeries (Fin 2) R) :
    scaleSeries c (WordSeries.homogeneousProj R (Fin 2) n a) =
      WordSeries.homogeneousProj R (Fin 2) n (scaleSeries c a) :=
  (tensorExtend_homogeneousProj (c • (1 : Matrix (Fin 2) (Fin 2) R)) n a).symm

end FormalInverseAndScaling

/-- Degree scaling commutes with spectral projections $\rho^\beta$. -/
theorem scaleSeries_eigProj (c : ℂ) (β : ℤ) (a : ComplexTensorSeries) :
    scaleSeries c (eigProj β a) = eigProj β (scaleSeries c a) := by
  have hcomm : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * vChangeMatrix =
      vChangeMatrix * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by simp
  have hcomm' : (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * vChangeInvMatrix =
      vChangeInvMatrix * (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by simp
  have hwp : ∀ b : ComplexTensorSeries,
      scaleSeries c (weightProj β b) = weightProj β (scaleSeries c b) := fun b ↦ by
    ext w; rw [coeff_scaleSeries, coeff_weightProj, coeff_weightProj, coeff_scaleSeries]
    split_ifs <;> simp
  have h1 : scaleSeries c (eigProj β a) =
      vBasisEquiv (scaleSeries c (weightProj β (vBasisEquiv.symm a))) := by
    rw [scaleSeries_def, eigProj_def, vBasisEquiv_apply, vBasisEquiv_apply, ← AlgHom.comp_apply,
      ← tensorExtend_mul_matrix, hcomm, tensorExtend_mul_matrix, AlgHom.comp_apply]
  have h2 : scaleSeries c (vBasisEquiv.symm a) = vBasisEquiv.symm (scaleSeries c a) := by
    rw [scaleSeries_def, vBasisEquiv_symm_apply, vBasisEquiv_symm_apply, ← AlgHom.comp_apply,
      ← tensorExtend_mul_matrix, hcomm', tensorExtend_mul_matrix, AlgHom.comp_apply]
  rw [h1, hwp, h2, ← eigProj_def]

/-- Alternating formal Neumann series $\sum_{l=0}^\infty (-1)^l T^l(a)$ for a linear operator
$T : T((\mathbb{C}^2)) \to T((\mathbb{C}^2))$. -/
def neumannAltSeries (T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries)
    (a : ComplexTensorSeries) : ComplexTensorSeries :=
  WordSeries.mk fun w ↦
    ∑ l ∈ Finset.range (w.toList.length + 1), (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a)

theorem neumannAltSeries_def (T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries)
    (a : ComplexTensorSeries) :
    neumannAltSeries T a = WordSeries.mk fun w ↦
      ∑ l ∈ Finset.range (w.toList.length + 1), (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a) :=
  rfl

@[simp] theorem coeff_neumannAltSeries (T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries)
    (w : FreeMonoid (Fin 2)) (a : ComplexTensorSeries) :
    WordSeries.coeff w (neumannAltSeries T a) =
      ∑ l ∈ Finset.range (w.toList.length + 1), (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a) := by
  rw [neumannAltSeries_def, WordSeries.coeff_mk]

/-- Iterates $T^l(a)$ of a strictly degree-raising linear operator vanish on all words of length
strictly less than $l$. -/
theorem coeff_pow_eq_zero_of_length_lt {T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries}
    (hT : ∀ m a, (∀ w, w.toList.length < m → WordSeries.coeff w a = 0) →
      ∀ w, w.toList.length < m + 1 → WordSeries.coeff w (T a) = 0)
    (a : ComplexTensorSeries) :
    ∀ l w, w.toList.length < l → WordSeries.coeff w ((T ^ l) a) = 0 := by
  intro l; induction l with
  | zero => intro _ hw; omega
  | succ l ih =>
    intro w hw
    rw [show (T ^ (l + 1)) a = T ((T ^ l) a) by rw [pow_succ']; rfl]
    exact hT l ((T ^ l) a) ih w hw

/-- Right-inverse identity $(I + T)(\mathrm{neumannAltSeries}\, T\, a) = a$ for a strictly
degree-raising linear operator $T$. -/
theorem add_apply_neumannAltSeries {T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries}
    (hT : ∀ m a, (∀ w, w.toList.length < m → WordSeries.coeff w a = 0) →
      ∀ w, w.toList.length < m + 1 → WordSeries.coeff w (T a) = 0)
    (a : ComplexTensorSeries) :
    neumannAltSeries T a + T (neumannAltSeries T a) = a := by
  ext w; set n := w.toList.length
  let b₂ : ComplexTensorSeries := ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l • (T ^ l) a
  have hdiff : ∀ v, v.toList.length < n → WordSeries.coeff v (neumannAltSeries T a - b₂) = 0 :=
    fun v hv ↦ by
      rw [coeff_sub, coeff_neumannAltSeries, coeff_sum_finset]
      have heq : ∑ l ∈ Finset.range (v.toList.length + 1),
          (-1 : ℂ) ^ l * WordSeries.coeff v ((T ^ l) a) =
          ∑ l ∈ Finset.range (n + 1), WordSeries.coeff v ((-1 : ℂ) ^ l • (T ^ l) a) := by
        simp only [WordSeries.coeff_smul, smul_eq_mul]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hnot ↦ ?_
        rw [Finset.mem_range, not_lt] at hnot
        rw [coeff_pow_eq_zero_of_length_lt hT a l v (by omega), mul_zero]
      rw [heq, sub_self]
  have hTw : WordSeries.coeff w (T (neumannAltSeries T a)) = WordSeries.coeff w (T b₂) := by
    have h0 := hT n (neumannAltSeries T a - b₂) hdiff w (Nat.lt_succ_self n)
    rwa [map_sub, coeff_sub, sub_eq_zero] at h0
  rw [WordSeries.coeff_add, coeff_neumannAltSeries, hTw]
  have hTb₂ : WordSeries.coeff w (T b₂) =
      ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ (l + 1)) a) := by
    simp only [b₂, map_sum, map_smul, coeff_sum_finset, WordSeries.coeff_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show T ((T ^ l) a) = (T ^ (l + 1)) a by rw [pow_succ']; rfl]
  rw [hTb₂, ← Finset.sum_add_distrib]
  have htele : ∑ l ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a) +
        (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ (l + 1)) a)) =
      ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a) -
          (-1 : ℂ) ^ (l + 1) * WordSeries.coeff w ((T ^ (l + 1)) a)) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]; ring
  rw [htele, Finset.sum_range_sub' (fun l ↦ (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a)) (n + 1),
    pow_zero, one_mul, coeff_pow_eq_zero_of_length_lt hT a (n + 1) w (Nat.lt_succ_self n),
    mul_zero, sub_zero]
  rfl

/-- Left-inverse identity $\mathrm{neumannAltSeries}\, T\, (a + T a) = a$ for a strictly
degree-raising linear operator $T$. -/
theorem neumannAltSeries_add_apply {T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries}
    (hT : ∀ m a, (∀ w, w.toList.length < m → WordSeries.coeff w a = 0) →
      ∀ w, w.toList.length < m + 1 → WordSeries.coeff w (T a) = 0)
    (a : ComplexTensorSeries) :
    neumannAltSeries T (a + T a) = a := by
  ext w; rw [coeff_neumannAltSeries]
  have htele : ∑ l ∈ Finset.range (w.toList.length + 1),
      (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) (a + T a)) =
      ∑ l ∈ Finset.range (w.toList.length + 1),
        ((-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a) -
          (-1 : ℂ) ^ (l + 1) * WordSeries.coeff w ((T ^ (l + 1)) a)) :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [map_add, WordSeries.coeff_add,
        show (T ^ l) (T a) = (T ^ (l + 1)) a by rw [pow_succ]; rfl, pow_succ]
      ring
  rw [htele, Finset.sum_range_sub' (fun l ↦ (-1 : ℂ) ^ l * WordSeries.coeff w ((T ^ l) a))
      (w.toList.length + 1), pow_zero, one_mul,
    coeff_pow_eq_zero_of_length_lt hT a (w.toList.length + 1) w (Nat.lt_succ_self _),
    mul_zero, sub_zero]
  rfl

/-- Uniqueness of the solution to $a + T a = b$ for a strictly degree-raising linear operator
$T$. -/
theorem eq_neumannAltSeries_of_add_apply_eq {T : ComplexTensorSeries →ₗ[ℂ] ComplexTensorSeries}
    (hT : ∀ m a, (∀ w, w.toList.length < m → WordSeries.coeff w a = 0) →
      ∀ w, w.toList.length < m + 1 → WordSeries.coeff w (T a) = 0)
    {a b : ComplexTensorSeries} (h : a + T a = b) :
    a = neumannAltSeries T b := by
  rw [← h, neumannAltSeries_add_apply hT]

end Papers.arxiv_2311_03279
