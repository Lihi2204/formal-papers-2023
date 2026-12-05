module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.Toeplitz.Basic
public import Papers.arxiv_2312_10577.DirectBCFD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform-Grid Toeplitz Block Structure of the Direct CN-BCFD Stiffness Matrix

Formalizes Remark 2 (`\eqref{coeff-b}`) of Meijie Kong and Hongfei Fu, "A fast fractional
block-centered finite difference method for two-sided space-fractional diffusion equations on
general nonuniform grids" (`arXiv:2312.10577`), establishing the bidiagonal-times-block
factorization $\bm{A}^n = \gamma \bm{D}^{L,n} \bm{A}^L + (1 - \gamma) \bm{D}^{R,n} \bm{A}^R$
on uniform meshes, the exact lower-triangular Toeplitz structure (`Matrix.toeplitz` from
`PaperLib.Analysis.Toeplitz.Basic`) of the $(M - 2) \times (M - 2)$ principal submatrix
$\bm{A}_{M-2,M-2}^L$, and the skew-transpose identity
$\bm{A}_{M-2,M-2}^R = -\bigl(\bm{A}_{M-2,M-2}^L\bigr)^\top$ correcting Remark 2 (`\eqref{coeff-b}`).

## Main declarations

* `Papers.arxiv_2312_10577.uniformWeightQ`: uniform-grid Toeplitz weights
  $q_1, q_2, \dots, q_{M-2}$.
* `Papers.arxiv_2312_10577.uniformDiffBlockL`, `Papers.arxiv_2312_10577.uniformDiffBlockR`,
  `Papers.arxiv_2312_10577.uniformDiagDiffL`, `Papers.arxiv_2312_10577.uniformDiagDiffR`,
  `Papers.arxiv_2312_10577.directStiffnessMatrix_uniform_eq`: uniform-grid factorization
  $\bm{A}^n = \gamma \bm{D}^{L,n} \bm{A}^L + (1 - \gamma) \bm{D}^{R,n} \bm{A}^R$.
* `Papers.arxiv_2312_10577.uniformDiffBlockSubL`,
  `Papers.arxiv_2312_10577.uniformDiffBlockSubR`,
  `Papers.arxiv_2312_10577.uniformDiffBlockL_submatrix_isToeplitz`,
  `Papers.arxiv_2312_10577.uniformDiffBlockR_submatrix_eq_neg_transpose`: exact Toeplitz and
  skew-transpose submatrix identities.

## Source correspondence

* `Fast_BCFD.Revision.tex`:
  - Section 2, Remark 2 `\eqref{coeff-b}`: `uniformWeightQ`, `uniformDiffBlockL`,
    `uniformDiffBlockR`, `uniformDiagDiffL`, `uniformDiagDiffR`,
    `directStiffnessMatrix_uniform_eq`, `uniformDiffBlockSubL`, `uniformDiffBlockSubR`,
    `uniformDiffBlockL_submatrix_isToeplitz`, `uniformDiffBlockR_submatrix_eq_neg_transpose`.

## Formalization Notes

* Remark 2 `\eqref{coeff-b}` (L476) prints $\bm{A}_{M-2,M-2}^R = (\bm{A}_{M-2,M-2}^L)^\top$
  without the minus sign $-\bigl(\bm{A}_{M-2,M-2}^L\bigr)^\top$ required by $\bm{D}^{R,n}$.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2312_10577

/-- Uniform-grid Toeplitz weights $q_{d+1}$ ($d \in \mathbb{N}$, 0-based index corresponding to
$1, 2, 3, \dots$ in Remark 2 `\eqref{coeff-b}`):
$q_1 = \frac{h^{2-\alpha}}{\Gamma(4-\alpha)}$,
$q_2 = \frac{h^{2-\alpha}}{\Gamma(4-\alpha)} (2^{3-\alpha} - 3)$, and for $d \ge 2$,
$q_{d+1} = \frac{h^{2-\alpha}}{\Gamma(4-\alpha)}
((d+1)^{3-\alpha} - 3 d^{3-\alpha} + 3 (d-1)^{3-\alpha} - (d-2)^{3-\alpha})$. -/
def uniformWeightQ (h α : ℝ) (d : ℕ) : ℝ :=
  (h ^ (2 - α) / Real.Gamma (4 - α)) *
    if d = 0 then 1
    else if d = 1 then (2 : ℝ) ^ (3 - α) - 3
    else ((d + 1 : ℕ) : ℝ) ^ (3 - α) - 3 * (d : ℝ) ^ (3 - α) +
      3 * ((d - 1 : ℕ) : ℝ) ^ (3 - α) - ((d - 2 : ℕ) : ℝ) ^ (3 - α)

/-- Definitional unfolding of `uniformWeightQ`. -/
lemma uniformWeightQ_def (h α : ℝ) (d : ℕ) :
    uniformWeightQ h α d =
      (h ^ (2 - α) / Real.Gamma (4 - α)) *
        if d = 0 then 1
        else if d = 1 then (2 : ℝ) ^ (3 - α) - 3
        else ((d + 1 : ℕ) : ℝ) ^ (3 - α) - 3 * (d : ℝ) ^ (3 - α) +
          3 * ((d - 1 : ℕ) : ℝ) ^ (3 - α) - ((d - 2 : ℕ) : ℝ) ^ (3 - α) := rfl

/-- Left uniform-grid block difference matrix $\bm{A}^L$ in Remark 2 `\eqref{coeff-b}` (which
coincides with $\bm{A}_-^L$). -/
def uniformDiffBlockL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  directDiffMatNegL G α

/-- Entry formula for `uniformDiffBlockL`. -/
@[simp] lemma uniformDiffBlockL_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) :
    uniformDiffBlockL G α i j = directDiffMatNegL G α i j := rfl

/-- Right uniform-grid block difference matrix $\bm{A}^R$ in Remark 2 `\eqref{coeff-b}` (which
coincides with $\bm{A}_+^R$). -/
def uniformDiffBlockR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  directDiffMatPosR G α

/-- Entry formula for `uniformDiffBlockR`. -/
@[simp] lemma uniformDiffBlockR_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ) (i j : Fin M) :
    uniformDiffBlockR G α i j = directDiffMatPosR G α i j := rfl

/-- Uniform-grid bidiagonal left diffusivity operator $\bm{D}^{L,n}$ in Remark 2
`\eqref{coeff-b}`: main diagonal $(0, -K_{3/2}^{L,n}, \dots, -K_{M-1/2}^{L,n}) / h^2$ and
superdiagonal $(K_{3/2}^{L,n}, \dots, K_{M-1/2}^{L,n}) / h^2$. -/
def uniformDiagDiffL (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M) (h t : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    (if _ : 0 < i.1 ∧ i.1 = j.1 then
      -P.K_L (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0) +
    (if _ : i.1 + 1 < M ∧ i.1 + 1 = j.1 then
      P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0)

/-- Entry formula for `uniformDiagDiffL`. -/
@[simp] lemma uniformDiagDiffL_apply (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (h t : ℝ) (i j : Fin M) :
    uniformDiagDiffL P G h t i j =
      (if _ : 0 < i.1 ∧ i.1 = j.1 then
        -P.K_L (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0) +
      (if _ : i.1 + 1 < M ∧ i.1 + 1 = j.1 then
        P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0) := rfl

/-- Uniform-grid bidiagonal right diffusivity operator $\bm{D}^{R,n}$ in Remark 2
`\eqref{coeff-b}`: main diagonal $(K_{3/2}^{R,n}, \dots, K_{M-1/2}^{R,n}, 0) / h^2$ and
subdiagonal $(-K_{3/2}^{R,n}, \dots, -K_{M-1/2}^{R,n}) / h^2$. -/
def uniformDiagDiffR (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M) (h t : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    (if _ : i.1 + 1 < M ∧ i.1 = j.1 then
      P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0) +
    (if _ : 0 < i.1 ∧ j.1 + 1 = i.1 then
      -P.K_R (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0)

/-- Entry formula for `uniformDiagDiffR`. -/
@[simp] lemma uniformDiagDiffR_apply (P : ContinuousSFDE1D) {M : ℕ} (G : NonuniformGrid M)
    (h t : ℝ) (i j : Fin M) :
    uniformDiagDiffR P G h t i j =
      (if _ : i.1 + 1 < M ∧ i.1 = j.1 then
        P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0) +
      (if _ : 0 < i.1 ∧ j.1 + 1 = i.1 then
        -P.K_R (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0) := rfl

private lemma sum_fin_dite_eq {M : ℕ} (Q : Prop) [Decidable Q] (k : Fin M)
    (a : Q → ℝ) (f : Fin M → ℝ) :
    (∑ x : Fin M, (if h : Q ∧ k.1 = x.1 then a h.1 else 0) * f x) =
      if h : Q then a h * f k else 0 := by
  by_cases hQ : Q
  · simp only [hQ, ↓reduceDIte]
    rw [Finset.sum_eq_single k (fun x _ hxk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · simp
    · by_cases hkx : k.1 = x.1
      · exact absurd (Fin.ext hkx.symm) hxk
      · simp only [hkx, and_false, ↓reduceDIte, zero_mul]
  · simp only [hQ, false_and, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

private lemma sum_fin_dite_add_one_eq {M : ℕ} (i : Fin M) (hi : 0 < i.1) (a : ℝ)
    (f : Fin M → ℝ) :
    (∑ x : Fin M, (if _ : 0 < i.1 ∧ x.1 + 1 = i.1 then a else 0) * f x) =
      a * f ⟨i.1 - 1, by omega⟩ := by
  set ip : Fin M := ⟨i.1 - 1, by omega⟩
  rw [Finset.sum_eq_single ip (fun x _ hxp ↦ ?_) (fun hp ↦ absurd (Finset.mem_univ ip) hp)]
  · have h1 : ip.1 + 1 = i.1 := by simp [ip]; omega
    simp [hi, h1]
  · have hne : ¬ (0 < i.1 ∧ x.1 + 1 = i.1) := fun h ↦ hxp (Fin.ext (by simp [ip]; omega))
    simp only [hne, ↓reduceDIte, zero_mul]

/-- On any uniform spatial grid (`G = NonuniformGrid.uniform a b hab M hM`, with $h = (b - a) / M$),
the dense stiffness matrix $\bm{A}^n$ factors as
$\bm{A}^n = \gamma \bm{D}^{L,n} \bm{A}^L + (1 - \gamma) \bm{D}^{R,n} \bm{A}^R$
(`Remark 2`, `\eqref{coeff-b}`). -/
theorem directStiffnessMatrix_uniform_eq (P : ContinuousSFDE1D) {a b : ℝ} (hab : a < b)
    {M : ℕ} (hM : 2 ≤ M) (t : ℝ) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    directStiffnessMatrix P G t =
      P.γ • (uniformDiagDiffL P G h t * uniformDiffBlockL G P.α) +
        (1 - P.γ) • (uniformDiagDiffR P G h t * uniformDiffBlockR G P.α) := by
  intro G h
  have hh_ne : h ≠ 0 := div_ne_zero (sub_pos.mpr hab).ne' (Nat.cast_ne_zero.mpr (by omega))
  ext i j
  simp only [directStiffnessMatrix_def, uniformDiffBlockL, uniformDiffBlockR, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul]
  have hcell : ∀ k : Fin M, G.cellSize k = h := NonuniformGrid.cellSize_uniform_eq a b hab M hM
  have hstep : ∀ k : Fin (M - 1), G.staggeredStepInterior k = h := fun k ↦ by
    rw [G.staggeredStepInterior_eq_avg, hcell, hcell]; ring
  have hL : (∑ x : Fin M, (if i = x then directStiffnessVecPosL P G t i else 0) *
        directDiffMatPosL G P.α x j) -
      (∑ x : Fin M, (if i = x then directStiffnessVecNegL P G t i else 0) *
        directDiffMatNegL G P.α x j) =
      ∑ x : Fin M, uniformDiagDiffL P G h t i x * directDiffMatNegL G P.α x j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [uniformDiagDiffL, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have hdiag : (∑ x : Fin M, (if _ : 0 < i.1 ∧ i.1 = x.1 then
          -P.K_L (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0) *
          directDiffMatNegL G P.α x j) =
        -directStiffnessVecNegL P G t i * directDiffMatNegL G P.α i j := by
      rw [sum_fin_dite_eq (0 < i.1) i (fun _ ↦ -P.K_L (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2)]
      by_cases hi0 : 0 < i.1
      · simp only [directStiffnessVecNegL_def, hi0, ↓reduceDIte, hstep, hcell]; field [hh_ne]
      · simp [directStiffnessVecNegL_def, hi0]
    have hsup : (∑ x : Fin M, (if _ : i.1 + 1 < M ∧ i.1 + 1 = x.1 then
          P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0) *
          directDiffMatNegL G P.α x j) =
        directStiffnessVecPosL P G t i * directDiffMatPosL G P.α i j := by
      by_cases hiM : i.1 + 1 < M
      · set i1 : Fin M := ⟨i.1 + 1, hiM⟩
        have h1 := sum_fin_dite_eq (i.1 + 1 < M) i1
          (fun _ ↦ P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2)
          (fun x ↦ directDiffMatNegL G P.α x j)
        have hmat : directDiffMatNegL G P.α i1 j = directDiffMatPosL G P.α i j := by
          simp [directDiffMatNegL_apply, directDiffMatPosL_apply, hiM, i1]
        rw [h1]
        simp only [hiM, ↓reduceDIte, hmat, directStiffnessVecPosL_def, hstep, hcell]
        field [hh_ne]
      · have hzero : ∀ x : Fin M,
            (if _ : i.1 + 1 < M ∧ i.1 + 1 = x.1 then
              P.K_L (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0) *
              directDiffMatNegL G P.α x j = 0 := fun x ↦ by
          have hnot : ¬ (i.1 + 1 < M ∧ i.1 + 1 = x.1) := fun h ↦ hiM h.1
          simp only [hnot, ↓reduceDIte, zero_mul]
        rw [Finset.sum_congr rfl fun x _ ↦ hzero x, Finset.sum_const_zero]
        simp [directStiffnessVecPosL_def, hiM]
    rw [hdiag, hsup]; ring
  have hR : (∑ x : Fin M, (if i = x then directStiffnessVecPosR P G t i else 0) *
        directDiffMatPosR G P.α x j) -
      (∑ x : Fin M, (if i = x then directStiffnessVecNegR P G t i else 0) *
        directDiffMatNegR G P.α x j) =
      ∑ x : Fin M, uniformDiagDiffR P G h t i x * directDiffMatPosR G P.α x j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [uniformDiagDiffR, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have hdiag : (∑ x : Fin M, (if _ : i.1 + 1 < M ∧ i.1 = x.1 then
          P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2 else 0) *
          directDiffMatPosR G P.α x j) =
        directStiffnessVecPosR P G t i * directDiffMatPosR G P.α i j := by
      rw [sum_fin_dite_eq (i.1 + 1 < M) i
        (fun _ ↦ P.K_R (G.xHalf ⟨i.1 + 1, by omega⟩) t / h ^ 2)]
      by_cases hiM : i.1 + 1 < M
      · simp only [directStiffnessVecPosR_def, hiM, ↓reduceDIte, hstep, hcell]; field [hh_ne]
      · simp [directStiffnessVecPosR_def, hiM]
    have hsub : (∑ x : Fin M, (if _ : 0 < i.1 ∧ x.1 + 1 = i.1 then
          -P.K_R (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0) *
          directDiffMatPosR G P.α x j) =
        -directStiffnessVecNegR P G t i * directDiffMatNegR G P.α i j := by
      by_cases hi0 : 0 < i.1
      · rw [sum_fin_dite_add_one_eq i hi0 (-P.K_R (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2)]
        have hip_lt : (⟨i.1 - 1, by omega⟩ : Fin M).1 + 1 < M := by simp; omega
        have hmat : directDiffMatPosR G P.α ⟨i.1 - 1, by omega⟩ j =
            directDiffMatNegR G P.α i j := by
          simp only [directDiffMatPosR_apply, directDiffMatNegR_apply, hip_lt, hi0, ↓reduceDIte]
          rw [show (⟨(⟨i.1 - 1, by omega⟩ : Fin M).1 + 1, hip_lt⟩ : Fin M) = i from
            Fin.ext (by simp; omega)]
        rw [hmat]
        simp only [directStiffnessVecNegR_def, hi0, ↓reduceDIte, hstep, hcell]; field [hh_ne]
      · have hzero : ∀ x : Fin M,
            (if _ : 0 < i.1 ∧ x.1 + 1 = i.1 then
              -P.K_R (G.xHalf ⟨i.1, by omega⟩) t / h ^ 2 else 0) *
              directDiffMatPosR G P.α x j = 0 := fun x ↦ by
          have hnot : ¬ (0 < i.1 ∧ x.1 + 1 = i.1) := fun h ↦ hi0 h.1
          simp only [hnot, ↓reduceDIte, zero_mul]
        rw [Finset.sum_congr rfl fun x _ ↦ hzero x, Finset.sum_const_zero]
        simp [directStiffnessVecNegR_def, hi0]
    rw [hdiag, hsub]; ring
  rw [hL, hR]

/-- Lower-right $(M - 2) \times (M - 2)$ principal submatrix $\bm{A}_{M-2,M-2}^L$ of
`uniformDiffBlockL`. -/
def uniformDiffBlockSubL {M : ℕ} (G : NonuniformGrid M) (α : ℝ) :
    Matrix (Fin (M - 2)) (Fin (M - 2)) ℝ :=
  Matrix.of fun r c ↦ uniformDiffBlockL G α ⟨r.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩

/-- Entry formula for `uniformDiffBlockSubL`. -/
@[simp] lemma uniformDiffBlockSubL_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ)
    (r c : Fin (M - 2)) :
    uniformDiffBlockSubL G α r c =
      uniformDiffBlockL G α ⟨r.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ := rfl

/-- Upper-left $(M - 2) \times (M - 2)$ principal submatrix $\bm{A}_{M-2,M-2}^R$ of
`uniformDiffBlockR`. -/
def uniformDiffBlockSubR {M : ℕ} (G : NonuniformGrid M) (α : ℝ) :
    Matrix (Fin (M - 2)) (Fin (M - 2)) ℝ :=
  Matrix.of fun r c ↦ uniformDiffBlockR G α ⟨r.1, by omega⟩ ⟨c.1, by omega⟩

/-- Entry formula for `uniformDiffBlockSubR`. -/
@[simp] lemma uniformDiffBlockSubR_apply {M : ℕ} (G : NonuniformGrid M) (α : ℝ)
    (r c : Fin (M - 2)) :
    uniformDiffBlockSubR G α r c =
      uniformDiffBlockR G α ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := rfl

private lemma staggeredNode_uniform_eq (a b : ℝ) (hab : a < b) (M : ℕ) (hM : 2 ≤ M) (k : Fin M) :
    (NonuniformGrid.uniform a b hab M hM).staggeredNode k =
      a + ((k.1 : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)) := by
  rw [NonuniformGrid.staggeredNode_apply, NonuniformGrid.uniform_xHalf,
    NonuniformGrid.uniform_xHalf]
  simp only [Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

private lemma omegaL_uniform_of_pos {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    {i : Fin M} {j : ℕ} (hj0 : 0 < j) (hji : j ≤ i.1) :
    omegaL (NonuniformGrid.uniform a b hab M hM) α i j =
      (((b - a) / (M : ℝ)) ^ (2 - α) / Real.Gamma (4 - α)) *
        (((i.1 - j : ℕ) : ℝ) ^ (3 - α) - ((i.1 - j + 1 : ℕ) : ℝ) ^ (3 - α)) := by
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  rw [omegaL_succ_of_le _ α i hji,
    (NonuniformGrid.uniform a b hab M hM).staggeredStepInterior_eq_avg,
    NonuniformGrid.cellSize_uniform_eq, NonuniformGrid.cellSize_uniform_eq,
    staggeredNode_uniform_eq, staggeredNode_uniform_eq, staggeredNode_uniform_eq]
  have h1 : a + ((i.1 : ℝ) + 1 / 2) * h - (a + (((k + 1 : ℕ) : ℝ) + 1 / 2) * h) =
      ((i.1 - (k + 1) : ℕ) : ℝ) * h := by
    rw [Nat.cast_sub hji]; push_cast; ring
  have h2 : a + ((i.1 : ℝ) + 1 / 2) * h - (a + ((k : ℝ) + 1 / 2) * h) =
      ((i.1 - (k + 1) + 1 : ℕ) : ℝ) * h := by
    rw [Nat.cast_add, Nat.cast_sub hji]; push_cast; ring
  rw [h1, h2, Real.mul_rpow (Nat.cast_nonneg _) hh_pos.le,
    Real.mul_rpow (Nat.cast_nonneg _) hh_pos.le]
  have hrpow : h ^ (3 - α) = h ^ (2 - α) * h := by
    rw [show (3 - α : ℝ) = (2 - α) + 1 by ring, Real.rpow_add_one hh_pos.ne']
  rw [hrpow]
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have havg : (h + h) / 2 = h := by ring
  rw [havg]
  field [hh_ne]

/-- On any uniform spatial grid (`G = NonuniformGrid.uniform a b hab M hM`), the $(M - 2) \times
(M - 2)$ block $\bm{A}_{M-2,M-2}^L$ is lower-triangular Toeplitz (`Matrix.toeplitz` from
`PaperLib.Analysis.Toeplitz.Basic`) generated by `uniformWeightQ` (`Remark 2`,
`\eqref{coeff-b}`). -/
theorem uniformDiffBlockL_submatrix_isToeplitz {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 3) :
    let G := NonuniformGrid.uniform a b hab M hM
    let h := (b - a) / (M : ℝ)
    uniformDiffBlockSubL G α =
      Matrix.toeplitz (M - 2) (fun d : ℤ ↦ if 0 ≤ d then uniformWeightQ h α d.toNat else 0) := by
  intro G h
  ext r c
  have hrpos : 0 < r.1 + 2 := by omega
  have h3α : (3 - α : ℝ) ≠ 0 := by linarith
  simp only [uniformDiffBlockSubL, uniformDiffBlockL, directDiffMatNegL_apply,
    Matrix.toeplitz_apply, Matrix.of_apply, hrpos, ↓reduceDIte]
  by_cases hrc : c.1 ≤ r.1
  · have hnn : (0 : ℤ) ≤ (r.1 : ℤ) - (c.1 : ℤ) := by omega
    have htoNat : ((r.1 : ℤ) - (c.1 : ℤ)).toNat = r.1 - c.1 := by omega
    simp only [hnn, ↓reduceIte, htoNat]
    set i : Fin M := ⟨r.1 + 2, by omega⟩
    set im : Fin M := ⟨r.1 + 1, by omega⟩
    set j : Fin M := ⟨c.1 + 2, by omega⟩
    have him_eq : (⟨r.1 + 2 - 1, by omega⟩ : Fin M) = im := Fin.ext (by simp [im])
    rw [him_eq]
    have hj_ge : 2 ≤ j.1 := by simp [j]
    have hj_le : j.1 ≤ i.1 := by simp [i, j, hrc]
    rw [qL_of_two_le G α i j hj_ge]
    rcases eq_or_lt_of_le hrc with hdiag | hsub1
    · have hcr : c = r := Fin.ext hdiag
      have him_lt : max im.1 1 < j.1 := by simp [im, j, hcr]
      rw [qL_eq_zero_of_lt G α im j him_lt, sub_zero, omegaL_of_gt G α i (by simp [i, j, hcr]),
        zero_sub, omegaL_uniform_of_pos hab hM α (by simp [j]) hj_le]
      have hij0 : i.1 - j.1 = 0 := by simp [i, j, hcr]
      rw [hij0]
      simp only [uniformWeightQ, hcr, Nat.sub_self, ↓reduceIte, Nat.cast_zero, Real.zero_rpow h3α,
        zero_add, Nat.cast_one, Real.one_rpow]
      change -(((b - a) / (M : ℝ)) ^ (2 - α) / Real.Gamma (4 - α) * (0 - 1)) =
        ((b - a) / (M : ℝ)) ^ (2 - α) / Real.Gamma (4 - α) * 1
      ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hsub1) with hsucc | hsub2
      · rw [Nat.succ_eq_add_one] at hsucc
        have hj_ge_im : 2 ≤ j.1 := by simp [j]
        have himj1 : im.1 < j.1 + 1 := by dsimp only [im, j]; omega
        have hji : j.1 ≤ i.1 := by dsimp only [i, j]; omega
        have hjim : j.1 ≤ im.1 := by dsimp only [im, j]; omega
        have hj1_le_i : j.1 + 1 ≤ i.1 := by dsimp only [i, j]; omega
        rw [qL_of_two_le G α im j hj_ge_im, omegaL_of_gt G α im himj1, zero_sub,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hj1_le_i,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hji,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hjim, sub_neg_eq_add]
        have hd1 : r.1 - c.1 = 1 := by omega
        rw [hd1]
        have h1ne0 : (1 : ℕ) ≠ 0 := by omega
        simp only [uniformWeightQ, h1ne0, ↓reduceIte]
        have hs1 : i.1 - (j.1 + 1) = 0 := by dsimp only [i, j]; omega
        have hs2 : i.1 - j.1 = 1 := by dsimp only [i, j]; omega
        have hs3 : im.1 - j.1 = 0 := by dsimp only [im, j]; omega
        rw [hs1, hs2, hs3]
        simp only [Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow h3α]
        dsimp only [h]
        ring
      · rw [Nat.succ_eq_add_one] at hsub2
        have hj1_le_i : j.1 + 1 ≤ i.1 := by simp only [i, j]; omega
        have hj_le_im : j.1 ≤ im.1 := by simp only [im, j]; omega
        have hj1_le_im : j.1 + 1 ≤ im.1 := by simp only [im, j]; omega
        rw [qL_of_two_le G α im j hj_ge,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hj1_le_i,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hj_le,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hj1_le_im,
          omegaL_uniform_of_pos hab hM α (by simp [j]) hj_le_im]
        have hd_ge : 2 ≤ r.1 - c.1 := by omega
        have hd0 : r.1 - c.1 ≠ 0 := by omega
        have hd1 : r.1 - c.1 ≠ 1 := by omega
        simp only [uniformWeightQ, hd0, hd1, ↓reduceIte]
        have hsub_i1 : i.1 - (j.1 + 1) = r.1 - c.1 - 1 := by simp only [i, j]; omega
        have hsub_i : i.1 - j.1 = r.1 - c.1 := by simp only [i, j]; omega
        have hsub_im1 : im.1 - (j.1 + 1) = r.1 - c.1 - 2 := by simp only [im, j]; omega
        have hsub_im : im.1 - j.1 = r.1 - c.1 - 1 := by simp only [im, j]; omega
        rw [hsub_i1, hsub_i, hsub_im1, hsub_im]
        have hcast1 : r.1 - c.1 - 1 + 1 = r.1 - c.1 := by omega
        have hcast2 : r.1 - c.1 - 2 + 1 = r.1 - c.1 - 1 := by omega
        rw [hcast1, hcast2]
        ring
  · have hneg : ¬ ((0 : ℤ) ≤ (r.1 : ℤ) - (c.1 : ℤ)) := by omega
    simp only [hneg, ↓reduceIte]
    have him_eq : (⟨r.1 + 2 - 1, by omega⟩ : Fin M) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by simp)
    rw [him_eq, qL_eq_zero_of_lt G α ⟨r.1 + 2, by omega⟩ ⟨c.1 + 2, by omega⟩ (by simp; omega),
      qL_eq_zero_of_lt G α ⟨r.1 + 1, by omega⟩ ⟨c.1 + 2, by omega⟩ (by simp; omega), sub_self]

private lemma omegaR_uniform_symm {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (i : Fin M) (j : ℕ) :
    omegaR (NonuniformGrid.uniform a b hab M hM) α i j =
      if j < M then
        -omegaL (NonuniformGrid.uniform a b hab M hM) α
          ⟨M - 1 - i.1, by omega⟩ (M - 1 - j)
      else 0 := by
  set G := NonuniformGrid.uniform a b hab M hM
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hcell : ∀ k : Fin M, G.cellSize k = h := NonuniformGrid.cellSize_uniform_eq a b hab M hM
  have hstep : ∀ k : Fin (M - 1), G.staggeredStepInterior k = h := fun k ↦ by
    rw [G.staggeredStepInterior_eq_avg, hcell, hcell]; ring
  split_ifs with hjM
  · by_cases hij : i.1 ≤ j
    · by_cases hj_last : j + 1 < M
      · rw [omegaR_of_lt_last G α i hij hj_last]
        have hM1j : 0 < M - 1 - j := by omega
        have hle_rev : M - 1 - j ≤ (⟨M - 1 - i.1, by omega⟩ : Fin M).1 := by simp; omega
        rw [omegaL_uniform_of_pos hab hM α hM1j hle_rev, hstep ⟨j, by omega⟩,
          staggeredNode_uniform_eq a b hab M hM ⟨j + 1, hj_last⟩,
          staggeredNode_uniform_eq a b hab M hM ⟨j, by omega⟩,
          staggeredNode_uniform_eq a b hab M hM i]
        have hsub1 : (M - 1 - i.1) - (M - 1 - j) = j - i.1 := by omega
        have hsub2 : a + (((j + 1 : ℕ) : ℝ) + 1 / 2) * h - (a + ((i.1 : ℝ) + 1 / 2) * h) =
            ((j - i.1 + 1 : ℕ) : ℝ) * h := by
          push_cast; rw [Nat.cast_sub hij]; ring
        have hsub3 : a + ((j : ℝ) + 1 / 2) * h - (a + ((i.1 : ℝ) + 1 / 2) * h) =
            ((j - i.1 : ℕ) : ℝ) * h := by
          rw [Nat.cast_sub hij]; ring
        rw [hsub1, hsub2, hsub3, Real.mul_rpow (Nat.cast_nonneg _) hh_pos.le,
          Real.mul_rpow (Nat.cast_nonneg _) hh_pos.le]
        have hrpow : h ^ (3 - α) = h ^ (2 - α) * h := by
          rw [show (3 - α : ℝ) = (2 - α) + 1 by ring, Real.rpow_add_one hh_pos.ne']
        rw [hrpow]; field [hh_pos.ne']
      · obtain rfl : j = M - 1 := by omega
        rw [omegaR_last G α i, Nat.sub_self, omegaL_zero, G.staggeredStepRight_eq_half,
          G.staggeredStepLeft_eq_half, hcell, hcell]
        have hb_eq : G.b = a + (M : ℝ) * h := by
          change b = a + (M : ℝ) * ((b - a) / (M : ℝ))
          field [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
        have ha_eq : G.a = a := rfl
        rw [hb_eq, ha_eq, staggeredNode_uniform_eq a b hab M hM ⟨M - 1, by omega⟩,
          staggeredNode_uniform_eq a b hab M hM i,
          staggeredNode_uniform_eq a b hab M hM ⟨M - 1 - i.1, by omega⟩,
          staggeredNode_uniform_eq a b hab M hM ⟨0, by omega⟩]
        have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        have hMi_cast : ((M - 1 - i.1 : ℕ) : ℝ) = (M : ℝ) - 1 - (i.1 : ℝ) := by
          rw [Nat.cast_sub (by omega : i.1 ≤ M - 1), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        rw [hM1_cast, hMi_cast]
        have e1 : a + (M : ℝ) * h - (a + ((i.1 : ℝ) + 1 / 2) * h) =
            a + ((M : ℝ) - 1 - (i.1 : ℝ) + 1 / 2) * h - a := by ring
        have e2 : a + ((M : ℝ) - 1 + 1 / 2) * h - (a + ((i.1 : ℝ) + 1 / 2) * h) =
            a + ((M : ℝ) - 1 - (i.1 : ℝ) + 1 / 2) * h -
              (a + (((0 : ℕ) : ℝ) + 1 / 2) * h) := by ring
        rw [e1, e2]
        field [hh_pos.ne']
    · rw [omegaR_of_lt G α i (by omega), omegaL_of_gt G α ⟨M - 1 - i.1, by omega⟩ (by simp; omega),
        neg_zero]
  · have h1 : ¬ (i.1 ≤ j ∧ j + 1 < M) := by omega
    have h2 : j + 1 ≠ M := by omega
    simp [omegaR_def, h1, h2]

/-- Reflection symmetry between right- and left-sided direct quadrature weights on a uniform grid:
$q^R_{i,j} = q^L_{M-1-i, M-1-j}$ (0-indexed). -/
lemma qR_uniform_symm {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 2 ≤ M) (α : ℝ)
    (i j : Fin M) :
    qR (NonuniformGrid.uniform a b hab M hM) α i j =
      qL (NonuniformGrid.uniform a b hab M hM) α
        ⟨M - 1 - i.1, by omega⟩ ⟨M - 1 - j.1, by omega⟩ := by
  set G := NonuniformGrid.uniform a b hab M hM
  set h : ℝ := (b - a) / (M : ℝ)
  have hcell : ∀ k : Fin M, G.cellSize k = h := NonuniformGrid.cellSize_uniform_eq a b hab M hM
  have hb_sub : G.b - G.staggeredNode i =
      G.staggeredNode ⟨M - 1 - i.1, by omega⟩ - G.a := by
    have hb_eq : G.b = a + (M : ℝ) * h := by
      change b = a + (M : ℝ) * ((b - a) / (M : ℝ))
      field [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]
    have ha_eq : G.a = a := rfl
    rw [hb_eq, ha_eq, staggeredNode_uniform_eq a b hab M hM i,
      staggeredNode_uniform_eq a b hab M hM ⟨M - 1 - i.1, by omega⟩,
      Nat.cast_sub (by omega : i.1 ≤ M - 1), Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    change a + (M : ℝ) * ((b - a) / (M : ℝ)) -
        (a + ((i.1 : ℝ) + 1 / 2) * ((b - a) / (M : ℝ))) =
      a + ((M : ℝ) - 1 - (i.1 : ℝ) + 1 / 2) * ((b - a) / (M : ℝ)) - a
    ring
  by_cases hjL : j.1 + 1 = M
  · have hj_eq : j = ⟨M - 1, by omega⟩ := Fin.ext (show j.1 = M - 1 by omega)
    have hj_rev : (⟨M - 1 - j.1, by omega⟩ : Fin M) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    rw [hj_rev, qL_zero G α ⟨M - 1 - i.1, by omega⟩]
    conv_lhs => rw [hj_eq]
    rw [qR_last G α i, omegaR_uniform_symm hab hM α i (M - 2),
      omegaR_uniform_symm hab hM α i (M - 1)]
    simp only [show M - 2 < M by omega, show M - 1 < M by omega, ↓reduceIte,
      show M - 1 - (M - 2) = 1 by omega, show M - 1 - (M - 1) = 0 by omega, hb_sub, hcell]
    ring
  · by_cases hjP : j.1 + 2 = M
    · have hj_eq : j = ⟨M - 2, by omega⟩ := Fin.ext (show j.1 = M - 2 by omega)
      have hj_rev : (⟨M - 1 - j.1, by omega⟩ : Fin M) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hj_rev, qL_one G α ⟨M - 1 - i.1, by omega⟩]
      conv_lhs => rw [hj_eq]
      rw [qR_penult G α i, omegaR_uniform_symm hab hM α i (M - 2),
        omegaR_uniform_symm hab hM α i (M - 1)]
      simp only [show M - 2 < M by omega, show M - 1 < M by omega, ↓reduceIte,
        show M - 1 - (M - 2) = 1 by omega, show M - 1 - (M - 1) = 0 by omega, hb_sub, hcell]
      by_cases hM2 : M - 2 = 0
      · have hM_eq : M = 2 := by omega
        simp only [hM2, ↓reduceIte]
        rw [omegaL_of_gt G α ⟨M - 1 - i.1, by omega⟩
          (show (⟨M - 1 - i.1, by omega⟩ : Fin M).1 < 2 by simp; omega)]
        ring
      · simp only [hM2, ↓reduceIte]
        rw [omegaR_uniform_symm hab hM α i (M - 3)]
        simp only [show M - 3 < M by omega, ↓reduceIte, show M - 1 - (M - 3) = 2 by omega]
        ring
    · have hj_lt : j.1 + 2 < M := by omega
      have hrev_ge : 2 ≤ (⟨M - 1 - j.1, by omega⟩ : Fin M).1 := by simp; omega
      rw [qR_of_lt_penult G α i j hj_lt, qL_of_two_le G α _ _ hrev_ge,
        omegaR_uniform_symm hab hM α i j.1]
      simp only [j.isLt, ↓reduceIte]
      have hs1 : M - 1 - j.1 + 1 = M - j.1 := by omega
      rw [hs1]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, Nat.sub_zero]
        rw [omegaL_of_gt G α ⟨M - 1 - i.1, by omega⟩
          (show (⟨M - 1 - i.1, by omega⟩ : Fin M).1 < M by simp; omega)]
        ring
      · simp only [hj0, ↓reduceIte]
        rw [omegaR_uniform_symm hab hM α i (j.1 - 1)]
        simp only [show j.1 - 1 < M by omega, ↓reduceIte, show M - 1 - (j.1 - 1) = M - j.1 by omega]
        ring

/-- On any uniform spatial grid (`G = NonuniformGrid.uniform a b hab M hM`), the $(M - 2) \times
(M - 2)$ block $\bm{A}_{M-2,M-2}^R$ satisfies
$\bm{A}_{M-2,M-2}^R = -\bigl(\bm{A}_{M-2,M-2}^L\bigr)^\top$
(correcting Remark 2 `\eqref{coeff-b}`, which omits the minus sign). -/
theorem uniformDiffBlockR_submatrix_eq_neg_transpose {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα : α < 3) :
    let G := NonuniformGrid.uniform a b hab M hM
    uniformDiffBlockSubR G α = -(uniformDiffBlockSubL G α)ᵀ := by
  intro G
  have hT := uniformDiffBlockL_submatrix_isToeplitz hab hM hα
  ext r c
  have hr := r.isLt
  have hc := c.isLt
  have hrM : r.1 + 1 < M := by omega
  simp only [uniformDiffBlockSubR, uniformDiffBlockR, directDiffMatPosR_apply, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.of_apply, hrM, ↓reduceDIte]
  rw [qR_uniform_symm hab hM α ⟨r.1 + 1, by omega⟩ ⟨c.1, by omega⟩,
    qR_uniform_symm hab hM α ⟨r.1, by omega⟩ ⟨c.1, by omega⟩]
  have h1 : (⟨M - 1 - (r.1 + 1), by omega⟩ : Fin M) = ⟨M - 3 - r.1 + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h2 : (⟨M - 1 - r.1, by omega⟩ : Fin M) = ⟨M - 3 - r.1 + 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h3 : (⟨M - 1 - c.1, by omega⟩ : Fin M) = ⟨M - 3 - c.1 + 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [h1, h2, h3]
  have hL_rc : uniformDiffBlockSubL G α ⟨M - 3 - r.1, by omega⟩ ⟨M - 3 - c.1, by omega⟩ =
      uniformDiffBlockSubL G α c r := by
    rw [hT, Matrix.toeplitz_apply, Matrix.toeplitz_apply]
    have hind : (((⟨M - 3 - r.1, by omega⟩ : Fin (M - 2)) : ℤ) -
          ((⟨M - 3 - c.1, by omega⟩ : Fin (M - 2)) : ℤ)) =
        ((c : ℤ) - (r : ℤ)) := by
      change ((M - 3 - r.1 : ℕ) : ℤ) - ((M - 3 - c.1 : ℕ) : ℤ) = (c.1 : ℤ) - (r.1 : ℤ)
      omega
    rw [hind]
  rw [← hL_rc]
  have hrpos : 0 < M - 3 - r.1 + 2 := by omega
  simp only [uniformDiffBlockSubL, uniformDiffBlockL, directDiffMatNegL_apply, Matrix.of_apply,
    hrpos, ↓reduceDIte]
  have hsub_eq : (⟨M - 3 - r.1 + 2 - 1, by omega⟩ : Fin M) =
      ⟨M - 3 - r.1 + 1, by omega⟩ := Fin.ext (by simp)
  rw [hsub_eq]
  have ha1 : (⟨M - 3 - r.1 + 1, by omega⟩ : Fin M) = ⟨1 + (M - 3 - r.1), by omega⟩ :=
    Fin.ext (by simp; omega)
  have ha2 : (⟨M - 3 - r.1 + 2, by omega⟩ : Fin M) = ⟨2 + (M - 3 - r.1), by omega⟩ :=
    Fin.ext (by simp; omega)
  have ha3 : (⟨M - 3 - c.1 + 2, by omega⟩ : Fin M) = ⟨2 + (M - 3 - c.1), by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [ha1, ha2, ha3]
  ring

/-- The upper-right $2 \times (M - 2)$ block of $\bm{A}^L$ (`uniformDiffBlockL`) vanishes
identically (`Remark 2`, `\eqref{coeff-b}`). -/
theorem uniformDiffBlockL_upperRight_eq_zero {M : ℕ} (G : NonuniformGrid M) (α : ℝ)
    {r c : Fin M} (hr : r.1 < 2) (hc : 2 ≤ c.1) :
    uniformDiffBlockL G α r c = 0 := by
  rw [uniformDiffBlockL, directDiffMatNegL_apply]
  split_ifs with hrpos
  · have hr1 : r.1 = 1 := by omega
    rw [qL_eq_zero_of_lt G α r c (by omega),
      qL_eq_zero_of_lt G α ⟨r.1 - 1, by omega⟩ c (by simp; omega), sub_self]
  · rfl

/-- The lower-left $2 \times (M - 2)$ block of $\bm{A}^R$ (`uniformDiffBlockR`) vanishes
identically (`Remark 2`, `\eqref{coeff-b}`). -/
theorem uniformDiffBlockR_lowerLeft_eq_zero {M : ℕ} (G : NonuniformGrid M) (α : ℝ)
    {r c : Fin M} (hr : M - 2 ≤ r.1) (hc : c.1 < M - 2) :
    uniformDiffBlockR G α r c = 0 := by
  rw [uniformDiffBlockR, directDiffMatPosR_apply]
  split_ifs with hrM
  · rw [qR_eq_zero_of_lt G α ⟨r.1 + 1, hrM⟩ c (by simp; omega),
      qR_eq_zero_of_lt G α r c (by omega), sub_self]
  · rfl

end Papers.arxiv_2312_10577
