module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2310_04968.CharSpectrum

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Iliev Parameter Constraints, Orthogonal Completion, and Dual Parameters

Lean 4 formalization of Iliev's orthogonality constraints `\eqref{ocond1}`–`\eqref{ocond2}` and
`(I.2.3a)`–`(I.2.3b)`, dual probability parameters $\bar{c}_j$ (`\label{cbardef}`,
`\eqref{barcdef}`), the $(n + 1) \times (n + 1)$ orthogonal matrix completion realizing
$\sum_j \bar{c}_j = \sum_i c_i < 1$, transpose duality `IsIlievParam (mvMeixnerDualParam c u) uᵀ`,
involution `mvMeixnerDualParam (mvMeixnerDualParam c u) uᵀ = c`, and invertibility of `ilievB u` and
`u` from Section 4 (`\label{sec:frame}`, `main.tex` lines 238–272) of Ryu Sasaki,
*Multivariate Meixner polynomials as Birth and Death polynomials* (`arXiv:2310.04968v1`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.IsIlievParam`, `Papers.arxiv_2310_04968.isIlievParam_def`,
  `Papers.arxiv_2310_04968.isIlievParam_iff`, `Papers.arxiv_2310_04968.ilievB`,
  `Papers.arxiv_2310_04968.ilievB_def`, `Papers.arxiv_2310_04968.ilievB_apply`,
  `Papers.arxiv_2310_04968.isIlievParam_iff_ilievB`,
  `Papers.arxiv_2310_04968.isIlievParam_canonicalMeixnerParam`: Iliev's orthogonality
  constraints `\eqref{ocond1}`–`\eqref{ocond2}` and `(I.2.3a)`–`(I.2.3b)`.
* `Papers.arxiv_2310_04968.mvMeixnerDualParam`,
  `Papers.arxiv_2310_04968.mvMeixnerDualParam_def`,
  `Papers.arxiv_2310_04968.iliev_denom_eq_sum_ilievB_sq`,
  `Papers.arxiv_2310_04968.mvMeixnerDualParam_pos`,
  `Papers.arxiv_2310_04968.one_sub_sum_add_sum_mul_sq_eq_div_mvMeixnerDualParam`: dual probability
  parameters $\bar{c}_j$.
* `Papers.arxiv_2310_04968.ilievOrthoMatrix`, `Papers.arxiv_2310_04968.ilievOrthoMatrix_def`,
  `Papers.arxiv_2310_04968.ilievOrthoMatrix_transpose_mul_self`,
  `Papers.arxiv_2310_04968.ilievOrthoMatrix_mul_transpose`,
  `Papers.arxiv_2310_04968.ilievOrthoMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2310_04968.sum_mvMeixnerDualParam`,
  `Papers.arxiv_2310_04968.sum_mvMeixnerDualParam_lt_one`,
  `Papers.arxiv_2310_04968.isIlievParam_transpose`,
  `Papers.arxiv_2310_04968.sum_mul_mvMeixnerDualParam_sq`,
  `Papers.arxiv_2310_04968.mvMeixnerDualParam_transpose`,
  `Papers.arxiv_2310_04968.isUnit_det_ilievB`,
  `Papers.arxiv_2310_04968.isUnit_det_of_isIlievParam`: $(n + 1) \times (n + 1)$ orthogonal
  completion, dual parameter conservation, transpose duality, and matrix invertibility.

## Source correspondence

* `\eqref{ocond1}`, `\eqref{ocond2}`, `\eqref{budef}`, `(I.2.3a)`, `(I.2.3b)`,
  `\eqref{barcdef}`: `IsIlievParam`, `ilievB`, `isIlievParam_iff_ilievB`,
  `isIlievParam_canonicalMeixnerParam`, `mvMeixnerDualParam`, `ilievOrthoMatrix`,
  `sum_mvMeixnerDualParam`, `isIlievParam_transpose`, `mvMeixnerDualParam_transpose`,
  `isUnit_det_ilievB`, `isUnit_det_of_isIlievParam`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_04968

open Matrix

section IlievParams

variable {n : ℕ}

/-- Iliev's $n(n + 1)/2$ orthogonality constraints `\eqref{ocond1}`–`\eqref{ocond2}` on an
$n \times n$ matrix `u : Matrix (Fin n) (Fin n) ℝ` relative to `c : Fin n → ℝ`:
$\sum_i c_i u_{ij} = |c| - 1$ for all $j$, and $\sum_i c_i u_{ij} u_{ik} = |c| - 1$ for $j \ne k$.
-/
def IsIlievParam (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ j : Fin n, ∑ i : Fin n, c i * u i j = (∑ i : Fin n, c i) - 1) ∧
    (∀ j k : Fin n, j ≠ k → ∑ i : Fin n, c i * u i j * u i k = (∑ i : Fin n, c i) - 1)

/-- Defining formula for `IsIlievParam`. -/
theorem isIlievParam_def (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) :
    IsIlievParam c u =
      ((∀ j : Fin n, ∑ i : Fin n, c i * u i j = (∑ i : Fin n, c i) - 1) ∧
        (∀ j k : Fin n, j ≠ k → ∑ i : Fin n, c i * u i j * u i k = (∑ i : Fin n, c i) - 1)) :=
  rfl

@[simp, grind =]
theorem isIlievParam_iff (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) :
    IsIlievParam c u ↔
      (∀ j : Fin n, ∑ i : Fin n, c i * u i j = (∑ i : Fin n, c i) - 1) ∧
        (∀ j k : Fin n, j ≠ k → ∑ i : Fin n, c i * u i j * u i k = (∑ i : Fin n, c i) - 1) :=
  Iff.rfl

/-- Iliev's transformed parameters $b_{ij} = 1 - u_{ij}$ (`\eqref{budef}`). -/
def ilievB (u : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 1 - u i j

/-- Defining formula for `ilievB`. -/
theorem ilievB_def (u : Matrix (Fin n) (Fin n) ℝ) :
    ilievB u = Matrix.of fun i j ↦ 1 - u i j :=
  rfl

@[simp, grind =]
theorem ilievB_apply (u : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ilievB u i j = 1 - u i j :=
  rfl

/-- Equivalence between `IsIlievParam c u` (`\eqref{ocond1}`–`\eqref{ocond2}`) and Iliev's
equations `(I.2.3a)`–`(I.2.3b)` for `ilievB u`:
$\sum_i c_i b_{ij} = 1$ for all $j$, and $\sum_i c_i b_{ij} b_{ik} = 1$ for $j \ne k$. -/
theorem isIlievParam_iff_ilievB (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) :
    IsIlievParam c u ↔
      (∀ j : Fin n, ∑ i : Fin n, c i * ilievB u i j = 1) ∧
        (∀ j k : Fin n, j ≠ k → ∑ i : Fin n, c i * ilievB u i j * ilievB u i k = 1) := by
  have h1 : ∀ j : Fin n,
      (∑ i : Fin n, c i * ilievB u i j) = (∑ i : Fin n, c i) - ∑ i : Fin n, c i * u i j := by
    intro j
    have hpt : ∀ i : Fin n, c i * ilievB u i j = c i - c i * u i j := fun i ↦ by
      rw [ilievB_apply]; ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  have h2 : ∀ j k : Fin n,
      (∑ i : Fin n, c i * ilievB u i j * ilievB u i k) =
        (∑ i : Fin n, c i) - (∑ i : Fin n, c i * u i j) - (∑ i : Fin n, c i * u i k) +
          ∑ i : Fin n, c i * u i j * u i k := by
    intro j k
    have hpt : ∀ i : Fin n, c i * ilievB u i j * ilievB u i k =
        c i - c i * u i j - c i * u i k + c i * u i j * u i k := fun i ↦ by
      rw [ilievB_apply, ilievB_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  constructor
  · rintro ⟨hu1, hu2⟩
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [h1 j, hu1 j]; ring
    · rw [h2 j k, hu1 j, hu1 k, hu2 j k hjk]; ring
  · rintro ⟨hb1, hb2⟩
    have hu1 : ∀ j : Fin n, ∑ i : Fin n, c i * u i j = (∑ i : Fin n, c i) - 1 := fun j ↦ by
      have h := hb1 j; rw [h1 j] at h; linarith
    refine ⟨hu1, fun j k hjk ↦ ?_⟩
    have h := hb2 j k hjk
    rw [h2 j k, hu1 j, hu1 k] at h
    linarith

/-- Dual probability parameters $\bar{c}_j$ (`\eqref{barcdef}`):
$\bar{c}_j = \frac{1 - |c|}{1 - |c| + \sum_i c_i u_{ij}^2}$. -/
noncomputable def mvMeixnerDualParam (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : ℝ :=
  (1 - ∑ i : Fin n, c i) / (1 - ∑ i : Fin n, c i + ∑ i : Fin n, c i * u i j ^ 2)

/-- Defining formula for `mvMeixnerDualParam`. -/
theorem mvMeixnerDualParam_def (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    mvMeixnerDualParam c u j =
      (1 - ∑ i : Fin n, c i) / (1 - ∑ i : Fin n, c i + ∑ i : Fin n, c i * u i j ^ 2) :=
  rfl

/-- Equivalent `ilievB` denominator identity:
$1 - |c| + \sum_i c_i u_{ij}^2 = \sum_i c_i b_{ij}^2 - 1$ whenever $\sum_i c_i b_{ij} = 1$. -/
theorem iliev_denom_eq_sum_ilievB_sq {c : Fin n → ℝ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hb1 : ∀ j : Fin n, ∑ i : Fin n, c i * ilievB u i j = 1) (j : Fin n) :
    1 - (∑ i : Fin n, c i) + ∑ i : Fin n, c i * u i j ^ 2 =
      (∑ i : Fin n, c i * ilievB u i j ^ 2) - 1 := by
  have hpt : ∀ i : Fin n, c i * ilievB u i j ^ 2 =
      c i - 2 * (c i * u i j) + c i * u i j ^ 2 := fun i ↦ by
    rw [ilievB_apply]; ring
  have h1 : ∑ i : Fin n, c i * u i j = (∑ i : Fin n, c i) - 1 := by
    have hpt1 : ∀ i : Fin n, c i * ilievB u i j = c i - c i * u i j := fun i ↦ by
      rw [ilievB_apply]; ring
    have hsum1 := hb1 j
    simp_rw [hpt1, Finset.sum_sub_distrib] at hsum1
    linarith
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  ring

/-- Canonical Iliev parameter satisfaction for `canonicalMeixnerParam c`: when `0 < c i`,
`∑ i, c i < 1`, and `c` is injective, `canonicalMeixnerParam c` satisfies `IsIlievParam c`. -/
theorem isIlievParam_canonicalMeixnerParam {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) :
    IsIlievParam c (canonicalMeixnerParam c) :=
  ⟨fun j ↦ sum_mul_canonicalMeixnerParam_eq hc_pos hc_sum hc_inj j,
   fun _ _ hjk ↦ sum_mul_canonicalMeixnerParam_mul_eq hc_pos hc_sum hc_inj hjk⟩

/-- Strict positivity of every dual parameter `mvMeixnerDualParam c u j` when `0 < c i` and
`∑ i, c i < 1`. -/
theorem mvMeixnerDualParam_pos {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    0 < mvMeixnerDualParam c u j := by
  rw [mvMeixnerDualParam_def]
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hsum_nn : 0 ≤ ∑ i : Fin n, c i * u i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le (sq_nonneg _)
  exact div_pos hp₀ (by linarith)

/-- Defining reciprocal relation `\eqref{barcdef}` when `0 < c i` and `∑ i, c i < 1`:
$1 - |c| + \sum_i c_i u_{ij}^2 = (1 - |c|) / \bar{c}_j$. -/
theorem one_sub_sum_add_sum_mul_sq_eq_div_mvMeixnerDualParam {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    1 - (∑ i : Fin n, c i) + ∑ i : Fin n, c i * u i j ^ 2 =
      (1 - ∑ i : Fin n, c i) / mvMeixnerDualParam c u j := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hsum_nn : 0 ≤ ∑ i : Fin n, c i * u i j ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc_pos i).le (sq_nonneg _)
  have hden : 1 - ∑ i : Fin n, c i + ∑ i : Fin n, c i * u i j ^ 2 ≠ 0 := by linarith
  rw [mvMeixnerDualParam_def, div_div_cancel₀ hp₀.ne']

/-- The $(n + 1) \times (n + 1)$ orthogonal matrix $O$ (parametrized over `Fin n ⊕ Unit`)
whose columns are orthonormal under Iliev's constraints `IsIlievParam c u`, realizing the
$(n + 1)$-dimensional Euclidean embedding of the parameters `c` and `mvMeixnerDualParam c u`. -/
noncomputable def ilievOrthoMatrix (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.of fun r s ↦
    match r, s with
    | Sum.inl i, Sum.inl j =>
      Real.sqrt (c i) * Real.sqrt (mvMeixnerDualParam c u j) *
        (-u i j / Real.sqrt (1 - ∑ l : Fin n, c l))
    | Sum.inl i, Sum.inr () =>
      Real.sqrt (c i)
    | Sum.inr (), Sum.inl j =>
      -Real.sqrt (mvMeixnerDualParam c u j)
    | Sum.inr (), Sum.inr () =>
      Real.sqrt (1 - ∑ l : Fin n, c l)

/-- Defining formula for `ilievOrthoMatrix`. -/
theorem ilievOrthoMatrix_def (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) :
    ilievOrthoMatrix c u =
      Matrix.of fun r s ↦
        match r, s with
        | Sum.inl i, Sum.inl j =>
          Real.sqrt (c i) * Real.sqrt (mvMeixnerDualParam c u j) *
            (-u i j / Real.sqrt (1 - ∑ l : Fin n, c l))
        | Sum.inl i, Sum.inr () => Real.sqrt (c i)
        | Sum.inr (), Sum.inl j => -Real.sqrt (mvMeixnerDualParam c u j)
        | Sum.inr (), Sum.inr () => Real.sqrt (1 - ∑ l : Fin n, c l) :=
  rfl

/-- Under `IsIlievParam c u`, `0 < c i`, and `∑ i, c i < 1`, the $(n + 1) \times (n + 1)$
matrix `ilievOrthoMatrix c u` has orthonormal columns: $O^T O = 1$. -/
theorem ilievOrthoMatrix_transpose_mul_self {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    (ilievOrthoMatrix c u)ᵀ * ilievOrthoMatrix c u = 1 := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hsq_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 = 1 - ∑ l : Fin n, c l :=
    Real.sq_sqrt hp₀.le
  have hne_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
  ext s₁ s₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hsum_unit : ∀ f : Unit → ℝ, ∑ a : Unit, f a = f () := fun f ↦ Fintype.sum_unique f
  simp only [hsum_unit]
  rcases s₁ with j | ⟨⟩ <;> rcases s₂ with k | ⟨⟩
  · have hcbar_j : 0 < mvMeixnerDualParam c u j := mvMeixnerDualParam_pos hc_pos hc_sum u j
    have hcbar_k : 0 < mvMeixnerDualParam c u k := mvMeixnerDualParam_pos hc_pos hc_sum u k
    have hsum_top : (∑ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl i) *
        ilievOrthoMatrix c u (Sum.inl i) (Sum.inl k)) =
        Real.sqrt (mvMeixnerDualParam c u j) * Real.sqrt (mvMeixnerDualParam c u k) *
          ((∑ i : Fin n, c i * u i j * u i k) / (1 - ∑ l : Fin n, c l)) := by
      have hpt : ∀ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl i) *
          ilievOrthoMatrix c u (Sum.inl i) (Sum.inl k) =
          Real.sqrt (mvMeixnerDualParam c u j) * Real.sqrt (mvMeixnerDualParam c u k) *
            ((c i * u i j * u i k) / (1 - ∑ l : Fin n, c l)) := fun i ↦ by
        simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
        have hsq_ci : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt (hc_pos i).le
        field_simp [hne_p₀]
        calc Real.sqrt (c i) ^ 2 * u i j * (1 - ∑ l : Fin n, c l) * u i k
            = c i * u i j * (1 - ∑ l : Fin n, c l) * u i k := by rw [hsq_ci]
          _ = c i * u i j * Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 * u i k := by rw [hsq_p₀]
          _ = u i j * Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 * u i k * c i := by ring
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hsum_top]
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply, Sum.inl.injEq]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hdenom := one_sub_sum_add_sum_mul_sq_eq_div_mvMeixnerDualParam hc_pos hc_sum u j
      have hsq_cj : Real.sqrt (mvMeixnerDualParam c u j) ^ 2 = mvMeixnerDualParam c u j :=
        Real.sq_sqrt hcbar_j.le
      have h1 : Real.sqrt (mvMeixnerDualParam c u j) * Real.sqrt (mvMeixnerDualParam c u j) =
          mvMeixnerDualParam c u j := by linear_combination hsq_cj
      have hnum : (∑ i : Fin n, c i * u i j * u i j) / (1 - ∑ l : Fin n, c l) + 1 =
          (1 - ∑ l : Fin n, c l + ∑ i : Fin n, c i * u i j ^ 2) /
            (1 - ∑ l : Fin n, c l) := by
        have hsq_sum : (∑ i : Fin n, c i * u i j * u i j) =
            ∑ i : Fin n, c i * u i j ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsq_sum, div_add_one hp₀.ne']
        ring
      have hmul : mvMeixnerDualParam c u j *
          ((1 - ∑ l : Fin n, c l + ∑ i : Fin n, c i * u i j ^ 2) /
            (1 - ∑ l : Fin n, c l)) = 1 := by
        rw [hdenom]
        field_simp [hcbar_j.ne', hp₀.ne']
      calc Real.sqrt (mvMeixnerDualParam c u j) * Real.sqrt (mvMeixnerDualParam c u j) *
              ((∑ i : Fin n, c i * u i j * u i j) / (1 - ∑ l : Fin n, c l)) +
            (-Real.sqrt (mvMeixnerDualParam c u j)) * (-Real.sqrt (mvMeixnerDualParam c u j))
          = mvMeixnerDualParam c u j *
              ((∑ i : Fin n, c i * u i j * u i j) / (1 - ∑ l : Fin n, c l) + 1) := by
            rw [neg_mul_neg, h1]; ring
        _ = 1 := by rw [hnum, hmul]
    · simp only [hjk, ↓reduceIte]
      rw [hu.2 j k hjk, show (∑ i : Fin n, c i) - 1 = -(1 - ∑ i : Fin n, c i) by ring, neg_div,
        div_self hp₀.ne']
      have heq : Real.sqrt (mvMeixnerDualParam c u j) * Real.sqrt (mvMeixnerDualParam c u k) *
            (-1) +
          (-Real.sqrt (mvMeixnerDualParam c u j)) *
            (-Real.sqrt (mvMeixnerDualParam c u k)) = 0 := by
        ring
      exact heq
  · have hsum_top : (∑ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl i) *
        ilievOrthoMatrix c u (Sum.inl i) (Sum.inr ())) =
        Real.sqrt (mvMeixnerDualParam c u j) *
          ((-(∑ i : Fin n, c i * u i j)) / Real.sqrt (1 - ∑ l : Fin n, c l)) := by
      have hpt : ∀ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl i) *
          ilievOrthoMatrix c u (Sum.inl i) (Sum.inr ()) =
          Real.sqrt (mvMeixnerDualParam c u j) *
            ((-(c i * u i j)) / Real.sqrt (1 - ∑ l : Fin n, c l)) := fun i ↦ by
        simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
        have hsq_ci : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt (hc_pos i).le
        field_simp [hne_p₀]
        linear_combination (-(Real.sqrt (mvMeixnerDualParam c u j) * u i j)) * hsq_ci
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsum_top, hu.1 j]
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply, reduceCtorEq,
      ↓reduceIte]
    have hnum : -((∑ i : Fin n, c i) - 1) = 1 - ∑ l : Fin n, c l := by ring
    rw [hnum]
    field_simp [hne_p₀]
    linear_combination (-Real.sqrt (mvMeixnerDualParam c u j)) * hsq_p₀
  · have hsum_top : (∑ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inl i) *
        ilievOrthoMatrix c u (Sum.inl i) (Sum.inl k)) =
        Real.sqrt (mvMeixnerDualParam c u k) *
          ((-(∑ i : Fin n, c i * u i k)) / Real.sqrt (1 - ∑ l : Fin n, c l)) := by
      have hpt : ∀ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inl i) *
          ilievOrthoMatrix c u (Sum.inl i) (Sum.inl k) =
          Real.sqrt (mvMeixnerDualParam c u k) *
            ((-(c i * u i k)) / Real.sqrt (1 - ∑ l : Fin n, c l)) := fun i ↦ by
        simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
        have hsq_ci : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt (hc_pos i).le
        field_simp [hne_p₀]
        linear_combination (-(Real.sqrt (mvMeixnerDualParam c u k) * u i k)) * hsq_ci
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hsum_top, hu.1 k]
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply, reduceCtorEq,
      ↓reduceIte]
    have hnum : -((∑ i : Fin n, c i) - 1) = 1 - ∑ l : Fin n, c l := by ring
    rw [hnum]
    field_simp [hne_p₀]
    linear_combination (-Real.sqrt (mvMeixnerDualParam c u k)) * hsq_p₀
  · have htop : (∑ i : Fin n, (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inl i) *
        ilievOrthoMatrix c u (Sum.inl i) (Sum.inr ())) = ∑ i : Fin n, c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
      have hsq_ci : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt (hc_pos i).le
      linear_combination hsq_ci
    rw [htop]
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply, ↓reduceIte]
    linear_combination hsq_p₀

/-- Under `IsIlievParam c u`, `0 < c i`, and `∑ i, c i < 1`, the $(n + 1) \times (n + 1)$
matrix `ilievOrthoMatrix c u` has orthonormal rows: $O O^T = 1$. -/
theorem ilievOrthoMatrix_mul_transpose {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    ilievOrthoMatrix c u * (ilievOrthoMatrix c u)ᵀ = 1 :=
  mul_eq_one_comm.mp (ilievOrthoMatrix_transpose_mul_self hc_pos hc_sum hu)

/-- Membership in `Matrix.orthogonalGroup (Fin n ⊕ Unit) ℝ` for `ilievOrthoMatrix c u`. -/
theorem ilievOrthoMatrix_mem_orthogonalGroup {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    ilievOrthoMatrix c u ∈ Matrix.orthogonalGroup (Fin n ⊕ Unit) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact ilievOrthoMatrix_mul_transpose hc_pos hc_sum hu

/-- Conservation of total parameter weight under Iliev duality:
$\sum_j \bar{c}_j = \sum_i c_i$. -/
theorem sum_mvMeixnerDualParam {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    ∑ j : Fin n, mvMeixnerDualParam c u j = ∑ i : Fin n, c i := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hmul := congr_arg (fun M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ ↦
    M (Sum.inr ()) (Sum.inr ())) (ilievOrthoMatrix_mul_transpose hc_pos hc_sum hu)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ _),
    Matrix.one_apply_eq] at hmul
  have hleft : ∑ j : Fin n,
      ilievOrthoMatrix c u (Sum.inr ()) (Sum.inl j) *
        (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inr ()) =
      ∑ j : Fin n, mvMeixnerDualParam c u j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply, neg_mul_neg]
    exact Real.mul_self_sqrt (mvMeixnerDualParam_pos hc_pos hc_sum u j).le
  have hright : ilievOrthoMatrix c u (Sum.inr ()) (Sum.inr ()) *
      (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inr ()) = 1 - ∑ l : Fin n, c l := by
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
    exact Real.mul_self_sqrt hp₀.le
  rw [hleft, hright] at hmul
  linarith

/-- Strict total bound $\sum_j \bar{c}_j < 1$ under `IsIlievParam c u`, `0 < c i`, and
$\sum_i c_i < 1$. -/
theorem sum_mvMeixnerDualParam_lt_one {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    ∑ j : Fin n, mvMeixnerDualParam c u j < 1 := by
  rw [sum_mvMeixnerDualParam hc_pos hc_sum hu]
  exact hc_sum

/-- Dual Iliev constraints for the transpose matrix `uᵀ` relative to `mvMeixnerDualParam c u`:
$\sum_j \bar{c}_j u_{ij} = \sum_j \bar{c}_j - 1$ for all $i$, and
$\sum_j \bar{c}_j u_{ij} u_{kj} = \sum_j \bar{c}_j - 1$ for $i \ne k$. -/
theorem isIlievParam_transpose {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    IsIlievParam (mvMeixnerDualParam c u) uᵀ := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hne_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
  have hsq_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 = 1 - ∑ l : Fin n, c l :=
    Real.sq_sqrt hp₀.le
  have hsum_eq : ∑ j : Fin n, mvMeixnerDualParam c u j = ∑ i : Fin n, c i :=
    sum_mvMeixnerDualParam hc_pos hc_sum hu
  have hOOt := ilievOrthoMatrix_mul_transpose hc_pos hc_sum hu
  refine ⟨fun i ↦ ?_, fun i k hik ↦ ?_⟩
  · have hmul := congr_arg (fun M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ ↦
      M (Sum.inl i) (Sum.inr ())) hOOt
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ _),
      Matrix.one_apply_ne (by simp)] at hmul
    have hci : 0 < c i := hc_pos i
    have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) *
        (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inr ())) =
        (Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) *
          ∑ j : Fin n, mvMeixnerDualParam c u j * u i j := by
      have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) *
          (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inr ()) =
          (Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) *
            (mvMeixnerDualParam c u j * u i j) := fun j ↦ by
        simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
        have hsq_cj : Real.sqrt (mvMeixnerDualParam c u j) ^ 2 = mvMeixnerDualParam c u j :=
          Real.sq_sqrt (mvMeixnerDualParam_pos hc_pos hc_sum u j).le
        field_simp [hne_p₀]
        rw [hsq_cj]
        ring
      simp_rw [hpt, ← Finset.mul_sum]
    have hbot : ilievOrthoMatrix c u (Sum.inl i) (Sum.inr ()) *
        (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inr ()) =
        Real.sqrt (c i) * Real.sqrt (1 - ∑ l : Fin n, c l) := rfl
    rw [htop, hbot] at hmul
    have hscaled : (∑ j : Fin n, mvMeixnerDualParam c u j * u i j) =
        -(1 - ∑ l : Fin n, c l) := by
      have h1 : (Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) *
          ((∑ j : Fin n, mvMeixnerDualParam c u j * u i j) + (1 - ∑ l : Fin n, c l)) = 0 := by
        calc (Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) *
              ((∑ j : Fin n, mvMeixnerDualParam c u j * u i j) + (1 - ∑ l : Fin n, c l))
            = (Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) *
                (∑ j : Fin n, mvMeixnerDualParam c u j * u i j) +
              Real.sqrt (c i) * Real.sqrt (1 - ∑ l : Fin n, c l) := by
              have hterm : Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l) *
                  (1 - ∑ l : Fin n, c l) =
                  Real.sqrt (c i) * Real.sqrt (1 - ∑ l : Fin n, c l) := by
                conv_lhs => arg 2; rw [← hsq_p₀, sq]
                field_simp [hne_p₀]
              rw [mul_add, hterm]
          _ = 0 := hmul
      have h0 : (∑ j : Fin n, mvMeixnerDualParam c u j * u i j) + (1 - ∑ l : Fin n, c l) = 0 :=
        (mul_eq_zero.mp h1).resolve_left (div_pos (Real.sqrt_pos.mpr hci)
          (Real.sqrt_pos.mpr hp₀)).ne'
      linarith
    simpa only [Matrix.transpose_apply] using
      hscaled.trans (by rw [hsum_eq]; ring)
  · have hmul := congr_arg (fun M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ ↦
      M (Sum.inl i) (Sum.inl k)) hOOt
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ _),
      Matrix.one_apply_ne (fun h ↦ hik (Sum.inl.inj h))] at hmul
    have hci : 0 < c i := hc_pos i
    have hck : 0 < c k := hc_pos k
    have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) *
        (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl k)) =
        (Real.sqrt (c i) * Real.sqrt (c k) / (1 - ∑ l : Fin n, c l)) *
          ∑ j : Fin n, mvMeixnerDualParam c u j * u i j * u k j := by
      have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) *
          (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl k) =
          (Real.sqrt (c i) * Real.sqrt (c k) / (1 - ∑ l : Fin n, c l)) *
            (mvMeixnerDualParam c u j * u i j * u k j) := fun j ↦ by
        simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
        have hsq_cj : Real.sqrt (mvMeixnerDualParam c u j) ^ 2 = mvMeixnerDualParam c u j :=
          Real.sq_sqrt (mvMeixnerDualParam_pos hc_pos hc_sum u j).le
        field_simp [hne_p₀]
        calc Real.sqrt (mvMeixnerDualParam c u j) ^ 2 * u i j * (1 - ∑ l : Fin n, c l) * u k j
            = mvMeixnerDualParam c u j * u i j * (1 - ∑ l : Fin n, c l) * u k j := by
              rw [hsq_cj]
          _ = mvMeixnerDualParam c u j * u i j * Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 * u k j := by
              rw [hsq_p₀]
          _ = u i j * Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 * u k j * mvMeixnerDualParam c u j := by
              ring
      simp_rw [hpt, ← Finset.mul_sum]
    have hbot : ilievOrthoMatrix c u (Sum.inl i) (Sum.inr ()) *
        (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inl k) =
        Real.sqrt (c i) * Real.sqrt (c k) := rfl
    rw [htop, hbot] at hmul
    have hfac_pos : 0 < Real.sqrt (c i) * Real.sqrt (c k) / (1 - ∑ l : Fin n, c l) :=
      div_pos (mul_pos (Real.sqrt_pos.mpr hci) (Real.sqrt_pos.mpr hck)) hp₀
    have h1 : (Real.sqrt (c i) * Real.sqrt (c k) / (1 - ∑ l : Fin n, c l)) *
        ((∑ j : Fin n, mvMeixnerDualParam c u j * u i j * u k j) + (1 - ∑ l : Fin n, c l)) = 0 := by
      calc (Real.sqrt (c i) * Real.sqrt (c k) / (1 - ∑ l : Fin n, c l)) *
            ((∑ j : Fin n, mvMeixnerDualParam c u j * u i j * u k j) + (1 - ∑ l : Fin n, c l))
          = (Real.sqrt (c i) * Real.sqrt (c k) / (1 - ∑ l : Fin n, c l)) *
              (∑ j : Fin n, mvMeixnerDualParam c u j * u i j * u k j) +
            Real.sqrt (c i) * Real.sqrt (c k) := by
            rw [mul_add, div_mul_cancel₀ _ hp₀.ne']
        _ = 0 := hmul
    have h0 : (∑ j : Fin n, mvMeixnerDualParam c u j * u i j * u k j) +
        (1 - ∑ l : Fin n, c l) = 0 := (mul_eq_zero.mp h1).resolve_left hfac_pos.ne'
    simpa only [Matrix.transpose_apply] using
      (show ∑ j : Fin n, mvMeixnerDualParam c u j * u i j * u k j =
        (∑ l : Fin n, mvMeixnerDualParam c u l) - 1 by rw [hsum_eq]; linarith)

/-- Diagonal row norm identity from $O O^T = 1$:
$\sum_j \bar{c}_j u_{ij}^2 = (1 - |c|)(1 - c_i) / c_i$. -/
theorem sum_mul_mvMeixnerDualParam_sq {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (i : Fin n) :
    ∑ j : Fin n, mvMeixnerDualParam c u j * u i j ^ 2 =
      (1 - ∑ l : Fin n, c l) * (1 - c i) / c i := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hne_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
  have hsq_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 = 1 - ∑ l : Fin n, c l :=
    Real.sq_sqrt hp₀.le
  have hci : 0 < c i := hc_pos i
  have hsq_ci : Real.sqrt (c i) ^ 2 = c i := Real.sq_sqrt hci.le
  have hmul := congr_arg (fun M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ ↦
    M (Sum.inl i) (Sum.inl i)) (ilievOrthoMatrix_mul_transpose hc_pos hc_sum hu)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ _),
    Matrix.one_apply_eq] at hmul
  have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) *
      (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl i)) =
      (c i / (1 - ∑ l : Fin n, c l)) * ∑ j : Fin n, mvMeixnerDualParam c u j * u i j ^ 2 := by
    have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) *
        (ilievOrthoMatrix c u)ᵀ (Sum.inl j) (Sum.inl i) =
        (c i / (1 - ∑ l : Fin n, c l)) * (mvMeixnerDualParam c u j * u i j ^ 2) := fun j ↦ by
      simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
      have hsq_cj : Real.sqrt (mvMeixnerDualParam c u j) ^ 2 = mvMeixnerDualParam c u j :=
        Real.sq_sqrt (mvMeixnerDualParam_pos hc_pos hc_sum u j).le
      field_simp [hne_p₀]
      calc Real.sqrt (c i) ^ 2 * Real.sqrt (mvMeixnerDualParam c u j) ^ 2 * u i j ^ 2 *
            (1 - ∑ l : Fin n, c l)
          = c i * mvMeixnerDualParam c u j * u i j ^ 2 *
              Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 := by rw [hsq_ci, hsq_cj, hsq_p₀]
        _ = u i j ^ 2 * Real.sqrt (1 - ∑ l : Fin n, c l) ^ 2 * c i *
              mvMeixnerDualParam c u j := by ring
    simp_rw [hpt, ← Finset.mul_sum]
  have hbot : ilievOrthoMatrix c u (Sum.inl i) (Sum.inr ()) *
      (ilievOrthoMatrix c u)ᵀ (Sum.inr ()) (Sum.inl i) = c i := by
    simp only [Matrix.transpose_apply, ilievOrthoMatrix_def, Matrix.of_apply]
    exact Real.mul_self_sqrt hci.le
  rw [htop, hbot] at hmul
  have hscaled : (c i / (1 - ∑ l : Fin n, c l)) *
      (∑ j : Fin n, mvMeixnerDualParam c u j * u i j ^ 2) = 1 - c i := by linarith
  have hdiv_pos : 0 < c i / (1 - ∑ l : Fin n, c l) := div_pos hci hp₀
  calc ∑ j : Fin n, mvMeixnerDualParam c u j * u i j ^ 2
      = (1 - c i) / (c i / (1 - ∑ l : Fin n, c l)) := eq_div_of_mul_eq hdiv_pos.ne' (by linarith)
    _ = (1 - ∑ l : Fin n, c l) * (1 - c i) / c i := by
        rw [div_div_eq_mul_div, mul_comm]

/-- Involution property of dual parameters under transpose:
`mvMeixnerDualParam (mvMeixnerDualParam c u) uᵀ i = c i`. -/
theorem mvMeixnerDualParam_transpose {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (i : Fin n) :
    mvMeixnerDualParam (mvMeixnerDualParam c u) uᵀ i = c i := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hci : 0 < c i := hc_pos i
  have hsum_eq : ∑ l : Fin n, mvMeixnerDualParam c u l = ∑ l : Fin n, c l :=
    sum_mvMeixnerDualParam hc_pos hc_sum hu
  have hsq : ∑ j : Fin n, mvMeixnerDualParam c u j * (uᵀ j i) ^ 2 =
      (1 - ∑ l : Fin n, c l) * (1 - c i) / c i := by
    simpa only [Matrix.transpose_apply] using sum_mul_mvMeixnerDualParam_sq hc_pos hc_sum hu i
  rw [mvMeixnerDualParam_def, hsum_eq, hsq]
  have hden : 1 - ∑ l : Fin n, c l + (1 - ∑ l : Fin n, c l) * (1 - c i) / c i =
      (1 - ∑ l : Fin n, c l) / c i := by
    field_simp [hci.ne']
    ring
  rw [hden, div_div_cancel₀ hp₀.ne']

private lemma ilievB_mulVec_eq_zero {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u)
    {v : Fin n → ℝ} (hv : (ilievB u).mulVec v = 0) : v = 0 := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hne_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
  let s : ℝ := ∑ j : Fin n, v j
  have huv : ∀ i : Fin n, ∑ j : Fin n, u i j * v j = s := fun i ↦ by
    have hvi := congr_fun hv i
    rw [Matrix.mulVec, dotProduct] at hvi
    have hpt : ∀ j : Fin n, ilievB u i j * v j = v j - u i j * v j := fun j ↦ by
      rw [ilievB_apply]; ring
    simp_rw [hpt, Finset.sum_sub_distrib] at hvi
    change s - ∑ j : Fin n, u i j * v j = 0 at hvi
    linarith
  have hs0 : s = 0 := by
    have hLHS : (∑ i : Fin n, c i) * s = ∑ i : Fin n, c i * ∑ j : Fin n, u i j * v j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [huv i]
    have hRHS : (∑ i : Fin n, c i * ∑ j : Fin n, u i j * v j) =
        ((∑ i : Fin n, c i) - 1) * s := by
      calc (∑ i : Fin n, c i * ∑ j : Fin n, u i j * v j)
          = ∑ i : Fin n, ∑ j : Fin n, (c i * u i j) * v j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin n, (∑ i : Fin n, c i * u i j) * v j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
        _ = ∑ j : Fin n, ((∑ i : Fin n, c i) - 1) * v j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hu.1 j]
        _ = ((∑ i : Fin n, c i) - 1) * s := by rw [← Finset.mul_sum]
    linarith
  let w : Fin n ⊕ Unit → ℝ := fun s' ↦
    match s' with
    | Sum.inl j => v j / Real.sqrt (mvMeixnerDualParam c u j)
    | Sum.inr () => 0
  have hOw : (ilievOrthoMatrix c u).mulVec w = 0 := by
    ext r
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique (f := fun a : Unit ↦ _), Pi.zero_apply]
    rcases r with i | ⟨⟩
    · have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) * w (Sum.inl j)) =
          -(Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) * ∑ j : Fin n, u i j * v j := by
        have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) * w (Sum.inl j) =
            -(Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) * (u i j * v j) := fun j ↦ by
          have hne_j : Real.sqrt (mvMeixnerDualParam c u j) ≠ 0 :=
            (Real.sqrt_pos.mpr (mvMeixnerDualParam_pos hc_pos hc_sum u j)).ne'
          simp only [ilievOrthoMatrix_def, Matrix.of_apply, w]
          field_simp [hne_p₀, hne_j]
        simp_rw [hpt, ← Finset.mul_sum]
      rw [htop, huv i, hs0, mul_zero]
      simp [w]
    · have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inr ()) (Sum.inl j) * w (Sum.inl j)) =
          -∑ j : Fin n, v j := by
        have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inr ()) (Sum.inl j) * w (Sum.inl j) =
            -v j := fun j ↦ by
          have hne_j : Real.sqrt (mvMeixnerDualParam c u j) ≠ 0 :=
            (Real.sqrt_pos.mpr (mvMeixnerDualParam_pos hc_pos hc_sum u j)).ne'
          simp only [ilievOrthoMatrix_def, Matrix.of_apply, w]
          field_simp [hne_j]
        simp_rw [hpt, Finset.sum_neg_distrib]
      rw [htop]
      change -s + _ = 0
      rw [hs0]
      simp [w]
  have hw0 : w = 0 := by
    have hmul := congr_arg ((ilievOrthoMatrix c u)ᵀ.mulVec) hOw
    rw [Matrix.mulVec_mulVec, ilievOrthoMatrix_transpose_mul_self hc_pos hc_sum hu,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  ext j
  have hwj := congr_fun hw0 (Sum.inl j)
  have hne_j : Real.sqrt (mvMeixnerDualParam c u j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mvMeixnerDualParam_pos hc_pos hc_sum u j)).ne'
  simp only [Pi.zero_apply, w, div_eq_zero_iff] at hwj
  exact hwj.resolve_right hne_j

/-- Invertibility of `ilievB u` under `IsIlievParam c u`, `0 < c i`, and `∑ i, c i < 1`. -/
theorem isUnit_det_ilievB {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    IsUnit (ilievB u).det := by
  have hinj : Function.Injective (ilievB u).mulVec := fun v₁ v₂ h ↦ by
    have hsub : (ilievB u).mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (ilievB_mulVec_eq_zero hc_pos hc_sum hu hsub)
  exact (Matrix.isUnit_iff_isUnit_det (ilievB u)).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-- Invertibility of `u` under `IsIlievParam c u`, `0 < c i`, and `∑ i, c i < 1`. -/
theorem isUnit_det_of_isIlievParam {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) :
    IsUnit u.det := by
  have hp₀ : 0 < 1 - ∑ l : Fin n, c l := sub_pos.mpr hc_sum
  have hne_p₀ : Real.sqrt (1 - ∑ l : Fin n, c l) ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
  have hinj : Function.Injective u.mulVec := fun v₁ v₂ h ↦ by
    have hv : u.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    let d : Fin n → ℝ := v₁ - v₂
    have huv : ∀ i : Fin n, ∑ j : Fin n, u i j * d j = 0 := fun i ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using congr_fun hv i
    have hs0 : ∑ j : Fin n, d j = 0 := by
      have hsum_zero : (∑ i : Fin n, c i * ∑ j : Fin n, u i j * d j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [huv i, mul_zero]
      have hcomm : (∑ i : Fin n, c i * ∑ j : Fin n, u i j * d j) =
          ((∑ i : Fin n, c i) - 1) * ∑ j : Fin n, d j := by
        calc (∑ i : Fin n, c i * ∑ j : Fin n, u i j * d j)
            = ∑ i : Fin n, ∑ j : Fin n, (c i * u i j) * d j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin n, (∑ i : Fin n, c i * u i j) * d j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
          _ = ∑ j : Fin n, ((∑ i : Fin n, c i) - 1) * d j := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hu.1 j]
          _ = ((∑ i : Fin n, c i) - 1) * ∑ j : Fin n, d j := by rw [← Finset.mul_sum]
      rw [hcomm, mul_eq_zero] at hsum_zero
      exact hsum_zero.resolve_left (by linarith)
    let w : Fin n ⊕ Unit → ℝ := fun s' ↦
      match s' with
      | Sum.inl j => d j / Real.sqrt (mvMeixnerDualParam c u j)
      | Sum.inr () => 0
    have hOw : (ilievOrthoMatrix c u).mulVec w = 0 := by
      ext r
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_unique (f := fun a : Unit ↦ _), Pi.zero_apply]
      rcases r with i | ⟨⟩
      · have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) * w (Sum.inl j)) =
            -(Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) * ∑ j : Fin n, u i j * d j := by
          have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inl i) (Sum.inl j) * w (Sum.inl j) =
              -(Real.sqrt (c i) / Real.sqrt (1 - ∑ l : Fin n, c l)) * (u i j * d j) := fun j ↦ by
            have hne_j : Real.sqrt (mvMeixnerDualParam c u j) ≠ 0 :=
              (Real.sqrt_pos.mpr (mvMeixnerDualParam_pos hc_pos hc_sum u j)).ne'
            simp only [ilievOrthoMatrix_def, Matrix.of_apply, w]
            field_simp [hne_p₀, hne_j]
          simp_rw [hpt, ← Finset.mul_sum]
        rw [htop, huv i, mul_zero]
        simp [w]
      · have htop : (∑ j : Fin n, ilievOrthoMatrix c u (Sum.inr ()) (Sum.inl j) * w (Sum.inl j)) =
            -∑ j : Fin n, d j := by
          have hpt : ∀ j : Fin n, ilievOrthoMatrix c u (Sum.inr ()) (Sum.inl j) * w (Sum.inl j) =
              -d j := fun j ↦ by
            have hne_j : Real.sqrt (mvMeixnerDualParam c u j) ≠ 0 :=
              (Real.sqrt_pos.mpr (mvMeixnerDualParam_pos hc_pos hc_sum u j)).ne'
            simp only [ilievOrthoMatrix_def, Matrix.of_apply, w]
            field_simp [hne_j]
          simp_rw [hpt, Finset.sum_neg_distrib]
        rw [htop, hs0]
        simp [w]
    have hw0 : w = 0 := by
      have hmul := congr_arg ((ilievOrthoMatrix c u)ᵀ.mulVec) hOw
      rw [Matrix.mulVec_mulVec, ilievOrthoMatrix_transpose_mul_self hc_pos hc_sum hu,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    have hd0 : d = 0 := by
      ext j
      have hwj := congr_fun hw0 (Sum.inl j)
      have hne_j : Real.sqrt (mvMeixnerDualParam c u j) ≠ 0 :=
        (Real.sqrt_pos.mpr (mvMeixnerDualParam_pos hc_pos hc_sum u j)).ne'
      simp only [Pi.zero_apply, w, div_eq_zero_iff] at hwj
      exact hwj.resolve_right hne_j
    exact sub_eq_zero.mp hd0
  exact (Matrix.isUnit_iff_isUnit_det u).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

end IlievParams

end Papers.arxiv_2310_04968
