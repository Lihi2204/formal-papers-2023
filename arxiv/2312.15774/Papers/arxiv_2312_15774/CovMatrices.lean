module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Basis
public import Papers.arxiv_2312_15774.Constants
public import Papers.arxiv_2312_15774.GaussianCLT

import PaperLib.Probability.Moments.Isserlis
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.Affine

import all Papers.arxiv_2312_15774.Spin

/-!
# Asymptotic Covariance Matrices and Block Gaussian Factorization

This module formalizes the $2 \times 2$ disorder-basis covariance matrix `sigma0Matrix` for
$(T, S)$, the asymptotic and $1/N$-scaled covariance matrices `basisCovMatrix` and
`scaledBasisCovMatrix` on the Talagrand basis `BasisIdx n`, their positive semidefiniteness and
block-independent multivariate Gaussian mixed-moment factorization, and the asymptotic and
$1/N$-scaled overlap covariance matrices `overlapCovMatrix` and `scaledOverlapCovMatrix` on
`ReplicaPairs n` together with the continuous linear basis-to-overlap map `basisToOverlapCLM` and
its Gaussian pushforward identities.

## Main declarations

- **Disorder-basis covariance matrix**: `sigma0Matrix`, `sigma0Matrix_def`, `isSymm_sigma0Matrix`,
  `varA2_nonneg`.
- **Talagrand basis covariance and block moment factorization**: `basisCovMatrix`,
  `scaledBasisCovMatrix`, `isSymm_basisCovMatrix`, `posSemidef_basisCovMatrix_of_sigma0`,
  `posSemidef_scaledBasisCovMatrix_of_sigma0`,
  `integral_prod_pow_multivariateGaussian_basisCovMatrix`,
  `integral_prod_pow_multivariateGaussian_scaledBasisCovMatrix`.
- **Overlap covariance and linear Gaussian pushforward**: `overlapCovMatrix`,
  `scaledOverlapCovMatrix`, `isSymm_overlapCovMatrix`, `basisToOverlapMatrix`,
  `basisToOverlapCLM`, `basisToOverlapCLM_basisEvalGen`,
  `basisToOverlapMatrix_mul_basisCovMatrix_mul_transpose`,
  `posSemidef_overlapCovMatrix_of_sigma0`, `posSemidef_scaledOverlapCovMatrix_of_sigma0`,
  `map_basisToOverlapCLM_multivariateGaussian`,
  `map_basisToOverlapCLM_multivariateGaussian_scaled`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - Section 1.1 (`\label{thm:main}`, lines 214–226) and Section 2 (`\label{lem:general}`,
    lines 371–389): `overlapCovMatrix`, `scaledOverlapCovMatrix`, `basisToOverlapCLM`,
    `basisToOverlapCLM_basisEvalGen`, `map_basisToOverlapCLM_multivariateGaussian`.
  - Section 4 (`\label{lem: general formal}`, lines 1280–1298; `\label{thm: ST moments}`,
    lines 1762–1770): `sigma0Matrix`, `basisCovMatrix`, `scaledBasisCovMatrix`,
    `posSemidef_basisCovMatrix_of_sigma0`,
    `integral_prod_pow_multivariateGaussian_basisCovMatrix`,
    `integral_prod_pow_multivariateGaussian_scaledBasisCovMatrix`.
-/

@[expose] public section

open Finset Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Complex ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. `sigma0Matrix`, `sigma1Matrix` Entries, and `varA2` Nonnegativity -/

private lemma sigma1Matrix_zero_zero (S : ℕ) (β D h : ℝ) :
    sigma1Matrix S β D h 0 0 = varA1 S β D h := by
  rw [sigma1Matrix_def]; rfl

private lemma sigma1Matrix_zero_one (S : ℕ) (β D h : ℝ) :
    sigma1Matrix S β D h 0 1 = covC1 S β D h := by
  rw [sigma1Matrix_def]; rfl

private lemma sigma1Matrix_one_zero (S : ℕ) (β D h : ℝ) :
    sigma1Matrix S β D h 1 0 = covC1 S β D h := by
  rw [sigma1Matrix_def]; rfl

private lemma sigma1Matrix_one_one (S : ℕ) (β D h : ℝ) :
    sigma1Matrix S β D h 1 1 = varB1 S β D h := by
  rw [sigma1Matrix_def]; rfl

/-- Nonnegativity of the asymptotic variance parameter `varA2` in the high-temperature regime
`0 ≤ β < betaTilde S`. -/
theorem varA2_nonneg (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    0 ≤ varA2 S β D h := by
  rw [varA2_def]
  have hden : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
    rw [constM3_def, ← constA_eq_constF_sub_constG]
  rw [hden]
  exact div_nonneg (constA_nonneg S β D h) (constM3_pos S D h hβ0 hβ).le

/-- The $2 \times 2$ asymptotic covariance matrix
$\Sigma_0' = \begin{pmatrix} N A_0^2 & N C_0 \\ N C_0 & N B_0^2 \end{pmatrix}$ of the
disorder-only basis pair $(T, S)$. -/
noncomputable def sigma0Matrix (S : ℕ) (β D h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![varA0 S β D h, covC0 S β D h], ![covC0 S β D h, varB0 S β D h]]

theorem sigma0Matrix_def (S : ℕ) (β D h : ℝ) :
    sigma0Matrix S β D h =
      Matrix.of ![![varA0 S β D h, covC0 S β D h], ![covC0 S β D h, varB0 S β D h]] := rfl

@[simp, grind =]
theorem sigma0Matrix_zero_zero (S : ℕ) (β D h : ℝ) :
    sigma0Matrix S β D h 0 0 = varA0 S β D h := rfl

@[simp, grind =]
theorem sigma0Matrix_zero_one (S : ℕ) (β D h : ℝ) :
    sigma0Matrix S β D h 0 1 = covC0 S β D h := rfl

@[simp, grind =]
theorem sigma0Matrix_one_zero (S : ℕ) (β D h : ℝ) :
    sigma0Matrix S β D h 1 0 = covC0 S β D h := rfl

@[simp, grind =]
theorem sigma0Matrix_one_one (S : ℕ) (β D h : ℝ) :
    sigma0Matrix S β D h 1 1 = varB0 S β D h := rfl

/-- The $2 \times 2$ covariance matrix `sigma0Matrix` is symmetric. -/
theorem isSymm_sigma0Matrix (S : ℕ) (β D h : ℝ) : (sigma0Matrix S β D h).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Talagrand Basis Covariance Matrix and Block Gaussian Moment Factorization -/

/-- Asymptotic $N$-rescaled covariance matrix of the Talagrand basis indexed by `BasisIdx n`, with
diagonal variances `varA2`, `varA1`, `varA0`, `varB1`, `varB0` and off-diagonal covariances
`covC1` on $\{T_k, S_k\}$ and `covC0` on $\{T, S\}$. -/
noncomputable def basisCovMatrix (S n : ℕ) (β D h : ℝ) : Matrix (BasisIdx n) (BasisIdx n) ℝ :=
  Matrix.of fun X Y ↦
    match X, Y with
    | .tkl p, .tkl q => if p = q then varA2 S β D h else 0
    | .tk k, .tk l => if k = l then varA1 S β D h else 0
    | .t, .t => varA0 S β D h
    | .sk k, .sk l => if k = l then varB1 S β D h else 0
    | .s, .s => varB0 S β D h
    | .tk k, .sk l => if k = l then covC1 S β D h else 0
    | .sk k, .tk l => if k = l then covC1 S β D h else 0
    | .t, .s => covC0 S β D h
    | .s, .t => covC0 S β D h
    | _, _ => 0

theorem basisCovMatrix_def (S n : ℕ) (β D h : ℝ) :
    basisCovMatrix S n β D h =
      Matrix.of fun X Y ↦
        match X, Y with
        | .tkl p, .tkl q => if p = q then varA2 S β D h else 0
        | .tk k, .tk l => if k = l then varA1 S β D h else 0
        | .t, .t => varA0 S β D h
        | .sk k, .sk l => if k = l then varB1 S β D h else 0
        | .s, .s => varB0 S β D h
        | .tk k, .sk l => if k = l then covC1 S β D h else 0
        | .sk k, .tk l => if k = l then covC1 S β D h else 0
        | .t, .s => covC0 S β D h
        | .s, .t => covC0 S β D h
        | _, _ => 0 := rfl

@[simp, grind =]
theorem basisCovMatrix_tkl_tkl (S n : ℕ) (β D h : ℝ)
    (p q : {p : Fin n × Fin n // p.1 < p.2}) :
    basisCovMatrix S n β D h (.tkl p) (.tkl q) = if p = q then varA2 S β D h else 0 := rfl

@[simp, grind =]
theorem basisCovMatrix_tk_tk (S n : ℕ) (β D h : ℝ) (k l : Fin n) :
    basisCovMatrix S n β D h (.tk k) (.tk l) = if k = l then varA1 S β D h else 0 := rfl

@[simp, grind =]
theorem basisCovMatrix_t_t (S n : ℕ) (β D h : ℝ) :
    basisCovMatrix S n β D h .t .t = varA0 S β D h := rfl

@[simp, grind =]
theorem basisCovMatrix_sk_sk (S n : ℕ) (β D h : ℝ) (k l : Fin n) :
    basisCovMatrix S n β D h (.sk k) (.sk l) = if k = l then varB1 S β D h else 0 := rfl

@[simp, grind =]
theorem basisCovMatrix_s_s (S n : ℕ) (β D h : ℝ) :
    basisCovMatrix S n β D h .s .s = varB0 S β D h := rfl

@[simp, grind =]
theorem basisCovMatrix_tk_sk (S n : ℕ) (β D h : ℝ) (k l : Fin n) :
    basisCovMatrix S n β D h (.tk k) (.sk l) = if k = l then covC1 S β D h else 0 := rfl

@[simp, grind =]
theorem basisCovMatrix_sk_tk (S n : ℕ) (β D h : ℝ) (k l : Fin n) :
    basisCovMatrix S n β D h (.sk k) (.tk l) = if k = l then covC1 S β D h else 0 := rfl

@[simp, grind =]
theorem basisCovMatrix_t_s (S n : ℕ) (β D h : ℝ) :
    basisCovMatrix S n β D h .t .s = covC0 S β D h := rfl

@[simp, grind =]
theorem basisCovMatrix_s_t (S n : ℕ) (β D h : ℝ) :
    basisCovMatrix S n β D h .s .t = covC0 S β D h := rfl

/-- Finite-$N$ covariance matrix $(1 / N) \cdot \Sigma_{\mathrm{basis}}$ of the Talagrand basis on
`BasisIdx n`. -/
noncomputable def scaledBasisCovMatrix (S n : ℕ) (β D h : ℝ) (N : ℕ) :
    Matrix (BasisIdx n) (BasisIdx n) ℝ :=
  (1 / (N : ℝ)) • basisCovMatrix S n β D h

theorem scaledBasisCovMatrix_def (S n : ℕ) (β D h : ℝ) (N : ℕ) :
    scaledBasisCovMatrix S n β D h N = (1 / (N : ℝ)) • basisCovMatrix S n β D h := rfl

@[simp, grind =]
theorem scaledBasisCovMatrix_apply (S n : ℕ) (β D h : ℝ) (N : ℕ) (X Y : BasisIdx n) :
    scaledBasisCovMatrix S n β D h N X Y = (1 / (N : ℝ)) * basisCovMatrix S n β D h X Y := rfl

/-- The Talagrand basis covariance matrix `basisCovMatrix` is symmetric. -/
theorem isSymm_basisCovMatrix (S n : ℕ) (β D h : ℝ) : (basisCovMatrix S n β D h).IsSymm :=
  Matrix.IsSymm.ext fun X Y ↦ by cases X <;> cases Y <;> simp [basisCovMatrix_def, eq_comm]

private abbrev TklIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

private abbrev BlockSpace (n : ℕ) : Type :=
  (TklIdx n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)

private def blockBasisMatrix (n : ℕ) (v₂ : ℝ) (S₁ S₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (BasisIdx n) (BasisIdx n) ℝ :=
  Matrix.of fun X Y ↦
    match X, Y with
    | .tkl p, .tkl q => if p = q then v₂ else 0
    | .tk k, .tk l => if k = l then S₁ 0 0 else 0
    | .tk k, .sk l => if k = l then S₁ 0 1 else 0
    | .sk k, .tk l => if k = l then S₁ 1 0 else 0
    | .sk k, .sk l => if k = l then S₁ 1 1 else 0
    | .t, .t => S₀ 0 0
    | .t, .s => S₀ 0 1
    | .s, .t => S₀ 1 0
    | .s, .s => S₀ 1 1
    | _, _ => 0

private lemma basisCovMatrix_eq_blockBasisMatrix (S n : ℕ) (β D h : ℝ) :
    basisCovMatrix S n β D h =
      blockBasisMatrix n (varA2 S β D h) (sigma1Matrix S β D h) (sigma0Matrix S β D h) := by
  ext X Y
  cases X <;> cases Y <;>
    simp [basisCovMatrix_def, blockBasisMatrix, sigma1Matrix_zero_zero, sigma1Matrix_zero_one,
      sigma1Matrix_one_zero, sigma1Matrix_one_one]

private lemma scaledBasisCovMatrix_eq_blockBasisMatrix (S n : ℕ) (β D h : ℝ) (N : ℕ) :
    scaledBasisCovMatrix S n β D h N =
      blockBasisMatrix n (scaledVarA2 N S β D h)
        ((1 / (N : ℝ)) • sigma1Matrix S β D h)
        ((1 / (N : ℝ)) • sigma0Matrix S β D h) := by
  ext X Y
  cases X <;> cases Y <;>
    simp [basisCovMatrix_def, blockBasisMatrix, scaledVarA2_def, div_eq_inv_mul,
      sigma1Matrix_zero_zero, sigma1Matrix_zero_one, sigma1Matrix_one_zero,
      sigma1Matrix_one_one]

private def basisIdxSumEquiv (n : ℕ) :
    BasisIdx n ≃ TklIdx n ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Unit where
  toFun
    | .tkl p => Sum.inl p
    | .tk k => Sum.inr (Sum.inl k)
    | .t => Sum.inr (Sum.inr (Sum.inl ()))
    | .sk k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .s => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl p => .tkl p
    | Sum.inr (Sum.inl k) => .tk k
    | Sum.inr (Sum.inr (Sum.inl ())) => .t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .sk k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with p | k | ⟨⟩ | k | ⟨⟩ <;> rfl

private lemma sum_basisIdx {α : Type*} [AddCommMonoid α] {n : ℕ} (f : BasisIdx n → α) :
    (∑ idx : BasisIdx n, f idx) =
      (∑ p : TklIdx n, f (.tkl p)) +
        (∑ k : Fin n, (f (.tk k) + f (.sk k))) +
        (f .t + f .s) := by
  rw [← Equiv.sum_comp (basisIdxSumEquiv n).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, basisIdxSumEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_add_distrib]
  abel

private lemma prod_basisIdx {α : Type*} [CommMonoid α] {n : ℕ} (f : BasisIdx n → α) :
    (∏ idx : BasisIdx n, f idx) =
      (∏ p : TklIdx n, f (.tkl p)) *
        (∏ k : Fin n, (f (.tk k) * f (.sk k))) *
        (f .t * f .s) := by
  rw [← Equiv.prod_comp (basisIdxSumEquiv n).symm]
  simp only [Fintype.prod_sum_type, Fintype.prod_unique, basisIdxSumEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_mul_distrib]
  ac_rfl

private lemma dotProduct_mulVec_blockBasisMatrix {n : ℕ} (v₂ : ℝ)
    (S₁ S₀ : Matrix (Fin 2) (Fin 2) ℝ) (x : BasisIdx n → ℝ) :
    x ⬝ᵥ (blockBasisMatrix n v₂ S₁ S₀ *ᵥ x) =
      (∑ p : TklIdx n, v₂ * (x (.tkl p)) ^ 2) +
        (∑ k : Fin n, ![x (.tk k), x (.sk k)] ⬝ᵥ (S₁ *ᵥ ![x (.tk k), x (.sk k)])) +
        (![x .t, x .s] ⬝ᵥ (S₀ *ᵥ ![x .t, x .s])) := by
  simp only [dotProduct, mulVec]
  rw [sum_basisIdx]
  have htkl : ∀ p : TklIdx n,
      x (.tkl p) * (∑ Y : BasisIdx n, blockBasisMatrix n v₂ S₁ S₀ (.tkl p) Y * x Y) =
        v₂ * (x (.tkl p)) ^ 2 := fun p ↦ by
    rw [sum_basisIdx]
    simp [blockBasisMatrix, sq, mul_comm, mul_left_comm]
  have htksk : ∀ k : Fin n,
      x (.tk k) * (∑ Y : BasisIdx n, blockBasisMatrix n v₂ S₁ S₀ (.tk k) Y * x Y) +
        x (.sk k) * (∑ Y : BasisIdx n, blockBasisMatrix n v₂ S₁ S₀ (.sk k) Y * x Y) =
        ![x (.tk k), x (.sk k)] ⬝ᵥ (S₁ *ᵥ ![x (.tk k), x (.sk k)]) := fun k ↦ by
    rw [sum_basisIdx, sum_basisIdx]
    simp only [blockBasisMatrix, of_apply, ite_mul, zero_mul, Finset.sum_const_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      add_zero, zero_add]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  have hts :
      x .t * (∑ Y : BasisIdx n, blockBasisMatrix n v₂ S₁ S₀ .t Y * x Y) +
        x .s * (∑ Y : BasisIdx n, blockBasisMatrix n v₂ S₁ S₀ .s Y * x Y) =
        ![x .t, x .s] ⬝ᵥ (S₀ *ᵥ ![x .t, x .s]) := by
    rw [sum_basisIdx, sum_basisIdx]
    simp only [blockBasisMatrix, of_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  rw [Finset.sum_congr rfl fun p _ ↦ htkl p, Finset.sum_congr rfl fun k _ ↦ htksk k, hts]
  simp only [dotProduct, mulVec]

private lemma posSemidef_blockBasisMatrix {n : ℕ} {v₂ : ℝ} (hv₂ : 0 ≤ v₂)
    {S₁ S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef) :
    (blockBasisMatrix n v₂ S₁ S₀).PosSemidef := by
  have hSymm₁ : S₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₁.isHermitian
  have hSymm₀ : S₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS₀.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun X Y ↦ ?_)
    cases X <;> cases Y <;>
      simp [blockBasisMatrix, eq_comm, hSymm₁.apply 0 1, hSymm₀.apply 0 1]
  · change 0 ≤ x ⬝ᵥ (blockBasisMatrix n v₂ S₁ S₀ *ᵥ x)
    rw [dotProduct_mulVec_blockBasisMatrix]
    refine add_nonneg (add_nonneg ?_ ?_) (hS₀.dotProduct_mulVec_nonneg _)
    · exact Finset.sum_nonneg fun p _ ↦ mul_nonneg hv₂ (sq_nonneg _)
    · exact Finset.sum_nonneg fun k _ ↦ hS₁.dotProduct_mulVec_nonneg _

/-- Positive semidefiniteness of `basisCovMatrix` in the high-temperature regime
`0 ≤ β < betaPrime S` assuming positive semidefiniteness of `sigma0Matrix`. -/
theorem posSemidef_basisCovMatrix_of_sigma0 {S : ℕ} (n : ℕ) {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef) :
    (basisCovMatrix S n β D h).PosSemidef := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  rw [basisCovMatrix_eq_blockBasisMatrix]
  exact posSemidef_blockBasisMatrix (varA2_nonneg S D h hβ0 hβ')
    (posSemidef_sigma1Matrix S D h hβ0 hβ') h0

/-- Positive semidefiniteness of the $1/N$-scaled covariance matrix `scaledBasisCovMatrix` in the
high-temperature regime `0 ≤ β < betaPrime S` assuming positive semidefiniteness of
`sigma0Matrix`. -/
theorem posSemidef_scaledBasisCovMatrix_of_sigma0 {S : ℕ} (n : ℕ) {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef) (N : ℕ) :
    (scaledBasisCovMatrix S n β D h N).PosSemidef :=
  (posSemidef_basisCovMatrix_of_sigma0 n hβ0 hβ h0).smul (by positivity)

private def assembleBasisLin (n : ℕ) : BlockSpace n →ₗ[ℝ] EuclideanSpace ℝ (BasisIdx n) where
  toFun z := WithLp.toLp 2 fun idx ↦
    match idx with
    | .tkl p => z.1 p
    | .tk k => z.2.1 k 0
    | .sk k => z.2.1 k 1
    | .t => z.2.2 0
    | .s => z.2.2 1
  map_add' x y := by
    ext idx
    cases idx <;> simp
  map_smul' c x := by
    ext idx
    cases idx <;> simp

private noncomputable def assembleBasisCLM (n : ℕ) :
    BlockSpace n →L[ℝ] EuclideanSpace ℝ (BasisIdx n) :=
  (assembleBasisLin n).toContinuousLinearMap

private noncomputable def blockGaussianMeasure (n : ℕ) (v₂ : ℝ≥0)
    (S₁ S₀ : Matrix (Fin 2) (Fin 2) ℝ) : Measure (BlockSpace n) :=
  (Measure.pi fun _ : TklIdx n ↦ gaussianReal 0 v₂).prod
    ((Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀))

private lemma map_assembleBasisCLM_blockGaussianMeasure {n : ℕ} (v₂ : ℝ≥0)
    {S₁ S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef) :
    (blockGaussianMeasure n v₂ S₁ S₀).map (assembleBasisCLM n) =
      multivariateGaussian 0 (blockBasisMatrix n (v₂ : ℝ) S₁ S₀) := by
  have hM : (blockBasisMatrix n (v₂ : ℝ) S₁ S₀).PosSemidef :=
    posSemidef_blockBasisMatrix v₂.2 hS₁ hS₀
  have hprob₁ : IsProbabilityMeasure (Measure.pi fun _ : TklIdx n ↦ gaussianReal 0 v₂) :=
    Measure.pi.instIsProbabilityMeasure _
  have hprob₂ : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁) :=
    Measure.pi.instIsProbabilityMeasure _
  have hprob₃ : IsProbabilityMeasure (multivariateGaussian 0 S₀) := inferInstance
  have hprob₂₃ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁).prod
        (multivariateGaussian 0 S₀)) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have hprob : IsProbabilityMeasure (blockGaussianMeasure n v₂ S₁ S₀) :=
    Measure.prod.instIsProbabilityMeasure _ _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (assembleBasisCLM n).measurable.aemeasurable
    (by fun_prop)]
  let f₁ : (TklIdx n → ℝ) → ℂ := fun u ↦
    ∏ p : TklIdx n, Complex.exp (((u p * t (.tkl p) : ℝ) : ℂ) * Complex.I)
  let t₁ : Fin n → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 ![t (.tk k), t (.sk k)]
  let f₂ : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℂ := fun v ↦
    ∏ k : Fin n, Complex.exp (((⟪v k, t₁ k⟫ : ℝ) : ℂ) * Complex.I)
  let t₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t .t, t .s]
  let f₃ : EuclideanSpace ℝ (Fin 2) → ℂ := fun w ↦
    Complex.exp (((⟪w, t₀⟫ : ℝ) : ℂ) * Complex.I)
  have hinner : ∀ z : BlockSpace n,
      Complex.exp (((⟪assembleBasisCLM n z, t⟫ : ℝ) : ℂ) * Complex.I) =
        f₁ z.1 * (f₂ z.2.1 * f₃ z.2.2) := fun z ↦ by
    have hsum : ⟪assembleBasisCLM n z, t⟫ =
        (∑ p : TklIdx n, z.1 p * t (.tkl p)) +
          (∑ k : Fin n, ⟪z.2.1 k, t₁ k⟫) + ⟪z.2.2, t₀⟫ := by
      rw [PiLp.inner_apply, sum_basisIdx]
      have ha : ∀ p : TklIdx n,
          inner ℝ (assembleBasisCLM n z (.tkl p)) (t (.tkl p)) = z.1 p * t (.tkl p) :=
        fun p ↦ mul_comm _ _
      have hb : ∀ k : Fin n,
          inner ℝ (assembleBasisCLM n z (.tk k)) (t (.tk k)) +
            inner ℝ (assembleBasisCLM n z (.sk k)) (t (.sk k)) =
            ⟪z.2.1 k, t₁ k⟫ := fun k ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        rfl
      have hc : inner ℝ (assembleBasisCLM n z .t) (t .t) +
          inner ℝ (assembleBasisCLM n z .s) (t .s) = ⟪z.2.2, t₀⟫ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        rfl
      rw [Finset.sum_congr rfl fun p _ ↦ ha p, Finset.sum_congr rfl fun k _ ↦ hb k, hc]
    rw [hsum]
    simp only [f₁, f₂, f₃, Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul,
      Complex.exp_add, Complex.exp_sum, mul_assoc]
  simp_rw [hinner]
  unfold blockGaussianMeasure
  rw [integral_prod_mul (μ := Measure.pi fun _ : TklIdx n ↦ gaussianReal 0 v₂)
      (ν := (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀))
      f₁ (fun y ↦ f₂ y.1 * f₃ y.2),
    integral_prod_mul (μ := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁)
      (ν := multivariateGaussian 0 S₀) f₂ f₃]
  have hint₁ : (∫ u, f₁ u ∂Measure.pi fun _ : TklIdx n ↦ gaussianReal 0 v₂) =
      Complex.exp (-((∑ p : TklIdx n, (v₂ : ℝ) * (t (.tkl p)) ^ 2 : ℝ) : ℂ) / 2) := by
    dsimp only [f₁]
    rw [integral_fintype_prod_eq_prod (f := fun (p : TklIdx n) (x : ℝ) ↦
      Complex.exp (((x * t (.tkl p) : ℝ) : ℂ) * Complex.I))]
    have hcf : ∀ p : TklIdx n,
        (∫ x : ℝ, Complex.exp (((x * t (.tkl p) : ℝ) : ℂ) * Complex.I)
            ∂gaussianReal 0 v₂) =
          Complex.exp (-(((v₂ : ℝ) * (t (.tkl p)) ^ 2 : ℝ) : ℂ) / 2) := fun p ↦ by
      have h1 : (fun x : ℝ ↦ Complex.exp (((x * t (.tkl p) : ℝ) : ℂ) * Complex.I)) =
          fun x : ℝ ↦ Complex.exp ((t (.tkl p) : ℂ) * (x : ℂ) * Complex.I) := by
        ext x; push_cast; ring_nf
      rw [h1, ← charFun_apply_real, charFun_gaussianReal]
      simp [neg_div]
    simp_rw [hcf, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
      Complex.ofReal_sum]
  have hint₂ : (∫ v, f₂ v ∂Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁) =
      Complex.exp
        (-((∑ k : Fin n, ![t (.tk k), t (.sk k)] ⬝ᵥ (S₁ *ᵥ ![t (.tk k), t (.sk k)]) : ℝ) : ℂ) /
          2) := by
    dsimp only [f₂]
    rw [integral_fintype_prod_eq_prod (f := fun (k : Fin n) (y : EuclideanSpace ℝ (Fin 2)) ↦
      Complex.exp (((⟪y, t₁ k⟫ : ℝ) : ℂ) * Complex.I))]
    have hcf : ∀ k : Fin n,
        (∫ y : EuclideanSpace ℝ (Fin 2), Complex.exp (((⟪y, t₁ k⟫ : ℝ) : ℂ) * Complex.I)
            ∂multivariateGaussian 0 S₁) =
          Complex.exp
            (-((![t (.tk k), t (.sk k)] ⬝ᵥ (S₁ *ᵥ ![t (.tk k), t (.sk k)]) : ℝ) : ℂ) / 2) :=
      fun k ↦ by
        rw [← charFun_apply, charFun_multivariateGaussian hS₁]
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, t₁]
        congr 1
        simp [dotProduct, Fin.sum_univ_two]
        ring
    simp_rw [hcf, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
      Complex.ofReal_sum]
  have hint₃ : (∫ w, f₃ w ∂multivariateGaussian 0 S₀) =
      Complex.exp (-((![t .t, t .s] ⬝ᵥ (S₀ *ᵥ ![t .t, t .s]) : ℝ) : ℂ) / 2) := by
    dsimp only [f₃]
    rw [← charFun_apply, charFun_multivariateGaussian hS₀]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, t₀]
    congr 1
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [hint₁, hint₂, hint₃, ← Complex.exp_add, ← Complex.exp_add, charFun_multivariateGaussian hM]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  rw [dotProduct_mulVec_blockBasisMatrix]
  push_cast
  ring

private lemma integral_prod_pow_multivariateGaussian_blockBasisMatrix {n : ℕ} (v₂ : ℝ≥0)
    {S₁ S₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef) (m : BasisIdx n → ℕ) :
    ∫ x : EuclideanSpace ℝ (BasisIdx n), (∏ idx : BasisIdx n, x idx ^ m idx)
        ∂(multivariateGaussian 0 (blockBasisMatrix n (v₂ : ℝ) S₁ S₀)) =
      (∏ p : TklIdx n, stdGaussianMoment (m (.tkl p)) * Real.sqrt (v₂ : ℝ) ^ m (.tkl p)) *
        (∏ k : Fin n, bivarGaussianMoment S₁ (m (.tk k), m (.sk k))) *
        bivarGaussianMoment S₀ (m .t, m .s) := by
  have hprob₁ : IsProbabilityMeasure (Measure.pi fun _ : TklIdx n ↦ gaussianReal 0 v₂) :=
    Measure.pi.instIsProbabilityMeasure _
  have hprob₂ : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁) :=
    Measure.pi.instIsProbabilityMeasure _
  have hprob₃ : IsProbabilityMeasure (multivariateGaussian 0 S₀) := inferInstance
  have hprob₂₃ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁).prod
        (multivariateGaussian 0 S₀)) :=
    Measure.prod.instIsProbabilityMeasure _ _
  rw [← map_assembleBasisCLM_blockGaussianMeasure v₂ hS₁ hS₀,
    integral_map (assembleBasisCLM n).measurable.aemeasurable (by fun_prop)]
  have hprod : ∀ z : BlockSpace n,
      (∏ idx : BasisIdx n, assembleBasisCLM n z idx ^ m idx) =
        (∏ p : TklIdx n, z.1 p ^ m (.tkl p)) *
          ((∏ k : Fin n, (z.2.1 k 0 ^ m (.tk k) * z.2.1 k 1 ^ m (.sk k))) *
            (z.2.2 0 ^ m .t * z.2.2 1 ^ m .s)) := fun z ↦ by
    rw [prod_basisIdx, mul_assoc]
    rfl
  simp_rw [hprod]
  unfold blockGaussianMeasure
  rw [integral_prod_mul (μ := Measure.pi fun _ : TklIdx n ↦ gaussianReal 0 v₂)
      (ν := (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀))
      (fun u : TklIdx n → ℝ ↦ ∏ p : TklIdx n, u p ^ m (.tkl p))
      (fun y : (Fin n → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) ↦
        (∏ k : Fin n, (y.1 k 0 ^ m (.tk k) * y.1 k 1 ^ m (.sk k))) *
          (y.2 0 ^ m .t * y.2 1 ^ m .s)),
    integral_prod_mul (μ := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S₁)
      (ν := multivariateGaussian 0 S₀)
      (fun v : Fin n → EuclideanSpace ℝ (Fin 2) ↦
        ∏ k : Fin n, (v k 0 ^ m (.tk k) * v k 1 ^ m (.sk k)))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ m .t * w 1 ^ m .s),
    integral_fintype_prod_eq_prod (f := fun (p : TklIdx n) (x : ℝ) ↦ x ^ m (.tkl p)),
    integral_fintype_prod_eq_prod
      (f := fun (k : Fin n) (x : EuclideanSpace ℝ (Fin 2)) ↦
        x 0 ^ m (.tk k) * x 1 ^ m (.sk k)),
    ← mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact integral_pow_gaussianReal_zero v₂.2 (m (.tkl p))

/-- Mixed-moment block factorization for `multivariateGaussian 0 (basisCovMatrix S n β D h)`:
in the high-temperature regime `0 ≤ β < betaPrime S` with positive-semidefinite `sigma0Matrix`,
every monomial expectation factorizes into independent univariate Gaussian moments for `T_{k, l}`
and bivariate Gaussian moments for `(T_k, S_k)` and `(T, S)`. -/
theorem integral_prod_pow_multivariateGaussian_basisCovMatrix {S n : ℕ} {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef)
    (m : BasisIdx n → ℕ) :
    ∫ x : EuclideanSpace ℝ (BasisIdx n), (∏ idx : BasisIdx n, x idx ^ m idx)
        ∂(multivariateGaussian 0 (basisCovMatrix S n β D h)) =
      (∏ p : {p : Fin n × Fin n // p.1 < p.2},
          stdGaussianMoment (m (.tkl p)) * Real.sqrt (varA2 S β D h) ^ m (.tkl p)) *
        (∏ k : Fin n, bivarGaussianMoment (sigma1Matrix S β D h) (m (.tk k), m (.sk k))) *
        bivarGaussianMoment (sigma0Matrix S β D h) (m .t, m .s) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  rw [basisCovMatrix_eq_blockBasisMatrix]
  exact integral_prod_pow_multivariateGaussian_blockBasisMatrix
    ⟨varA2 S β D h, varA2_nonneg S D h hβ0 hβ'⟩ (posSemidef_sigma1Matrix S D h hβ0 hβ') h0 m

/-- Finite-$N$ scaled mixed-moment block factorization for
`multivariateGaussian 0 (scaledBasisCovMatrix S n β D h N)` when `1 ≤ N` and
`0 ≤ β < betaPrime S`. -/
theorem integral_prod_pow_multivariateGaussian_scaledBasisCovMatrix {S n : ℕ} {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef)
    {N : ℕ} (hN : 1 ≤ N) (m : BasisIdx n → ℕ) :
    ∫ x : EuclideanSpace ℝ (BasisIdx n), (∏ idx : BasisIdx n, x idx ^ m idx)
        ∂(multivariateGaussian 0 (scaledBasisCovMatrix S n β D h N)) =
      (∏ p : {p : Fin n × Fin n // p.1 < p.2},
          stdGaussianMoment (m (.tkl p)) * Real.sqrt (scaledVarA2 N S β D h) ^ m (.tkl p)) *
        (∏ k : Fin n,
          bivarGaussianMoment ((1 / (N : ℝ)) • sigma1Matrix S β D h) (m (.tk k), m (.sk k))) *
        bivarGaussianMoment ((1 / (N : ℝ)) • sigma0Matrix S β D h) (m .t, m .s) := by
  have hβ' : β < betaTilde S := hβ.trans_le (betaPrime_le_betaTilde S)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have h1N : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one hN_pos.le
  have hv₂ : 0 ≤ scaledVarA2 N S β D h := by
    rw [scaledVarA2_def]
    exact div_nonneg (varA2_nonneg S D h hβ0 hβ') hN_pos.le
  rw [scaledBasisCovMatrix_eq_blockBasisMatrix]
  exact integral_prod_pow_multivariateGaussian_blockBasisMatrix ⟨scaledVarA2 N S β D h, hv₂⟩
    ((posSemidef_sigma1Matrix S D h hβ0 hβ').smul h1N) (h0.smul h1N) m

/-! ### 3. Overlap Covariance Matrix and Linear Pushforward from Talagrand Basis -/

/-- Asymptotic $N$-rescaled overlap covariance matrix (`\label{thm:main}`, lines 218–222 with
`covC0` repaired) indexed by `ReplicaPairs n`:
- if `|p| = |q| = 2`: `varA2 * δ(|p ∩ q| = 2) + |p ∩ q| * varA1 + varA0`,
- if `|p| = |q| = 1`: `varB1 * δ(|p ∩ q| = 1) + varB0`,
- otherwise (`|p| ≠ |q|`): `covC1 * δ(|p ∩ q| = 1) + covC0`. -/
noncomputable def overlapCovMatrix (S n : ℕ) (β D h : ℝ) :
    Matrix (ReplicaPairs n) (ReplicaPairs n) ℝ :=
  Matrix.of fun p q ↦
    if p.support.card = 2 ∧ q.support.card = 2 then
      (if p.interCard q = 2 then varA2 S β D h else 0) +
        (p.interCard q : ℝ) * varA1 S β D h + varA0 S β D h
    else if p.support.card = 1 ∧ q.support.card = 1 then
      (if p.interCard q = 1 then varB1 S β D h else 0) + varB0 S β D h
    else
      (if p.interCard q = 1 then covC1 S β D h else 0) + covC0 S β D h

theorem overlapCovMatrix_def (S n : ℕ) (β D h : ℝ) :
    overlapCovMatrix S n β D h =
      Matrix.of fun p q ↦
        if p.support.card = 2 ∧ q.support.card = 2 then
          (if p.interCard q = 2 then varA2 S β D h else 0) +
            (p.interCard q : ℝ) * varA1 S β D h + varA0 S β D h
        else if p.support.card = 1 ∧ q.support.card = 1 then
          (if p.interCard q = 1 then varB1 S β D h else 0) + varB0 S β D h
        else
          (if p.interCard q = 1 then covC1 S β D h else 0) + covC0 S β D h := rfl

@[simp, grind =]
theorem overlapCovMatrix_apply (S n : ℕ) (β D h : ℝ) (p q : ReplicaPairs n) :
    overlapCovMatrix S n β D h p q =
      if p.support.card = 2 ∧ q.support.card = 2 then
        (if p.interCard q = 2 then varA2 S β D h else 0) +
          (p.interCard q : ℝ) * varA1 S β D h + varA0 S β D h
      else if p.support.card = 1 ∧ q.support.card = 1 then
        (if p.interCard q = 1 then varB1 S β D h else 0) + varB0 S β D h
      else
        (if p.interCard q = 1 then covC1 S β D h else 0) + covC0 S β D h := rfl

/-- Finite-$N$ overlap covariance matrix $(1 / N) \cdot \Sigma_{\mathrm{overlap}}$ on
`ReplicaPairs n`. -/
noncomputable def scaledOverlapCovMatrix (S n : ℕ) (β D h : ℝ) (N : ℕ) :
    Matrix (ReplicaPairs n) (ReplicaPairs n) ℝ :=
  (1 / (N : ℝ)) • overlapCovMatrix S n β D h

theorem scaledOverlapCovMatrix_def (S n : ℕ) (β D h : ℝ) (N : ℕ) :
    scaledOverlapCovMatrix S n β D h N = (1 / (N : ℝ)) • overlapCovMatrix S n β D h := rfl

@[simp, grind =]
theorem scaledOverlapCovMatrix_apply (S n : ℕ) (β D h : ℝ) (N : ℕ) (p q : ReplicaPairs n) :
    scaledOverlapCovMatrix S n β D h N p q =
      (1 / (N : ℝ)) * overlapCovMatrix S n β D h p q := rfl

private lemma interCard_comm {n : ℕ} (p q : ReplicaPairs n) :
    p.interCard q = q.interCard p := by
  change (p.support ∩ q.support).card = (q.support ∩ p.support).card
  rw [Finset.inter_comm]

/-- Symmetry of the asymptotic overlap covariance matrix `overlapCovMatrix`. -/
theorem isSymm_overlapCovMatrix (S n : ℕ) (β D h : ℝ) :
    (overlapCovMatrix S n β D h).IsSymm :=
  Matrix.IsSymm.ext fun p q ↦ by
    simp only [overlapCovMatrix_apply]
    rw [interCard_comm q p]
    by_cases hp1 : p.support.card = 1 <;> by_cases hp2 : p.support.card = 2 <;>
      by_cases hq1 : q.support.card = 1 <;> by_cases hq2 : q.support.card = 2 <;>
      simp [hp1, hp2, hq1, hq2]

/-- Matrix representing the linear basis-to-overlap map `basisToOverlapCLM n` in the canonical
bases of `BasisIdx n` and `ReplicaPairs n`. -/
def basisToOverlapMatrix (n : ℕ) : Matrix (ReplicaPairs n) (BasisIdx n) ℝ :=
  Matrix.of fun p X ↦
    if hp : p.fst = p.snd then
      match X with
      | .sk k => if k = p.fst then 1 else 0
      | .s => 1
      | _ => 0
    else
      match X with
      | .tkl q => if q = ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩ then 1 else 0
      | .tk k => (if k = p.fst then 1 else 0) + (if k = p.snd then 1 else 0)
      | .t => 1
      | _ => 0

theorem basisToOverlapMatrix_def (n : ℕ) :
    basisToOverlapMatrix n =
      Matrix.of fun p X ↦
        if hp : p.fst = p.snd then
          match X with
          | .sk k => if k = p.fst then 1 else 0
          | .s => 1
          | _ => 0
        else
          match X with
          | .tkl q => if q = ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩ then 1 else 0
          | .tk k => (if k = p.fst then 1 else 0) + (if k = p.snd then 1 else 0)
          | .t => 1
          | _ => 0 := rfl

/-- Underlying linear map of `basisToOverlapCLM`. -/
def basisToOverlapLin (n : ℕ) :
    EuclideanSpace ℝ (BasisIdx n) →ₗ[ℝ] EuclideanSpace ℝ (ReplicaPairs n) where
  toFun x := WithLp.toLp 2 fun p : ReplicaPairs n ↦
    if hp : p.fst = p.snd then x (.sk p.fst) + x .s
    else x (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) + x (.tk p.fst) + x (.tk p.snd) + x .t
  map_add' x y := by
    ext p
    by_cases hp : p.fst = p.snd <;> simp [hp] <;> ring
  map_smul' c x := by
    ext p
    by_cases hp : p.fst = p.snd <;> simp [hp] <;> ring

/-- Continuous linear map `EuclideanSpace ℝ (BasisIdx n) →L[ℝ] EuclideanSpace ℝ (ReplicaPairs n)`
assembling centered (self-)overlaps from the Talagrand basis (`\label{def:expand}`,
lines 385–388):
- for `p.fst = p.snd`: `x (.sk p.fst) + x .s`,
- for `p.fst < p.snd`: `x (.tkl ⟨(p.fst, p.snd), _⟩) + x (.tk p.fst) + x (.tk p.snd) + x .t`. -/
noncomputable def basisToOverlapCLM (n : ℕ) :
    EuclideanSpace ℝ (BasisIdx n) →L[ℝ] EuclideanSpace ℝ (ReplicaPairs n) :=
  (basisToOverlapLin n).toContinuousLinearMap

theorem basisToOverlapCLM_def (n : ℕ) :
    basisToOverlapCLM n = (basisToOverlapLin n).toContinuousLinearMap := rfl

@[simp, grind =]
theorem basisToOverlapCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (BasisIdx n))
    (p : ReplicaPairs n) :
    basisToOverlapCLM n x p =
      if hp : p.fst = p.snd then x (.sk p.fst) + x .s
      else x (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) +
        x (.tk p.fst) + x (.tk p.snd) + x .t := rfl

private lemma basisToOverlapCLM_eq_toEuclideanLin (n : ℕ) :
    ⇑(basisToOverlapCLM n) = ⇑((basisToOverlapMatrix n).toEuclideanLin) := by
  ext x p
  change basisToOverlapCLM n x p =
    ∑ X : BasisIdx n, basisToOverlapMatrix n p X * x X
  rw [basisToOverlapCLM_apply, sum_basisIdx]
  by_cases hp : p.fst = p.snd
  · simp [basisToOverlapMatrix, hp]
  · simp only [basisToOverlapMatrix, hp, dite_false, of_apply, zero_mul, add_zero, ite_mul,
      one_mul, add_mul, Finset.sum_add_distrib]
    have hf : ∀ a : Fin n, (∑ k : Fin n, if k = a then x (.tk k) else 0) = x (.tk a) :=
      fun a ↦ by simp
    have ht : (∑ q : TklIdx n, if q = ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩ then x (.tkl q)
        else 0) = x (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) := by simp
    rw [hf p.fst, hf p.snd, ht]
    ring

/-- Pointwise spin-glass overlap bridge (`\label{def:expand}`): applying `basisToOverlapCLM n` to
the Talagrand basis evaluation `basisEvalGen β D h p₀ q₀ · g σ` yields the centered overlap array
`overlap pair.fst pair.snd σ - targetOverlapGen p₀ q₀ pair.fst pair.snd`. -/
theorem basisToOverlapCLM_basisEvalGen {N S n : ℕ} (β D h p₀ q₀ : ℝ) (g : Disorder N)
    (σ : Fin n → Config N S) (pair : ReplicaPairs n) :
    basisToOverlapCLM n (WithLp.toLp 2 fun idx ↦ basisEvalGen β D h p₀ q₀ idx g σ) pair =
      overlap pair.fst pair.snd σ - targetOverlapGen p₀ q₀ pair.fst pair.snd := by
  rw [basisToOverlapCLM_apply]
  split_ifs with hp
  · have hself := selfOverlap_sub_eq_basis (N := N) (S := S) β D h p₀ pair.fst g σ
    simpa [hp] using hself.symm
  · have hov := overlap_sub_eq_basis (N := N) (S := S) β D h q₀ pair.fst pair.snd g σ
    simpa [hp] using hov.symm

private lemma interCard_eq_of_self_self {n : ℕ} {p q : ReplicaPairs n}
    (hp : p.fst = p.snd) (hq : q.fst = q.snd) :
    p.interCard q = if p.fst = q.fst then 1 else 0 := by
  change ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)).card = _
  rw [hp, hq, Finset.pair_eq_singleton, Finset.pair_eq_singleton]
  by_cases h : p.snd = q.snd
  · simp [h]
  · simp [h]

private lemma interCard_eq_of_self_ne {n : ℕ} {p q : ReplicaPairs n}
    (hp : p.fst = p.snd) (hq : q.fst ≠ q.snd) :
    p.interCard q = (if p.fst = q.fst then 1 else 0) + (if p.fst = q.snd then 1 else 0) := by
  change ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)).card = _
  rw [hp, Finset.pair_eq_singleton]
  by_cases h1 : p.snd = q.fst
  · have h2 : p.snd ≠ q.snd := fun h2 ↦ hq (h1.symm.trans h2)
    have hinter : ({p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.snd} := by
      ext x; simp [h1]
    rw [hinter]
    simp [h1, hq]
  · by_cases h2 : p.snd = q.snd
    · have hinter : ({p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.snd} := by
        ext x; simp [h2]
      rw [hinter]
      simp [h2, hq.symm]
    · have hinter : ({p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = ∅ := by
        ext x; simp [h1, h2]
      rw [hinter]
      simp [h1, h2]

private lemma interCard_eq_of_ne_ne {n : ℕ} {p q : ReplicaPairs n}
    (hp : p.fst ≠ p.snd) (hq : q.fst ≠ q.snd) :
    p.interCard q =
      (if p.fst = q.fst then 1 else 0) + (if p.fst = q.snd then 1 else 0) +
        ((if p.snd = q.fst then 1 else 0) + (if p.snd = q.snd then 1 else 0)) := by
  change ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)).card = _
  by_cases a : p.fst = q.fst <;> by_cases b : p.fst = q.snd <;>
    by_cases c : p.snd = q.fst <;> by_cases d : p.snd = q.snd
  all_goals
    try exact False.elim (hq (a.symm.trans b))
    try exact False.elim (hq (c.symm.trans d))
    try exact False.elim (hp (a.trans c.symm))
    try exact False.elim (hp (b.trans d.symm))
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.fst, p.snd} := by
      ext x; simp [a, d]
    rw [hinter, Finset.card_pair hp]
    simp [a, d, Ne.symm hq, hq]
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.fst} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim id (fun hxs ↦ by rw [hxs] at hx2; tauto),
        fun hx ↦ ⟨Or.inl hx, Or.inl (hx.trans a)⟩⟩
    rw [hinter]
    simp [a, c, d, hq]
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.fst, p.snd} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rcases h with rfl | rfl
      · exact Or.inr b
      · exact Or.inl c
    rw [hinter, Finset.card_pair hp]
    simp [b, c, Ne.symm hq, hq]
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.fst} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim id (fun hxs ↦ by rw [hxs] at hx2; tauto),
        fun hx ↦ ⟨Or.inl hx, Or.inr (hx.trans b)⟩⟩
    rw [hinter]
    simp [b, c, d, Ne.symm hq]
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.snd} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim (fun hxf ↦ by rw [hxf] at hx2; tauto) id,
        fun hx ↦ ⟨Or.inr hx, Or.inl (hx.trans c)⟩⟩
    rw [hinter]
    simp [a, b, c, hq]
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = {p.snd} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx1, hx2⟩ ↦ hx1.elim (fun hxf ↦ by rw [hxf] at hx2; tauto) id,
        fun hx ↦ ⟨Or.inr hx, Or.inr (hx.trans d)⟩⟩
    rw [hinter]
    simp [a, b, d, Ne.symm hq]
  · have hinter : ({p.fst, p.snd} ∩ {q.fst, q.snd} : Finset (Fin n)) = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      intro hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with hq1 | hq2 <;> tauto
    rw [hinter]
    simp [a, b, c, d]

private lemma interCard_eq_two_iff_of_ne {n : ℕ} {p q : ReplicaPairs n}
    (hp : p.fst ≠ p.snd) (hq : q.fst ≠ q.snd) :
    p.interCard q = 2 ↔ p = q := by
  constructor
  · intro hc
    have hlt_p : p.fst < p.snd := lt_of_le_of_ne p.2 hp
    have hlt_q : q.fst < q.snd := lt_of_le_of_ne q.2 hq
    have hsub : p.support ⊆ q.support := by
      have hle : p.support.card ≤ (p.support ∩ q.support).card := by
        rw [p.card_support_eq_two_iff.mpr hp]; exact hc.ge
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle).symm ▸
        Finset.inter_subset_right
    have h1 : p.fst = q.fst ∧ p.snd = q.snd := by
      have hp1 : p.fst ∈ q.support := hsub (Finset.mem_insert_self _ _)
      have hp2 : p.snd ∈ q.support := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      change p.fst ∈ ({q.fst, q.snd} : Finset (Fin n)) at hp1
      change p.snd ∈ ({q.fst, q.snd} : Finset (Fin n)) at hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with a | b <;> rcases hp2 with c | d
      · exact False.elim (hp (a.trans c.symm))
      · exact ⟨a, d⟩
      · have hlt' : q.snd < q.fst := by rw [← b, ← c]; exact hlt_p
        exact False.elim (lt_asymm hlt_q hlt')
      · exact False.elim (hp (b.trans d.symm))
    exact Subtype.ext (Prod.ext h1.1 h1.2)
  · rintro rfl
    change ({p.fst, p.snd} ∩ {p.fst, p.snd} : Finset (Fin n)).card = 2
    rw [Finset.inter_self, Finset.card_pair hp]

private lemma sum_basisToOverlap_self {n : ℕ} (S : ℕ) (β D h : ℝ) {p : ReplicaPairs n}
    (hp : p.fst = p.snd) (X : BasisIdx n) :
    (∑ Y : BasisIdx n, basisToOverlapMatrix n p Y * basisCovMatrix S n β D h Y X) =
      basisCovMatrix S n β D h (.sk p.fst) X + basisCovMatrix S n β D h .s X := by
  rw [sum_basisIdx]
  simp [basisToOverlapMatrix, hp]

private lemma sum_basisToOverlap_ne {n : ℕ} (S : ℕ) (β D h : ℝ) {p : ReplicaPairs n}
    (hp : p.fst ≠ p.snd) (X : BasisIdx n) :
    (∑ Y : BasisIdx n, basisToOverlapMatrix n p Y * basisCovMatrix S n β D h Y X) =
      basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) X +
        basisCovMatrix S n β D h (.tk p.fst) X +
        basisCovMatrix S n β D h (.tk p.snd) X +
        basisCovMatrix S n β D h .t X := by
  rw [sum_basisIdx]
  simp only [basisToOverlapMatrix, hp, dite_false, of_apply, zero_mul, add_zero, ite_mul,
    one_mul, add_mul, Finset.sum_add_distrib]
  have hf : ∀ a : Fin n,
      (∑ k : Fin n, if k = a then basisCovMatrix S n β D h (.tk k) X else 0) =
        basisCovMatrix S n β D h (.tk a) X := fun a ↦ by simp
  have ht : (∑ q : TklIdx n,
      if q = ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩ then basisCovMatrix S n β D h (.tkl q) X
      else 0) = basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) X := by
    simp
  rw [hf p.fst, hf p.snd, ht]
  ring

/-- Matrix congruence identity
$\Sigma_{\mathrm{overlap}} = L \, \Sigma_{\mathrm{basis}} \, L^{\mathsf{T}}$ relating
`overlapCovMatrix` and `basisCovMatrix` via `basisToOverlapMatrix`. -/
theorem basisToOverlapMatrix_mul_basisCovMatrix_mul_transpose (S n : ℕ) (β D h : ℝ) :
    basisToOverlapMatrix n * basisCovMatrix S n β D h * (basisToOverlapMatrix n).transpose =
      overlapCovMatrix S n β D h := by
  ext p q
  rw [Matrix.mul_apply]
  have hrow : ∀ X : BasisIdx n,
      (basisToOverlapMatrix n * basisCovMatrix S n β D h) p X =
        ∑ Y : BasisIdx n, basisToOverlapMatrix n p Y * basisCovMatrix S n β D h Y X :=
    fun X ↦ by rw [Matrix.mul_apply]
  simp_rw [hrow, Matrix.transpose_apply]
  by_cases hp : p.fst = p.snd <;> by_cases hq : q.fst = q.snd
  · -- Case 1: both self-overlaps
    have hp_card : p.support.card = 1 := p.card_support_eq_one_iff.mpr hp
    have hq_card : q.support.card = 1 := q.card_support_eq_one_iff.mpr hq
    have hRHS : overlapCovMatrix S n β D h p q =
        (if p.fst = q.fst then varB1 S β D h else 0) + varB0 S β D h := by
      simp [overlapCovMatrix_apply, hp_card, hq_card, interCard_eq_of_self_self hp hq]
    rw [hRHS, sum_basisIdx]
    simp_rw [sum_basisToOverlap_self S β D h hp]
    simp [basisToOverlapMatrix, basisCovMatrix_def, hq]
  · -- Case 2: p self-overlap, q distinct overlap
    have hp_card : p.support.card = 1 := p.card_support_eq_one_iff.mpr hp
    have hq_card : q.support.card = 2 := q.card_support_eq_two_iff.mpr hq
    have hic := interCard_eq_of_self_ne hp hq
    have hic_one : p.interCard q = 1 ↔ p.fst = q.fst ∨ p.fst = q.snd := by
      rw [hic]
      by_cases h1 : p.fst = q.fst <;> by_cases h2 : p.fst = q.snd
      · exact False.elim (hq (h1.symm.trans h2))
      · simp [h1, hq]
      · simp [h2, Ne.symm hq]
      · simp [h1, h2]
    have hRHS : overlapCovMatrix S n β D h p q =
        (if p.fst = q.fst ∨ p.fst = q.snd then covC1 S β D h else 0) + covC0 S β D h := by
      simp [overlapCovMatrix_apply, hp_card, hq_card, hic_one]
    rw [hRHS, sum_basisIdx]
    simp_rw [sum_basisToOverlap_self S β D h hp]
    have htk :
        (∑ k : Fin n,
            ((basisCovMatrix S n β D h (.sk p.fst) (.tk k) + basisCovMatrix S n β D h .s (.tk k)) *
                basisToOverlapMatrix n q (.tk k) +
              (basisCovMatrix S n β D h (.sk p.fst) (.sk k) + basisCovMatrix S n β D h .s (.sk k)) *
                basisToOverlapMatrix n q (.sk k))) =
          if p.fst = q.fst ∨ p.fst = q.snd then covC1 S β D h else 0 := by
      simp only [basisCovMatrix_def, basisToOverlapMatrix, hq, dite_false, of_apply,
        add_zero, mul_zero]
      have hs : ∀ a : Fin n,
          (∑ k : Fin n, (if p.fst = k then covC1 S β D h else 0) * if k = a then 1 else 0) =
            if p.fst = a then covC1 S β D h else 0 := fun a ↦ by
        simp [Finset.sum_ite_eq']
      simp_rw [mul_add, Finset.sum_add_distrib, hs]
      by_cases h1 : p.fst = q.fst <;> by_cases h2 : p.fst = q.snd
      · exact False.elim (hq (h1.symm.trans h2))
      · simp [h1, hq]
      · simp [h2, Ne.symm hq]
      · simp [h1, h2]
    have hrest :
        (∑ r : TklIdx n,
            (basisCovMatrix S n β D h (.sk p.fst) (.tkl r) +
                basisCovMatrix S n β D h .s (.tkl r)) *
              basisToOverlapMatrix n q (.tkl r)) = 0 ∧
          (basisCovMatrix S n β D h (.sk p.fst) .t + basisCovMatrix S n β D h .s .t) *
              basisToOverlapMatrix n q .t +
            (basisCovMatrix S n β D h (.sk p.fst) .s + basisCovMatrix S n β D h .s .s) *
              basisToOverlapMatrix n q .s =
            covC0 S β D h := by
      constructor <;> simp [basisCovMatrix_def, basisToOverlapMatrix, hq]
    rw [hrest.1, zero_add, htk, hrest.2]
  · -- Case 3: p distinct overlap, q self-overlap
    have hp_card : p.support.card = 2 := p.card_support_eq_two_iff.mpr hp
    have hq_card : q.support.card = 1 := q.card_support_eq_one_iff.mpr hq
    have hic := interCard_comm p q ▸ interCard_eq_of_self_ne hq hp
    have hic_one : p.interCard q = 1 ↔ q.fst = p.fst ∨ q.fst = p.snd := by
      rw [hic]
      by_cases h1 : q.fst = p.fst <;> by_cases h2 : q.fst = p.snd
      · exact False.elim (hp (h1.symm.trans h2))
      · simp [h1, hp]
      · simp [h2, Ne.symm hp]
      · simp [h1, h2]
    have hRHS : overlapCovMatrix S n β D h p q =
        (if q.fst = p.fst ∨ q.fst = p.snd then covC1 S β D h else 0) + covC0 S β D h := by
      simp [overlapCovMatrix_apply, hp_card, hq_card, hic_one]
    rw [hRHS, sum_basisIdx]
    simp_rw [sum_basisToOverlap_ne S β D h hp]
    simp only [basisCovMatrix_def, basisToOverlapMatrix, hq, dite_true, of_apply, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, mul_one]
    have hs : ∀ a : Fin n,
        (∑ k : Fin n,
            (if a = k then covC1 S β D h else 0) * if k = q.snd then (1 : ℝ) else 0) =
          if a = q.snd then covC1 S β D h else 0 := fun a ↦ by
      simp [Finset.sum_ite_eq']
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hs p.fst, hs p.snd, ← hq]
    by_cases h1 : q.fst = p.fst <;> by_cases h2 : q.fst = p.snd
    · exact False.elim (hp (h1.symm.trans h2))
    · simp [h1.symm, Ne.symm h2]
    · simp [Ne.symm h1, h2.symm]
    · simp [Ne.symm h1, Ne.symm h2, h1, h2]
  · -- Case 4: both distinct overlaps
    have hp_card : p.support.card = 2 := p.card_support_eq_two_iff.mpr hp
    have hq_card : q.support.card = 2 := q.card_support_eq_two_iff.mpr hq
    have hic := interCard_eq_of_ne_ne hp hq
    have h2 : p.interCard q = 2 ↔ p = q := interCard_eq_two_iff_of_ne hp hq
    have hpq_iff : (⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩ : TklIdx n) =
        ⟨(q.fst, q.snd), lt_of_le_of_ne q.2 hq⟩ ↔ p = q :=
      ⟨fun h0 ↦ Subtype.ext (congrArg (fun x : TklIdx n ↦ x.1) h0),
        fun h0 ↦ Subtype.ext (congrArg (fun x : ReplicaPairs n ↦ x.1) h0)⟩
    have hRHS : overlapCovMatrix S n β D h p q =
        (if p = q then varA2 S β D h else 0) +
          ((if p.fst = q.fst then (1 : ℝ) else 0) + (if p.fst = q.snd then 1 else 0) +
            ((if p.snd = q.fst then 1 else 0) + (if p.snd = q.snd then 1 else 0))) *
            varA1 S β D h + varA0 S β D h := by
      simp only [overlapCovMatrix_apply, hp_card, hq_card, and_self, ↓reduceIte]
      have hite : (if p.interCard q = 2 then varA2 S β D h else 0) =
          if p = q then varA2 S β D h else 0 := by simp [h2]
      rw [hite, hic]
      push_cast
      ring
    rw [hRHS, sum_basisIdx]
    simp_rw [sum_basisToOverlap_ne S β D h hp]
    have htkl :
        (∑ r : TklIdx n,
            (basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) (.tkl r) +
              basisCovMatrix S n β D h (.tk p.fst) (.tkl r) +
              basisCovMatrix S n β D h (.tk p.snd) (.tkl r) +
              basisCovMatrix S n β D h .t (.tkl r)) *
              basisToOverlapMatrix n q (.tkl r)) =
          if p = q then varA2 S β D h else 0 := by
      simp [basisCovMatrix_def, basisToOverlapMatrix, hq, hpq_iff]
    have htk :
        (∑ k : Fin n,
            ((basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) (.tk k) +
                basisCovMatrix S n β D h (.tk p.fst) (.tk k) +
                basisCovMatrix S n β D h (.tk p.snd) (.tk k) +
                basisCovMatrix S n β D h .t (.tk k)) *
                basisToOverlapMatrix n q (.tk k) +
              (basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) (.sk k) +
                basisCovMatrix S n β D h (.tk p.fst) (.sk k) +
                basisCovMatrix S n β D h (.tk p.snd) (.sk k) +
                basisCovMatrix S n β D h .t (.sk k)) *
                basisToOverlapMatrix n q (.sk k))) =
          ((if p.fst = q.fst then (1 : ℝ) else 0) + (if p.fst = q.snd then 1 else 0) +
            ((if p.snd = q.fst then 1 else 0) + (if p.snd = q.snd then 1 else 0))) *
            varA1 S β D h := by
      simp only [basisCovMatrix_def, basisToOverlapMatrix, hq, dite_false, of_apply,
        add_zero, zero_add, mul_zero, mul_add, add_mul, Finset.sum_add_distrib]
      have hs1 : ∀ a b : Fin n,
          (∑ k : Fin n, (if a = k then varA1 S β D h else 0) * if k = b then (1 : ℝ) else 0) =
            if a = b then varA1 S β D h else 0 := fun a b ↦ by
        simp [Finset.sum_ite_eq']
      rw [hs1 p.fst q.fst, hs1 p.snd q.fst, hs1 p.fst q.snd, hs1 p.snd q.snd]
      by_cases a : p.fst = q.fst <;> by_cases b : p.fst = q.snd <;>
        by_cases c : p.snd = q.fst <;> by_cases d : p.snd = q.snd <;>
        simp [a, b, c, d] <;> ring
    have hts :
        (basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) .t +
            basisCovMatrix S n β D h (.tk p.fst) .t +
            basisCovMatrix S n β D h (.tk p.snd) .t +
            basisCovMatrix S n β D h .t .t) *
            basisToOverlapMatrix n q .t +
          (basisCovMatrix S n β D h (.tkl ⟨(p.fst, p.snd), lt_of_le_of_ne p.2 hp⟩) .s +
            basisCovMatrix S n β D h (.tk p.fst) .s +
            basisCovMatrix S n β D h (.tk p.snd) .s +
            basisCovMatrix S n β D h .t .s) *
            basisToOverlapMatrix n q .s =
          varA0 S β D h := by
      simp [basisToOverlapMatrix, basisCovMatrix_def, hq]
    rw [htkl, htk, hts]

/-- Positive semidefiniteness of `overlapCovMatrix` in the high-temperature regime
`0 ≤ β < betaPrime S` assuming positive semidefiniteness of `sigma0Matrix`. -/
theorem posSemidef_overlapCovMatrix_of_sigma0 {S : ℕ} (n : ℕ) {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef) :
    (overlapCovMatrix S n β D h).PosSemidef := by
  rw [← basisToOverlapMatrix_mul_basisCovMatrix_mul_transpose S n β D h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_basisCovMatrix_of_sigma0 n hβ0 hβ h0).mul_mul_conjTranspose_same
      (basisToOverlapMatrix n)

/-- Positive semidefiniteness of the $1/N$-scaled overlap covariance matrix `scaledOverlapCovMatrix`
in the high-temperature regime `0 ≤ β < betaPrime S` assuming positive semidefiniteness of
`sigma0Matrix`. -/
theorem posSemidef_scaledOverlapCovMatrix_of_sigma0 {S : ℕ} (n : ℕ) {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef) (N : ℕ) :
    (scaledOverlapCovMatrix S n β D h N).PosSemidef :=
  (posSemidef_overlapCovMatrix_of_sigma0 n hβ0 hβ h0).smul (by positivity)

/-- Pushforward of the centered Gaussian law `multivariateGaussian 0 (basisCovMatrix S n β D h)`
along `basisToOverlapCLM n` equals `multivariateGaussian 0 (overlapCovMatrix S n β D h)`. -/
theorem map_basisToOverlapCLM_multivariateGaussian {S : ℕ} (n : ℕ) {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef) :
    (multivariateGaussian 0 (basisCovMatrix S n β D h)).map (basisToOverlapCLM n) =
      multivariateGaussian 0 (overlapCovMatrix S n β D h) := by
  have hS := posSemidef_basisCovMatrix_of_sigma0 n hβ0 hβ h0
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (BasisIdx n)) hS (basisToOverlapMatrix n) 0
  simp only [map_zero, add_zero] at hmap
  rw [basisToOverlapMatrix_mul_basisCovMatrix_mul_transpose] at hmap
  simpa only [basisToOverlapCLM_eq_toEuclideanLin] using hmap

/-- Scaled finite-$N$ pushforward of `multivariateGaussian 0 (scaledBasisCovMatrix S n β D h N)`
along `basisToOverlapCLM n` equals `multivariateGaussian 0 (scaledOverlapCovMatrix S n β D h N)`. -/
theorem map_basisToOverlapCLM_multivariateGaussian_scaled {S : ℕ} (n : ℕ) {β D h : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) (h0 : (sigma0Matrix S β D h).PosSemidef) (N : ℕ) :
    (multivariateGaussian 0 (scaledBasisCovMatrix S n β D h N)).map (basisToOverlapCLM n) =
      multivariateGaussian 0 (scaledOverlapCovMatrix S n β D h N) := by
  have hS := posSemidef_scaledBasisCovMatrix_of_sigma0 n hβ0 hβ h0 N
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (BasisIdx n)) hS (basisToOverlapMatrix n) 0
  simp only [map_zero, add_zero] at hmap
  have hmat : basisToOverlapMatrix n * scaledBasisCovMatrix S n β D h N *
      (basisToOverlapMatrix n).transpose = scaledOverlapCovMatrix S n β D h N := by
    rw [scaledBasisCovMatrix_def, scaledOverlapCovMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      basisToOverlapMatrix_mul_basisCovMatrix_mul_transpose]
  rw [hmat] at hmap
  simpa only [basisToOverlapCLM_eq_toEuclideanLin] using hmap


end Papers.arxiv_2312_15774
