module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ChiSquaredSum
public import PaperLib.Probability.Distributions.FisherBingham
public import PaperLib.Probability.Distributions.MatrixFisher
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Core Definitions for arXiv:2305.07434 (v1)

Shared definitions and basic API for the formalization of Alfred Kume, Tomonari Sei, and
Andrew T. A. Wood, *"A branch cut approach to the probability density and distribution functions
of a linear combination of central and non-central Chi-square random variables"*
(`arXiv:2305.07434v1`, `Univariate_integral_reduced.tex`):

* Laplace-inversion prefactor `kappa`, principal-branch integrand `naiveIntegrand`, paired
  branch-cut factor `pairInvSqrt`, and holomorphic branch-cut integrand `branchCutIntegrand`.
* Odd/even multiplicity partition (`oddIndices`, `evenIndices`), Type-1 / Type-2 classification
  (`isTypeOneEven`, `isTypeTwoEven`), branch-cut locus `branchCutSegments`, and singular locus
  `integrandSingularSet`.
* Difference distribution `chiSquaredDiffMeasure` and unified convolution density
  `chiSquaredDiffPDFReal` for Section 4 (`Theorem:diff`).

## Main declarations

* `Papers.«arxiv-2305.07434».kappa`
* `Papers.«arxiv-2305.07434».naiveIntegrand`
* `Papers.«arxiv-2305.07434».pairInvSqrt`
* `Papers.«arxiv-2305.07434».oddIndices`, `Papers.«arxiv-2305.07434».evenIndices`
* `Papers.«arxiv-2305.07434».isTypeOneEven`, `Papers.«arxiv-2305.07434».isTypeTwoEven`
* `Papers.«arxiv-2305.07434».branchCutSegments`, `Papers.«arxiv-2305.07434».branchCutIntegrand`
* `Papers.«arxiv-2305.07434».chiSquaredDiffMeasure`,
  `Papers.«arxiv-2305.07434».chiSquaredDiffPDFReal`

## Source correspondence

* `Univariate_integral_reduced.tex:274-302` (`eqn:gen:rep`, `eqn:dens`): `kappa`,
  `naiveIntegrand`, and `ProbabilityTheory.chiSquaredLinCombMeasure`.
* `Univariate_integral_reduced.tex:482-549` (`eqn:alp`, Type 1 / Type 2 classification):
  `pairInvSqrt`, `oddIndices`, `evenIndices`, `isTypeOneEven`, `isTypeTwoEven`,
  `branchCutSegments`, `branchCutIntegrand`.
* `Univariate_integral_reduced.tex:1334-1370` (`eqn:dens1and2`, `Theorem:diff`):
  `chiSquaredDiffMeasure`, `chiSquaredDiffPDFReal`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2305_07434

/-! ### 0. Precision-Parameterized Chi-Squared Linear Combination Bridge -/

section PrecisionChiSquaredBridge

/-- Scaled noncentral chi-squared distribution from `PaperLib.ProbabilityTheory`. -/
abbrev scaledNoncentralChiSqMeasure := PaperLib.ProbabilityTheory.scaledNoncentralChiSqMeasure

/-- Probability normalization of `scaledNoncentralChiSqMeasure`. -/
theorem isProbabilityMeasure_scaledNoncentralChiSqMeasure (c : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (l : ℝ≥0) : IsProbabilityMeasure (scaledNoncentralChiSqMeasure c k l) :=
  PaperLib.ProbabilityTheory.isProbabilityMeasure_scaledNoncentralChiSqMeasure c hk l

/-- Precision-parameterized linear combination `∑ i, (2 * θ i)⁻¹ * X_i` of independent
noncentral chi-squared variables, wrapping `PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure`. -/
def chiSquaredLinCombMeasure {ι : Type*} [Fintype ι] (θ k : ι → ℝ) (l : ι → ℝ≥0) : Measure ℝ :=
  PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure (fun i ↦ (2 * θ i)⁻¹) k l

/-- Unfolding lemma for `chiSquaredLinCombMeasure`. -/
theorem chiSquaredLinCombMeasure_def {ι : Type*} [Fintype ι] (θ k : ι → ℝ) (l : ι → ℝ≥0) :
    chiSquaredLinCombMeasure θ k l =
      (Measure.pi fun i : ι ↦ scaledNoncentralChiSqMeasure (2 * θ i)⁻¹ (k i) (l i)).map
        fun x ↦ ∑ i : ι, x i :=
  PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_def (fun i ↦ (2 * θ i)⁻¹) k l

/-- For nonnegative degrees `k`, `chiSquaredLinCombMeasure θ k l` is a probability measure. -/
theorem isProbabilityMeasure_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    {k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (l : ι → ℝ≥0) :
    IsProbabilityMeasure (chiSquaredLinCombMeasure θ k l) :=
  PaperLib.ProbabilityTheory.isProbabilityMeasure_chiSquaredLinCombMeasure _ hk l

/-- Exponential integrability of `Real.exp (-t * x)` under `chiSquaredLinCombMeasure θ k l` for
`∀ i, 0 < θ i` and `∀ i, -(θ i) < t`. -/
theorem integrable_exp_neg_mul_chiSquaredLinCombMeasure {ι : Type*} [Fintype ι]
    {θ k : ι → ℝ} (hθ : ∀ i, 0 < θ i) (hk : ∀ i, 0 ≤ k i) (l : ι → ℝ≥0)
    {t : ℝ} (ht : ∀ i, -(θ i) < t) :
    Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (chiSquaredLinCombMeasure θ k l) := by
  have hc : ∀ i, 0 < (2 * θ i)⁻¹ := fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ i))
  have ht' : ∀ i, -(2 * (2 * θ i)⁻¹)⁻¹ < t := fun i ↦ by
    have h2 : (2 * (2 * θ i)⁻¹)⁻¹ = θ i := by field_simp [(hθ i).ne']
    rw [h2]
    exact ht i
  exact PaperLib.ProbabilityTheory.integrable_exp_neg_mul_chiSquaredLinCombMeasure hc hk l ht'

/-- Disjoint-sum additivity of `chiSquaredLinCombMeasure` as measure convolution. -/
theorem chiSquaredLinCombMeasure_sum_elim {ι κ : Type*} [Fintype ι] [Fintype κ]
    {θ₁ k₁ : ι → ℝ} (hθ₁ : ∀ i, 0 < θ₁ i) (hk₁ : ∀ i, 0 ≤ k₁ i) (l₁ : ι → ℝ≥0)
    {θ₂ k₂ : κ → ℝ} (hθ₂ : ∀ j, 0 < θ₂ j) (hk₂ : ∀ j, 0 ≤ k₂ j) (l₂ : κ → ℝ≥0) :
    chiSquaredLinCombMeasure (Sum.elim θ₁ θ₂) (Sum.elim k₁ k₂) (Sum.elim l₁ l₂) =
      chiSquaredLinCombMeasure θ₁ k₁ l₁ ∗ chiSquaredLinCombMeasure θ₂ k₂ l₂ := by
  have hc : (fun p : ι ⊕ κ ↦ (2 * Sum.elim θ₁ θ₂ p)⁻¹) =
      Sum.elim (fun i ↦ (2 * θ₁ i)⁻¹) (fun j ↦ (2 * θ₂ j)⁻¹) := by
    funext p
    cases p <;> rfl
  rw [chiSquaredLinCombMeasure, hc]
  exact PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_sum_elim
    (fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ₁ i))) hk₁ l₁
    (fun j ↦ inv_pos.mpr (mul_pos two_pos (hθ₂ j))) hk₂ l₂

/-- Single-component degree-two central linear combination reduces to `expMeasure θ`. -/
theorem chiSquaredLinCombMeasure_fin_one_two_zero {θ : ℝ} (hθ : 0 < θ) :
    chiSquaredLinCombMeasure (fun _ : Fin 1 ↦ θ) ![2] 0 = expMeasure θ := by
  rw [chiSquaredLinCombMeasure,
    PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_fin_one_two_zero
      (inv_pos.mpr (mul_pos two_pos hθ))]
  congr 1
  field_simp [hθ.ne']

/-- Precision-parameterized Lebesgue probability density of `∑ i, (2 * θ i)⁻¹ * χ²_{n i}(l_i)`
with `l_i = γ_i^2 / (2 * θ_i)`, wrapping `PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal`. -/
def chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ)
    (s : ℝ) : ℝ :=
  open Classical in
  if Nonempty ι ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < n i) ∧ 0 < s then
    PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n
      (fun i ↦ Real.toNNReal (γ i ^ 2 / (2 * θ i))) s
  else 0

/-- Unfolding lemma for `chiSquaredLinCombPDFReal`. -/
theorem chiSquaredLinCombPDFReal_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ)
    (s : ℝ) :
    chiSquaredLinCombPDFReal θ n γ s =
      open Classical in
      if Nonempty ι ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < n i) ∧ 0 < s then
        PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n
          (fun i ↦ Real.toNNReal (γ i ^ 2 / (2 * θ i))) s
      else 0 := by
  rw [chiSquaredLinCombPDFReal]

/-- Nonnegativity of `chiSquaredLinCombPDFReal`. -/
theorem chiSquaredLinCombPDFReal_nonneg {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ)
    (γ : ι → ℝ) (s : ℝ) : 0 ≤ chiSquaredLinCombPDFReal θ n γ s := by
  rw [chiSquaredLinCombPDFReal]
  split_ifs
  · exact PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_nonneg _ _ _ _
  · exact le_rfl

/-- `chiSquaredLinCombPDFReal` vanishes for `s ≤ 0`. -/
@[simp]
theorem chiSquaredLinCombPDFReal_of_nonpos {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ)
    (γ : ι → ℝ) {s : ℝ} (hs : s ≤ 0) : chiSquaredLinCombPDFReal θ n γ s = 0 := by
  rw [chiSquaredLinCombPDFReal]
  split_ifs with h
  · exact absurd h.2.2.2 (not_lt_of_ge hs)
  · rfl

private lemma chiSquaredLinCombPDFReal_eq_paperLib {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) (s : ℝ) :
    chiSquaredLinCombPDFReal θ n γ s =
      PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n
        (fun i ↦ (⟨γ i ^ 2 / (2 * θ i),
          div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩ : ℝ≥0)) s := by
  let l : ι → ℝ≥0 := fun i ↦
    ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  change chiSquaredLinCombPDFReal θ n γ s =
    PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n l s
  have hl : (fun i ↦ Real.toNNReal (γ i ^ 2 / (2 * θ i))) = l := by
    funext i
    ext
    exact Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le)
  rcases le_or_gt s 0 with hs | hs
  · rw [chiSquaredLinCombPDFReal_of_nonpos θ n γ hs,
      PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_of_nonpos _ _ _ hs]
  · rw [chiSquaredLinCombPDFReal]
    split_ifs with h
    · rw [hl]
    · exact absurd ⟨‹Nonempty ι›, hθ, hn, hs⟩ h

/-- Strict positivity of `chiSquaredLinCombPDFReal` on its positive support. -/
theorem chiSquaredLinCombPDFReal_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {s : ℝ} (hs : 0 < s) : 0 < chiSquaredLinCombPDFReal θ n γ s := by
  rw [chiSquaredLinCombPDFReal_eq_paperLib hθ hn γ s]
  exact PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_pos
    (fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ i))) hn _ hs

/-- Continuity of `chiSquaredLinCombPDFReal θ n γ` on `(0, ∞)`. -/
theorem continuousOn_chiSquaredLinCombPDFReal_Ioi {ι : Type*} [Fintype ι] (θ : ι → ℝ)
    (n : ι → ℕ) (γ : ι → ℝ) : ContinuousOn (chiSquaredLinCombPDFReal θ n γ) (Ioi 0) := by
  by_cases h : Nonempty ι ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < n i)
  · rcases h with ⟨hne, hθ, hn⟩
    refine (PaperLib.ProbabilityTheory.continuousOn_chiSquaredLinCombPDFReal_Ioi
      (fun i ↦ (2 * θ i)⁻¹) n
      (fun i ↦ (⟨γ i ^ 2 / (2 * θ i),
        div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩ : ℝ≥0))).congr ?_
    intro s _
    exact chiSquaredLinCombPDFReal_eq_paperLib hθ hn γ s
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun s _ ↦ ?_
    rw [chiSquaredLinCombPDFReal]
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h
    · rfl

/-- Borel measurability of `chiSquaredLinCombPDFReal θ n γ`. -/
@[fun_prop]
theorem measurable_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ)
    (γ : ι → ℝ) : Measurable (chiSquaredLinCombPDFReal θ n γ) := by
  by_cases h : Nonempty ι ∧ (∀ i, 0 < θ i) ∧ (∀ i, 0 < n i)
  · rcases h with ⟨hne, hθ, hn⟩
    have hfn : chiSquaredLinCombPDFReal θ n γ =
        PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n
          (fun i ↦ (⟨γ i ^ 2 / (2 * θ i),
            div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩ : ℝ≥0)) :=
      funext fun s ↦ chiSquaredLinCombPDFReal_eq_paperLib hθ hn γ s
    rw [hfn]
    exact PaperLib.ProbabilityTheory.measurable_chiSquaredLinCombPDFReal _ _ _
  · have hfn : chiSquaredLinCombPDFReal θ n γ = 0 := funext fun s ↦ by
      rw [chiSquaredLinCombPDFReal]
      split_ifs with h'
      · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1⟩ h
      · rfl
    rw [hfn]
    exact measurable_const

/-- Gaussian quadratic-form equivalence for precision-parameterized `chiSquaredLinCombMeasure`. -/
theorem chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) :
    chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩) =
      (multivariateGaussian
        (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦ γ p.1 / (2 * θ p.1 * Real.sqrt (n p.1)))
        ((2 : ℝ)⁻¹ • (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ θ p.1)⁻¹)).map
        fun y ↦ ‖y‖ ^ 2 := by
  let κ := Σ i : ι, Fin (n i)
  let l : ι → ℝ≥0 := fun i ↦
    ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  change PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure (fun i ↦ (2 * θ i)⁻¹)
    (fun i ↦ (n i : ℝ)) l = _
  have hc : ∀ i, 0 < (2 * θ i)⁻¹ := fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ i))
  rw [PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_eq_map_norm_sq_gaussian hc hn l]
  let m₁ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun p : κ ↦
    Real.sqrt ((2 * θ p.1)⁻¹ * (l p.1 : ℝ) / (n p.1 : ℝ))
  let m₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun p : κ ↦
    γ p.1 / (2 * θ p.1 * Real.sqrt (n p.1))
  let S : Matrix κ κ ℝ := Matrix.diagonal fun p : κ ↦ (2 * θ p.1)⁻¹
  have hS_eq : (2 : ℝ)⁻¹ • (Matrix.diagonal fun p : κ ↦ θ p.1)⁻¹ = S := by
    have hinv : (Matrix.diagonal fun p : κ ↦ θ p.1)⁻¹ = Matrix.diagonal fun p : κ ↦ (θ p.1)⁻¹ :=
      Matrix.inv_eq_right_inv (by
        ext p q
        by_cases hpq : p = q
        · subst hpq; simp [(hθ p.1).ne']
        · simp [hpq])
    rw [hinv]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, S]
      field_simp [(hθ p.1).ne']
    · simp [S, hpq]
  have hS_psd : S.PosSemidef :=
    (Matrix.PosDef.diagonal fun p : κ ↦ inv_pos.mpr (mul_pos two_pos (hθ p.1))).posSemidef
  let sgn : κ → ℝ := fun p ↦ if γ p.1 < 0 then -1 else 1
  have hsgn_sq : ∀ p, sgn p ^ 2 = 1 := fun p ↦ by
    by_cases h : γ p.1 < 0 <;> simp [sgn, h]
  let L : Matrix κ κ ℝ := Matrix.diagonal sgn
  have hLm : L.toEuclideanLin m₂ + 0 = m₁ := by
    ext p
    simp only [add_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_diagonal, L, m₁, m₂]
    have hsq : (2 * θ p.1)⁻¹ * (l p.1 : ℝ) / (n p.1 : ℝ) =
        (γ p.1 / (2 * θ p.1 * Real.sqrt (n p.1))) ^ 2 := by
      have hlp : (l p.1 : ℝ) = γ p.1 ^ 2 / (2 * θ p.1) := rfl
      rw [hlp, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      field_simp [(hθ p.1).ne', (Nat.cast_pos.mpr (hn p.1)).ne']
    rw [hsq, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (mul_pos (mul_pos two_pos (hθ p.1))
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn p.1))))]
    by_cases hγ : γ p.1 < 0
    · simp [sgn, hγ, abs_of_neg hγ, neg_div]
    · simp [sgn, hγ, abs_of_nonneg (not_lt.mp hγ)]
  have hcov : L * S * L.transpose = S := by
    rw [Matrix.diagonal_transpose]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [L, S, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
      have : sgn p * (2 * θ p.1)⁻¹ * sgn p = sgn p ^ 2 * (2 * θ p.1)⁻¹ := by ring
      rw [this, hsgn_sq, one_mul]
    · simp [L, S, hpq]
  have hGauss : multivariateGaussian m₁ S =
      (multivariateGaussian m₂ S).map (fun x ↦ L.toEuclideanLin x + 0) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian m₂ hS_psd L 0, hLm, hcov]
  rw [hS_eq]
  change (multivariateGaussian m₁ S).map (fun y ↦ ‖y‖ ^ 2) =
    (multivariateGaussian m₂ S).map (fun y ↦ ‖y‖ ^ 2)
  rw [hGauss, Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · (multivariateGaussian m₂ S)) (funext fun x ↦ ?_)
  simp only [Function.comp_apply, add_zero, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_diagonal, mul_pow, hsgn_sq, one_mul]

/-- Density presentation of precision-parameterized `chiSquaredLinCombMeasure`. -/
theorem chiSquaredLinCombMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ) :
    chiSquaredLinCombMeasure θ (fun i ↦ (n i : ℝ))
        (fun i ↦ ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩) =
      volume.withDensity fun s ↦ ENNReal.ofReal (chiSquaredLinCombPDFReal θ n γ s) := by
  let l : ι → ℝ≥0 := fun i ↦
    ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  change PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure (fun i ↦ (2 * θ i)⁻¹)
    (fun i ↦ (n i : ℝ)) l = _
  rw [PaperLib.ProbabilityTheory.chiSquaredLinCombMeasure_eq_withDensity
    (fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ i))) hn l]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact congrArg ENNReal.ofReal (chiSquaredLinCombPDFReal_eq_paperLib hθ hn γ s).symm

/-- Laplace transform of `chiSquaredLinCombPDFReal θ n γ` over `(0, ∞)` for `∀ i, -(θ i) < t`. -/
theorem integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i) (γ : ι → ℝ)
    {t : ℝ} (ht : ∀ i, -(θ i) < t) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-t * s) * chiSquaredLinCombPDFReal θ n γ s =
      ∏ i : ι, (θ i / (θ i + t)) ^ ((n i : ℝ) / 2) *
        Real.exp ((γ i ^ 2 / (4 * θ i)) * (θ i / (θ i + t) - 1)) := by
  let l : ι → ℝ≥0 := fun i ↦
    ⟨γ i ^ 2 / (2 * θ i), div_nonneg (sq_nonneg _) (mul_pos two_pos (hθ i)).le⟩
  have hc : ∀ i, 0 < (2 * θ i)⁻¹ := fun i ↦ inv_pos.mpr (mul_pos two_pos (hθ i))
  have ht' : ∀ i, -(2 * (2 * θ i)⁻¹)⁻¹ < t := fun i ↦ by
    have h2 : (2 * (2 * θ i)⁻¹)⁻¹ = θ i := by field_simp [(hθ i).ne']
    rw [h2]
    exact ht i
  have hrew : (fun s : ℝ ↦ Real.exp (-t * s) * chiSquaredLinCombPDFReal θ n γ s) =
      fun s ↦ Real.exp (-t * s) *
        PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal (fun i ↦ (2 * θ i)⁻¹) n l s :=
    funext fun s ↦ congrArg _ (chiSquaredLinCombPDFReal_eq_paperLib hθ hn γ s)
  rw [hrew,
    PaperLib.ProbabilityTheory.integral_Ioi_exp_neg_mul_chiSquaredLinCombPDFReal hc hn l ht']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hden : 0 < θ i + t := by linarith [ht i]
  have h1 : 1 + 2 * (2 * θ i)⁻¹ * t = (θ i + t) / θ i := by field_simp [(hθ i).ne']
  have hpow : (1 + 2 * (2 * θ i)⁻¹ * t) ^ (-((n i : ℝ) / 2)) =
      (θ i / (θ i + t)) ^ ((n i : ℝ) / 2) := by
    rw [h1, Real.rpow_neg (div_nonneg hden.le (hθ i).le),
      ← Real.inv_rpow (div_nonneg hden.le (hθ i).le), inv_div]
  have hexp : -((l i : ℝ) * (2 * θ i)⁻¹ * t) / (1 + 2 * (2 * θ i)⁻¹ * t) =
      (γ i ^ 2 / (4 * θ i)) * (θ i / (θ i + t) - 1) := by
    have hli : (l i : ℝ) = γ i ^ 2 / (2 * θ i) := rfl
    rw [hli, h1]
    field_simp [(hθ i).ne', hden.ne']
    ring
  rw [hpow, hexp]

/-- Explicit expression of `chiSquaredLinCombPDFReal` in terms of `fisherBinghamConst`. -/
theorem chiSquaredLinCombPDFReal_eq_fisherBinghamConst {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (γ : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    chiSquaredLinCombPDFReal θ n γ s =
      (Real.pi ^ (-((∑ i : ι, (n i : ℝ)) / 2)) / 2) *
        (∏ i : ι, (θ i) ^ ((n i : ℝ) / 2)) *
        Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) *
        s ^ ((∑ i : ι, (n i : ℝ)) / 2 - 1) *
        fisherBinghamConst
          (Matrix.diagonal fun p : Σ i : ι, Fin (n i) ↦ s * θ p.1)
          (WithLp.toLp 2 fun p : Σ i : ι, Fin (n i) ↦
            Real.sqrt s * γ p.1 / Real.sqrt (n p.1)) := by
  rw [chiSquaredLinCombPDFReal_eq_paperLib hθ hn γ s]
  exact PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_precision_eq_fisherBinghamConst
    hθ hn γ hs

/-- Closed-form exponential density for `p = Fin 1`, `n = ![2]`, `γ = 0`, `θ > 0`, `s > 0`. -/
theorem chiSquaredLinCombPDFReal_fin_one_two_zero {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    chiSquaredLinCombPDFReal (fun _ : Fin 1 ↦ θ) ![2] 0 s = θ * Real.exp (-θ * s) := by
  have hn : ∀ i : Fin 1, 0 < ![2] i := fun i ↦ by fin_cases i; norm_num
  rw [chiSquaredLinCombPDFReal_eq_paperLib (fun _ ↦ hθ) hn 0 s]
  have hl : (fun i : Fin 1 ↦ (⟨((0 : Fin 1 → ℝ) i) ^ 2 / (2 * θ),
      div_nonneg (sq_nonneg _) (mul_pos two_pos hθ).le⟩ : ℝ≥0)) = (0 : Fin 1 → ℝ≥0) := by
    funext i
    ext
    simp
  rw [hl, PaperLib.ProbabilityTheory.chiSquaredLinCombPDFReal_fin_one_two_zero
    (inv_pos.mpr (mul_pos two_pos hθ)) hs]
  have h2 : (2 * (2 * θ)⁻¹)⁻¹ = θ := by field_simp [hθ.ne']
  rw [h2]

end PrecisionChiSquaredBridge

/-! ### 1. Laplace Inversion Prefactor and Principal-Branch Integrand -/

section LaplaceIntegrand

/-- Normalization prefactor `κ = (∏ i, θ i ^ (n i / 2)) * exp (-∑ i, γ i ^ 2 / (4 * θ i))`
from Equation `(2)` (`eqn:dens`). -/
def kappa {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ) : ℝ :=
  (∏ i : ι, θ i ^ ((n i : ℝ) / 2)) * Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i))

/-- Unfolding lemma for `kappa`. -/
theorem kappa_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ) :
    kappa θ n γ =
      (∏ i : ι, θ i ^ ((n i : ℝ) / 2)) * Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) := by
  rw [kappa]

/-- Strict positivity of `kappa θ n γ` when all `θ i > 0`. -/
theorem kappa_pos {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (n : ι → ℕ)
    (γ : ι → ℝ) : 0 < kappa θ n γ := by
  rw [kappa_def]
  exact mul_pos (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hθ i) _) (Real.exp_pos _)

/-- Complex Laplace integrand `g(t) = exp (∑ i, γ_i^2 / (4(θ_i + t))) / ∏ i, (θ_i + t)^{n_i/2}`
defined using principal complex powers (`Univariate_integral_reduced.tex:299,582`). -/
def naiveIntegrand {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ)
    (t : ℂ) : ℂ :=
  Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t))) /
    ∏ i : ι, ((θ i : ℂ) + t) ^ ((n i : ℂ) / 2)

/-- Unfolding lemma for `naiveIntegrand`. -/
theorem naiveIntegrand_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ) (γ : ι → ℝ)
    (t : ℂ) :
    naiveIntegrand θ n γ t =
      Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t))) /
        ∏ i : ι, ((θ i : ℂ) + t) ^ ((n i : ℂ) / 2) := by
  rw [naiveIntegrand]

/-- On the right half-plane `∀ i, -(θ i) < t.re`, `naiveIntegrand θ n γ t` recovers the
canonical Laplace transform of `chiSquaredLinCombMeasure` up to `kappa`. -/
theorem naiveIntegrand_ofReal {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i)
    (n : ι → ℕ) (γ : ι → ℝ) {t : ℝ} (ht : ∀ i, -(θ i) < t) :
    (kappa θ n γ : ℂ) * naiveIntegrand θ n γ (t : ℂ) =
      ∏ i : ι, (((θ i / (θ i + t)) ^ ((n i : ℝ) / 2) *
        Real.exp ((γ i ^ 2 / (4 * θ i)) * (θ i / (θ i + t) - 1)) : ℝ) : ℂ) := by
  rw [kappa_def, naiveIntegrand_def]
  have hden : ∀ i : ι, 0 < θ i + t := fun i ↦ by linarith [ht i]
  have hrpow₂ : ∀ i : ι, ((θ i : ℂ) + (t : ℂ)) ^ ((n i : ℂ) / 2) =
      (((θ i + t) ^ ((n i : ℝ) / 2) : ℝ) : ℂ) := fun i ↦ by
    rw [← Complex.ofReal_add, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, Complex.ofReal_cpow (hden i).le]
  simp_rw [hrpow₂]
  have hhexp :
      (Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) : ℂ) *
        Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + (t : ℂ)))) =
      ∏ i : ι, ((Real.exp ((γ i ^ 2 / (4 * θ i)) * (θ i / (θ i + t) - 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_exp]
    rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    have hθi : (θ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hθ i).ne'
    have hti : (θ i : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast (hden i).ne'
    field_simp [hθi, hti]
    ring
  have hprod_div :
      (((∏ i : ι, θ i ^ ((n i : ℝ) / 2) : ℝ) : ℂ) /
        ∏ i : ι, (((θ i + t) ^ ((n i : ℝ) / 2) : ℝ) : ℂ)) =
      ∏ i : ι, (((θ i / (θ i + t)) ^ ((n i : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_div, Real.div_rpow (hθ i).le (hden i).le]
  calc (((∏ i : ι, θ i ^ ((n i : ℝ) / 2)) * Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) : ℝ) : ℂ) *
        (Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + (t : ℂ)))) /
          ∏ i : ι, (((θ i + t) ^ ((n i : ℝ) / 2) : ℝ) : ℂ))
      = ((((∏ i : ι, θ i ^ ((n i : ℝ) / 2) : ℝ) : ℂ) /
            ∏ i : ι, (((θ i + t) ^ ((n i : ℝ) / 2) : ℝ) : ℂ)) *
          ((Real.exp (-∑ i : ι, γ i ^ 2 / (4 * θ i)) : ℂ) *
            Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + (t : ℂ)))))) := by
          push_cast
          ring
    _ = (∏ i : ι, (((θ i / (θ i + t)) ^ ((n i : ℝ) / 2) : ℝ) : ℂ)) *
          ∏ i : ι, ((Real.exp ((γ i ^ 2 / (4 * θ i)) * (θ i / (θ i + t) - 1)) : ℝ) : ℂ) := by
          rw [hprod_div, hhexp]
    _ = ∏ i : ι, (((θ i / (θ i + t)) ^ ((n i : ℝ) / 2) *
          Real.exp ((γ i ^ 2 / (4 * θ i)) * (θ i / (θ i + t) - 1)) : ℝ) : ℂ) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          push_cast
          rfl

end LaplaceIntegrand

/-! ### 2. Branch-Cut Pairing, Classification, and Holomorphic Cut Integrand -/

section BranchCutDefs

/-- Holomorphic branch of `1 / √((a + t)(b + t))` on `ℂ \ [-b, -a]` via the slit-plane
ratio `(a + t) / (b + t)` (`Univariate_integral_reduced.tex:482-514`). -/
def pairInvSqrt (a b : ℝ) (t : ℂ) : ℂ :=
  ((b : ℂ) + t)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * Complex.log (((a : ℂ) + t) / ((b : ℂ) + t)))

/-- Unfolding lemma for `pairInvSqrt`. -/
theorem pairInvSqrt_def (a b : ℝ) (t : ℂ) :
    pairInvSqrt a b t =
      ((b : ℂ) + t)⁻¹ *
        Complex.exp (-(1 / 2 : ℂ) * Complex.log (((a : ℂ) + t) / ((b : ℂ) + t))) := by
  rw [pairInvSqrt]

/-- Ordered list of indices `i : Fin p` whose multiplicity `n i` is odd. -/
def oddIndices {p : ℕ} (n : Fin p → ℕ) : List (Fin p) :=
  (List.finRange p).filter fun i ↦ decide (Odd (n i))

/-- Unfolding lemma for `oddIndices`. -/
theorem oddIndices_def {p : ℕ} (n : Fin p → ℕ) :
    oddIndices n = (List.finRange p).filter fun i ↦ decide (Odd (n i)) := by
  rw [oddIndices]

/-- Membership characterization for `oddIndices`. -/
@[simp]
theorem mem_oddIndices_iff {p : ℕ} (n : Fin p → ℕ) (i : Fin p) :
    i ∈ oddIndices n ↔ Odd (n i) := by
  simp [oddIndices_def]

/-- Ordered list of indices `i : Fin p` whose multiplicity `n i` is even. -/
def evenIndices {p : ℕ} (n : Fin p → ℕ) : List (Fin p) :=
  (List.finRange p).filter fun i ↦ decide (Even (n i))

/-- Unfolding lemma for `evenIndices`. -/
theorem evenIndices_def {p : ℕ} (n : Fin p → ℕ) :
    evenIndices n = (List.finRange p).filter fun i ↦ decide (Even (n i)) := by
  rw [evenIndices]

/-- Membership characterization for `evenIndices`. -/
@[simp]
theorem mem_evenIndices_iff {p : ℕ} (n : Fin p → ℕ) (i : Fin p) :
    i ∈ evenIndices n ↔ Even (n i) := by
  simp [evenIndices_def]

/-- **Type 1 even multiplicity** (`Univariate_integral_reduced.tex:547`): an index `j` with even
multiplicity `n j` such that an even number of odd-multiplicity indices lie strictly below `j`. -/
def isTypeOneEven {p : ℕ} (n : Fin p → ℕ) (j : Fin p) : Prop :=
  Even (n j) ∧ Even ((oddIndices n).countP (· < j))

/-- Unfolding lemma for `isTypeOneEven`. -/
theorem isTypeOneEven_def {p : ℕ} (n : Fin p → ℕ) (j : Fin p) :
    isTypeOneEven n j ↔ Even (n j) ∧ Even ((oddIndices n).countP (· < j)) := by
  rw [isTypeOneEven]

/-- **Type 2 even multiplicity** (`Univariate_integral_reduced.tex:548`): an index `j` with even
multiplicity `n j` such that an odd number of odd-multiplicity indices lie strictly below `j`
(placing `-θ j` inside a branch cut). -/
def isTypeTwoEven {p : ℕ} (n : Fin p → ℕ) (j : Fin p) : Prop :=
  Even (n j) ∧ Odd ((oddIndices n).countP (· < j))

/-- Unfolding lemma for `isTypeTwoEven`. -/
theorem isTypeTwoEven_def {p : ℕ} (n : Fin p → ℕ) (j : Fin p) :
    isTypeTwoEven n j ↔ Even (n j) ∧ Odd ((oddIndices n).countP (· < j)) := by
  rw [isTypeTwoEven]

/-- Every even-multiplicity index is either Type 1 or Type 2. -/
theorem isTypeOneEven_or_isTypeTwoEven {p : ℕ} {n : Fin p → ℕ} {j : Fin p} (hj : Even (n j)) :
    isTypeOneEven n j ∨ isTypeTwoEven n j := by
  rcases Nat.even_or_odd ((oddIndices n).countP (· < j)) with h | h
  · exact Or.inl ⟨hj, h⟩
  · exact Or.inr ⟨hj, h⟩

/-- Type-1 pole values `θ j` extracted in order. -/
def typeOnePoles {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) : List ℝ :=
  ((evenIndices n).filter fun j ↦ decide (Even ((oddIndices n).countP (· < j)))).map θ

/-- Unfolding lemma for `typeOnePoles`. -/
theorem typeOnePoles_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    typeOnePoles θ n =
      ((evenIndices n).filter fun j ↦ decide (Even ((oddIndices n).countP (· < j)))).map θ := by
  rw [typeOnePoles]

/-- Partition a list into consecutive disjoint pairs, dropping any trailing odd element. -/
def pairAdjacent {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pairAdjacent rest

@[simp]
theorem pairAdjacent_nil {α : Type*} : pairAdjacent ([] : List α) = [] := by
  rw [pairAdjacent]

@[simp]
theorem pairAdjacent_singleton {α : Type*} (a : α) : pairAdjacent [a] = [] := by
  rw [pairAdjacent]

@[simp]
theorem pairAdjacent_cons_cons {α : Type*} (a b : α) (rest : List α) :
    pairAdjacent (a :: b :: rest) = (a, b) :: pairAdjacent rest := by
  rw [pairAdjacent]

/-- Trailing element of a list of odd length, or `none` for even length. -/
def oddTail {α : Type*} : List α → Option α
  | [a] => some a
  | _ :: _ :: rest => oddTail rest
  | [] => none

@[simp]
theorem oddTail_nil {α : Type*} : oddTail ([] : List α) = none := by
  rw [oddTail]

@[simp]
theorem oddTail_singleton {α : Type*} (a : α) : oddTail [a] = some a := by
  rw [oddTail]

@[simp]
theorem oddTail_cons_cons {α : Type*} (a b : α) (rest : List α) :
    oddTail (a :: b :: rest) = oddTail rest := by
  rw [oddTail]

/-- Ordered list of bounded branch-cut parameter pairs `(θ_{2r-1}, θ_{2r})` formed from
consecutive odd-multiplicity indices. -/
def finiteBranchCutPairs {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) : List (ℝ × ℝ) :=
  (pairAdjacent (oddIndices n)).map fun q ↦ (θ q.1, θ q.2)

/-- Unfolding lemma for `finiteBranchCutPairs`. -/
theorem finiteBranchCutPairs_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    finiteBranchCutPairs θ n = (pairAdjacent (oddIndices n)).map fun q ↦ (θ q.1, θ q.2) := by
  rw [finiteBranchCutPairs]

/-- Starting point `θ_last` of the unbounded branch cut `(-∞, -θ_last]` when the number of
odd-multiplicity indices is odd, or `none` when even. -/
def unboundedBranchCutStart {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) : Option ℝ :=
  (oddTail (oddIndices n)).map θ

/-- Unfolding lemma for `unboundedBranchCutStart`. -/
theorem unboundedBranchCutStart_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    unboundedBranchCutStart θ n = (oddTail (oddIndices n)).map θ := by
  rw [unboundedBranchCutStart]

/-- Closed union of branch-cut segments `⋃ C_r ⊂ ℝ ⊂ ℂ` determined by the odd-multiplicity
parameters of `θ` (`Univariate_integral_reduced.tex:491-510`). -/
def branchCutSegments {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) : Set ℂ :=
  (⋃ ab ∈ finiteBranchCutPairs θ n, ((↑) : ℝ → ℂ) '' Icc (-ab.2) (-ab.1)) ∪
    (unboundedBranchCutStart θ n).elim ∅ fun c ↦ ((↑) : ℝ → ℂ) '' Iic (-c)

/-- Unfolding lemma for `branchCutSegments`. -/
theorem branchCutSegments_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    branchCutSegments θ n =
      (⋃ ab ∈ finiteBranchCutPairs θ n, ((↑) : ℝ → ℂ) '' Icc (-ab.2) (-ab.1)) ∪
        (unboundedBranchCutStart θ n).elim ∅ fun c ↦ ((↑) : ℝ → ℂ) '' Iic (-c) := by
  rw [branchCutSegments]

/-- Total singular locus of `branchCutIntegrand`: the branch cuts together with all poles
`-(θ i)`. -/
def integrandSingularSet {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) : Set ℂ :=
  branchCutSegments θ n ∪ {t : ℂ | ∃ i : Fin p, t = -(θ i : ℂ)}

/-- Unfolding lemma for `integrandSingularSet`. -/
theorem integrandSingularSet_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    integrandSingularSet θ n = branchCutSegments θ n ∪ {t : ℂ | ∃ i : Fin p, t = -(θ i : ℂ)} := by
  rw [integrandSingularSet]

/-- Closed-form branch-cut integrand agreeing with `naiveIntegrand` on `{t | ∀ i, -(θ i) < t.re}`
and `{t | t.im ≠ 0}`, and holomorphic everywhere on `ℂ \ integrandSingularSet θ n`. -/
def branchCutIntegrand {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (γ : Fin p → ℝ)
    (t : ℂ) : ℂ :=
  Complex.exp (∑ i : Fin p, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t))) *
    (∏ i : Fin p, (((θ i : ℂ) + t) ^ (n i / 2 : ℕ))⁻¹) *
    ((finiteBranchCutPairs θ n).map fun ab ↦ pairInvSqrt ab.1 ab.2 t).prod *
    (unboundedBranchCutStart θ n).elim 1 fun c ↦
      Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + t))

/-- Unfolding lemma for `branchCutIntegrand`. -/
theorem branchCutIntegrand_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (γ : Fin p → ℝ)
    (t : ℂ) :
    branchCutIntegrand θ n γ t =
      Complex.exp (∑ i : Fin p, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t))) *
        (∏ i : Fin p, (((θ i : ℂ) + t) ^ (n i / 2 : ℕ))⁻¹) *
        ((finiteBranchCutPairs θ n).map fun ab ↦ pairInvSqrt ab.1 ab.2 t).prod *
        (unboundedBranchCutStart θ n).elim 1 fun c ↦
          Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + t)) := by
  rw [branchCutIntegrand]

end BranchCutDefs

/-! ### 3. Difference of Positive Linear Combinations (`§4`) -/

section DifferenceDefs

/-- Distribution of the difference `X - Y` of two independent positive linear combinations of
noncentral chi-squared random variables (`Univariate_integral_reduced.tex:1336`). -/
def chiSquaredDiffMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ k₁ : ι → ℝ) (l₁ : ι → ℝ≥0) (θ₂ k₂ : κ → ℝ) (l₂ : κ → ℝ≥0) : Measure ℝ :=
  ((chiSquaredLinCombMeasure θ₁ k₁ l₁).prod (chiSquaredLinCombMeasure θ₂ k₂ l₂)).map
    fun p ↦ p.1 - p.2

/-- Unfolding lemma for `chiSquaredDiffMeasure`. -/
theorem chiSquaredDiffMeasure_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ k₁ : ι → ℝ) (l₁ : ι → ℝ≥0) (θ₂ k₂ : κ → ℝ) (l₂ : κ → ℝ≥0) :
    chiSquaredDiffMeasure θ₁ k₁ l₁ θ₂ k₂ l₂ =
      ((chiSquaredLinCombMeasure θ₁ k₁ l₁).prod (chiSquaredLinCombMeasure θ₂ k₂ l₂)).map
        fun p ↦ p.1 - p.2 := by
  rw [chiSquaredDiffMeasure]

/-- For nonnegative degrees `k₁, k₂`, `chiSquaredDiffMeasure` is a probability measure. -/
theorem isProbabilityMeasure_chiSquaredDiffMeasure {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) {k₁ : ι → ℝ} (hk₁ : ∀ i, 0 ≤ k₁ i) (l₁ : ι → ℝ≥0)
    (θ₂ : κ → ℝ) {k₂ : κ → ℝ} (hk₂ : ∀ j, 0 ≤ k₂ j) (l₂ : κ → ℝ≥0) :
    IsProbabilityMeasure (chiSquaredDiffMeasure θ₁ k₁ l₁ θ₂ k₂ l₂) := by
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure θ₁ k₁ l₁) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₁ hk₁ l₁
  have : IsProbabilityMeasure (chiSquaredLinCombMeasure θ₂ k₂ l₂) :=
    isProbabilityMeasure_chiSquaredLinCombMeasure θ₂ hk₂ l₂
  rw [chiSquaredDiffMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Real-valued Lebesgue probability density of `Z = X - Y` at `z ∈ ℝ`, given by the convolution
integral `∫ y ∈ (max 0 (-z), ∞), f_X(z + y) * f_Y(y) dy`. -/
def chiSquaredDiffPDFReal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in Ioi (max 0 (-z)),
    chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y

/-- Unfolding lemma for `chiSquaredDiffPDFReal`. -/
theorem chiSquaredDiffPDFReal_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z : ℝ) :
    chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z =
      ∫ y in Ioi (max 0 (-z)),
        chiSquaredLinCombPDFReal θ₁ n₁ γ₁ (z + y) * chiSquaredLinCombPDFReal θ₂ n₂ γ₂ y := by
  rw [chiSquaredDiffPDFReal]

/-- Nonnegativity of `chiSquaredDiffPDFReal`. -/
theorem chiSquaredDiffPDFReal_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (θ₁ : ι → ℝ) (n₁ : ι → ℕ) (γ₁ : ι → ℝ)
    (θ₂ : κ → ℝ) (n₂ : κ → ℕ) (γ₂ : κ → ℝ) (z : ℝ) :
    0 ≤ chiSquaredDiffPDFReal θ₁ n₁ γ₁ θ₂ n₂ γ₂ z := by
  rw [chiSquaredDiffPDFReal_def]
  exact setIntegral_nonneg measurableSet_Ioi fun y _ ↦
    mul_nonneg (chiSquaredLinCombPDFReal_nonneg _ _ _ _)
      (chiSquaredLinCombPDFReal_nonneg _ _ _ _)

end DifferenceDefs

end Papers.arxiv_2305_07434
