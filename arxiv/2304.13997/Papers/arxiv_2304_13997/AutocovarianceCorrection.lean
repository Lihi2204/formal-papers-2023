module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Damaschke, Volker Kühn, Holger Nobach,
   "Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral
   Densities from Gappy Data", arXiv:2304.13997 (v1), https://arxiv.org/abs/2304.13997. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13997.Basic
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-Record Bias Correction for Gappy Autocovariance Estimation

Formalizes finite-sample bias, bias matrix `A`, Bessel correction `\hat{C} = A^{-1} C`,
full-range singularity, and a concrete benchmark from Section 3.2 and Appendix B
(`arXiv:2304.13997v1`).

## Main declarations

- `Papers.arxiv_2304_13997.autoCovarianceBias`, `integral_gappyAutocovariance_eq`
  (Eqs. (26)–(27); Appendix B).
- `Papers.arxiv_2304_13997.autoTripleWeightG`, `autoTripleWeightH`,
  `autoTripleWeightG_iff_bounds`, `autoTripleWeightH_iff_bounds`, `autoBiasMatrix`,
  `integral_gappyAutocovariance_eq_matrix_mul` (Eqs. (28)–(33)).
- `Papers.arxiv_2304_13997.correctedAutocovariance`, `integral_correctedAutocovariance_eq`,
  `correctedAutocovariance_zero_eq_correctedSampleVariance`,
  `autoBiasMatrix_fullRange_rowSum_zero`, `autoBiasMatrix_fullRange_det_eq_zero` (Eq. (36)).

## Source correspondence

Corresponds to `Gappy_BiasFree_arXiv.tex` (`arXiv:2304.13997v1`),
Section 3.2 (Eqs. (26)–(33), (36), lines 635–649) and Appendix B.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2304_13997

section ExpectationAndBias

/-- Finite-sample expectation bias `\varepsilon_k` of the empirical autocovariance estimator
`C_k` for weight sequence `w` and true autocovariance sequence `\gamma` (Eq. (27)). -/
noncomputable def autoCovarianceBias {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) (k : ℤ) : ℝ :=
  (totalWeight w ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) -
    (totalWeight w * autoPairWeightSum w k)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
      if h : validAutoLag N k i.1 then w i * w (shiftFin i.1 k h.nonneg h.lt) * w j *
        (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k - (j.1 : ℤ))) else 0)

/-- Definitional equality for `autoCovarianceBias`. -/
lemma autoCovarianceBias_def {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) (k : ℤ) :
    autoCovarianceBias w γ k =
      (totalWeight w ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) -
        (totalWeight w * autoPairWeightSum w k)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
          if h : validAutoLag N k i.1 then w i * w (shiftFin i.1 k h.nonneg h.lt) * w j *
            (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k - (j.1 : ℤ))) else 0) := by
  unfold autoCovarianceBias; rfl

private noncomputable def shiftOrSelf {N : ℕ} (i : Fin N) (k : ℤ) : Fin N :=
  if h : validAutoLag N k i.1 then shiftFin i.1 k h.nonneg h.lt else i

private lemma shiftOrSelf_of_valid {N : ℕ} (i : Fin N) (k : ℤ) (h : validAutoLag N k i.1) :
    shiftOrSelf i k = shiftFin i.1 k h.nonneg h.lt := dite_eq_left h

private lemma coe_shiftOrSelf {N : ℕ} (i : Fin N) (k : ℤ) (h : validAutoLag N k i.1) :
    ((shiftOrSelf i k).1 : ℤ) = (i.1 : ℤ) + k := by rw [shiftOrSelf_of_valid i k h, coe_shiftFin]

private lemma dite_shift_eq_ite {P : Prop} [Decidable P] {f : P → ℝ} {g : ℝ}
    (hfg : ∀ h : P, f h = g) : (if h : P then f h else 0) = if P then g else 0 := by
  by_cases h : P <;> simp [h, hfg]

private lemma autoPairWeightSum_eq_ite {N : ℕ} (w : Fin N → ℝ) (k : ℤ) : autoPairWeightSum w k =
    ∑ i : Fin N, if validAutoLag N k i.1 then w i * w (shiftOrSelf i k) else 0 := by
  rw [autoPairWeightSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ dite_shift_eq_ite fun h ↦ by rw [shiftOrSelf_of_valid i k h]

private lemma autoCovarianceBias_eq_ite {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) (k : ℤ) :
    autoCovarianceBias w γ k =
      (totalWeight w ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) -
        (totalWeight w * autoPairWeightSum w k)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
          if validAutoLag N k i.1 then w i * w (shiftOrSelf i k) * w j *
            (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k - (j.1 : ℤ))) else 0) := by
  rw [autoCovarianceBias_def]; congr 2; exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ dite_shift_eq_ite fun h ↦ by rw [shiftOrSelf_of_valid i k h]

private lemma gappyAutocovariance_eq_ite_expand {N : ℕ} (w z : Fin N → ℝ) (k : ℤ)
    (hD : totalWeight w ≠ 0) (hWk : autoPairWeightSum w k ≠ 0) :
    gappyAutocovariance w z k =
      (autoPairWeightSum w k)⁻¹ * (∑ i : Fin N, if validAutoLag N k i.1 then
        w i * w (shiftOrSelf i k) * z i * z (shiftOrSelf i k) else 0) -
      (totalWeight w * autoPairWeightSum w k)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
        if validAutoLag N k i.1 then
          w i * w (shiftOrSelf i k) * w j * (z i + z (shiftOrSelf i k)) * z j else 0) +
      (totalWeight w ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, w i * w j * z i * z j) := by
  rw [gappyAutocovariance_eq_expand w z k hD hWk]; congr 2
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦
      dite_shift_eq_ite fun h ↦ by rw [shiftOrSelf_of_valid i k h]
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      dite_shift_eq_ite fun h ↦ by rw [shiftOrSelf_of_valid i k h]

private lemma gappyAutocovariance_congr_obs {N : ℕ} (w z₁ z₂ : Fin N → ℝ) (k : ℤ)
    (hz : ∀ i : Fin N, w i * z₁ i = w i * z₂ i) :
    gappyAutocovariance w z₁ k = gappyAutocovariance w z₂ k := by
  have hm : gappyMean w z₁ = gappyMean w z₂ := by
    simp only [gappyMean_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hz i
  rw [gappyAutocovariance_def, gappyAutocovariance_def, autoCrossProductSum_eq_sum_pairs,
    autoCrossProductSum_eq_sum_pairs]; congr 1
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_; split_ifs
  · calc w i * w j * (z₁ i - gappyMean w z₁) * (z₁ j - gappyMean w z₁)
        = (w i * z₁ i - w i * gappyMean w z₁) * (w j * z₁ j - w j * gappyMean w z₁) := by ring
      _ = (w i * z₂ i - w i * gappyMean w z₂) * (w j * z₂ j - w j * gappyMean w z₂) := by
        rw [hm, hz i, hz j]
      _ = w i * w j * (z₂ i - gappyMean w z₂) * (z₂ j - gappyMean w z₂) := by ring
  · rfl

private lemma integrable_weighted_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {X : ℤ → Ω → ℝ}
    (hX : ProbabilityTheory.IsWeaklyStationary X μ) (c : ℝ) (t s : ℤ) :
    MeasureTheory.Integrable (fun ω ↦ c * X t ω * X s ω) μ := by
  have heq : (fun ω ↦ c * X t ω * X s ω) = fun ω ↦ c * (X t ω * X s ω) := by ext ω; ring
  rw [heq]; exact ((hX.memLp t).integrable_mul (hX.memLp s)).const_mul c

private lemma integrable_ite_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {P : Prop} [Decidable P] {f : Ω → ℝ}
    (hf : MeasureTheory.Integrable f μ) :
    MeasureTheory.Integrable (fun ω ↦ if P then f ω else 0) μ := by
  by_cases h : P <;> [simpa [h] using hf; simp [h]]

private lemma integrable_term2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {X : ℤ → Ω → ℝ}
    (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    {N : ℕ} (w : Fin N → ℝ) (k : ℤ) (i j : Fin N) :
    MeasureTheory.Integrable (fun ω ↦ if validAutoLag N k i.1 then
      w i * w (shiftOrSelf i k) * w j * (X i.1 ω + X (shiftOrSelf i k).1 ω) * X j.1 ω
      else 0) μ := by
  refine integrable_ite_zero ?_; set c := w i * w (shiftOrSelf i k) * w j
  have heq : (fun ω ↦ c * (X i.1 ω + X (shiftOrSelf i k).1 ω) * X j.1 ω) =
      fun ω ↦ c * X i.1 ω * X j.1 ω + c * X (shiftOrSelf i k).1 ω * X j.1 ω := by ext ω; ring
  rw [heq]; exact (integrable_weighted_prod hX _ _ _).add (integrable_weighted_prod hX _ _ _)

private lemma integrable_gappyAutocovariance_of_stationary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {X : ℤ → Ω → ℝ}
    (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    {N : ℕ} (w : Fin N → ℝ) (k : ℤ) (hD : totalWeight w ≠ 0) (hWk : autoPairWeightSum w k ≠ 0) :
    MeasureTheory.Integrable (fun ω ↦ gappyAutocovariance w (fun i ↦ X i.1 ω) k) μ := by
  simp_rw [gappyAutocovariance_eq_ite_expand w (fun i ↦ X i.1 _) k hD hWk]
  exact (((MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      integrable_ite_zero (integrable_weighted_prod hX _ _ _)).const_mul _).sub
    ((MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        integrable_term2 hX w k i j).const_mul _)).add
    ((MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        integrable_weighted_prod hX (w i * w j) i.1 j.1).const_mul _)

private lemma integral_const_mul_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ) (c : ℝ) (t s : ℤ) :
    ∫ ω, c * X s ω * X t ω ∂μ =
      c * (ProbabilityTheory.autocovariance X μ (t - s) + (∫ ω, X 0 ω ∂μ) ^ 2) := by
  have heq := ProbabilityTheory.covariance_eq_sub (hX.memLp t) (hX.memLp s)
  rw [hX.cov_eq_autocovariance t s, hX.integral_eq t, hX.integral_eq s] at heq
  have hprod : ∫ ω, X t ω * X s ω ∂μ =
      ProbabilityTheory.autocovariance X μ (t - s) + (∫ ω, X 0 ω ∂μ) ^ 2 := by
    change ProbabilityTheory.autocovariance X μ (t - s) =
      (∫ ω, X t ω * X s ω ∂μ) - (∫ ω, X 0 ω ∂μ) * (∫ ω, X 0 ω ∂μ) at heq; linarith
  have hfun : (fun ω ↦ c * X s ω * X t ω) = fun ω ↦ c * (X t ω * X s ω) := by ext ω; ring
  rw [hfun, MeasureTheory.integral_const_mul, hprod]

private lemma integral_aff3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (c₁ c₂ c₃ : ℝ) (h₁ : MeasureTheory.Integrable f₁ μ)
    (h₂ : MeasureTheory.Integrable f₂ μ) (h₃ : MeasureTheory.Integrable f₃ μ) :
    ∫ ω, (c₁ * f₁ ω - c₂ * f₂ ω + c₃ * f₃ ω) ∂μ =
      c₁ * ∫ ω, f₁ ω ∂μ - c₂ * ∫ ω, f₂ ω ∂μ + c₃ * ∫ ω, f₃ ω ∂μ := by
  rw [MeasureTheory.integral_add (f := fun ω ↦ c₁ * f₁ ω - c₂ * f₂ ω)
      ((h₁.const_mul c₁).sub (h₂.const_mul c₂)) (h₃.const_mul c₃),
    MeasureTheory.integral_sub (f := fun ω ↦ c₁ * f₁ ω) (h₁.const_mul c₁) (h₂.const_mul c₂),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

/-- Finite-sample expectation of the gappy autocovariance estimator `C_k` for a weakly stationary
process (Eqs. (26)–(27); Appendix B): `\mathbb{E}[C_k] = \gamma_k + \varepsilon_k`. -/
theorem integral_gappyAutocovariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    {N : ℕ} (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ) (k : ℤ)
    (hD : totalWeight w ≠ 0) (hWk : autoPairWeightSum w k ≠ 0)
    (hZ : ∀ i ω, w i * Z i ω = w i * X i.1 ω) :
    ∫ ω, gappyAutocovariance w (fun i ↦ Z i ω) k ∂μ =
      ProbabilityTheory.autocovariance X μ k +
        autoCovarianceBias w (ProbabilityTheory.autocovariance X μ) k := by
  have hcongr := funext fun ω ↦ gappyAutocovariance_congr_obs w (Z · ω) (X ·.1 ω) k fun i ↦ hZ i ω
  rw [hcongr]; simp_rw [gappyAutocovariance_eq_ite_expand w (fun i ↦ X i.1 _) k hD hWk]
  set D := totalWeight w; set Wk := autoPairWeightSum w k
  set m := ∫ ω, X 0 ω ∂μ; set γ := ProbabilityTheory.autocovariance X μ
  have hint1 (i : Fin N) : MeasureTheory.Integrable (fun ω ↦ if validAutoLag N k i.1 then
      w i * w (shiftOrSelf i k) * X i.1 ω * X (shiftOrSelf i k).1 ω else 0) μ :=
    integrable_ite_zero (integrable_weighted_prod hX _ _ _)
  have hint2 := integrable_term2 hX w k
  have hint3 (i j : Fin N) := integrable_weighted_prod hX (w i * w j) i.1 j.1
  rw [integral_aff3 Wk⁻¹ (D * Wk)⁻¹ (D ^ 2)⁻¹
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hint1 i)
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint2 i j)
      (MeasureTheory.integrable_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint3 i j),
    MeasureTheory.integral_finsetSum _ fun i _ ↦ hint1 i,
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint2 i j,
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint3 i j]
  simp_rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint2 _ j,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint3 _ j]
  have h1 : (∑ i : Fin N, ∫ ω, (if validAutoLag N k i.1 then
      w i * w (shiftOrSelf i k) * X i.1 ω * X (shiftOrSelf i k).1 ω else 0) ∂μ) =
      Wk * (γ k + m ^ 2) := by
    dsimp only [Wk]; rw [autoPairWeightSum_eq_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases h : validAutoLag N k i.1
    · have hsub : ((shiftOrSelf i k).1 : ℤ) - (i.1 : ℤ) = k := by rw [coe_shiftOrSelf i k h]; ring
      simp only [h, ↓reduceIte, integral_const_mul_prod hX]; dsimp only [γ, m]; rw [hsub]
    · simp [h]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, ∫ ω, (if validAutoLag N k i.1 then
      w i * w (shiftOrSelf i k) * w j * (X i.1 ω + X (shiftOrSelf i k).1 ω) * X j.1 ω
      else 0) ∂μ) =
      (∑ i : Fin N, ∑ j : Fin N, if validAutoLag N k i.1 then w i * w (shiftOrSelf i k) * w j *
        (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k - (j.1 : ℤ))) else 0) +
        Wk * D * (2 * m ^ 2) := by
    have hinner (i j : Fin N) : (∫ ω, (if validAutoLag N k i.1 then
        w i * w (shiftOrSelf i k) * w j * (X i.1 ω + X (shiftOrSelf i k).1 ω) * X j.1 ω
        else 0) ∂μ) = (if validAutoLag N k i.1 then w i * w (shiftOrSelf i k) * w j *
          (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k - (j.1 : ℤ))) else 0) +
        (if validAutoLag N k i.1 then w i * w (shiftOrSelf i k) else 0) * w j * (2 * m ^ 2) := by
      by_cases h : validAutoLag N k i.1
      · simp only [h, ↓reduceIte]; set c := w i * w (shiftOrSelf i k) * w j
        have heq : (fun ω ↦ c * (X i.1 ω + X (shiftOrSelf i k).1 ω) * X j.1 ω) =
            fun ω ↦ c * X i.1 ω * X j.1 ω + c * X (shiftOrSelf i k).1 ω * X j.1 ω := by ext ω; ring
        rw [heq, MeasureTheory.integral_add (integrable_weighted_prod hX c i.1 j.1)
            (integrable_weighted_prod hX c (shiftOrSelf i k).1 j.1),
          integral_const_mul_prod hX, integral_const_mul_prod hX]
        have hγ2 : γ ((j.1 : ℤ) - ((shiftOrSelf i k).1 : ℤ)) = γ ((i.1 : ℤ) + k - (j.1 : ℤ)) := by
          rw [show (j.1 : ℤ) - ((shiftOrSelf i k).1 : ℤ) = -((i.1 : ℤ) + k - (j.1 : ℤ)) by
            rw [coe_shiftOrSelf i k h]; ring]; exact hX.autocovariance_neg _
        dsimp only [γ, m] at hγ2 ⊢; rw [hγ2]; ring
      · simp [h]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; congr 1
    dsimp only [Wk, D]; rw [autoPairWeightSum_eq_ite, totalWeight_def, ← Finset.sum_mul]
  have h3 : (∑ i : Fin N, ∑ j : Fin N, ∫ ω, w i * w j * X i.1 ω * X j.1 ω ∂μ) =
      (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) + D ^ 2 * m ^ 2 := by
    have hinner (i j : Fin N) : (∫ ω, w i * w j * X i.1 ω * X j.1 ω ∂μ) =
        w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ)) + w i * w j * m ^ 2 := by
      rw [integral_const_mul_prod hX (w i * w j) j.1 i.1]; dsimp only [γ, m]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; congr 1
    dsimp only [D]; rw [totalWeight_def, ← Finset.sum_mul]; ring
  rw [h1, h2, h3, autoCovarianceBias_eq_ite]
  change Wk⁻¹ * (Wk * (γ k + m ^ 2)) - (D * Wk)⁻¹ * (_ + Wk * D * (2 * m ^ 2)) +
      (D ^ 2)⁻¹ * (_ + D ^ 2 * m ^ 2) = γ k + ((D ^ 2)⁻¹ * _ - (D * Wk)⁻¹ * _)
  field_simp [hD, hWk]; ring

end ExpectationAndBias

section BiasMatrix

/-- Triple-weight sum `G_{kj} = ∑_i w_i w_{i+j} w_{i+k}` (Eq. (32)). -/
noncomputable def autoTripleWeightG {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) : ℝ :=
  ∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N k i.1 then
    w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) * w (shiftFin i.1 k h.2.nonneg h.2.lt) else 0

/-- Definitional equality for `autoTripleWeightG`. -/
lemma autoTripleWeightG_def {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) :
    autoTripleWeightG w k j = ∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N k i.1 then
      w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) * w (shiftFin i.1 k h.2.nonneg h.2.lt) else 0 := by
  unfold autoTripleWeightG; rfl

/-- Explicit summation bounds for `autoTripleWeightG` (Eq. (32)):
`max(0, -j, -k) ≤ i ≤ min(N, N - j, N - k) - 1`. -/
theorem autoTripleWeightG_iff_bounds (N : ℕ) (k j : ℤ) (i : ℕ) :
    validAutoLag N j i ∧ validAutoLag N k i ↔ max 0 (max (-j) (-k)) ≤ (i : ℤ) ∧
      (i : ℤ) ≤ min (N : ℤ) (min ((N : ℤ) - j) ((N : ℤ) - k)) - 1 := by
  rw [validAutoLag_def, validAutoLag_def]; omega

/-- Triple-weight sum `H_{kj} = ∑_i w_i w_{i+j} w_{i+j-k}` (Eq. (33)). -/
noncomputable def autoTripleWeightH {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) : ℝ :=
  ∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1 then
    w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) * w (shiftFin i.1 (j - k) h.2.nonneg h.2.lt) else 0

/-- Definitional equality for `autoTripleWeightH`. -/
lemma autoTripleWeightH_def {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) :
    autoTripleWeightH w k j =
      ∑ i : Fin N, if h : validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1 then
        w i * w (shiftFin i.1 j h.1.nonneg h.1.lt) * w (shiftFin i.1 (j - k) h.2.nonneg h.2.lt)
      else 0 := by unfold autoTripleWeightH; rfl

/-- Explicit summation bounds for `autoTripleWeightH` (Eq. (33)):
`max(0, -j, k - j) ≤ i ≤ min(N, N - j, N + k - j) - 1`. -/
theorem autoTripleWeightH_iff_bounds (N : ℕ) (k j : ℤ) (i : ℕ) :
    validAutoLag N j i ∧ validAutoLag N (j - k) i ↔ max 0 (max (-j) (k - j)) ≤ (i : ℤ) ∧
      (i : ℤ) ≤ min (N : ℤ) (min ((N : ℤ) - j) ((N : ℤ) + k - j)) - 1 := by
  rw [validAutoLag_def, validAutoLag_def]; omega

private lemma autoTripleWeightG_eq_ite {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) :
    autoTripleWeightG w k j = ∑ i : Fin N, if validAutoLag N k i.1 ∧ validAutoLag N j i.1 then
      w i * w (shiftOrSelf i k) * w (shiftOrSelf i j) else 0 := by
  rw [autoTripleWeightG_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hk : validAutoLag N k i.1 <;> by_cases hj : validAutoLag N j i.1 <;>
    simp [hk, hj, shiftOrSelf_of_valid]; ring

private lemma autoTripleWeightH_eq_ite {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) :
    autoTripleWeightH w k j =
      ∑ i : Fin N, if validAutoLag N j i.1 ∧ validAutoLag N (j - k) i.1 then
        w i * w (shiftOrSelf i j) * w (shiftOrSelf i (j - k)) else 0 := by
  rw [autoTripleWeightH_def]; exact Finset.sum_congr rfl fun i _ ↦ dite_shift_eq_ite fun h ↦ by
    rw [shiftOrSelf_of_valid i j h.1, shiftOrSelf_of_valid i (j - k) h.2]

private lemma autoTripleWeightH_eq_sum_sub {N : ℕ} (w : Fin N → ℝ) (k j : ℤ) :
    autoTripleWeightH w k j =
      ∑ i : Fin N, if validAutoLag N k i.1 ∧ validAutoLag N (k - j) i.1 then
        w i * w (shiftOrSelf i k) * w (shiftOrSelf i (k - j)) else 0 := by
  rw [autoTripleWeightH_eq_ite, ← Finset.sum_filter, ← Finset.sum_filter]
  have hmap {a b : ℤ} (i : Fin N) (ha : validAutoLag N a i.1) (hab : validAutoLag N (a - b) i.1) :
      (shiftOrSelf i (a - b) ∈ Finset.filter
        (fun x : Fin N ↦ validAutoLag N b x.1 ∧ validAutoLag N (b - a) x.1) Finset.univ) ∧
        shiftOrSelf (shiftOrSelf i (a - b)) (b - a) = i := by
    have := (validAutoLag_def N a i.1).mp ha; have := (validAutoLag_def N (a - b) i.1).mp hab
    have hb : validAutoLag N b (shiftOrSelf i (a - b)).1 := by
      rw [validAutoLag_def, coe_shiftOrSelf _ _ hab]
      exact ⟨(shiftOrSelf i (a - b)).2, by omega, by omega⟩
    have hba : validAutoLag N (b - a) (shiftOrSelf i (a - b)).1 := by
      rw [validAutoLag_def, coe_shiftOrSelf _ _ hab]
      exact ⟨(shiftOrSelf i (a - b)).2, by omega, by omega⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hba⟩, ?_⟩
    ext; zify; rw [coe_shiftOrSelf _ _ hba, coe_shiftOrSelf _ _ hab]; omega
  refine Finset.sum_nbij' (fun i ↦ shiftOrSelf i (j - k)) (fun i' ↦ shiftOrSelf i' (k - j))
    (fun i hi ↦ (hmap i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).1)
    (fun i' hi' ↦ (hmap i' (Finset.mem_filter.mp hi').2.1 (Finset.mem_filter.mp hi').2.2).1)
    (fun i hi ↦ (hmap i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).2)
    (fun i' hi' ↦ (hmap i' (Finset.mem_filter.mp hi').2.1 (Finset.mem_filter.mp hi').2.2).2)
    fun i hi ↦ by
      rcases Finset.mem_filter.mp hi with ⟨_, hj, hjk⟩; have h := hmap i hj hjk
      have hs1 : shiftOrSelf (shiftOrSelf i (j - k)) k = shiftOrSelf i j := by
        ext; zify; rw [coe_shiftOrSelf _ _ (Finset.mem_filter.mp h.1).2.1,
          coe_shiftOrSelf _ _ hjk, coe_shiftOrSelf _ _ hj]; omega
      rw [hs1, h.2]; ring

/-- Finite-sample expectation mapping matrix `\mathbf{A}` on lag window `[K_1, K_2]` with entries
`a_{kj} = \delta_{k-j} + W_j / D^2 - (G_{kj} + H_{kj}) / (D W_k)` (Eqs. (30)–(31)). -/
noncomputable def autoBiasMatrix (N : ℕ) (w : Fin N → ℝ) (K₁ K₂ : ℤ) :
    Matrix (Finset.Icc K₁ K₂) (Finset.Icc K₁ K₂) ℝ := fun k j ↦
  (if k.1 = j.1 then 1 else 0) + autoPairWeightSum w j.1 / (totalWeight w ^ 2) -
    (autoTripleWeightG w k.1 j.1 + autoTripleWeightH w k.1 j.1) /
      (totalWeight w * autoPairWeightSum w k.1)

/-- Definitional equality for `autoBiasMatrix`. -/
lemma autoBiasMatrix_def (N : ℕ) (w : Fin N → ℝ) (K₁ K₂ : ℤ) :
    autoBiasMatrix N w K₁ K₂ = fun k j ↦
      (if k.1 = j.1 then 1 else 0) + autoPairWeightSum w j.1 / (totalWeight w ^ 2) -
        (autoTripleWeightG w k.1 j.1 + autoTripleWeightH w k.1 j.1) /
          (totalWeight w * autoPairWeightSum w k.1) := by unfold autoBiasMatrix; rfl

/-- Entrywise evaluation of `autoBiasMatrix`. -/
@[simp]
lemma autoBiasMatrix_apply (N : ℕ) (w : Fin N → ℝ) (K₁ K₂ : ℤ) (k j : Finset.Icc K₁ K₂) :
    autoBiasMatrix N w K₁ K₂ k j =
      (if k.1 = j.1 then 1 else 0) + autoPairWeightSum w j.1 / (totalWeight w ^ 2) -
        (autoTripleWeightG w k.1 j.1 + autoTripleWeightH w k.1 j.1) /
          (totalWeight w * autoPairWeightSum w k.1) := by rw [autoBiasMatrix_def]

private lemma sum_Icc_ite_eq {K₁ K₂ : ℤ} (f : Finset.Icc K₁ K₂ → ℝ) (m : ℤ) :
    (∑ j : Finset.Icc K₁ K₂, if m = j.1 then f j else 0) =
      if h : m ∈ Finset.Icc K₁ K₂ then f ⟨m, h⟩ else 0 := by
  by_cases hm : m ∈ Finset.Icc K₁ K₂
  · rw [dite_eq_left hm, Finset.sum_eq_single ⟨m, hm⟩
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Subtype.ext h.symm)))
      fun hmem ↦ (hmem (Finset.mem_univ _)).elim]; simp
  · rw [dite_eq_right hm]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hm (h ▸ j.2))

private lemma sum_mul_gamma_eq {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) (K₁ K₂ : ℤ)
    (f : Fin N → ℤ) (r : ℤ → ℤ) (i : Fin N)
    (hsupp : ∀ m : ℤ, m ∉ Finset.Icc K₁ K₂ → γ m = 0)
    (hfr : ∀ (j : Fin N) (m : ℤ), f j = m ↔ (j.1 : ℤ) - (i.1 : ℤ) = r m) :
    (∑ j : Fin N, w j * γ (f j)) = ∑ m : Finset.Icc K₁ K₂,
      (if validAutoLag N (r m.1) i.1 then w (shiftOrSelf i (r m.1)) else 0) * γ m.1 := by
  have heq : ∀ j : Fin N, w j * γ (f j) =
      ∑ m : Finset.Icc K₁ K₂, if (j.1 : ℤ) - (i.1 : ℤ) = r m.1 then w j * γ m.1 else 0 := fun j ↦ by
    have hsum : γ (f j) = ∑ m : Finset.Icc K₁ K₂, if f j = m.1 then γ m.1 else 0 := by
      rw [sum_Icc_ite_eq (fun m ↦ γ m.1) (f j)]
      by_cases hm : f j ∈ Finset.Icc K₁ K₂ <;> simp [hm, hsupp]
    rw [hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h1 : f j = m.1
    · simp [h1, (hfr j m.1).mp h1]
    · have h2 : ¬((j.1 : ℤ) - (i.1 : ℤ) = r m.1) := fun h ↦ h1 ((hfr j m.1).mpr h)
      simp [h1, h2]
  simp_rw [heq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hr : validAutoLag N (r m.1) i.1
  · have hj : ∀ j : Fin N, ((j.1 : ℤ) - (i.1 : ℤ) = r m.1) ↔ j = shiftOrSelf i (r m.1) := fun j ↦
      ⟨fun _ ↦ by ext; zify; rw [coe_shiftOrSelf i _ hr]; omega,
       by rintro rfl; rw [coe_shiftOrSelf i _ hr]; ring⟩
    simp [hr, hj]
  · simp only [hr, ↓reduceIte, zero_mul]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hjr ↦ False.elim <| hr <| by
      rw [validAutoLag_def]; exact ⟨i.2, by omega, by omega⟩

private lemma sum_weighted_lag_gamma_eq {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ) (K₁ K₂ k : ℤ)
    (f : Fin N → Fin N → ℤ) (r : ℤ → ℤ)
    (hsupp : ∀ m : ℤ, m ∉ Finset.Icc K₁ K₂ → γ m = 0)
    (hfr : ∀ (i j : Fin N) (m : ℤ), f i j = m ↔ (j.1 : ℤ) - (i.1 : ℤ) = r m) :
    (∑ i : Fin N, ∑ j : Fin N, if validAutoLag N k i.1 then
      w i * w (shiftOrSelf i k) * w j * γ (f i j) else 0) = ∑ m : Finset.Icc K₁ K₂,
      (∑ i : Fin N, if validAutoLag N k i.1 ∧ validAutoLag N (r m.1) i.1 then
        w i * w (shiftOrSelf i k) * w (shiftOrSelf i (r m.1)) else 0) * γ m.1 := by
  calc _ = ∑ i : Fin N, ∑ m : Finset.Icc K₁ K₂,
            (if validAutoLag N k i.1 ∧ validAutoLag N (r m.1) i.1 then
              w i * w (shiftOrSelf i k) * w (shiftOrSelf i (r m.1)) else 0) * γ m.1 :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hk : validAutoLag N k i.1
          · have h1 : (∑ j : Fin N, w i * w (shiftOrSelf i k) * w j * γ (f i j)) =
                w i * w (shiftOrSelf i k) * ∑ j : Fin N, w j * γ (f i j) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            simp only [hk, ↓reduceIte, true_and, h1,
              sum_mul_gamma_eq w γ K₁ K₂ (f i) r i hsupp (hfr i), Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
          · simp [hk]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]

/-- Pure algebraic identity rewriting `γ k + autoCovarianceBias w γ k` as matrix multiplication
`autoBiasMatrix N w K₁ K₂ *ᵥ γ` when `γ` vanishes outside `Finset.Icc K₁ K₂` (Eqs. (28)–(31)). -/
theorem autocovariance_add_bias_eq_matrix_mul {N : ℕ} (w : Fin N → ℝ) (γ : ℤ → ℝ)
    (K₁ K₂ : ℤ) (hsupp : ∀ m : ℤ, m ∉ Finset.Icc K₁ K₂ → γ m = 0) (k : Finset.Icc K₁ K₂) :
    γ k.1 + autoCovarianceBias w γ k.1 = (autoBiasMatrix N w K₁ K₂ *ᵥ fun j ↦ γ j.1) k := by
  have h1 : (∑ j : Finset.Icc K₁ K₂, (if k.1 = j.1 then (1 : ℝ) else 0) * γ j.1) = γ k.1 := by
    simp only [ite_mul, one_mul, zero_mul, sum_Icc_ite_eq (fun j ↦ γ j.1) k.1, dite_eq_left k.2]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) =
      ∑ m : Finset.Icc K₁ K₂, autoPairWeightSum w m.1 * γ m.1 := by
    have hmul : ∀ i : Fin N, (∑ j : Fin N, w i * w j * γ ((j.1 : ℤ) - (i.1 : ℤ))) =
        w i * ∑ j : Fin N, w j * γ ((j.1 : ℤ) - (i.1 : ℤ)) := fun i ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hmul, sum_mul_gamma_eq w γ K₁ K₂ (fun j ↦ (j.1 : ℤ) - _) (fun m ↦ m) _ hsupp
      fun _ _ ↦ Iff.rfl, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [autoPairWeightSum_eq_ite, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, if validAutoLag N k.1 i.1 then
      w i * w (shiftOrSelf i k.1) * w j *
        (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k.1 - (j.1 : ℤ))) else 0) =
      ∑ m : Finset.Icc K₁ K₂,
        (autoTripleWeightG w k.1 m.1 + autoTripleWeightH w k.1 m.1) * γ m.1 := by
    have heq : ∀ i j : Fin N, (if validAutoLag N k.1 i.1 then w i * w (shiftOrSelf i k.1) * w j *
        (γ ((j.1 : ℤ) - (i.1 : ℤ)) + γ ((i.1 : ℤ) + k.1 - (j.1 : ℤ))) else 0) =
        (if validAutoLag N k.1 i.1 then
          w i * w (shiftOrSelf i k.1) * w j * γ ((j.1 : ℤ) - (i.1 : ℤ)) else 0) +
        (if validAutoLag N k.1 i.1 then
          w i * w (shiftOrSelf i k.1) * w j * γ ((i.1 : ℤ) + k.1 - (j.1 : ℤ)) else 0) :=
      fun _ _ ↦ by split_ifs <;> ring
    simp_rw [heq, Finset.sum_add_distrib]
    rw [sum_weighted_lag_gamma_eq w γ K₁ K₂ k.1 (fun i j ↦ (j.1 : ℤ) - (i.1 : ℤ))
        (fun m ↦ m) hsupp fun _ _ _ ↦ Iff.rfl,
      sum_weighted_lag_gamma_eq w γ K₁ K₂ k.1 (fun i j ↦ (i.1 : ℤ) + k.1 - (j.1 : ℤ))
        (fun m ↦ k.1 - m) hsupp fun _ _ _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← autoTripleWeightG_eq_ite, ← autoTripleWeightH_eq_sum_sub]; ring
  rw [autoCovarianceBias_eq_ite, hsplit, h2]
  change γ k.1 + ((totalWeight w ^ 2)⁻¹ * _ - (totalWeight w * autoPairWeightSum w k.1)⁻¹ * _) =
    ∑ j : Finset.Icc K₁ K₂, autoBiasMatrix N w K₁ K₂ k j * γ j.1
  simp_rw [autoBiasMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    h1, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_add_distrib]; simp only [add_mul]; ring

/-- Matrix-vector expectation identity `\mathbb{E}[\mathbf{C}] = \mathbf{A}\boldsymbol{\gamma}`
when the true autocovariance `\gamma` vanishes outside `Finset.Icc K₁ K₂` (Eqs. (28)–(30)). -/
theorem integral_gappyAutocovariance_eq_matrix_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    {N : ℕ} (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ) (K₁ K₂ : ℤ)
    (_hK₁ : -(N - 1 : ℤ) ≤ K₁) (_hK₂ : K₂ ≤ (N - 1 : ℤ)) (hD : totalWeight w ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc K₁ K₂, autoPairWeightSum w k ≠ 0)
    (hZ : ∀ i ω, w i * Z i ω = w i * X i.1 ω)
    (hsupp : ∀ m : ℤ, m ∉ Finset.Icc K₁ K₂ → ProbabilityTheory.autocovariance X μ m = 0)
    (k : Finset.Icc K₁ K₂) :
    ∫ ω, gappyAutocovariance w (fun i ↦ Z i ω) k.1 ∂μ =
      (autoBiasMatrix N w K₁ K₂ *ᵥ fun j ↦ ProbabilityTheory.autocovariance X μ j.1) k := by
  rw [integral_gappyAutocovariance_eq hX w Z k.1 hD (hWk k.1 k.2) hZ,
    autocovariance_add_bias_eq_matrix_mul w (ProbabilityTheory.autocovariance X μ) K₁ K₂ hsupp k]

end BiasMatrix

section CorrectedAutocovariance

/-- Bessel-corrected autocovariance estimator `\hat{\mathbf{C}} = \mathbf{A}^{-1}\mathbf{C}` on
the lag window `[K_1, K_2]` (Eq. (36)). -/
noncomputable def correctedAutocovariance (N : ℕ) (w z : Fin N → ℝ) (K₁ K₂ : ℤ) :
    Finset.Icc K₁ K₂ → ℝ :=
  (autoBiasMatrix N w K₁ K₂)⁻¹ *ᵥ fun j ↦ gappyAutocovariance w z j.1

/-- Definitional equality for `correctedAutocovariance`. -/
lemma correctedAutocovariance_def (N : ℕ) (w z : Fin N → ℝ) (K₁ K₂ : ℤ) :
    correctedAutocovariance N w z K₁ K₂ =
      (autoBiasMatrix N w K₁ K₂)⁻¹ *ᵥ fun j ↦ gappyAutocovariance w z j.1 := by
  unfold correctedAutocovariance; rfl

/-- Entrywise evaluation of `correctedAutocovariance`. -/
@[simp] lemma correctedAutocovariance_apply (N : ℕ) (w z : Fin N → ℝ) (K₁ K₂ : ℤ)
    (k : Finset.Icc K₁ K₂) : correctedAutocovariance N w z K₁ K₂ k =
      ((autoBiasMatrix N w K₁ K₂)⁻¹ *ᵥ fun j ↦ gappyAutocovariance w z j.1) k := by
  rw [correctedAutocovariance_def]

/-- Unbiasedness of the Bessel-corrected autocovariance estimator `\hat{\mathbf{C}}` whenever
`\mathbf{A}` is invertible and `\gamma` vanishes outside `[K_1, K_2]` (Eq. (36)). -/
theorem integral_correctedAutocovariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ℤ → Ω → ℝ} (hX : ProbabilityTheory.IsWeaklyStationary X μ)
    {N : ℕ} (w : Fin N → ℝ) (Z : Fin N → Ω → ℝ) (K₁ K₂ : ℤ)
    (hK₁ : -(N - 1 : ℤ) ≤ K₁) (hK₂ : K₂ ≤ (N - 1 : ℤ)) (hD : totalWeight w ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc K₁ K₂, autoPairWeightSum w k ≠ 0)
    (hZ : ∀ i ω, w i * Z i ω = w i * X i.1 ω)
    (hsupp : ∀ m : ℤ, m ∉ Finset.Icc K₁ K₂ → ProbabilityTheory.autocovariance X μ m = 0)
    (hA : IsUnit (autoBiasMatrix N w K₁ K₂).det) (k : Finset.Icc K₁ K₂) :
    ∫ ω, correctedAutocovariance N w (fun i ↦ Z i ω) K₁ K₂ k ∂μ =
      ProbabilityTheory.autocovariance X μ k.1 := by
  have hint (j : Finset.Icc K₁ K₂) :
      MeasureTheory.Integrable (fun ω ↦ gappyAutocovariance w (fun i ↦ Z i ω) j.1) μ := by
    have hcongr := funext fun ω ↦ gappyAutocovariance_congr_obs w _ _ j.1 fun i ↦ hZ i ω
    rw [hcongr]; exact integrable_gappyAutocovariance_of_stationary hX w j.1 hD (hWk j.1 j.2)
  simp_rw [correctedAutocovariance_apply, Matrix.mulVec, dotProduct]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul _]
  simp_rw [MeasureTheory.integral_const_mul,
    integral_gappyAutocovariance_eq_matrix_mul hX w Z K₁ K₂ hK₁ hK₂ hD hWk hZ hsupp]
  change ((autoBiasMatrix N w K₁ K₂)⁻¹ *ᵥ
      (autoBiasMatrix N w K₁ K₂ *ᵥ fun j ↦ ProbabilityTheory.autocovariance X μ j.1)) k = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

/-- Identity `\hat{C}_0 = \hat{s}^2` for binary weights `w_i \in \{0, 1\}` (Section 3.2, line 648):
the lag-0 Bessel-corrected autocovariance equals `s^2 + \hat{\sigma}_{\bar{z}}^2`. -/
theorem correctedAutocovariance_zero_eq_correctedSampleVariance {N : ℕ} {w : Fin N → ℝ}
    (hw : IsBinaryWeights w) (z : Fin N → ℝ) {K₁ K₂ : ℤ} (h0 : (0 : ℤ) ∈ Finset.Icc K₁ K₂)
    (hD : totalWeight w ≠ 0) (hA : IsUnit (autoBiasMatrix N w K₁ K₂).det) :
    correctedAutocovariance N w z K₁ K₂ ⟨0, h0⟩ =
      gappySampleVariance w z +
        (totalWeight w ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, w i * w j *
          (if h : (j.1 : ℤ) - (i.1 : ℤ) ∈ Finset.Icc K₁ K₂ then
            correctedAutocovariance N w z K₁ K₂ ⟨(j.1 : ℤ) - (i.1 : ℤ), h⟩ else 0) := by
  have h0' (i : Fin N) : validAutoLag N 0 i.1 := by
    rw [validAutoLag_def]; exact ⟨i.2, by omega, by omega⟩
  have hW0 : autoPairWeightSum w 0 = totalWeight w := by
    rw [autoPairWeightSum_def, totalWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : shiftFin i.1 0 (h0' i).nonneg (h0' i).lt = i := by ext; zify; simp [coe_shiftFin]
    rw [dite_eq_left (h0' i), hs, hw.mul_self_eq]
  have hG0 (j : ℤ) : autoTripleWeightG w 0 j = autoPairWeightSum w j := by
    rw [autoTripleWeightG_eq_ite, autoPairWeightSum_eq_ite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs0 : shiftOrSelf i 0 = i := by ext; zify; rw [coe_shiftOrSelf i 0 (h0' i)]; omega
    by_cases hj : validAutoLag N j i.1 <;> simp [h0' i, hj, hs0, mul_comm (w i), hw.mul_self_eq]
  have hH0 (j : ℤ) : autoTripleWeightH w 0 j = autoPairWeightSum w j := by
    rw [autoTripleWeightH_eq_ite, autoPairWeightSum_eq_ite]; simp_rw [sub_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hj : validAutoLag N j i.1 <;> simp [hj, mul_assoc, hw.mul_self_eq]
  set A := autoBiasMatrix N w K₁ K₂; set Chat := correctedAutocovariance N w z K₁ K₂
  have hrow0 := congr_fun (by
    dsimp only [Chat]; rw [correctedAutocovariance_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec] :
    A *ᵥ Chat = fun j : Finset.Icc K₁ K₂ ↦ gappyAutocovariance w z j.1) ⟨0, h0⟩
  change (∑ j : Finset.Icc K₁ K₂, A ⟨0, h0⟩ j * Chat j) = gappyAutocovariance w z 0 at hrow0
  have hentry (j : Finset.Icc K₁ K₂) : A ⟨0, h0⟩ j = (if (0 : ℤ) = j.1 then 1 else 0) -
      autoPairWeightSum w j.1 / (totalWeight w ^ 2) := by
    dsimp only [A]; rw [autoBiasMatrix_apply, hW0, hG0, hH0]; field_simp [hD]; ring
  simp_rw [hentry, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    sum_Icc_ite_eq Chat 0, dite_eq_left h0,
    gappyAutocovariance_zero_eq_gappySampleVariance hw z] at hrow0
  have hsum : (∑ m : Finset.Icc K₁ K₂, (autoPairWeightSum w m.1 / (totalWeight w ^ 2)) * Chat m) =
      (totalWeight w ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, w i * w j *
        (if h : (j.1 : ℤ) - (i.1 : ℤ) ∈ Finset.Icc K₁ K₂ then
          Chat ⟨(j.1 : ℤ) - (i.1 : ℤ), h⟩ else 0) := by
    simp_rw [div_eq_inv_mul, mul_assoc]; rw [← Finset.mul_sum]; congr 1
    calc _ = ∑ m : Finset.Icc K₁ K₂, ∑ p : Fin N × Fin N,
            if (p.2.1 : ℤ) - (p.1.1 : ℤ) = m.1 then w p.1 * w p.2 * Chat m else 0 :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [autoPairWeightSum_eq_sum_pairs, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
      _ = ∑ p : Fin N × Fin N, w p.1 * w p.2 *
            (∑ m : Finset.Icc K₁ K₂, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = m.1 then Chat m else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
      _ = _ := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by
              rw [sum_Icc_ite_eq Chat ((j.1 : ℤ) - (i.1 : ℤ)), ← mul_assoc]
  linarith

end CorrectedAutocovariance

section FullRangeSingularity

private lemma sum_Icc_fullRange_shift_aff {N : ℕ} (w : Fin N → ℝ) (i : Fin N) (r rb : ℤ → ℤ)
    (hmem : ∀ b : Fin N, rb b.1 ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ))
    (h1 : ∀ t : ℤ, rb ((i.1 : ℤ) + r t) = t) (h2 : ∀ b : Fin N, (i.1 : ℤ) + r (rb b.1) = b.1) :
    (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
      if validAutoLag N (r j.1) i.1 then w (shiftOrSelf i (r j.1)) else 0) = totalWeight w := by
  rw [← Finset.sum_filter, totalWeight_def]
  refine Finset.sum_nbij' (fun j ↦ shiftOrSelf i (r j.1)) (fun b ↦ ⟨rb b.1, hmem b⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [validAutoLag_def, h2 b]
      exact ⟨i.2, Int.natCast_nonneg b.1, by exact_mod_cast b.2⟩⟩)
    (fun j hj ↦ by
      ext; zify; rw [coe_shiftOrSelf i _ (Finset.mem_filter.mp hj).2]; exact h1 j.1)
    (fun b _ ↦ by
      have hb : validAutoLag N (r (rb b.1)) i.1 := by
        rw [validAutoLag_def, h2 b]; exact ⟨i.2, Int.natCast_nonneg b.1, by exact_mod_cast b.2⟩
      ext; zify; rw [coe_shiftOrSelf i _ hb, h2 b])
    (fun _ _ ↦ rfl)

private lemma sum_Icc_triple_fullRange {N : ℕ} (w : Fin N → ℝ) (k : ℤ) (r : ℤ → ℤ)
    (hr : ∀ i : Fin N, validAutoLag N k i.1 →
      (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
        if validAutoLag N (r j.1) i.1 then w (shiftOrSelf i (r j.1)) else 0) = totalWeight w) :
    (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
      ∑ i : Fin N, if validAutoLag N k i.1 ∧ validAutoLag N (r j.1) i.1 then
        w i * w (shiftOrSelf i k) * w (shiftOrSelf i (r j.1)) else 0) =
      totalWeight w * autoPairWeightSum w k := by
  rw [Finset.sum_comm]
  calc _ = ∑ i : Fin N, (if validAutoLag N k i.1 then w i * w (shiftOrSelf i k) else 0) *
            totalWeight w := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hk : validAutoLag N k i.1
          · simp only [hk, ↓reduceIte, true_and, ← hr i hk, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
          · simp [hk]
    _ = totalWeight w * autoPairWeightSum w k := by
        rw [← Finset.sum_mul, ← autoPairWeightSum_eq_ite, mul_comm]

/-- Every row sum of `autoBiasMatrix` on the full lag range `[-(N - 1), N - 1]` vanishes
(Section 3.2, lines 635–639). -/
theorem autoBiasMatrix_fullRange_rowSum_zero {N : ℕ} (w : Fin N → ℝ) (_hN : 1 ≤ N)
    (hD : totalWeight w ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), autoPairWeightSum w k ≠ 0)
    (k : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ)) :
    ∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
      autoBiasMatrix N w (-(N - 1 : ℤ)) (N - 1 : ℤ) k j = 0 := by
  have hmem : ∀ a b : Fin N,
      (b.1 : ℤ) - (a.1 : ℤ) ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ) := fun a b ↦ by
    rw [Finset.mem_Icc]; have := a.2; have := b.2; exact ⟨by omega, by omega⟩
  have h1 : (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
      if k.1 = j.1 then (1 : ℝ) else 0) = 1 := by
    rw [sum_Icc_ite_eq (fun _ ↦ (1 : ℝ)) k.1, dite_eq_left k.2]
  have h2 : (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), autoPairWeightSum w j.1) =
      totalWeight w ^ 2 := by
    calc _ = ∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), ∑ p : Fin N × Fin N,
            if (p.2.1 : ℤ) - (p.1.1 : ℤ) = j.1 then w p.1 * w p.2 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ autoPairWeightSum_eq_sum_pairs w j.1
      _ = ∑ p : Fin N × Fin N, w p.1 * w p.2 *
            (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
              if (p.2.1 : ℤ) - (p.1.1 : ℤ) = j.1 then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = totalWeight w ^ 2 := by
          simp_rw [sum_Icc_ite_eq (fun _ ↦ (1 : ℝ)), dite_eq_left (hmem _ _), mul_one,
            Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, ← totalWeight_def]; ring
  have h3G : (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), autoTripleWeightG w k.1 j.1) =
      totalWeight w * autoPairWeightSum w k.1 := by
    simp_rw [autoTripleWeightG_eq_ite]
    exact sum_Icc_triple_fullRange w k.1 (fun j ↦ j) fun i _ ↦ sum_Icc_fullRange_shift_aff w i
      (fun j ↦ j) (fun b ↦ b - (i.1 : ℤ)) (fun b ↦ hmem i b) (fun _ ↦ by ring) (fun _ ↦ by ring)
  have h3H : (∑ j : Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), autoTripleWeightH w k.1 j.1) =
      totalWeight w * autoPairWeightSum w k.1 := by
    simp_rw [autoTripleWeightH_eq_sum_sub]
    refine sum_Icc_triple_fullRange w k.1 (fun j ↦ k.1 - j) fun i hk ↦ ?_
    have := (validAutoLag_def N k.1 i.1).mp hk
    exact sum_Icc_fullRange_shift_aff w i (fun j ↦ k.1 - j) (fun b ↦ k.1 + (i.1 : ℤ) - b)
      (fun b ↦ by rw [Finset.mem_Icc]; have := b.2; exact ⟨by omega, by omega⟩)
      (fun _ ↦ by ring) (fun _ ↦ by ring)
  simp_rw [autoBiasMatrix_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    div_eq_inv_mul, ← Finset.mul_sum]
  rw [h1, h2, Finset.sum_add_distrib, h3G, h3H]
  have hWk_ne : autoPairWeightSum w k.1 ≠ 0 := hWk k.1 k.2
  field_simp [hD, hWk_ne]; ring

/-- Singularity of `autoBiasMatrix` on the full lag range `[-(N - 1), N - 1]`:
`\det(\mathbf{A}) = 0` (Section 3.2, lines 635–639). -/
theorem autoBiasMatrix_fullRange_det_eq_zero {N : ℕ} (w : Fin N → ℝ) (hN : 1 ≤ N)
    (hD : totalWeight w ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ), autoPairWeightSum w k ≠ 0) :
    (autoBiasMatrix N w (-(N - 1 : ℤ)) (N - 1 : ℤ)).det = 0 := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ) := by
    rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ (1 : ℝ), fun hz ↦ one_ne_zero (congr_fun hz ⟨0, h0⟩), ?_⟩
  ext k; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  exact autoBiasMatrix_fullRange_rowSum_zero w hN hD hWk k

end FullRangeSingularity

section ConcreteBenchmark

private lemma autoBiasMatrix_three_one_zero_entry (h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) 0) :
    autoBiasMatrix 3 (fun _ ↦ (1 : ℝ)) 0 0 ⟨0, h0⟩ ⟨0, h0⟩ = 2 / 3 := by
  rw [autoBiasMatrix_apply, totalWeight_def, autoPairWeightSum_def,
    autoTripleWeightG_def, autoTripleWeightH_def]
  simp [validAutoLag_def]; norm_num

/-- For `N = 3`, uniform unit weights `w = 1`, and lag `K₁ = K₂ = 0`, the bias matrix
`autoBiasMatrix 3 (fun _ ↦ 1) 0 0` has determinant `2 / 3` and is invertible. -/
theorem autoBiasMatrix_three_one_zero_isUnit :
    IsUnit (autoBiasMatrix 3 (fun _ ↦ (1 : ℝ)) 0 0).det := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) 0 := by simp
  have hsub : Subsingleton (Finset.Icc (0 : ℤ) 0) :=
    ⟨fun a b ↦ by ext; have := Finset.mem_Icc.mp a.2; have := Finset.mem_Icc.mp b.2; omega⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, h0⟩, autoBiasMatrix_three_one_zero_entry h0]
  exact IsUnit.mk0 (2 / 3 : ℝ) (by norm_num)

/-- For `N = 3` and uniform unit weights `w = 1` on lag `0`, Bessel's correction recovers
`N / (N - 1) = 3 / 2`: `\hat{C}_0 = (3 / 2) C_0`. -/
theorem correctedAutocovariance_three_one_zero_eq (z : Fin 3 → ℝ) :
    correctedAutocovariance 3 (fun _ ↦ (1 : ℝ)) z 0 0 ⟨0, by simp⟩ =
      (3 / 2 : ℝ) * gappyAutocovariance (fun _ ↦ (1 : ℝ)) z 0 := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) 0 := by simp
  have hAC := congr_fun (by
    rw [correctedAutocovariance_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ autoBiasMatrix_three_one_zero_isUnit, Matrix.one_mulVec] :
    autoBiasMatrix 3 (fun _ ↦ (1 : ℝ)) 0 0 *ᵥ
      correctedAutocovariance 3 (fun _ ↦ (1 : ℝ)) z 0 0 =
      fun j : Finset.Icc (0 : ℤ) 0 ↦ gappyAutocovariance (fun _ ↦ 1) z j.1) ⟨0, h0⟩
  have huniv : (Finset.univ : Finset (Finset.Icc (0 : ℤ) 0)) = {⟨0, h0⟩} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext
    have := Finset.mem_Icc.mp x.2; dsimp only; omega
  simp only [Matrix.mulVec, dotProduct, huniv, Finset.sum_singleton,
    autoBiasMatrix_three_one_zero_entry h0] at hAC; linarith

end ConcreteBenchmark

end Papers.arxiv_2304_13997
