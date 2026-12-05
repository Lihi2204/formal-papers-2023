module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aojun Li, Keying Ye, Min Wang, "Objective
   Bayesian analysis for the generalized exponential distribution", arXiv:2309.13432 (v1),
   https://arxiv.org/abs/2309.13432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.RatioOfUniforms
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2309_13432.Basic
public import Papers.arxiv_2309_13432.LogRatioOfUniforms
public import Papers.arxiv_2309_13432.PosteriorPropriety
public import Papers.arxiv_2309_13432.RatioOfUniforms

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Ratio-of-Uniforms Posterior Sampling and Algorithm 1 Joint Recovery

This module connects the generalized ratio-of-uniforms (RoU) representation from
`PaperLib.Probability.Distributions.RatioOfUniforms` and the two-stage conditional Gamma
sampling scheme in Algorithm 1 (`\label{alg:rou}`, Section 3 of `arXiv:2309.13432v1`) directly to
the normalized posterior probability measures `marginalPosteriorMeasure` and
`jointPosteriorMeasure`.

## Main declarations

- `Papers.arxiv_2309_13432.logMarginalPosteriorMeasure`,
  `Papers.arxiv_2309_13432.isProbabilityMeasure_logMarginalPosteriorMeasure`,
  `Papers.arxiv_2309_13432.isProbabilityMeasure_logMarginalPosteriorMeasure_of_one_lt`,
  `Papers.arxiv_2309_13432.map_exp_logMarginalPosteriorMeasure_eq`: normalized log-marginal
  posterior probability measure of $Z = \ln \lambda$ and pushforward recovery of
  `marginalPosteriorMeasure` under `Real.exp`.
- `Papers.arxiv_2309_13432.isProbabilityMeasure_rouUniformMeasure_marginalPosterior`,
  `Papers.arxiv_2309_13432.map_rouRatio_rouUniformMeasure_marginalPosterior_eq`,
  `Papers.arxiv_2309_13432.hasPDF_rouRatio_rouUniformMeasure_marginalPosterior`,
  `Papers.arxiv_2309_13432.uniformMeasure_prod_rouRegion_marginalPosterior_eq`,
  `Papers.arxiv_2309_13432.cond_uniformMeasure_prod_eq_rouUniformMeasure_marginalPosterior`:
  direct positive-support RoU measure, exact pushforward to `marginalPosteriorMeasure`, `HasPDF`,
  and uniform rejection sampling on $(0, a(r)] \times (b^-(r), b^+(r)]$.
- `Papers.arxiv_2309_13432.isProbabilityMeasure_rouUniformMeasureReal_logMarginalPosterior`,
  `Papers.arxiv_2309_13432.map_rouRatio_rouUniformMeasureReal_logMarginalPosterior_eq`,
  `Papers.arxiv_2309_13432.map_exp_rouRatio_rouUniformMeasureReal_logMarginalPosterior_eq`,
  `Papers.arxiv_2309_13432.hasPDF_rouRatio_rouUniformMeasureReal_logMarginalPosterior`,
  `Papers.arxiv_2309_13432.cond_uniformMeasure_prod_eq_rouUniformMeasureReal_logMarginalPosterior`
  — whole-line log-RoU probability measure, pushforward under `Real.exp ∘ rouRatio r`, `HasPDF`,
  and uniform rejection sampling on $(0, a_{\mathrm{real}}(r)] \times [b_{\mathrm{real}}^-(r),
  b_{\mathrm{real}}^+(r)]$.
- `Papers.arxiv_2309_13432.condPosteriorAlphaKernel`,
  `Papers.arxiv_2309_13432.condPosteriorAlphaKernel_apply_of_pos`,
  `Papers.arxiv_2309_13432.isMarkovKernel_condPosteriorAlphaKernel`,
  `Papers.arxiv_2309_13432.compProd_marginalPosteriorMeasure_condPosteriorAlphaKernel`,
  `Papers.arxiv_2309_13432.algorithm1_direct_rou_eq_jointPosteriorMeasure`,
  `Papers.arxiv_2309_13432.algorithm1_log_rou_eq_jointPosteriorMeasure`,
  `Papers.arxiv_2309_13432.algorithm1_iid_pi_eq_jointPosteriorMeasure`:
  exact Algorithm 1 conditional Gamma Markov kernel, `Measure.compProd` joint-posterior recovery,
  and $M$-sample i.i.d. product law `Measure.pi`.

## Source correspondence

- `Version_1.tex` (`arXiv:2309.13432v1`, lines 190–241).

## Formalization Notes

- For whole-line log-RoU rejection sampling at $b = 1$, finiteness of $b_{\mathrm{real}}^-(r)$
  requires $r(n - a) \ge 1$ (fulfilled by Algorithm 1's default $r = 1$ when $a = 1, n \ge 2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_13432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Log-marginal posterior probability measure and exponential pushforward -/

/-- Normalized marginal posterior probability measure of $Z = \ln \lambda$ on $\mathbb{R}$. -/
def logMarginalPosteriorMeasure {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (volume.withDensity fun z ↦ ENNReal.ofReal (logMarginalPosterior x a b z))
    Set.univ

/-- Definitional unfolding of `logMarginalPosteriorMeasure`. -/
theorem logMarginalPosteriorMeasure_def {n : ℕ} (x : Fin n → ℝ) (a b : ℝ) :
    logMarginalPosteriorMeasure x a b =
      ProbabilityTheory.cond
        (volume.withDensity fun z ↦ ENNReal.ofReal (logMarginalPosterior x a b z)) Set.univ :=
  (rfl)

private theorem integral_logMarginalPosterior_pos_of_integrable {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    0 < ∫ z : ℝ, logMarginalPosterior x a b z := by
  rw [integral_logMarginalPosterior_eq_integral_marginalPosterior]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ (marginalPosterior_pos hx hna hlam).le)
    h_int]
  have h_sub : Ioc (0 : ℝ) 1 ⊆ Function.support (marginalPosterior x a b) ∩ Ioi 0 :=
    fun lam hlam ↦ ⟨(marginalPosterior_pos hx hna hlam.1).ne', hlam.1⟩
  exact (by simp : (0 : ℝ≥0∞) < volume (Ioc (0 : ℝ) 1)).trans_le (measure_mono h_sub)

private theorem unnormLogMarginal_univ {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (volume.withDensity fun z ↦ ENNReal.ofReal (logMarginalPosterior x a b z)) Set.univ =
      ENNReal.ofReal (∫ lam in Ioi 0, marginalPosterior x a b lam) := by
  have h_int_z := (integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior x a b).mp
    h_int
  have h_nn : 0 ≤ᵐ[volume] logMarginalPosterior x a b :=
    ae_of_all _ fun z ↦ (logMarginalPosterior_pos hx hna z).le
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h_int_z h_nn,
    integral_logMarginalPosterior_eq_integral_marginalPosterior]

private theorem isProbabilityMeasure_logMarginalPosteriorMeasure_of_integrable {n : ℕ}
    [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    IsProbabilityMeasure (logMarginalPosteriorMeasure x a b) := by
  rw [logMarginalPosteriorMeasure_def]
  have h_mass := unnormLogMarginal_univ hx hna h_int
  have h_pos : 0 < ∫ lam in Ioi 0, marginalPosterior x a b lam := by
    rw [← integral_logMarginalPosterior_eq_integral_marginalPosterior]
    exact integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [h_mass]; exact (ENNReal.ofReal_pos.mpr h_pos).ne')
    (by rw [h_mass]; exact ENNReal.ofReal_ne_top)

/-- `logMarginalPosteriorMeasure x a b` is a probability measure under $n \ge 2$, non-constant
$x_i > 0$, $a \ge 1$, and $(b < 1 \land a - 1 < n) \lor (b = 1 \land a < n)$. -/
theorem isProbabilityMeasure_logMarginalPosteriorMeasure {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IsProbabilityMeasure (logMarginalPosteriorMeasure x a b) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact isProbabilityMeasure_logMarginalPosteriorMeasure_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)

/-- `logMarginalPosteriorMeasure x a b` is a probability measure for $a > 1$ (any $n \ge 1$). -/
theorem isProbabilityMeasure_logMarginalPosteriorMeasure_of_one_lt {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (ha : 1 < a)
    (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) :
    IsProbabilityMeasure (logMarginalPosteriorMeasure x a b) := by
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact isProbabilityMeasure_logMarginalPosteriorMeasure_of_integrable hx hna
    (integrableOn_marginalPosterior_Ioi_of_one_lt hx ha h_cond)

private theorem marginalPosteriorMeasure_eq_withDensity {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    marginalPosteriorMeasure x a b =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun lam ↦
        ENNReal.ofReal (marginalPosterior x a b lam / ∫ y in Ioi 0, marginalPosterior x a b y) := by
  let Z : ℝ := ∫ y in Ioi 0, marginalPosterior x a b y
  have hZ_pos : 0 < Z := by
    dsimp [Z]
    rw [← integral_logMarginalPosterior_eq_integral_marginalPosterior]
    exact integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] marginalPosterior x a b :=
    (ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ (marginalPosterior_pos hx hna hlam).le
  have h_univ : ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam)) Set.univ = ENNReal.ofReal Z := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal h_int h_nn]
  ext s hs
  rw [marginalPosteriorMeasure_def, ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
    h_univ, withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_const_mul _ (measurable_marginalPosterior x a b).ennreal_ofReal]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun lam _ ↦ ?_
  rw [← ENNReal.ofReal_inv_of_pos hZ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
    inv_mul_eq_div]

private theorem logMarginalPosteriorMeasure_eq_withDensity {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    logMarginalPosteriorMeasure x a b =
      volume.withDensity fun z ↦
        ENNReal.ofReal (logMarginalPosterior x a b z / ∫ y : ℝ, logMarginalPosterior x a b y) := by
  let Z : ℝ := ∫ y : ℝ, logMarginalPosterior x a b y
  have hZ_pos : 0 < Z := integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  have h_univ : (volume.withDensity
      fun z ↦ ENNReal.ofReal (logMarginalPosterior x a b z)) Set.univ = ENNReal.ofReal Z := by
    dsimp [Z]
    rw [integral_logMarginalPosterior_eq_integral_marginalPosterior]
    exact unnormLogMarginal_univ hx hna h_int
  ext s hs
  rw [logMarginalPosteriorMeasure_def, ProbabilityTheory.cond_apply MeasurableSet.univ,
    Set.univ_inter, h_univ, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_logMarginalPosterior x a b).ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [← ENNReal.ofReal_inv_of_pos hZ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
    inv_mul_eq_div]

/-- Pushing forward `logMarginalPosteriorMeasure x a b` under `Real.exp` recovers
`marginalPosteriorMeasure x a b`. -/
theorem map_exp_logMarginalPosteriorMeasure_eq {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (logMarginalPosteriorMeasure x a b).map exp = marginalPosteriorMeasure x a b := by
  let Z : ℝ := ∫ lam in Ioi 0, marginalPosterior x a b lam
  have h_univ_L : (volume.withDensity
      fun z ↦ ENNReal.ofReal (logMarginalPosterior x a b z)) Set.univ = ENNReal.ofReal Z :=
    unnormLogMarginal_univ hx hna h_int
  have h_nn_M : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] marginalPosterior x a b :=
    (ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ (marginalPosterior_pos hx hna hlam).le
  have h_univ_M : ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam)) Set.univ = ENNReal.ofReal Z := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal h_int h_nn_M]
  have h_int_z : Integrable (logMarginalPosterior x a b) volume :=
    (integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior x a b).mp h_int
  ext s hs
  rw [Measure.map_apply measurable_exp hs, logMarginalPosteriorMeasure_def,
    marginalPosteriorMeasure_def, ProbabilityTheory.cond_apply MeasurableSet.univ,
    ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter, Set.univ_inter,
    h_univ_L, h_univ_M]
  congr 1
  rw [withDensity_apply _ (measurable_exp hs), withDensity_apply _ hs, Measure.restrict_restrict hs]
  have h_nn_L : 0 ≤ᵐ[volume.restrict (exp ⁻¹' s)] logMarginalPosterior x a b :=
    ae_of_all _ fun z ↦ (logMarginalPosterior_pos hx hna z).le
  have h_nn_Ms : 0 ≤ᵐ[volume.restrict (s ∩ Ioi (0 : ℝ))] marginalPosterior x a b :=
    (ae_restrict_mem (hs.inter measurableSet_Ioi)).mono fun lam hlam ↦
      (marginalPosterior_pos hx hna hlam.2).le
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_z.integrableOn h_nn_L,
    ← ofReal_integral_eq_lintegral_ofReal (h_int.mono_set inter_subset_right) h_nn_Ms]
  congr 1
  have h_im : exp '' (exp ⁻¹' s) = s ∩ Ioi (0 : ℝ) := by
    ext lam
    simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ioi]
    exact ⟨fun ⟨z, hz, heq⟩ ↦ ⟨heq ▸ hz, heq ▸ exp_pos z⟩,
      fun ⟨hs_lam, hpos⟩ ↦ ⟨log lam, by simpa [exp_log hpos] using hs_lam, exp_log hpos⟩⟩
  rw [← h_im, integral_image_eq_integral_deriv_smul_of_monotoneOn (measurable_exp hs)
    (fun z _ ↦ (hasDerivAt_exp z).hasDerivWithinAt) (exp_monotone.monotoneOn _)
    (marginalPosterior x a b)]
  refine setIntegral_congr_fun (measurable_exp hs) fun z _ ↦ ?_
  rw [smul_eq_mul, mul_comm, logMarginalPosterior_apply]

/-! ### Section 2: Direct RoU and Log-RoU sampling laws for $\lambda$ -/

private theorem rouUniformMeasure_marginalPosterior_isProb_and_map {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    IsProbabilityMeasure (rouUniformMeasure (marginalPosterior x a b) r) ∧
      (rouUniformMeasure (marginalPosterior x a b) r).map (rouRatio r) =
        marginalPosteriorMeasure x a b := by
  have hZ_pos : 0 < ∫ y in Ioi 0, marginalPosterior x a b y := by
    rw [← integral_logMarginalPosterior_eq_integral_marginalPosterior]
    exact integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  refine ⟨?_, ?_⟩
  · exact isProbabilityMeasure_rouUniformMeasure hr (measurable_marginalPosterior x a b)
      (fun _ hlam ↦ (marginalPosterior_pos hx hna hlam).le) h_int hZ_pos
  · rw [map_rouRatio_rouUniformMeasure_eq hr (measurable_marginalPosterior x a b)
      (fun _ hlam ↦ (marginalPosterior_pos hx hna hlam).le) h_int hZ_pos,
      marginalPosteriorMeasure_eq_withDensity hx hna h_int]

/-- `rouUniformMeasure (marginalPosterior x a b) r` is a probability measure whenever $r > -1$
and the marginal posterior is proper. -/
theorem isProbabilityMeasure_rouUniformMeasure_marginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) {r : ℝ}
    (hr : -1 < r) :
    IsProbabilityMeasure (rouUniformMeasure (marginalPosterior x a b) r) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  exact (rouUniformMeasure_marginalPosterior_isProb_and_map hx hna hr
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)).1

/-- Pushing forward `rouUniformMeasure (marginalPosterior x a b) r` along `rouRatio r` equals
`marginalPosteriorMeasure x a b`. -/
theorem map_rouRatio_rouUniformMeasure_marginalPosterior_eq {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (rouUniformMeasure (marginalPosterior x a b) r).map (rouRatio r) =
      marginalPosteriorMeasure x a b :=
  (rouUniformMeasure_marginalPosterior_isProb_and_map hx hna hr h_int).2

/-- Existence of a Lebesgue PDF (`HasPDF`) for `rouRatio r` under
`rouUniformMeasure (marginalPosterior x a b) r`. -/
theorem hasPDF_rouRatio_rouUniformMeasure_marginalPosterior {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    HasPDF (rouRatio r) (rouUniformMeasure (marginalPosterior x a b) r) volume := by
  have hZ_pos : 0 < ∫ y in Ioi 0, marginalPosterior x a b y := by
    rw [← integral_logMarginalPosterior_eq_integral_marginalPosterior]
    exact integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  exact hasPDF_rouRatio_rouUniformMeasure hr (measurable_marginalPosterior x a b)
    (fun _ hlam ↦ (marginalPosterior_pos hx hna hlam).le) h_int hZ_pos

/-- Acceptance probability of direct RoU rejection sampling on
`(0, rouBoundA] × (rouBoundBMinus, rouBoundBPlus]` for `b ≤ 0` and `r > 0`. -/
theorem uniformMeasure_prod_rouRegion_marginalPosterior_eq {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 0) {r : ℝ} (hr : 0 < r) :
    ((TauCeti.Probability.uniformMeasure 0 (rouBoundA (marginalPosterior x a b) r)).prod
        (TauCeti.Probability.uniformMeasure (rouBoundBMinus (marginalPosterior x a b) r)
          (rouBoundBPlus (marginalPosterior x a b) r)))
        (rouRegion (marginalPosterior x a b) r) =
      volume (rouRegion (marginalPosterior x a b) r) /
        ENNReal.ofReal (rouBoundA (marginalPosterior x a b) r *
          (rouBoundBPlus (marginalPosterior x a b) r -
            rouBoundBMinus (marginalPosterior x a b) r)) := by
  have : NeZero n := ⟨by omega⟩
  have hA : BddAbove
      ((fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) '' Ioi 0) :=
    bddAbove_rouBoundA_marginalPosterior hn hx hne ha hna hb (by linarith)
  have hA_pos : 0 < rouBoundA (marginalPosterior x a b) r := by
    have h1 : 0 < (marginalPosterior x a b 1) ^ (1 / (r + 1)) :=
      rpow_pos_of_pos (marginalPosterior_pos hx hna zero_lt_one) _
    exact h1.trans_le (rouBoundA_def _ _ ▸ le_csSup hA ⟨1, zero_lt_one, rfl⟩)
  exact uniformMeasure_prod_rouRegion_eq hA_pos
    (rouRegion_marginalPosterior_subset hn hx hne ha hna hb hr)

/-- Conditioning the product uniform distribution on `(0, rouBoundA] × (rouBoundBMinus,
rouBoundBPlus]` upon `rouRegion (marginalPosterior x a b) r` recovers `rouUniformMeasure`. -/
theorem cond_uniformMeasure_prod_eq_rouUniformMeasure_marginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) (hb : b ≤ 0) {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.cond
        ((TauCeti.Probability.uniformMeasure 0 (rouBoundA (marginalPosterior x a b) r)).prod
          (TauCeti.Probability.uniformMeasure (rouBoundBMinus (marginalPosterior x a b) r)
            (rouBoundBPlus (marginalPosterior x a b) r)))
        (rouRegion (marginalPosterior x a b) r) =
      rouUniformMeasure (marginalPosterior x a b) r := by
  have : NeZero n := ⟨by omega⟩
  have hA : BddAbove
      ((fun lam : ℝ ↦ (marginalPosterior x a b lam) ^ (1 / (r + 1))) '' Ioi 0) :=
    bddAbove_rouBoundA_marginalPosterior hn hx hne ha hna hb (by linarith)
  have hB : BddAbove
      ((fun lam : ℝ ↦ lam * (marginalPosterior x a b lam) ^ (r / (r + 1))) '' Ioi 0) :=
    bddAbove_rouBoundBPlus_marginalPosterior hn hx hne ha hna (hb.trans zero_le_one) hr
  have hA_pos : 0 < rouBoundA (marginalPosterior x a b) r := by
    have h1 : 0 < (marginalPosterior x a b 1) ^ (1 / (r + 1)) :=
      rpow_pos_of_pos (marginalPosterior_pos hx hna zero_lt_one) _
    exact h1.trans_le (rouBoundA_def _ _ ▸ le_csSup hA ⟨1, zero_lt_one, rfl⟩)
  have hB_pos : 0 < rouBoundBPlus (marginalPosterior x a b) r := by
    have h1 : 0 < (1 : ℝ) * (marginalPosterior x a b 1) ^ (r / (r + 1)) := by
      simpa using rpow_pos_of_pos (marginalPosterior_pos hx hna zero_lt_one) (r / (r + 1))
    exact h1.trans_le (rouBoundBPlus_def _ _ ▸ le_csSup hB ⟨1, zero_lt_one, rfl⟩)
  have hB_lt : rouBoundBMinus (marginalPosterior x a b) r <
      rouBoundBPlus (marginalPosterior x a b) r := by
    rw [rouBoundBMinus_marginalPosterior_eq_zero hx hna (hb.trans zero_le_one) hr.le]
    exact hB_pos
  exact cond_uniformMeasure_prod_eq_rouUniformMeasure hA_pos hB_lt
    (rouRegion_marginalPosterior_subset hn hx hne ha hna hb hr)
    (measurable_marginalPosterior x a b)

/-- `rouUniformMeasureReal (logMarginalPosterior x a b) r` is a probability measure whenever
$r > -1$ and the marginal posterior is proper. -/
theorem isProbabilityMeasure_rouUniformMeasureReal_logMarginalPosterior {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j) {a b : ℝ}
    (ha : 1 ≤ a) (h_cond : (b < 1 ∧ a - 1 < (n : ℝ)) ∨ (b = 1 ∧ a < (n : ℝ))) {r : ℝ}
    (hr : -1 < r) :
    IsProbabilityMeasure (rouUniformMeasureReal (logMarginalPosterior x a b) r) := by
  have : NeZero n := ⟨by omega⟩
  have hna : 0 < (n : ℝ) - a + 1 := by rcases h_cond with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  have h_int := (integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior x a b).mp
    (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
  have hZ_pos : 0 < ∫ z : ℝ, logMarginalPosterior x a b z :=
    integral_logMarginalPosterior_pos_of_integrable hx hna
      (integrableOn_marginalPosterior_Ioi hn hx hne ha h_cond)
  exact isProbabilityMeasure_rouUniformMeasureReal hr (measurable_logMarginalPosterior x a b)
    (fun z ↦ (logMarginalPosterior_pos hx hna z).le) h_int hZ_pos

/-- Pushing forward `rouUniformMeasureReal (logMarginalPosterior x a b) r` along `rouRatio r`
equals `logMarginalPosteriorMeasure x a b`. -/
theorem map_rouRatio_rouUniformMeasureReal_logMarginalPosterior_eq {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (rouUniformMeasureReal (logMarginalPosterior x a b) r).map (rouRatio r) =
      logMarginalPosteriorMeasure x a b := by
  have h_int_z := (integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior x a b).mp
    h_int
  have hZ_pos : 0 < ∫ z : ℝ, logMarginalPosterior x a b z :=
    integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  rw [map_rouRatio_rouUniformMeasureReal_eq hr (measurable_logMarginalPosterior x a b)
    (fun z ↦ (logMarginalPosterior_pos hx hna z).le) h_int_z hZ_pos,
    logMarginalPosteriorMeasure_eq_withDensity hx hna h_int]

/-- Exponentiating the whole-line log-RoU ratio `(u, v) ↦ exp (rouRatio r (u, v))` recovers the
exact marginal posterior law `marginalPosteriorMeasure x a b`. -/
theorem map_exp_rouRatio_rouUniformMeasureReal_logMarginalPosterior_eq {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (rouUniformMeasureReal (logMarginalPosterior x a b) r).map (fun p ↦ exp (rouRatio r p)) =
      marginalPosteriorMeasure x a b := by
  change (rouUniformMeasureReal (logMarginalPosterior x a b) r).map (exp ∘ rouRatio r) = _
  rw [← Measure.map_map measurable_exp (measurable_rouRatio r),
    map_rouRatio_rouUniformMeasureReal_logMarginalPosterior_eq hx hna hr h_int,
    map_exp_logMarginalPosteriorMeasure_eq hx hna h_int]

/-- Existence of a Lebesgue PDF (`HasPDF`) for `rouRatio r` under
`rouUniformMeasureReal (logMarginalPosterior x a b) r`. -/
theorem hasPDF_rouRatio_rouUniformMeasureReal_logMarginalPosterior {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    HasPDF (rouRatio r) (rouUniformMeasureReal (logMarginalPosterior x a b) r) volume := by
  have h_int_z := (integrableOn_marginalPosterior_Ioi_iff_integrable_logMarginalPosterior x a b).mp
    h_int
  have hZ_pos : 0 < ∫ z : ℝ, logMarginalPosterior x a b z :=
    integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  exact hasPDF_rouRatio_rouUniformMeasureReal hr (measurable_logMarginalPosterior x a b)
    (fun z ↦ (logMarginalPosterior_pos hx hna z).le) h_int_z hZ_pos

/-- Whole-line log-RoU rejection sampling: conditioning the product uniform measure on the closed
enclosing rectangle `(0, rouBoundAReal] × [rouBoundBMinusReal, rouBoundBPlusReal]` upon
`rouRegionReal (logMarginalPosterior x a b) r` recovers `rouUniformMeasureReal`. -/
theorem cond_uniformMeasure_prod_eq_rouUniformMeasureReal_logMarginalPosterior {n : ℕ}
    (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hne : ∃ i j : Fin n, x i ≠ x j)
    {a b : ℝ} (ha : 1 ≤ a) (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (h_cond : (b < 1 ∧ 0 < r) ∨ (b = 1 ∧ 0 < r ∧ 1 ≤ r * ((n : ℝ) - a))) :
    ProbabilityTheory.cond
        ((TauCeti.Probability.uniformMeasure 0 (rouBoundAReal (logMarginalPosterior x a b) r)).prod
          (TauCeti.Probability.uniformMeasure (rouBoundBMinusReal (logMarginalPosterior x a b) r)
            (rouBoundBPlusReal (logMarginalPosterior x a b) r)))
        (rouRegionReal (logMarginalPosterior x a b) r) =
      rouUniformMeasureReal (logMarginalPosterior x a b) r := by
  have : NeZero n := ⟨by omega⟩
  have hb : b ≤ 1 := by rcases h_cond with ⟨h, _⟩ | ⟨rfl, _⟩ <;> linarith
  have hr : 0 < r := by rcases h_cond with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
  have hA := bddAbove_rouBoundAReal_logMarginalPosterior hn hx hne ha hna hb (by linarith)
  have hBmin := bddBelow_rouBoundBMinusReal_logMarginalPosterior hx hna h_cond
  have hBmax := bddAbove_rouBoundBPlusReal_logMarginalPosterior hn hx hne ha hna b hr
  have hA_pos : 0 < rouBoundAReal (logMarginalPosterior x a b) r := by
    have h0 : 0 < (logMarginalPosterior x a b 0) ^ (1 / (r + 1)) :=
      rpow_pos_of_pos (logMarginalPosterior_pos hx hna 0) _
    exact h0.trans_le (rouBoundAReal_def _ _ ▸ le_csSup hA ⟨0, rfl⟩)
  have hBmin_le : rouBoundBMinusReal (logMarginalPosterior x a b) r ≤ 0 :=
    rouBoundBMinusReal_nonpos hBmin
  have hBmax_pos : 0 < rouBoundBPlusReal (logMarginalPosterior x a b) r := by
    have h1 : 0 < (1 : ℝ) * (logMarginalPosterior x a b 1) ^ (r / (r + 1)) := by
      simpa using rpow_pos_of_pos (logMarginalPosterior_pos hx hna 1) (r / (r + 1))
    exact h1.trans_le (rouBoundBPlusReal_def _ _ ▸ le_csSup hBmax ⟨1, rfl⟩)
  exact cond_uniformMeasure_prod_eq_rouUniformMeasureReal_of_subset_Icc hA_pos
    (hBmin_le.trans_lt hBmax_pos)
    (rouRegionReal_logMarginalPosterior_subset_Ioc_prod_Icc hn hx hne ha hna h_cond)
    (measurable_logMarginalPosterior x a b)

/-! ### Section 3: Algorithm 1 conditional Gamma Markov kernel and joint-posterior recovery -/

private theorem measurable_condAlphaDensity {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    Measurable (Function.uncurry fun lam α : ℝ ↦
      if 0 < lam ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x lam then
        gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α
      else gammaPDF 1 1 α) := by
  have h_rate : Measurable (fun p : ℝ × ℝ ↦ posteriorAlphaRate x p.1) := by
    rw [show posteriorAlphaRate x = fun lam : ℝ ↦ -∑ i, log (1 - exp (-lam * x i)) from
      funext (posteriorAlphaRate_def x)]
    fun_prop
  have h_set_const : MeasurableSet {p : ℝ × ℝ | 0 < (n : ℝ) - a + 1} := by
    by_cases h : 0 < (n : ℝ) - a + 1 <;> simp [h]
  have h_set : MeasurableSet
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x p.1} := by
    rw [show {p : ℝ × ℝ | 0 < p.1 ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x p.1} =
        (Prod.fst ⁻¹' Ioi (0 : ℝ)) ∩
          ({p : ℝ × ℝ | 0 < (n : ℝ) - a + 1} ∩
            ((fun p : ℝ × ℝ ↦ posteriorAlphaRate x p.1) ⁻¹' Ioi (0 : ℝ))) from rfl]
    exact (measurableSet_Ioi.preimage measurable_fst).inter
      (h_set_const.inter (measurableSet_Ioi.preimage h_rate))
  have h_true : Measurable
      (fun p : ℝ × ℝ ↦ gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x p.1) p.2) := by
    simp_rw [gammaPDF_eq]
    refine (Measurable.ite (measurableSet_Ici.preimage measurable_snd) ?_
      measurable_const).ennreal_ofReal
    exact (((h_rate.pow_const _).div_const _).mul
      (measurable_snd.pow_const _)).mul (h_rate.mul measurable_snd).neg.exp
  have h_false : Measurable (fun p : ℝ × ℝ ↦ gammaPDF 1 1 p.2) :=
    (measurable_gammaPDFReal 1 1).ennreal_ofReal.comp measurable_snd
  exact Measurable.ite h_set h_true h_false

/-- Conditional Gamma Markov kernel sampling
$\alpha \mid (\lambda, \bm{X}) \sim \mathrm{Gamma}(n - a + 1, R(\lambda, \bm{X}))$ on the
intended domain ($\lambda > 0, n - a + 1 > 0, R(\lambda, \bm{X}) > 0$) and standard
$\mathrm{Gamma}(1, 1)$ off that locus so `IsMarkovKernel` holds unconditionally. -/
def condPosteriorAlphaKernel {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity fun lam α ↦
    if 0 < lam ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x lam then
      gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α
    else gammaPDF 1 1 α

/-- Definitional unfolding of `condPosteriorAlphaKernel`. -/
theorem condPosteriorAlphaKernel_def {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    condPosteriorAlphaKernel x a =
      (Kernel.const ℝ volume).withDensity fun lam α ↦
        if 0 < lam ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x lam then
          gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α
        else gammaPDF 1 1 α := (rfl)

/-- On the intended domain ($\lambda > 0$, $x_i > 0$, $n \ge 1$, $n - a + 1 > 0$),
`condPosteriorAlphaKernel x a lam` evaluates to
`ProbabilityTheory.gammaMeasure (n - a + 1) (posteriorAlphaRate x lam)`. -/
theorem condPosteriorAlphaKernel_apply_of_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a lam : ℝ} (hna : 0 < (n : ℝ) - a + 1) (hlam : 0 < lam) :
    condPosteriorAlphaKernel x a lam =
      gammaMeasure ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) := by
  have hrate : 0 < posteriorAlphaRate x lam := posteriorAlphaRate_pos hx hlam
  rw [condPosteriorAlphaKernel_def, Kernel.withDensity_apply _ (measurable_condAlphaDensity x a),
    Kernel.const_apply, gammaMeasure]
  congr 1
  ext α
  simp [hlam, hna, hrate]

/-- `condPosteriorAlphaKernel x a` is a Markov kernel for every `x` and `a`. -/
theorem isMarkovKernel_condPosteriorAlphaKernel {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    IsMarkovKernel (condPosteriorAlphaKernel x a) := by
  refine ⟨fun lam ↦ ⟨?_⟩⟩
  rw [condPosteriorAlphaKernel_def,
    Kernel.withDensity_apply' _ (measurable_condAlphaDensity x a) lam Set.univ,
    Kernel.const_apply, Measure.restrict_univ]
  by_cases h : 0 < lam ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x lam
  · have h_eq : (fun α : ℝ ↦
        if 0 < lam ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x lam then
          gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α
        else gammaPDF 1 1 α) = gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) := by
      ext α; simp [h]
    simp_rw [h_eq]
    exact lintegral_gammaPDF_eq_one h.2.1 h.2.2
  · have h_eq : (fun α : ℝ ↦
        if 0 < lam ∧ 0 < (n : ℝ) - a + 1 ∧ 0 < posteriorAlphaRate x lam then
          gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α
        else gammaPDF 1 1 α) = gammaPDF 1 1 := by
      ext α; simp [h]
    simp_rw [h_eq]
    exact lintegral_gammaPDF_eq_one zero_lt_one zero_lt_one

private theorem integrableOn_jointPosterior_Ioi_prod_local {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) :=
    (Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ))).symm
  rw [IntegrableOn, h_meas_eq]
  refine (integrable_prod_iff'
    (measurable_jointPosterior_uncurry x a b).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    exact integrableOn_jointPosterior_alpha hx hna hlam
  · refine h_int.congr_fun ?_ measurableSet_Ioi
    intro lam hlam; dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi fun α hα ↦
      Real.norm_of_nonneg (jointPosterior_pos hx hα hlam).le,
      integral_jointPosterior_alpha hx hna hlam]

private theorem integral_jointPosterior_Ioi_prod_local {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int_marg : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    (∫ p in Ioi 0 ×ˢ Ioi 0, jointPosterior x a b p.1 p.2) =
      ∫ lam in Ioi 0, marginalPosterior x a b lam := by
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) :=
    (Measure.prod_restrict (μ := volume) (ν := volume) (Ioi (0 : ℝ)) (Ioi (0 : ℝ))).symm
  have h_int := integrableOn_jointPosterior_Ioi_prod_local hx hna h_int_marg
  rw [IntegrableOn, h_meas_eq] at h_int
  change ∫ p, jointPosterior x a b p.1 p.2
    ∂(volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioi 0) = _
  rw [h_meas_eq, integral_prod_symm _ h_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
    integral_jointPosterior_alpha hx hna hlam

/-- Exact joint posterior recovery via `Measure.compProd`: drawing $\lambda$ from
`marginalPosteriorMeasure x a b` and then $\alpha \mid \lambda$ from `condPosteriorAlphaKernel x a`
recovers `jointPosteriorMeasure x a b`. -/
theorem compProd_marginalPosteriorMeasure_condPosteriorAlphaKernel {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    ((marginalPosteriorMeasure x a b) ⊗ₘ (condPosteriorAlphaKernel x a)).map Prod.swap =
      jointPosteriorMeasure x a b := by
  have : IsMarkovKernel (condPosteriorAlphaKernel x a) :=
    isMarkovKernel_condPosteriorAlphaKernel x a
  let Z : ℝ := ∫ lam in Ioi 0, marginalPosterior x a b lam
  have hZ_pos : 0 < Z := by
    dsimp [Z]
    rw [← integral_logMarginalPosterior_eq_integral_marginalPosterior]
    exact integral_logMarginalPosterior_pos_of_integrable hx hna h_int
  have : IsProbabilityMeasure (marginalPosteriorMeasure x a b) := by
    rw [marginalPosteriorMeasure_def]
    have h_nn_M : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] marginalPosterior x a b :=
      (ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ (marginalPosterior_pos hx hna hlam).le
    have h_univ_M : ((volume.restrict (Ioi (0 : ℝ))).withDensity
        fun lam ↦ ENNReal.ofReal (marginalPosterior x a b lam)) Set.univ = ENNReal.ofReal Z := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal h_int h_nn_M]
    exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (by rw [h_univ_M]; exact (ENNReal.ofReal_pos.mpr hZ_pos).ne')
      (by rw [h_univ_M]; exact ENNReal.ofReal_ne_top)
  have h_nn_J : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))]
      (fun p : ℝ × ℝ ↦ jointPosterior x a b p.1 p.2) :=
    (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp ↦
      (jointPosterior_pos hx hp.1 hp.2).le
  have h_univ_J : ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
      fun p ↦ ENNReal.ofReal (jointPosterior x a b p.1 p.2)) Set.univ = ENNReal.ofReal Z := by
    have h_int_J := integrableOn_jointPosterior_Ioi_prod_local hx hna h_int
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal h_int_J h_nn_J,
      integral_jointPosterior_Ioi_prod_local hx hna h_int]
  ext s hs
  rw [Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (measurable_swap hs),
    marginalPosteriorMeasure_eq_withDensity hx hna h_int,
    lintegral_withDensity_eq_lintegral_mul _
      ((measurable_marginalPosterior x a b).div_const Z).ennreal_ofReal
      (Kernel.measurable_kernel_prodMk_left (measurable_swap hs))]
  simp only [Pi.mul_apply]
  let G : ℝ × ℝ → ℝ≥0∞ :=
    (s ∩ (Ioi 0 ×ˢ Ioi 0)).indicator fun p : ℝ × ℝ ↦
      (ENNReal.ofReal Z)⁻¹ * ENNReal.ofReal (jointPosterior x a b p.1 p.2)
  have hG_meas : Measurable G :=
    ((measurable_jointPosterior_uncurry x a b).ennreal_ofReal.const_mul _).indicator
      (hs.inter (measurableSet_Ioi.prod measurableSet_Ioi))
  have h_lhs_eq :
      (∫⁻ lam in Ioi 0,
        ENNReal.ofReal (marginalPosterior x a b lam / Z) *
          condPosteriorAlphaKernel x a lam (Prod.mk lam ⁻¹' (Prod.swap ⁻¹' s))) =
      ∫⁻ lam : ℝ, ∫⁻ α : ℝ, G (α, lam) ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun lam ↦ ?_
    by_cases hlam : 0 < lam
    · rw [indicator_of_mem hlam]
      rw [condPosteriorAlphaKernel_apply_of_pos hx hna hlam, gammaMeasure,
        withDensity_apply' _ (Prod.mk lam ⁻¹' (Prod.swap ⁻¹' s))]
      let t : Set ℝ := Prod.mk lam ⁻¹' (Prod.swap ⁻¹' s)
      have h_ae_zero :
          (t.indicator (gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam))) =ᵐ[volume]
            ((t ∩ Ioi 0).indicator (gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam))) := by
        filter_upwards [(volume : Measure ℝ).ae_ne 0] with α hα0
        rcases lt_or_gt_of_ne hα0 with h_neg | h_pos
        · have h_nIoi : α ∉ t ∩ Ioi 0 := fun h ↦ h_neg.not_gt h.2
          rw [indicator_of_notMem h_nIoi]
          by_cases ht : α ∈ t
          · rw [indicator_of_mem ht, gammaPDF_of_neg h_neg]
          · rw [indicator_of_notMem ht]
        · by_cases ht : α ∈ t
          · have h_Ioi : α ∈ t ∩ Ioi 0 := ⟨ht, h_pos⟩
            rw [indicator_of_mem ht, indicator_of_mem h_Ioi]
          · have h_nIoi : α ∉ t ∩ Ioi 0 := fun h ↦ ht h.1
            rw [indicator_of_notMem ht, indicator_of_notMem h_nIoi]
      have h_inner_eq :
          (∫⁻ α in t, gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α) =
            ∫⁻ α in t ∩ Ioi 0, gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam) α := by
        rw [← lintegral_indicator (measurable_prodMk_left (measurable_swap hs)),
          ← lintegral_indicator ((measurable_prodMk_left (measurable_swap hs)).inter
            measurableSet_Ioi)]
        exact lintegral_congr_ae h_ae_zero
      have h_gam_meas : Measurable (gammaPDF ((n : ℝ) - a + 1) (posteriorAlphaRate x lam)) :=
        (measurable_gammaPDFReal _ _).ennreal_ofReal
      rw [h_inner_eq,
        ← lintegral_indicator ((measurable_prodMk_left (measurable_swap hs)).inter
          measurableSet_Ioi),
        ← lintegral_const_mul _ (h_gam_meas.indicator
          ((measurable_prodMk_left (measurable_swap hs)).inter measurableSet_Ioi))]
      refine lintegral_congr fun α ↦ ?_
      by_cases hα : 0 < α
      · by_cases hs_mem : (α, lam) ∈ s
        · have ht_mem : α ∈ t ∩ Ioi 0 := ⟨by simpa [t, mem_preimage, Prod.swap] using hs_mem, hα⟩
          have hp_mem : (α, lam) ∈ s ∩ (Ioi 0 ×ˢ Ioi 0) := ⟨hs_mem, hα, hlam⟩
          dsimp only [G]
          rw [indicator_of_mem ht_mem, indicator_of_mem hp_mem, gammaPDF_of_nonneg hα.le,
            jointPosterior_eq_marginalPosterior_mul_gammaPDFReal hx hna hα hlam,
            gammaPDFReal, ite_eq_left hα.le,
            ← ENNReal.ofReal_mul (div_nonneg (marginalPosterior_pos hx hna hlam).le hZ_pos.le),
            ← ENNReal.ofReal_inv_of_pos hZ_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
          congr 1; ring
        · have ht_nmem : α ∉ t ∩ Ioi 0 := fun h ↦ hs_mem (by simpa [t, mem_preimage, Prod.swap]
            using h.1)
          have hp_nmem : (α, lam) ∉ s ∩ (Ioi 0 ×ˢ Ioi 0) := fun h ↦ hs_mem h.1
          dsimp only [G]
          rw [indicator_of_notMem ht_nmem, mul_zero, indicator_of_notMem hp_nmem]
      · have ht_nmem : α ∉ t ∩ Ioi 0 := fun h ↦ hα h.2
        have hp_nmem : (α, lam) ∉ s ∩ (Ioi 0 ×ˢ Ioi 0) := fun h ↦ hα h.2.1
        dsimp only [G]
        rw [indicator_of_notMem ht_nmem, mul_zero, indicator_of_notMem hp_nmem]
    · rw [indicator_of_notMem hlam]
      symm
      have h_zero_meas : Measurable (fun α : ℝ ↦ G (α, lam)) :=
        hG_meas.comp (measurable_id'.prodMk measurable_const)
      rw [lintegral_eq_zero_iff h_zero_meas]
      refine ae_of_all _ fun α ↦ ?_
      have hp_nmem : (α, lam) ∉ s ∩ (Ioi 0 ×ˢ Ioi 0) := fun h ↦ hlam h.2.2
      simp [G, hp_nmem]
  rw [h_lhs_eq, ← MeasureTheory.lintegral_prod_symm _ hG_meas.aemeasurable,
    ← Measure.volume_eq_prod]
  dsimp only [G]
  rw [lintegral_indicator (hs.inter (measurableSet_Ioi.prod measurableSet_Ioi)),
    lintegral_const_mul _ (measurable_jointPosterior_uncurry x a b).ennreal_ofReal,
    jointPosteriorMeasure_def, ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
    h_univ_J, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- Direct positive-support Algorithm 1 joint recovery: sampling $\lambda$ via positive-support RoU
on `marginalPosterior x a b` ($r > -1$) and then $\alpha \mid \lambda$ via
`condPosteriorAlphaKernel x a` recovers `jointPosteriorMeasure x a b`. -/
theorem algorithm1_direct_rou_eq_jointPosteriorMeasure {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ} (hr : -1 < r)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    ((((rouUniformMeasure (marginalPosterior x a b) r).map (rouRatio r)) ⊗ₘ
        condPosteriorAlphaKernel x a).map Prod.swap) = jointPosteriorMeasure x a b := by
  rw [map_rouRatio_rouUniformMeasure_marginalPosterior_eq hx hna hr h_int]
  exact compProd_marginalPosteriorMeasure_condPosteriorAlphaKernel hx hna h_int

/-- Log-transformed Algorithm 1 joint recovery: sampling $Z$ via whole-line RoU on
`logMarginalPosterior x a b` ($r > -1$), setting $\lambda = e^Z$, and then sampling
$\alpha \mid \lambda$ via `condPosteriorAlphaKernel x a` recovers `jointPosteriorMeasure x a b`.
-/
theorem algorithm1_log_rou_eq_jointPosteriorMeasure {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ} (hr : -1 < r)
    (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    ((((rouUniformMeasureReal (logMarginalPosterior x a b) r).map
          (fun p ↦ exp (rouRatio r p))) ⊗ₘ
        condPosteriorAlphaKernel x a).map Prod.swap) = jointPosteriorMeasure x a b := by
  rw [map_exp_rouRatio_rouUniformMeasureReal_logMarginalPosterior_eq hx hna hr h_int]
  exact compProd_marginalPosteriorMeasure_condPosteriorAlphaKernel hx hna h_int

/-- $M$-sample i.i.d. product law for Algorithm 1: drawing $M$ independent
pairs $(\alpha^{(k)}, \lambda^{(k)})$ via log-RoU for $\lambda^{(k)} = e^{Z^{(k)}}$ and
`condPosteriorAlphaKernel x a` for $\alpha^{(k)} \mid \lambda^{(k)}$ yields the exact $M$-fold
product measure `(jointPosteriorMeasure x a b)^⊗M` (`Measure.pi`). -/
theorem algorithm1_iid_pi_eq_jointPosteriorMeasure (M : ℕ) {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {a b : ℝ} (hna : 0 < (n : ℝ) - a + 1) {r : ℝ}
    (hr : -1 < r) (h_int : IntegrableOn (marginalPosterior x a b) (Ioi 0)) :
    Measure.pi (fun _ : Fin M ↦
        ((((rouUniformMeasureReal (logMarginalPosterior x a b) r).map
            (fun p ↦ exp (rouRatio r p))) ⊗ₘ
          condPosteriorAlphaKernel x a).map Prod.swap)) =
      Measure.pi (fun _ : Fin M ↦ jointPosteriorMeasure x a b) := by
  have h1 := algorithm1_log_rou_eq_jointPosteriorMeasure hx hna hr h_int
  simp_rw [h1]

end Papers.arxiv_2309_13432
