module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13485.SystemModel
public import Papers.arxiv_2303_13485.IncompleteGammaErlang
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# MAF Threshold Characterization Curve and Dinkelbach Auxiliary Objective

This module formalizes the threshold characterization curve, optimal waiting threshold,
pointwise convex Lagrangian bound, and Dinkelbach auxiliary objective for Maximum-Age-First (MAF)
scheduling with erasure status feedback from Section 4 (equations (27)–(69)) of Banawan, Arafa,
and Seddik (`arXiv:2303.13485v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13485.mafThresholdCurve`: threshold characterization curve
  $G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(x)$ (eq. (32)), with continuity, strict
  monotonicity, bounds, `atTop` limit, and right-inverse continuity.
* `Papers.arxiv_2303_13485.mafConstraintThreshold`,
  `Papers.arxiv_2303_13485.mafOptimalThreshold`, and
  `Papers.arxiv_2303_13485.thresholdPolicy`: optimal MAF waiting threshold $\tau^*_{\mathrm{MAF}}$
  (eq. (31)) and threshold waiting rule $w^*(z) = [\tau^*_{\mathrm{MAF}} - z]^+$ (eq. (30)).
* `Papers.arxiv_2303_13485.mafPointwiseObj` and
  `Papers.arxiv_2303_13485.mafPointwise_convex_lagrangian`: pointwise single-epoch MSE integrand
  and 1D convex Lagrangian minimality inequality.
* `Papers.arxiv_2303_13485.mafErlangExpectation`,
  `Papers.arxiv_2303_13485.mafPolicyEpochLen`,
  `Papers.arxiv_2303_13485.mafPolicyTotalMSE`, and
  `Papers.arxiv_2303_13485.mafPolicyAvgSumMSE`: negative-binomial Erlang mixture expectations and
  long-term average sum MSE for general waiting policies.
* `Papers.arxiv_2303_13485.mafThresholdTotalMSE`,
  `Papers.arxiv_2303_13485.mafThresholdEpochLen`,
  `Papers.arxiv_2303_13485.mafDinkelbachAux`,
  `Papers.arxiv_2303_13485.mafDinkelbachOptimal`, and
  `Papers.arxiv_2303_13485.mafLagrangeMultiplier`: Dinkelbach auxiliary objective $p(\beta)$
  (eqs. (33), (36)), dual stationarity, sampling feasibility, and complementary slackness.
-/

@[expose] public section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter BigOperators
open scoped Topology

private lemma continuous_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Threshold characterization curve $G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(x)$ -/

/-- Threshold characterization curve
$G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(x) = \sum_{k=1}^K \frac{\sigma_k^2}{2\theta_k}
\left(1 - \frac{\mu}{\mu + 2\theta_k} e^{-2\theta_k x}\right)$ (eq. (32)). -/
noncomputable def mafThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) (x : ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) * Real.exp (-2 * sys.θ k * x))

/-- Definitional expansion of `mafThresholdCurve`. -/
theorem mafThresholdCurve_def {K : ℕ} (sys : MultiProcessOUSystem K) (x : ℝ) :
    mafThresholdCurve sys x =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) * Real.exp (-2 * sys.θ k * x)) := rfl

/-- Evaluation of `mafThresholdCurve` at `x = 0`:
$G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(0) =
\sum_{k=1}^K \frac{\sigma_k^2}{\mu + 2\theta_k}$. -/
theorem mafThresholdCurve_zero {K : ℕ} (sys : MultiProcessOUSystem K) :
    mafThresholdCurve sys 0 = ∑ k : Fin K, sys.σ k ^ 2 / (sys.μ + 2 * sys.θ k) := by
  simp only [mafThresholdCurve, mul_zero, Real.exp_zero, mul_one, ouStationaryVar_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hθ := sys.hθ k; have hμ := sys.hμ
  field_simp [hθ.ne', (show 2 * sys.θ k ≠ 0 by positivity),
    (show sys.μ + 2 * sys.θ k ≠ 0 by positivity)]; ring

/-- `mafThresholdCurve sys 0` is strictly positive. -/
theorem mafThresholdCurve_zero_pos {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 < mafThresholdCurve sys 0 := by
  rw [mafThresholdCurve_zero]; have := sys.neZero
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  have hσ := sys.hσ k; have hμ := sys.hμ; have hθ := sys.hθ k; positivity

/-- `mafThresholdCurve sys` is continuous on `ℝ`. -/
theorem continuous_mafThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) :
    Continuous (mafThresholdCurve sys) :=
  continuous_finset_sum Finset.univ fun k _ ↦ by
    simp only [ouStationaryVar_def]; fun_prop

/-- `mafThresholdCurve sys` is strictly increasing on `ℝ`. -/
theorem strictMono_mafThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) :
    StrictMono (mafThresholdCurve sys) := by
  intro x₁ x₂ hlt; have := sys.neZero
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hθ := sys.hθ k; have hσ := sys.hσ k; have hμ := sys.hμ
  have hfac : 0 < sys.μ / (sys.μ + 2 * sys.θ k) := div_pos hμ (by positivity)
  have hexp := Real.exp_lt_exp.mpr (by nlinarith : -2 * sys.θ k * x₂ < -2 * sys.θ k * x₁)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left
    (mul_lt_mul_of_pos_left hexp hfac) 1) (ouStationaryVar_pos hθ hσ)

/-- `mafThresholdCurve sys` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_mafThresholdCurve_Ici {K : ℕ} (sys : MultiProcessOUSystem K) :
    StrictMonoOn (mafThresholdCurve sys) (Set.Ici 0) :=
  (strictMono_mafThresholdCurve sys).strictMonoOn (Set.Ici 0)

/-- `mafThresholdCurve sys x` is strictly bounded above by
$\sum_{k=1}^K \sigma_k^2 / (2\theta_k)$ for all $x \in \mathbb{R}$. -/
theorem mafThresholdCurve_lt_sum_stationaryVar {K : ℕ} (sys : MultiProcessOUSystem K) (x : ℝ) :
    mafThresholdCurve sys x < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) := by
  have := sys.neZero
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ ?_
  have hθ := sys.hθ k; have hσ := sys.hσ k; have hμ := sys.hμ
  have hpos := mul_pos (ouStationaryVar_pos hθ hσ)
    (mul_pos (div_pos hμ (by positivity) : 0 < sys.μ / (sys.μ + 2 * sys.θ k))
      (Real.exp_pos (-2 * sys.θ k * x)))
  linarith

/-- As $x \to \infty$, `mafThresholdCurve sys x` converges to
$\sum_{k=1}^K \sigma_k^2 / (2\theta_k)$. -/
theorem tendsto_mafThresholdCurve_atTop {K : ℕ} (sys : MultiProcessOUSystem K) :
    Tendsto (mafThresholdCurve sys) atTop
      (𝓝 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  refine tendsto_finset_sum Finset.univ fun k _ ↦ ?_
  have hθ := sys.hθ k
  have hlin := tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * sys.θ k < 0)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := sys.μ / (sys.μ + 2 * sys.θ k))).mul
      (Real.tendsto_exp_atBot.comp hlin))
  simpa using (tendsto_const_nhds (x := ouStationaryVar (sys.θ k) (sys.σ k))).mul hsub

/-- Right-inverse property of `thresholdInv (mafThresholdCurve sys)` on
$[G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem exists_mafThresholdCurve_eq {K : ℕ} (sys : MultiProcessOUSystem K) {β : ℝ}
    (hβ_lo : mafThresholdCurve sys 0 ≤ β)
    (hβ_hi : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) :
    0 ≤ thresholdInv (mafThresholdCurve sys) β ∧
      mafThresholdCurve sys (thresholdInv (mafThresholdCurve sys) β) = β := by
  refine apply_thresholdInv_eq (continuous_mafThresholdCurve sys).continuousOn
    (strictMonoOn_mafThresholdCurve_Ici sys) hβ_lo ?_
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    (((tendsto_mafThresholdCurve_atTop sys).eventually (Ioi_mem_nhds hβ_hi)).and
      (eventually_ge_atTop (0 : ℝ)))
  exact ⟨x, (hx x le_rfl).2, le_of_lt (hx x le_rfl).1⟩

private lemma continuousWithinAt_thresholdInv {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    {y₀ : ℝ} (hy₀_lo : f 0 ≤ y₀)
    (hy₀_hi : ∃ x_hi, 0 ≤ x_hi ∧ thresholdInv f y₀ < x_hi ∧ y₀ < f x_hi) :
    ContinuousWithinAt (thresholdInv f) (Set.Ici (f 0)) y₀ := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨x_hi, hx_hi_nonneg, hx_hi_gt, hy₀_lt_hi⟩ := hy₀_hi
  obtain ⟨hx₀, hfx₀⟩ := apply_thresholdInv_eq hf_cont hf_mono hy₀_lo
    ⟨x_hi, hx_hi_nonneg, hy₀_lt_hi.le⟩
  set x₀ := thresholdInv f y₀; set x₂ := min x_hi (x₀ + ε / 2)
  have hx₂_gt : x₀ < x₂ := lt_min hx_hi_gt (by linarith)
  have hx₂_nonneg : 0 ≤ x₂ := le_of_lt (lt_of_le_of_lt hx₀ hx₂_gt)
  have hy₀_lt_x₂ : y₀ < f x₂ := hfx₀ ▸ hf_mono hx₀ hx₂_nonneg hx₂_gt
  have hle_x₂ : ∀ y, f 0 ≤ y → y ≤ f x₂ → thresholdInv f y ≤ x₂ := by
    intro y hy_mem hy_le
    obtain ⟨hy_nonneg, _⟩ := apply_thresholdInv_eq hf_cont hf_mono hy_mem ⟨x₂, hx₂_nonneg, hy_le⟩
    by_contra hgt; push Not at hgt; linarith [hf_mono hx₂_nonneg hy_nonneg hgt]
  by_cases hx₀_zero : x₀ = 0
  · refine ⟨f x₂ - y₀, sub_pos.mpr hy₀_lt_x₂, fun y hy_mem hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist ⊢; have hy_le : y ≤ f x₂ := by linarith [(abs_lt.mp hy_dist).2]
    obtain ⟨hy_nonneg, _⟩ := apply_thresholdInv_eq hf_cont hf_mono hy_mem ⟨x₂, hx₂_nonneg, hy_le⟩
    have := hle_x₂ y hy_mem hy_le
    rw [abs_lt]; constructor <;> linarith [min_le_right x_hi (x₀ + ε / 2)]
  · set x₁ := max 0 (x₀ - ε / 2); have hx₁_nonneg : 0 ≤ x₁ := le_max_left 0 _
    have hx₁_lt_y₀ : f x₁ < y₀ :=
      hfx₀ ▸ hf_mono hx₁_nonneg hx₀ (max_lt (lt_of_le_of_ne hx₀ (Ne.symm hx₀_zero)) (by linarith))
    refine ⟨min (f x₂ - y₀) (y₀ - f x₁),
      lt_min (sub_pos.mpr hy₀_lt_x₂) (sub_pos.mpr hx₁_lt_y₀), fun y hy_mem hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist ⊢
    have h1 : f x₁ < y := by linarith [(abs_lt.mp hy_dist).1, min_le_right (f x₂ - y₀) (y₀ - f x₁)]
    have h2 : y < f x₂ := by linarith [(abs_lt.mp hy_dist).2, min_le_left (f x₂ - y₀) (y₀ - f x₁)]
    obtain ⟨hy_nonneg, _⟩ := apply_thresholdInv_eq hf_cont hf_mono hy_mem ⟨x₂, hx₂_nonneg, h2.le⟩
    have := hle_x₂ y hy_mem h2.le
    have hy_lower : x₁ < thresholdInv f y := by
      by_contra hle; push Not at hle; linarith [hf_mono.monotoneOn hy_nonneg hx₁_nonneg hle]
    rw [abs_lt]
    constructor <;> linarith [le_max_right (0 : ℝ) (x₀ - ε / 2), min_le_right x_hi (x₀ + ε / 2)]

/-- `thresholdInv (mafThresholdCurve sys)` is continuous on
$[G_{\boldsymbol{\theta}, \boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem continuousOn_thresholdInv_mafThresholdCurve {K : ℕ} (sys : MultiProcessOUSystem K) :
    ContinuousOn (thresholdInv (mafThresholdCurve sys))
      (Set.Ico (mafThresholdCurve sys 0)
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  intro β hβ
  refine (continuousWithinAt_thresholdInv (continuous_mafThresholdCurve sys).continuousOn
    (strictMonoOn_mafThresholdCurve_Ici sys) hβ.1 ?_).mono Set.Ico_subset_Ici_self
  obtain ⟨_, hfx₀⟩ := exists_mafThresholdCurve_eq sys hβ.1 hβ.2
  refine ⟨thresholdInv (mafThresholdCurve sys) β + 1, by linarith, lt_add_one _, ?_⟩
  calc β = mafThresholdCurve sys (thresholdInv (mafThresholdCurve sys) β) := hfx₀.symm
    _ < mafThresholdCurve sys (thresholdInv (mafThresholdCurve sys) β + 1) :=
      strictMono_mafThresholdCurve sys (lt_add_one _)

/-! ### 2. Optimal MAF threshold $\tau^*_{\mathrm{MAF}}$ and threshold policy $w^*(z)$ -/

/-- Sampling-constraint threshold branch
$H^{-1}\!\left(\frac{1}{1-\epsilon}\left[\frac{K}{f_{\max}} - \frac{K}{\mu}\right]^+\right)$
(eq. (31)). -/
noncomputable def mafConstraintThreshold {K : ℕ} (sys : MultiProcessOUSystem K) : ℝ :=
  thresholdInv (mafExpectedWait K sys.ε sys.μ)
    ((1 / (1 - sys.ε)) * max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0)

/-- Definitional expansion of `mafConstraintThreshold`. -/
theorem mafConstraintThreshold_def {K : ℕ} (sys : MultiProcessOUSystem K) :
    mafConstraintThreshold sys =
      thresholdInv (mafExpectedWait K sys.ε sys.μ)
        ((1 / (1 - sys.ε)) * max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0) := rfl

/-- Right-inverse characterization of `mafConstraintThreshold`. -/
theorem apply_mafConstraintThreshold_eq {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 ≤ mafConstraintThreshold sys ∧
      mafExpectedWait K sys.ε sys.μ (mafConstraintThreshold sys) =
        (1 / (1 - sys.ε)) * max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0 := by
  set rhs := (1 / (1 - sys.ε)) * max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0
  refine apply_thresholdInv_eq
    (continuousOn_mafExpectedWait sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ)
    (strictMonoOn_mafExpectedWait sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ)
    (by rw [mafExpectedWait_zero]
        exact mul_nonneg (one_div_nonneg.mpr sys.one_sub_eps_pos.le) (le_max_right _ _)) ?_
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    (((tendsto_mafExpectedWait_atTop sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ).eventually_ge_atTop
      rhs).and (eventually_ge_atTop (0 : ℝ)))
  exact ⟨x, (hx x le_rfl).2, (hx x le_rfl).1⟩

/-- `mafConstraintThreshold sys` is nonnegative. -/
theorem mafConstraintThreshold_nonneg {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 ≤ mafConstraintThreshold sys := (apply_mafConstraintThreshold_eq sys).1

/-- Optimal MAF threshold
$\tau^*_{\mathrm{MAF}} = \max\left\{G_{\boldsymbol{\theta},\boldsymbol{\sigma}}^{-1}(\beta),
H^{-1}\!\left(\frac{1}{1-\epsilon}\left[\frac{K}{f_{\max}} - \frac{K}{\mu}\right]^+\right)
\right\}$ (eq. (31)). -/
noncomputable def mafOptimalThreshold {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) : ℝ :=
  max (thresholdInv (mafThresholdCurve sys) β) (mafConstraintThreshold sys)

/-- Definitional expansion of `mafOptimalThreshold`. -/
theorem mafOptimalThreshold_def {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    mafOptimalThreshold sys β =
      max (thresholdInv (mafThresholdCurve sys) β) (mafConstraintThreshold sys) := rfl

/-- `mafOptimalThreshold sys β` is nonnegative for every `β : ℝ`. -/
theorem mafOptimalThreshold_nonneg {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    0 ≤ mafOptimalThreshold sys β := le_trans (mafConstraintThreshold_nonneg sys) (le_max_right _ _)

/-- Stationary deterministic threshold waiting policy $w(z) = [\tau - z]^+$ (eq. (30)). -/
def thresholdPolicy (τ z : ℝ) : ℝ := max (τ - z) 0

/-- Definitional expansion of `thresholdPolicy`. -/
theorem thresholdPolicy_def (τ z : ℝ) : thresholdPolicy τ z = max (τ - z) 0 := rfl

/-- `thresholdPolicy τ z` is nonnegative for all `τ, z : ℝ`. -/
theorem thresholdPolicy_nonneg (τ z : ℝ) : 0 ≤ thresholdPolicy τ z := le_max_right _ _

/-- `thresholdPolicy τ` is measurable for every `τ : ℝ`. -/
theorem measurable_thresholdPolicy (τ : ℝ) : Measurable (thresholdPolicy τ) := by
  unfold thresholdPolicy; fun_prop

/-- Adding `z` to `thresholdPolicy τ z` yields `max τ z`. -/
theorem thresholdPolicy_add_eq_max (τ z : ℝ) : thresholdPolicy τ z + z = max τ z := by
  unfold thresholdPolicy; rcases le_total z τ with h | h
  · simp [max_eq_left (sub_nonneg.mpr h), max_eq_left h]
  · simp [max_eq_right (sub_nonpos.mpr h), max_eq_right h]

/-! ### 3. Pointwise objective, convexity, and Erlang-mixture identities -/

/-- Pointwise single-epoch sum MSE integrand at service realization $z$ and waiting time $u$
(eqs. (41)–(43)). -/
noncomputable def mafPointwiseObj {K : ℕ} (sys : MultiProcessOUSystem K) (z u : ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    ((u + z) - (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
      (1 - Real.exp (-2 * sys.θ k * (u + z))))

/-- Definitional expansion of `mafPointwiseObj`. -/
theorem mafPointwiseObj_def {K : ℕ} (sys : MultiProcessOUSystem K) (z u : ℝ) :
    mafPointwiseObj sys z u =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        ((u + z) - (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
          (1 - Real.exp (-2 * sys.θ k * (u + z)))) := rfl

/-- `mafPointwiseObj sys 0 0 = 0`. -/
@[simp]
theorem mafPointwiseObj_zero_zero {K : ℕ} (sys : MultiProcessOUSystem K) :
    mafPointwiseObj sys 0 0 = 0 := by simp [mafPointwiseObj]

/-- `mafPointwiseObj sys z u` depends only on the total post-wait duration `u + z`. -/
theorem mafPointwiseObj_eq_zero_add {K : ℕ} (sys : MultiProcessOUSystem K) (z u : ℝ) :
    mafPointwiseObj sys z u = mafPointwiseObj sys 0 (u + z) := by simp [mafPointwiseObj]

/-- `t ↦ mafPointwiseObj sys 0 t` is continuous on `ℝ`. -/
theorem continuous_mafPointwiseObj_zero {K : ℕ} (sys : MultiProcessOUSystem K) :
    Continuous (fun t : ℝ ↦ mafPointwiseObj sys 0 t) :=
  continuous_finset_sum Finset.univ fun k _ ↦ by
    simp only [ouStationaryVar_def]; fun_prop

/-- The derivative of $x \mapsto \mathrm{mafPointwiseObj}\;\mathrm{sys}\;0\;x$ equals
`mafThresholdCurve sys x`. -/
theorem hasDerivAt_mafPointwiseObj_zero {K : ℕ} (sys : MultiProcessOUSystem K) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mafPointwiseObj sys 0 t) (mafThresholdCurve sys x) x := by
  have hsum := HasDerivAt.sum fun (k : Fin K) (_ : k ∈ Finset.univ) ↦ by
    have hθ := sys.hθ k; have hμ := sys.hμ
    have hlin : HasDerivAt (fun t : ℝ ↦ -2 * sys.θ k * t) (-2 * sys.θ k) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-2 * sys.θ k)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * sys.θ k * t))
        (Real.exp (-2 * sys.θ k * x) * (-2 * sys.θ k)) x := (Real.hasDerivAt_exp _).comp x hlin
    have hinner : HasDerivAt (fun t : ℝ ↦ (t + 0) - (1 / (2 * sys.θ k)) *
        (sys.μ / (sys.μ + 2 * sys.θ k)) * (1 - Real.exp (-2 * sys.θ k * (t + 0))))
        (1 - (sys.μ / (sys.μ + 2 * sys.θ k)) * Real.exp (-2 * sys.θ k * x)) x := by
      convert (by simpa using (hasDerivAt_id x).add_const (0 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ t + 0) 1 x).sub ((by simpa only [add_zero] using hexp.const_sub 1 :
          HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-2 * sys.θ k * (t + 0))) _ x).const_mul
          ((1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)))) using 1
      field_simp [hθ.ne', (show 2 * sys.θ k ≠ 0 by positivity),
        (show sys.μ + 2 * sys.θ k ≠ 0 by positivity)]
    exact hinner.const_mul (ouStationaryVar (sys.θ k) (sys.σ k))
  have hfun : (∑ i : Fin K, fun y : ℝ ↦ ouStationaryVar (sys.θ i) (sys.σ i) *
      (y + 0 - (1 / (2 * sys.θ i)) * (sys.μ / (sys.μ + 2 * sys.θ i)) *
        (1 - Real.exp (-2 * sys.θ i * (y + 0))))) =
      fun t : ℝ ↦ mafPointwiseObj sys 0 t := by ext t; simp [mafPointwiseObj]
  rw [hfun] at hsum; simpa only [mafThresholdCurve] using hsum

/-- Convexity inequality for $x \mapsto \mathrm{mafPointwiseObj}\;\mathrm{sys}\;0\;x$. -/
theorem mafPointwiseObj_zero_convex_ineq {K : ℕ} (sys : MultiProcessOUSystem K) (x y : ℝ) :
    mafPointwiseObj sys 0 y + mafThresholdCurve sys y * (x - y) ≤ mafPointwiseObj sys 0 x := by
  have hcont : Continuous (fun t : ℝ ↦ mafPointwiseObj sys 0 t) :=
    continuous_finset_sum Finset.univ fun k _ ↦ by
      simp only [ouStationaryVar_def]; fun_prop
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ mafPointwiseObj sys 0 t)
      (mafThresholdCurve sys) hlt hcont.continuousOn
      (fun t _ ↦ hasDerivAt_mafPointwiseObj_zero sys t)
    have hG := (strictMono_mafThresholdCurve sys).monotone hc.2.le
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ mafPointwiseObj sys 0 t)
      (mafThresholdCurve sys) hgt hcont.continuousOn
      (fun t _ ↦ hasDerivAt_mafPointwiseObj_zero sys t)
    have hG := (strictMono_mafThresholdCurve sys).monotone hc.1.le
    rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope; nlinarith

/-- Pointwise convex Lagrangian inequality: if $\beta^* + \zeta^*(1 - \epsilon) =
G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(\tau)$, then for all $z \in \mathbb{R}$ and
$u \ge 0$, $u^* = \mathrm{thresholdPolicy}\;\tau\;z$ minimizes the pointwise Lagrangian. -/
theorem mafPointwise_convex_lagrangian {K : ℕ} (sys : MultiProcessOUSystem K)
    {β_star ζ_star τ : ℝ} (hdual : β_star + ζ_star * (1 - sys.ε) = mafThresholdCurve sys τ)
    {z u : ℝ} (hu : 0 ≤ u) :
    mafPointwiseObj sys z (thresholdPolicy τ z) -
        β_star * (thresholdPolicy τ z + z) - ζ_star * (1 - sys.ε) * thresholdPolicy τ z ≤
      mafPointwiseObj sys z u - β_star * (u + z) - ζ_star * (1 - sys.ε) * u := by
  set u_star := thresholdPolicy τ z
  rw [mafPointwiseObj_eq_zero_add sys z u_star, mafPointwiseObj_eq_zero_add sys z u]
  have hconv := mafPointwiseObj_zero_convex_ineq sys (u + z) (u_star + z)
  have hslope : mafThresholdCurve sys τ * (u - u_star) ≤
      mafThresholdCurve sys (u_star + z) * (u - u_star) := by
    rcases le_total z τ with hzτ | hτz
    · rw [show u_star + z = τ by
        dsimp only [u_star, thresholdPolicy]; linarith [max_eq_left (sub_nonneg.mpr hzτ)]]
    · have hu_eq : u_star = 0 := max_eq_right (sub_nonpos.mpr hτz)
      rw [show u_star + z = z by linarith, hu_eq, sub_zero]
      exact mul_le_mul_of_nonneg_right ((strictMono_mafThresholdCurve sys).monotone hτz) hu
  have hbound : mafThresholdCurve sys τ * (u - u_star) ≤
      mafPointwiseObj sys 0 (u + z) - mafPointwiseObj sys 0 (u_star + z) := by linarith
  rw [← hdual] at hbound; linarith

/-- Integrability of `gammaPDFReal M μ` on `(0, ∞)` for `M ≥ 1` and `μ > 0`. -/
theorem integrableOn_gammaPDFReal_Ioi {M : ℕ} (hM : 1 ≤ M) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun z : ℝ ↦ ProbabilityTheory.gammaPDFReal M μ z) (Set.Ioi 0) :=
  (TauCeti.Probability.integrable_gammaPDFReal
    (a := (M : ℝ)) (r := μ) (by positivity) hμ).integrableOn

/-- Total integral of `gammaPDFReal M μ` on `(0, ∞)` is `1` for `M ≥ 1` and `μ > 0`. -/
theorem integral_Ioi_gammaPDFReal_eq_one {M : ℕ} (hM : 1 ≤ M) {μ : ℝ} (hμ : 0 < μ) :
    (∫ z in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal M μ z) = 1 := by
  have hint := TauCeti.Probability.integrable_gammaPDFReal
    (a := (M : ℝ)) (r := μ) (by positivity) hμ
  have hcompl : (∫ z in Set.Iic (0 : ℝ), ProbabilityTheory.gammaPDFReal M μ z) +
      (∫ z in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal M μ z) =
      ∫ z, ProbabilityTheory.gammaPDFReal M μ z := by
    simpa only [Set.compl_Iic] using integral_add_compl measurableSet_Iic hint
  have hiic : (∫ z in Set.Iic (0 : ℝ), ProbabilityTheory.gammaPDFReal M μ z) = 0 := by
    rw [integral_Iic_eq_integral_Iio]; exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [ProbabilityTheory.gammaPDFReal, not_le.mpr (mem_Iio.mp hz)]
  have htot : (∫ z, ProbabilityTheory.gammaPDFReal M μ z) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg
        (a := (M : ℝ)) (r := μ) (by positivity) hμ))
      (ProbabilityTheory.measurable_gammaPDFReal _ _).aestronglyMeasurable]
    have hlin := ProbabilityTheory.lintegral_gammaPDF_eq_one
      (a := (M : ℝ)) (r := μ) (by positivity) hμ
    simp only [ProbabilityTheory.gammaPDF] at hlin; rw [hlin, ENNReal.toReal_one]
  linarith

/-- On `(0, ∞)`, `z * gammaPDFReal M μ z = (M / μ) * gammaPDFReal (M + 1) μ z` for `M ≥ 1`. -/
theorem mul_gammaPDFReal_eq_succ {M : ℕ} (hM : 1 ≤ M) {μ z : ℝ} (hz : 0 < z) :
    z * ProbabilityTheory.gammaPDFReal M μ z =
      ((M : ℝ) / μ) * ProbabilityTheory.gammaPDFReal (M + 1) μ z := by
  have h1 := TauCeti.Probability.gammaPDFReal_nat_eq (k := M + 1) (r := μ) (by omega) hz.le
  rw [Nat.cast_add, Nat.cast_one] at h1
  rw [TauCeti.Probability.gammaPDFReal_nat_eq (r := μ) hM hz.le, h1, Nat.add_sub_cancel]
  by_cases hμ : μ = 0
  · subst hμ; simp [zero_pow (Nat.succ_ne_zero M), zero_pow (by omega : M ≠ 0)]
  · have hfacM : (M.factorial : ℝ) = (M : ℝ) * ((M - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : M ≠ 0)).symm
    have hpow_z : z ^ M = z * z ^ (M - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ']
    rw [hfacM, pow_succ' μ M, hpow_z]
    field_simp [hμ, (Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0),
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((M - 1).factorial : ℝ) ≠ 0)]

/-- Integrability of `z ↦ z * gammaPDFReal M μ z` on `(0, ∞)` for `M ≥ 1` and `μ > 0`. -/
theorem integrableOn_mul_gammaPDFReal {M : ℕ} (hM : 1 ≤ M) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun z : ℝ ↦ z * ProbabilityTheory.gammaPDFReal M μ z) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_gammaPDFReal_Ioi (by omega : 1 ≤ M + 1) hμ).const_mul ((M : ℝ) / μ))
    (fun _ hz ↦ by rw [mul_gammaPDFReal_eq_succ hM hz, Nat.cast_add, Nat.cast_one])
    measurableSet_Ioi

/-- Mean of an Erlang(`M`, `μ`) random variable on `(0, ∞)` equals `M / μ`. -/
theorem integral_Ioi_mul_gammaPDFReal_eq {M : ℕ} (hM : 1 ≤ M) {μ : ℝ} (hμ : 0 < μ) :
    (∫ z in Set.Ioi (0 : ℝ), z * ProbabilityTheory.gammaPDFReal M μ z) = (M : ℝ) / μ := by
  have h1 := integral_Ioi_gammaPDFReal_eq_one (M := M + 1) (by omega) hμ
  rw [Nat.cast_add, Nat.cast_one] at h1
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ hz ↦ mul_gammaPDFReal_eq_succ hM hz,
    integral_const_mul, h1, mul_one]

/-- Integrability of `z ↦ thresholdPolicy τ z * gammaPDFReal M μ z` on `(0, ∞)` for `M ≥ 1`,
`μ > 0`, and `τ ≥ 0`. -/
theorem integrableOn_thresholdPolicy_mul_gammaPDFReal {M : ℕ} (hM : 1 ≤ M) {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    IntegrableOn (fun z : ℝ ↦ thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal M μ z)
      (Set.Ioi 0) := by
  refine ((integrableOn_gammaPDFReal_Ioi hM hμ).const_mul τ).mono'
    ((by unfold thresholdPolicy; fun_prop : Measurable (thresholdPolicy τ)).mul
      (ProbabilityTheory.measurable_gammaPDFReal _ _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hpdf := ProbabilityTheory.gammaPDFReal_nonneg (a := (M : ℝ)) (r := μ) (by positivity) hμ z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (thresholdPolicy_nonneg τ z) hpdf)]
  exact mul_le_mul_of_nonneg_right (max_le (by linarith [mem_Ioi.mp hz]) hτ) hpdf

/-- Expected waiting time `∫_{Ioi 0} thresholdPolicy τ z * gammaPDFReal M μ z dz =
erlangTailWait M μ τ` for `M ≥ 1`, `μ > 0`, and `τ ≥ 0`. -/
theorem integral_Ioi_thresholdPolicy_mul_gammaPDFReal {M : ℕ} (hM : 1 ≤ M) {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    (∫ z in Set.Ioi (0 : ℝ), thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal M μ z) =
      erlangTailWait M μ τ := by
  have hint := integrableOn_thresholdPolicy_mul_gammaPDFReal hM hμ hτ
  rw [← Ioc_union_Ioi_eq_Ioi hτ, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hτ))]
  have h_hi : (∫ z in Set.Ioi τ, thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal M μ z) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [thresholdPolicy, max_eq_right (sub_nonpos.mpr (le_of_lt hz))]
  have h_lo : (∫ z in Set.Ioc 0 τ, thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal M μ z) =
      ∫ z in (0 : ℝ)..τ, (τ - z) * ProbabilityTheory.gammaPDFReal M μ z := by
    rw [intervalIntegral.integral_of_le hτ]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      simp [thresholdPolicy, max_eq_left (sub_nonneg.mpr hz.2)]
  rw [h_hi, add_zero, h_lo, erlangTailWait_eq_integral hM hμ hτ]

/-- Upper bound `erlangTailWait M μ τ ≤ τ` for `M ≥ 1`, `μ > 0`, and `τ ≥ 0`. -/
theorem erlangTailWait_le_self {M : ℕ} (hM : 1 ≤ M) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangTailWait M μ τ ≤ τ := by
  rw [← integral_Ioi_thresholdPolicy_mul_gammaPDFReal hM hμ hτ]
  have hle := setIntegral_mono_on (integrableOn_thresholdPolicy_mul_gammaPDFReal hM hμ hτ)
    ((integrableOn_gammaPDFReal_Ioi hM hμ).const_mul τ) measurableSet_Ioi fun z hz ↦
      mul_le_mul_of_nonneg_right (max_le (by linarith [mem_Ioi.mp hz]) hτ)
        (ProbabilityTheory.gammaPDFReal_nonneg (a := (M : ℝ)) (r := μ) (by positivity) hμ z)
  rwa [integral_const_mul, integral_Ioi_gammaPDFReal_eq_one hM hμ, mul_one] at hle

/-- Integrability of `z ↦ Real.exp (-2 * θ * (w z + z)) * gammaPDFReal M μ z` on `(0, ∞)` for
any measurable policy `w` with `w z ≥ 0` on `z ≥ 0`. -/
theorem integrableOn_exp_policy_mul_gammaPDFReal {M : ℕ} (hM : 1 ≤ M) {μ θ : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) :
    IntegrableOn
      (fun z : ℝ ↦ Real.exp (-2 * θ * (w z + z)) * ProbabilityTheory.gammaPDFReal M μ z)
      (Set.Ioi 0) := by
  refine (integrableOn_gammaPDFReal_Ioi hM hμ).mono'
    ((Real.measurable_exp.comp (measurable_const.mul (hw_meas.add measurable_id))).mul
      (ProbabilityTheory.measurable_gammaPDFReal _ _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hpdf := ProbabilityTheory.gammaPDFReal_nonneg (a := (M : ℝ)) (r := μ) (by positivity) hμ z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hpdf)]
  exact mul_le_of_le_one_left hpdf (Real.exp_le_one_iff.mpr
    (by have := hw_nonneg z (le_of_lt hz); nlinarith [mem_Ioi.mp hz]))

/-- Threshold Laplace integral `∫_{Ioi 0} exp (-2 * θ * (thresholdPolicy τ z + z)) *
gammaPDFReal M μ z dz = erlangLaplaceThreshold M μ θ τ` for `M ≥ 1`, `μ > 0`, `θ > 0`, `τ ≥ 0`. -/
theorem integral_Ioi_exp_thresholdPolicy_mul_gammaPDFReal {M : ℕ} (hM : 1 ≤ M) {μ θ τ : ℝ}
    (hμ : 0 < μ) (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    (∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-2 * θ * (thresholdPolicy τ z + z)) * ProbabilityTheory.gammaPDFReal M μ z) =
      erlangLaplaceThreshold M μ θ τ := by
  have hint := integrableOn_exp_policy_mul_gammaPDFReal hM hμ hθ
    (by unfold thresholdPolicy; fun_prop) (fun z _ ↦ thresholdPolicy_nonneg τ z)
  rw [← Ioc_union_Ioi_eq_Ioi hτ, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hτ))]
  have h_lo : (∫ z in Set.Ioc 0 τ,
      Real.exp (-2 * θ * (thresholdPolicy τ z + z)) * ProbabilityTheory.gammaPDFReal M μ z) =
      ∫ z in (0 : ℝ)..τ, Real.exp (-2 * θ * τ) * ProbabilityTheory.gammaPDFReal M μ z := by
    rw [intervalIntegral.integral_of_le hτ]; exact setIntegral_congr_fun measurableSet_Ioc
      fun z hz ↦ by rw [thresholdPolicy_add_eq_max, max_eq_left hz.2]
  have h_hi : (∫ z in Set.Ioi τ,
      Real.exp (-2 * θ * (thresholdPolicy τ z + z)) * ProbabilityTheory.gammaPDFReal M μ z) =
      ∫ z in Set.Ioi τ, Real.exp (-2 * θ * z) * ProbabilityTheory.gammaPDFReal M μ z :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      rw [thresholdPolicy_add_eq_max, max_eq_right (le_of_lt hz)]
  rw [h_lo, h_hi, erlangLaplaceThreshold_eq_integral hM hμ hθ hτ]

/-- Negative-binomial probability mass $\binom{\rho - 1}{K - 1} \epsilon^{\rho - K}
(1 - \epsilon)^K$ for total transmission rounds $\rho \ge K$ (eq. (57)). -/
def mafNegBinomWeight (K : ℕ) (ε : ℝ) (ρ : ℕ) : ℝ :=
  (Nat.choose (ρ - 1) (K - 1) : ℝ) * ε ^ (ρ - K) * (1 - ε) ^ K

/-- Definitional expansion of `mafNegBinomWeight`. -/
theorem mafNegBinomWeight_def (K : ℕ) (ε : ℝ) (ρ : ℕ) :
    mafNegBinomWeight K ε ρ =
      (Nat.choose (ρ - 1) (K - 1) : ℝ) * ε ^ (ρ - K) * (1 - ε) ^ K := rfl

/-- `mafNegBinomWeight` agrees definitionally with `negBinomWeight`. -/
theorem mafNegBinomWeight_eq_negBinomWeight (K : ℕ) (ε : ℝ) (ρ : ℕ) :
    mafNegBinomWeight K ε ρ = negBinomWeight K ε ρ := rfl

private lemma sum_range_choose_add (r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), Nat.choose (k + r) r) = Nat.choose (m + (r + 1)) (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + (r + 1) = m + r + 1 by omega,
      show m + 1 + r = m + r + 1 by omega, show m + 1 + (r + 1) = m + r + 2 by omega,
      add_comm ((m + r + 1).choose (r + 1)), Nat.choose_succ_succ (m + r + 1) r]

private lemma hasSum_binomSeries (r : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    HasSum (fun m : ℕ ↦ (Nat.choose (m + r) r : ℝ) * ε ^ m) ((1 - ε)⁻¹ ^ (r + 1)) := by
  induction r with
  | zero => simpa using hasSum_geometric_of_lt_one hε0 hε1
  | succ r ih =>
    have hg := hasSum_geometric_of_lt_one hε0 hε1
    have hprod : Summable fun x : ℕ × ℕ ↦ ((Nat.choose (x.1 + r) r : ℝ) * ε ^ x.1) * ε ^ x.2 :=
      ih.summable.mul_of_nonneg hg.summable
        (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0 m)) (fun n ↦ pow_nonneg hε0 n)
    have hsum_range := summable_sum_mul_range_of_summable_mul
      (f := fun m ↦ (Nat.choose (m + r) r : ℝ) * ε ^ m) (g := fun n ↦ ε ^ n) hprod
    convert hsum_range.hasSum using 1
    · ext m
      have hsum : (∑ k ∈ Finset.range (m + 1),
          (Nat.choose (k + r) r : ℝ) * ε ^ k * ε ^ (m - k)) =
          ((∑ k ∈ Finset.range (m + 1), Nat.choose (k + r) r : ℕ) : ℝ) * ε ^ m := by
        rw [Nat.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [hsum, sum_range_choose_add]
    · rw [← ih.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hprod,
        ih.tsum_eq, hg.tsum_eq]; ring

private lemma mafNegBinomWeight_eq {r : ℕ} (hr : 1 ≤ r) (ε : ℝ) (m : ℕ) :
    mafNegBinomWeight r ε (r + m) =
      ((Nat.choose (m + (r - 1)) (r - 1) : ℝ) * ε ^ m) * (1 - ε) ^ r := by
  rw [mafNegBinomWeight, show r + m - 1 = m + (r - 1) by omega, Nat.add_sub_cancel_left]

/-- Nonnegativity of `mafNegBinomWeight r ε (r + m)` for `0 ≤ ε < 1`. -/
theorem mafNegBinomWeight_nonneg {r : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (m : ℕ) :
    0 ≤ mafNegBinomWeight r ε (r + m) :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε0 _))
    (pow_nonneg (sub_nonneg.mpr hε1.le) r)

/-- Summability with total mass `1` for `mafNegBinomWeight r ε (r + m)`. -/
theorem hasSum_mafNegBinomWeight {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    HasSum (fun m : ℕ ↦ mafNegBinomWeight r ε (r + m)) 1 := by
  have hs := (hasSum_binomSeries (r - 1) hε0 hε1).mul_right ((1 - ε) ^ r)
  simp only [← mafNegBinomWeight_eq hr, Nat.sub_add_cancel hr, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero r (sub_ne_zero.mpr hε1.ne'))] at hs
  exact hs

/-- Negative-binomial identity `mafNegBinomWeight K ε (K + m) * (K + m) =
(K / (1 - ε)) * mafNegBinomWeight (K + 1) ε ((K + 1) + m)` for `K ≥ 1` and `ε < 1`. -/
theorem mafNegBinomWeight_mul_shape {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε1 : ε < 1) (m : ℕ) :
    mafNegBinomWeight K ε (K + m) * ((K + m : ℕ) : ℝ) =
      ((K : ℝ) / (1 - ε)) * mafNegBinomWeight (K + 1) ε ((K + 1) + m) := by
  rw [mafNegBinomWeight, mafNegBinomWeight, show K + m - 1 = m + (K - 1) by omega,
    Nat.add_sub_cancel_left, show (K + 1) + m - 1 = m + K by omega, Nat.add_sub_cancel_left]
  have hchoose : (Nat.choose (m + (K - 1)) (K - 1) : ℝ) * ((K + m : ℕ) : ℝ) =
      (K : ℝ) * (Nat.choose (m + K) K : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (m + (K - 1)) (K - 1)
    rw [show m + (K - 1) + 1 = m + K by omega, Nat.sub_add_cancel hK, Nat.add_comm m K] at hnat
    have hcast : (((K + m) * Nat.choose (m + (K - 1)) (K - 1) : ℕ) : ℝ) =
        ((Nat.choose (K + m) K * K : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.add_comm m K, mul_comm] using hcast
  rw [pow_succ (1 - ε) K]
  calc (Nat.choose (m + (K - 1)) (K - 1) : ℝ) * ε ^ m * (1 - ε) ^ K * ((K + m : ℕ) : ℝ)
      = ((Nat.choose (m + (K - 1)) (K - 1) : ℝ) * ((K + m : ℕ) : ℝ)) * ε ^ m * (1 - ε) ^ K := by
        ring
    _ = ((K : ℝ) * (Nat.choose (m + K) K : ℝ)) * ε ^ m * (1 - ε) ^ K := by rw [hchoose]
    _ = ((K : ℝ) / (1 - ε)) * ((Nat.choose (m + K) K : ℝ) * ε ^ m * ((1 - ε) ^ K * (1 - ε))) := by
        field_simp [sub_ne_zero.mpr hε1.ne']

/-- `HasSum` for `m ↦ mafNegBinomWeight K ε (K + m) * ((K + m : ℕ) / μ)` with limit
`K / (μ * (1 - ε))` (eq. (40)). -/
theorem hasSum_mafNegBinomWeight_mul_shape_div {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (μ : ℝ) :
    HasSum (fun m : ℕ ↦ mafNegBinomWeight K ε (K + m) * (((K + m : ℕ) : ℝ) / μ))
      ((K : ℝ) / (μ * (1 - ε))) := by
  have hs := (hasSum_mafNegBinomWeight (by omega : 1 ≤ K + 1) hε0 hε1).mul_left
    ((K : ℝ) / (μ * (1 - ε)))
  rw [mul_one] at hs; convert hs using 1; ext m
  rw [← mul_div_assoc, mafNegBinomWeight_mul_shape hK hε1 m]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Summability of `m ↦ mafNegBinomWeight K ε (K + m) * erlangTailWait (K + m) μ τ`. -/
theorem summable_mafNegBinomWeight_mul_erlangTailWait {K : ℕ} (hK : 1 ≤ K) {ε μ τ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    Summable (fun m : ℕ ↦ mafNegBinomWeight K ε (K + m) * erlangTailWait (K + m) μ τ) :=
  Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (mafNegBinomWeight_nonneg hε0 hε1 m)
      (erlangTailWait_nonneg (by omega) hμ hτ))
    (fun m ↦ mul_le_mul_of_nonneg_left (erlangTailWait_le_self (by omega) hμ hτ)
      (mafNegBinomWeight_nonneg hε0 hε1 m))
    ((hasSum_mafNegBinomWeight hK hε0 hε1).summable.mul_right τ)

/-- Expectation of a functional $g(\tilde{Y})$ under the negative-binomial Erlang mixture law of
the previous epoch's total service time $\tilde{Y}$ (eqs. (55)–(61)). -/
noncomputable def mafErlangExpectation (K : ℕ) (ε μ : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑' m : ℕ, mafNegBinomWeight K ε (K + m) *
    ∫ z in Set.Ioi (0 : ℝ), g z * ProbabilityTheory.gammaPDFReal (K + m) μ z

/-- Definitional expansion of `mafErlangExpectation`. -/
theorem mafErlangExpectation_def (K : ℕ) (ε μ : ℝ) (g : ℝ → ℝ) :
    mafErlangExpectation K ε μ g =
      ∑' m : ℕ, mafNegBinomWeight K ε (K + m) *
        ∫ z in Set.Ioi (0 : ℝ), g z * ProbabilityTheory.gammaPDFReal (K + m) μ z := rfl

/-- Expected epoch length $\mathbb{E}[\Gamma(K, \epsilon, w)] = \mathbb{E}[w(\tilde{Y})] +
\frac{K}{\mu(1-\epsilon)}$ for a general waiting policy $w$ (eq. (40)). -/
noncomputable def mafPolicyEpochLen {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  mafErlangExpectation K sys.ε sys.μ w + (K : ℝ) / (sys.μ * (1 - sys.ε))

/-- Definitional expansion of `mafPolicyEpochLen`. -/
theorem mafPolicyEpochLen_def {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) :
    mafPolicyEpochLen sys w =
      mafErlangExpectation K sys.ε sys.μ w + (K : ℝ) / (sys.μ * (1 - sys.ε)) := rfl

/-- Expected total epoch sum MSE for a general waiting policy $w$ (eqs. (29), (43)). -/
noncomputable def mafPolicyTotalMSE {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    (mafPolicyEpochLen sys w - (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
      (1 - mafErlangExpectation K sys.ε sys.μ
        (fun z : ℝ ↦ Real.exp (-2 * sys.θ k * (w z + z)))))

/-- Definitional expansion of `mafPolicyTotalMSE`. -/
theorem mafPolicyTotalMSE_def {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) :
    mafPolicyTotalMSE sys w =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        (mafPolicyEpochLen sys w - (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
          (1 - mafErlangExpectation K sys.ε sys.μ
            (fun z : ℝ ↦ Real.exp (-2 * sys.θ k * (w z + z))))) := rfl

/-- Long-term average sum MSE $\frac{\sum_{k=1}^K \mathbb{E}[\text{cycle MSE}^{[k]}]}
{\mathbb{E}[\Gamma]}$ of a general waiting policy $w$ under MAF scheduling (eq. (29)). -/
noncomputable def mafPolicyAvgSumMSE {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) : ℝ :=
  mafPolicyTotalMSE sys w / mafPolicyEpochLen sys w

/-- Definitional expansion of `mafPolicyAvgSumMSE`. -/
theorem mafPolicyAvgSumMSE_def {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) :
    mafPolicyAvgSumMSE sys w = mafPolicyTotalMSE sys w / mafPolicyEpochLen sys w := rfl

/-- `mafPolicyAvgSumMSE` coincides with `stationarySumMSE` from `SystemModel`. -/
theorem mafPolicyAvgSumMSE_eq_stationarySumMSE {K : ℕ} (sys : MultiProcessOUSystem K) (w : ℝ → ℝ) :
    mafPolicyAvgSumMSE sys w =
      stationarySumMSE sys (mafPolicyEpochLen sys w)
        (fun k ↦ mafErlangExpectation K sys.ε sys.μ
          (fun z : ℝ ↦ Real.exp (-2 * sys.θ k * (w z + z)))) := by
  simp only [mafPolicyAvgSumMSE_def, mafPolicyTotalMSE_def, stationarySumMSE_def,
    stationaryProcessMSE_def, expectedCycleMSE_def, ouStationaryVar_def, Finset.sum_div]

/-- For a nonnegative policy $w$, `mafPolicyEpochLen sys w` is strictly positive. -/
theorem mafPolicyEpochLen_pos {K : ℕ} (sys : MultiProcessOUSystem K) {w : ℝ → ℝ}
    (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) :
    0 < mafPolicyEpochLen sys w := by
  rw [mafPolicyEpochLen, mafErlangExpectation]
  have hw_exp : 0 ≤ ∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
      ∫ z in Set.Ioi (0 : ℝ), w z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z :=
    tsum_nonneg fun m ↦ mul_nonneg (mafNegBinomWeight_nonneg sys.hε_nonneg sys.hε_lt_one m)
      (setIntegral_nonneg measurableSet_Ioi fun z hz ↦ mul_nonneg (hw_nonneg z (le_of_lt hz))
        (ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ) + (m : ℝ)) (r := sys.μ)
          (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr sys.hK) (Nat.cast_nonneg m)) sys.hμ z))
  have hbase : 0 < (K : ℝ) / (sys.μ * (1 - sys.ε)) :=
    div_pos (Nat.cast_pos.mpr sys.hK) (mul_pos sys.hμ sys.one_sub_eps_pos)
  linarith

/-- Integrability of `z ↦ thresholdPolicy τ z * gammaPDFReal (K + m) sys.μ z` on `(0, ∞)`. -/
theorem integrableOn_thresholdPolicy_k_m {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    IntegrableOn (fun z : ℝ ↦ thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z)
      (Set.Ioi 0) := by
  simpa only [Nat.cast_add] using integrableOn_thresholdPolicy_mul_gammaPDFReal
    (Nat.le_add_right_of_le sys.hK (k := m)) sys.hμ hτ

/-- Integral evaluation `∫ z in Ioi 0, thresholdPolicy τ z * gammaPDFReal (K + m) sys.μ z =
erlangTailWait (K + m) sys.μ τ`. -/
theorem integral_Ioi_thresholdPolicy_k_m {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) :
    (∫ z in Set.Ioi (0 : ℝ), thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) =
      erlangTailWait (K + m) sys.μ τ := by
  simpa only [Nat.cast_add] using integral_Ioi_thresholdPolicy_mul_gammaPDFReal
    (Nat.le_add_right_of_le sys.hK (k := m)) sys.hμ hτ

/-- Summability of the threshold-policy Erlang mixture series. -/
theorem summable_thresholdPolicy_k_m {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Summable (fun m : ℕ ↦ mafNegBinomWeight K sys.ε (K + m) *
      ∫ z in Set.Ioi 0, thresholdPolicy τ z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) := by
  simp_rw [integral_Ioi_thresholdPolicy_k_m sys hτ]
  exact summable_mafNegBinomWeight_mul_erlangTailWait sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ hτ

/-- On `thresholdPolicy τ` ($\tau \ge 0$), `mafErlangExpectation` equals `mafExpectedWait`. -/
theorem mafErlangExpectation_thresholdPolicy_eq {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mafErlangExpectation K sys.ε sys.μ (thresholdPolicy τ) =
      mafExpectedWait K sys.ε sys.μ τ := by
  rw [mafErlangExpectation, mafExpectedWait_def]
  exact tsum_congr fun m ↦ by
    rw [integral_Ioi_thresholdPolicy_k_m sys hτ m, mafNegBinomWeight_eq_negBinomWeight]

/-- On `thresholdPolicy τ` ($\tau \ge 0$), the Laplace expectation equals `mafEpochLaplace`. -/
theorem mafErlangExpectation_exp_thresholdPolicy_eq {K : ℕ} (sys : MultiProcessOUSystem K)
    (k : Fin K) {τ : ℝ} (hτ : 0 ≤ τ) :
    mafErlangExpectation K sys.ε sys.μ
        (fun z : ℝ ↦ Real.exp (-2 * sys.θ k * (thresholdPolicy τ z + z))) =
      mafEpochLaplace K sys.ε sys.μ (sys.θ k) τ := by
  rw [mafErlangExpectation, mafEpochLaplace_def]; refine tsum_congr fun m ↦ ?_
  have h := integral_Ioi_exp_thresholdPolicy_mul_gammaPDFReal
    (Nat.le_add_right_of_le sys.hK (k := m)) sys.hμ (sys.hθ k) hτ
  rw [Nat.cast_add] at h; rw [h, mafNegBinomWeight_eq_negBinomWeight]

/-! ### 4. Dinkelbach auxiliary objective $p(\beta)$ and multiplier $\zeta^*(\beta)$ -/

/-- Expected total epoch sum MSE under threshold policy $w_\tau(z) = [\tau - z]^+$ (eq. (33)). -/
noncomputable def mafThresholdTotalMSE {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    (mafExpectedWait K sys.ε sys.μ τ + (K : ℝ) / (sys.μ * (1 - sys.ε)) -
      (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
        (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) τ))

/-- Definitional expansion of `mafThresholdTotalMSE`. -/
theorem mafThresholdTotalMSE_def {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) :
    mafThresholdTotalMSE sys τ =
      ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        (mafExpectedWait K sys.ε sys.μ τ + (K : ℝ) / (sys.μ * (1 - sys.ε)) -
          (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) τ)) := rfl

/-- Expected epoch length $H(\tau) + \frac{K}{\mu(1-\epsilon)}$ under threshold $\tau$
(eq. (40)). -/
noncomputable def mafThresholdEpochLen {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) : ℝ :=
  mafExpectedWait K sys.ε sys.μ τ + (K : ℝ) / (sys.μ * (1 - sys.ε))

/-- Definitional expansion of `mafThresholdEpochLen`. -/
theorem mafThresholdEpochLen_def {K : ℕ} (sys : MultiProcessOUSystem K) (τ : ℝ) :
    mafThresholdEpochLen sys τ =
      mafExpectedWait K sys.ε sys.μ τ + (K : ℝ) / (sys.μ * (1 - sys.ε)) := rfl

/-- `mafThresholdEpochLen sys τ` is strictly positive for every $\tau \ge 0$. -/
theorem mafThresholdEpochLen_pos {K : ℕ} (sys : MultiProcessOUSystem K) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < mafThresholdEpochLen sys τ := by
  rw [mafThresholdEpochLen]
  have hH := mafExpectedWait_nonneg sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ hτ
  have hbase : 0 < (K : ℝ) / (sys.μ * (1 - sys.ε)) :=
    div_pos (Nat.cast_pos.mpr sys.hK) (mul_pos sys.hμ sys.one_sub_eps_pos)
  linarith

/-- On `thresholdPolicy τ` ($\tau \ge 0$), `mafPolicyEpochLen` equals `mafThresholdEpochLen`. -/
theorem mafPolicyEpochLen_thresholdPolicy {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mafPolicyEpochLen sys (thresholdPolicy τ) = mafThresholdEpochLen sys τ := by
  rw [mafPolicyEpochLen, mafErlangExpectation_thresholdPolicy_eq sys hτ, mafThresholdEpochLen]

/-- On `thresholdPolicy τ` ($\tau \ge 0$), `mafPolicyTotalMSE` equals `mafThresholdTotalMSE`. -/
theorem mafPolicyTotalMSE_thresholdPolicy {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mafPolicyTotalMSE sys (thresholdPolicy τ) = mafThresholdTotalMSE sys τ := by
  simp only [mafPolicyTotalMSE, mafThresholdTotalMSE,
    mafPolicyEpochLen_thresholdPolicy sys hτ, mafThresholdEpochLen]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mafErlangExpectation_exp_thresholdPolicy_eq sys k hτ]

/-- On `thresholdPolicy τ` ($\tau \ge 0$), `mafPolicyAvgSumMSE` equals
`mafThresholdTotalMSE sys τ / mafThresholdEpochLen sys τ`. -/
theorem mafPolicyAvgSumMSE_thresholdPolicy {K : ℕ} (sys : MultiProcessOUSystem K)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    mafPolicyAvgSumMSE sys (thresholdPolicy τ) =
      mafThresholdTotalMSE sys τ / mafThresholdEpochLen sys τ := by
  rw [mafPolicyAvgSumMSE, mafPolicyTotalMSE_thresholdPolicy sys hτ,
    mafPolicyEpochLen_thresholdPolicy sys hτ]

/-- Dinkelbach auxiliary objective evaluated at threshold $\tau$ and parameter $\beta$
(eqs. (33), (36)). -/
noncomputable def mafDinkelbachAux {K : ℕ} (sys : MultiProcessOUSystem K) (β τ : ℝ) : ℝ :=
  mafThresholdTotalMSE sys τ - β * mafThresholdEpochLen sys τ

/-- Definitional expansion of `mafDinkelbachAux`. -/
theorem mafDinkelbachAux_def {K : ℕ} (sys : MultiProcessOUSystem K) (β τ : ℝ) :
    mafDinkelbachAux sys β τ = mafThresholdTotalMSE sys τ - β * mafThresholdEpochLen sys τ := rfl

/-- Optimal Dinkelbach auxiliary function
$p(\beta) = \mathrm{mafDinkelbachAux}\;\mathrm{sys}\;\beta\;(\tau^*_{\mathrm{MAF}}(\beta))$
(eqs. (33), (36)). -/
noncomputable def mafDinkelbachOptimal {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) : ℝ :=
  mafDinkelbachAux sys β (mafOptimalThreshold sys β)

/-- Definitional expansion of `mafDinkelbachOptimal`. -/
theorem mafDinkelbachOptimal_def {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    mafDinkelbachOptimal sys β = mafDinkelbachAux sys β (mafOptimalThreshold sys β) := rfl

/-- Sampling-constraint Lagrange multiplier
$\zeta^*(\beta) = \max\!\left(\frac{G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(\tau^*(\beta))
- \beta}{1 - \epsilon}, 0\right)$ (eq. (52)). -/
noncomputable def mafLagrangeMultiplier {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) : ℝ :=
  max ((mafThresholdCurve sys (mafOptimalThreshold sys β) - β) / (1 - sys.ε)) 0

/-- Definitional expansion of `mafLagrangeMultiplier`. -/
theorem mafLagrangeMultiplier_def {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    mafLagrangeMultiplier sys β =
      max ((mafThresholdCurve sys (mafOptimalThreshold sys β) - β) / (1 - sys.ε)) 0 := rfl

/-- `mafLagrangeMultiplier sys β` is nonnegative. -/
theorem mafLagrangeMultiplier_nonneg {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    0 ≤ mafLagrangeMultiplier sys β := le_max_right _ _

/-- Dual stationarity identity $\beta + \zeta^*(\beta)(1 - \epsilon) =
G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(\tau^*(\beta))$ on
$[G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem mafThreshold_dual_eq {K : ℕ} (sys : MultiProcessOUSystem K) {β : ℝ}
    (hβ_lo : mafThresholdCurve sys 0 ≤ β)
    (hβ_hi : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) :
    β + mafLagrangeMultiplier sys β * (1 - sys.ε) =
      mafThresholdCurve sys (mafOptimalThreshold sys β) := by
  obtain ⟨_, hGinv⟩ := exists_mafThresholdCurve_eq sys hβ_lo hβ_hi
  have hβ_le : β ≤ mafThresholdCurve sys (mafOptimalThreshold sys β) :=
    calc β = mafThresholdCurve sys (thresholdInv (mafThresholdCurve sys) β) := hGinv.symm
      _ ≤ mafThresholdCurve sys (mafOptimalThreshold sys β) :=
        (strictMono_mafThresholdCurve sys).monotone (le_max_left _ _)
  have hdiv : 0 ≤ (mafThresholdCurve sys (mafOptimalThreshold sys β) - β) / (1 - sys.ε) :=
    div_nonneg (sub_nonneg.mpr hβ_le) sys.one_sub_eps_pos.le
  rw [mafLagrangeMultiplier, max_eq_left hdiv, div_mul_cancel₀ _ sys.one_sub_eps_pos.ne']; ring

/-- Sampling feasibility of the optimal threshold policy $w_\tau(z)$ for
$\tau = \mathrm{mafOptimalThreshold}\;\mathrm{sys}\;\beta$. -/
theorem mafThreshold_feasible {K : ℕ} (sys : MultiProcessOUSystem K) (β : ℝ) :
    (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤
      (1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ
        (thresholdPolicy (mafOptimalThreshold sys β)) := by
  have hτ_nonneg := mafOptimalThreshold_nonneg sys β
  rw [mafErlangExpectation_thresholdPolicy_eq sys hτ_nonneg]
  obtain ⟨hcon_nonneg, hcon_eq⟩ := apply_mafConstraintThreshold_eq sys
  have hH_le :=
    (strictMonoOn_mafExpectedWait sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ).monotoneOn
      hcon_nonneg hτ_nonneg (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_left hH_le sys.one_sub_eps_pos.le
  rw [hcon_eq, ← mul_assoc, mul_one_div_cancel sys.one_sub_eps_pos.ne', one_mul] at hmul
  exact le_trans (le_max_left _ _) hmul

/-- Complementary slackness $\zeta^*(\beta) \cdot \left((1 - \epsilon)
\mathbb{E}[w_{\tau^*}(\tilde{Y})] - \left(\frac{K}{f_{\max}} - \frac{K}{\mu}\right)\right) = 0$. -/
theorem mafThreshold_complementary_slackness {K : ℕ} (sys : MultiProcessOUSystem K)
    {β : ℝ} (hβ_lo : mafThresholdCurve sys 0 ≤ β)
    (hβ_hi : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) :
    mafLagrangeMultiplier sys β *
      ((1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ
          (thresholdPolicy (mafOptimalThreshold sys β)) -
        ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ)) = 0 := by
  set x₁ := thresholdInv (mafThresholdCurve sys) β; set x₂ := mafConstraintThreshold sys
  rcases le_total x₂ x₁ with h | h
  · obtain ⟨_, hGinv⟩ := exists_mafThresholdCurve_eq sys hβ_lo hβ_hi
    rw [show mafLagrangeMultiplier sys β = 0 by
      rw [mafLagrangeMultiplier, mafOptimalThreshold, max_eq_left h, hGinv]; simp, zero_mul]
  · rcases eq_or_lt_of_le h with heq | hlt
    · obtain ⟨_, hGinv⟩ := exists_mafThresholdCurve_eq sys hβ_lo hβ_hi
      rw [show mafLagrangeMultiplier sys β = 0 by
        rw [mafLagrangeMultiplier, mafOptimalThreshold, max_eq_right h, ← heq, hGinv]; simp,
        zero_mul]
    · obtain ⟨hx₁_nonneg, _⟩ := exists_mafThresholdCurve_eq sys hβ_lo hβ_hi
      have hx₂_pos : 0 < x₂ := lt_of_le_of_lt hx₁_nonneg hlt
      have hdiff_pos : 0 < (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ := by
        by_contra hle; push Not at hle
        linarith [show x₂ = 0 from thresholdInv_eq_zero_of_le
          (by rw [mafExpectedWait_zero]; simp [max_eq_right hle])]
      obtain ⟨hx₂_nonneg, hH_eq⟩ := apply_mafConstraintThreshold_eq sys
      rw [mafOptimalThreshold, max_eq_right h,
        mafErlangExpectation_thresholdPolicy_eq sys hx₂_nonneg,
        hH_eq, ← mul_assoc, mul_one_div_cancel sys.one_sub_eps_pos.ne',
        one_mul, max_eq_left hdiff_pos.le, sub_self, mul_zero]

end Papers.arxiv_2303_13485
