module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
public import Papers.arxiv_2303_17988.BootstrapRates

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Conditional Bootstrap CLT, Bias, and Remainder Rate Helpers

This module provides the almost-sure empirical kernel second-moment convergence, conditional
bootstrap linear-term Lyapunov central limit theorem, conditional bootstrap smoothing-bias
convergence, and deterministic $o(n^{-2/5})$ remainder envelope convergence used in the proof of
Theorem 2 (`\label{th:bootstrap_SLSE}`, `SLSE.tex` Appendix `\ref{section:appendix}`, lines
753--876) of Groeneboom and Jongbloed (`arXiv:2303.17988v1`).

## Main declarations

- `Papers.arxiv_2303_17988.tendsto_ae_inv_mul_sum_psi_sq`: almost-sure convergence of
  $h_n n^{-1} \sum_{i=1}^n \psi_{t, h_n}(X_i)^2 \to g(t)^{-1} \int K(u)^2\,\mathrm{d}u$.
- `Papers.arxiv_2303_17988.tendsto_bootstrap_linear_clt`: conditional bootstrap Lyapunov CLT for
  $n^{-3/5} \sum_{i=1}^n \psi_{t, h_n}(X_i) E_i^*$.
- `Papers.arxiv_2303_17988.tendsto_bootstrap_bias_term`: conditional bootstrap smoothing-bias
  convergence $n^{2/5} (\int K_{h_n}(t - u)\tilde{f}_{n, h_{0,n}}(u)\,\mathrm{d}u -
  \tilde{f}_{n, h_{0,n}}(t)) \to \beta$.
- `Papers.arxiv_2303_17988.tendsto_bootstrap_rem_ub_zero`: deterministic $o(n^{-2/5})$ rate bound
  for the three conditional bootstrap empirical-process remainder terms.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:appendix}`, Proof of Theorem `\ref{th:bootstrap_SLSE}` (lines 753--876):
  `tendsto_ae_inv_mul_sum_psi_sq`, `tendsto_bootstrap_linear_clt`,
  `tendsto_bootstrap_bias_term`, `tendsto_bootstrap_rem_ub_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section BootstrapHelpers

private lemma measurable_indicator_of_continuousOn_Icc {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    Measurable ((Set.Icc (0 : ℝ) 1).indicator g) := by
  have hsub : Measurable ((Set.Icc (0 : ℝ) 1).domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  have heq : (Set.Icc (0 : ℝ) 1).indicator g =
      fun u ↦ if hu : u ∈ Set.Icc (0 : ℝ) 1 then
        (Set.Icc (0 : ℝ) 1).domRestrict g ⟨u, hu⟩ else 0 := by
    ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [hu]
  rw [heq]
  exact Measurable.dite hsub measurable_const measurableSet_Icc

private lemma summable_of_eventually_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : Summable g) (hev : ∀ᶠ n in atTop, f n ≤ g n) : Summable f := by
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun n ↦ hf (n + N)) (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    ((summable_nat_add_iff N).mpr hg)

private lemma bootstrapSampleLaw_integral_pow {n : ℕ} [NeZero n] (r : Fin n → ℝ)
    (j : Fin n) (p : ℕ) :
    ∫ eStar : Fin n → ℝ, eStar j ^ p ∂(bootstrapSampleLaw (Fin n) r) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, r k ^ p := by
  have hsm : StronglyMeasurable (fun x : ℝ ↦ x ^ p) :=
    (continuous_pow p).stronglyMeasurable
  rw [bootstrapSampleLaw_eq_pi,
    (integral_map (φ := fun eStar : Fin n → ℝ ↦ eStar j) (f := fun x : ℝ ↦ x ^ p)
      (measurable_pi_apply j).aemeasurable hsm.aestronglyMeasurable).symm,
    (measurePreserving_eval _ j).map_eq,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin, smul_eq_mul]

private lemma integrable_bootstrapSampleLaw_fin {n : ℕ} [NeZero n] (r : Fin n → ℝ)
    {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) :
    Integrable F (bootstrapSampleLaw (Fin n) r) := by
  rw [bootstrapSampleLaw_eq_map_uniformOn]
  have hsel : Measurable (fun k : Fin n → Fin n ↦ fun i : Fin n ↦ r (k i)) :=
    measurable_of_finite _
  exact (integrable_map_measure hF.aestronglyMeasurable hsel.aemeasurable).mpr Integrable.of_finite

/-- Almost-sure convergence of the empirical second moment
$h_n n^{-1} \sum_{i=1}^n \psi_{t, h_n}(X_i)^2 \to g(t)^{-1} \int K(u)^2\,\mathrm{d}u$ via
sub-Gaussian concentration and Borel–Cantelli. -/
theorem tendsto_ae_inv_mul_sum_psi_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {h : ℕ → ℝ}
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      h n * ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (scaledKernel K (h n) (t - X j.val ω) / g (X j.val ω)) ^ 2))
      atTop (𝓝 ((g t)⁻¹ * ∫ u, K u ^ 2)) := by
  obtain ⟨g_min, _, hg_min, _, hg_bounds, _, _, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh_lb : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n := by
    filter_upwards [hh_asymp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [lt_div_iff₀ hden] at hn; linarith
  have hh_ub : ∀ᶠ n : ℕ in atTop, h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
    filter_upwards [hh_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    rw [div_lt_iff₀ hden] at hn; linarith
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh_pos.mono fun _ h ↦ h.le) hh_ub
  let gExt : ℝ → ℝ := fun u ↦ max g_min ((Set.Icc (0 : ℝ) 1).indicator g u)
  have hgExt_meas : Measurable gExt :=
    measurable_const.max (measurable_indicator_of_continuousOn_Icc hg_cont)
  have hgExt_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, gExt u = g u := fun u hu ↦ by
    simp only [gExt, Set.indicator_of_mem hu, max_eq_right (hg_bounds u hu).1]
  have hgExt_ge : ∀ u : ℝ, g_min ≤ gExt u := fun _ ↦ le_max_left _ _
  let L : ℝ := (g t)⁻¹ * ∫ u, K u ^ 2
  have hmean_lim := tendsto_mul_integral_scaledKernel_sq_div_density hK ht hg_cont hg_pos hh_pos
    hh_zero
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  let Z : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * ∑ j : Fin n, h n * (scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)) ^ 2
  have h_dev_ae : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      |Z n ω - ∫ ω', Z n ω' ∂P| < 1 / ((k : ℝ) + 1) := by
    intro k
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let C_b : ℝ := (M₀ ^ 2 / (((1 / 2 : ℝ) * c) * g_min ^ 2)) ^ 2
    let α : ℝ := δ ^ 2 / (2 * (C_b + 1))
    have hα : 0 < α := by positivity
    have hsumm : Summable (fun n : ℕ ↦ 2 * Real.exp (-α * (n : ℝ) ^ (3 / 5 : ℝ))) := by
      refine summable_of_eventually_le (fun _ ↦ by positivity)
        (((Real.summable_nat_rpow_inv (p := 2)).mpr one_lt_two).mul_left 2) ?_
      have hlog := tendsto_rpow_mul_log_rpow_zero (a := -(3 / 5 : ℝ)) (b := (1 : ℝ))
        (by norm_num) zero_le_one
      filter_upwards [eventually_ge_atTop (2 : ℕ),
        (Metric.tendsto_nhds.mp hlog (α / 2) (half_pos hα))] with n hn2 hlt
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have h1 : (n : ℝ) ^ (-(3 / 5 : ℝ)) * Real.log (n : ℝ) < α / 2 := by
        have hlt' : |(n : ℝ) ^ (-(3 / 5 : ℝ))| * |Real.log (n : ℝ)| < α / 2 := by
          simpa [Real.dist_eq] using hlt
        rwa [abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), abs_of_nonneg hlog_nn] at hlt'
      have h2 : 2 * Real.log (n : ℝ) ≤ α * (n : ℝ) ^ (3 / 5 : ℝ) := by
        have hpos35 : 0 < (n : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        have hmul := mul_lt_mul_of_pos_right h1 hpos35
        have hcancel : (n : ℝ) ^ (-(3 / 5 : ℝ)) * Real.log (n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) =
            Real.log (n : ℝ) := by
          rw [mul_right_comm, ← Real.rpow_add hn_pos]; norm_num
        rw [hcancel] at hmul; linarith
      have hexp_le : Real.exp (-α * (n : ℝ) ^ (3 / 5 : ℝ)) ≤ ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        calc Real.exp (-α * (n : ℝ) ^ (3 / 5 : ℝ))
            ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (n : ℝ) * (2 : ℝ)))⁻¹ := by
              rw [Real.exp_neg]; congr 1; ring_nf
          _ = ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [← Real.rpow_def_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left hexp_le zero_le_two
    have htail_ev : ∀ᶠ n : ℕ in atTop,
        P.real {ω | δ ≤ |Z n ω - ∫ ω', Z n ω' ∂P|} ≤
          2 * Real.exp (-α * (n : ℝ) ^ (3 / 5 : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0, hh_pos, hh_lb] with n hn0 hn hlb
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      let B_n : ℝ := M₀ ^ 2 / (h n * g_min ^ 2)
      have hBn_nn : 0 ≤ B_n := by positivity
      let Y : Fin n → Ω → ℝ := fun j ω ↦
        h n * (scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)) ^ 2
      have hY_meas : ∀ j : Fin n, Measurable (Y j) := fun j ↦
        measurable_const.mul ((((measurable_scaledKernel hK.continuous.measurable (h n)).comp
          (measurable_const.sub (hX_meas j.val))).div
          (hgExt_meas.comp (hX_meas j.val))).pow_const 2)
      have hY_bd : ∀ (j : Fin n) (ω : Ω), 0 ≤ Y j ω ∧ Y j ω ≤ B_n := fun j ω ↦ by
        refine ⟨by dsimp only [Y]; positivity, ?_⟩
        dsimp only [Y, B_n]
        have hK_bd : |scaledKernel K (h n) (t - X j.val ω)| ≤ M₀ / h n := by
          rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hn, div_eq_mul_inv]
          exact (mul_le_mul_of_nonneg_left (hM₀ _) (inv_nonneg.mpr hn.le)).trans_eq (by ring)
        have hdiv_bd : |scaledKernel K (h n) (t - X j.val ω)| / |gExt (X j.val ω)| ≤
            (M₀ / h n) / g_min :=
          div_le_div₀ (by positivity) hK_bd hg_min
            ((le_abs_self _).trans' (hgExt_ge (X j.val ω)))
        calc h n * (scaledKernel K (h n) (t - X j.val ω) / gExt (X j.val ω)) ^ 2
            = h n * (|scaledKernel K (h n) (t - X j.val ω)| / |gExt (X j.val ω)|) ^ 2 := by
                rw [← abs_div, sq_abs]
          _ ≤ h n * ((M₀ / h n) / g_min) ^ 2 := by gcongr
          _ = M₀ ^ 2 / (h n * g_min ^ 2) := by field_simp [hn.ne', hg_min.ne']
      have hY_int : ∀ j : Fin n, Integrable (Y j) P := fun j ↦
        Integrable.of_bound (hY_meas j).aestronglyMeasurable B_n
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (hY_bd j ω).1]; exact (hY_bd j ω).2)
      let W : Fin n → Ω → ℝ := fun j ω ↦ (n : ℝ)⁻¹ * (Y j ω - ∫ ω', Y j ω' ∂P)
      let c_j : ℝ≥0 := ⟨(n : ℝ)⁻¹ ^ 2, sq_nonneg _⟩ * ⟨B_n ^ 2, sq_nonneg B_n⟩
      have hW_sub : ∀ j : Fin n, HasSubgaussianMGF (W j) c_j P := fun j ↦ by
        have hmean_ge : 0 ≤ ∫ ω', Y j ω' ∂P := integral_nonneg fun ω ↦ (hY_bd j ω).1
        have hmean_le : ∫ ω', Y j ω' ∂P ≤ B_n := by
          calc ∫ ω', Y j ω' ∂P ≤ ∫ _ω' : Ω, B_n ∂P :=
                integral_mono (hY_int j) (integrable_const B_n) fun ω ↦ (hY_bd j ω).2
            _ = B_n := by simp
        have hsub0 := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
          (X := fun ω ↦ Y j ω - ∫ ω', Y j ω' ∂P) (a := -B_n) (b := B_n)
          ((hY_meas j).sub measurable_const).aemeasurable
          (ae_of_all _ fun ω ↦ ⟨by linarith [(hY_bd j ω).1], by linarith [(hY_bd j ω).2]⟩)
          (by rw [integral_sub (hY_int j) (integrable_const _)]; simp)
        have hparam : (‖B_n - -B_n‖₊ / 2) ^ 2 = (⟨B_n ^ 2, sq_nonneg B_n⟩ : ℝ≥0) := by
          ext; change (‖B_n - -B_n‖ / 2) ^ 2 = B_n ^ 2
          rw [Real.norm_of_nonneg (by linarith)]; ring
        have hsub1 : HasSubgaussianMGF (fun ω ↦ Y j ω - ∫ ω', Y j ω' ∂P)
            ⟨B_n ^ 2, sq_nonneg B_n⟩ P := hparam ▸ hsub0
        exact hsub1.const_mul (n : ℝ)⁻¹
      have hW_indep : iIndepFun W P := by
        have hφ : ∀ j : Fin n, Measurable (fun u : ℝ ↦
            (n : ℝ)⁻¹ * (h n * (scaledKernel K (h n) (t - u) / gExt u) ^ 2 -
              ∫ ω', Y j ω' ∂P)) := fun j ↦
          measurable_const.mul ((measurable_const.mul
            (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
              (measurable_const.sub measurable_id)).div hgExt_meas |>.pow_const 2)).sub
            measurable_const)
        exact (hX_indep.precomp Fin.val_injective).comp _ hφ
      let c_tot : ℝ≥0 := ∑ _j : Fin n, c_j
      have hsum_sub : HasSubgaussianMGF (fun ω ↦ ∑ j : Fin n, W j ω) c_tot P :=
        HasSubgaussianMGF.sum_of_iIndepFun hW_indep (fun j _ ↦ hW_sub j)
      have hZ_diff : (fun ω ↦ Z n ω - ∫ ω', Z n ω' ∂P) =
          fun ω ↦ ∑ j : Fin n, W j ω := by
        ext ω
        have hZ_eq : ∀ ω', Z n ω' = (n : ℝ)⁻¹ * ∑ j : Fin n, Y j ω' := fun _ ↦ rfl
        simp_rw [hZ_eq]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hY_int j,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [W]; ring
      have hctot_le : (c_tot : ℝ) ≤ (C_b + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        have hctot_eq : (c_tot : ℝ) = (n : ℝ)⁻¹ * B_n ^ 2 := by
          have h1 : (c_tot : ℝ) = (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * B_n ^ 2) := by
            simp only [c_tot, c_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, NNReal.coe_mul]
            rfl
          rw [h1]; field_simp [hn_pos.ne']
        have hBn_le : B_n ≤ (M₀ ^ 2 / (((1 / 2 : ℝ) * c) * g_min ^ 2)) * (n : ℝ) ^ (1 / 5 : ℝ) := by
          dsimp only [B_n]
          calc M₀ ^ 2 / (h n * g_min ^ 2)
              ≤ M₀ ^ 2 / (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) * g_min ^ 2) := by
                gcongr
            _ = (M₀ ^ 2 / (((1 / 2 : ℝ) * c) * g_min ^ 2)) *
                  ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
            _ = (M₀ ^ 2 / (((1 / 2 : ℝ) * c) * g_min ^ 2)) * (n : ℝ) ^ (1 / 5 : ℝ) := by
                rw [← Real.rpow_neg hn_pos.le, neg_neg]
        have hpow_eq : (n : ℝ)⁻¹ * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
          norm_num
        rw [hctot_eq]
        calc (n : ℝ)⁻¹ * B_n ^ 2
            ≤ (n : ℝ)⁻¹ * ((M₀ ^ 2 / (((1 / 2 : ℝ) * c) * g_min ^ 2)) *
                (n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 := by gcongr
          _ = C_b * ((n : ℝ)⁻¹ * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 2) := by dsimp only [C_b]; ring
          _ ≤ (C_b + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
              rw [hpow_eq]; nlinarith [Real.rpow_nonneg hn_pos.le (-(3 / 5 : ℝ))]
      let c_ub : ℝ≥0 := ⟨(C_b + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)), by positivity⟩
      have hcub_pos : (0 : ℝ≥0) < c_ub :=
        NNReal.coe_lt_coe.mp
          (by change (0 : ℝ) < (C_b + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)); positivity)
      have hctot_le' : c_tot ≤ c_ub :=
        NNReal.coe_le_coe.mp
          (by change (c_tot : ℝ) ≤ (C_b + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)); exact hctot_le)
      have htail := (hsum_sub.mono hctot_le').measure_abs_ge_le hcub_pos hδ.le
      have hset_eq : {ω | δ ≤ |Z n ω - ∫ ω', Z n ω' ∂P|} = {ω | δ ≤ |∑ j : Fin n, W j ω|} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [congrFun hZ_diff ω]
      rw [hset_eq]
      refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hexp_eq : -δ ^ 2 / (2 * (c_ub : ℝ)) = -α * (n : ℝ) ^ (3 / 5 : ℝ) := by
        change -δ ^ 2 / (2 * ((C_b + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)))) =
          -(δ ^ 2 / (2 * (C_b + 1))) * (n : ℝ) ^ (3 / 5 : ℝ)
        have hinv : ((n : ℝ) ^ (-(3 / 5 : ℝ)))⁻¹ = (n : ℝ) ^ (3 / 5 : ℝ) := by
          rw [← Real.rpow_neg hn_pos.le, neg_neg]
        rw [div_eq_mul_inv, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, hinv]
        field_simp
      exact hexp_eq.le
    have hsumm_meas : ∑' n : ℕ, P {ω | δ ≤ |Z n ω - ∫ ω', Z n ω' ∂P|} ≠ ⊤ := by
      have hreal : Summable (fun n : ℕ ↦ P.real {ω | δ ≤ |Z n ω - ∫ ω', Z n ω' ∂P|}) :=
        summable_of_eventually_le (fun _ ↦ measureReal_nonneg) hsumm htail_ev
      have hcast : (fun n : ℕ ↦ P {ω | δ ≤ |Z n ω - ∫ ω', Z n ω' ∂P|}) =
          fun n : ℕ ↦ ENNReal.ofReal (P.real {ω | δ ≤ |Z n ω - ∫ ω', Z n ω' ∂P|}) := by
        ext n; exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [hcast, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hreal]
      exact ENNReal.ofReal_ne_top
    have hbc := measure_limsup_atTop_eq_zero hsumm_meas
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hbc
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.mem_iInter]
    intro N
    by_contra hnot
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    exact hω (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ not_le.mp (hnot n hn)⟩)
  have hmean_Z : ∀ᶠ n : ℕ in atTop,
      ∫ ω', Z n ω' ∂P =
        h n * ∫ x in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - x) / g x) ^ 2 * g x := by
    filter_upwards [eventually_gt_atTop 0, hh_pos] with n hn0 hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    let φ : ℝ → ℝ := fun u ↦ h n * (scaledKernel K (h n) (t - u) / gExt u) ^ 2
    have hφ_meas : Measurable φ :=
      measurable_const.mul (((measurable_scaledKernel hK.continuous.measurable (h n)).comp
        (measurable_const.sub measurable_id)).div hgExt_meas |>.pow_const 2)
    have hφ_bd : ∀ u : ℝ, |φ u| ≤ M₀ ^ 2 / (h n * g_min ^ 2) := fun u ↦ by
      dsimp only [φ]
      rw [abs_mul, abs_of_pos hn, abs_pow, abs_div]
      have hK_bd : |scaledKernel K (h n) (t - u)| ≤ M₀ / h n := by
        rw [scaledKernel_apply, abs_mul, abs_inv, abs_of_pos hn, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (hM₀ _) (inv_nonneg.mpr hn.le)).trans_eq (by ring)
      have hdiv_bd : |scaledKernel K (h n) (t - u)| / |gExt u| ≤ (M₀ / h n) / g_min :=
        div_le_div₀ (by positivity) hK_bd hg_min ((le_abs_self _).trans' (hgExt_ge u))
      calc h n * (|scaledKernel K (h n) (t - u)| / |gExt u|) ^ 2
          ≤ h n * ((M₀ / h n) / g_min) ^ 2 := by gcongr
        _ = M₀ ^ 2 / (h n * g_min ^ 2) := by field_simp [hn.ne', hg_min.ne']
    have hY_int : ∀ j : Fin n, Integrable (fun ω ↦ φ (X j.val ω)) P := fun j ↦
      Integrable.of_bound (hφ_meas.comp (hX_meas j.val)).aestronglyMeasurable
        (M₀ ^ 2 / (h n * g_min ^ 2))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hφ_bd (X j.val ω))
    have hdens_meas :
        Measurable (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)) :=
      ENNReal.measurable_ofReal.comp (measurable_indicator_of_continuousOn_Icc hg_cont)
    have hmean_each : ∀ j : Fin n, ∫ ω, φ (X j.val ω) ∂P =
        h n * ∫ x in Set.Icc (0 : ℝ) 1, (scaledKernel K (h n) (t - x) / g x) ^ 2 * g x := by
      intro j
      have hφ_int : Integrable φ (P.map (X j.val)) :=
        Integrable.of_bound hφ_meas.aestronglyMeasurable (M₀ ^ 2 / (h n * g_min ^ 2))
          (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hφ_bd u)
      rw [← integral_map (hX_meas j.val).aemeasurable hφ_int.aestronglyMeasurable, hX_map j.val,
        integral_withDensity_eq_integral_toReal_smul hdens_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun u ↦ (ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)).toReal • φ u) =
          (Set.Icc (0 : ℝ) 1).indicator
            (fun u ↦ h n * ((scaledKernel K (h n) (t - u) / g u) ^ 2 * g u)) := by
        ext u
        by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hu, ENNReal.toReal_ofReal (hg_pos u hu).le, smul_eq_mul,
            φ, hgExt_eq u hu]; ring
        · simp [hu]
      rw [hrew, integral_indicator measurableSet_Icc, integral_const_mul]
    dsimp only [Z]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hY_int j]
    simp_rw [hmean_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  filter_upwards [hall_Icc, ae_all_iff.mpr h_dev_ae] with ω hIcc hdev
  have hZ_diff_zero : Tendsto (fun n : ℕ ↦ Z n ω - ∫ ω', Z n ω' ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      nlinarith
    filter_upwards [hdev k] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hn.trans hk_lt
  have hZ_lim : Tendsto (fun n : ℕ ↦ Z n ω) atTop (𝓝 L) := by
    have hsum := hZ_diff_zero.add (hmean_lim.congr' (hmean_Z.mono fun _ h ↦ h.symm))
    simpa only [zero_add, sub_add_cancel] using hsum
  refine hZ_lim.congr fun n ↦ ?_
  dsimp only [Z]
  simp_rw [hgExt_eq _ (hIcc _), ← Finset.mul_sum]
  ring

/-- Conditional bootstrap Lyapunov CLT for the leading linear term
$n^{-3/5} \sum_{i=1}^n \psi_{t, h_n}(x_i) E_i^*$ along a deterministic realization. -/
theorem tendsto_bootstrap_linear_clt {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K g : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (deriv g u) u)
    {M_g' : ℝ} (hM_g'_nn : 0 ≤ M_g') (hg_deriv_bdd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ M_g')
    {t c σ₀sq C_r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hσ₀ : 0 < σ₀sq)
    (hCr_pos : 0 < C_r)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    {x r : (n : ℕ) → Fin n → ℝ}
    (hx_Icc : ∀ n (j : Fin n), x n j ∈ Set.Icc (0 : ℝ) 1)
    (hr_sum : ∀ m : ℕ, ∑ k : Fin (m + 1), r (m + 1) k = 0)
    (hr_bd : ∀ᶠ n : ℕ in atTop, ∀ k : Fin n, |r n k| ≤ C_r * √(Real.log ((n : ℝ) + 1)))
    (hvar_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 2) atTop (𝓝 σ₀sq))
    (hpsi2_lim : Tendsto (fun n : ℕ ↦
      h n * ((n : ℝ)⁻¹ * ∑ j : Fin n, (scaledKernel K (h n) (t - x n j) / g (x n j)) ^ 2))
      atTop (𝓝 ((g t)⁻¹ * ∫ u, K u ^ 2)))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨asympVar K σ₀sq (g t) c,
        (mul_pos (div_pos hσ₀ (mul_pos hc (hg_pos t (Set.Ioo_subset_Icc_self ht))))
          hK.integral_sq_pos).le⟩) P') :
    TendstoInDistribution
      (fun (m : ℕ) (eStar : Fin (m + 1) → ℝ) ↦
        let n := m + 1
        ∑ j : Fin n,
          ((n : ℝ) ^ (-(3 / 5 : ℝ)) * (scaledKernel K (h n) (t - x n j) / g (x n j))) * eStar j)
      atTop Z
      (fun m : ℕ ↦ bootstrapSampleLaw (Fin (m + 1)) (r (m + 1)))
      P' := by
  obtain ⟨B_ψ, _, _, hB_pos, _, _, _, hψ_bd, _⟩ :=
    psi_props_of_density hK hg_cont hg_pos hg_deriv hM_g'_nn hg_deriv_bdd
  have hgt_pos : 0 < g t := hg_pos t (Set.Ioo_subset_Icc_self ht)
  let v : ℝ := asympVar K σ₀sq (g t) c
  have hv_pos : 0 < v := mul_pos (div_pos hσ₀ (mul_pos hc hgt_pos)) hK.integral_sq_pos
  let PBoot : (m : ℕ) → Measure (Fin (m + 1) → ℝ) := fun m ↦
    bootstrapSampleLaw (Fin (m + 1)) (r (m + 1))
  have : ∀ m : ℕ, IsProbabilityMeasure (PBoot m) := fun m ↦
    isProbabilityMeasure_bootstrapSampleLaw (Fin (m + 1)) (r (m + 1))
  let a : (n : ℕ) → Fin n → ℝ := fun n j ↦
    (n : ℝ) ^ (-(3 / 5 : ℝ)) * (scaledKernel K (h n) (t - x n j) / g (x n j))
  let X_arr : (m : ℕ) → ℕ → (Fin (m + 1) → ℝ) → ℝ := fun m j eStar ↦
    if hj : j < m + 1 then a (m + 1) ⟨j, hj⟩ * eStar ⟨j, hj⟩ else 0
  have hX_meas : ∀ m : ℕ, ∀ j < m + 1, AEStronglyMeasurable (X_arr m j) (PBoot m) :=
    fun m j hj ↦ by
      have heq : X_arr m j = fun eStar : Fin (m + 1) → ℝ ↦
          a (m + 1) ⟨j, hj⟩ * eStar ⟨j, hj⟩ := funext fun eStar ↦ dite_eq_left hj
      rw [heq]
      exact (measurable_const.mul (measurable_pi_apply _)).aestronglyMeasurable
  have hX_int4 : ∀ m : ℕ, ∀ j < m + 1,
      Integrable (fun eStar ↦ |X_arr m j eStar| ^ (2 + (2 : ℝ))) (PBoot m) := fun m j hj ↦ by
    have heq : (fun eStar : Fin (m + 1) → ℝ ↦ |X_arr m j eStar| ^ (2 + (2 : ℝ))) =
        fun eStar ↦ (a (m + 1) ⟨j, hj⟩ * eStar ⟨j, hj⟩) ^ 4 := by
      ext eStar
      rw [show X_arr m j eStar = a (m + 1) ⟨j, hj⟩ * eStar ⟨j, hj⟩ from dite_eq_left hj,
        show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [heq]
    exact integrable_bootstrapSampleLaw_fin (r (m + 1))
      ((measurable_const.mul (measurable_pi_apply _)).pow_const 4)
  have hX_indep : ∀ m : ℕ, iIndepFun ((Finset.range (m + 1)).restrict (X_arr m)) (PBoot m) := by
    intro m
    let μ0 : Measure ℝ :=
      (TauCeti.Probability.empiricalMeasureOfFintype (r (m + 1)) : Measure ℝ)
    have : IsProbabilityMeasure μ0 := inferInstance
    have hpi : iIndepFun
        (fun (i : Fin (m + 1)) (eStar : Fin (m + 1) → ℝ) ↦ a (m + 1) i * eStar i)
        (Measure.pi fun _ : Fin (m + 1) ↦ μ0) :=
      iIndepFun_pi (fun i ↦ (measurable_const.mul measurable_id).aemeasurable)
    have hpi_boot : PBoot m = Measure.pi fun _ : Fin (m + 1) ↦ μ0 :=
      bootstrapSampleLaw_eq_pi (Fin (m + 1)) (r (m + 1))
    rw [hpi_boot]
    let emb : Finset.range (m + 1) → Fin (m + 1) :=
      fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦
      Subtype.ext (Fin.ext_iff.mp h)
    refine (hpi.precomp hemb_inj).congr' fun j ↦ ?_
    have hj : j.val < m + 1 := Finset.mem_range.mp j.property
    exact ae_of_all _ fun _ ↦ ae_of_all _ fun eStar ↦ by
      dsimp only [Finset.restrict, X_arr, emb]; rw [dite_eq_left hj]
  have hX_mean : ∀ m : ℕ, ∀ j < m + 1, ∫ eStar, X_arr m j eStar ∂PBoot m = 0 := fun m j hj ↦ by
    have heq : X_arr m j = fun eStar : Fin (m + 1) → ℝ ↦
        a (m + 1) ⟨j, hj⟩ * eStar ⟨j, hj⟩ := funext fun eStar ↦ dite_eq_left hj
    rw [heq, integral_const_mul]
    have h1 := bootstrapSampleLaw_integral_pow (r (m + 1)) ⟨j, hj⟩ 1
    simp only [pow_one] at h1
    rw [h1, hr_sum m, mul_zero, mul_zero]
  have hX_var : Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), ∫ eStar, X_arr m j eStar ^ 2 ∂PBoot m)
      atTop (𝓝 ((⟨v, hv_pos.le⟩ : ℝ≥0) : ℝ)) := by
    have hvar_m := hvar_lim.comp (tendsto_add_atTop_nat 1)
    have hpsi_m := hpsi2_lim.comp (tendsto_add_atTop_nat 1)
    have hh_m := hh_asymp.comp (tendsto_add_atTop_nat 1)
    have hinv_m : Tendsto (fun m : ℕ ↦
        (h (m + 1) / (c * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 5 : ℝ))))⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, inv_one] using hh_m.inv₀ one_ne_zero
    have hprod := ((hvar_m.mul hinv_m).mul_const c⁻¹).mul hpsi_m
    have hlim_eq : σ₀sq * 1 * c⁻¹ * ((g t)⁻¹ * ∫ u, K u ^ 2) = v := by
      dsimp only [v]; rw [asympVar_def]; ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hh_pos] with m hhm
    let n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsum_eq : ∑ j ∈ Finset.range n, ∫ eStar, X_arr m j eStar ^ 2 ∂PBoot m =
        ∑ j : Fin n, ∫ eStar, (a n j * eStar j) ^ 2 ∂PBoot m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        congr 1; ext eStar; rw [show X_arr m j.val eStar = a n j * eStar j from dite_eq_left j.isLt]
    have hint_each : ∀ j : Fin n, ∫ eStar, (a n j * eStar j) ^ 2 ∂PBoot m =
        a n j ^ 2 * ((n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 2) := fun j ↦ by
      simp_rw [mul_pow]
      rw [integral_const_mul, bootstrapSampleLaw_integral_pow (r n) j 2]
    have ha2 : ∀ j : Fin n,
        a n j ^ 2 = (n : ℝ) ^ (-(6 / 5 : ℝ)) * (scaledKernel K (h n) (t - x n j) / g (x n j)) ^ 2 :=
      fun j ↦ by
        dsimp only [a]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 5 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
    have hh_ne : h n ≠ 0 := hhm.ne'
    have hpow_rel : (n : ℝ) ^ (-(6 / 5 : ℝ)) =
        (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ))))⁻¹ * c⁻¹ * (h n * (n : ℝ)⁻¹) := by
      have h1 : (n : ℝ) ^ (-(6 / 5 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      rw [h1]
      field_simp [hh_ne, hc.ne']
    dsimp only [Function.comp_apply]
    change ((n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 2) *
        (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ))))⁻¹ * c⁻¹ *
        (h n * ((n : ℝ)⁻¹ * ∑ j : Fin n, (scaledKernel K (h n) (t - x n j) / g (x n j)) ^ 2)) =
      ∑ j ∈ Finset.range n, ∫ eStar, X_arr m j eStar ^ 2 ∂PBoot m
    rw [hsum_eq]
    simp_rw [hint_each, ha2, ← Finset.sum_mul, ← Finset.mul_sum, hpow_rel]
    ring
  have hX_lyap : Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1),
        ∫ eStar, |X_arr m j eStar| ^ (2 + (2 : ℝ)) ∂PBoot m)
      atTop (𝓝 0) := by
    let C_lyap : ℝ := (2 * B_ψ / c) ^ 4 * C_r ^ 4
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(3 / 5 : ℝ)) (b := (2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_lyap
    rw [mul_zero] at hrate
    have hrate_m := (hrate.comp (tendsto_add_atTop_nat 1)).const_mul 4
    rw [mul_zero] at hrate_m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate_m ?_ ?_
    · exact Eventually.of_forall fun m ↦
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    · filter_upwards [(tendsto_add_atTop_nat 1).eventually hh_pos,
        (tendsto_add_atTop_nat 1).eventually hh_bounds,
        (tendsto_add_atTop_nat 1).eventually hr_bd,
        eventually_ge_atTop (2 : ℕ)] with m hhm hhbm hrbm hm2
      let n : ℕ := m + 1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hsum_eq : ∑ j ∈ Finset.range n,
          ∫ eStar, |X_arr m j eStar| ^ (2 + (2 : ℝ)) ∂PBoot m =
          ∑ j : Fin n, a n j ^ 4 * ((n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 4) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hrew : (fun eStar : Fin n → ℝ ↦ |X_arr m j.val eStar| ^ (2 + (2 : ℝ))) =
            fun eStar ↦ a n j ^ 4 * eStar j ^ 4 := by
          ext eStar
          rw [show X_arr m j.val eStar = a n j * eStar j from dite_eq_left j.isLt,
            show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, mul_pow]
        rw [hrew, integral_const_mul, bootstrapSampleLaw_integral_pow (r n) j 4]
      have ha4_le : ∀ j : Fin n, a n j ^ 4 ≤ (2 * B_ψ / c) ^ 4 * (n : ℝ) ^ (-(8 / 5 : ℝ)) := by
        intro j
        have hψj : |scaledKernel K (h n) (t - x n j) / g (x n j)| ≤
            (2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
          refine (hψ_bd t (h n) (x n j) hhm (hx_Icc n j)).trans ?_
          rw [div_eq_mul_inv]
          calc B_ψ * (h n)⁻¹ ≤ B_ψ * (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹) := by
                gcongr; exact hhbm.1
            _ = (2 * B_ψ / c) * ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
            _ = (2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
                rw [← Real.rpow_neg hn_pos.le, neg_neg]
        have habs : |a n j| ≤
            (n : ℝ) ^ (-(3 / 5 : ℝ)) * ((2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
          dsimp only [a]; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
          exact mul_le_mul_of_nonneg_left hψj (Real.rpow_nonneg hn_pos.le _)
        have h4eq : a n j ^ 4 = |a n j| ^ 4 := by
          calc a n j ^ 4 = (a n j ^ 2) ^ 2 := by ring
            _ = (|a n j| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |a n j| ^ 4 := by ring
        rw [h4eq]
        calc |a n j| ^ 4
            ≤ ((n : ℝ) ^ (-(3 / 5 : ℝ)) * ((2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ))) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 4
          _ = (2 * B_ψ / c) ^ 4 *
                (((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ 4 * ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 4) := by
              ring
          _ = (2 * B_ψ / c) ^ 4 * (n : ℝ) ^ (-(8 / 5 : ℝ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 5 : ℝ))) 4, ← Real.rpow_mul hn_pos.le,
                ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 4, ← Real.rpow_mul hn_pos.le,
                ← Real.rpow_add hn_pos]
              congr 1; congr 1; norm_num
      have hr4_le : (n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 4 ≤
          C_r ^ 4 * (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ) := by
        have hpt : ∀ k : Fin n,
            r n k ^ 4 ≤ C_r ^ 4 * (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ) := fun k ↦ by
          have h4eq : r n k ^ 4 = |r n k| ^ 4 := by
            calc r n k ^ 4 = (r n k ^ 2) ^ 2 := by ring
              _ = (|r n k| ^ 2) ^ 2 := by rw [sq_abs]
              _ = |r n k| ^ 4 := by ring
          rw [h4eq]
          calc |r n k| ^ 4 ≤ (C_r * √(Real.log ((n : ℝ) + 1))) ^ 4 :=
                pow_le_pow_left₀ (abs_nonneg _) (hrbm k) 4
            _ = C_r ^ 4 * (√(Real.log ((n : ℝ) + 1)) ^ 2) ^ 2 := by ring
            _ = C_r ^ 4 * (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ) := by
                rw [Real.sq_sqrt hlog1_nn, ← Real.rpow_natCast (Real.log _)]; norm_num
        calc (n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 4
            ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, (C_r ^ 4 * (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k)
                (inv_nonneg.mpr hn_pos.le)
          _ = C_r ^ 4 * (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
      rw [hsum_eq]
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by
        dsimp only [n]; exact_mod_cast (by omega : 3 ≤ m + 1)
      have hlog_le_2 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
        have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
        calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
              Real.log_le_log (by linarith) hsq
          _ = (2 : ℕ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) 2
          _ = 2 * Real.log (n : ℝ) := by norm_num
      have hlogsq_le : (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ (2 : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        calc Real.log ((n : ℝ) + 1) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlog1_nn hlog_le_2 2
          _ = 4 * Real.log (n : ℝ) ^ 2 := by ring
      have hpow_n : (n : ℝ) * (n : ℝ) ^ (-(8 / 5 : ℝ)) = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        calc (n : ℝ) * (n : ℝ) ^ (-(8 / 5 : ℝ)) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(8 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
      calc ∑ j : Fin n, a n j ^ 4 * ((n : ℝ)⁻¹ * ∑ k : Fin n, r n k ^ 4)
          ≤ ∑ _j : Fin n, (((2 * B_ψ / c) ^ 4 * (n : ℝ) ^ (-(8 / 5 : ℝ))) *
              (C_r ^ 4 * (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul (ha4_le j) hr4_le
              (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ by positivity))
              (by positivity)
        _ = C_lyap * ((n : ℝ) * (n : ℝ) ^ (-(8 / 5 : ℝ))) *
              (Real.log ((n : ℝ) + 1)) ^ (2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [C_lyap]; ring
        _ ≤ C_lyap * ((n : ℝ) ^ (-(3 / 5 : ℝ)) * (4 * (Real.log (n : ℝ)) ^ (2 : ℝ))) := by
            rw [hpow_n, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlogsq_le (Real.rpow_nonneg hn_pos.le _))
              (by dsimp only [C_lyap]; positivity)
        _ = 4 * (C_lyap * ((n : ℝ) ^ (-(3 / 5 : ℝ)) * (Real.log (n : ℝ)) ^ (2 : ℝ))) := by ring
  have hclt := tendstoInDistribution_sum_of_lyapunov zero_lt_two hX_meas hX_int4 hX_lyap
    hX_indep hX_mean hX_var hZ
  exact ⟨fun m ↦ (Finset.measurable_sum Finset.univ fun (j : Fin (m + 1)) _ ↦
      measurable_const.mul (measurable_pi_apply j)).aemeasurable,
    hZ.aemeasurable,
    hclt.tendsto.congr fun m ↦ Subtype.ext (Measure.map_congr (ae_of_all _ fun eStar ↦ by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.isLt))⟩

/-- Convergence of the conditional bootstrap smoothing bias
$n^{2/5} (\int_0^1 K_{h_n}(t - u) \tilde{f}_{n, h_{0,n}}(u)\,\mathrm{d}u -
\tilde{f}_{n, h_{0,n}}(t)) \to \beta$ along any realization where
$\tilde{f}_{n, h_{0,n}}''(t - h_n u) \to f_0''(t)$ uniformly for $|u| \le 1$. -/
theorem tendsto_bootstrap_bias_term {K f₀'' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {t c : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c)
    {h h₀ : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n) (hh₀_zero : Tendsto h₀ atTop (𝓝 0))
    (hh_asymp : Tendsto (fun n : ℕ ↦ h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (𝓝 1))
    {x y : (n : ℕ) → Fin n → ℝ}
    (hderiv2 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ u, |u| ≤ 1 →
      |slseDeriv2 K (h₀ n) (x n) (y n) (t - h n * u) - f₀'' t| ≤ δ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((∫ u in Set.Icc (0 : ℝ) 1,
            scaledKernel K (h n) (t - u) * slse K (h₀ n) (h₀ n) (x n) (y n) u) -
          slse K (h₀ n) (h₀ n) (x n) (y n) t))
      atTop (𝓝 (asympBias K (f₀'' t) c)) := by
  have hmargin : 0 < min t (1 - t) / 2 := by
    have : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    positivity
  have hsmall_ev : ∀ᶠ n : ℕ in atTop,
      h n < min t (1 - t) / 2 ∧ h₀ n < min t (1 - t) / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hh_zero _ hmargin,
      Metric.tendsto_nhds.mp hh₀_zero _ hmargin, hh_pos, hh₀_pos] with n hn hn0 hpos h0pos
    exact ⟨by simpa [Real.dist_eq, abs_of_pos hpos] using hn,
      by simpa [Real.dist_eq, abs_of_pos h0pos] using hn0⟩
  have h_in_int : ∀ᶠ n : ℕ in atTop, ∀ z, |z - t| ≤ h n → z ∈ Set.Icc (h₀ n) (1 - h₀ n) := by
    filter_upwards [hsmall_ev] with n ⟨hn, hn0⟩ z hz
    have hz_b := abs_le.mp hz
    have h1 := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have h3 := lt_of_lt_of_le hn0 (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h4 := lt_of_lt_of_le hn0 (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    exact ⟨by linarith, by linarith⟩
  have hf_deriv : ∀ᶠ n : ℕ in atTop, ∀ z, |z - t| ≤ h n →
      HasDerivAt (slse K (h₀ n) (h₀ n) (x n) (y n)) (slseDeriv K (h₀ n) (x n) (y n) z) z := by
    filter_upwards [hh₀_pos, hsmall_ev] with n hh₀n ⟨hn, hn0⟩
    intro z hz
    have h1 := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have h3 := lt_of_lt_of_le hn0 (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h4 := lt_of_lt_of_le hn0 (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have hz_ioo : z ∈ Set.Ioo (h₀ n) (1 - h₀ n) := by
      have hzb := abs_le.mp hz
      exact ⟨by linarith, by linarith⟩
    refine (hasDerivAt_slseInterior hK hh₀n (x n) (y n) z).congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hz_ioo] with w hw
    exact slse_eq_slseInterior_of_mem_Icc K (x n) (y n) (Set.Ioo_subset_Icc_self hw)
  have hf'_deriv : ∀ᶠ n : ℕ in atTop, ∀ z, |z - t| ≤ h n →
      HasDerivAt (slseDeriv K (h₀ n) (x n) (y n)) (slseDeriv2 K (h₀ n) (x n) (y n) z) z := by
    filter_upwards [hh₀_pos] with n hh₀n z _
    exact hasDerivAt_slseDeriv hK hh₀n (x n) (y n) z
  have hseq := tendsto_inv_sq_mul_conv_sub_seq hK hh_pos hf_deriv hf'_deriv hderiv2
  have hfac : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / 5 : ℝ) * (h n) ^ 2) atTop (𝓝 (c ^ 2)) := by
    have hsq := (hh_asymp.pow 2).const_mul (c ^ 2)
    rw [one_pow, mul_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hpow : (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2 = 1 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos]
      norm_num
    calc c ^ 2 * (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) ^ 2
        = ((n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 2) *
            (c ^ 2 * (h n / (c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) ^ 2) := by rw [hpow, one_mul]
      _ = (n : ℝ) ^ (2 / 5 : ℝ) * (h n) ^ 2 := by field_simp [hc.ne']
  have hprod := hfac.mul hseq
  have hlim_eq : c ^ 2 * ((1 / 2 : ℝ) * f₀'' t * ∫ u, u ^ 2 * K u) = asympBias K (f₀'' t) c := by
    rw [asympBias_def]; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hh_pos, hsmall_ev] with n hhn ⟨hn_sm, _⟩
  have h1 := lt_of_lt_of_le hn_sm (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 := lt_of_lt_of_le hn_sm (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hint_eq : (∫ u in Set.Icc (0 : ℝ) 1,
      scaledKernel K (h n) (t - u) * slse K (h₀ n) (h₀ n) (x n) (y n) u) =
      ∫ u, scaledKernel K (h n) (t - u) * slse K (h₀ n) (h₀ n) (x n) (y n) u := by
    have hind : (Set.Icc (0 : ℝ) 1).indicator
        (fun u ↦ scaledKernel K (h n) (t - u) * slse K (h₀ n) (h₀ n) (x n) (y n) u) =
        fun u ↦ scaledKernel K (h n) (t - u) * slse K (h₀ n) (h₀ n) (x n) (y n) u := by
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu,
          scaledKernel_eq_zero_of_not_mem_window hK hhn fun hw ↦ hu ⟨by linarith [hw.1],
            by linarith [hw.2]⟩,
          zero_mul]
    rw [← integral_indicator measurableSet_Icc, hind]
  rw [hint_eq]
  field_simp [hhn.ne']

/-- Deterministic $o(n^{-2/5})$ rate bound for the three conditional bootstrap remainder terms. -/
theorem tendsto_bootstrap_rem_ub_zero
    {B_ψ L_ψ_coef g_min g_max L_f0 m_slope0 C_r c : ℝ}
    (hB_pos : 0 < B_ψ) (hL_nn : 0 ≤ L_ψ_coef) (hg_min : 0 < g_min) (hg_max : 0 < g_max)
    (hLf0 : 0 ≤ L_f0) (hm_slope0 : 0 < m_slope0) (hCr_pos : 0 < C_r) (hc : 0 < c)
    {h : ℕ → ℝ} (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ h n ∧
      h n ≤ 2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) :
    Tendsto (fun n : ℕ ↦
      let L_iso : ℕ := Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
      let δ_iso : ℝ :=
        √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
      let η_boot : ℝ :=
        (2 * L_f0) * ((((L_iso + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
          δ_iso
      let K_blk : ℕ := Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
      let M_max : ℕ := Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
      let M_blk : ℝ :=
        √(6 * (M_max : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
      let L_ψ : ℝ := L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
      let M_f_win : ℝ := 2 * (2 * L_f0) * h n + η_boot
      let B_ψ_win : ℝ := B_ψ / h n
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((n : ℝ)⁻¹ * L_ψ * (2 * (4 * h n) + 3 * (K_blk : ℝ) * (η_boot / (m_slope0 / 2))) *
            M_blk +
          2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
            (6 * B_ψ_win * M_f_win + M_f_win * L_ψ * (4 * h n))) +
          (5 * g_max * h n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
            ((L_ψ / (m_slope0 / 2)) * η_boot ^ 2)))
      atTop (𝓝 0) := by
  let L_iso : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
  let δ_iso : ℕ → ℝ := fun n ↦
    √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * √(Real.log (n : ℝ))
  let η_boot : ℕ → ℝ := fun n ↦
    (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min) +
      δ_iso n
  let K_blk : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (2 / 15 : ℝ))
  let M_max : ℕ → ℕ := fun n ↦ Nat.ceil (4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ))
  let M_blk : ℕ → ℝ := fun n ↦
    √(6 * (M_max n : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
  let L_ψ : ℕ → ℝ := fun n ↦ L_ψ_coef / (h n) ^ 2 + L_ψ_coef / h n
  let M_f_win : ℕ → ℝ := fun n ↦ 2 * (2 * L_f0) * h n + η_boot n
  let B_ψ_win : ℕ → ℝ := fun n ↦ B_ψ / h n
  have hlog_sub_le : ∀ᶠ n : ℕ in atTop,
      √(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog1_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    calc √(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ))
        ≤ √(Real.log ((n : ℝ) + 1)) * √(Real.log ((n : ℝ) + 1)) := by gcongr
      _ = Real.log ((n : ℝ) + 1) := Real.mul_self_sqrt hlog1_nn
  have hlog1_le_2log : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < n := by linarith
    have h1 : (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by linarith) h1
      _ = (2 : ℕ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) 2
      _ = 2 * Real.log (n : ℝ) := by norm_num
  have hδ_ub : ∃ C_δ > 0, ∀ᶠ n : ℕ in atTop,
      δ_iso n ≤ C_δ * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by
    refine ⟨2 * √6 * C_r, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ), hlog_sub_le, hlog1_le_2log] with n hn2 hls hl2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp only [δ_iso]
    calc √6 * (C_r * √(Real.log ((n : ℝ) + 1))) * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            √(Real.log (n : ℝ))
        = √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) *
            (√(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ))) := by ring
      _ ≤ √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hls.trans hl2) (by positivity)
      _ = 2 * √6 * C_r * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
  obtain ⟨C_δ, hCδ_pos, hδ_le⟩ := hδ_ub
  have hη_ub : ∃ C_η > 0, ∀ᶠ n : ℕ in atTop,
      η_boot n ≤ C_η * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by
    refine ⟨(2 * L_f0) * (5 / g_min) + C_δ, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (3 : ℕ), hδ_le] with n hn3 hδn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      exact (Real.le_log_iff_exp_le hn_pos).mpr
        (le_trans (le_of_lt Real.exp_one_lt_d9)
          ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3_le))
    have hL_le : (((L_iso n + 1 : ℕ) : ℝ)) / (n : ℝ) ≤ 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have hceil : (L_iso n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have hpow : (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      push_cast
      calc ((L_iso n : ℝ) + 1) / (n : ℝ)
          ≤ (3 * (n : ℝ) ^ (2 / 3 : ℝ)) / (n : ℝ) := by
            gcongr; linarith
        _ = 3 * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ)) := by ring
        _ = 3 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hpow]
    have hks_le : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hfirst_le :
        (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) /
          g_min) ≤
        (2 * L_f0) * (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by
      have hinner :
          (((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min ≤
            (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc (((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) * g_min⁻¹
            ≤ (5 * (n : ℝ) ^ (-(1 / 3 : ℝ))) * g_min⁻¹ := by gcongr; linarith
          _ = 5 * g_min⁻¹ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
      calc (2 * L_f0) *
              ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) / g_min)
          ≤ (2 * L_f0) * ((5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by gcongr
        _ ≤ (2 * L_f0) * ((5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * Real.log (n : ℝ) :=
            le_mul_of_one_le_right (by positivity) hlog_ge1
        _ = (2 * L_f0) * (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by ring
    dsimp only [η_boot]
    calc (2 * L_f0) * ((((L_iso n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) /
            g_min) + δ_iso n
        ≤ (2 * L_f0) * (5 / g_min) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) +
            C_δ * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := add_le_add hfirst_le hδn
      _ = ((2 * L_f0) * (5 / g_min) + C_δ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ) := by
          ring
  obtain ⟨C_η, hCη_pos, hη_le⟩ := hη_ub
  let C_L : ℝ := 4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c
  have hL_ub : ∀ᶠ n : ℕ in atTop, L_ψ n ≤ C_L * (n : ℝ) ^ (2 / 5 : ℝ) := by
    filter_upwards [hh_pos, hh_bounds, eventually_ge_atTop (1 : ℕ)] with n hn hhb h1n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
    have hinv_h : (h n)⁻¹ ≤ (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
      calc (h n)⁻¹ ≤ ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ :=
            inv_anti₀ (by positivity) hhb.1
        _ = (2 / c) * ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
        _ = (2 / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_neg hn_pos.le, neg_neg]
    have hsq_inv : ((h n) ^ 2)⁻¹ ≤ (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
      calc ((h n) ^ 2)⁻¹ = (h n)⁻¹ ^ 2 := (inv_pow _ 2).symm
        _ ≤ ((2 / c) * (n : ℝ) ^ (1 / 5 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hn.le) hinv_h 2
        _ = (4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 5 : ℝ)) 2,
              ← Real.rpow_mul hn_pos.le]
            congr 1
            · ring
            · congr 1; norm_num
    have h12 : (n : ℝ) ^ (1 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    dsimp only [L_ψ, C_L]; rw [div_eq_mul_inv, div_eq_mul_inv]
    calc L_ψ_coef * ((h n) ^ 2)⁻¹ + L_ψ_coef * (h n)⁻¹
        ≤ L_ψ_coef * ((4 / c ^ 2) * (n : ℝ) ^ (2 / 5 : ℝ)) +
            L_ψ_coef * ((2 / c) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
          gcongr; exact hinv_h.trans (by gcongr)
      _ = (4 * L_ψ_coef / c ^ 2 + 2 * L_ψ_coef / c) * (n : ℝ) ^ (2 / 5 : ℝ) := by ring
  let C_Mblk : ℝ := √(6 * (4 * (2 * c * g_max + 1) + 1)) * (2 * C_r)
  have hMblk_ub : ∀ᶠ n : ℕ in atTop,
      M_blk n ≤ C_Mblk * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hlog_sub_le, hlog1_le_2log] with n hn2 hls hl2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hMmax_le : (M_max n : ℝ) ≤ (4 * (2 * c * g_max + 1) + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hceil : (M_max n : ℝ) ≤ 4 * (2 * c * g_max + 1) * (n : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      linarith
    have hsqrt_M : √(6 * (M_max n : ℝ)) ≤
        √(6 * (4 * (2 * c * g_max + 1) + 1)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc √(6 * (M_max n : ℝ))
          ≤ √(6 * ((4 * (2 * c * g_max + 1) + 1) * (n : ℝ) ^ (2 / 3 : ℝ))) :=
            Real.sqrt_le_sqrt (by gcongr)
        _ = √(6 * (4 * (2 * c * g_max + 1) + 1)) * √((n : ℝ) ^ (2 / 3 : ℝ)) := by
            rw [← mul_assoc, Real.sqrt_mul (by positivity)]
        _ = √(6 * (4 * (2 * c * g_max + 1) + 1)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    dsimp only [M_blk, C_Mblk]
    calc √(6 * (M_max n : ℝ)) * (C_r * √(Real.log ((n : ℝ) + 1))) * √(Real.log (n : ℝ))
        = √(6 * (M_max n : ℝ)) * C_r *
            (√(Real.log ((n : ℝ) + 1)) * √(Real.log (n : ℝ))) := by ring
      _ ≤ (√(6 * (4 * (2 * c * g_max + 1) + 1)) * (n : ℝ) ^ (1 / 3 : ℝ)) * C_r *
            (2 * Real.log (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_M hCr_pos.le) (hls.trans hl2)
            (by positivity) (by positivity)
      _ = √(6 * (4 * (2 * c * g_max + 1) + 1)) * (2 * C_r) *
            (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) := by ring
  let C_T1 : ℝ := C_L * (16 * c + 6 * C_η / (m_slope0 / 2)) * C_Mblk
  have hT1_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) *
        ((n : ℝ)⁻¹ * L_ψ n * (2 * (4 * h n) + 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2))) *
          M_blk n)) atTop (𝓝 0) := by
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 15 : ℝ)) (b := (2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_T1
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h1n
        linarith)
      dsimp only [L_ψ, η_boot, δ_iso, M_blk]; positivity
    · filter_upwards [hh_pos, hh_bounds, hL_ub, hη_le, hMblk_ub,
        eventually_ge_atTop (3 : ℕ)] with n hn hhb hLn hηn hMn hn3
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        exact (Real.le_log_iff_exp_le hn_pos).mpr
          (le_trans (le_of_lt Real.exp_one_lt_d9)
            ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3_le))
      have hK_le : (K_blk n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 15 : ℝ) := by
        have hceil : (K_blk n : ℝ) ≤ (n : ℝ) ^ (2 / 15 : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 15 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
        linarith
      have hmid_le :
          2 * (4 * h n) + 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2)) ≤
            (16 * c + 6 * C_η / (m_slope0 / 2)) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
        have h1 : 8 * h n ≤ 16 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
          calc 8 * h n ≤ 8 * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ))) := by gcongr; exact hhb.2
            _ ≤ 16 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
                have := le_mul_of_one_le_right
                  (show 0 ≤ 16 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) by positivity) hlog_ge1
                linarith
        have h2 : 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2)) ≤
            (6 * C_η / (m_slope0 / 2)) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
          have hpow : (n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) =
              (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2))
              ≤ 3 * (2 * (n : ℝ) ^ (2 / 15 : ℝ)) *
                  ((C_η * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ)) / (m_slope0 / 2)) := by
                gcongr
            _ = (6 * C_η / (m_slope0 / 2)) *
                  ((n : ℝ) ^ (2 / 15 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) * Real.log (n : ℝ) := by
                ring
            _ = (6 * C_η / (m_slope0 / 2)) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
                rw [hpow]
        linarith
      have hpow_all :
          (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) =
          (n : ℝ) ^ (-(1 / 15 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (n : ℝ) ^ (2 / 5 : ℝ) *
            ((n : ℝ)⁻¹ * L_ψ n *
              (2 * (4 * h n) + 3 * (K_blk n : ℝ) * (η_boot n / (m_slope0 / 2))) * M_blk n)
          ≤ (n : ℝ) ^ (2 / 5 : ℝ) *
              ((n : ℝ)⁻¹ * (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) *
                ((16 * c + 6 * C_η / (m_slope0 / 2)) * (n : ℝ) ^ (-(1 / 5 : ℝ)) *
                  Real.log (n : ℝ)) *
                (C_Mblk * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ))) := by gcongr
        _ = C_T1 * ((n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (2 / 5 : ℝ) *
              (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ))) *
              (Real.log (n : ℝ)) ^ (2 : ℝ) := by
            dsimp only [C_T1]; norm_cast; ring
        _ = C_T1 * ((n : ℝ) ^ (-(1 / 15 : ℝ)) * (Real.log (n : ℝ)) ^ (2 : ℝ)) := by
            rw [hpow_all]; ring
  let C_Mf : ℝ := 8 * L_f0 * c + C_η
  let C_T2 : ℝ := 2 * C_Mf * (12 * B_ψ / c + 8 * c * C_L)
  have hT2_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
        (6 * B_ψ_win n * M_f_win n + M_f_win n * L_ψ n * (4 * h n))))) atTop (𝓝 0) := by
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 20 : ℝ)) (b := (1 : ℝ))
      (by norm_num) zero_le_one).const_mul C_T2
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h1n
        linarith)
      dsimp only [B_ψ_win, M_f_win, L_ψ, η_boot, δ_iso]; positivity
    · filter_upwards [hh_pos, hh_bounds, hL_ub, hη_le, eventually_ge_atTop (3 : ℕ)] with
        n hn hhb hLn hηn hn3
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
        exact (Real.le_log_iff_exp_le hn_pos).mpr
          (le_trans (le_of_lt Real.exp_one_lt_d9)
            ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans h3_le))
      have hMf_le : M_f_win n ≤ C_Mf * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
        have h13_15 : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have h1 : 4 * L_f0 * h n ≤
            8 * L_f0 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by
          calc 4 * L_f0 * h n ≤ 8 * L_f0 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
                nlinarith [hhb.2]
            _ ≤ 8 * L_f0 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) :=
                le_mul_of_one_le_right (by positivity) hlog_ge1
        dsimp only [M_f_win, C_Mf]
        calc 2 * (2 * L_f0) * h n + η_boot n
            = 4 * L_f0 * h n + η_boot n := by ring
          _ ≤ 8 * L_f0 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) +
                C_η * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) :=
              add_le_add h1 (hηn.trans (by gcongr))
          _ = (8 * L_f0 * c + C_η) * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ) := by ring
      have hB_le : B_ψ_win n ≤ (2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        dsimp only [B_ψ_win]; rw [div_eq_mul_inv]
        calc B_ψ * (h n)⁻¹
            ≤ B_ψ * (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹) := by
              gcongr; exact hhb.1
          _ = (2 * B_ψ / c) * ((n : ℝ) ^ (-(1 / 5 : ℝ)))⁻¹ := by ring
          _ = (2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_neg hn_pos.le, neg_neg]
      have hbr_le : 6 * B_ψ_win n * M_f_win n + M_f_win n * L_ψ n * (4 * h n) ≤
          C_Mf * (12 * B_ψ / c + 8 * c * C_L) * Real.log (n : ℝ) := by
        have hp1 : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) = 1 := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hp2 : (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(1 / 5 : ℝ)) = 1 := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
        calc 6 * B_ψ_win n * M_f_win n + M_f_win n * L_ψ n * (4 * h n)
            ≤ 6 * ((2 * B_ψ / c) * (n : ℝ) ^ (1 / 5 : ℝ)) *
                (C_Mf * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ)) +
              (C_Mf * (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log (n : ℝ)) *
                (C_L * (n : ℝ) ^ (2 / 5 : ℝ)) *
                (4 * (2 * c * (n : ℝ) ^ (-(1 / 5 : ℝ)))) := by gcongr; exact hhb.2
          _ = C_Mf * (12 * B_ψ / c) *
                ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))) * Real.log (n : ℝ) +
              C_Mf * (8 * c * C_L) *
                ((n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ))) *
                Real.log (n : ℝ) := by ring
          _ = C_Mf * (12 * B_ψ / c + 8 * c * C_L) * Real.log (n : ℝ) := by
              rw [hp1, hp2]; ring
      have hpow_25 : (n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(9 / 20 : ℝ)) =
          (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
            (6 * B_ψ_win n * M_f_win n + M_f_win n * L_ψ n * (4 * h n))))
          ≤ (n : ℝ) ^ (2 / 5 : ℝ) * (2 * ((n : ℝ) ^ (-(9 / 20 : ℝ)) *
              (C_Mf * (12 * B_ψ / c + 8 * c * C_L) * Real.log (n : ℝ)))) := by gcongr
        _ = C_T2 * (((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
              (Real.log (n : ℝ)) ^ (1 : ℝ)) := by dsimp only [C_T2]; rw [Real.rpow_one]; ring
        _ = C_T2 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) * (Real.log (n : ℝ)) ^ (1 : ℝ)) := by
            rw [hpow_25]
  let C_T3 : ℝ := (10 * g_max * c + 2) * (C_L / (m_slope0 / 2)) * C_η ^ 2
  have hT3_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (2 / 5 : ℝ) * ((5 * g_max * h n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
        ((L_ψ n / (m_slope0 / 2)) * η_boot n ^ 2))) atTop (𝓝 0) := by
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 15 : ℝ)) (b := (2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_T3
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h1n
        linarith)
      dsimp only [L_ψ, η_boot, δ_iso]; positivity
    · filter_upwards [hh_pos, hh_bounds, hL_ub, hη_le, eventually_ge_atTop (1 : ℕ)] with
        n hn hhb hLn hηn h1n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1n
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hF_le : 5 * g_max * h n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤
          (10 * g_max * c + 2) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have h920_15 : (n : ℝ) ^ (-(9 / 20 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        nlinarith [hhb.2]
      have hη_sq : η_boot n ^ 2 ≤
          C_η ^ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ (2 : ℝ) := by
        calc η_boot n ^ 2
            ≤ (C_η * (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by dsimp only [η_boot, δ_iso]; positivity) hηn 2
          _ = C_η ^ 2 * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
          _ = C_η ^ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ (2 : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_cast; norm_num
      have hpow_comb : (n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(1 / 5 : ℝ)) *
          ((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)))) = (n : ℝ) ^ (-(1 / 15 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc (n : ℝ) ^ (2 / 5 : ℝ) * ((5 * g_max * h n + 2 * (n : ℝ) ^ (-(9 / 20 : ℝ))) *
            ((L_ψ n / (m_slope0 / 2)) * η_boot n ^ 2))
          ≤ (n : ℝ) ^ (2 / 5 : ℝ) * (((10 * g_max * c + 2) * (n : ℝ) ^ (-(1 / 5 : ℝ))) *
              (((C_L * (n : ℝ) ^ (2 / 5 : ℝ)) / (m_slope0 / 2)) *
                (C_η ^ 2 * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (Real.log (n : ℝ)) ^ (2 : ℝ)))) := by
            gcongr
        _ = C_T3 * ((n : ℝ) ^ (2 / 5 : ℝ) * ((n : ℝ) ^ (-(1 / 5 : ℝ)) *
              ((n : ℝ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))))) *
              (Real.log (n : ℝ)) ^ (2 : ℝ) := by dsimp only [C_T3]; ring
        _ = C_T3 * ((n : ℝ) ^ (-(1 / 15 : ℝ)) * (Real.log (n : ℝ)) ^ (2 : ℝ)) := by
            rw [hpow_comb]; ring
  have hsum123 := (hT1_zero.add hT2_zero).add hT3_zero
  rw [add_zero, add_zero] at hsum123
  exact hsum123.congr fun x ↦ by dsimp only; ring

end BootstrapHelpers

end Papers.arxiv_2303_17988
