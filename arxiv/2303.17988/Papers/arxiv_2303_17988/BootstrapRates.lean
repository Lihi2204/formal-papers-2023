module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.AsymptoticLinearity
public import Papers.arxiv_2303_17988.ResidualVariance

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Moments.SubGaussian

/-!
# Conditional Bootstrap Isotonic Rates and Stochastic Remainder Bounds

This module establishes the conditional bootstrap uniform isotonic rate and the $o_{P^*}(n^{-2/5})$
stochastic remainder convergence needed for the conditional bootstrap central limit theorem
(Theorem 2, in Section 3 and the Appendix of Groeneboom and
Jongbloed, `arXiv:2303.17988v1`).

## Main declarations

- `Papers.arxiv_2303_17988.hasSubgaussianMGF_eval_bootstrapSampleLaw`: coordinatewise
  sub-Gaussian moment-generating-function bound under `ProbabilityTheory.bootstrapSampleLaw` for
  centered bounded residuals.
- `Papers.arxiv_2303_17988.eventually_slse_pilot_slope_and_lip`: almost-sure uniform Lipschitz
  upper bound and strict positive lower slope of the oversmoothed pilot $\tilde{f}_{n, h_0(n)}$
  on interior subintervals.
- `Papers.arxiv_2303_17988.sup_isotonicStepFun_sub_le_of_interior_monotone`: deterministic
  uniform isotonic sup-norm bound on $[a, b]$ when the signal is monotone on $[h_0, 1 - h_0]$.
- `Papers.arxiv_2303_17988.sup_isotonicStepFun_sub_le_of_interior_strict_monotone`: deterministic
  uniform isotonic sup-norm bound without boundary offset when the signal has positive lower
  slope on $[a', b']$.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`):

- Section `\ref{section:appendix}`, Proof of Theorem `\ref{th:bootstrap_SLSE}` (lines 753--863):
  `hasSubgaussianMGF_eval_bootstrapSampleLaw`, `eventually_slse_pilot_slope_and_lip`,
  `sup_isotonicStepFun_sub_le_of_interior_monotone`,
  `sup_isotonicStepFun_sub_le_of_interior_strict_monotone`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

/-! ### 1. Coordinatewise Bootstrap Sub-Gaussianity -/

section BootstrapSubgaussian

/-- Under `bootstrapSampleLaw (Fin (m + 1)) r` with centered bounded residuals
$\sum_{k=0}^m r_k = 0$ and $|r_k| \le M$ ($M \ge 0$), each resample coordinate $e^* \mapsto e^*(i)$
is $M^2$-sub-Gaussian. -/
theorem hasSubgaussianMGF_eval_bootstrapSampleLaw {m : ℕ} {r : Fin (m + 1) → ℝ} {M : ℝ}
    (hM_nn : 0 ≤ M) (hsum : ∑ k : Fin (m + 1), r k = 0)
    (hbd : ∀ k : Fin (m + 1), |r k| ≤ M) (i : Fin (m + 1)) :
    HasSubgaussianMGF (fun eStar : Fin (m + 1) → ℝ ↦ eStar i)
      ⟨M ^ 2, sq_nonneg M⟩ (bootstrapSampleLaw (Fin (m + 1)) r) := by
  let μ : Measure (Fin (m + 1) → ℝ) := bootstrapSampleLaw (Fin (m + 1)) r
  have hmeas : Measurable (fun eStar : Fin (m + 1) → ℝ ↦ eStar i) := measurable_pi_apply i
  have hae : ∀ᵐ eStar ∂μ, eStar i ∈ Set.Icc (-M) M := by
    rw [show μ = bootstrapSampleLaw (Fin (m + 1)) r from rfl,
      bootstrapSampleLaw_eq_map_uniformOn,
      ae_map_iff (measurable_of_finite _).aemeasurable
        (measurableSet_Icc.preimage hmeas)]
    exact ae_of_all _ fun k ↦ abs_le.mp (hbd (k i))
  have hmean : ∫ eStar, eStar i ∂μ = 0 := by
    have hsm : StronglyMeasurable (fun x : ℝ ↦ x) := stronglyMeasurable_id
    rw [show μ = bootstrapSampleLaw (Fin (m + 1)) r from rfl,
      bootstrapSampleLaw_eq_pi,
      (integral_map (φ := fun eStar : Fin (m + 1) → ℝ ↦ eStar i) (f := fun x : ℝ ↦ x)
        (measurable_pi_apply i).aemeasurable hsm.aestronglyMeasurable).symm,
      (measurePreserving_eval _ i).map_eq,
      TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, smul_eq_mul, hsum, mul_zero]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas.aemeasurable hae hmean
  have hparam : (‖M - -M‖₊ / 2) ^ 2 = (⟨M ^ 2, sq_nonneg M⟩ : ℝ≥0) := by
    ext
    have hsub_nn : 0 ≤ M - -M := by linarith
    change (‖M - -M‖ / 2) ^ 2 = M ^ 2
    rw [Real.norm_of_nonneg hsub_nn]
    ring
  exact hparam ▸ hsub

end BootstrapSubgaussian

/-! ### 2. Pilot SLSE Uniform Slope, Lipschitz, and Boundary-Truncated Isotonic Bounds -/

section PilotSlopeAndIsotonic

private lemma integral_deriv_scaledKernel_mul_eq {K f₀ f₀' : ℝ → ℝ}
    (hK : IsSmoothSymmKernel K) {x h : ℝ} (hh : 0 < h)
    (hf₀ : ∀ z ∈ Set.Icc (x - h) (x + h), HasDerivAt f₀ (f₀' z) z)
    (hf₀' : ContinuousOn f₀' (Set.Icc (x - h) (x + h))) :
    h⁻¹ ^ 2 * ∫ v, deriv K ((x - v) / h) * f₀ v = ∫ w, K w * f₀' (x - h * w) := by
  have hsub_eq : h⁻¹ * ∫ v, deriv K ((x - v) / h) * f₀ v =
      ∫ w, deriv K w * f₀ (x - h * w) := by
    have h1 : ∫ v, deriv K ((x - v) / h) * f₀ v = ∫ z, deriv K (z / h) * f₀ (x - z) := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun v ↦ deriv K ((x - v) / h) * f₀ v) volume x).symm
    have h2 : (fun z ↦ deriv K (z / h) * f₀ (x - z)) =
        fun z ↦ (fun w ↦ deriv K w * f₀ (x - h * w)) (z / h) :=
      funext fun z ↦ by dsimp only; rw [mul_div_cancel₀ _ hh.ne']
    rw [h1, h2, Measure.integral_comp_div (fun w ↦ deriv K w * f₀ (x - h * w)) h, abs_of_pos hh,
      smul_eq_mul, inv_mul_cancel_left₀ hh.ne']
  have hpow : h⁻¹ ^ 2 * ∫ v, deriv K ((x - v) / h) * f₀ v =
      h⁻¹ * ∫ w, deriv K w * f₀ (x - h * w) := by
    rw [← hsub_eq]; ring
  rw [hpow]
  have hmem : ∀ w ∈ Set.Icc (-1 : ℝ) 1, x - h * w ∈ Set.Icc (x - h) (x + h) := fun w hw ↦
    ⟨by nlinarith [hw.2], by nlinarith [hw.1]⟩
  have hsupp_eq : ∀ (G g : ℝ → ℝ), (∀ w, 1 < |w| → G w = 0) →
      ∫ w, G w * g w = ∫ w in (-1 : ℝ)..1, G w * g w := fun G g hG ↦ by
    have heq : (fun w ↦ G w * g w) = (Set.Icc (-1 : ℝ) 1).indicator (fun w ↦ G w * g w) := by
      ext w
      by_cases hw : w ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, hG w (lt_of_not_ge fun hle ↦ hw (abs_le.mp hle)), zero_mul]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hw
    exact (Set.indicator_of_mem hw (fun w ↦ G w * g w)).symm
  rw [hsupp_eq (deriv K) (fun w ↦ f₀ (x - h * w))
        (fun _ hw ↦ hK.deriv_eq_zero_of_one_le_abs hw.le),
      hsupp_eq K (fun w ↦ f₀' (x - h * w)) hK.support_subset]
  have hf_comp : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun u ↦ f₀ (x - h * u)) (-h * f₀' (x - h * w)) w := fun w hw ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ x - h * u) (0 - h * 1) w :=
      (hasDerivAt_const w x).sub ((hasDerivAt_id w).const_mul h)
    have hcomp : HasDerivAt (f₀ ∘ fun u : ℝ ↦ x - h * u) (f₀' (x - h * w) * (0 - h * 1)) w :=
      (hf₀ (x - h * w) (hmem w hw)).comp w hd
    have hval : -h * f₀' (x - h * w) = f₀' (x - h * w) * (0 - h * 1) := by ring
    exact hval ▸ hcomp
  have hcont_f : ContinuousOn (fun u ↦ f₀ (x - h * u)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact fun w hw ↦ (hf_comp w hw).continuousAt.continuousWithinAt
  have hcont_f' : ContinuousOn (fun u ↦ f₀' (x - h * u)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hf₀'.comp (by fun_prop : Continuous (fun u : ℝ ↦ x - h * u)).continuousOn hmem
  rw [show (fun u ↦ deriv K u * f₀ (x - h * u)) =
    fun u ↦ f₀ (x - h * u) * deriv K u from funext fun u ↦ mul_comm _ _]
  have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun u ↦ f₀ (x - h * u)) (v := K)
    (u' := fun u ↦ -h * f₀' (x - h * u)) (v' := deriv K)
    hcont_f hK.continuous.continuousOn
    (fun u hu ↦ hf_comp u (by
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hu
      exact Set.Ioo_subset_Icc_self hu))
    (fun u _ ↦ (hK.differentiable u).hasDerivAt)
    ((continuousOn_const.mul hcont_f').intervalIntegrable)
    (hK.continuous_deriv.intervalIntegrable _ _)
  rw [hstep, hK.eq_zero_of_one_le_abs (by norm_num),
    hK.eq_zero_of_one_le_abs (by norm_num),
    show (fun u ↦ -h * f₀' (x - h * u) * K u) =
      fun u ↦ (-h) * (K u * f₀' (x - h * u)) from funext fun u ↦ by ring,
    intervalIntegral.integral_const_mul]
  simp only [mul_zero]
  have hres : h⁻¹ * (0 - 0 - -h * ∫ u in (-1 : ℝ)..1, K u * f₀' (x - h * u)) =
      ∫ u in (-1 : ℝ)..1, K u * f₀' (x - h * u) := by
    have : 0 - 0 - -h * ∫ u in (-1 : ℝ)..1, K u * f₀' (x - h * u) =
        h * ∫ u in (-1 : ℝ)..1, K u * f₀' (x - h * u) := by ring
    rw [this]; field_simp [hh.ne']
  exact hres

/-- Almost-sure uniform Lipschitz upper bound and strict positive lower slope for the oversmoothed
pilot SLSE $\tilde{f}_{n, h_0(n)}$ on an interior subinterval $[a_1, b_1] \subset (a, b)$ when
$h_0(n) \sim c_0 n^{-1/9}$ ($c_0 > 0$). -/
theorem eventually_slse_pilot_slope_and_lip {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ f₀' : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    {a' a a₁ b₁ b b' m_slope L_f c₀ : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (haa₁ : a < a₁) (ha₁b₁ : a₁ < b₁)
    (hb₁b : b₁ < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hm_slope : 0 < m_slope) (hLf : 0 ≤ L_f) (hc₀ : 0 < c₀)
    (hf₀ : ∀ x ∈ Set.Icc a' b', HasDerivAt f₀ (f₀' x) x)
    (hf₀'_cont : ContinuousOn f₀' (Set.Icc a' b'))
    (hf₀'_bounds : ∀ x ∈ Set.Icc a' b', m_slope ≤ f₀' x ∧ f₀' x ≤ L_f)
    {h₀ : ℕ → ℝ}
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₁ b₁,
        |slse K (h₀ n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u -
          slse K (h₀ n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) v| ≤ (2 * L_f) * |u - v|) ∧
      (∀ u v, a₁ ≤ u → u ≤ v → v ≤ b₁ →
        (m_slope / 2) * (v - u) ≤
          slse K (h₀ n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) v -
          slse K (h₀ n) (h₀ n) (fun j : Fin n ↦ X j.val ω)
            (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω) u) := by
  have hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v| := by
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · calc |f₀ u - f₀ v| = |f₀ v - f₀ u| := abs_sub_comm _ _
        _ ≤ L_f * |v - u| := this v hv u hu (le_of_not_ge huv)
        _ = L_f * |u - v| := by rw [abs_sub_comm]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hsub : Set.Icc u v ⊆ Set.Icc a' b' := fun z hz ↦ ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f₀ f₀' hlt
        (fun z hz ↦ (hf₀ z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf₀ z (hsub (Set.Ioo_subset_Icc_self hz)))
      have heq : f₀ u - f₀ v = -(f₀' ξ * (v - u)) := by
        linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope]
      have hξ_mem := hsub (Set.Ioo_subset_Icc_self hξ)
      have hξ_nn : 0 ≤ f₀' ξ := le_trans hm_slope.le (hf₀'_bounds ξ hξ_mem).1
      rw [heq, abs_neg, abs_mul, abs_of_nonneg hξ_nn, abs_of_nonneg (sub_nonneg.mpr huv),
        show |u - v| = v - u by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]]
      exact mul_le_mul_of_nonneg_right (hf₀'_bounds ξ hξ_mem).2 (sub_nonneg.mpr huv)
  have hab : a < b := haa₁.trans (ha₁b₁.trans hb₁b)
  obtain ⟨C_est, hC_est, hrate_ae⟩ := eventually_sup_isotonicStepFun_sub_le_ae
    ha'0 ha'a hab hbb' hb'1 hLf hcσ
    hX_meas hε_meas hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono hf₀_lip
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_deriv
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg (deriv K 0)) (hM₁ 0)
  have hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n := by
    filter_upwards [hh₀_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh₀_bounds : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) ≤ h₀ n ∧
      h₀ n ≤ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
    filter_upwards [hh₀_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by positivity
    rw [le_div_iff₀ hden, div_le_iff₀ hden] at hn
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hh₀_zero : Tendsto h₀ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hh₀_pos.mono fun _ h ↦ h.le) (hh₀_bounds.mono fun _ h ↦ h.2)
  have herr_zero : Tendsto (fun n : ℕ ↦
      2 * M₁ * (h₀ n)⁻¹ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    let C_tot : ℝ := 2 * M₁ * (2 / c₀) * C_est
    have hrate := (tendsto_rpow_mul_log_rpow_zero (a := -(2 / 9 : ℝ)) (b := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)).const_mul C_tot
    rw [mul_zero] at hrate
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate ?_ ?_
    · filter_upwards [hh₀_pos, eventually_ge_atTop (1 : ℕ)] with n hn h1n
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      positivity
    · filter_upwards [hh₀_pos, hh₀_bounds, eventually_ge_atTop (1 : ℕ)] with n hn hhb h1n
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1n)
      have hinv : (h₀ n)⁻¹ ≤ (2 / c₀) * (n : ℝ) ^ (1 / 9 : ℝ) := by
        calc (h₀ n)⁻¹ ≤ ((1 / 2 : ℝ) * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))⁻¹ :=
              inv_anti₀ (by positivity) hhb.1
          _ = (2 / c₀) * ((n : ℝ) ^ (-(1 / 9 : ℝ)))⁻¹ := by ring
          _ = (2 / c₀) * (n : ℝ) ^ (1 / 9 : ℝ) := by
              rw [← Real.rpow_neg hn_pos.le, neg_neg]
      have hpow : (n : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (-(2 / 9 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc 2 * M₁ * (h₀ n)⁻¹ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))
          ≤ 2 * M₁ * ((2 / c₀) * (n : ℝ) ^ (1 / 9 : ℝ)) *
              (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            gcongr
        _ = C_tot * ((n : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
              (Real.log n) ^ (1 / 3 : ℝ) := by dsimp only [C_tot]; ring
        _ = C_tot * ((n : ℝ) ^ (-(2 / 9 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            rw [hpow]; ring
  let margin : ℝ := min (min (a₁ - a) (b - b₁)) (min a₁ (1 - b₁))
  have hmargin_pos : 0 < margin := by
    have h1 : 0 < min (a₁ - a) (b - b₁) := lt_min (sub_pos.mpr haa₁) (sub_pos.mpr hb₁b)
    have h2 : 0 < min a₁ (1 - b₁) := by
      have ha₁_pos : 0 < a₁ := lt_of_le_of_lt ha'0 (ha'a.trans haa₁)
      have hb₁_lt1 : b₁ < 1 := lt_of_lt_of_le (hb₁b.trans hbb') hb'1
      exact lt_min ha₁_pos (sub_pos.mpr hb₁_lt1)
    exact lt_min h1 h2
  have hmin_pos : 0 < min (m_slope / 2) L_f := by
    have hLf_pos : 0 < L_f := lt_of_lt_of_le hm_slope (by
      have := hf₀'_bounds a' ⟨le_rfl, ha'a.le.trans (hab.le.trans hbb'.le)⟩; linarith)
    exact lt_min (half_pos hm_slope) hLf_pos
  filter_upwards [hrate_ae] with ω hrateω
  filter_upwards [hrateω, hh₀_pos,
    Metric.tendsto_nhds.mp hh₀_zero margin hmargin_pos,
    herr_zero.eventually (gt_mem_nhds hmin_pos),
    eventually_ge_atTop (1 : ℕ)] with n hraten hn₀_pos hsmall herr _
  have hh₀_lt_m : h₀ n < margin := by
    simpa [Real.dist_eq, abs_of_pos hn₀_pos] using hsmall
  let x_vec : Fin n → ℝ := fun j ↦ X j.val ω
  let y_vec : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
  let ftilde : ℝ → ℝ := slse K (h₀ n) (h₀ n) x_vec y_vec
  have hsub_h₀ : ∀ x ∈ Set.Icc a₁ b₁, Set.Icc (x - h₀ n) (x + h₀ n) ⊆ Set.Icc a b :=
    fun x hx w hw ↦ by
      have h1 : h₀ n < a₁ - a :=
        lt_of_lt_of_le hh₀_lt_m ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : h₀ n < b - b₁ :=
        lt_of_lt_of_le hh₀_lt_m ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith [hx.1, hw.1], by linarith [hx.2, hw.2]⟩
  have hsub_ab' : Set.Icc a b ⊆ Set.Icc a' b' := fun w hw ↦
    ⟨ha'a.le.trans hw.1, hw.2.trans hbb'.le⟩
  have hsub_Icc_h₀ : Set.Icc a₁ b₁ ⊆ Set.Icc (h₀ n) (1 - h₀ n) := fun x hx ↦ by
    have h1 : h₀ n < a₁ :=
      lt_of_lt_of_le hh₀_lt_m ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : h₀ n < 1 - b₁ :=
      lt_of_lt_of_le hh₀_lt_m ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hderiv_bounds : ∀ x ∈ Set.Icc a₁ b₁,
      m_slope / 2 ≤ slseDeriv K (h₀ n) x_vec y_vec x ∧
        slseDeriv K (h₀ n) x_vec y_vec x ≤ 2 * L_f := by
    intro x hx
    have hsub := hsub_h₀ x hx
    have hsub' : Set.Icc (x - h₀ n) (x + h₀ n) ⊆ Set.Icc a' b' := hsub.trans hsub_ab'
    have hd_eq : slseDeriv K (h₀ n) x_vec y_vec x =
        (h₀ n)⁻¹ ^ 2 * ∫ v, deriv K ((x - v) / h₀ n) * isotonicStepFun x_vec y_vec v :=
      slseDeriv_eq_integral hK hn₀_pos x_vec y_vec x
    have hf_eq : (h₀ n)⁻¹ ^ 2 * ∫ v, deriv K ((x - v) / h₀ n) * f₀ v =
        ∫ w, K w * f₀' (x - h₀ n * w) :=
      integral_deriv_scaledKernel_mul_eq hK hn₀_pos
        (fun z hz ↦ hf₀ z (hsub' hz)) (hf₀'_cont.mono hsub')
    have hsupp_Icc : ∀ (G : ℝ → ℝ) (v : ℝ), v ∉ Set.Icc (x - h₀ n) (x + h₀ n) →
        deriv K ((x - v) / h₀ n) * G v = 0 := fun G v hv ↦ by
      have hgt : 1 < |(x - v) / h₀ n| := by
        rw [abs_div, abs_of_pos hn₀_pos, one_lt_div hn₀_pos]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
        rcases hv with h1 | h2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      rw [hK.deriv_eq_zero_of_one_le_abs hgt.le, zero_mul]
    have hfhat_int : Integrable (fun v ↦ deriv K ((x - v) / h₀ n) *
        isotonicStepFun x_vec y_vec v) volume := by
      have h_ind : (fun v ↦ deriv K ((x - v) / h₀ n) * isotonicStepFun x_vec y_vec v) =
          (Set.Icc (x - h₀ n) (x + h₀ n)).indicator
            (fun v ↦ deriv K ((x - v) / h₀ n) * isotonicStepFun x_vec y_vec v) := by
        ext v; by_cases hv : v ∈ Set.Icc (x - h₀ n) (x + h₀ n)
        · rw [Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem hv, hsupp_Icc _ v hv]
      rw [h_ind]
      have hbd : ContinuousOn (fun v ↦ deriv K ((x - v) / h₀ n))
          (Set.Icc (x - h₀ n) (x + h₀ n)) :=
        (hK.continuous_deriv.comp
          ((continuous_const.sub continuous_id).div_const _)).continuousOn
      let M_iso : ℝ :=
        max |isotonicStepFun x_vec y_vec (x - h₀ n)| |isotonicStepFun x_vec y_vec (x + h₀ n)|
      have hiso_int : IntegrableOn (isotonicStepFun x_vec y_vec)
          (Set.Icc (x - h₀ n) (x + h₀ n)) := by
        refine Measure.integrableOn_of_bounded (M := M_iso) measure_Icc_lt_top.ne
          (monotone_isotonicStepFun x_vec y_vec).measurable.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Icc).mono fun v hv ↦ ?_)
        rw [Real.norm_eq_abs, abs_le]
        have h1 : -M_iso ≤ isotonicStepFun x_vec y_vec (x - h₀ n) := by
          have := neg_abs_le (isotonicStepFun x_vec y_vec (x - h₀ n))
          linarith [le_max_left |isotonicStepFun x_vec y_vec (x - h₀ n)|
            |isotonicStepFun x_vec y_vec (x + h₀ n)|]
        have h2 : isotonicStepFun x_vec y_vec (x + h₀ n) ≤ M_iso :=
          (le_abs_self _).trans (le_max_right |isotonicStepFun x_vec y_vec (x - h₀ n)|
            |isotonicStepFun x_vec y_vec (x + h₀ n)|)
        exact ⟨h1.trans ((monotone_isotonicStepFun x_vec y_vec) hv.1),
          ((monotone_isotonicStepFun x_vec y_vec) hv.2).trans h2⟩
      exact (hiso_int.mul_continuousOn hbd isCompact_Icc |>.congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Icc).integrable_indicator measurableSet_Icc
    have hf0_int : Integrable (fun v ↦ deriv K ((x - v) / h₀ n) * f₀ v) volume := by
      have h_ind : (fun v ↦ deriv K ((x - v) / h₀ n) * f₀ v) =
          (Set.Icc (x - h₀ n) (x + h₀ n)).indicator
            (fun v ↦ deriv K ((x - v) / h₀ n) * f₀ v) := by
        ext v; by_cases hv : v ∈ Set.Icc (x - h₀ n) (x + h₀ n)
        · rw [Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem hv, hsupp_Icc f₀ v hv]
      rw [h_ind]
      have hcont : ContinuousOn (fun v ↦ deriv K ((x - v) / h₀ n) * f₀ v)
          (Set.Icc (x - h₀ n) (x + h₀ n)) :=
        (hK.continuous_deriv.comp
          ((continuous_const.sub continuous_id).div_const _)).continuousOn.mul
          (fun z hz ↦ (hf₀ z (hsub' hz)).continuousAt.continuousWithinAt)
      exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hdiff_bd : |slseDeriv K (h₀ n) x_vec y_vec x - ∫ w, K w * f₀' (x - h₀ n * w)| ≤
        2 * M₁ * (h₀ n)⁻¹ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
      rw [hd_eq, ← hf_eq, ← mul_sub, ← integral_sub hfhat_int hf0_int]
      have hpt : ∀ v, ‖deriv K ((x - v) / h₀ n) *
          (isotonicStepFun x_vec y_vec v - f₀ v)‖ ≤
          (Set.Icc (x - h₀ n) (x + h₀ n)).indicator
            (fun _ ↦ M₁ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))) v := by
        intro v
        by_cases hv : v ∈ Set.Icc (x - h₀ n) (x + h₀ n)
        · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hM₁ _) (hraten v (hsub hv)) (abs_nonneg _) hM₁_nn
        · rw [Set.indicator_of_notMem hv]
          have heq0 : deriv K ((x - v) / h₀ n) * (isotonicStepFun x_vec y_vec v - f₀ v) = 0 :=
            hsupp_Icc (fun u ↦ isotonicStepFun x_vec y_vec u - f₀ u) v hv
          rw [heq0, norm_zero]
      have hind_int : Integrable ((Set.Icc (x - h₀ n) (x + h₀ n)).indicator
          (fun _ ↦ M₁ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)))) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      have hsub_int : Integrable (fun v ↦ deriv K ((x - v) / h₀ n) *
          (isotonicStepFun x_vec y_vec v - f₀ v)) volume :=
        (hfhat_int.sub hf0_int).congr (.of_forall fun v ↦ by simp [Pi.sub_apply, mul_sub])
      have hint_norm : ‖∫ v, deriv K ((x - v) / h₀ n) *
            (isotonicStepFun x_vec y_vec v - f₀ v)‖ ≤
          2 * h₀ n * (M₁ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ))) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono hsub_int.norm hind_int hpt).trans_eq ?_
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (by linarith)]
        ring
      have hint_eq : (∫ v, (deriv K ((x - v) / h₀ n) * isotonicStepFun x_vec y_vec v -
            deriv K ((x - v) / h₀ n) * f₀ v)) =
          ∫ v, deriv K ((x - v) / h₀ n) * (isotonicStepFun x_vec y_vec v - f₀ v) :=
        integral_congr_ae (.of_forall fun v ↦ by ring)
      rw [hint_eq]
      rw [Real.norm_eq_abs] at hint_norm
      rw [abs_mul, abs_of_pos (by positivity : 0 < (h₀ n)⁻¹ ^ 2)]
      calc (h₀ n)⁻¹ ^ 2 * |∫ v, deriv K ((x - v) / h₀ n) *
              (isotonicStepFun x_vec y_vec v - f₀ v)|
          ≤ (h₀ n)⁻¹ ^ 2 * (2 * h₀ n *
              (M₁ * (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hint_norm (by positivity)
        _ = 2 * M₁ * (h₀ n)⁻¹ *
              (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) := by
            field_simp [hn₀_pos.ne']
    have hKf'_int : Integrable (fun w ↦ K w * f₀' (x - h₀ n * w)) volume := by
      have h_ind : (fun w ↦ K w * f₀' (x - h₀ n * w)) =
          (Set.Icc (-1 : ℝ) 1).indicator (fun w ↦ K w * f₀' (x - h₀ n * w)) := by
        ext w; by_cases hw : w ∈ Set.Icc (-1 : ℝ) 1
        · rw [Set.indicator_of_mem hw]
        · rw [Set.indicator_of_notMem hw, hK.support_subset w
            (lt_of_not_ge fun hle ↦ hw (abs_le.mp hle)), zero_mul]
      rw [h_ind]
      have hsub_w : ∀ w ∈ Set.Icc (-1 : ℝ) 1, x - h₀ n * w ∈ Set.Icc (x - h₀ n) (x + h₀ n) :=
        fun w hw ↦ ⟨by nlinarith [hw.2], by nlinarith [hw.1]⟩
      have hlin : Continuous (fun w : ℝ ↦ x - h₀ n * w) := by fun_prop
      have hcont : ContinuousOn (fun w ↦ K w * f₀' (x - h₀ n * w)) (Set.Icc (-1 : ℝ) 1) :=
        hK.continuous.continuousOn.mul ((hf₀'_cont.mono hsub').comp hlin.continuousOn hsub_w)
      exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hKf'_bounds : m_slope ≤ ∫ w, K w * f₀' (x - h₀ n * w) ∧
        ∫ w, K w * f₀' (x - h₀ n * w) ≤ L_f := by
      constructor
      · calc m_slope = ∫ w, K w * m_slope := by rw [integral_mul_const, hK.integral_eq_one, one_mul]
          _ ≤ ∫ w, K w * f₀' (x - h₀ n * w) := by
              refine integral_mono (hK.integrable.mul_const m_slope) hKf'_int fun w ↦ ?_
              by_cases hw : |w| ≤ 1
              · have hw_mem : x - h₀ n * w ∈ Set.Icc a' b' :=
                  hsub' ⟨by nlinarith [(abs_le.mp hw).2], by nlinarith [(abs_le.mp hw).1]⟩
                exact mul_le_mul_of_nonneg_left (hf₀'_bounds _ hw_mem).1 (hK.nonneg w)
              · rw [hK.support_subset w (lt_of_not_ge hw), zero_mul, zero_mul]
      · calc ∫ w, K w * f₀' (x - h₀ n * w) ≤ ∫ w, K w * L_f := by
              refine integral_mono hKf'_int (hK.integrable.mul_const L_f) fun w ↦ ?_
              by_cases hw : |w| ≤ 1
              · have hw_mem : x - h₀ n * w ∈ Set.Icc a' b' :=
                  hsub' ⟨by nlinarith [(abs_le.mp hw).2], by nlinarith [(abs_le.mp hw).1]⟩
                exact mul_le_mul_of_nonneg_left (hf₀'_bounds _ hw_mem).2 (hK.nonneg w)
              · rw [hK.support_subset w (lt_of_not_ge hw), zero_mul, zero_mul]
          _ = L_f := by rw [integral_mul_const, hK.integral_eq_one, one_mul]
    have hd_abs := abs_le.mp hdiff_bd
    have herr1 : 2 * M₁ * (h₀ n)⁻¹ *
        (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) < m_slope / 2 :=
      lt_of_lt_of_le herr (min_le_left _ _)
    have herr2 : 2 * M₁ * (h₀ n)⁻¹ *
        (C_est * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log n) ^ (1 / 3 : ℝ)) < L_f :=
      lt_of_lt_of_le herr (min_le_right _ _)
    exact ⟨by linarith [hKf'_bounds.1, hd_abs.1], by linarith [hKf'_bounds.2, hd_abs.2]⟩
  have hft_deriv : ∀ x ∈ Set.Icc a₁ b₁, HasDerivAt ftilde (slseDeriv K (h₀ n) x_vec y_vec x) x :=
    fun x hx ↦ by
      have h_eq : Set.EqOn ftilde (slseInterior K (h₀ n) x_vec y_vec) (Set.Icc (h₀ n) (1 - h₀ n)) :=
        fun z hz ↦ slse_eq_slseInterior_of_mem_Icc K x_vec y_vec hz
      have h1 : h₀ n < a₁ :=
        lt_of_lt_of_le hh₀_lt_m ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : h₀ n < 1 - b₁ :=
        lt_of_lt_of_le hh₀_lt_m ((min_le_right _ _).trans (min_le_right _ _))
      have hnhds : Set.Icc (h₀ n) (1 - h₀ n) ∈ 𝓝 x :=
        Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
      exact (hasDerivAt_slseInterior hK hn₀_pos x_vec y_vec x).congr_of_eventuallyEq
        (eventuallyEq_of_mem hnhds h_eq)
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · calc |ftilde u - ftilde v| = |ftilde v - ftilde u| := abs_sub_comm _ _
        _ ≤ (2 * L_f) * |v - u| := this v hv u hu (le_of_not_ge huv)
        _ = (2 * L_f) * |u - v| := by rw [abs_sub_comm]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hsub : Set.Icc u v ⊆ Set.Icc a₁ b₁ := fun z hz ↦ ⟨hu.1.trans hz.1, hz.2.trans hv.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ftilde
        (slseDeriv K (h₀ n) x_vec y_vec) hlt
        (fun z hz ↦ (hft_deriv z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hft_deriv z (hsub (Set.Ioo_subset_Icc_self hz)))
      have heq : ftilde v - ftilde u = slseDeriv K (h₀ n) x_vec y_vec ξ * (v - u) :=
        ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
      have hξ_mem := hsub (Set.Ioo_subset_Icc_self hξ)
      have hξ_nn : 0 ≤ slseDeriv K (h₀ n) x_vec y_vec ξ :=
        le_trans (by positivity) (hderiv_bounds ξ hξ_mem).1
      dsimp only [ftilde, x_vec, y_vec] at heq
      rw [abs_sub_comm, abs_sub_comm u v, heq,
        abs_of_nonneg (mul_nonneg hξ_nn (sub_nonneg.mpr huv)),
        abs_of_nonneg (sub_nonneg.mpr huv)]
      exact mul_le_mul_of_nonneg_right (hderiv_bounds ξ hξ_mem).2 (sub_nonneg.mpr huv)
  · intro u v hau huv hvb
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hsub : Set.Icc u v ⊆ Set.Icc a₁ b₁ := fun z hz ↦ ⟨hau.trans hz.1, hz.2.trans hvb⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ftilde
        (slseDeriv K (h₀ n) x_vec y_vec) hlt
        (fun z hz ↦ (hft_deriv z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hft_deriv z (hsub (Set.Ioo_subset_Icc_self hz)))
      have heq : ftilde v - ftilde u = slseDeriv K (h₀ n) x_vec y_vec ξ * (v - u) :=
        ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (hderiv_bounds ξ (hsub (Set.Ioo_subset_Icc_self hξ))).1 (sub_nonneg.mpr huv)

private lemma order_stat_gap_le_of_cdf_slope {n : ℕ} (hn : 0 < n) {g_min g_max D : ℝ}
    (hg_min : 0 < g_min) {G : ℝ → ℝ}
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    {x : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) :
    x (Tuple.sort x j₂) - x (Tuple.sort x j₁) ≤
      (((j₂.val - j₁.val : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
  set xs : Fin n → ℝ := fun k ↦ x (Tuple.sort x k)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have hxs_le : xs j₁ ≤ xs j₂ := hxs_mono hj
  have h1_mem : xs j₁ ∈ Set.Icc (0 : ℝ) 1 := hx_mem _
  have h2_mem : xs j₂ ∈ Set.Icc (0 : ℝ) 1 := hx_mem _
  have hG_diff := (hG_slope (xs j₁) (xs j₂) h1_mem.1 hxs_le h2_mem.2).1
  have hcard1 : j₁.val + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁)).card := by
    let s : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k ≤ j₁)
    have hcard_s : s.card = j₁.val + 1 := by
      have hbij : s.card = (Finset.range (j₁.val + 1)).card :=
        Finset.card_bij (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
          (fun _ _ _ _ hab ↦ Fin.ext hab)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_of_lt j₁.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, rfl⟩)
      rwa [Finset.card_range] at hbij
    have himg : s.image (Tuple.sort x) ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁) := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs_mono (Finset.mem_filter.mp hk).2⟩
    calc j₁.val + 1 = s.card := hcard_s.symm
      _ = (s.image (Tuple.sort x)).card :=
          (Finset.card_image_of_injective s (Tuple.sort x).injective).symm
      _ ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁)).card := Finset.card_le_card himg
  have hG1_lb : ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) - D ≤ G (xs j₁) := by
    have hd1 := abs_le.mp (hKS (xs j₁) h1_mem)
    have hc1 : ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ xs j₁)).card : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard1) (inv_nonneg.mpr hn_pos.le)
    linarith
  rcases eq_or_lt_of_le hxs_le with heq | hlt
  · change xs j₂ - xs j₁ ≤ _
    rw [heq, sub_self]
    have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hKS (xs j₁) h1_mem)
    positivity
  · have h2_pos : 0 < xs j₂ := lt_of_le_of_lt h1_mem.1 hlt
    have hg_max_nn : 0 ≤ g_max := by
      have h01 := hG_slope 0 1 le_rfl (zero_le_one' ℝ) le_rfl; linarith
    have hG_lt_ub : ∀ u : ℝ, 0 ≤ u → u < xs j₂ → G u ≤ (j₂.val : ℝ) / (n : ℝ) + D := by
      intro u hu0 hlt2
      have hcard_u : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card ≤ j₂.val := by
        let t : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ xs k ≤ u)
        have hsub_t : t ⊆ Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val) := fun k hk ↦ by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; push Not at hge
          linarith [hxs_mono (Fin.le_def.mpr hge), (Finset.mem_filter.mp hk).2]
        have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card = t.card :=
          Finset.card_bij (fun i _ ↦ (Tuple.sort x).symm i)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [xs] using (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ hab ↦ (Tuple.sort x).symm.injective hab)
            (fun k hk ↦ ⟨Tuple.sort x k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hk).2⟩, (Tuple.sort x).symm_apply_apply k⟩)
        have hcard_lt : (Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val)).card ≤ j₂.val := by
          have hle : (Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val)).card ≤
              (Finset.range j₂.val).card :=
            Finset.card_le_card_of_injOn (fun k : Fin n ↦ k.val)
              (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ hab ↦ Fin.ext hab)
          rwa [Finset.card_range] at hle
        rw [hcard_eq]; exact (Finset.card_le_card hsub_t).trans hcard_lt
      have hdu := abs_le.mp (hKS u ⟨hu0, hlt2.le.trans h2_mem.2⟩)
      have hc_le : (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) ≤
          (j₂.val : ℝ) / (n : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_u) (inv_nonneg.mpr hn_pos.le)
      linarith
    have hG2_ub : G (xs j₂) ≤ (j₂.val : ℝ) / (n : ℝ) + D := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      let d : ℝ := min (xs j₂ / 2) (η / (g_max + 1))
      have hd_pos : 0 < d := lt_min (half_pos h2_pos) (div_pos hη (by linarith))
      have hGu := hG_lt_ub (xs j₂ - d) (by linarith [min_le_left (xs j₂ / 2) (η / (g_max + 1))])
        (by linarith)
      have hstep := (hG_slope (xs j₂ - d) (xs j₂)
        (by linarith [min_le_left (xs j₂ / 2) (η / (g_max + 1))]) (by linarith) h2_mem.2).2
      have hgd : g_max * d ≤ η :=
        (mul_le_mul (by linarith) (min_le_right _ _) hd_pos.le (by linarith)).trans_eq
          (mul_div_cancel₀ η (by linarith))
      linarith
    rw [le_div_iff₀ hg_min, mul_comm]
    have hdiff_le : (j₂.val : ℝ) / (n : ℝ) - ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        ((j₂.val - j₁.val : ℕ) : ℝ) / (n : ℝ) := by
      have hj_le : j₁.val ≤ j₂.val := hj
      rw [Nat.cast_sub hj_le, Nat.cast_add, Nat.cast_one]
      have : ((j₂.val : ℝ) - ((j₁.val : ℝ) + 1)) / (n : ℝ) ≤
          ((j₂.val : ℝ) - (j₁.val : ℝ)) / (n : ℝ) := by gcongr; linarith
      linarith [sub_div (j₂.val : ℝ) ((j₁.val : ℝ) + 1) (n : ℝ)]
    linarith

private lemma isotonicOrdered_le_of_interior_monotone {n L : ℕ} (hn : 0 < n)
    (x ε : Fin n → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' h₀ g_min g_max D M_f₀ δ η_bd : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hh₀_pos : 0 < h₀) (hh₀_lo : h₀ ≤ a' / 2) (hh₀_hi : b' ≤ 1 - h₀)
    (hg_min : 0 < g_min) (hMf₀ : 0 ≤ M_f₀) (hη_nn : 0 ≤ η_bd)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_int_mono : MonotoneOn f₀ (Set.Icc h₀ (1 - h₀)))
    (hf₀_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₀ u| ≤ M_f₀)
    (hG0 : G 0 = 0)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ)
    {u : ℝ} (hu : u ∈ Set.Icc a b)
    {k kL_hi : Fin n} (hk_ge : ∀ r : Fin n, x (Tuple.sort x r) ≤ u → r ≤ k)
    (hkhi_len : kL_hi.val = k.val + L) (hk_le_khi : k ≤ kL_hi)
    (hu_le_khi : u ≤ x (Tuple.sort x kL_hi)) (hkhi_mem : x (Tuple.sort x kL_hi) ∈ Set.Icc a' b')
    (hη_cond : (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
      η_bd * (g_min * min (a - a') (b' - b) - 2 * D) ∨
      ∃ m_slope : ℝ, 0 < m_slope ∧
        (∀ v₁ ∈ Set.Icc a' b', ∀ v₂ ∈ Set.Icc a' b', v₁ ≤ v₂ →
          m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁) ∧
        0 < g_min * (min (a - a') (b' - b) / 2) - 2 * D ∧
        (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
          (g_min * (min (a - a') (b' - b) / 2) - 2 * D) *
            (m_slope * (min (a - a') (b' - b) / 2))) :
    isotonicOrdered (fun j ↦ f₀ (x (Tuple.sort x j)) + (ε ∘ Tuple.sort x) j) k ≤
      f₀ (x (Tuple.sort x kL_hi)) + η_bd + δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set σ := Tuple.sort x
  set xs : Fin n → ℝ := fun j ↦ x (σ j)
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans ha'a.le, hab.le.trans (hbb'.le.trans hb'1)⟩
  have ha'_mem : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0, ha'a.le.trans (hab.le.trans (hbb'.le.trans hb'1))⟩
  have hcard_a'a : (n : ℝ) * (g_min * (a - a') - 2 * D) ≤
      ((Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [(hG_slope a' a ha'0 ha'a.le ha_mem.2).1]) hn_pos.le).trans
      (le_card_mem_Ioc_of_cdf_dist hn ha'a.le (hKS a' ha'_mem) (hKS a ha_mem))
  rw [isotonicOrdered_def]
  refine (Finset.inf'_le (fun q ↦ (Finset.univ.filter (· ≤ k)).sup' ⟨k, by simp⟩
      (fun p ↦ blockAvg (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) p q))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_le_khi⟩)).trans ?_
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  have hpk : p ≤ k := (Finset.mem_filter.mp hp).2
  have hpkhi : p ≤ kL_hi := le_trans hpk hk_le_khi
  have hlen : L ≤ kL_hi.val - p.val + 1 := by
    have : p.val ≤ k.val := hpk; omega
  have hcard_nat : (Finset.Icc p kL_hi).card = kL_hi.val - p.val + 1 := by
    rw [Fin.card_Icc]; have : p.val ≤ kL_hi.val := hpkhi; omega
  have hsplit_avg : blockAvg (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) p kL_hi =
      blockAvg (fun j ↦ f₀ (xs j)) p kL_hi + blockAvg (ε ∘ σ) p kL_hi := by
    simp only [blockAvg_def, Finset.sum_add_distrib, add_div]
  rw [hsplit_avg]
  have hnoise_p : blockAvg (ε ∘ σ) p kL_hi ≤ δ :=
    (le_abs_self _).trans (hnoise p kL_hi hpkhi hlen)
  have hsig_p : blockAvg (fun j ↦ f₀ (xs j)) p kL_hi ≤ f₀ (xs kL_hi) + η_bd := by
    by_cases hph₀ : h₀ ≤ xs p
    · have hle_all : ∀ r ∈ Finset.Icc p kL_hi, f₀ (xs r) ≤ f₀ (xs kL_hi) := fun r hr ↦ by
        have hr_mem := Finset.mem_Icc.mp hr
        refine hf₀_int_mono
          ⟨hph₀.trans (hxs_mono hr_mem.1),
            (hxs_mono hr_mem.2).trans (hkhi_mem.2.trans hh₀_hi)⟩
          ⟨hph₀.trans (hxs_mono hpkhi), hkhi_mem.2.trans hh₀_hi⟩
          (hxs_mono hr_mem.2)
      have hsum_le : ∑ r ∈ Finset.Icc p kL_hi, f₀ (xs r) ≤
          ((kL_hi.val - p.val + 1 : ℕ) : ℝ) * f₀ (xs kL_hi) := by
        calc ∑ r ∈ Finset.Icc p kL_hi, f₀ (xs r)
            ≤ ∑ _r ∈ Finset.Icc p kL_hi, f₀ (xs kL_hi) := Finset.sum_le_sum hle_all
          _ = ((kL_hi.val - p.val + 1 : ℕ) : ℝ) * f₀ (xs kL_hi) := by
              rw [Finset.sum_const, hcard_nat, nsmul_eq_mul]
      rw [blockAvg_def, div_eq_inv_mul]
      have hlen_pos : (0 : ℝ) < (kL_hi.val - p.val + 1 : ℕ) := by positivity
      calc ((kL_hi.val - p.val + 1 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.Icc p kL_hi, f₀ (xs r)
          ≤ ((kL_hi.val - p.val + 1 : ℕ) : ℝ)⁻¹ *
              (((kL_hi.val - p.val + 1 : ℕ) : ℝ) * f₀ (xs kL_hi)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hlen_pos.le)
        _ = f₀ (xs kL_hi) := inv_mul_cancel_left₀ hlen_pos.ne' _
        _ ≤ f₀ (xs kL_hi) + η_bd := by linarith
    · push Not at hph₀
      let B_bad : Finset (Fin n) := (Finset.Icc p kL_hi).filter (fun r : Fin n ↦ xs r < h₀)
      have hbad_le : (B_bad.card : ℝ) ≤ (n : ℝ) * (g_max * h₀ + 2 * D) := by
        have hsub_h₀ : B_bad ⊆ Finset.univ.filter (fun r : Fin n ↦ xs r ≤ h₀) := fun r hr ↦ by
          have hhr : xs r < h₀ := (Finset.mem_filter.mp hr).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhr.le⟩
        have hbij : (Finset.univ.filter (fun r : Fin n ↦ xs r ≤ h₀)).card =
            (Finset.univ.filter (fun i : Fin n ↦ x i ≤ h₀)).card :=
          Finset.card_bij (fun r _ ↦ σ r)
            (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ heq ↦ σ.injective heq)
            (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
        have hcard_cast : (B_bad.card : ℝ) ≤
            ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ h₀)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_h₀).trans_eq hbij
        have hKS_h₀ := (abs_le.mp (hKS h₀ ⟨hh₀_pos.le, by linarith⟩)).2
        have hG_h₀ := (hG_slope 0 h₀ le_rfl hh₀_pos.le (by linarith)).2
        rw [sub_zero, hG0, sub_zero] at hG_h₀
        have h1 : (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ h₀)).card : ℝ) ≤
            g_max * h₀ + 2 * D := by
          have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hKS 0 ⟨le_rfl, zero_le_one⟩)
          linarith
        rw [inv_mul_le_iff₀ hn_pos] at h1
        exact hcard_cast.trans h1
      have hlen_lb : (n : ℝ) * (g_min * min (a - a') (b' - b) - 2 * D) ≤
          ((kL_hi.val - p.val + 1 : ℕ) : ℝ) := by
        have hsub_a'a : Finset.univ.filter (fun r : Fin n ↦ a' < xs r ∧ xs r ≤ a) ⊆
            Finset.Icc p kL_hi := fun r hr ↦ by
          have hr_mem : a' < xs r ∧ xs r ≤ a := (Finset.mem_filter.mp hr).2
          rw [Finset.mem_Icc]
          refine ⟨?_, ?_⟩
          · by_contra hlt; push Not at hlt
            have : xs r ≤ xs p := hxs_mono (Fin.le_def.mpr (by omega))
            linarith [hr_mem.1]
          · exact le_trans (hk_ge r (hr_mem.2.trans hu.1)) hk_le_khi
        have hbij : (Finset.univ.filter (fun r : Fin n ↦ a' < xs r ∧ xs r ≤ a)).card =
            (Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card :=
          Finset.card_bij (fun r _ ↦ σ r)
            (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ heq ↦ σ.injective heq)
            (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
        have hcard_le : ((Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card : ℝ) ≤
            ((kL_hi.val - p.val + 1 : ℕ) : ℝ) := by
          rw [← hbij]
          have hnat : (Finset.univ.filter (fun r : Fin n ↦ a' < xs r ∧ xs r ≤ a)).card ≤
              kL_hi.val - p.val + 1 :=
            (Finset.card_le_card hsub_a'a).trans_eq hcard_nat
          exact_mod_cast hnat
        have hmin : g_min * min (a - a') (b' - b) - 2 * D ≤ g_min * (a - a') - 2 * D := by
          gcongr; exact min_le_left _ _
        exact (mul_le_mul_of_nonneg_left hmin hn_pos.le).trans (hcard_a'a.trans hcard_le)
      rw [blockAvg_def, div_eq_inv_mul]
      have hlen_pos : (0 : ℝ) < (kL_hi.val - p.val + 1 : ℕ) := by positivity
      have hsum_rew : ∑ r ∈ Finset.Icc p kL_hi, f₀ (xs r) =
          ((kL_hi.val - p.val + 1 : ℕ) : ℝ) * f₀ (xs kL_hi) +
            ∑ r ∈ Finset.Icc p kL_hi, (f₀ (xs r) - f₀ (xs kL_hi)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard_nat, nsmul_eq_mul]; ring
      rw [hsum_rew, inv_mul_eq_div, div_le_iff₀ hlen_pos]
      have hdiff_le_rhs : ∑ r ∈ Finset.Icc p kL_hi, (f₀ (xs r) - f₀ (xs kL_hi)) ≤
          η_bd * ((kL_hi.val - p.val + 1 : ℕ) : ℝ) := by
        rcases hη_cond with hη_gen | ⟨m_slope, hm_slope, hf₀_strict, hstrict_den, hstrict_dom⟩
        · have hdiff_sum : ∑ r ∈ Finset.Icc p kL_hi, (f₀ (xs r) - f₀ (xs kL_hi)) ≤
              (B_bad.card : ℝ) * (2 * M_f₀) := by
            calc ∑ r ∈ Finset.Icc p kL_hi, (f₀ (xs r) - f₀ (xs kL_hi))
                ≤ ∑ r ∈ Finset.Icc p kL_hi, (if xs r < h₀ then 2 * M_f₀ else 0) := by
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  by_cases hrh₀ : xs r < h₀
                  · rw [ite_eq_left hrh₀]
                    have b1 := (abs_le.mp (hf₀_bound (xs r) (hx_mem (σ r)))).2
                    have b2 := (abs_le.mp (hf₀_bound (xs kL_hi) (hx_mem (σ kL_hi)))).1
                    linarith
                  · rw [ite_eq_right hrh₀]; push Not at hrh₀
                    have hr_mem := Finset.mem_Icc.mp hr
                    have hle := hf₀_int_mono
                      ⟨hrh₀, (hxs_mono hr_mem.2).trans (hkhi_mem.2.trans hh₀_hi)⟩
                      ⟨hrh₀.trans (hxs_mono hr_mem.2), hkhi_mem.2.trans hh₀_hi⟩
                      (hxs_mono hr_mem.2)
                    linarith
              _ = (B_bad.card : ℝ) * (2 * M_f₀) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have h1 : (B_bad.card : ℝ) * (2 * M_f₀) ≤
              ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀) :=
            mul_le_mul_of_nonneg_right hbad_le (by positivity)
          have h2 : ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀) ≤
              η_bd * ((n : ℝ) * (g_min * min (a - a') (b' - b) - 2 * D)) := by
            calc ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀)
                = (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) := by ring
              _ ≤ (n : ℝ) * (η_bd * (g_min * min (a - a') (b' - b) - 2 * D)) :=
                  mul_le_mul_of_nonneg_left hη_gen hn_pos.le
              _ = η_bd * ((n : ℝ) * (g_min * min (a - a') (b' - b) - 2 * D)) := by ring
          exact hdiff_sum.trans
            (h1.trans (h2.trans (mul_le_mul_of_nonneg_left hlen_lb hη_nn)))
        · let mid : ℝ := (a' + a) / 2
          let step : ℝ := m_slope * (min (a - a') (b' - b) / 2)
          let B_good : Finset (Fin n) :=
            Finset.univ.filter (fun r : Fin n ↦ a' < xs r ∧ xs r ≤ mid)
          have hgood_sub : B_good ⊆ Finset.Icc p kL_hi := fun r hr ↦ by
            have hr_mem : a' < xs r ∧ xs r ≤ mid := (Finset.mem_filter.mp hr).2
            rw [Finset.mem_Icc]
            refine ⟨?_, ?_⟩
            · by_contra hlt; push Not at hlt
              have : xs r ≤ xs p := hxs_mono (Fin.le_def.mpr (by omega))
              linarith [hr_mem.1]
            · have hmid_le_a : mid ≤ a := by dsimp [mid]; linarith
              exact le_trans (hk_ge r (hr_mem.2.trans (hmid_le_a.trans hu.1))) hk_le_khi
          have hgood_lb : (n : ℝ) * (g_min * (min (a - a') (b' - b) / 2) - 2 * D) ≤
              (B_good.card : ℝ) := by
            have hmid_mem : mid ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [ha_mem.2]⟩
            have hc := le_card_mem_Ioc_of_cdf_dist (X := x) (G := G) hn (by dsimp [mid]; linarith)
              (hKS a' ha'_mem) (hKS mid hmid_mem)
            have hbij : B_good.card =
                (Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ mid)).card :=
              Finset.card_bij (fun r _ ↦ σ r)
                (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
                (fun _ _ _ _ heq ↦ σ.injective heq)
                (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
            rw [hbij]
            have hG_mid := (hG_slope a' mid ha'0 (by dsimp [mid]; linarith) hmid_mem.2).1
            have hstep_ge : min (a - a') (b' - b) / 2 ≤ mid - a' := by
              have : min (a - a') (b' - b) ≤ a - a' := min_le_left _ _
              dsimp [mid]; linarith
            have hmin : g_min * (min (a - a') (b' - b) / 2) - 2 * D ≤
                G mid - G a' - 2 * D := by nlinarith
            exact (mul_le_mul_of_nonneg_left hmin hn_pos.le).trans hc
          have hdiff_sum : ∑ r ∈ Finset.Icc p kL_hi, (f₀ (xs r) - f₀ (xs kL_hi)) ≤
              (B_bad.card : ℝ) * (2 * M_f₀) - (B_good.card : ℝ) * step := by
            have hpt : ∀ r ∈ Finset.Icc p kL_hi,
                f₀ (xs r) - f₀ (xs kL_hi) ≤
                  (if xs r < h₀ then 2 * M_f₀ else 0) -
                    (if r ∈ B_good then step else 0) := by
              intro r hr
              by_cases hrh₀ : xs r < h₀
              · have hnot_good : r ∉ B_good := fun hg ↦ by
                  have h1 := (Finset.mem_filter.mp hg).2.1
                  linarith
                rw [ite_eq_left hrh₀, ite_eq_right hnot_good]
                have b1 := (abs_le.mp (hf₀_bound (xs r) (hx_mem (σ r)))).2
                have b2 := (abs_le.mp (hf₀_bound (xs kL_hi) (hx_mem (σ kL_hi)))).1
                linarith
              · rw [ite_eq_right hrh₀]; push Not at hrh₀
                by_cases hrg : r ∈ B_good
                · rw [ite_eq_left hrg]
                  have hg_mem := (Finset.mem_filter.mp hrg).2
                  have hr_ab' : xs r ∈ Set.Icc a' b' :=
                    ⟨hg_mem.1.le, hg_mem.2.trans (by dsimp [mid]; linarith)⟩
                  have hle_rk : xs r ≤ xs kL_hi := hxs_mono (Finset.mem_Icc.mp hr).2
                  have hsl := hf₀_strict (xs r) hr_ab' (xs kL_hi) hkhi_mem hle_rk
                  have hdist : min (a - a') (b' - b) / 2 ≤ xs kL_hi - xs r := by
                    have : min (a - a') (b' - b) ≤ a - a' := min_le_left _ _
                    dsimp [mid] at hg_mem; linarith [hu.1, hu_le_khi]
                  have hstep_le : step ≤ m_slope * (xs kL_hi - xs r) :=
                    mul_le_mul_of_nonneg_left hdist hm_slope.le
                  linarith
                · rw [ite_eq_right hrg]
                  have hr_mem := Finset.mem_Icc.mp hr
                  have hle := hf₀_int_mono
                    ⟨hrh₀, (hxs_mono hr_mem.2).trans (hkhi_mem.2.trans hh₀_hi)⟩
                    ⟨hrh₀.trans (hxs_mono hr_mem.2), hkhi_mem.2.trans hh₀_hi⟩
                    (hxs_mono hr_mem.2)
                  linarith
            calc ∑ r ∈ Finset.Icc p kL_hi, (f₀ (xs r) - f₀ (xs kL_hi))
                ≤ ∑ r ∈ Finset.Icc p kL_hi,
                    ((if xs r < h₀ then 2 * M_f₀ else 0) - (if r ∈ B_good then step else 0)) :=
                  Finset.sum_le_sum hpt
              _ = (∑ r ∈ Finset.Icc p kL_hi, (if xs r < h₀ then 2 * M_f₀ else 0)) -
                    (∑ r ∈ Finset.Icc p kL_hi, (if r ∈ B_good then step else 0)) := by
                  rw [Finset.sum_sub_distrib]
              _ = (B_bad.card : ℝ) * (2 * M_f₀) - (B_good.card : ℝ) * step := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                    ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.inter_eq_right.mpr hgood_sub, Finset.sum_const, nsmul_eq_mul]
          have hstep_nn : 0 ≤ step := by
            have : 0 ≤ min (a - a') (b' - b) := le_min (by linarith) (by linarith)
            dsimp [step]; positivity
          have hneg : (B_bad.card : ℝ) * (2 * M_f₀) - (B_good.card : ℝ) * step ≤ 0 := by
            have h1 : (B_bad.card : ℝ) * (2 * M_f₀) ≤
                (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) := by
              calc (B_bad.card : ℝ) * (2 * M_f₀)
                  ≤ ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀) :=
                    mul_le_mul_of_nonneg_right hbad_le (by positivity)
                _ = (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) := by ring
            have h2 : (n : ℝ) * ((g_min * (min (a - a') (b' - b) / 2) - 2 * D) * step) ≤
                (B_good.card : ℝ) * step := by
              calc (n : ℝ) * ((g_min * (min (a - a') (b' - b) / 2) - 2 * D) * step)
                  = ((n : ℝ) * (g_min * (min (a - a') (b' - b) / 2) - 2 * D)) * step := by ring
                _ ≤ (B_good.card : ℝ) * step :=
                    mul_le_mul_of_nonneg_right hgood_lb hstep_nn
            have h3 : (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) ≤
                (n : ℝ) * ((g_min * (min (a - a') (b' - b) / 2) - 2 * D) * step) :=
              mul_le_mul_of_nonneg_left hstrict_dom hn_pos.le
            linarith
          have hrhs_nn : 0 ≤ η_bd * ((kL_hi.val - p.val + 1 : ℕ) : ℝ) := by positivity
          exact hdiff_sum.trans (hneg.trans hrhs_nn)
      nlinarith [mul_le_mul_of_nonneg_left hdiff_le_rhs (show (0 : ℝ) ≤ 1 by norm_num)]
  linarith

private lemma le_isotonicOrdered_of_interior_monotone {n L : ℕ} (hn : 0 < n)
    (x ε : Fin n → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' h₀ g_min g_max D M_f₀ δ η_bd : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hh₀_pos : 0 < h₀) (hh₀_lo : h₀ ≤ a' / 2) (hh₀_hi : b' ≤ 1 - h₀)
    (hg_min : 0 < g_min) (hMf₀ : 0 ≤ M_f₀) (hη_nn : 0 ≤ η_bd)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_int_mono : MonotoneOn f₀ (Set.Icc h₀ (1 - h₀)))
    (hf₀_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₀ u| ≤ M_f₀)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ)
    {u : ℝ} (hu : u ∈ Set.Icc a b)
    {k kL_lo : Fin n} (hk_le_u : x (Tuple.sort x k) ≤ u)
    (hklo_len : kL_lo.val = k.val - L) (hk_ge_L : L ≤ k.val)
    (hklo_le : kL_lo ≤ k) (hklo_mem : x (Tuple.sort x kL_lo) ∈ Set.Icc a' b')
    (hη_cond : (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
      η_bd * (g_min * min (a - a') (b' - b) - 2 * D) ∨
      ∃ m_slope : ℝ, 0 < m_slope ∧
        (∀ v₁ ∈ Set.Icc a' b', ∀ v₂ ∈ Set.Icc a' b', v₁ ≤ v₂ →
          m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁) ∧
        0 < g_min * (min (a - a') (b' - b) / 2) - 2 * D ∧
        (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
          (g_min * (min (a - a') (b' - b) / 2) - 2 * D) *
            (m_slope * (min (a - a') (b' - b) / 2))) :
    f₀ (x (Tuple.sort x kL_lo)) - η_bd - δ ≤
      isotonicOrdered (fun j ↦ f₀ (x (Tuple.sort x j)) + (ε ∘ Tuple.sort x) j) k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set σ := Tuple.sort x
  set xs : Fin n → ℝ := fun j ↦ x (σ j)
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans hab.le), hbb'.le.trans hb'1⟩
  have hb'_mem : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans (hab.le.trans hbb'.le)), hb'1⟩
  have hcard_bb' : (n : ℝ) * (g_min * (b' - b) - 2 * D) ≤
      ((Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [(hG_slope b b' hb_mem.1 hbb'.le hb'1).1]) hn_pos.le).trans
      (le_card_mem_Ioc_of_cdf_dist hn hbb'.le (hKS b hb_mem) (hKS b' hb'_mem))
  rw [isotonicOrdered_def]
  refine Finset.le_inf' _ _ fun q hq ↦ ?_
  have hkq : k ≤ q := (Finset.mem_filter.mp hq).2
  refine (Finset.le_sup' (s := Finset.univ.filter (· ≤ k))
    (fun p ↦ blockAvg (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) p q)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklo_le⟩)).trans' ?_
  have hkloq : kL_lo ≤ q := le_trans hklo_le hkq
  have hlen : L ≤ q.val - kL_lo.val + 1 := by
    have : k.val ≤ q.val := hkq; omega
  have hcard_nat : (Finset.Icc kL_lo q).card = q.val - kL_lo.val + 1 := by
    rw [Fin.card_Icc]; have : kL_lo.val ≤ q.val := hkloq; omega
  have hsplit_avg : blockAvg (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) kL_lo q =
      blockAvg (fun j ↦ f₀ (xs j)) kL_lo q + blockAvg (ε ∘ σ) kL_lo q := by
    simp only [blockAvg_def, Finset.sum_add_distrib, add_div]
  rw [hsplit_avg]
  have hnoise_q : -δ ≤ blockAvg (ε ∘ σ) kL_lo q :=
    (abs_le.mp (hnoise kL_lo q hkloq hlen)).1
  have hsig_q : f₀ (xs kL_lo) - η_bd ≤ blockAvg (fun j ↦ f₀ (xs j)) kL_lo q := by
    by_cases hqh₀ : xs q ≤ 1 - h₀
    · have hge_all : ∀ r ∈ Finset.Icc kL_lo q, f₀ (xs kL_lo) ≤ f₀ (xs r) := fun r hr ↦ by
        have hr_mem := Finset.mem_Icc.mp hr
        refine hf₀_int_mono
          ⟨by linarith [hklo_mem.1], (hxs_mono hkloq).trans hqh₀⟩
          ⟨(by linarith [hklo_mem.1] : h₀ ≤ xs kL_lo).trans (hxs_mono hr_mem.1),
            (hxs_mono hr_mem.2).trans hqh₀⟩
          (hxs_mono hr_mem.1)
      have hsum_ge : ((q.val - kL_lo.val + 1 : ℕ) : ℝ) * f₀ (xs kL_lo) ≤
          ∑ r ∈ Finset.Icc kL_lo q, f₀ (xs r) := by
        calc ((q.val - kL_lo.val + 1 : ℕ) : ℝ) * f₀ (xs kL_lo)
            = ∑ _r ∈ Finset.Icc kL_lo q, f₀ (xs kL_lo) := by
              rw [Finset.sum_const, hcard_nat, nsmul_eq_mul]
          _ ≤ ∑ r ∈ Finset.Icc kL_lo q, f₀ (xs r) := Finset.sum_le_sum hge_all
      rw [blockAvg_def, div_eq_inv_mul]
      have hlen_pos : (0 : ℝ) < (q.val - kL_lo.val + 1 : ℕ) := by positivity
      calc f₀ (xs kL_lo) - η_bd ≤ f₀ (xs kL_lo) := by linarith
        _ = ((q.val - kL_lo.val + 1 : ℕ) : ℝ)⁻¹ *
              (((q.val - kL_lo.val + 1 : ℕ) : ℝ) * f₀ (xs kL_lo)) :=
            (inv_mul_cancel_left₀ hlen_pos.ne' _).symm
        _ ≤ ((q.val - kL_lo.val + 1 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.Icc kL_lo q, f₀ (xs r) :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hlen_pos.le)
    · push Not at hqh₀
      let B_bad : Finset (Fin n) := (Finset.Icc kL_lo q).filter (fun r : Fin n ↦ 1 - h₀ < xs r)
      have hbad_le : (B_bad.card : ℝ) ≤ (n : ℝ) * (g_max * h₀ + 2 * D) := by
        have hsub_h₀ : B_bad ⊆ Finset.univ.filter (fun r : Fin n ↦ 1 - h₀ < xs r ∧ xs r ≤ 1) :=
          fun r hr ↦ by
            have hhr : 1 - h₀ < xs r := (Finset.mem_filter.mp hr).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhr, (hx_mem _).2⟩
        have hbij : (Finset.univ.filter (fun r : Fin n ↦ 1 - h₀ < xs r ∧ xs r ≤ 1)).card =
            (Finset.univ.filter (fun i : Fin n ↦ 1 - h₀ < x i ∧ x i ≤ 1)).card :=
          Finset.card_bij (fun r _ ↦ σ r)
            (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ heq ↦ σ.injective heq)
            (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
        have hcard_cast : (B_bad.card : ℝ) ≤
            ((Finset.univ.filter (fun i : Fin n ↦ 1 - h₀ < x i ∧ x i ≤ 1)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_h₀).trans_eq hbij
        have hmem1 : 1 - h₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hc := card_mem_Ioc_le_of_cdf_dist (X := x) (G := G) hn (by linarith)
          (hKS (1 - h₀) hmem1) (hKS 1 ⟨zero_le_one, le_rfl⟩)
        have hG_hi := (hG_slope (1 - h₀) 1 (by linarith) (by linarith) le_rfl).2
        have hdiff : 1 - (1 - h₀) = h₀ := by ring
        rw [hdiff] at hG_hi
        exact hcard_cast.trans (hc.trans (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le))
      have hlen_lb : (n : ℝ) * (g_min * min (a - a') (b' - b) - 2 * D) ≤
          ((q.val - kL_lo.val + 1 : ℕ) : ℝ) := by
        have hsub_bb' : Finset.univ.filter (fun r : Fin n ↦ b < xs r ∧ xs r ≤ b') ⊆
            Finset.Icc kL_lo q := fun r hr ↦ by
          have hr_mem : b < xs r ∧ xs r ≤ b' := (Finset.mem_filter.mp hr).2
          rw [Finset.mem_Icc]
          refine ⟨le_trans hklo_le ?_, ?_⟩
          · by_contra hlt; push Not at hlt
            have : xs r ≤ xs k := hxs_mono (Fin.le_def.mpr (by omega))
            linarith [hr_mem.1, hk_le_u, hu.2]
          · by_contra hlt; push Not at hlt
            have : xs q ≤ xs r := hxs_mono (Fin.le_def.mpr (by omega))
            linarith [hr_mem.2, hqh₀]
        have hbij : (Finset.univ.filter (fun r : Fin n ↦ b < xs r ∧ xs r ≤ b')).card =
            (Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card :=
          Finset.card_bij (fun r _ ↦ σ r)
            (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ heq ↦ σ.injective heq)
            (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
        have hcard_le : ((Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card : ℝ) ≤
            ((q.val - kL_lo.val + 1 : ℕ) : ℝ) := by
          rw [← hbij]
          have hnat : (Finset.univ.filter (fun r : Fin n ↦ b < xs r ∧ xs r ≤ b')).card ≤
              q.val - kL_lo.val + 1 :=
            (Finset.card_le_card hsub_bb').trans_eq hcard_nat
          exact_mod_cast hnat
        have hmin : g_min * min (a - a') (b' - b) - 2 * D ≤ g_min * (b' - b) - 2 * D := by
          gcongr; exact min_le_right _ _
        exact (mul_le_mul_of_nonneg_left hmin hn_pos.le).trans (hcard_bb'.trans hcard_le)
      rw [blockAvg_def, div_eq_inv_mul]
      have hlen_pos : (0 : ℝ) < (q.val - kL_lo.val + 1 : ℕ) := by positivity
      have hsum_rew : ∑ r ∈ Finset.Icc kL_lo q, f₀ (xs r) =
          ((q.val - kL_lo.val + 1 : ℕ) : ℝ) * f₀ (xs kL_lo) -
            ∑ r ∈ Finset.Icc kL_lo q, (f₀ (xs kL_lo) - f₀ (xs r)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard_nat, nsmul_eq_mul]; ring
      rw [hsum_rew, inv_mul_eq_div, le_div_iff₀ hlen_pos]
      have hdiff_le_rhs : ∑ r ∈ Finset.Icc kL_lo q, (f₀ (xs kL_lo) - f₀ (xs r)) ≤
          η_bd * ((q.val - kL_lo.val + 1 : ℕ) : ℝ) := by
        rcases hη_cond with hη_gen | ⟨m_slope, hm_slope, hf₀_strict, hstrict_den, hstrict_dom⟩
        · have hdiff_sum : ∑ r ∈ Finset.Icc kL_lo q, (f₀ (xs kL_lo) - f₀ (xs r)) ≤
              (B_bad.card : ℝ) * (2 * M_f₀) := by
            calc ∑ r ∈ Finset.Icc kL_lo q, (f₀ (xs kL_lo) - f₀ (xs r))
                ≤ ∑ r ∈ Finset.Icc kL_lo q, (if 1 - h₀ < xs r then 2 * M_f₀ else 0) := by
                  refine Finset.sum_le_sum fun r hr ↦ ?_
                  by_cases hrh₀ : 1 - h₀ < xs r
                  · rw [ite_eq_left hrh₀]
                    have b1 := (abs_le.mp (hf₀_bound (xs kL_lo) (hx_mem (σ kL_lo)))).2
                    have b2 := (abs_le.mp (hf₀_bound (xs r) (hx_mem (σ r)))).1
                    linarith
                  · rw [ite_eq_right hrh₀]; push Not at hrh₀
                    have hr_mem := Finset.mem_Icc.mp hr
                    have hge := hf₀_int_mono
                      ⟨by linarith [hklo_mem.1], (hxs_mono hr_mem.1).trans hrh₀⟩
                      ⟨(by linarith [hklo_mem.1] : h₀ ≤ xs kL_lo).trans (hxs_mono hr_mem.1), hrh₀⟩
                      (hxs_mono hr_mem.1)
                    linarith
              _ = (B_bad.card : ℝ) * (2 * M_f₀) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have h1 : (B_bad.card : ℝ) * (2 * M_f₀) ≤
              ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀) :=
            mul_le_mul_of_nonneg_right hbad_le (by positivity)
          have h2 : ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀) ≤
              η_bd * ((n : ℝ) * (g_min * min (a - a') (b' - b) - 2 * D)) := by
            calc ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀)
                = (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) := by ring
              _ ≤ (n : ℝ) * (η_bd * (g_min * min (a - a') (b' - b) - 2 * D)) :=
                  mul_le_mul_of_nonneg_left hη_gen hn_pos.le
              _ = η_bd * ((n : ℝ) * (g_min * min (a - a') (b' - b) - 2 * D)) := by ring
          exact hdiff_sum.trans
            (h1.trans (h2.trans (mul_le_mul_of_nonneg_left hlen_lb hη_nn)))
        · let mid : ℝ := (b + b') / 2
          let step : ℝ := m_slope * (min (a - a') (b' - b) / 2)
          let B_good : Finset (Fin n) :=
            Finset.univ.filter (fun r : Fin n ↦ mid < xs r ∧ xs r ≤ b')
          have hgood_sub : B_good ⊆ Finset.Icc kL_lo q := fun r hr ↦ by
            have hr_mem : mid < xs r ∧ xs r ≤ b' := (Finset.mem_filter.mp hr).2
            rw [Finset.mem_Icc]
            refine ⟨le_trans hklo_le ?_, ?_⟩
            · by_contra hlt; push Not at hlt
              have : xs r ≤ xs k := hxs_mono (Fin.le_def.mpr (by omega))
              have hb_lt_mid : b < mid := by dsimp [mid]; linarith
              linarith [hr_mem.1, hk_le_u, hu.2]
            · by_contra hlt; push Not at hlt
              have : xs q ≤ xs r := hxs_mono (Fin.le_def.mpr (by omega))
              linarith [hr_mem.2, hqh₀]
          have hgood_lb : (n : ℝ) * (g_min * (min (a - a') (b' - b) / 2) - 2 * D) ≤
              (B_good.card : ℝ) := by
            have hmid_mem : mid ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by dsimp [mid]; linarith [hb_mem.1], by dsimp [mid]; linarith⟩
            have hc := le_card_mem_Ioc_of_cdf_dist (X := x) (G := G) hn (by dsimp [mid]; linarith)
              (hKS mid hmid_mem) (hKS b' hb'_mem)
            have hbij : B_good.card =
                (Finset.univ.filter (fun i : Fin n ↦ mid < x i ∧ x i ≤ b')).card :=
              Finset.card_bij (fun r _ ↦ σ r)
                (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
                (fun _ _ _ _ heq ↦ σ.injective heq)
                (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
            rw [hbij]
            have hG_mid := (hG_slope mid b' hmid_mem.1 (by dsimp [mid]; linarith) hb'1).1
            have hstep_ge : min (a - a') (b' - b) / 2 ≤ b' - mid := by
              have : min (a - a') (b' - b) ≤ b' - b := min_le_right _ _
              dsimp [mid]; linarith
            have hmin : g_min * (min (a - a') (b' - b) / 2) - 2 * D ≤
                G b' - G mid - 2 * D := by nlinarith
            exact (mul_le_mul_of_nonneg_left hmin hn_pos.le).trans hc
          have hdiff_sum : ∑ r ∈ Finset.Icc kL_lo q, (f₀ (xs kL_lo) - f₀ (xs r)) ≤
              (B_bad.card : ℝ) * (2 * M_f₀) - (B_good.card : ℝ) * step := by
            have hpt : ∀ r ∈ Finset.Icc kL_lo q,
                f₀ (xs kL_lo) - f₀ (xs r) ≤
                  (if 1 - h₀ < xs r then 2 * M_f₀ else 0) -
                    (if r ∈ B_good then step else 0) := by
              intro r hr
              by_cases hrh₀ : 1 - h₀ < xs r
              · have hnot_good : r ∉ B_good := fun hg ↦ by
                  have h2 := (Finset.mem_filter.mp hg).2.2
                  linarith
                rw [ite_eq_left hrh₀, ite_eq_right hnot_good]
                have b1 := (abs_le.mp (hf₀_bound (xs kL_lo) (hx_mem (σ kL_lo)))).2
                have b2 := (abs_le.mp (hf₀_bound (xs r) (hx_mem (σ r)))).1
                linarith
              · rw [ite_eq_right hrh₀]; push Not at hrh₀
                by_cases hrg : r ∈ B_good
                · rw [ite_eq_left hrg]
                  have hg_mem := (Finset.mem_filter.mp hrg).2
                  have hr_ab' : xs r ∈ Set.Icc a' b' :=
                    ⟨(by dsimp [mid]; linarith : a' ≤ mid).trans hg_mem.1.le, hg_mem.2⟩
                  have hle_kr : xs kL_lo ≤ xs r := hxs_mono (Finset.mem_Icc.mp hr).1
                  have hsl := hf₀_strict (xs kL_lo) hklo_mem (xs r) hr_ab' hle_kr
                  have hdist : min (a - a') (b' - b) / 2 ≤ xs r - xs kL_lo := by
                    have : min (a - a') (b' - b) ≤ b' - b := min_le_right _ _
                    dsimp [mid] at hg_mem; linarith [hu.2, hxs_mono hklo_le, hk_le_u]
                  have hstep_le : step ≤ m_slope * (xs r - xs kL_lo) :=
                    mul_le_mul_of_nonneg_left hdist hm_slope.le
                  linarith
                · rw [ite_eq_right hrg]
                  have hr_mem := Finset.mem_Icc.mp hr
                  have hge := hf₀_int_mono
                    ⟨by linarith [hklo_mem.1], (hxs_mono hr_mem.1).trans hrh₀⟩
                    ⟨(by linarith [hklo_mem.1] : h₀ ≤ xs kL_lo).trans (hxs_mono hr_mem.1), hrh₀⟩
                    (hxs_mono hr_mem.1)
                  linarith
            calc ∑ r ∈ Finset.Icc kL_lo q, (f₀ (xs kL_lo) - f₀ (xs r))
                ≤ ∑ r ∈ Finset.Icc kL_lo q,
                    ((if 1 - h₀ < xs r then 2 * M_f₀ else 0) - (if r ∈ B_good then step else 0)) :=
                  Finset.sum_le_sum hpt
              _ = (∑ r ∈ Finset.Icc kL_lo q, (if 1 - h₀ < xs r then 2 * M_f₀ else 0)) -
                    (∑ r ∈ Finset.Icc kL_lo q, (if r ∈ B_good then step else 0)) := by
                  rw [Finset.sum_sub_distrib]
              _ = (B_bad.card : ℝ) * (2 * M_f₀) - (B_good.card : ℝ) * step := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                    ← Finset.sum_filter, Finset.filter_mem_eq_inter,
                    Finset.inter_eq_right.mpr hgood_sub, Finset.sum_const, nsmul_eq_mul]
          have hstep_nn : 0 ≤ step := by
            have : 0 ≤ min (a - a') (b' - b) := le_min (by linarith) (by linarith)
            dsimp [step]; positivity
          have hneg : (B_bad.card : ℝ) * (2 * M_f₀) - (B_good.card : ℝ) * step ≤ 0 := by
            have h1 : (B_bad.card : ℝ) * (2 * M_f₀) ≤
                (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) := by
              calc (B_bad.card : ℝ) * (2 * M_f₀)
                  ≤ ((n : ℝ) * (g_max * h₀ + 2 * D)) * (2 * M_f₀) :=
                    mul_le_mul_of_nonneg_right hbad_le (by positivity)
                _ = (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) := by ring
            have h2 : (n : ℝ) * ((g_min * (min (a - a') (b' - b) / 2) - 2 * D) * step) ≤
                (B_good.card : ℝ) * step := by
              calc (n : ℝ) * ((g_min * (min (a - a') (b' - b) / 2) - 2 * D) * step)
                  = ((n : ℝ) * (g_min * (min (a - a') (b' - b) / 2) - 2 * D)) * step := by ring
                _ ≤ (B_good.card : ℝ) * step :=
                    mul_le_mul_of_nonneg_right hgood_lb hstep_nn
            have h3 : (n : ℝ) * ((g_max * h₀ + 2 * D) * (2 * M_f₀)) ≤
                (n : ℝ) * ((g_min * (min (a - a') (b' - b) / 2) - 2 * D) * step) :=
              mul_le_mul_of_nonneg_left hstrict_dom hn_pos.le
            linarith
          have hrhs_nn : 0 ≤ η_bd * ((q.val - kL_lo.val + 1 : ℕ) : ℝ) := by positivity
          exact hdiff_sum.trans (hneg.trans hrhs_nn)
      nlinarith [mul_le_mul_of_nonneg_left hdiff_le_rhs (show (0 : ℝ) ≤ 1 by norm_num)]
  linarith

private lemma sup_isotonicStepFun_sub_le_of_interior_monotone_aux {n L : ℕ}
    (hn : 0 < n) (hL : 0 < L)
    (x ε : Fin n → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' h₀ g_min g_max D L_f M_f₀ δ η_bd : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hh₀_pos : 0 < h₀) (hh₀_lo : h₀ ≤ a' / 2) (hh₀_hi : b' ≤ 1 - h₀)
    (hg_min : 0 < g_min) (hLf : 0 ≤ L_f) (hMf₀ : 0 ≤ M_f₀) (hη_nn : 0 ≤ η_bd)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_int_mono : MonotoneOn f₀ (Set.Icc h₀ (1 - h₀)))
    (hf₀_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₀ u| ≤ M_f₀)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    (hG0 : G 0 = 0)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hmargin : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * min (a - a') (b' - b))
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ)
    (hη_cond : (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
      η_bd * (g_min * min (a - a') (b' - b) - 2 * D) ∨
      ∃ m_slope : ℝ, 0 < m_slope ∧
        (∀ v₁ ∈ Set.Icc a' b', ∀ v₂ ∈ Set.Icc a' b', v₁ ≤ v₂ →
          m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁) ∧
        0 < g_min * (min (a - a') (b' - b) / 2) - 2 * D ∧
        (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
          (g_min * (min (a - a') (b' - b) / 2) - 2 * D) *
            (m_slope * (min (a - a') (b' - b) / 2))) :
    ∀ u ∈ Set.Icc a b,
      |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u - f₀ u| ≤
        L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) + η_bd + δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set σ := Tuple.sort x
  set xs : Fin n → ℝ := fun k ↦ x (σ k)
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans ha'a.le, hab.le.trans (hbb'.le.trans hb'1)⟩
  have ha'_mem : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0, ha'a.le.trans (hab.le.trans (hbb'.le.trans hb'1))⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans hab.le), hbb'.le.trans hb'1⟩
  have hb'_mem : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans (hab.le.trans hbb'.le)), hb'1⟩
  have hm1 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * (a - a') :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left (min_le_left _ _) hg_min.le)
  have hm2 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * (b' - b) :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left (min_le_right _ _) hg_min.le)
  have hcard_a'a : (n : ℝ) * (g_min * (a - a') - 2 * D) ≤
      ((Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [(hG_slope a' a ha'0 ha'a.le ha_mem.2).1]) hn_pos.le).trans
      (le_card_mem_Ioc_of_cdf_dist hn ha'a.le (hKS a' ha'_mem) (hKS a ha_mem))
  have hcard_bb' : (n : ℝ) * (g_min * (b' - b) - 2 * D) ≤
      ((Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (by linarith [(hG_slope b b' hb_mem.1 hbb'.le hb'1).1]) hn_pos.le).trans
      (le_card_mem_Ioc_of_cdf_dist hn hbb'.le (hKS b hb_mem) (hKS b' hb'_mem))
  have hcard_a : L + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card := by
    have hIoc_le : ((Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun i hi ↦ by
        have hhi : a' < x i ∧ x i ≤ a := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi.2⟩
    have hreal : ((L + 1 : ℕ) : ℝ) < ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card : ℝ) := by
      have : ((L + 1 : ℕ) : ℝ) < (n : ℝ) * (g_min * (a - a') - 2 * D) := by
        have hpos : ((L + 1 : ℕ) : ℝ) / (n : ℝ) < g_min * (a - a') - 2 * D := by linarith
        rwa [div_lt_iff₀ hn_pos, mul_comm] at hpos
      linarith
    exact le_of_lt (by exact_mod_cast hreal)
  have hcard_b : L + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ b < x i)).card := by
    have hIoc_le : ((Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin n ↦ b < x i)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun i hi ↦ by
        have hhi : b < x i ∧ x i ≤ b' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi.1⟩
    have hreal : ((L + 1 : ℕ) : ℝ) < ((Finset.univ.filter (fun i : Fin n ↦ b < x i)).card : ℝ) := by
      have : ((L + 1 : ℕ) : ℝ) < (n : ℝ) * (g_min * (b' - b) - 2 * D) := by
        have hpos : ((L + 1 : ℕ) : ℝ) / (n : ℝ) < g_min * (b' - b) - 2 * D := by linarith
        rwa [div_lt_iff₀ hn_pos, mul_comm] at hpos
      linarith
    exact le_of_lt (by exact_mod_cast hreal)
  intro u hu
  have hu_ab' : u ∈ Set.Icc a' b' := ⟨ha'a.le.trans hu.1, hu.2.trans hbb'.le⟩
  set S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ xs k ≤ u)
  have hS_card_lb : L + 1 ≤ S.card := by
    have hbij : S.card = (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card :=
      Finset.card_bij (fun k _ ↦ σ k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
    rw [hbij]
    exact hcard_a.trans (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hu.1⟩)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let k : Fin n := S.max' hS_ne
  have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
  have hxsk_le : xs k ≤ u := (Finset.mem_filter.mp hk_mem).2
  have hk_ge_L : L ≤ k.val := by
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le (Finset.le_max' S j hj)⟩
    have hcard_lt : (Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card ≤ k.val + 1 := by
      have hle : (Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card ≤
          (Finset.range (k.val + 1)).card :=
        Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      rwa [Finset.card_range] at hle
    have := hS_card_lb.trans ((Finset.card_le_card hsub).trans hcard_lt)
    omega
  have hk_add_L : k.val + L < n := by
    have hbij : (Finset.univ.filter (fun j : Fin n ↦ u < xs j)).card =
        (Finset.univ.filter (fun i : Fin n ↦ u < x i)).card :=
      Finset.card_bij (fun j _ ↦ σ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
    have hS_compl_lb : L + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ u < xs j)).card := by
      rw [hbij]
      exact hcard_b.trans (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hu.2 (Finset.mem_filter.mp hi).2⟩)
    have hsub_gt : Finset.univ.filter (fun j : Fin n ↦ u < xs j) ⊆
        Finset.univ.filter (fun j : Fin n ↦ k.val < j.val) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hle; push Not at hle
      linarith [hxs_mono (Fin.le_def.mpr hle), (Finset.mem_filter.mp hj).2]
    have hcard_gt :
        (Finset.univ.filter (fun j : Fin n ↦ k.val < j.val)).card ≤ n - (k.val + 1) := by
      have hle : (Finset.univ.filter (fun j : Fin n ↦ k.val < j.val)).card ≤
          (Finset.Ico (k.val + 1) n).card :=
        Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      rwa [Nat.card_Ico] at hle
    have := hS_compl_lb.trans ((Finset.card_le_card hsub_gt).trans hcard_gt)
    omega
  let k1 : Fin n := ⟨k.val + 1, by omega⟩
  let kL_lo : Fin n := ⟨k.val - L, by omega⟩
  let kL_hi : Fin n := ⟨k.val + L, hk_add_L⟩
  have hu_lt_k1 : u < xs k1 := by
    by_contra hle; push Not at hle
    have := Finset.le_max' S k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change k.val + 1 ≤ k.val at this; omega
  have hklo_le : kL_lo ≤ k := Fin.le_def.mpr (by dsimp only [kL_lo]; omega)
  have hk_le_khi : k ≤ kL_hi := Fin.le_def.mpr (by dsimp only [kL_hi]; omega)
  have hk1_le_khi : k1 ≤ kL_hi := Fin.le_def.mpr (by dsimp only [k1, kL_hi]; omega)
  have hklo_le_k1 : kL_lo ≤ k1 := Fin.le_def.mpr (by dsimp only [kL_lo, k1]; omega)
  have hgap_lo : xs k1 - xs kL_lo ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hraw := order_stat_gap_le_of_cdf_slope hn hg_min hG_slope hx_mem hKS hklo_le_k1
    have hval : k1.val - kL_lo.val = L + 1 := by dsimp only [k1, kL_lo]; omega
    simpa only [xs, σ, hval] using hraw
  have hgap_hi : xs kL_hi - xs k ≤ (((L : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hraw := order_stat_gap_le_of_cdf_slope hn hg_min hG_slope hx_mem hKS hk_le_khi
    have hval : kL_hi.val - k.val = L := by dsimp only [kL_hi]; omega
    simpa only [xs, σ, hval] using hraw
  have hu_sub_lo : u - xs kL_lo ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by linarith
  have hi_sub_u : xs kL_hi - u ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hL_le : (L : ℝ) / (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) / (n : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ L
    have hdiv : ((L : ℝ) / (n : ℝ) + 2 * D) / g_min ≤
        (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by gcongr
    linarith
  have hklo_mem : xs kL_lo ∈ Set.Icc a' b' :=
    ⟨by have h1 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min < a - a' := by
          rw [div_lt_iff₀ hg_min]; linarith [hm1]
        linarith [hu.1],
      (hxs_mono hklo_le).trans (hxsk_le.trans (hu.2.trans hbb'.le))⟩
  have hkhi_mem : xs kL_hi ∈ Set.Icc a' b' :=
    ⟨(ha'a.le.trans hu.1).trans (hu_lt_k1.le.trans (hxs_mono hk1_le_khi)),
      by have h2 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min < b' - b := by
           rw [div_lt_iff₀ hg_min]; linarith [hm2]
         linarith [hu.2]⟩
  have hstep_eq : isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u =
      isotonicOrdered (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) k := by
    rw [isotonicStepFun_def, dite_eq_left hn, dite_eq_left hS_ne]
    exact le_antisymm
      (Finset.sup'_le _ _ fun j hj ↦ monotone_isotonicOrdered _ (Finset.le_max' S j hj))
      (Finset.le_sup' _ hk_mem)
  have hub_iso := isotonicOrdered_le_of_interior_monotone hn x ε ha'0 ha'a hab hbb' hb'1
    hh₀_pos hh₀_lo hh₀_hi hg_min hMf₀ hη_nn hx_mem hf₀_int_mono hf₀_bound hG0 hG_slope hKS hnoise
    hu (fun r hr ↦ Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
    rfl hk_le_khi (hu_lt_k1.le.trans (hxs_mono hk1_le_khi)) hkhi_mem hη_cond
  have hlb_iso := le_isotonicOrdered_of_interior_monotone hn x ε ha'0 ha'a hab hbb' hb'1
    hh₀_pos hh₀_lo hh₀_hi hg_min hMf₀ hη_nn hx_mem hf₀_int_mono hf₀_bound hG_slope hKS hnoise
    hu hxsk_le rfl hk_ge_L hklo_le hklo_mem hη_cond
  have hf_hi : f₀ (xs kL_hi) - f₀ u ≤
      L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) := by
    have hlip := hf₀_lip (xs kL_hi) hkhi_mem u hu_ab'
    rw [abs_of_nonneg (sub_nonneg.mpr (hu_lt_k1.le.trans (hxs_mono hk1_le_khi)))] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hi_sub_u hLf))
  have hf_lo : f₀ u - f₀ (xs kL_lo) ≤
      L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) := by
    have hlip := hf₀_lip u hu_ab' (xs kL_lo) hklo_mem
    rw [abs_of_nonneg (sub_nonneg.mpr ((hxs_mono hklo_le).trans hxsk_le))] at hlip
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hu_sub_lo hLf))
  rw [hstep_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Deterministic uniform isotonic sup-norm bound on $[a, b]$ when the signal $f_0$ is monotone
on $[h_0, 1 - h_0]$ (with $0 < h_0 \le a' / 2$ and $b' \le 1 - h_0$) and uniformly bounded
$|f_0(u)| \le M_{f_0}$ on $[0, 1]$. -/
theorem sup_isotonicStepFun_sub_le_of_interior_monotone {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x ε : Fin n → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' h₀ g_min g_max D L_f M_f₀ δ : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hh₀_pos : 0 < h₀) (hh₀_lo : h₀ ≤ a' / 2) (hh₀_hi : b' ≤ 1 - h₀)
    (hg_min : 0 < g_min) (hLf : 0 ≤ L_f) (hMf₀ : 0 ≤ M_f₀)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_int_mono : MonotoneOn f₀ (Set.Icc h₀ (1 - h₀)))
    (hf₀_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₀ u| ≤ M_f₀)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    (hG0 : G 0 = 0)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hmargin : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * min (a - a') (b' - b))
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ) :
    ∀ u ∈ Set.Icc a b,
      |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u - f₀ u| ≤
        L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) +
          ((g_max * h₀ + 2 * D) * (2 * M_f₀)) /
            (g_min * min (a - a') (b' - b) - 2 * D) + δ := by
  have hden_pos : 0 < g_min * min (a - a') (b' - b) - 2 * D := by
    have : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    linarith
  have hg_max_nn : 0 ≤ g_max := by
    have := hG_slope 0 1 le_rfl zero_le_one le_rfl; linarith
  have hD_nn : 0 ≤ D := le_trans (abs_nonneg _) (hKS 0 ⟨le_rfl, zero_le_one⟩)
  let η_bd : ℝ := ((g_max * h₀ + 2 * D) * (2 * M_f₀)) / (g_min * min (a - a') (b' - b) - 2 * D)
  have hη_nn : 0 ≤ η_bd := by dsimp only [η_bd]; positivity
  refine sup_isotonicStepFun_sub_le_of_interior_monotone_aux hn hL x ε ha'0 ha'a hab hbb' hb'1
    hh₀_pos hh₀_lo hh₀_hi hg_min hLf hMf₀ hη_nn hx_mem hf₀_int_mono hf₀_bound hf₀_lip
    hG0 hG_slope hKS hmargin hnoise (Or.inl ?_)
  rw [div_mul_cancel₀ _ hden_pos.ne']

/-- When $f_0$ additionally has positive lower slope $m_{\text{slope}} > 0$ on $[a', b']$ and
the boundary-mass bound $(g_{\max} h_0 + 2 D)(2 M_{f_0})$ is dominated by the interior slope gain
on $[a', (a'+a)/2]$ and $[(b+b')/2, b']$, the boundary offset vanishes ($\eta_{\text{bd}} = 0$). -/
theorem sup_isotonicStepFun_sub_le_of_interior_strict_monotone {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x ε : Fin n → ℝ) {f₀ G : ℝ → ℝ}
    {a b a' b' h₀ g_min g_max D L_f M_f₀ m_slope δ : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hh₀_pos : 0 < h₀) (hh₀_lo : h₀ ≤ a' / 2) (hh₀_hi : b' ≤ 1 - h₀)
    (hg_min : 0 < g_min) (hLf : 0 ≤ L_f) (hMf₀ : 0 ≤ M_f₀) (hm_slope : 0 < m_slope)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_int_mono : MonotoneOn f₀ (Set.Icc h₀ (1 - h₀)))
    (hf₀_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f₀ u| ≤ M_f₀)
    (hf₀_strict : ∀ v₁ ∈ Set.Icc a' b', ∀ v₂ ∈ Set.Icc a' b', v₁ ≤ v₂ →
      m_slope * (v₂ - v₁) ≤ f₀ v₂ - f₀ v₁)
    (hf₀_lip : ∀ u ∈ Set.Icc a' b', ∀ v ∈ Set.Icc a' b', |f₀ u - f₀ v| ≤ L_f * |u - v|)
    (hG0 : G 0 = 0)
    (hG_slope : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 →
      g_min * (v - u) ≤ G v - G u ∧ G v - G u ≤ g_max * (v - u))
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hmargin : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * min (a - a') (b' - b))
    (hstrict_den : 0 < g_min * (min (a - a') (b' - b) / 2) - 2 * D)
    (hstrict_dom : (g_max * h₀ + 2 * D) * (2 * M_f₀) ≤
      (g_min * (min (a - a') (b' - b) / 2) - 2 * D) * (m_slope * (min (a - a') (b' - b) / 2)))
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ) :
    ∀ u ∈ Set.Icc a b,
      |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u - f₀ u| ≤
        L_f * ((((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min) + δ := by
  intro u hu
  have h := sup_isotonicStepFun_sub_le_of_interior_monotone_aux hn hL x ε ha'0 ha'a hab hbb' hb'1
    hh₀_pos hh₀_lo hh₀_hi hg_min hLf hMf₀ le_rfl hx_mem hf₀_int_mono hf₀_bound hf₀_lip
    hG0 hG_slope hKS hmargin hnoise
    (Or.inr ⟨m_slope, hm_slope, hf₀_strict, hstrict_den, hstrict_dom⟩) u hu
  linarith

end PilotSlopeAndIsotonic

end Papers.arxiv_2303_17988
