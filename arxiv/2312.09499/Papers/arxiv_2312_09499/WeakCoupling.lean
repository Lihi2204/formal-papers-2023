module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09499.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
import PaperLib.Probability.ExtremeValue.GumbelScaling
import PaperLib.Probability.ExtremeValue.VonMises
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Threshold Asymptotics, Shifted CLT, and Single-Exceedance Coupling (Lemma 2.7)

Asymptotic tail rates `n (1 - F(u_n(x))) → -log G(x)`, threshold growth bounds
`|u_n(x)|^{1+ε} / √n → 0` across the Gumbel, Fréchet (`α > 2`), and reversed Weibull (`α > 0`)
domains of attraction, shifted partial-sum Central Limit Theorems, and single-exceedance coupling
swaps (Lemma 2.7) from Li and Tan (`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».tendsto_mul_one_sub_cdf_threshold`: Poisson-exponential tail limit
  `n (1 - F(u_n(x))) → -log (cdf G x)` when `0 < cdf G x`.
- `Papers.«arxiv-2312.09499».exists_rpow_threshold_div_sqrt_tendsto_zero`: growth bound
  `∃ ε > 0, |u_n(x)|^{1+ε} / √n → 0` and tail-ratio decay when `0 < cdf G x`.
- `Papers.«arxiv-2312.09499».tendsto_prob_partialSumRange_shift_gt`: Central Limit Theorem plus
  Slutsky perturbation for `(S_{1,n} + c_n) / √n`.
- `Papers.«arxiv-2312.09499».lemma_2_7_single_exceedance_swap`: Lemma 2.7 (`\label{eq2.1}`).

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Equation (`\label{Fact}`, lines 234–238): `tendsto_mul_one_sub_cdf_threshold`.
  - Lines 240–279: `exists_rpow_threshold_div_sqrt_tendsto_zero`,
    `tendsto_prob_partialSumRange_shift_gt`.
  - Lemma 2.7 (lines 204–211): `lemma_2_7_single_exceedance_swap`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

/-! ### 1. Tail Rate `n (1 - F(u_n(x))) → -log G(x)` and Threshold Growth Bounds -/

/-- A random variable with law `μ` under a probability measure forces `μ` to be a
probability measure. -/
theorem isProbabilityMeasure_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {μ : Measure α}
    (hX_meas : Measurable X) (hX_law : HasLaw X μ P) : IsProbabilityMeasure μ := ⟨by
  rw [← hX_law.map_eq, Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ⟩

/-- Under `InMaxDomainOfAttractionAlong μ G (fun n ↦ (a n)⁻¹) b` and `0 < cdf G x`,
`n * (1 - cdf μ (u_n(x))) → -log (cdf G x)` as `n → ∞` (Equation (`\label{Fact}`) of the paper). -/
theorem tendsto_mul_one_sub_cdf_threshold {μ G : Measure ℝ} [IsNonDegenerateLaw G] {a b : ℕ → ℝ}
    (hdoa : InMaxDomainOfAttractionAlong μ G (fun n ↦ (a n)⁻¹) b) {x : ℝ} (hx : 0 < cdf G x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μ (threshold a b n x)))
      atTop (𝓝 (-Real.log (cdf G x))) := by
  obtain ⟨_, hG_prob, _, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hdoa
  let _ : IsProbabilityMeasure G := hG_prob
  have hcont : ContinuousAt (cdf G) x := by
    obtain ⟨p, ⟨_, hG_eq⟩, _⟩ :=
      exists_unique_generalizedExtremeValueMeasure_of_inMaxDomainOfAttraction
        (inMaxDomainOfAttraction_iff.mpr ⟨fun n ↦ (a n)⁻¹, b, hdoa⟩)
    have hns : NullSingletonClass G := by rw [hG_eq]; infer_instance
    exact (MeasureTheory.Measure.continuous_cdf_of_noAtoms G).continuousAt
  refine ((tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf (fun n ↦ (a n)⁻¹) b hx).mp
    (hlim x hcont)).congr fun n ↦ ?_
  rw [threshold_def, add_comm]

/-- Helper for Gumbel right-infinite tails: if `rightEndpoint μ = ⊤` and
`HasDeHaanAuxiliaryTail μ h`, then `survivalFun μ u ≤ C * u ^ (-5)` for large `u`. -/
private lemma exists_survivalFun_le_rpow_neg_five_of_gumbel {μ : Measure ℝ}
    {h : ℝ → ℝ} (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    ∃ C > 0, ∃ U : ℝ, ∀ u ≥ U, survivalFun μ u ≤ C * u ^ (-5 : ℝ) := by
  obtain ⟨hh_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  obtain ⟨C₀, hC₀_pos, T₀, hbound⟩ := eventually_survivalFun_shift_div_le_pow htop hh 5
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hh_pos
  let x₀ : ℝ := max (max T₀ T₁) 1
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le (le_max_right _ 1)
  have hhx₀_pos : 0 < h x₀ := hT₁ x₀ ((le_max_right T₀ T₁).trans (le_max_left _ 1))
  have hSx₀_pos : 0 < survivalFun μ x₀ := survivalFun_pos_of_rightEndpoint_eq_top htop x₀
  let C : ℝ := survivalFun μ x₀ * C₀ * (2 * h x₀) ^ (5 : ℝ)
  refine ⟨C, by positivity, 2 * x₀, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := by linarith
  let s : ℝ := (u - x₀) / h x₀
  have hs_nn : 0 ≤ s := div_nonneg (by linarith) hhx₀_pos.le
  have hshift : x₀ + s * h x₀ = u := by
    dsimp only [s]; rw [div_mul_cancel₀ _ hhx₀_pos.ne']; ring
  have hb := hbound x₀ ((le_max_left T₀ T₁).trans (le_max_left _ 1)) s hs_nn
  rw [hshift, div_le_iff₀ hSx₀_pos] at hb
  have h1s_ge : u / (2 * h x₀) ≤ 1 + s := by
    have hsub : u / 2 ≤ u - x₀ := by linarith
    calc u / (2 * h x₀) = (u / 2) / h x₀ := by ring
      _ ≤ (u - x₀) / h x₀ := div_le_div_of_nonneg_right hsub hhx₀_pos.le
      _ ≤ 1 + s := by dsimp only [s]; linarith
  have hrpow_le : (1 + s) ^ (-(5 : ℕ) : ℝ) ≤ (u / (2 * h x₀)) ^ (-5 : ℝ) := by
    rw [show -((5 : ℕ) : ℝ) = (-5 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1s_ge (by norm_num)
  calc survivalFun μ u ≤ C₀ * (1 + s) ^ (-(5 : ℕ) : ℝ) * survivalFun μ x₀ := hb
    _ ≤ C₀ * (u / (2 * h x₀)) ^ (-5 : ℝ) * survivalFun μ x₀ := by gcongr
    _ = C * u ^ (-5 : ℝ) := by
        dsimp only [C]
        rw [Real.div_rpow hu_pos.le (by positivity), div_eq_mul_inv,
          show (-5 : ℝ) = -(5 : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          Real.rpow_neg (by positivity), inv_inv]
        ring

/-- Key threshold growth and upper-tail negligibility property in Lemma 2.7 (lines 240–279):
under `IsStandardIIDMaxDomain P X μ G a b` and `0 < cdf G x`, there exists `ε > 0` such that
`|u_n(x)|^{1 + ε} / √n → 0`, and if `rightEndpoint μ = ⊤`, then `u_n(x) → +∞` and
`survivalFun μ (u_n(x)^{1 + ε}) / survivalFun μ (u_n(x)) → 0`. -/
theorem exists_rpow_threshold_div_sqrt_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {x : ℝ} (hx : 0 < cdf G x) :
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun n : ℕ ↦ |threshold a b n x| ^ (1 + ε) / Real.sqrt (n : ℝ)) atTop (𝓝 0) ∧
      (rightEndpoint μ = ⊤ →
        Tendsto (threshold a b · x) atTop atTop ∧
        Tendsto (fun n : ℕ ↦
          survivalFun μ ((threshold a b n x) ^ (1 + ε)) / survivalFun μ (threshold a b n x))
          atTop (𝓝 0)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  have hdoa : InMaxDomainOfAttraction μ G :=
    inMaxDomainOfAttraction_iff.mpr ⟨fun n ↦ (a n)⁻¹, b, h.maxDomain⟩
  obtain ⟨_, _, _, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  have htail := tendsto_mul_one_sub_cdf_threshold h.maxDomain hx
  have h_un_top_of_htop : rightEndpoint μ = ⊤ → Tendsto (threshold a b · x) atTop atTop := by
    intro htop; refine tendsto_atTop.mpr fun M ↦ ?_
    have hSM : 0 < survivalFun μ M := survivalFun_pos_of_rightEndpoint_eq_top htop M
    have hS0 : Tendsto (fun n : ℕ ↦ survivalFun μ (threshold a b n x)) atTop (𝓝 0) := by
      have h1 := htail.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [mul_zero] at h1
      refine h1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_apply]; rw [← survivalFun_def]; field_simp [hn0]
    filter_upwards [(hS0.eventually (Iio_mem_nhds hSM))] with n hn
    by_contra! hle; exact hn.not_ge (antitone_survivalFun μ hle.le)
  have h_bdd_of_finite : rightEndpoint μ ≠ ⊤ → ∃ C : ℝ, ∀ n ≥ 1, |threshold a b n x| ≤ C := by
    intro hfin
    have hne_bot : rightEndpoint μ ≠ ⊥ := (bot_lt_rightEndpoint μ).ne'
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) := by
      cases hre : rightEndpoint μ with
      | bot => exact False.elim (hne_bot hre)
      | top => exact False.elim (hfin hre)
      | coe r => exact ⟨r, rfl⟩
    have h_upper : ∀ᶠ n in atTop, threshold a b n x ≤ x₀ + 1 := by
      rcases lt_or_ge (cdf G x) 1 with hlt1 | heq1
      · have hlog_pos : 0 < -Real.log (cdf G x) := neg_pos.mpr (Real.log_neg hx hlt1)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (htail.eventually (Ioo_mem_nhds
          (show -Real.log (cdf G x) / 2 < -Real.log (cdf G x) by linarith)
          (lt_add_one (-Real.log (cdf G x)))))
        refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hpos_surv : 0 < survivalFun μ (threshold a b n x) := by
          rw [survivalFun_def]
          exact pos_of_mul_pos_right
            (lt_trans (half_pos hlog_pos) (hN n ((le_max_left N 1).trans hn)).1) hn_pos.le
        have hlt_ep : (threshold a b n x : EReal) < rightEndpoint μ :=
          (coe_lt_rightEndpoint_iff μ).mpr (survivalFun_pos_iff_cdf_lt_one.mp hpos_surv)
        rw [hx₀, EReal.coe_lt_coe_iff] at hlt_ep; linarith
      · rcases h.admissibleEVD with rfl | ⟨α, _, rfl⟩ | ⟨α, hα, rfl⟩
        · exfalso; rw [cdf_stdGumbelMeasure] at heq1
          exact heq1.not_gt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _)))
        · exfalso; rw [cdf_frechetMeasure (by linarith)] at heq1
          split_ifs at heq1 with hx0
          · exact heq1.not_gt
              (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos hx0 _)))
          · linarith
        · have h_un_neg : ∀ z : ℝ, z < 0 → Tendsto (threshold a b · z) atTop (𝓝 x₀) := by
            intro z hz
            have hite : (if z < 0 then Real.exp (-(-z) ^ α) else 1) = Real.exp (-(-z) ^ α) :=
              ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)
            have hlim_z := tendsto_mul_one_sub_cdf_threshold h.maxDomain (x := z) (by
              rw [cdf_reversedWeibullMeasure hα, hite]; exact Real.exp_pos _)
            rw [cdf_reversedWeibullMeasure hα, hite, Real.log_exp, neg_neg] at hlim_z
            have hzα_pos : 0 < (-z) ^ α := Real.rpow_pos_of_pos (neg_pos.mpr hz) α
            have h_lt_x0 : ∀ᶠ n in atTop, threshold a b n z < x₀ := by
              obtain ⟨N, hN⟩ := eventually_atTop.mp
                (hlim_z.eventually (Ioi_mem_nhds (half_lt_self hzα_pos)))
              filter_upwards [eventually_ge_atTop (max N 1)] with n hn
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
              have hpos_s : 0 < survivalFun μ (threshold a b n z) := by
                rw [survivalFun_def]
                exact pos_of_mul_pos_right
                  (lt_trans (half_pos hzα_pos) (hN n ((le_max_left N 1).trans hn))) hn_pos.le
              exact EReal.coe_lt_coe_iff.mp (hx₀ ▸ (coe_lt_rightEndpoint_iff μ).mpr
                (survivalFun_pos_iff_cdf_lt_one.mp hpos_s))
            refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
            · by_cases hcx : c < x₀
              · have hSc : 0 < survivalFun μ c := survivalFun_pos_iff_cdf_lt_one.mpr
                  ((coe_lt_rightEndpoint_iff μ).mp (hx₀ ▸ EReal.coe_lt_coe_iff.mpr hcx))
                have hS0 : Tendsto (fun n : ℕ ↦ survivalFun μ (threshold a b n z)) atTop (𝓝 0) := by
                  simpa using (hlim_z.mul (tendsto_inv_atTop_zero.comp
                    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
                    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
                      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                      dsimp only [Function.comp_apply]; rw [← survivalFun_def]; field_simp [hn0]⟩)
                filter_upwards [hS0.eventually (Iio_mem_nhds hSc)] with n hn
                by_contra! hle; exact hn.not_ge (antitone_survivalFun μ hle)
              · filter_upwards [h_lt_x0] with n hn; linarith
            · filter_upwards [h_lt_x0] with n hn; linarith
          have h_un_x : Tendsto (threshold a b · x) atTop (𝓝 x₀) := by
            have hlin : Tendsto (fun n ↦ threshold a b n (-1) + (x + 1) *
                (threshold a b n (-1) - threshold a b n (-2)))
                atTop (𝓝 (x₀ + (x + 1) * (x₀ - x₀))) :=
              (h_un_neg (-1) (by norm_num)).add (tendsto_const_nhds.mul
                ((h_un_neg (-1) (by norm_num)).sub (h_un_neg (-2) (by norm_num))))
            rw [sub_self, mul_zero, add_zero] at hlin
            refine hlin.congr fun n ↦ ?_; simp only [threshold_def]; ring
          filter_upwards [h_un_x.eventually (Iio_mem_nhds (by linarith : x₀ < x₀ + 1))] with n hn
          exact hn.le
    have h_lower : ∃ z : ℝ, ∀ᶠ n in atTop, z ≤ threshold a b n x := by
      obtain ⟨z, _, hz_lt1⟩ := isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mp h.nonDegenerate
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (cdf_nonneg μ z) hz_lt1).eventually
          (Iio_mem_nhds (show (0 : ℝ) < cdf G x / 2 by linarith))).and
          ((hlim x (h.admissibleEVD.continuous_cdf.continuousAt)).eventually
            (Ioi_mem_nhds (show cdf G x / 2 < cdf G x by linarith))))
      refine ⟨z, eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩⟩
      have h1 := (hN n ((le_max_left N 1).trans hn)).1
      have h2 := (hN n ((le_max_left N 1).trans hn)).2
      by_contra! hlt
      have hpow_le := pow_le_pow_left₀ (cdf_nonneg μ _) (monotone_cdf μ hlt.le) n
      rw [threshold_def, add_comm] at hpow_le; linarith
    obtain ⟨z, h_low⟩ := h_lower
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h_upper.and h_low)
    let M₀ := max N₀ 1
    let C : ℝ := max (max |z| |x₀ + 1|) (∑ n ∈ Finset.range M₀, |threshold a b n x|)
    refine ⟨C, fun n _ ↦ ?_⟩
    by_cases hle : M₀ ≤ n
    · obtain ⟨hu1, hl1⟩ := hN₀ n ((le_max_left N₀ 1).trans hle)
      have habs : |threshold a b n x| ≤ max |z| |x₀ + 1| := by
        rw [abs_le]; constructor <;>
          linarith [neg_abs_le z, le_abs_self (x₀ + 1), le_max_left |z| |x₀ + 1|,
            le_max_right |z| |x₀ + 1|]
      exact habs.trans (le_max_left _ _)
    · push Not at hle
      exact (Finset.single_le_sum (f := fun m ↦ |threshold a b m x|)
        (fun m _ ↦ abs_nonneg _) (Finset.mem_range.mpr hle)).trans (le_max_right _ _)
  have h_surv_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (threshold a b n x))
      atTop (𝓝 (-Real.log (cdf G x))) := htail.congr fun n ↦ by rw [survivalFun_def]
  by_cases htop : rightEndpoint μ = ⊤
  · have hun_top := h_un_top_of_htop htop
    have h_poly_growth : ∀ {γ C₀ U ε : ℝ}, 0 < γ → 0 < C₀ → 0 < ε → (1 + ε) / γ < 1 / 2 →
        0 < -Real.log (cdf G x) → (∀ u ≥ U, survivalFun μ u ≤ C₀ * u ^ (-γ)) →
        Tendsto (fun n : ℕ ↦ |threshold a b n x| ^ (1 + ε) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      intro γ C₀ U ε hγ_pos hC₀_pos hε_pos hexp_lt hlog_pos hU
      let c_low : ℝ := -Real.log (cdf G x) / 2
      have hc_low_pos : 0 < c_low := half_pos hlog_pos
      obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
        (h_surv_tendsto.eventually (Ioi_mem_nhds (half_lt_self hlog_pos)))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hun_top.eventually (eventually_ge_atTop (max U 1)))
      let K : ℝ := (C₀ / c_low) ^ ((1 + ε) / γ)
      have hdom : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ ((1 + ε) / γ - 1 / 2)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun z : ℝ ↦ z ^ ((1 + ε) / γ - 1 / 2)) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr (sub_neg.mpr hexp_lt))
        simpa using (h0.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨max (max B₀ N₁) 1, fun n hn ↦ ?_⟩) hdom
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hu_ge : max U 1 ≤ threshold a b n x :=
        hN₁ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
      have hu_pos : 0 < threshold a b n x := zero_lt_one.trans_le ((le_max_right U 1).trans hu_ge)
      have hlow_n : c_low ≤ (n : ℝ) * (C₀ * (threshold a b n x) ^ (-γ)) :=
        (hB₀ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))).le.trans
          (mul_le_mul_of_nonneg_left (hU _ ((le_max_left U 1).trans hu_ge)) hn_pos.le)
      have huγ_le : (threshold a b n x) ^ γ ≤ (C₀ / c_low) * (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hc_low_pos]
        have hpow : (threshold a b n x) ^ (-γ) * (threshold a b n x) ^ γ = 1 := by
          rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
        have hstep :
            (n : ℝ) * (C₀ * (threshold a b n x) ^ (-γ)) * (threshold a b n x) ^ γ =
              C₀ * (n : ℝ) := by
          calc (n : ℝ) * (C₀ * (threshold a b n x) ^ (-γ)) * (threshold a b n x) ^ γ
              = (n : ℝ) * C₀ * ((threshold a b n x) ^ (-γ) * (threshold a b n x) ^ γ) := by ring
            _ = (n : ℝ) * C₀ * 1 := by rw [hpow]
            _ = C₀ * (n : ℝ) := by ring
        exact (mul_le_mul_of_nonneg_right hlow_n (Real.rpow_nonneg hu_pos.le _)).trans_eq hstep
      have hu1ε_le : (threshold a b n x) ^ (1 + ε) ≤ K * (n : ℝ) ^ ((1 + ε) / γ) := by
        calc (threshold a b n x) ^ (1 + ε)
            = ((threshold a b n x) ^ γ) ^ ((1 + ε) / γ) := by
              rw [← Real.rpow_mul hu_pos.le, mul_div_cancel₀ _ hγ_pos.ne']
          _ ≤ ((C₀ / c_low) * (n : ℝ)) ^ ((1 + ε) / γ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) huγ_le (by positivity)
          _ = K * (n : ℝ) ^ ((1 + ε) / γ) := Real.mul_rpow (by positivity) hn_pos.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hu_pos]
      calc (threshold a b n x) ^ (1 + ε) / Real.sqrt (n : ℝ)
          ≤ (K * (n : ℝ) ^ ((1 + ε) / γ)) / (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]; exact div_le_div_of_nonneg_right hu1ε_le (by positivity)
        _ = K * (n : ℝ) ^ ((1 + ε) / γ - 1 / 2) := by rw [mul_div_assoc, ← Real.rpow_sub hn_pos]
    rcases h.admissibleEVD with rfl | ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩
    · rw [stdGumbelMeasure_eq_gumbelMeasure] at hdoa
      obtain ⟨_, hhh⟩ :=
        (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail μ).mp hdoa
      obtain ⟨C₁, hC₁_pos, U, hU⟩ := exists_survivalFun_le_rpow_neg_five_of_gumbel htop hhh
      have hlog_pos : 0 < -Real.log (cdf stdGumbelMeasure x) := neg_pos.mpr (Real.log_neg hx (by
        rw [cdf_stdGumbelMeasure]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _))))
      refine ⟨1, zero_lt_one,
        h_poly_growth (by norm_num) hC₁_pos zero_lt_one (by norm_num) hlog_pos hU,
        fun _ ↦ ⟨hun_top, ?_⟩⟩
      have hrap :=
        (tendsto_rpow_mul_survivalFun_mul_div_zero htop hhh (r := 2) (by norm_num) 0).comp hun_top
      simp only [Real.rpow_zero, one_mul] at hrap
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)) ?_ hrap
      filter_upwards [hun_top.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
      refine div_le_div_of_nonneg_right (antitone_survivalFun μ ?_) (survivalFun_nonneg μ _)
      calc 2 * threshold a b n x ≤ threshold a b n x * threshold a b n x := by nlinarith
        _ = (threshold a b n x) ^ (1 + 1 : ℝ) := by
            rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    · obtain ⟨_, hrv⟩ :=
        (inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying μ (by linarith)).mp hdoa
      let δ : ℝ := (α - 2) / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨A, hA_pos, T, _, hS_pos, hpot_bound⟩ :=
        Asymptotics.hasPotterBound_iff.mp (hrv.hasPotterBound (measurable_survivalFun μ)) δ hδ_pos
      let x₀ : ℝ := max T 1
      have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le (le_max_right T 1)
      let γ : ℝ := α - δ; have hγ_pos : 0 < γ := by dsimp only [γ, δ]; linarith
      let ε : ℝ := (γ / 2 - 1) / 2; have hε_pos : 0 < ε := by dsimp only [ε, γ, δ]; linarith
      have hexp_lt_half : (1 + ε) / γ < 1 / 2 := by
        rw [div_lt_div_iff₀ hγ_pos (by norm_num)]; dsimp only [ε, γ, δ]; linarith
      let C₀ : ℝ := survivalFun μ x₀ * A * x₀ ^ γ
      have hSx₀_pos : 0 < survivalFun μ x₀ := hS_pos x₀ (le_max_left T 1)
      have hlog_pos : 0 < -Real.log (cdf (frechetMeasure α) x) := by
        refine neg_pos.mpr (Real.log_neg hx ?_); rw [cdf_frechetMeasure (by linarith)] at hx ⊢
        split_ifs at hx ⊢ with hx0
        · exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.rpow_pos_of_pos hx0 _))
        · linarith
      have hU_frechet : ∀ u ≥ x₀, survivalFun μ u ≤ C₀ * u ^ (-γ) := fun u hu_ge ↦ by
        have hu_pos : 0 < u := hx₀_pos.trans_le hu_ge
        have hratio_ge1 : 1 ≤ u / x₀ := (one_le_div hx₀_pos).mpr hu_ge
        have hmax_eq : max ((u / x₀) ^ δ) ((u / x₀) ^ (-δ)) = (u / x₀) ^ δ := max_eq_left
          ((Real.rpow_le_one_of_one_le_of_nonpos hratio_ge1 (neg_nonpos.mpr hδ_pos.le)).trans
            (Real.one_le_rpow hratio_ge1 hδ_pos.le))
        have hpot_u := hpot_bound x₀ (le_max_left T 1) u ((le_max_left T 1).trans hu_ge)
        rw [hmax_eq, div_le_iff₀ hSx₀_pos] at hpot_u
        refine hpot_u.trans_eq ?_; dsimp only [C₀, γ]
        rw [Real.div_rpow hu_pos.le hx₀_pos.le, Real.div_rpow hu_pos.le hx₀_pos.le,
          Real.rpow_neg hu_pos.le, Real.rpow_neg hx₀_pos.le, Real.rpow_sub hx₀_pos,
          show -(α - δ) = -α + δ by ring, Real.rpow_add hu_pos, Real.rpow_neg hu_pos.le]
        simp only [div_eq_mul_inv, inv_inv]; ring
      refine ⟨ε, hε_pos,
        h_poly_growth hγ_pos (by positivity) hε_pos hexp_lt_half hlog_pos hU_frechet,
        fun _ ↦ ⟨hun_top, ?_⟩⟩
      have hdom : Tendsto (fun n : ℕ ↦ A * (threshold a b n x) ^ (ε * (-γ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun z : ℝ ↦ z ^ (ε * (-γ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (neg_pos.mpr
            (mul_neg_of_pos_of_neg hε_pos (by linarith : -γ < 0)))).congr fun z ↦ by rw [neg_neg]
        simpa using (h0.comp hun_top).const_mul A
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)) ?_ hdom
      filter_upwards [hun_top.eventually (eventually_ge_atTop x₀)] with n hu_ge
      have hu_ge1 : 1 ≤ threshold a b n x := (le_max_right T 1).trans hu_ge
      have hu_pos : 0 < threshold a b n x := zero_lt_one.trans_le hu_ge1
      have hy_ge_u : threshold a b n x ≤ (threshold a b n x) ^ (1 + ε) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith : (1 : ℝ) ≤ 1 + ε)
      have hratio :
          (threshold a b n x) ^ (1 + ε) / threshold a b n x = (threshold a b n x) ^ ε := by
        rw [Real.rpow_add hu_pos, Real.rpow_one, mul_div_cancel_left₀ _ hu_pos.ne']
      have hratio_ge1 : 1 ≤ (threshold a b n x) ^ ε := Real.one_le_rpow hu_ge1 hε_pos.le
      have hmax_eq : max (((threshold a b n x) ^ (1 + ε) / threshold a b n x) ^ δ)
          (((threshold a b n x) ^ (1 + ε) / threshold a b n x) ^ (-δ)) =
          ((threshold a b n x) ^ ε) ^ δ := by
        rw [hratio]; exact max_eq_left
          ((Real.rpow_le_one_of_one_le_of_nonpos hratio_ge1 (neg_nonpos.mpr hδ_pos.le)).trans
            (Real.one_le_rpow hratio_ge1 hδ_pos.le))
      have hpot_u := hpot_bound (threshold a b n x) ((le_max_left T 1).trans hu_ge)
        ((threshold a b n x) ^ (1 + ε)) (((le_max_left T 1).trans hu_ge).trans hy_ge_u)
      rw [hmax_eq, hratio] at hpot_u; refine hpot_u.trans_eq ?_
      rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le, mul_assoc, ← Real.rpow_add hu_pos]
      congr 2; dsimp only [γ]; ring
    · obtain ⟨x₀, hx₀, _⟩ :=
        (inMaxDomainOfAttraction_reversedWeibullMeasure_iff_isRegularlyVaryingAtZero μ hα).mp hdoa
      rw [htop] at hx₀; exact False.elim (EReal.top_ne_coe x₀ hx₀)
  · obtain ⟨C, hC⟩ := h_bdd_of_finite htop
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl)
    refine ⟨1, zero_lt_one, ?_, fun htop' ↦ False.elim (htop htop')⟩
    have hdom : Tendsto (fun n : ℕ ↦ C ^ (2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hdom
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show (1 + 1 : ℝ) = (2 : ℝ) by norm_num]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hC n hn) (by norm_num))
      (Real.sqrt_nonneg _)

/-! ### 2. Central Limit Theorem and Slutsky Perturbation for Partial Sums -/

/-- Shifted partial-sum CLT for an i.i.d. sequence `Y` with mean `0` and variance `1`: if
`c n / √n → 0`, then `P((S_n(Y) + c n) / √n ≤ y) → Φ(y)`. -/
private lemma tendsto_prob_partialSum_shift_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hY_meas : ∀ k : ℕ, Measurable (Y k)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ k : ℕ, HasLaw (Y k) μ P) (hY0 : ∫ ω, Y 0 ω ∂P = 0)
    (hY1 : ∫ ω, Y 0 ω ^ 2 ∂P = 1) {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ ↦ c n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (partialSum Y n ω + c n) / Real.sqrt (n : ℝ) ≤ y})
      atTop (𝓝 (cdf (gaussianReal 0 1) y)) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum
    (⟨measurable_id.aemeasurable, Measure.map_id⟩ : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))
    hY0 hY1 hY_indep (fun k ↦ (hY_law k).identDistrib (hY_law 0))
  have hsup := (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (fun n ↦ ((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
      hY_meas k).const_mul _).aemeasurable)
    (⟨measurable_id.aemeasurable, Measure.map_id⟩ :
      HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))).mp hclt
  have hlip : Tendsto (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi * 1))⁻¹ * |c n / Real.sqrt (n : ℝ)|)
      atTop (𝓝 0) := by simpa using (hc.abs).const_mul (Real.sqrt (2 * Real.pi * 1))⁻¹
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm'
    (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩) (by simpa using hsup.add hlip))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let z : ℝ := y - c n / Real.sqrt (n : ℝ)
  have hset : {ω | (partialSum Y n ω + c n) / Real.sqrt (n : ℝ) ≤ y} =
      {ω | (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Y k ω ≤ z} := by
    ext ω; dsimp only [Set.mem_ofPred_eq, partialSum_def, z]
    rw [div_le_iff₀ hsqrt_pos, le_sub_iff_add_le, ← div_le_iff₀ hsqrt_pos, add_div, inv_mul_eq_div]
  rw [hset, Real.norm_eq_abs]
  have h1 : |P.real {ω | (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Y k ω ≤ z} -
      cdf (gaussianReal 0 1) z| ≤
      sSup (Set.range fun w : ℝ ↦
        |P.real {ω | (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Y k ω ≤ w} -
          cdf (gaussianReal 0 1) w|) := by
    refine le_csSup ⟨2, ?_⟩ ⟨z, rfl⟩
    rintro _ ⟨w, rfl⟩
    have hp1 : P.real {ω | (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Y k ω ≤ w} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    rw [abs_le]; constructor <;>
      linarith [measureReal_nonneg (μ := P)
        (s := {ω | (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Y k ω ≤ w}),
        cdf_le_one (gaussianReal 0 1) w, cdf_nonneg (gaussianReal 0 1) w]
  have h2 : |cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) y| ≤
      (Real.sqrt π)⁻¹ * (Real.sqrt 2)⁻¹ * |c n / Real.sqrt (n : ℝ)| := by
    refine (abs_cdf_gaussianReal_sub_le 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) z y).trans_eq ?_; simp [z]
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Shifted delayed partial-sum CLT (`S_{1,n} = ∑_{i=1}^{n-1} X_i`): if `c n / √n → 0`, then
`P((S_{1,n} + c n) / √n > y) → 1 - Φ(y)`. -/
theorem tendsto_prob_partialSumRange_shift_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {c : ℕ → ℝ}
    (hc : Tendsto (fun n : ℕ ↦ c n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | y < (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ)})
      atTop (𝓝 (1 - cdf (gaussianReal 0 1) y)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun k ↦ X (k + 1)
  have hrat :
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat 1)))
      rw [add_zero] at h0; refine h0.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = (n - 1) + 1)
      dsimp only; rw [hcast, add_div, div_self hn1, one_div]
    have hsqrt1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n - 1 : ℕ) : ℝ)))
        atTop (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at hsqrt1
    refine hsqrt1.congr' (eventually_atTop.mpr ⟨2, fun n _ ↦ ?_⟩); simp [Real.sqrt_div]
  have hshift : Tendsto (fun n : ℕ ↦ (y * Real.sqrt (n : ℝ) - c n) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      atTop (𝓝 y) := by
    have hsub0 := (by simpa using hrat.const_mul y :
      Tendsto (fun n : ℕ ↦ y * (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ))) atTop (𝓝 y)).sub
      (by simpa using hc.mul hrat :
        Tendsto (fun n : ℕ ↦ (c n / Real.sqrt (n : ℝ)) *
          (Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ))) atTop (𝓝 0))
    rw [sub_zero] at hsub0; refine hsub0.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    dsimp only; simp only [sub_div, mul_div_assoc]; rw [div_mul_div_cancel₀ hsn_ne]
  let c' : ℕ → ℝ := fun m ↦
    c (m + 1) + y * (Real.sqrt ((m : ℕ) : ℝ) - Real.sqrt ((m + 1 : ℕ) : ℝ))
  have hc' : Tendsto (fun m : ℕ ↦ c' m / Real.sqrt (m : ℝ)) atTop (𝓝 0) := by
    have hlim' := tendsto_const_nhds (x := y).sub hshift; rw [sub_self] at hlim'
    refine (hlim'.comp (tendsto_add_atTop_nat 1)).congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hsm_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    dsimp only [Function.comp_apply, c']; simp only [Nat.add_sub_cancel]; field_simp [hsm_ne]; ring
  have hle : Tendsto
      (fun n : ℕ ↦ P.real {ω | (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ) ≤ y})
      atTop (𝓝 (cdf (gaussianReal 0 1) y)) := by
    have hbase := (tendsto_prob_partialSum_shift_le (fun k ↦ h.measurable (k + 1))
      (h.indep.precomp fun _ _ hkl ↦ Nat.succ.inj hkl)
      (fun k ↦ h.hasLaw (k + 1)) (h.integral_eq_zero_of_nat 1) (h.integral_sq_eq_one_of_nat 1)
      hc' y).comp (tendsto_sub_atTop_nat 1)
    refine hbase.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_apply]; congr 1; ext ω
    dsimp only [Set.mem_ofPred_eq, partialSumRange_def, partialSum_def, Y, c']
    have hsum : ∑ i ∈ Finset.Ico 1 n, X i ω = ∑ k ∈ Finset.range (n - 1), X (k + 1) ω := by
      rw [Finset.sum_Ico_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by ring_nf
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsn1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [hsum, show (n - 1) + 1 = n by omega, div_le_iff₀ hsn_pos, div_le_iff₀ hsn1_pos]
    constructor <;> intro hle' <;> linarith
  have hcompl : ∀ n : ℕ, P.real {ω | y < (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ)} =
      1 - P.real {ω | (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ) ≤ y} := fun n ↦ by
    have hmeas : MeasurableSet {ω | (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ) ≤ y} :=
      (((Finset.measurable_fun_sum (Finset.Ico 1 n) fun i _ ↦
        h.measurable i).add_const _).div_const _) measurableSet_Iic
    rw [show {ω | y < (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ)} =
        {ω | (partialSumRange X 1 n ω + c n) / Real.sqrt (n : ℝ) ≤ y}ᶜ by ext ω; simp [not_le],
      probReal_compl_eq_one_sub hmeas]
  simp_rw [hcompl]; exact tendsto_const_nhds.sub hle

/-- Standard Central Limit Theorem lower-tail convergence `P(S_n / √n ≤ y) → Φ(y)`. -/
theorem tendsto_prob_partialSum_div_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y})
      atTop (𝓝 (cdf (gaussianReal 0 1) y)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  simpa using tendsto_prob_partialSum_shift_le h.measurable h.indep h.hasLaw
    h.integral_eq_zero h.integral_sq_eq_one (c := fun _ ↦ 0) (by simp) y

/-- Standard Central Limit Theorem upper-tail convergence `P(S_n / √n > y) → 1 - Φ(y)`. -/
theorem tendsto_prob_partialSum_div_sqrt_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)})
      atTop (𝓝 (1 - cdf (gaussianReal 0 1) y)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hcompl : ∀ n : ℕ, P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} =
      1 - P.real {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} := fun n ↦ by
    have hmeas : MeasurableSet {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y} :=
      ((Finset.measurable_fun_sum (Finset.range n) fun i _ ↦
        h.measurable i).div_const _) measurableSet_Iic
    rw [show {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} =
        {ω | partialSum X n ω / Real.sqrt (n : ℝ) ≤ y}ᶜ by ext ω; simp [not_le],
      probReal_compl_eq_one_sub hmeas]
  simp_rw [hcompl]; exact tendsto_const_nhds.sub (tendsto_prob_partialSum_div_sqrt_le h y)

/-! ### 3. Single-Exceedance Coupling Swap (Lemma 2.7) -/

/-- Expectation of a finite product of bounded independent random variables factorizes. -/
theorem integral_finset_prod_of_iIndepFun {Ω ι 𝕜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [RCLike 𝕜] {Z : ι → Ω → 𝕜}
    (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i : ι, Measurable (Z i)) (s : Finset ι) :
    ∫ ω, (∏ i ∈ s, Z i ω) ∂P = ∏ i ∈ s, ∫ ω, Z i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hprod_eq : (fun ω ↦ ∏ i ∈ insert a s, Z i ω) = fun ω ↦ (∏ i ∈ s, Z i ω) * Z a ω := by
      ext ω; rw [Finset.prod_insert ha, mul_comm]
    have hind : IndepFun (∏ i ∈ s, Z i) (Z a) P :=
      hZ_indep.indepFun_finsetProd_of_notMem hZ_meas ha
    have hmeas_prod : Measurable (∏ i ∈ s, Z i) := by
      have hm : Measurable fun ω ↦ ∏ i ∈ s, Z i ω :=
        Finset.measurable_fun_prod s fun i _ ↦ hZ_meas i
      convert hm using 1; ext ω; simp
    have hmul := hind.integral_fun_mul_eq_mul_integral
      hmeas_prod.aestronglyMeasurable (hZ_meas a).aestronglyMeasurable
    simp only [Finset.prod_apply] at hmul
    rw [hprod_eq, hmul, Finset.prod_insert ha, mul_comm]
    exact congrArg ((∫ ω, Z a ω ∂P) * ·) ih

/-- For `1 ≤ n` and `i < n`, exchangeability of the i.i.d. sequence `X` and Fubini on
`(X_0, S_{1,n})` express `P(X_i > u ∧ S_n / √n > y)` as `∫ t in Set.Ioi u, g_n(t) ∂μ` where
`g_n(t) = P(y < (S_{1,n} + t) / √n)`. -/
private lemma probReal_gt_and_partialSum_gt_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {n i : ℕ} (hi : i < n)
    (u y : ℝ) :
    P.real {ω | u < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} =
      ∫ t in Set.Ioi u,
        P.real {ω | y < (partialSumRange X 1 n ω + t) / Real.sqrt (n : ℝ)} ∂μ := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  let R_i : Ω → ℝ := fun ω ↦ ∑ j ∈ (Finset.range n).erase i, X j ω
  have hR_i_meas : Measurable R_i := Finset.measurable_fun_sum _ fun j _ ↦ h.measurable j
  have hS1_meas : Measurable (partialSumRange X 1 n) :=
    Finset.measurable_fun_sum _ fun j _ ↦ h.measurable j
  have hind_i : IndepFun (X i) R_i P := by
    have hfin := h.indep.indepFun_finset ({i} : Finset ℕ) ((Finset.range n).erase i)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)) h.measurable
    have hcomp := hfin.comp
      (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ℕ)))
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
    have heq2 : ((fun g : ((Finset.range n).erase i) → ℝ ↦ ∑ j, g j) ∘
        fun a (j : (Finset.range n).erase i) ↦ X j.1 a) = R_i := by
      ext ω; exact Finset.sum_attach ((Finset.range n).erase i) fun j ↦ X j ω
    rwa [heq2] at hcomp
  have hmap_R : P.map R_i = P.map (partialSumRange X 1 n) := by
    refine Measure.ext_of_charFun (funext fun t : ℝ ↦ ?_)
    rw [charFun_apply_real,
      integral_map hR_i_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      charFun_apply_real,
      integral_map hS1_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have hcf : ∀ (s : Finset ℕ),
        ∫ ω, Complex.exp (↑t * ↑(∑ j ∈ s, X j ω) * Complex.I) ∂P = (charFun μ t) ^ s.card := by
      intro s; let g_exp : ℝ → ℂ := fun z ↦ Complex.exp (↑t * ↑z * Complex.I)
      have hg_cont : Continuous g_exp := by fun_prop
      have hprod_exp : ∀ ω : Ω,
          Complex.exp (↑t * ↑(∑ j ∈ s, X j ω) * Complex.I) = ∏ j ∈ s, (g_exp ∘ X j) ω := by
        intro ω; dsimp only [g_exp, Function.comp_apply]
        rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hprod_exp]
      rw [integral_finset_prod_of_iIndepFun
        (h.indep.comp (fun _ ↦ g_exp) (fun _ ↦ hg_cont.measurable))
        (fun j ↦ hg_cont.measurable.comp (h.measurable j)) s]
      have hterm : ∀ j ∈ s, ∫ ω, (g_exp ∘ X j) ω ∂P = charFun μ t := fun j _ ↦ by
        dsimp only [Function.comp_apply]
        rw [← integral_map (h.measurable j).aemeasurable hg_cont.aestronglyMeasurable,
          (h.hasLaw j).map_eq, charFun_apply_real]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hcard1 : ((Finset.range n).erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]
    dsimp only [R_i, partialSumRange_def]; rw [hcf, hcf, hcard1, Nat.card_Ico]
  have hmap_pair : P.map (fun ω ↦ (X i ω, R_i ω)) = μ.prod (P.map (partialSumRange X 1 n)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (h.measurable i).aemeasurable
      hR_i_meas.aemeasurable).mp hind_i, (h.hasLaw i).map_eq, hmap_R]
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | u < p.1 ∧ y < (p.2 + p.1) / Real.sqrt (n : ℝ)}
  have hE_meas : MeasurableSet E := (measurable_fst measurableSet_Ioi).inter
    (((measurable_snd.add measurable_fst).div_const _) measurableSet_Ioi)
  have hset_pre : {ω | u < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} =
      (fun ω ↦ (X i ω, R_i ω)) ⁻¹' E := by
    ext ω; dsimp only [Set.mem_ofPred_eq, Set.mem_preimage, E, partialSum_def, R_i]
    rw [← Finset.add_sum_erase (Finset.range n) (fun j ↦ X j ω) (Finset.mem_range.mpr hi),
      add_comm (X i ω)]; rfl
  have hlin_eq : (fun t : ℝ ↦ (Measure.map (partialSumRange X 1 n) P) (Prod.mk t ⁻¹' E)) =
      fun t : ℝ ↦ ∫⁻ s, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, s)
        ∂(Measure.map (partialSumRange X 1 n) P) := by
    ext t; rw [← lintegral_indicator_one (measurable_prodMk_left hE_meas)]; rfl
  rw [hset_pre, Measure.real_def, ← Measure.map_apply ((h.measurable i).prodMk hR_i_meas) hE_meas,
    hmap_pair, Measure.prod_apply hE_meas, hlin_eq,
    ← integral_toReal
      (Measurable.lintegral_prod_right' (measurable_const.indicator hE_meas)).aemeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [← congrFun hlin_eq t]
        exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top _ _))]
  simp_rw [← congrFun hlin_eq]; conv_rhs => rw [← integral_indicator measurableSet_Ioi]
  congr 1; ext t; by_cases ht : u < t
  · have hslice : Prod.mk t ⁻¹' E = {s : ℝ | y < (s + t) / Real.sqrt (n : ℝ)} := by
      ext s; simp [E, ht]
    have hs_meas : MeasurableSet {s : ℝ | y < (s + t) / Real.sqrt (n : ℝ)} :=
      ((measurable_id.add_const t).div_const _) measurableSet_Ioi
    rw [Set.indicator_of_mem ht, hslice, Measure.map_apply hS1_meas hs_meas]; rfl
  · have hslice : Prod.mk t ⁻¹' E = ∅ := by ext s; simp [E, ht]
    rw [Set.indicator_of_notMem ht, hslice, measure_empty, ENNReal.toReal_zero]

/-- Decoupled form of Lemma 2.7: the sum over `(i + 1) / n ∈ (a_int, b_int]` of
`|P(X_i > u_n(x), S_n / √n > y) - (1 - F(u_n(x))) * P(S_n / √n > y)|` tends to `0` as `n → ∞`. -/
theorem lemma_2_7_single_exceedance_swap_decoupled {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {x : ℝ} (hx : 0 < cdf G x) (y : ℝ)
    (a_int b_int : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∑ i ∈ (Finset.range n).filter
        (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a_int b_int),
        |P.real {ω | threshold a b n x < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
          (1 - cdf μ (threshold a b n x)) *
            P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}|)
      atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  obtain ⟨ε, hε_pos, hgrowth, htop_imp⟩ := exists_rpow_threshold_div_sqrt_tendsto_zero h hx
  have h_abs_div_le : Tendsto (fun n : ℕ ↦ |threshold a b n x| / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hdom1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ) +
        |threshold a b n x| ^ (1 + ε) / Real.sqrt (n : ℝ)) atTop (𝓝 (0 + 0)) :=
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add hgrowth
    rw [add_zero] at hdom1; refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩) hdom1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    by_cases h1 : 1 ≤ |threshold a b n x|
    · have hle : |threshold a b n x| ≤ |threshold a b n x| ^ (1 + ε) := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1 (by linarith : (1 : ℝ) ≤ 1 + ε)
      linarith
    · push Not at h1; linarith [Real.rpow_nonneg (abs_nonneg (threshold a b n x)) (1 + ε)]
  have hu_div : Tendsto (fun n : ℕ ↦ threshold a b n x / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩) h_abs_div_le
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  let g : ℕ → ℝ → ℝ := fun n t ↦ P.real {ω | y < (partialSumRange X 1 n ω + t) / Real.sqrt (n : ℝ)}
  have hg_mono : ∀ n : ℕ, Monotone (g n) := fun n t₁ t₂ ht₁₂ ↦ measureReal_mono fun ω hω ↦
    lt_of_lt_of_le hω (div_le_div_of_nonneg_right (add_le_add_right ht₁₂ _) (Real.sqrt_nonneg _))
  have hg_le_one : ∀ n t, g n t ≤ 1 := fun n _ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hg_nonneg : ∀ n t, 0 ≤ g n t := fun _ _ ↦ measureReal_nonneg
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ (hg_mono n).measurable
  have h_ioi_eq : ∀ u : ℝ, μ.real (Set.Ioi u) = 1 - cdf μ u := fun u ↦ by
    have hcompl : Set.Ioi u = (Set.Iic u)ᶜ := by ext z; simp
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  have h_ioi_surv : ∀ u : ℝ, μ.real (Set.Ioi u) = survivalFun μ u := fun u ↦ by
    rw [h_ioi_eq, survivalFun_def]
  have hg_int : ∀ n : ℕ, Integrable (g n) μ := fun n ↦
    Integrable.of_bound (hg_meas n).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg n t)]; exact hg_le_one n t)
  have hg_sub_int : ∀ (n : ℕ) (u : ℝ), Integrable (fun t ↦ g n t - g n u) μ := fun n u ↦
    (hg_int n).sub (integrable_const (g n u))
  have h_num_zero : ∀ {n : ℕ}, 1 ≤ n → 1 - cdf μ (threshold a b n x) = 0 →
      P.real {ω | threshold a b n x < X 0 ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} = 0 := by
    intro n hn h0; rw [probReal_gt_and_partialSum_gt_eq h (by omega)]
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hg_nonneg n _)
    calc ∫ t in Set.Ioi (threshold a b n x), g n t ∂μ
        ≤ ∫ _ in Set.Ioi (threshold a b n x), (1 : ℝ) ∂μ := setIntegral_mono_on
            (hg_int n).integrableOn (integrableOn_const (hs := measure_ne_top μ _))
            measurableSet_Ioi fun t _ ↦ hg_le_one n t
      _ = 0 := by rw [setIntegral_const, smul_eq_mul, mul_one, h_ioi_eq, h0]
  let errRatio : ℕ → ℝ := fun n ↦ if 1 - cdf μ (threshold a b n x) = 0 then 0 else
    |P.real {ω | threshold a b n x < X 0 ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
      (1 - cdf μ (threshold a b n x)) * g n (threshold a b n x)| / (1 - cdf μ (threshold a b n x))
  have herr_nn : ∀ n : ℕ, 0 ≤ errRatio n := fun n ↦ by
    dsimp only [errRatio]; split_ifs
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (sub_nonneg.mpr (cdf_le_one μ _))
  have h_err_tendsto : Tendsto errRatio atTop (𝓝 0) := by
    have h_cutoff_bound : ∀ {n : ℕ} {w : ℝ}, 1 ≤ n → threshold a b n x ≤ w →
        errRatio n ≤ (g n w - g n (threshold a b n x)) +
          (if 1 - cdf μ (threshold a b n x) = 0 then 0
           else survivalFun μ w / (1 - cdf μ (threshold a b n x))) := by
      intro n w hn huw; dsimp only [errRatio]; split_ifs with h0
      · rw [add_zero]; exact sub_nonneg.mpr (hg_mono n huw)
      · have hsurv_pos : 0 < 1 - cdf μ (threshold a b n x) :=
          lt_of_le_of_ne (sub_nonneg.mpr (cdf_le_one μ _)) (Ne.symm h0)
        let u := threshold a b n x
        have h_const_int : (1 - cdf μ u) * g n u = ∫ t in Set.Ioi u, g n u ∂μ := by
          rw [setIntegral_const, smul_eq_mul, h_ioi_eq]
        have h_diff_nn : 0 ≤ (∫ t in Set.Ioi u, g n t ∂μ) - (∫ t in Set.Ioi u, g n u ∂μ) := by
          rw [← integral_sub (hg_int n).integrableOn
            (integrableOn_const (hs := measure_ne_top μ _))]
          exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ sub_nonneg.mpr (hg_mono n ht.le)
        have hint_diff : (∫ t in Set.Ioi u, (g n t - g n u) ∂μ) =
            (∫ t in Set.Ioc u w, (g n t - g n u) ∂μ) + (∫ t in Set.Ioi w, (g n t - g n u) ∂μ) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi huw]
          exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
            (hg_sub_int n u).integrableOn (hg_sub_int n u).integrableOn
        have hpart1 : (∫ t in Set.Ioc u w, (g n t - g n u) ∂μ) ≤
            (1 - cdf μ u) * (g n w - g n u) := by
          calc (∫ t in Set.Ioc u w, (g n t - g n u) ∂μ)
              ≤ ∫ _ in Set.Ioc u w, (g n w - g n u) ∂μ := setIntegral_mono_on
                  (hg_sub_int n u).integrableOn (integrableOn_const (hs := measure_ne_top μ _))
                  measurableSet_Ioc fun t ht ↦ sub_le_sub_right (hg_mono n ht.2) _
            _ = μ.real (Set.Ioc u w) * (g n w - g n u) := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ μ.real (Set.Ioi u) * (g n w - g n u) := mul_le_mul_of_nonneg_right
                (measureReal_mono Set.Ioc_subset_Ioi_self) (sub_nonneg.mpr (hg_mono n huw))
            _ = (1 - cdf μ u) * (g n w - g n u) := by rw [h_ioi_eq]
        have hpart2 : (∫ t in Set.Ioi w, (g n t - g n u) ∂μ) ≤ survivalFun μ w := by
          calc (∫ t in Set.Ioi w, (g n t - g n u) ∂μ)
              ≤ ∫ _ in Set.Ioi w, (1 : ℝ) ∂μ := setIntegral_mono_on (hg_sub_int n u).integrableOn
                  (integrableOn_const (hs := measure_ne_top μ _)) measurableSet_Ioi
                  fun t _ ↦ by linarith [hg_le_one n t, hg_nonneg n u]
            _ = survivalFun μ w := by rw [setIntegral_const, smul_eq_mul, mul_one, h_ioi_surv]
        rw [probReal_gt_and_partialSum_gt_eq h (by omega) u y, h_const_int,
          abs_of_nonneg h_diff_nn, ← integral_sub (hg_int n).integrableOn
            (integrableOn_const (hs := measure_ne_top μ _)), hint_diff, div_le_iff₀ hsurv_pos]
        calc (∫ t in Set.Ioc u w, (g n t - g n u) ∂μ) + (∫ t in Set.Ioi w, (g n t - g n u) ∂μ)
            ≤ (1 - cdf μ u) * (g n w - g n u) + survivalFun μ w := add_le_add hpart1 hpart2
          _ = ((g n w - g n u) + survivalFun μ w / (1 - cdf μ u)) * (1 - cdf μ u) := by
              rw [add_mul, div_mul_cancel₀ _ h0, mul_comm (1 - cdf μ u)]
    have hgu := tendsto_prob_partialSumRange_shift_gt h hu_div y
    by_cases htop : rightEndpoint μ = ⊤
    · obtain ⟨hun_top, hsurv_ratio⟩ := htop_imp htop
      let w : ℕ → ℝ := fun n ↦ (threshold a b n x) ^ (1 + ε)
      have hw_div : Tendsto (fun n : ℕ ↦ w n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        refine hgrowth.congr' ?_
        filter_upwards [hun_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
        dsimp only [w]; rw [abs_of_pos (zero_lt_one.trans_le hn)]
      have h2 : Tendsto (fun n : ℕ ↦ if 1 - cdf μ (threshold a b n x) = 0 then 0
          else survivalFun μ (w n) / (1 - cdf μ (threshold a b n x))) atTop (𝓝 0) := by
        refine hsurv_ratio.congr fun n ↦ ?_
        have hpos : 0 < 1 - cdf μ (threshold a b n x) := by
          rw [← survivalFun_def]; exact survivalFun_pos_of_rightEndpoint_eq_top htop _
        rw [ite_eq_right hpos.ne', ← survivalFun_def]
      refine squeeze_zero_norm' ?_
        (by simpa using ((tendsto_prob_partialSumRange_shift_gt h hw_div y).sub hgu).add h2)
      filter_upwards [eventually_ge_atTop 1,
        hun_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn1 hun1
      rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn n)]
      exact h_cutoff_bound hn1 (by simpa [w] using
        Real.rpow_le_rpow_of_exponent_le hun1 (by linarith : (1 : ℝ) ≤ 1 + ε))
    · have hne_bot : rightEndpoint μ ≠ ⊥ := (bot_lt_rightEndpoint μ).ne'
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, rightEndpoint μ = (x₀ : EReal) := by
        cases hre : rightEndpoint μ with
        | bot => exact False.elim (hne_bot hre)
        | top => exact False.elim (htop hre)
        | coe r => exact ⟨r, rfl⟩
      let w : ℕ → ℝ := fun n ↦ max (threshold a b n x) x₀
      have hw_div : Tendsto (fun n : ℕ ↦ w n / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
        have hx0_div : Tendsto (fun n : ℕ ↦ |x₀| / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
        refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
          (by simpa using h_abs_div_le.add hx0_div)
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← add_div]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        dsimp only [w]; rcases le_total (threshold a b n x) x₀ with hle | hle
        · rw [max_eq_right hle]; linarith [abs_nonneg (threshold a b n x)]
        · rw [max_eq_left hle]; linarith [abs_nonneg x₀]
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
        (by simpa using (tendsto_prob_partialSumRange_shift_gt h hw_div y).sub hgu)
      rw [Real.norm_eq_abs, abs_of_nonneg (herr_nn n)]
      have hsurv_w : survivalFun μ (w n) = 0 := by
        refine le_antisymm ?_ (survivalFun_nonneg μ _)
        by_contra! hpos
        have hlt := (coe_lt_rightEndpoint_iff μ).mpr (survivalFun_pos_iff_cdf_lt_one.mp hpos)
        rw [hx₀, EReal.coe_lt_coe_iff] at hlt
        exact (le_max_right (threshold a b n x) x₀).not_gt hlt
      have hbnd := h_cutoff_bound (w := w n) hn1 (le_max_left _ _)
      have hite0 : (if 1 - cdf μ (threshold a b n x) = 0 then 0
          else survivalFun μ (w n) / (1 - cdf μ (threshold a b n x))) = 0 := by
        split_ifs <;> simp [hsurv_w]
      rwa [hite0, add_zero] at hbnd
  have hclt_diff : Tendsto (fun n : ℕ ↦
      |g n (threshold a b n x) - P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}|)
      atTop (𝓝 0) := by
    simpa using ((tendsto_prob_partialSumRange_shift_gt h hu_div y).sub
      (tendsto_prob_partialSum_div_sqrt_gt h y)).abs
  have hdom_total : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (1 - cdf μ (threshold a b n x))) *
      (errRatio n +
        |g n (threshold a b n x) - P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}|))
      atTop (𝓝 0) := by
    have h1 := (tendsto_mul_one_sub_cdf_threshold h.maxDomain hx).mul (h_err_tendsto.add hclt_diff)
    rwa [add_zero, mul_zero] at h1
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hdom_total
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  let d : ℕ → ℝ := fun i ↦
    |P.real {ω | threshold a b n x < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
      (1 - cdf μ (threshold a b n x)) * P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}|
  have hterm_eq : ∀ i ∈ Finset.range n, d i = d 0 := fun i hi ↦ by
    dsimp only [d]; rw [probReal_gt_and_partialSum_gt_eq h (Finset.mem_range.mp hi),
      probReal_gt_and_partialSum_gt_eq h (by omega)]
  have hsum_le : (∑ i ∈ (Finset.range n).filter
      (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a_int b_int), d i) ≤ (n : ℝ) * d 0 := by
    rw [Finset.sum_filter]
    calc (∑ i ∈ Finset.range n,
          if (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a_int b_int then d i else 0)
        ≤ ∑ _ ∈ Finset.range n, d 0 := Finset.sum_le_sum fun i hi ↦ by
          split_ifs; exacts [(hterm_eq i hi).le, abs_nonneg _]
      _ = (n : ℝ) * d 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htri : d 0 ≤ (1 - cdf μ (threshold a b n x)) * (errRatio n +
      |g n (threshold a b n x) - P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}|) := by
    dsimp only [d, errRatio]; by_cases h0 : 1 - cdf μ (threshold a b n x) = 0
    · simp [h0, h_num_zero hn h0]
    · have hpos : 0 < 1 - cdf μ (threshold a b n x) :=
        lt_of_le_of_ne (sub_nonneg.mpr (cdf_le_one μ _)) (Ne.symm h0)
      rw [ite_eq_right h0]
      let P0 := P.real {ω | threshold a b n x < X 0 ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)}
      let PS := P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}
      let s := 1 - cdf μ (threshold a b n x)
      calc |P0 - s * PS|
          = |(P0 - s * g n (threshold a b n x)) + s * (g n (threshold a b n x) - PS)| := by ring_nf
        _ ≤ |P0 - s * g n (threshold a b n x)| + |s * (g n (threshold a b n x) - PS)| :=
            abs_add_le _ _
        _ = s * (|P0 - s * g n (threshold a b n x)| / s + |g n (threshold a b n x) - PS|) := by
            rw [abs_mul, abs_of_pos hpos, mul_add, mul_div_cancel₀ _ h0]
  calc (∑ i ∈ (Finset.range n).filter
        (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a_int b_int), d i)
      ≤ (n : ℝ) * d 0 := hsum_le
    _ ≤ ((n : ℝ) * (1 - cdf μ (threshold a b n x))) * (errRatio n +
          |g n (threshold a b n x) - P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)}|) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n)

/-- Lemma 2.7 (`\label{eq2.1}`, lines 204–211 of `arXiv:2312.09499`): for an independent copy `Y`
of `X`, `0 < cdf G x`, and any interval `(a_int, b_int]`,
`∑_{i : (i+1)/n ∈ (a_int, b_int]} |P(X_i > u_n(x), S_n / √n > y) -`
`P(Y_i > u_n(x), S_n / √n > y)| → 0`. -/
theorem lemma_2_7_single_exceedance_swap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b)
    (hY_meas : ∀ i : ℕ, Measurable (Y i))
    (hY_law : ∀ i : ℕ, HasLaw (Y i) μ P)
    (hXY_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    {x : ℝ} (hx : 0 < cdf G x) (y : ℝ)
    (a_int b_int : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∑ i ∈ (Finset.range n).filter
        (fun i : ℕ ↦ (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc a_int b_int),
        |P.real {ω | threshold a b n x < X i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} -
          P.real {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)}|)
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  have h_indep_term : ∀ n i : ℕ,
      P.real {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} =
        (1 - cdf μ (threshold a b n x)) *
          P.real {ω | y < partialSum X n ω / Real.sqrt (n : ℝ)} := fun n i ↦ by
    have hYi_indep : IndepFun (Y i) (fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) P :=
      (hXY_indep.symm).comp (measurable_pi_apply i)
        ((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k).div_const _)
    rw [show {ω | threshold a b n x < Y i ω ∧ y < partialSum X n ω / Real.sqrt (n : ℝ)} =
          (Y i ⁻¹' Set.Ioi (threshold a b n x)) ∩
            ((fun ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)) ⁻¹' Set.Ioi y) from rfl,
      Measure.real_def,
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hYi_indep) _ _
        measurableSet_Ioi measurableSet_Ioi,
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
    congr 1
    have hcompl : Y i ⁻¹' Set.Ioi (threshold a b n x) = (Y i ⁻¹' Set.Iic (threshold a b n x))ᶜ := by
      ext ω; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub ((hY_meas i) measurableSet_Iic),
      Measure.real_def, ← Measure.map_apply (hY_meas i) measurableSet_Iic,
      (hY_law i).map_eq, ← Measure.real_def, ← cdf_eq_real]
  refine (lemma_2_7_single_exceedance_swap_decoupled h hx y a_int b_int).congr fun n ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h_indep_term n i]


end Papers.arxiv_2312_09499
