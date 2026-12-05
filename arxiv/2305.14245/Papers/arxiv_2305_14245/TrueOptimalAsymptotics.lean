module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Papers.arxiv_2305_14245.PolesAndMoments
public import Papers.arxiv_2305_14245.OptimalRates
public import Papers.arxiv_2305_14245.SmallDisorderAsymptotics

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# True Pole Scaling and Small-Disorder Asymptotics of Optimal Resetting Rates

Exact small-disorder ($p \to 0^+$) asymptotic equivalence of the unique MFPT-minimizing resetting
rates $(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p))$, dominant-balance asymptotics and
prefactor correction for the genuine real pole $s_+^*$, and divergence of the standard deviation
$\widetilde{\sigma}_\tau(p)$ at minimum MFPT.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Section 4.3,
  Appendix D (`ap:opt-poles`), and Appendix E (`ap:asymp-MFPT`, line 700).
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2305_14245

/-! ### Exact Pole Asymptotics, True Optimal Resetting Rates $(\widetilde{\alpha}_+,
\widetilde{\alpha}_-)$, and Fluctuation Regularisation -/

private lemma tendsto_invMgfPlusOrigin_at_exp_scale {ι : Type*} {l : Filter ι}
    {αPlus αMinus : ι → ℝ} (hpos2 : ∀ᶠ i in l, 0 < αMinus i)
    (htop : Tendsto αPlus l atTop)
    (hmul : Tendsto (fun i ↦ αPlus i * αMinus i) l (𝓝 (2 * Real.sqrt 3)))
    (c : ℝ) :
    Tendsto (fun i ↦ invMgfPlusOrigin (αPlus i) (αMinus i)
      (-c * (4 * Real.sqrt 3 * Real.exp (-αPlus i)))) l (𝓝 (1 - c)) := by
  let sF : ι → ℝ := fun i ↦ -c * (4 * Real.sqrt 3 * Real.exp (-αPlus i))
  have hexp_neg : Tendsto (fun i ↦ Real.exp (-αPlus i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
  have hsF0 : Tendsto sF l (𝓝 0) := by
    simpa [sF] using hexp_neg.const_mul (4 * Real.sqrt 3) |>.const_mul (-c)
  have hsq_exp0 : Tendsto (fun i ↦ αPlus i ^ 2 * Real.exp (-αPlus i)) l (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp ((Real.tendsto_exp_div_pow_atTop 2).comp htop)
    refine h1.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply]
    rw [Real.exp_neg, inv_div]
    ring
  have hs_ap2 : Tendsto (fun i ↦ sF i / αPlus i ^ 2) l (𝓝 0) :=
    hsF0.div_atTop ((tendsto_pow_atTop (by norm_num)).comp htop)
  have hs_am2 : Tendsto (fun i ↦ sF i / αMinus i ^ 2) l (𝓝 0) := by
    have hnum : Tendsto (fun i ↦ -(4 * Real.sqrt 3 * c) * (αPlus i ^ 2 * Real.exp (-αPlus i)))
        l (𝓝 0) := by
      simpa using hsq_exp0.const_mul (-(4 * Real.sqrt 3 * c))
    have hden : Tendsto (fun i ↦ (αPlus i * αMinus i) ^ 2) l (𝓝 ((2 * Real.sqrt 3) ^ 2)) :=
      hmul.pow 2
    have hden_ne : (2 * Real.sqrt 3) ^ 2 ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0, hpos2] with i hap ham
    dsimp only [Pi.div_apply, sF]
    rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hap.ne' ham.ne')) (pow_ne_zero 2 ham.ne')]
    ring
  let uF : ι → ℝ := fun i ↦ Real.sqrt (sF i + αPlus i ^ 2)
  let vF : ι → ℝ := fun i ↦ Real.sqrt (sF i + αMinus i ^ 2)
  have hu_ratio : Tendsto (fun i ↦ uF i / αPlus i) l (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ Real.sqrt (1 + sF i / αPlus i ^ 2)) l (𝓝 (Real.sqrt (1 + 0))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hs_ap2)
    simp only [add_zero, Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with i hap
    rw [show uF i / αPlus i = Real.sqrt ((sF i + αPlus i ^ 2) / αPlus i ^ 2) by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hap.le]]
    congr 1
    rw [add_div, div_self (pow_ne_zero 2 hap.ne'), add_comm]
  have hv_ratio : Tendsto (fun i ↦ vF i / αMinus i) l (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ Real.sqrt (1 + sF i / αMinus i ^ 2)) l (𝓝 (Real.sqrt (1 + 0))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add hs_am2)
    simp only [add_zero, Real.sqrt_one] at h1
    refine h1.congr' ?_
    filter_upwards [hpos2] with i ham
    rw [show vF i / αMinus i = Real.sqrt ((sF i + αMinus i ^ 2) / αMinus i ^ 2) by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq ham.le]]
    congr 1
    rw [add_div, div_self (pow_ne_zero 2 ham.ne'), add_comm]
  have hu_top : Tendsto uF l atTop := by
    refine tendsto_atTop_mono' _ ?_ (htop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [htop.eventually_gt_atTop 0,
      hu_ratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with i hap hu
    have h := mul_lt_mul_of_pos_right hu hap
    rw [div_mul_cancel₀ _ hap.ne'] at h
    linarith
  have hsum_top : Tendsto (fun i ↦ uF i + αPlus i) l atTop := by
    refine tendsto_atTop_mono' _ ?_ htop
    filter_upwards [hu_top.eventually_gt_atTop 0] with i hu
    linarith
  have hu_diff : Tendsto (fun i ↦ uF i - αPlus i) l (𝓝 0) := by
    have hdiv : Tendsto (fun i ↦ sF i / (uF i + αPlus i)) l (𝓝 0) :=
      hsF0.div_atTop hsum_top
    refine hdiv.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0, hu_top.eventually_gt_atTop 0] with i hap hu
    have hsum_ne : uF i + αPlus i ≠ 0 := by linarith
    have hsq : uF i ^ 2 = sF i + αPlus i ^ 2 := by
      have hpos : 0 ≤ sF i + αPlus i ^ 2 := by
        by_contra hneg
        push Not at hneg
        have : uF i = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
        linarith
      exact Real.sq_sqrt hpos
    rw [div_eq_iff hsum_ne]
    linarith [show (uF i - αPlus i) * (uF i + αPlus i) = uF i ^ 2 - αPlus i ^ 2 by ring]
  have hexp_sum0 : Tendsto (fun i ↦ Real.exp (-(uF i + αPlus i))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
  have hexp_diff1 : Tendsto (fun i ↦ Real.exp (uF i - αPlus i)) l (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hu_diff
    rw [Real.exp_zero] at h
    exact h
  have hcosh_scale : Tendsto (fun i ↦ Real.cosh (uF i) * Real.exp (-αPlus i)) l (𝓝 (1 / 2)) := by
    have h := (hexp_diff1.add hexp_sum0).div_const 2
    simp only [add_zero] at h
    refine h.congr fun i ↦ ?_
    rw [Real.cosh_eq]
    have h1 : Real.exp (uF i) * Real.exp (-αPlus i) = Real.exp (uF i - αPlus i) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-uF i) * Real.exp (-αPlus i) = Real.exp (-(uF i + αPlus i)) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hsinh_scale : Tendsto (fun i ↦ Real.sinh (uF i) * Real.exp (-αPlus i)) l (𝓝 (1 / 2)) := by
    have h := (hexp_diff1.sub hexp_sum0).div_const 2
    simp only [sub_zero] at h
    refine h.congr fun i ↦ ?_
    rw [Real.sinh_eq]
    have h1 : Real.exp (uF i) * Real.exp (-αPlus i) = Real.exp (uF i - αPlus i) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (-uF i) * Real.exp (-αPlus i) = Real.exp (-(uF i + αPlus i)) := by
      rw [← Real.exp_add]; ring_nf
    linarith
  have hT1 : Tendsto (fun i ↦ sF i * ((Real.cosh (uF i) - 1) / uF i ^ 2)) l (𝓝 0) := by
    have hq : Tendsto (fun i ↦ (-4 * Real.sqrt 3 * c) *
        ((Real.cosh (uF i) * Real.exp (-αPlus i) - Real.exp (-αPlus i)) / uF i ^ 2)) l (𝓝 0) := by
      have h0 := (hcosh_scale.sub hexp_neg).div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp hu_top)
      simpa using h0.const_mul (-4 * Real.sqrt 3 * c)
    refine hq.congr fun i ↦ ?_
    dsimp only [sF]
    ring
  have hT2 : Tendsto (fun i ↦ (sF i / vF i) * (Real.sinh (uF i) / uF i)) l (𝓝 (-c)) := by
    have hnum := hsinh_scale.const_mul (-4 * Real.sqrt 3 * c)
    have hden := (hmul.mul hu_ratio).mul hv_ratio
    have hden_val : 2 * Real.sqrt 3 * 1 * 1 ≠ 0 := by positivity
    have hq := hnum.div hden hden_val
    have hval : (-4 * Real.sqrt 3 * c * (1 / 2)) / (2 * Real.sqrt 3 * 1 * 1) = -c := by
      rw [div_eq_iff hden_val]
      ring
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0, hpos2] with i hap ham
    have hden_eq : αPlus i * αMinus i * (uF i / αPlus i) * (vF i / αMinus i) =
        uF i * vF i := by
      have h1 : αPlus i * (uF i / αPlus i) = uF i := mul_div_cancel₀ _ hap.ne'
      have h2 : αMinus i * (vF i / αMinus i) = vF i := mul_div_cancel₀ _ ham.ne'
      calc αPlus i * αMinus i * (uF i / αPlus i) * (vF i / αMinus i)
          = (αPlus i * (uF i / αPlus i)) * (αMinus i * (vF i / αMinus i)) := by ring
        _ = uF i * vF i := by rw [h1, h2]
    dsimp only [Pi.div_apply, sF]
    rw [hden_eq, div_mul_div_comm, mul_comm (vF i) (uF i)]
    congr 1
    ring
  have htot : Tendsto (fun i ↦ 1 + sF i * ((Real.cosh (uF i) - 1) / uF i ^ 2) +
      (sF i / vF i) * (Real.sinh (uF i) / uF i)) l (𝓝 (1 - c)) := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds.add hT1).add hT2
  refine htot.congr' ?_
  filter_upwards [htop.eventually_gt_atTop 1,
    hsF0.eventually (eventually_gt_nhds (by norm_num : (-1 / 2 : ℝ) < 0))] with i hap hs
  exact (invMgfPlusOrigin_eq_one_add (by nlinarith)).symm

/-- General dominant-balance pole asymptotic: whenever $\alpha_+ \to +\infty$, $\alpha_- > 0$,
and $\alpha_+ \alpha_- \to 2\sqrt{3}$, the unique real pole $s_+^*$ satisfies
$s_+^* / (-4\sqrt{3}\,e^{-\alpha_+}) \to 1$ (`ap:asymp-MFPT`, line 700). -/
theorem tendsto_realPolePlus_of_asymptotic {ι : Type*} {l : Filter ι}
    {αPlus αMinus : ι → ℝ} (hpos2 : ∀ᶠ i in l, 0 < αMinus i)
    (htop : Tendsto αPlus l atTop)
    (hmul : Tendsto (fun i ↦ αPlus i * αMinus i) l (𝓝 (2 * Real.sqrt 3))) :
    Tendsto (fun i ↦
      realPolePlus (αPlus i) (αMinus i) / (-4 * Real.sqrt 3 * Real.exp (-αPlus i))) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hc1_pos : 0 < 1 + δ := by linarith
  have hc2_pos : 0 < 1 - δ := by linarith
  have hlim1 := tendsto_invMgfPlusOrigin_at_exp_scale hpos2 htop hmul (1 + δ)
  have hlim2 := tendsto_invMgfPlusOrigin_at_exp_scale hpos2 htop hmul (1 - δ)
  have hsq_exp0 : Tendsto (fun i ↦ αPlus i ^ 2 * Real.exp (-αPlus i)) l (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp ((Real.tendsto_exp_div_pow_atTop 2).comp htop)
    refine h1.congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply]
    rw [Real.exp_neg, inv_div]; ring
  filter_upwards [hpos2, htop.eventually_ge_atTop 4,
    hmul.eventually (eventually_gt_nhds (show (1 : ℝ) < 2 * Real.sqrt 3 by
      have := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3); linarith)),
    hmul.eventually (eventually_lt_nhds (show 2 * Real.sqrt 3 < (4 : ℝ) by
      have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2); linarith)),
    hsq_exp0.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 20 by norm_num)),
    hlim1.eventually (eventually_lt_nhds (by linarith : 1 - (1 + δ) < 0)),
    hlim2.eventually (eventually_gt_nhds (by linarith : 0 < 1 - (1 - δ)))] with
    i ham_pos hap_ge hmul_gt hmul_lt hsq_small hf1_neg hf2_pos
  have hap_pos : 0 < αPlus i := by linarith
  have ham_le_ap : αMinus i ≤ αPlus i := by
    have ham_lt1 : αMinus i < 1 := by
      have h : αPlus i * αMinus i < 4 := hmul_lt
      nlinarith
    linarith
  set E := 4 * Real.sqrt 3 * Real.exp (-αPlus i)
  have hE_pos : 0 < E := by positivity
  set s₁ := -(1 + δ) * E
  set s₂ := -(1 - δ) * E
  have hs₁_lt_s₂ : s₁ < s₂ := by dsimp [s₁, s₂]; nlinarith
  have hs₂_lt_0 : s₂ < 0 := by dsimp [s₂]; nlinarith
  have hs₁_gt_am : -αMinus i ^ 2 < s₁ := by
    have ham_lb : 1 < αPlus i * αMinus i := hmul_gt
    have ham2_lb : 1 < αPlus i ^ 2 * αMinus i ^ 2 := by nlinarith
    have hE_lt : (1 + δ) * E < 1 / αPlus i ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hap_pos)]
      have hsq3_lt : Real.sqrt 3 < 2 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp [E]
      nlinarith [Real.exp_pos (-αPlus i)]
    have hinv_le : 1 / αPlus i ^ 2 < αMinus i ^ 2 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hap_pos)]
      linarith [show αMinus i ^ 2 * αPlus i ^ 2 = αPlus i ^ 2 * αMinus i ^ 2 by ring]
    dsimp [s₁]
    linarith
  have hcont : ContinuousOn (invMgfPlusOrigin (αPlus i) (αMinus i)) (Set.Icc s₁ s₂) := by
    intro s hs
    have hM : -αMinus i ^ 2 < s := lt_of_lt_of_le hs₁_gt_am hs.1
    have hP : -αPlus i ^ 2 < s := by nlinarith
    exact (hasDerivAt_invMgfPlusOrigin hP hM).continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_root⟩ := intermediate_value_Ioo hs₁_lt_s₂.le hcont
    ⟨hf1_neg, hf2_pos⟩
  have hs₀_eq : s₀ = realPolePlus (αPlus i) (αMinus i) :=
    (eq_realPolePlus_iff ham_pos ham_le_ap (lt_trans hs₁_gt_am hs₀_mem.1)).mp hs₀_root
  rw [← hs₀_eq, Real.dist_eq]
  have hnegE : -4 * Real.sqrt 3 * Real.exp (-αPlus i) = -E := by dsimp [E]; ring
  rw [hnegE]
  have hneg_pos : -E < 0 := by linarith
  have hlb : 1 - δ < s₀ / (-E) := by
    rw [lt_div_iff_of_neg hneg_pos]
    have : (1 - δ) * (-E) = s₂ := by dsimp [s₂]; ring
    linarith [hs₀_mem.2]
  have hub : s₀ / (-E) < 1 + δ := by
    rw [div_lt_iff_of_neg hneg_pos]
    have : (1 + δ) * (-E) = s₁ := by dsimp [s₁]; ring
    linarith [hs₀_mem.1]
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Dominant-balance asymptotic $s_+^* / (-4\sqrt{3}\,e^{-\alpha_+^{\mathrm{asy}}(p)}) \to 1$ for
the genuine pole $s_+^*$ evaluated at $(\alpha_+^{\mathrm{asy}}(p), \alpha_-^{\mathrm{asy}}(p))$
as $p \to 0^+$. -/
theorem tendsto_realPolePlus_smallDisorder_div_exp :
    Tendsto (fun p : ℝ ↦
      realPolePlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) /
        (-4 * Real.sqrt 3 * Real.exp (-smallDisorderAlphaPlus p))) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_realPolePlus_of_asymptotic
    (eventually_nhdsWithin_of_forall fun _ hp ↦ smallDisorderAlphaMinus_pos hp)
    tendsto_smallDisorderAlphaPlus_atTop ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hap := (smallDisorderAlphaPlus_pos hp).ne'
  rw [smallDisorderAlphaMinus_def, mul_div_cancel₀ _ hap]

/-- Repaired small-disorder logarithmic scaling $s_+^* / (-p (\ln p)^2) \to 1$ as $p \to 0^+$
for the pole at $(\alpha_+^{\mathrm{asy}}(p), \alpha_-^{\mathrm{asy}}(p))$ (`ap:asymp-MFPT`,
line 700). -/
theorem tendsto_realPolePlus_smallDisorder_div_log :
    Tendsto (fun p : ℝ ↦
      realPolePlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) /
        (-p * Real.log p ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hprod := tendsto_realPolePlus_smallDisorder_div_exp.mul tendsto_pole_balance_scale_div
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  have hp0 : p ≠ 0 := hp.1.ne'
  have hlog : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
  have hexp : Real.exp (-smallDisorderAlphaPlus p) ≠ 0 := Real.exp_ne_zero _
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hp0, hlog, hexp, hsq3]

/-- Machine-checked refutation of the literal $-4\sqrt{3}$ prefactor in $s_+^* \sim -4\sqrt{3}\,p
(\ln p)^2$ (`ap:asymp-MFPT`, line 700) for `realPolePlus`. -/
theorem erratum_appendixD2_pole_prefactor :
    ¬ Tendsto (fun p : ℝ ↦
      realPolePlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) /
        (-4 * Real.sqrt 3 * p * Real.log p ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  intro hfalse
  have h1 := tendsto_realPolePlus_smallDisorder_div_log.eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  have h2 := hfalse.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hcomb := h1.and (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
  set p₀ := min (δ / 2) (1 / 2)
  have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_mem : p₀ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
    refine ⟨?_, hp₀_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp₀_pos]
    have : p₀ ≤ δ / 2 := min_le_left _ _
    linarith
  obtain ⟨hlt2, hgt_half, hp_Ioo⟩ := hδ hp₀_mem
  have hp_ne : p₀ ≠ 0 := hp₀_pos.ne'
  have hlog_ne : Real.log p₀ ≠ 0 := (Real.log_neg hp_Ioo.1 hp_Ioo.2).ne
  have hsq3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by linarith
  have hrel : realPolePlus (smallDisorderAlphaPlus p₀) (smallDisorderAlphaMinus p₀) /
      (-p₀ * Real.log p₀ ^ 2) =
      4 * Real.sqrt 3 *
        (realPolePlus (smallDisorderAlphaPlus p₀) (smallDisorderAlphaMinus p₀) /
          (-4 * Real.sqrt 3 * p₀ * Real.log p₀ ^ 2)) := by
    field_simp [hp_ne, hlog_ne, hsq3_ne]
  nlinarith

/-! ### Small-Disorder Asymptotics of the True Optimal MFPT Rates $(\widetilde{\alpha}_+(p),
\widetilde{\alpha}_-(p))$ -/

private lemma cosh_sub_one_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 + x ^ 4 / 24 ≤ Real.cosh x - 1 := by
  have hsinh3 : ∀ t ≥ 0, t + t ^ 3 / 6 ≤ Real.sinh t := fun t ht ↦ by
    have hm : MonotoneOn (fun u ↦ Real.sinh u - u - u ^ 3 / 6) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ ↦ ?_
      have hd : HasDerivAt (fun w ↦ Real.sinh w - w - w ^ 3 / 6)
          (Real.cosh u - 1 - u ^ 2 / 2) u := by
        convert ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)).sub
          ((hasDerivAt_pow 3 u).div_const 6) using 1; ring
      rw [hd.deriv]
      linarith [cosh_sub_one_ge_half_sq u]
    have h0 := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simp at h0; linarith
  have hm : MonotoneOn (fun t ↦ Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun w ↦ Real.cosh w - 1 - w ^ 2 / 2 - w ^ 4 / 24)
        (Real.sinh t - t - t ^ 3 / 6) t := by
      convert (((Real.hasDerivAt_cosh t).sub_const 1).sub
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 4 t).div_const 24) using 1
      ring
    rw [hd.deriv]
    linarith [hsinh3 t (Set.mem_Ioi.mp ht).le]
  have h0 := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp at h0; linarith

private lemma mul_cosh_sub_sinh_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x ∧
      x * Real.cosh x - Real.sinh x ≤ x ^ 3 / 3 + x ^ 5 / 5 := by
  refine ⟨?_, ?_⟩
  · have hm : MonotoneOn (fun t ↦ t * Real.cosh t - Real.sinh t - t ^ 3 / 3) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun w ↦ w * Real.cosh w - Real.sinh w - w ^ 3 / 3)
          (t * Real.sinh t - t ^ 2) t := by
        convert (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
          (Real.hasDerivAt_sinh t)).sub ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
      rw [hd.deriv]
      have hs := sinh_ge_self (Set.mem_Ioi.mp ht).le
      nlinarith [Set.mem_Ioi.mp ht]
    have h0 := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0 hx0
    simp at h0; linarith
  · have hm : MonotoneOn (fun t ↦ t ^ 3 / 3 + t ^ 5 / 5 - (t * Real.cosh t - Real.sinh t))
        (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun w ↦ w ^ 3 / 3 + w ^ 5 / 5 - (w * Real.cosh w - Real.sinh w))
          (t ^ 2 + t ^ 4 - t * Real.sinh t) t := by
        convert (((hasDerivAt_pow 3 t).div_const 3).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub
          (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t))
          using 1; ring
      rw [hd.deriv]
      have hs := sinh_le_cubic_of_le_one ht.1.le ht.2.le
      have hm_le := mul_le_mul_of_nonneg_left hs ht.1.le
      linarith [show t * (t + t ^ 3) = t ^ 2 + t ^ 4 by ring]
    have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
    simp at h0; linarith

private lemma mul_sinh_sub_two_cosh_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 4 / 12 ≤ x * Real.sinh x - 2 * (Real.cosh x - 1) ∧
      x * Real.sinh x - 2 * (Real.cosh x - 1) ≤ x ^ 4 / 12 + x ^ 6 / 30 := by
  refine ⟨?_, ?_⟩
  · have hm : MonotoneOn (fun t ↦ t * Real.sinh t - 2 * (Real.cosh t - 1) - t ^ 4 / 12)
        (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun w ↦ w * Real.sinh w - 2 * (Real.cosh w - 1) - w ^ 4 / 12)
          (t * Real.cosh t - Real.sinh t - t ^ 3 / 3) t := by
        convert (((hasDerivAt_id' t).mul (Real.hasDerivAt_sinh t)).sub
          (((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2)).sub
          ((hasDerivAt_pow 4 t).div_const 12) using 1; ring
      rw [hd.deriv]
      linarith [(mul_cosh_sub_sinh_bounds ht.1.le ht.2.le).1]
    have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
    simp at h0; linarith
  · have hm : MonotoneOn
        (fun t ↦ t ^ 4 / 12 + t ^ 6 / 30 - (t * Real.sinh t - 2 * (Real.cosh t - 1)))
        (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt
          (fun w ↦ w ^ 4 / 12 + w ^ 6 / 30 - (w * Real.sinh w - 2 * (Real.cosh w - 1)))
          (t ^ 3 / 3 + t ^ 5 / 5 - (t * Real.cosh t - Real.sinh t)) t := by
        convert (((hasDerivAt_pow 4 t).div_const 12).add
          ((hasDerivAt_pow 6 t).div_const 30)).sub
          (((hasDerivAt_id' t).mul (Real.hasDerivAt_sinh t)).sub
            (((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2)) using 1; ring
      rw [hd.deriv]
      linarith [(mul_cosh_sub_sinh_bounds ht.1.le ht.2.le).2]
    have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
    simp at h0; linarith

/-- Convergence of the true minimum MFPT $\widetilde{\tau}^{(1)}(p) \to 1 / 2$ as $p \to 0^+$. -/
theorem tendsto_optimalMfpt_zero :
    Tendsto optimalMfpt (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_mfptEnsemble_smallDisorder_zero ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
    rw [optimalMfpt_def, mfptEnsemble_apply]
    have h1 : 1 / 2 ≤ mfptPlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) := by
      rw [mfptPlus_def]
      have hc := cosh_sub_one_ge_half_sq (optimalMfptAlphaPlus p)
      have hs : 0 ≤ (optimalMfptAlphaPlus p / optimalMfptAlphaMinus p) *
          Real.sinh (optimalMfptAlphaPlus p) := by
        have := Real.sinh_pos_iff.mpr ha; positivity
      have hdiv := div_le_div_of_nonneg_right
        (by linarith : optimalMfptAlphaPlus p ^ 2 / 2 ≤
          Real.cosh (optimalMfptAlphaPlus p) +
            (optimalMfptAlphaPlus p / optimalMfptAlphaMinus p) *
              Real.sinh (optimalMfptAlphaPlus p) - 1)
        (sq_nonneg (optimalMfptAlphaPlus p))
      field_simp [ha.ne'] at hdiv ⊢
      linarith
    have h2 : 1 / 2 ≤ mfptPlus (optimalMfptAlphaMinus p) (optimalMfptAlphaPlus p) := by
      rw [mfptPlus_def]
      have hc := cosh_sub_one_ge_half_sq (optimalMfptAlphaMinus p)
      have hs : 0 ≤ (optimalMfptAlphaMinus p / optimalMfptAlphaPlus p) *
          Real.sinh (optimalMfptAlphaMinus p) := by
        have := Real.sinh_pos_iff.mpr hb; positivity
      have hdiv := div_le_div_of_nonneg_right
        (by linarith : optimalMfptAlphaMinus p ^ 2 / 2 ≤
          Real.cosh (optimalMfptAlphaMinus p) +
            (optimalMfptAlphaMinus p / optimalMfptAlphaPlus p) *
              Real.sinh (optimalMfptAlphaMinus p) - 1)
        (sq_nonneg (optimalMfptAlphaMinus p))
      field_simp [hb.ne'] at hdiv ⊢
      linarith
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
    nlinarith [hp.1]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact optimalMfpt_le hp.1 hp.2 (smallDisorderAlphaPlus_pos hp.1)
      (smallDisorderAlphaMinus_pos hp.1)

/-- Divergence $\widetilde{\alpha}_+(p) \to +\infty$ and vanishing $\widetilde{\alpha}_-(p) \to 0$
of the true MFPT-optimal rates as $p \to 0^+$. -/
theorem tendsto_optimalMfptRates_limits :
    Tendsto optimalMfptAlphaPlus (𝓝[>] 0) atTop ∧
      Tendsto optimalMfptAlphaMinus (𝓝[>] 0) (𝓝 0) := by
  have hp_lim : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      ((by fun_prop : Continuous fun p : ℝ ↦ 1 - p).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [sub_zero] at h
  have hub : Tendsto (fun p : ℝ ↦ optimalMfpt p / (1 - p) - 1 / 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun p : ℝ ↦ optimalMfpt p / (1 - p) - 1 / 2)
        (𝓝[>] 0) (𝓝 ((1 / 2) / 1 - 1 / 2)) :=
      (tendsto_optimalMfpt_zero.div hp_lim one_ne_zero).sub tendsto_const_nhds
    norm_num at h
    exact h
  have hbound : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      0 < optimalMfptAlphaPlus p ∧ 0 < optimalMfptAlphaMinus p ∧
        optimalMfptAlphaMinus p ^ 2 / 24 + (optimalMfptAlphaPlus p)⁻¹ ≤
          optimalMfpt p / (1 - p) - 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
    refine ⟨ha, hb, ?_⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hF_le : mfptPlus (optimalMfptAlphaMinus p) (optimalMfptAlphaPlus p) ≤
        optimalMfpt p / (1 - p) := by
      rw [le_div_iff₀ h1p, optimalMfpt_def, mfptEnsemble_apply]
      have hpF : 0 ≤ p * mfptPlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) :=
        mul_nonneg hp.1.le (mfptPlus_pos ha hb).le
      linarith
    have hF_ge : 1 / 2 + optimalMfptAlphaMinus p ^ 2 / 24 + (optimalMfptAlphaPlus p)⁻¹ ≤
        mfptPlus (optimalMfptAlphaMinus p) (optimalMfptAlphaPlus p) := by
      rw [mfptPlus_def]
      have hc := cosh_sub_one_ge_quartic hb.le
      have hs := sinh_ge_self hb.le
      have hsh_div : optimalMfptAlphaMinus p ^ 2 / optimalMfptAlphaPlus p ≤
          (optimalMfptAlphaMinus p / optimalMfptAlphaPlus p) *
            Real.sinh (optimalMfptAlphaMinus p) := by
        have hm := mul_le_mul_of_nonneg_left hs (div_pos hb ha).le
        linarith [show (optimalMfptAlphaMinus p / optimalMfptAlphaPlus p) *
          optimalMfptAlphaMinus p = optimalMfptAlphaMinus p ^ 2 / optimalMfptAlphaPlus p by ring]
      have htot : optimalMfptAlphaMinus p ^ 2 / 2 + optimalMfptAlphaMinus p ^ 4 / 24 +
          optimalMfptAlphaMinus p ^ 2 / optimalMfptAlphaPlus p ≤
          Real.cosh (optimalMfptAlphaMinus p) +
            (optimalMfptAlphaMinus p / optimalMfptAlphaPlus p) *
              Real.sinh (optimalMfptAlphaMinus p) - 1 := by
        linarith
      have hdiv := div_le_div_of_nonneg_right htot (sq_nonneg (optimalMfptAlphaMinus p))
      field_simp [hb.ne', ha.ne'] at hdiv ⊢
      linarith
    linarith
  have hinv_ap0 : Tendsto (fun p : ℝ ↦ (optimalMfptAlphaPlus p)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [hbound] with p hp; exact (inv_pos.mpr hp.1).le
    · filter_upwards [hbound] with p hp
      have : 0 ≤ optimalMfptAlphaMinus p ^ 2 / 24 := by positivity
      linarith [hp.2.2]
  have hsq_bm0 : Tendsto (fun p : ℝ ↦ optimalMfptAlphaMinus p ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hub.const_mul 24) ?_ ?_
    · filter_upwards [hbound] with p _; exact sq_nonneg _
    · filter_upwards [hbound] with p hp
      have : 0 ≤ (optimalMfptAlphaPlus p)⁻¹ := (inv_pos.mpr hp.1).le
      linarith [hp.2.2]
  refine ⟨?_, ?_⟩
  · have hpos_nhds : Tendsto (fun p : ℝ ↦ (optimalMfptAlphaPlus p)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_ap0 ?_
      filter_upwards [hbound] with p hp; exact inv_pos.mpr hp.1
    exact (tendsto_inv_nhdsGT_zero.comp hpos_nhds).congr fun p ↦ inv_inv _
  · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_bm0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hbound] with p hp
    exact Real.sqrt_sq hp.2.1.le

/-- Exact product limit $\widetilde{\alpha}_+(p)\,\widetilde{\alpha}_-(p) \to 2\sqrt{3}$ for the
true optimal MFPT resetting rates as $p \to 0^+$ (`eq:alpha-near0`). -/
theorem tendsto_optimalMfptAlphaMinus_mul :
    Tendsto (fun p : ℝ ↦ optimalMfptAlphaPlus p * optimalMfptAlphaMinus p)
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt 3)) := by
  obtain ⟨hap_top, hbm_zero⟩ := tendsto_optimalMfptRates_limits
  let a := optimalMfptAlphaPlus
  let b := optimalMfptAlphaMinus
  let B₁ : ℝ → ℝ := fun p ↦
    b p * ((a p * Real.sinh (a p) - 2 * (Real.cosh (a p) - 1)) / a p) +
      (a p * Real.cosh (a p) - Real.sinh (a p))
  let B₂ : ℝ → ℝ := fun p ↦
    (b p * Real.sinh (b p) - 2 * (Real.cosh (b p) - 1)) / b p +
      (b p * Real.cosh (b p) - Real.sinh (b p)) / a p
  have hsinh_b : Tendsto (fun p : ℝ ↦ Real.sinh (b p) / b p) (𝓝[>] 0) (𝓝 1) := by
    have hsq0 : Tendsto (fun p : ℝ ↦ b p ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hbm_zero.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hsq0) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
      exact (one_le_div hb).mpr (sinh_ge_self hb.le)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
        hbm_zero.eventually (eventually_le_nhds zero_lt_one)] with p hp hb1
      obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
      rw [div_le_iff₀ hb]
      linarith [sinh_le_cubic_of_le_one hb.le hb1, show (1 + b p ^ 2) * b p = b p + b p ^ 3 by ring]
  have hB₁_lim : Tendsto (fun p : ℝ ↦ B₁ p / (a p * Real.sinh (a p))) (𝓝[>] 0) (𝓝 1) := by
    have hexp2 : Tendsto (fun p : ℝ ↦ Real.exp (-2 * a p)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hap_top)
    have hexp1 : Tendsto (fun p : ℝ ↦ Real.exp (-a p)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hap_top)
    have hcoth : Tendsto (fun p : ℝ ↦ Real.cosh (a p) / Real.sinh (a p)) (𝓝[>] 0) (𝓝 1) := by
      have hq : Tendsto (fun p : ℝ ↦ (1 + Real.exp (-2 * a p)) / (1 - Real.exp (-2 * a p)))
          (𝓝[>] 0) (𝓝 ((1 + 0) / (1 - 0))) :=
        (tendsto_const_nhds.add hexp2).div (tendsto_const_nhds.sub hexp2) (by norm_num)
      simp only [add_zero, sub_zero, div_one] at hq
      refine hq.congr' ?_
      filter_upwards [hap_top.eventually_gt_atTop 1] with p hap
      rw [Real.cosh_eq, Real.sinh_eq]
      have hexp_ne : Real.exp (a p) ≠ 0 := Real.exp_ne_zero _
      have he1 : Real.exp (-a p) = (Real.exp (a p))⁻¹ := Real.exp_neg _
      have he2 : Real.exp (-2 * a p) = (Real.exp (a p))⁻¹ ^ 2 := by
        rw [show -2 * a p = -a p + -a p by ring, Real.exp_add, he1, sq]
      rw [he1, he2]
      have hsh_ne : Real.exp (a p) - (Real.exp (a p))⁻¹ ≠ 0 := by
        have hgt1 : 1 < Real.exp (a p) := Real.one_lt_exp_iff.mpr (by linarith)
        have hlt1 : (Real.exp (a p))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        linarith
      field_simp [hexp_ne, hsh_ne]
    have hcosh_sh : Tendsto (fun p : ℝ ↦ 2 * (Real.cosh (a p) - 1) / (a p * Real.sinh (a p)))
        (𝓝[>] 0) (𝓝 0) := by
      have hnum : Tendsto (fun p : ℝ ↦ 2 * (1 + Real.exp (-2 * a p) - 2 * Real.exp (-a p)) /
          (1 - Real.exp (-2 * a p))) (𝓝[>] 0) (𝓝 2) := by
        have h : Tendsto (fun p : ℝ ↦ 2 * (1 + Real.exp (-2 * a p) - 2 * Real.exp (-a p)) /
            (1 - Real.exp (-2 * a p))) (𝓝[>] 0) (𝓝 (2 * (1 + 0 - 2 * 0) / (1 - 0))) :=
          ((((tendsto_const_nhds (x := (1 : ℝ))).add hexp2).sub
            (hexp1.const_mul 2)).const_mul 2).div
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2) (by norm_num)
        rwa [show (2 : ℝ) * (1 + 0 - 2 * 0) / (1 - 0) = 2 by norm_num] at h
      have hprod := hnum.div_atTop hap_top
      refine hprod.congr' ?_
      filter_upwards [hap_top.eventually_gt_atTop 1] with p hap
      rw [Real.cosh_eq, Real.sinh_eq]
      have hexp_ne : Real.exp (a p) ≠ 0 := Real.exp_ne_zero _
      have he1 : Real.exp (-a p) = (Real.exp (a p))⁻¹ := Real.exp_neg _
      have he2 : Real.exp (-2 * a p) = (Real.exp (a p))⁻¹ ^ 2 := by
        rw [show -2 * a p = -a p + -a p by ring, Real.exp_add, he1, sq]
      rw [he1, he2]
      have hsh_ne : Real.exp (a p) - (Real.exp (a p))⁻¹ ≠ 0 := by
        have hgt1 : 1 < Real.exp (a p) := Real.one_lt_exp_iff.mpr (by linarith)
        have hlt1 : (Real.exp (a p))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        linarith
      have hap_ne : a p ≠ 0 := by linarith
      field_simp [hexp_ne, hsh_ne, hap_ne]
      ring
    have hcomb : Tendsto (fun p : ℝ ↦ (b p / a p) *
        (1 - 2 * (Real.cosh (a p) - 1) / (a p * Real.sinh (a p))) +
        (Real.cosh (a p) / Real.sinh (a p) - 1 / a p)) (𝓝[>] 0) (𝓝 1) := by
      have hr : Tendsto (fun p : ℝ ↦ b p / a p) (𝓝[>] 0) (𝓝 0) := hbm_zero.div_atTop hap_top
      have hi : Tendsto (fun p : ℝ ↦ (1 : ℝ) / a p) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hap_top
      simpa using (hr.mul (tendsto_const_nhds.sub hcosh_sh)).add (hcoth.sub hi)
    refine hcomb.congr' ?_
    filter_upwards [hap_top.eventually_gt_atTop 1] with p hap
    have hap_pos : 0 < a p := by linarith
    have hsh_ne : Real.sinh (a p) ≠ 0 := (Real.sinh_pos_iff.mpr hap_pos).ne'
    dsimp only [B₁]
    field_simp [hap_pos.ne', hsh_ne]
  have hB₂_lim : Tendsto (fun p : ℝ ↦ B₂ p / b p ^ 3) (𝓝[>] 0) (𝓝 (1 / 12)) := by
    have hsq0 : Tendsto (fun p : ℝ ↦ b p ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hbm_zero.pow 2
    have ht1 : Tendsto (fun p : ℝ ↦ (b p * Real.sinh (b p) - 2 * (Real.cosh (b p) - 1)) / b p ^ 4)
        (𝓝[>] 0) (𝓝 (1 / 12)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (hsq0.div_const 30)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
          hbm_zero.eventually (eventually_le_nhds zero_lt_one)] with p hp hb1
        obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
        rw [le_div_iff₀ (pow_pos hb 4)]
        linarith [(mul_sinh_sub_two_cosh_bounds hb.le hb1).1]
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
          hbm_zero.eventually (eventually_le_nhds zero_lt_one)] with p hp hb1
        obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
        rw [div_le_iff₀ (pow_pos hb 4)]
        linarith [(mul_sinh_sub_two_cosh_bounds hb.le hb1).2,
          show (1 / 12 + b p ^ 2 / 30) * b p ^ 4 = b p ^ 4 / 12 + b p ^ 6 / 30 by ring]
    have ht2_part : Tendsto (fun p : ℝ ↦ (b p * Real.cosh (b p) - Real.sinh (b p)) / b p ^ 3)
        (𝓝[>] 0) (𝓝 (1 / 3)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (hsq0.div_const 5)) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
          hbm_zero.eventually (eventually_le_nhds zero_lt_one)] with p hp hb1
        obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
        rw [le_div_iff₀ (pow_pos hb 3)]
        linarith [(mul_cosh_sub_sinh_bounds hb.le hb1).1]
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
          hbm_zero.eventually (eventually_le_nhds zero_lt_one)] with p hp hb1
        obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
        rw [div_le_iff₀ (pow_pos hb 3)]
        linarith [(mul_cosh_sub_sinh_bounds hb.le hb1).2,
          show (1 / 3 + b p ^ 2 / 5) * b p ^ 3 = b p ^ 3 / 3 + b p ^ 5 / 5 by ring]
    have ht2 : Tendsto
        (fun p : ℝ ↦ (1 / a p) * ((b p * Real.cosh (b p) - Real.sinh (b p)) / b p ^ 3))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hap_top).mul ht2_part
      rwa [zero_mul] at h
    have h12 := ht1.add ht2
    rw [add_zero] at h12
    refine h12.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
    dsimp only [B₂, a, b] at ha hb ⊢
    field_simp [hb.ne', ha.ne']
  have hsq_lim : Tendsto (fun p : ℝ ↦ (a p * b p) ^ 2) (𝓝[>] 0) (𝓝 12) := by
    have hq := hsinh_b.div (hB₁_lim.mul hB₂_lim) (by norm_num)
    have hval : (1 : ℝ) / (1 * (1 / 12)) = 12 := by norm_num
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    obtain ⟨ha, hb, hd1, hd2⟩ := optimalMfptRates_spec hp.1 hp.2
    have hsh_a : Real.sinh (a p) ≠ 0 := (Real.sinh_pos_iff.mpr ha).ne'
    have heq1 : p * B₁ p = (1 - p) * Real.sinh (b p) := by
      have hfun : (fun x ↦ mfptEnsemble p x (b p)) =
          fun x ↦ p * mfptPlus x (b p) + (1 - p) * mfptPlus (b p) x := by
        ext x; exact mfptEnsemble_apply p x (b p)
      have hd1' := hd1
      rw [hfun] at hd1'
      have hd := ((((hasDerivAt_mfptPlus_left ha.ne' hb.ne').const_mul p).add
        ((hasDerivAt_mfptPlus_right hb.ne' ha.ne').const_mul (1 - p))).deriv).symm.trans hd1'
      have hm := congrArg (fun z ↦ a p ^ 2 * b p * z) hd
      dsimp only [B₁, a, b] at hm ⊢
      field_simp [ha.ne', hb.ne'] at hm ⊢
      linarith
    have heq2 : (1 - p) * B₂ p = p * (Real.sinh (a p) / a p) := by
      have hfun : (fun y ↦ mfptEnsemble p (a p) y) =
          fun y ↦ p * mfptPlus (a p) y + (1 - p) * mfptPlus y (a p) := by
        ext y; exact mfptEnsemble_apply p (a p) y
      have hd2' := hd2
      rw [hfun] at hd2'
      have hd := ((((hasDerivAt_mfptPlus_right ha.ne' hb.ne').const_mul p).add
        ((hasDerivAt_mfptPlus_left hb.ne' ha.ne').const_mul (1 - p))).deriv).symm.trans hd2'
      have hm := congrArg (fun z ↦ b p ^ 2 * z) hd
      dsimp only [B₂, a, b] at hm ⊢
      field_simp [ha.ne', hb.ne'] at hm ⊢
      linarith
    have hp_ne : p ≠ 0 := hp.1.ne'
    have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
    have hB1_eq : B₁ p = (1 - p) * Real.sinh (b p) / p := by
      rw [eq_div_iff hp_ne]; linarith
    have hB2_eq : B₂ p = p * Real.sinh (a p) / ((1 - p) * a p) := by
      rw [eq_div_iff (mul_ne_zero h1p_ne ha.ne')]
      have := congrArg (· * a p) heq2
      dsimp only [a] at ha this ⊢
      field_simp [ha.ne'] at this ⊢
      linarith
    dsimp only [Pi.div_apply]
    rw [hB1_eq, hB2_eq]
    dsimp only [a, b] at hsh_a ⊢
    field_simp [ha.ne', hb.ne', hsh_a, hp_ne, h1p_ne]
  have hsqrt := (Real.continuous_sqrt.tendsto 12).comp hsq_lim
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
  exact Real.sqrt_sq (mul_pos ha hb).le

/-- Exact exponential scaling $p\,\widetilde{\alpha}_+(p)^2\,e^{\widetilde{\alpha}_+(p)} \to
4\sqrt{3}$ as $p \to 0^+$. -/
theorem tendsto_mul_sq_exp_optimalMfptAlphaPlus :
    Tendsto (fun p : ℝ ↦
      p * optimalMfptAlphaPlus p ^ 2 * Real.exp (optimalMfptAlphaPlus p))
      (𝓝[>] 0) (𝓝 (4 * Real.sqrt 3)) := by
  obtain ⟨hap_top, hbm_zero⟩ := tendsto_optimalMfptRates_limits
  let a := optimalMfptAlphaPlus
  let b := optimalMfptAlphaMinus
  have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      ((by fun_prop : Continuous fun p : ℝ ↦ 1 - p).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [sub_zero] at h
  have hsinh_b : Tendsto (fun p : ℝ ↦ Real.sinh (b p) / b p) (𝓝[>] 0) (𝓝 1) := by
    have hsq0 : Tendsto (fun p : ℝ ↦ b p ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hbm_zero.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hsq0) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
      exact (one_le_div hb).mpr (sinh_ge_self hb.le)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
        hbm_zero.eventually (eventually_le_nhds zero_lt_one)] with p hp hb1
      obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
      rw [div_le_iff₀ hb]
      linarith [sinh_le_cubic_of_le_one hb.le hb1, show (1 + b p ^ 2) * b p = b p + b p ^ 3 by ring]
  have hexp_ratio : Tendsto (fun p : ℝ ↦
      (b p * ((a p * Real.sinh (a p) - 2 * (Real.cosh (a p) - 1)) / a p) +
        (a p * Real.cosh (a p) - Real.sinh (a p))) / (a p * Real.exp (a p) / 2))
      (𝓝[>] 0) (𝓝 1) := by
    have hexp2 : Tendsto (fun p : ℝ ↦ Real.exp (-2 * a p)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) hap_top)
    have hexp1 : Tendsto (fun p : ℝ ↦ Real.exp (-a p)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hap_top)
    have hi : Tendsto (fun p : ℝ ↦ (1 : ℝ) / a p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hap_top
    have hc : Tendsto (fun p : ℝ ↦
        (b p / a p ^ 2) * (a p * (1 - Real.exp (-2 * a p)) -
          2 * (1 + Real.exp (-2 * a p) - 2 * Real.exp (-a p))) +
        ((1 + Real.exp (-2 * a p)) - (1 / a p) * (1 - Real.exp (-2 * a p))))
        (𝓝[>] 0) (𝓝 1) := by
      have hsub1 : Tendsto (fun p : ℝ ↦ (b p / a p) * (1 - Real.exp (-2 * a p)) -
          (2 * b p / a p ^ 2) * (1 + Real.exp (-2 * a p) - 2 * Real.exp (-a p)))
          (𝓝[>] 0) (𝓝 0) := by
        have hba1 : Tendsto (fun p : ℝ ↦ b p / a p) (𝓝[>] 0) (𝓝 0) :=
          hbm_zero.div_atTop hap_top
        have hba2 : Tendsto (fun p : ℝ ↦ 2 * b p / a p ^ 2) (𝓝[>] 0) (𝓝 0) :=
          (hbm_zero.const_mul 2).div_atTop ((tendsto_pow_atTop two_ne_zero).comp hap_top)
        simpa using (hba1.mul (tendsto_const_nhds.sub hexp2)).sub
          (hba2.mul ((tendsto_const_nhds.add hexp2).sub (hexp1.const_mul 2)))
      have hsub2 : Tendsto (fun p : ℝ ↦
          (1 + Real.exp (-2 * a p)) - (1 / a p) * (1 - Real.exp (-2 * a p)))
          (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds.add hexp2).sub (hi.mul (tendsto_const_nhds.sub hexp2))
      have hsub := hsub1.add hsub2
      rw [zero_add] at hsub
      refine hsub.congr' ?_
      filter_upwards [hap_top.eventually_gt_atTop 1] with p hap
      have hap_ne : a p ≠ 0 := by linarith
      field_simp [hap_ne]
    refine hc.congr' ?_
    filter_upwards [hap_top.eventually_gt_atTop 1] with p hap
    have hap_ne : a p ≠ 0 := by linarith
    have hexp_ne : Real.exp (a p) ≠ 0 := Real.exp_ne_zero _
    rw [Real.cosh_eq, Real.sinh_eq]
    have he1 : Real.exp (-a p) = (Real.exp (a p))⁻¹ := Real.exp_neg _
    have he2 : Real.exp (-2 * a p) = (Real.exp (a p))⁻¹ ^ 2 := by
      rw [show -2 * a p = -a p + -a p by ring, Real.exp_add, he1, sq]
    rw [he1, he2]
    field_simp [hap_ne, hexp_ne]
  have htot := (((h1p.mul hsinh_b).mul tendsto_optimalMfptAlphaMinus_mul).const_mul 2).div
    hexp_ratio one_ne_zero
  have hval : 2 * (1 * 1 * (2 * Real.sqrt 3)) / 1 = 4 * Real.sqrt 3 := by ring
  rw [hval] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hexp_ratio.eventually (eventually_gt_nhds zero_lt_one)] with p hp hpos_rat
  obtain ⟨ha, hb, hd1, _⟩ := optimalMfptRates_spec hp.1 hp.2
  have heq1 : p * (b p * ((a p * Real.sinh (a p) - 2 * (Real.cosh (a p) - 1)) / a p) +
      (a p * Real.cosh (a p) - Real.sinh (a p))) = (1 - p) * Real.sinh (b p) := by
    have hfun : (fun x ↦ mfptEnsemble p x (b p)) =
        fun x ↦ p * mfptPlus x (b p) + (1 - p) * mfptPlus (b p) x := by
      ext x; exact mfptEnsemble_apply p x (b p)
    have hd1' := hd1
    rw [hfun] at hd1'
    have hd := ((((hasDerivAt_mfptPlus_left ha.ne' hb.ne').const_mul p).add
      ((hasDerivAt_mfptPlus_right hb.ne' ha.ne').const_mul (1 - p))).deriv).symm.trans hd1'
    have hm := congrArg (fun z ↦ a p ^ 2 * b p * z) hd
    dsimp only [a, b] at hm ⊢
    field_simp [ha.ne', hb.ne'] at hm ⊢
    linarith
  have hexp_ne : Real.exp (a p) ≠ 0 := Real.exp_ne_zero _
  have hB1_ne : b p * ((a p * Real.sinh (a p) - 2 * (Real.cosh (a p) - 1)) / a p) +
      (a p * Real.cosh (a p) - Real.sinh (a p)) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hpos_rat
    linarith
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hB1_eq : b p * ((a p * Real.sinh (a p) - 2 * (Real.cosh (a p) - 1)) / a p) +
      (a p * Real.cosh (a p) - Real.sinh (a p)) = (1 - p) * Real.sinh (b p) / p := by
    rw [eq_div_iff hp_ne]; linarith
  dsimp only [Pi.div_apply]
  rw [hB1_eq]
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hsh_b : Real.sinh (b p) ≠ 0 := (Real.sinh_pos_iff.mpr hb).ne'
  dsimp only [a, b] at hexp_ne hsh_b ⊢
  field_simp [ha.ne', hb.ne', hexp_ne, hp_ne, h1p_ne, hsh_b]

/-- Small-disorder asymptotic equivalence $\widetilde{\alpha}_+(p) /
(2 W_0(3^{1/4}/\sqrt{p})) \to 1$ for the true optimal right resetting rate (`eq:alpha-near0`). -/
theorem tendsto_optimalMfptAlphaPlus_ratio :
    Tendsto (fun p : ℝ ↦ optimalMfptAlphaPlus p / smallDisorderAlphaPlus p)
      (𝓝[>] 0) (𝓝 1) := by
  let z : ℝ → ℝ := fun p ↦ (3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p
  let c : ℝ → ℝ := fun p ↦
    Real.sqrt ((p * optimalMfptAlphaPlus p ^ 2 * Real.exp (optimalMfptAlphaPlus p)) /
      (4 * Real.sqrt 3))
  have hc_lim : Tendsto c (𝓝[>] 0) (𝓝 1) := by
    have h1 := tendsto_mul_sq_exp_optimalMfptAlphaPlus.div_const (4 * Real.sqrt 3)
    rw [div_self (by positivity)] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rw [Real.sqrt_one] at h2
    exact h2
  have hz_top : Tendsto z (𝓝[>] 0) atTop := tendsto_three_rpow_div_sqrt_atTop
  have hcz_top : Tendsto (fun p : ℝ ↦ c p * z p) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hz_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hc_lim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      self_mem_nhdsWithin] with p hc hp
    have hz_pos : 0 < z p := lambertW_arg_pos hp
    exact mul_le_mul_of_nonneg_right hc.le hz_pos.le
  have hW_cz : Tendsto (fun p ↦ Real.lambertW (c p * z p) / Real.log (c p * z p))
      (𝓝[>] 0) (𝓝 1) := Real.tendsto_lambertW_div_log_atTop.comp hcz_top
  have hW_z : Tendsto (fun p ↦ Real.lambertW (z p) / Real.log (z p))
      (𝓝[>] 0) (𝓝 1) := Real.tendsto_lambertW_div_log_atTop.comp hz_top
  have hlog_ratio : Tendsto (fun p ↦ Real.log (c p * z p) / Real.log (z p))
      (𝓝[>] 0) (𝓝 1) := by
    have hlog_c : Tendsto (fun p ↦ Real.log (c p)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hc_lim
      rwa [Real.log_one] at h
    have hlog_z_top : Tendsto (fun p ↦ Real.log (z p)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hz_top
    have hq : Tendsto (fun p ↦ 1 + Real.log (c p) / Real.log (z p)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hlog_c.div_atTop hlog_z_top)
    refine hq.congr' ?_
    filter_upwards [hc_lim.eventually (eventually_gt_nhds zero_lt_one),
      hz_top.eventually_gt_atTop 2] with p hc hz
    have hz_pos : 0 < z p := by linarith
    have hlogz_ne : Real.log (z p) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_mul hc.ne' hz_pos.ne']
    field_simp [hlogz_ne]
    ring
  have hcomb := (hW_cz.mul hlog_ratio).div hW_z one_ne_zero
  simp only [mul_one, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hc_lim.eventually (eventually_gt_nhds zero_lt_one),
    hz_top.eventually_gt_atTop 2, hcz_top.eventually_gt_atTop 2] with p hp hc hz hcz
  obtain ⟨ha, _, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
  have ha_eq : optimalMfptAlphaPlus p = 2 * Real.lambertW (c p * z p) := by
    have hmul_id : (optimalMfptAlphaPlus p / 2) * Real.exp (optimalMfptAlphaPlus p / 2) =
        c p * z p := by
      have hp0 : 0 < p := hp.1
      have hlhs_pos : 0 ≤ (optimalMfptAlphaPlus p / 2) *
          Real.exp (optimalMfptAlphaPlus p / 2) := by positivity
      have hrhs_pos : 0 ≤ c p * z p := by positivity
      rw [← Real.sqrt_sq hlhs_pos, ← Real.sqrt_sq hrhs_pos]
      congr 1
      dsimp only [c, z]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, div_pow,
        three_rpow_quarter_sq, Real.sq_sqrt hp0.le, sq (Real.exp _), ← Real.exp_add, add_halves]
      have hp_ne : p ≠ 0 := hp0.ne'
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hp_ne, hsq3]
      ring
    have hW := Real.lambertW_mul_exp_self (w := optimalMfptAlphaPlus p / 2) (by linarith)
    rw [hmul_id] at hW
    linarith
  have hsmall_eq : smallDisorderAlphaPlus p = 2 * Real.lambertW (z p) :=
    smallDisorderAlphaPlus_def p
  rw [ha_eq, hsmall_eq]
  have hWz_ne : Real.lambertW (z p) ≠ 0 := (Real.lambertW_pos (by linarith)).ne'
  have hlogz_ne : Real.log (z p) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogcz_ne : Real.log (c p * z p) ≠ 0 := (Real.log_pos (by linarith)).ne'
  dsimp only [Pi.div_apply]
  field_simp [hWz_ne, hlogz_ne, hlogcz_ne]

/-- Small-disorder asymptotic equivalence $\widetilde{\alpha}_-(p) / \alpha_-^{\mathrm{asy}}(p)
\to 1$ for the true optimal left resetting rate (`eq:alpha-near0`). -/
theorem tendsto_optimalMfptAlphaMinus_ratio :
    Tendsto (fun p : ℝ ↦ optimalMfptAlphaMinus p / smallDisorderAlphaMinus p)
      (𝓝[>] 0) (𝓝 1) := by
  have hprod := (tendsto_optimalMfptAlphaMinus_mul.div_const (2 * Real.sqrt 3)).div
    tendsto_optimalMfptAlphaPlus_ratio one_ne_zero
  rw [div_self (by positivity), div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  obtain ⟨ha, _, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
  have hap := (smallDisorderAlphaPlus_pos hp.1).ne'
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  dsimp only [Pi.div_apply]
  rw [smallDisorderAlphaMinus_def]
  field_simp [ha.ne', hap, hsq3]

/-- Divergence of the true standard deviation at minimum MFPT,
$\lim_{p \to 0^+} \widetilde{\sigma}_\tau(p) = +\infty$ (Abstract, Section 4.3, Conclusions). -/
theorem tendsto_stdAtOptimalMfpt_atTop :
    Tendsto stdAtOptimalMfpt (𝓝[>] 0) atTop := by
  obtain ⟨hap_top, hbm_zero⟩ := tendsto_optimalMfptRates_limits
  have h2_top : Tendsto (fun p : ℝ ↦
      secondMomentEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p))
      (𝓝[>] 0) atTop := by
    have hexp_growth : Tendsto (fun p : ℝ ↦
        (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2) / 16)
        (𝓝[>] 0) atTop :=
      ((Real.tendsto_exp_div_pow_atTop 2).comp hap_top).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hexp_growth
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      hap_top.eventually_ge_atTop 10,
      hbm_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      tendsto_mul_sq_exp_optimalMfptAlphaPlus.eventually
        (eventually_gt_nhds (show (4 : ℝ) < 4 * Real.sqrt 3 by
          have := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3); linarith)),
      tendsto_optimalMfptAlphaMinus_mul.eventually
        (eventually_lt_nhds (show 2 * Real.sqrt 3 < (4 : ℝ) by
          have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2);
          linarith))] with p hp hap10 hbm1 hpe_gt hab_lt
    obtain ⟨ha, hb, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
    have hlb := secondMomentPlus_lower_bound hap10 hb (by linarith)
    have hnn : 0 ≤ (1 - p) * secondMomentPlus (optimalMfptAlphaMinus p)
        (optimalMfptAlphaPlus p) :=
      mul_nonneg (sub_nonneg.mpr hp.2.le) (secondMomentPlus_nonneg_of_small_large hb hap10)
    have hab_sq : (optimalMfptAlphaPlus p * optimalMfptAlphaMinus p) ^ 2 ≤ 16 := by
      nlinarith [mul_pos ha hb]
    have hstep : (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2) / 16 ≤
        p * (Real.exp (2 * optimalMfptAlphaPlus p) /
          (4 * optimalMfptAlphaMinus p ^ 2 * optimalMfptAlphaPlus p ^ 2)) := by
      have he2 : Real.exp (2 * optimalMfptAlphaPlus p) =
          Real.exp (optimalMfptAlphaPlus p) * Real.exp (optimalMfptAlphaPlus p) := by
        rw [two_mul, Real.exp_add]
      rw [he2, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : 4 * optimalMfptAlphaMinus p ^ 2 * optimalMfptAlphaPlus p ^ 2 ≤ 64 := by
        linarith [show 4 * optimalMfptAlphaMinus p ^ 2 * optimalMfptAlphaPlus p ^ 2 =
          4 * (optimalMfptAlphaPlus p * optimalMfptAlphaMinus p) ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_right h1
        (div_nonneg (Real.exp_pos (optimalMfptAlphaPlus p)).le
          (sq_nonneg (optimalMfptAlphaPlus p)))
      have h3 : 64 * (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2) ≤
          16 * ((p * optimalMfptAlphaPlus p ^ 2 * Real.exp (optimalMfptAlphaPlus p)) *
            (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2)) := by
        have hpos_div : 0 ≤ Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2 := by
          positivity
        nlinarith
      have h4 : (p * optimalMfptAlphaPlus p ^ 2 * Real.exp (optimalMfptAlphaPlus p)) *
          (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2) =
          p * (Real.exp (optimalMfptAlphaPlus p) * Real.exp (optimalMfptAlphaPlus p)) := by
        field_simp [ha.ne']
      rw [h4] at h3
      linarith [show (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2) *
          (4 * optimalMfptAlphaMinus p ^ 2 * optimalMfptAlphaPlus p ^ 2) =
        (4 * optimalMfptAlphaMinus p ^ 2 * optimalMfptAlphaPlus p ^ 2) *
          (Real.exp (optimalMfptAlphaPlus p) / optimalMfptAlphaPlus p ^ 2) by ring]
    have hstep2 := hstep.trans (mul_le_mul_of_nonneg_left hlb hp.1.le)
    rw [secondMomentEnsemble_apply]
    linarith
  have hvar_top : Tendsto (fun p : ℝ ↦
      varianceEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p))
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (h2_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [tendsto_optimalMfpt_zero.eventually
      (Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
    rw [Real.dist_eq, abs_lt, optimalMfpt_def] at hp
    rw [varianceEnsemble_def]
    nlinarith [hp.1, hp.2]
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop_of_monotone Real.sqrt_monotone fun b ↦
      ⟨max 0 b ^ 2, by rw [Real.sqrt_sq (le_max_left 0 b)]; exact le_max_right 0 b⟩
  refine (hsqrt.comp hvar_top).congr fun p ↦ ?_
  rw [Function.comp_apply, stdAtOptimalMfpt_def, stdEnsemble_def]

/-- Logarithmic scaling $s_+^* / (-p (\ln p)^2) \to 1$ as $p \to 0^+$ for the genuine pole
evaluated at the true MFPT-optimal rates $(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p))$. -/
theorem tendsto_realPolePlus_optimalMfpt_div_log :
    Tendsto (fun p : ℝ ↦
      realPolePlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) /
        (-p * Real.log p ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨hap_top, _⟩ := tendsto_optimalMfptRates_limits
  have hpole_exp : Tendsto (fun p : ℝ ↦
      realPolePlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) /
        (-4 * Real.sqrt 3 * Real.exp (-optimalMfptAlphaPlus p))) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_realPolePlus_of_asymptotic ?_ hap_top tendsto_optimalMfptAlphaMinus_mul
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    exact (optimalMfptRates_spec hp.1 hp.2).2.1
  have hap_log : Tendsto (fun p : ℝ ↦ optimalMfptAlphaPlus p / Real.log p⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_optimalMfptAlphaPlus_ratio.mul tendsto_smallDisorderAlphaPlus_div_log
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hap := (smallDisorderAlphaPlus_pos hp).ne'
    field_simp [hap]
  have hexp_log : Tendsto (fun p : ℝ ↦
      (4 * Real.sqrt 3 * Real.exp (-optimalMfptAlphaPlus p)) / (p * Real.log p ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
    have h := ((hap_log.pow 2).div (tendsto_mul_sq_exp_optimalMfptAlphaPlus.div_const
      (4 * Real.sqrt 3)) (by rw [div_self (by positivity)]; exact one_ne_zero))
    rw [div_self (by positivity), one_pow, div_one] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    obtain ⟨ha, _, _, _⟩ := optimalMfptRates_spec hp.1 hp.2
    have hp_ne : p ≠ 0 := hp.1.ne'
    have hlog_ne : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    have hexp_ne : Real.exp (optimalMfptAlphaPlus p) ≠ 0 := Real.exp_ne_zero _
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp only [Pi.div_apply]
    rw [Real.log_inv, div_neg, neg_sq, Real.exp_neg]
    field_simp [ha.ne', hp_ne, hlog_ne, hexp_ne, hsq3]
  have hprod := hpole_exp.mul hexp_log
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hlog_ne : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
  have hexp_ne : Real.exp (-optimalMfptAlphaPlus p) ≠ 0 := Real.exp_ne_zero _
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hp_ne, hlog_ne, hexp_ne, hsq3]

/-- Vanishing of the pole $s_+^*(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p)) \to 0$ as
$p \to 0^+$ (Section 3, line 314; Appendix D, line 593). -/
theorem tendsto_realPolePlus_optimalMfpt_zero :
    Tendsto (fun p : ℝ ↦
      realPolePlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, hbm_zero⟩ := tendsto_optimalMfptRates_limits
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hbm_zero.pow 2).neg) tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with p hp
    obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 (by linarith [hp.2])
    have hlt := optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus hp.1 hp.2
    exact (realPolePlus_mem_Ioo hb hlt.le).1.le
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with p hp
    obtain ⟨_, hb, _, _⟩ := optimalMfptRates_spec hp.1 (by linarith [hp.2])
    have hlt := optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus hp.1 hp.2
    exact (realPolePlus_mem_Ioo hb hlt.le).2.le

/-- Refutation of the $-4\sqrt{3}$ prefactor in $s_+^* \sim -4\sqrt{3}\,p (\ln p)^2$ evaluated at
the true MFPT-optimal rates $(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p))$. -/
theorem erratum_appendixD2_optimalMfpt_pole_prefactor :
    ¬ Tendsto (fun p : ℝ ↦
      realPolePlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) /
        (-4 * Real.sqrt 3 * p * Real.log p ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  intro hfalse
  have h1 := tendsto_realPolePlus_optimalMfpt_div_log.eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  have h2 := hfalse.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hcomb := h1.and (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
  set p₀ := min (δ / 2) (1 / 2)
  have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_mem : p₀ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
    refine ⟨?_, hp₀_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp₀_pos]
    have : p₀ ≤ δ / 2 := min_le_left _ _
    linarith
  obtain ⟨hlt2, hgt_half, hp_Ioo⟩ := hδ hp₀_mem
  have hp_ne : p₀ ≠ 0 := hp₀_pos.ne'
  have hlog_ne : Real.log p₀ ≠ 0 := (Real.log_neg hp_Ioo.1 hp_Ioo.2).ne
  have hsq3_gt1 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by linarith
  have hrel : realPolePlus (optimalMfptAlphaPlus p₀) (optimalMfptAlphaMinus p₀) /
      (-p₀ * Real.log p₀ ^ 2) =
      4 * Real.sqrt 3 *
        (realPolePlus (optimalMfptAlphaPlus p₀) (optimalMfptAlphaMinus p₀) /
          (-4 * Real.sqrt 3 * p₀ * Real.log p₀ ^ 2)) := by
    field_simp [hp_ne, hlog_ne, hsq3_ne]
  nlinarith

end Papers.arxiv_2305_14245
