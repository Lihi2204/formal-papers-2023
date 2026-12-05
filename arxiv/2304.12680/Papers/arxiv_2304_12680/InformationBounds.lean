module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v1), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_12680.Defs
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Information-Theoretic Divergence and AWGN Capacity Bounds

Information-theoretic lemmas for the minimax regret lower bound of Mayekar, Scarlett, and Tan
(`arXiv:2304.12680v1`, Section 3 and Appendix B) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Fact 1 (`\ref{fact1}`)**: relative entropy bounded by Pearson $\chi^2$-divergence
  (`klDiv_le_chiSqDiv`, `toReal_klDiv_le_toReal_chiSqDiv`).
* **Fact 2 (`\ref{fact2}`)**: Pearson $\chi^2$-divergence bounded by a multiple of relative entropy
  under a bounded Radon–Nikodym derivative (`chiSqDiv_le_mul_klDiv_of_rnDeriv_le`,
  `chiSqDiv_le_four_mul_klDiv_of_rnDeriv_le_two`).
* **Symmetric two-point mixture and Rademacher AWGN bounds** (Appendix B, lines 1148–1189):
  quadratic bound on $D(\frac{1}{2} p_1 + \frac{1}{2} p_2 \Vert (\frac{1}{2} + \Delta) p_1 +
  (\frac{1}{2} - \Delta) p_2)$ (`klDiv_symm_mix_le`), binary-input AWGN capacity bound
  (`channelMutualInfo_rademacher_awgn_le`), and their combination (`klDiv_rademacher_awgn_le`).
* **Lemma B.1 (`\ref{e:KL_ineq}`)**: chain-rule divergence decomposition for $T$-round bandit
  transcripts under two bandit instances agreeing off arm $j$ (`klDiv_transcriptLaw_le`).
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Elementary logarithmic and divergence inequalities -/

section DivergenceComparisons

/-- Elementary logarithmic inequality `log(1 + x) ≤ log(1 + c) * (1 + x / c)` for `0 ≤ x` and
`0 < c`. -/
theorem log_one_add_le_log_one_add_mul_one_add_div {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    Real.log (1 + x) ≤ Real.log (1 + c) * (1 + x / c) := by
  have hc1 : 0 < 1 + c := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have h1 : Real.log (1 + x) - Real.log (1 + c) ≤ (c / (1 + c)) * (x / c) := by
    rw [← Real.log_div hx1.ne' hc1.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx1 hc1)
    have hfrac : (1 + x) / (1 + c) - 1 ≤ (c / (1 + c)) * (x / c) := by
      have heq : (c / (1 + c)) * (x / c) = x / (1 + c) := by field_simp [hc.ne']
      rw [heq, div_sub_one hc1.ne']
      exact div_le_div_of_nonneg_right (by linarith) hc1.le
    exact hlog.trans hfrac
  have h2 : c / (1 + c) ≤ Real.log (1 + c) := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hc1)
    rw [Real.log_inv] at hlog
    have hfrac : 1 - (1 + c)⁻¹ = c / (1 + c) := by
      field_simp [hc1.ne']; ring
    linarith
  have h3 : (c / (1 + c)) * (x / c) ≤ Real.log (1 + c) * (x / c) :=
    mul_le_mul_of_nonneg_right h2 (div_nonneg hx hc.le)
  linarith [show Real.log (1 + c) * (1 + x / c) =
    Real.log (1 + c) + Real.log (1 + c) * (x / c) by ring]

variable {α : Type*} [MeasurableSpace α]

/-- **Fact 1 (`\ref{fact1}`)**: relative entropy is bounded above by Pearson $\chi^2$-divergence
for any finite measures `μ` and `ν`. -/
theorem klDiv_le_chiSqDiv (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν ≤ chiSqDiv μ ν :=
  InformationTheory.klDiv_le_chiSqDiv μ ν

/-- Real-valued form of **Fact 1 (`\ref{fact1}`)**: when `chiSqDiv μ ν ≠ ∞`, `klDiv μ ν` is
finite and `(klDiv μ ν).toReal ≤ (chiSqDiv μ ν).toReal`. -/
theorem toReal_klDiv_le_toReal_chiSqDiv {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hχ : chiSqDiv μ ν ≠ ∞) :
    (klDiv μ ν).toReal ≤ (chiSqDiv μ ν).toReal :=
  ENNReal.toReal_mono hχ (InformationTheory.klDiv_le_chiSqDiv μ ν)

private lemma hasDerivAt_sub_one_sq {x : ℝ} :
    HasDerivAt (fun y : ℝ ↦ (y - 1) * (y - 1)) (2 * (x - 1)) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const (1 : ℝ)
  convert h.fun_mul h using 1; ring

private lemma sq_sub_one_le_two_mul_klFun_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r - 1) ^ 2 ≤ 2 * klFun r := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp [klFun_apply]
  · let f : ℝ → ℝ := fun x ↦ 2 * klFun x - (x - 1) ^ 2
    have hf_anti : AntitoneOn f (Set.Ioc 0 1) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (((hasDerivAt_klFun hx.1.ne').continuousAt.const_mul 2).sub
        (by fun_prop)).continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx
        exact (((hasDerivAt_klFun hx.1.ne').differentiableAt.const_mul 2).sub
          (by fun_prop)).differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx
        have heq : f = fun y ↦ 2 * klFun y - (y - 1) * (y - 1) := by ext y; simp [f, sq]
        have hd : HasDerivAt f (2 * Real.log x - 2 * (x - 1)) x := by
          rw [heq]; exact ((hasDerivAt_klFun hx.1.ne').const_mul 2).sub hasDerivAt_sub_one_sq
        rw [hd.deriv]; linarith [Real.log_le_sub_one_of_pos hx.1])
    have hle := hf_anti ⟨hr_pos, hr1⟩ ⟨zero_lt_one, le_rfl⟩ hr1
    have h1 : f 1 = 0 := by simp [f, klFun_apply]
    dsimp [f] at h1 hle; linarith

private lemma sq_sub_one_le_two_mul_self_mul_klFun_of_one_le {r : ℝ} (hr1 : 1 ≤ r) :
    (r - 1) ^ 2 ≤ 2 * r * klFun r := by
  let g : ℝ → ℝ := fun x ↦ 2 * x * klFun x - (x - 1) * (x - 1)
  have hg_mono : MonotoneOn g (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun x hx ↦ (((continuousAt_id.const_mul 2).mul
      (hasDerivAt_klFun (by linarith [show (1 : ℝ) ≤ x from hx])).continuousAt).sub
      (by fun_prop)).continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (((differentiableAt_id.const_mul 2).mul
        (hasDerivAt_klFun (by linarith [show (1 : ℝ) < x from hx])).differentiableAt).sub
        (by fun_prop)).differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := by linarith [show (1 : ℝ) < x from hx]
      have hprod : HasDerivAt (fun y : ℝ ↦ (2 * y) * klFun y)
          (2 * klFun x + (2 * x) * Real.log x) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).fun_mul (hasDerivAt_klFun hx_pos.ne')
      have hd : HasDerivAt g (4 * klFun x) x := by
        convert hprod.sub hasDerivAt_sub_one_sq using 1; rw [klFun_apply]; ring
      rw [hd.deriv]; exact mul_nonneg (by norm_num) (klFun_nonneg hx_pos.le))
  have hge := hg_mono le_rfl hr1 hr1
  have h1 : g 1 = 0 := by simp [g, klFun_apply]
  dsimp [g] at h1 hge
  linarith [show (r - 1) ^ 2 = (r - 1) * (r - 1) by ring]

/-- **Fact 2 (`\ref{fact2}`)**: if `μ ≪ ν` and the Radon–Nikodym derivative satisfies
`(μ.rnDeriv ν x).toReal ≤ c` `ν`-almost everywhere for `1 ≤ c`, then
`chiSqDiv μ ν ≤ ENNReal.ofReal (2 * c) * klDiv μ ν`. -/
theorem chiSqDiv_le_mul_klDiv_of_rnDeriv_le {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) {c : ℝ} (hc : 1 ≤ c)
    (hbound : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ c) :
    chiSqDiv μ ν ≤ ENNReal.ofReal (2 * c) * klDiv μ ν := by
  rw [chiSqDiv_of_ac hμν, klDiv_eq_lintegral_klFun_of_ac hμν,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hbound] with x hx
  have hr0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
  have hk := klFun_nonneg hr0
  have hpt : ((μ.rnDeriv ν x).toReal - 1) ^ 2 ≤ 2 * c * klFun (μ.rnDeriv ν x).toReal := by
    rcases le_total (μ.rnDeriv ν x).toReal 1 with hr1 | hr1
    · exact (sq_sub_one_le_two_mul_klFun_of_le_one hr0 hr1).trans (by nlinarith)
    · exact (sq_sub_one_le_two_mul_self_mul_klFun_of_one_le hr1).trans (by nlinarith)
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal hpt

/-- Specialization of **Fact 2 (`\ref{fact2}`)** at `c = 2`: when `μ ≪ ν` and
`(μ.rnDeriv ν x).toReal ≤ 2` `ν`-almost everywhere,
`chiSqDiv μ ν ≤ ENNReal.ofReal 4 * klDiv μ ν`. -/
theorem chiSqDiv_le_four_mul_klDiv_of_rnDeriv_le_two {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hbound : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ 2) :
    chiSqDiv μ ν ≤ ENNReal.ofReal 4 * klDiv μ ν := by
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    chiSqDiv_le_mul_klDiv_of_rnDeriv_le hμν (by norm_num : (1 : ℝ) ≤ 2) hbound

end DivergenceComparisons

/-! ### Symmetric two-point mixture divergence bound (Appendix B) -/

section SymmetricMixtureBound

variable {α : Type*} [MeasurableSpace α]

private lemma isProbabilityMeasure_symmMix (p₁ p₂ : Measure α)
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂) :=
  ⟨by simp [add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩

private lemma isProbabilityMeasure_tiltedMix (p₁ p₂ : Measure α)
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] {Δ : ℝ} (hΔ : |Δ| ≤ 1 / 4) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2 + Δ) • p₁ + ENNReal.ofReal (1 / 2 - Δ) • p₂) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [(abs_le.mp hΔ).1]) (by linarith [(abs_le.mp hΔ).2])]
  norm_num

private lemma symmMix_le_two_mul_tiltedMix (p₁ p₂ : Measure α) {Δ : ℝ} (hΔ : |Δ| ≤ 1 / 4) :
    (2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂ ≤
      (2 : ℝ≥0∞) • (ENNReal.ofReal (1 / 2 + Δ) • p₁ + ENNReal.ofReal (1 / 2 - Δ) • p₂) := by
  intro A; simp only [add_apply, smul_apply, smul_eq_mul]
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  have h1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 + Δ) := by
    rw [hhalf, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hΔ).1])
  have h3 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 - Δ) := by
    rw [hhalf, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hΔ).2])
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 bot_le) (mul_le_mul_of_nonneg_right h3 bot_le)

private lemma left_le_two_mul_symmMix (p₁ p₂ : Measure α) :
    p₁ ≤ (2 : ℝ≥0∞) • ((2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂) := by
  intro A; simp only [smul_apply, add_apply, ENNReal.smul_def, smul_eq_mul, mul_add]
  have h2 : (2 : ℝ≥0∞) * (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * p₁ A) = p₁ A := by
    rw [← mul_assoc, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_mul]; norm_num
  rw [h2]; exact le_self_add

private lemma right_le_two_mul_symmMix (p₁ p₂ : Measure α) :
    p₂ ≤ (2 : ℝ≥0∞) • ((2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂) := by
  rw [add_comm]; exact left_le_two_mul_symmMix p₂ p₁

private lemma ac_of_le_two_smul {μ ν : Measure α} (hle : μ ≤ (2 : ℝ≥0∞) • ν) : μ ≪ ν :=
  fun A hA ↦ by simpa [hA] using hle A

private lemma ae_toReal_rnDeriv_le_two {μ ν : Measure α} [SigmaFinite ν]
    (hle : μ ≤ (2 : ℝ≥0∞) • ν) : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ 2 := by
  filter_upwards [MeasureTheory.rnDeriv_le_of_le_smul hle] with x hx
  simpa using ENNReal.toReal_mono (by norm_num) hx

private lemma klDiv_le_ofReal_log_two_of_le_two_smul {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hle : μ ≤ (2 : ℝ≥0∞) • ν) :
    klDiv μ ν ≤ ENNReal.ofReal (Real.log 2) := by
  have hχ_le : chiSqDiv μ ν ≤ 1 := by
    rw [chiSqDiv_of_ac (ac_of_le_two_smul hle)]
    calc ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_toReal_rnDeriv_le_two hle] with x hx
          have h0 : 0 ≤ (μ.rnDeriv ν x).toReal := ENNReal.toReal_nonneg
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = 1 := by simp
  have hχ_ne : chiSqDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hχ_le
  have hχ_real : (chiSqDiv μ ν).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hχ_le
  exact (klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ_ne).trans
    (ENNReal.ofReal_le_ofReal
      (Real.log_le_log (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv μ ν)]) (by linarith)))

/-- Finiteness of `klDiv ((2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂)
(ENNReal.ofReal (1 / 2 + Δ) • p₁ + ENNReal.ofReal (1 / 2 - Δ) • p₂)` for `|Δ| ≤ 1 / 4`. -/
theorem klDiv_symm_mix_ne_top (p₁ p₂ : Measure α) [IsProbabilityMeasure p₁]
    [IsProbabilityMeasure p₂] {Δ : ℝ} (hΔ : |Δ| ≤ 1 / 4) :
    klDiv ((2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂)
      (ENNReal.ofReal (1 / 2 + Δ) • p₁ + ENNReal.ofReal (1 / 2 - Δ) • p₂) ≠ ∞ := by
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂) :=
    isProbabilityMeasure_symmMix p₁ p₂
  have : IsProbabilityMeasure
      (ENNReal.ofReal (1 / 2 + Δ) • p₁ + ENNReal.ofReal (1 / 2 - Δ) • p₂) :=
    isProbabilityMeasure_tiltedMix p₁ p₂ hΔ
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_le_ofReal_log_two_of_le_two_smul (symmMix_le_two_mul_tiltedMix p₁ p₂ hΔ))

private lemma symmMix_pointwise_bound {f₁ f₂ M Q r_q r₁ r₂ Δ : ℝ}
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hΔ : |Δ| ≤ 1 / 4)
    (hM : M = 2⁻¹ * f₁ + 2⁻¹ * f₂) (hQ : Q = (1 / 2 + Δ) * f₁ + (1 / 2 - Δ) * f₂)
    (hrq : r_q * Q = M) (hr₁ : r₁ * M = f₁) (hr₂ : r₂ * M = f₂) :
    Q * (r_q - 1) ^ 2 ≤ 8 * Δ ^ 2 * ((2⁻¹ : ℝ) * (M * (r₁ - 1) ^ 2) +
      (2⁻¹ : ℝ) * (M * (r₂ - 1) ^ 2)) := by
  have hM0 : 0 ≤ M := by linarith
  rcases hM0.eq_or_lt with hMeq | hMpos
  · have hf10 : f₁ = 0 := by linarith
    have hf20 : f₂ = 0 := by linarith
    simp [← hMeq, show Q = 0 by simp [hQ, hf10, hf20]]
  · have hQ_ge : (1 / 2) * M ≤ Q := by
      have hΔ1 := (abs_le.mp hΔ).1; have hΔ2 := (abs_le.mp hΔ).2; nlinarith
    have hQpos : 0 < Q := by linarith
    rw [eq_div_of_mul_eq hQpos.ne' hrq, eq_div_of_mul_eq hMpos.ne' hr₁,
      eq_div_of_mul_eq hMpos.ne' hr₂]
    have hL : Q * (M / Q - 1) ^ 2 = Δ ^ 2 * (f₁ - f₂) ^ 2 / Q := by
      have hMQ : M - Q = -Δ * (f₁ - f₂) := by linarith
      field_simp [hQpos.ne']; linear_combination (M - Q + (-Δ * (f₁ - f₂))) * hMQ
    have hR : 8 * Δ ^ 2 * ((2⁻¹ : ℝ) * (M * (f₁ / M - 1) ^ 2) +
        (2⁻¹ : ℝ) * (M * (f₂ / M - 1) ^ 2)) = Δ ^ 2 * (f₁ - f₂) ^ 2 / ((1 / 2) * M) := by
      have hf1M : f₁ - M = (f₁ - f₂) / 2 := by linarith
      have hf2M : f₂ - M = -(f₁ - f₂) / 2 := by linarith
      field_simp [hMpos.ne']; rw [hf1M, hf2M]; ring
    rw [hL, hR]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hQ_ge

private lemma ae_rnDeriv_nnreal_comb_toReal (p₁ p₂ ξ : Measure α)
    [IsFiniteMeasure p₁] [IsFiniteMeasure p₂] [SigmaFinite ξ] (a b : ℝ≥0) :
    ∀ᵐ x ∂ξ, ((a • p₁ + b • p₂).rnDeriv ξ x).toReal =
      (a : ℝ) * (p₁.rnDeriv ξ x).toReal + (b : ℝ) * (p₂.rnDeriv ξ x).toReal := by
  filter_upwards [Measure.rnDeriv_add' (a • p₁) (b • p₂) ξ,
    Measure.rnDeriv_smul_left' p₁ ξ a, Measure.rnDeriv_smul_left' p₂ ξ b,
    Measure.rnDeriv_lt_top p₁ ξ, Measure.rnDeriv_lt_top p₂ ξ] with x hadd hs1 hs2 hlt1 hlt2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt1.ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt2.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp

/-- **Symmetric two-point mixture KL bound** (Appendix B, lines 1148–1159): for probability
measures `p₁, p₂` and `|Δ| ≤ 1 / 4`, letting `m = (1/2) p₁ + (1/2) p₂` and
`q = (1/2 + Δ) p₁ + (1/2 - Δ) p₂`, we have
`(klDiv m q).toReal ≤ 32 * Δ ^ 2 * ((2⁻¹ : ℝ) * (klDiv p₁ m).toReal +
(2⁻¹ : ℝ) * (klDiv p₂ m).toReal)`. -/
theorem klDiv_symm_mix_le (p₁ p₂ : Measure α) [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    {Δ : ℝ} (hΔ : |Δ| ≤ 1 / 4) :
    let m : Measure α := (2⁻¹ : ℝ≥0) • p₁ + (2⁻¹ : ℝ≥0) • p₂
    let q : Measure α := ENNReal.ofReal (1 / 2 + Δ) • p₁ + ENNReal.ofReal (1 / 2 - Δ) • p₂
    (klDiv m q).toReal ≤
      32 * Δ ^ 2 * ((2⁻¹ : ℝ) * (klDiv p₁ m).toReal + (2⁻¹ : ℝ) * (klDiv p₂ m).toReal) := by
  intro m q
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_symmMix p₁ p₂
  have hq_prob : IsProbabilityMeasure q := isProbabilityMeasure_tiltedMix p₁ p₂ hΔ
  have hmq : m ≪ q := ac_of_le_two_smul (symmMix_le_two_mul_tiltedMix p₁ p₂ hΔ)
  have hp₁m : p₁ ≪ m := ac_of_le_two_smul (left_le_two_mul_symmMix p₁ p₂)
  have hp₂m : p₂ ≪ m := ac_of_le_two_smul (right_le_two_mul_symmMix p₁ p₂)
  set ξ : Measure α := p₁ + p₂
  have hmξ : m ≪ ξ := ((Measure.AbsolutelyContinuous.rfl.add_right p₂).smul_left _).add_left
    ((Measure.AbsolutelyContinuous.rfl.add_right' p₁).smul_left _)
  have hqξ : q ≪ ξ := ((Measure.AbsolutelyContinuous.rfl.add_right p₂).smul_left _).add_left
    ((Measure.AbsolutelyContinuous.rfl.add_right' p₁).smul_left _)
  let a : ℝ≥0 := Real.toNNReal (1 / 2 + Δ)
  let b : ℝ≥0 := Real.toNNReal (1 / 2 - Δ)
  have hq_nnreal : q = a • p₁ + b • p₂ := by
    dsimp only [q, a, b]
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith [(abs_le.mp hΔ).1]),
      ENNReal.ofReal_eq_coe_nnreal (by linarith [(abs_le.mp hΔ).2])]
    congr 1 <;> congr 1 <;>
      exact ENNReal.coe_inj.mpr (Subtype.ext (by
        simp; linarith [(abs_le.mp hΔ).1, (abs_le.mp hΔ).2]))
  have ha_coe : (a : ℝ) = 1 / 2 + Δ := Real.coe_toNNReal _ (by linarith [(abs_le.mp hΔ).1])
  have hb_coe : (b : ℝ) = 1 / 2 - Δ := Real.coe_toNNReal _ (by linarith [(abs_le.mp hΔ).2])
  have hq_rn : ∀ᵐ x ∂ξ, (q.rnDeriv ξ x).toReal =
      (1 / 2 + Δ) * (p₁.rnDeriv ξ x).toReal + (1 / 2 - Δ) * (p₂.rnDeriv ξ x).toReal := by
    filter_upwards [ae_rnDeriv_nnreal_comb_toReal p₁ p₂ ξ a b] with x hx
    simpa [hq_nnreal, ha_coe, hb_coe] using hx
  have hχ_ineq : chiSqDiv m q ≤ ENNReal.ofReal (8 * Δ ^ 2) *
      ((2⁻¹ : ℝ≥0∞) * chiSqDiv p₁ m + (2⁻¹ : ℝ≥0∞) * chiSqDiv p₂ m) := by
    rw [chiSqDiv_of_ac hmq, (lintegral_rnDeriv_mul hqξ (by fun_prop)).symm,
      chiSqDiv_of_ac hp₁m, (lintegral_rnDeriv_mul hmξ (by fun_prop)).symm,
      chiSqDiv_of_ac hp₂m, (lintegral_rnDeriv_mul hmξ (by fun_prop)).symm,
      ← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_rnDeriv_nnreal_comb_toReal p₁ p₂ ξ 2⁻¹ 2⁻¹, hq_rn,
      Measure.rnDeriv_mul_rnDeriv (κ := ξ) hmq, Measure.rnDeriv_mul_rnDeriv (κ := ξ) hp₁m,
      Measure.rnDeriv_mul_rnDeriv (κ := ξ) hp₂m,
      Measure.rnDeriv_lt_top q ξ, Measure.rnDeriv_lt_top m ξ] with
      x hMx hQx hc_mq hc_p1 hc_p2 hlt_q hlt_m
    have hpt := symmMix_pointwise_bound ENNReal.toReal_nonneg ENNReal.toReal_nonneg hΔ
      (by simpa [m] using hMx) hQx
      (by rw [← hc_mq, Pi.mul_apply, ENNReal.toReal_mul])
      (by rw [← hc_p1, Pi.mul_apply, ENNReal.toReal_mul])
      (by rw [← hc_p2, Pi.mul_apply, ENNReal.toReal_mul])
    have hhalf_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_inv_of_pos zero_lt_two]
    rw [← ENNReal.ofReal_toReal hlt_q.ne, ← ENNReal.ofReal_toReal hlt_m.ne, hhalf_eq,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpt
  have hf2_1 := chiSqDiv_le_four_mul_klDiv_of_rnDeriv_le_two hp₁m
    (ae_toReal_rnDeriv_le_two (left_le_two_mul_symmMix p₁ p₂))
  have hf2_2 := chiSqDiv_le_four_mul_klDiv_of_rnDeriv_le_two hp₂m
    (ae_toReal_rnDeriv_le_two (right_le_two_mul_symmMix p₁ p₂))
  have hkl1_ne : klDiv p₁ m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_le_ofReal_log_two_of_le_two_smul (left_le_two_mul_symmMix p₁ p₂))
  have hkl2_ne : klDiv p₂ m ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_le_ofReal_log_two_of_le_two_smul (right_le_two_mul_symmMix p₁ p₂))
  have htotal : klDiv m q ≤
      ENNReal.ofReal (32 * Δ ^ 2) * ((2⁻¹ : ℝ≥0∞) * klDiv p₁ m + (2⁻¹ : ℝ≥0∞) * klDiv p₂ m) := by
    calc klDiv m q ≤ chiSqDiv m q := InformationTheory.klDiv_le_chiSqDiv m q
      _ ≤ ENNReal.ofReal (8 * Δ ^ 2) *
            ((2⁻¹ : ℝ≥0∞) * chiSqDiv p₁ m + (2⁻¹ : ℝ≥0∞) * chiSqDiv p₂ m) := hχ_ineq
      _ ≤ ENNReal.ofReal (8 * Δ ^ 2) *
            ((2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal 4 * klDiv p₁ m) +
              (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal 4 * klDiv p₂ m)) := by gcongr
      _ = ENNReal.ofReal (32 * Δ ^ 2) *
            ((2⁻¹ : ℝ≥0∞) * klDiv p₁ m + (2⁻¹ : ℝ≥0∞) * klDiv p₂ m) := by
          rw [mul_add, mul_add]; congr 1 <;>
          · rw [← mul_assoc (ENNReal.ofReal (8 * Δ ^ 2)) (2⁻¹ : ℝ≥0∞),
              mul_comm (ENNReal.ofReal (8 * Δ ^ 2)) (2⁻¹ : ℝ≥0∞),
              mul_assoc (2⁻¹ : ℝ≥0∞) (ENNReal.ofReal (8 * Δ ^ 2)),
              ← mul_assoc (ENNReal.ofReal (8 * Δ ^ 2)) (ENNReal.ofReal 4),
              ← ENNReal.ofReal_mul (by positivity), show (8 * Δ ^ 2) * 4 = 32 * Δ ^ 2 by ring,
              ← mul_assoc (2⁻¹ : ℝ≥0∞), mul_comm (2⁻¹ : ℝ≥0∞) (ENNReal.ofReal (32 * Δ ^ 2)),
              mul_assoc]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hkl1_ne,
      ENNReal.mul_ne_top (by norm_num) hkl2_ne⟩)) htotal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hkl1_ne)
      (ENNReal.mul_ne_top (by norm_num) hkl2_ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  simpa using hreal

end SymmetricMixtureBound

/-! ### AWGN channel capacity bound for Rademacher inputs (Appendix B) -/

section RademacherAWGN

/-- **Binary-input AWGN channel capacity bound** (Appendix B, lines 1179–1189): for any binary
signaling map `f : Bool → ℝ` with average power `(2⁻¹ : ℝ) * (f true ^ 2 + f false ^ 2) ≤ P`
(`0 ≤ P`) transmitted over an AWGN channel with noise variance `0 < vNoise`, the mutual
information under `uniformBoolMeasure` satisfies
`I(V; Y) ≤ ln 2 * min ((1 / 2) * log₂(1 + snr P vNoise)) 1`. -/
theorem channelMutualInfo_rademacher_awgn_le (f : Bool → ℝ) {P : ℝ} (hP : 0 ≤ P)
    {vNoise : ℝ≥0} (hv : 0 < vNoise)
    (hpow : (2⁻¹ : ℝ) * (f true ^ 2 + f false ^ 2) ≤ P) :
    let κ : Kernel Bool ℝ := ⟨fun b ↦ gaussianReal (f b) vNoise, measurable_of_countable _⟩
    (channelMutualInfo uniformBoolMeasure κ).toReal ≤
      Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1 := by
  intro κ
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun b ↦ by change IsProbabilityMeasure (gaussianReal (f b) vNoise); infer_instance⟩
  have hprob_mix : IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • κ true + (2⁻¹ : ℝ≥0) • κ false) :=
    isProbabilityMeasure_symmMix (κ true) (κ false)
  have h_lint_bool (g : Bool → ℝ≥0∞) :
      ∫⁻ b, g b ∂uniformBoolMeasure = (2⁻¹ : ℝ≥0∞) * g true + (2⁻¹ : ℝ≥0∞) * g false := by
    rw [uniformBoolMeasure_eq_smul_dirac, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; simp
  have hm_eq : κ ∘ₘ uniformBoolMeasure = (2⁻¹ : ℝ≥0) • κ true + (2⁻¹ : ℝ≥0) • κ false := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA κ.aemeasurable, h_lint_bool]; simp
  have hle_log2 : channelMutualInfo uniformBoolMeasure κ ≤ ENNReal.ofReal (Real.log 2) := by
    rw [channelMutualInfo_eq_lintegral_klDiv]
    calc ∫⁻ b, klDiv (κ b) (κ ∘ₘ uniformBoolMeasure) ∂uniformBoolMeasure
        ≤ ∫⁻ _, ENNReal.ofReal (Real.log 2) ∂uniformBoolMeasure := by
          refine lintegral_mono fun b ↦ ?_
          rw [hm_eq]; cases b
          · exact klDiv_le_ofReal_log_two_of_le_two_smul (right_le_two_mul_symmMix _ _)
          · exact klDiv_le_ofReal_log_two_of_le_two_smul (left_le_two_mul_symmMix _ _)
      _ = ENNReal.ofReal (Real.log 2) := by rw [lintegral_const, measure_univ, mul_one]
  rw [mul_min_of_nonneg _ _ (Real.log_nonneg one_le_two), le_min_iff]
  refine ⟨?_, ?_⟩
  · let vOut : ℝ≥0 := Real.toNNReal P + vNoise
    have hvOut_ne : vOut ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos bot_le hv)
    have hvOut_coe : (vOut : ℝ) = P + (vNoise : ℝ) := by simp [vOut, Real.coe_toNNReal P hP]
    have hdual := channelMutualInfo_le_lintegral_klDiv uniformBoolMeasure κ (gaussianReal 0 vOut)
    rw [h_lint_bool] at hdual
    have hkl_b (b : Bool) : klDiv (κ b) (gaussianReal 0 vOut) =
        ENNReal.ofReal (2⁻¹ * (Real.log ((P + (vNoise : ℝ)) / vNoise) +
          ((vNoise : ℝ) + f b ^ 2) / (P + (vNoise : ℝ)) - 1)) := by
      change klDiv (gaussianReal (f b) vNoise) (gaussianReal 0 vOut) = _
      rw [klDiv_gaussianReal (f b) 0 hv.ne' hvOut_ne, hvOut_coe, sub_zero]
    have hreal_b (b : Bool) :
        0 ≤ 2⁻¹ * (Real.log ((P + (vNoise : ℝ)) / vNoise) +
          ((vNoise : ℝ) + f b ^ 2) / (P + (vNoise : ℝ)) - 1) := by
      have h0 : 0 ≤ (klDiv (gaussianReal (f b) vNoise) (gaussianReal 0 vOut)).toReal :=
        ENNReal.toReal_nonneg
      rwa [toReal_klDiv_gaussianReal (f b) 0 hv.ne' hvOut_ne, hvOut_coe, sub_zero] at h0
    rw [hkl_b true, hkl_b false] at hdual
    have hreal_dual := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩) hdual
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hreal_b true), ENNReal.toReal_ofReal (hreal_b false)] at hreal_dual
    have hv_pos : (0 : ℝ) < vNoise := NNReal.coe_pos.mpr hv
    have hPv_pos : 0 < P + (vNoise : ℝ) := by linarith
    have hsnr_eq : (P + (vNoise : ℝ)) / vNoise = 1 + snr P vNoise := by
      rw [snr_def]; field_simp [hv_pos.ne']; ring
    have havg_le : (2⁻¹ : ℝ) * (((vNoise : ℝ) + f true ^ 2) / (P + (vNoise : ℝ))) +
        (2⁻¹ : ℝ) * (((vNoise : ℝ) + f false ^ 2) / (P + (vNoise : ℝ))) ≤ 1 := by
      calc (2⁻¹ : ℝ) * (((vNoise : ℝ) + f true ^ 2) / (P + (vNoise : ℝ))) +
            (2⁻¹ : ℝ) * (((vNoise : ℝ) + f false ^ 2) / (P + (vNoise : ℝ)))
          = ((2⁻¹ : ℝ) * ((vNoise : ℝ) + f true ^ 2) +
              (2⁻¹ : ℝ) * ((vNoise : ℝ) + f false ^ 2)) / (P + (vNoise : ℝ)) := by ring
        _ ≤ (P + (vNoise : ℝ)) / (P + (vNoise : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hPv_pos.le
        _ = 1 := div_self hPv_pos.ne'
    have hlogb : Real.log 2 * ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) =
        2⁻¹ * Real.log (1 + snr P vNoise) := by
      rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
    rw [hlogb, ← hsnr_eq, show ((2⁻¹ : ℝ≥0∞)).toReal = (2⁻¹ : ℝ) by norm_num] at *
    linarith
  · simpa [ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_log2

/-- Combined single-step divergence bound for Rademacher vs. `Δ`-tilted Rademacher inputs
transmitted through an AWGN channel with power `P` and noise variance `vNoise`
(Appendix B, lines 1148–1189). -/
theorem klDiv_rademacher_awgn_le (f : Bool → ℝ) {P Δ : ℝ} (hP : 0 ≤ P)
    {vNoise : ℝ≥0} (hv : 0 < vNoise) (hΔ : |Δ| ≤ 1 / 4)
    (hpow : (2⁻¹ : ℝ) * (f true ^ 2 + f false ^ 2) ≤ P) :
    let m : Measure ℝ :=
      (2⁻¹ : ℝ≥0) • gaussianReal (f true) vNoise + (2⁻¹ : ℝ≥0) • gaussianReal (f false) vNoise
    let q : Measure ℝ :=
      ENNReal.ofReal (1 / 2 + Δ) • gaussianReal (f true) vNoise +
        ENNReal.ofReal (1 / 2 - Δ) • gaussianReal (f false) vNoise
    (klDiv m q).toReal ≤
      32 * Δ ^ 2 * (Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1) := by
  intro m q
  let κ : Kernel Bool ℝ := ⟨fun b ↦ gaussianReal (f b) vNoise, measurable_of_countable _⟩
  have hκ_markov : IsMarkovKernel κ :=
    ⟨fun b ↦ by change IsProbabilityMeasure (gaussianReal (f b) vNoise); infer_instance⟩
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_symmMix _ _
  have hm_eq : κ ∘ₘ uniformBoolMeasure = m := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA κ.aemeasurable, uniformBoolMeasure_eq_smul_dirac,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]; simp [m, κ]
  have hmi_eq : (channelMutualInfo uniformBoolMeasure κ).toReal =
      (2⁻¹ : ℝ) * (klDiv (gaussianReal (f true) vNoise) m).toReal +
        (2⁻¹ : ℝ) * (klDiv (gaussianReal (f false) vNoise) m).toReal := by
    rw [channelMutualInfo_eq_lintegral_klDiv, hm_eq, uniformBoolMeasure_eq_smul_dirac,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    have hκb : ∀ b : Bool, κ b = gaussianReal (f b) vNoise := fun _ ↦ rfl
    simp only [smul_eq_mul, hκb]
    have hne1 : klDiv (gaussianReal (f true) vNoise) m ≠ ∞ := ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top (klDiv_le_ofReal_log_two_of_le_two_smul (left_le_two_mul_symmMix _ _))
    have hne2 : klDiv (gaussianReal (f false) vNoise) m ≠ ∞ := ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top (klDiv_le_ofReal_log_two_of_le_two_smul (right_le_two_mul_symmMix _ _))
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hne1)
      (ENNReal.mul_ne_top (by norm_num) hne2), ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  calc (klDiv m q).toReal
      ≤ 32 * Δ ^ 2 * ((2⁻¹ : ℝ) * (klDiv (gaussianReal (f true) vNoise) m).toReal +
          (2⁻¹ : ℝ) * (klDiv (gaussianReal (f false) vNoise) m).toReal) :=
        klDiv_symm_mix_le (gaussianReal (f true) vNoise) (gaussianReal (f false) vNoise) hΔ
    _ = 32 * Δ ^ 2 * (channelMutualInfo uniformBoolMeasure κ).toReal := by rw [← hmi_eq]
    _ ≤ 32 * Δ ^ 2 * (Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1) :=
        mul_le_mul_of_nonneg_left (channelMutualInfo_rademacher_awgn_le f hP hv hpow)
          (by positivity)

end RademacherAWGN

/-! ### Lemma B.1: Chain-rule divergence decomposition for bandit transcripts -/

section TranscriptChainRule

/-- Single-round channel output law $(p_k \circ C_t(\cdot, s))$ when arm `k` is pulled under
bandit instance `ν` with side information `s` and noise variance `vNoise`. -/
noncomputable def channelOutDist {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T) (ν : BanditInstance K B)
    (vNoise : ℝ≥0) (t : Fin T) (k : Fin K) (s : S) : Measure ℝ :=
  ((ν.armDist k).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2)

/-- Definitional formula for `channelOutDist`. -/
theorem channelOutDist_def {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T) (ν : BanditInstance K B)
    (vNoise : ℝ≥0) (t : Fin T) (k : Fin K) (s : S) :
    channelOutDist sch ν vNoise t k s =
      ((ν.armDist k).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) :=
  rfl

instance isProbabilityMeasure_channelOutDist {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (t : Fin T) (k : Fin K) (s : S) :
    IsProbabilityMeasure (channelOutDist sch ν vNoise t k s) := by
  have : IsProbabilityMeasure (ν.armDist k) := (ν.arm_valid k).isProb
  have hm : Measurable (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) :=
    ((sch.measurable_enc t).comp (measurable_fst.prodMk measurable_const)).add measurable_snd
  refine ⟨?_⟩
  rw [channelOutDist, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

private noncomputable def statePrefixLaw {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (n : ℕ) (hn : n ≤ T) :
    Measure (Ωalg × History K n) :=
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  (protocolMeasure (T := T) sch.μalg ν vNoise).map
    (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω n hn))

private instance isProbabilityMeasure_statePrefixLaw {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (n : ℕ) (hn : n ≤ T) :
    IsProbabilityMeasure (statePrefixLaw sch ν vNoise n hn) := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  refine ⟨?_⟩
  rw [statePrefixLaw, Measure.map_apply
    (measurable_fst.prodMk (measurable_simulatePrefix sch n hn)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private def snocStateEquiv (Ωalg : Type*) [MeasurableSpace Ωalg] (K m : ℕ) :
    (Ωalg × History K m) × (Fin K × ℝ) ≃ᵐ Ωalg × History K (m + 1) where
  toFun p := (p.1.1, fun i ↦ if hi : i.val < m then p.1.2 ⟨i.val, hi⟩ else p.2)
  invFun uh :=
    ((uh.1, fun i ↦ uh.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), uh.2 ⟨m, Nat.lt_succ_self m⟩)
  left_inv p := by
    rcases p with ⟨⟨u, h⟩, a, y⟩
    refine Prod.ext (Prod.ext rfl (funext fun i : Fin m ↦ ?_)) ?_
    · change (if hi : i.val < m then h ⟨i.val, hi⟩ else (a, y)) = h i
      split_ifs with hi; · rfl
      · exact absurd i.isLt hi
    · change (if hi : m < m then h ⟨m, hi⟩ else (a, y)) = (a, y)
      split_ifs with hi; · exact absurd hi (Nat.lt_irrefl m)
      · rfl
  right_inv uh := by
    rcases uh with ⟨u, h⟩
    refine Prod.ext rfl (funext fun i : Fin (m + 1) ↦ ?_)
    dsimp only; split_ifs with hi; · rfl
    · have him : i.val = m := by omega
      congr 1; exact Fin.ext him.symm
  measurable_toFun :=
    (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i : Fin (m + 1) ↦ by
      split_ifs with hi
      · exact (measurable_pi_apply (⟨i.val, hi⟩ : Fin m)).comp
          (measurable_snd.comp measurable_fst)
      · exact measurable_snd)
  measurable_invFun :=
    (measurable_fst.prodMk (Measurable.of_eval fun i : Fin m ↦
      (measurable_pi_apply (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1))).comp
        measurable_snd)).prodMk
      ((measurable_pi_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).comp measurable_snd)

private lemma measurable_channelOutDist {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T) (ν : BanditInstance K B)
    (vNoise : ℝ≥0) (t : Fin T) :
    Measurable (fun p : Fin K × S ↦ channelOutDist sch ν vNoise t p.1 p.2) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  rw [show (fun p : Fin K × S ↦ channelOutDist sch ν vNoise t p.1 p.2 A) =
      fun p ↦ ∑ k : Fin K, if p.1 = k then
        ((ν.armDist k).prod (gaussianReal 0 vNoise)).map
          (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 p.2 + xz.2) A else 0 by ext p; simp [channelOutDist]]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have : IsProbabilityMeasure (ν.armDist k) := (ν.arm_valid k).isProb
  let E : Set (S × (ℝ × ℝ)) := {q | sch.enc t q.2.1 q.1 + q.2.2 ∈ A}
  have hE : MeasurableSet E :=
    (((sch.measurable_enc t).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).add
      (measurable_snd.comp measurable_snd)) hA
  have hk_apply (s : S) :
      ((ν.armDist k).prod (gaussianReal 0 vNoise)).map
        (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) A =
      ∫⁻ xz, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, xz)
        ∂((ν.armDist k).prod (gaussianReal 0 vNoise)) := by
    have hm : Measurable (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) :=
      ((sch.measurable_enc t).comp (measurable_fst.prodMk measurable_const)).add measurable_snd
    rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA)]; rfl
  simp_rw [hk_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((Measurable.lintegral_prod_right' (measurable_const.indicator hE)).comp measurable_snd)
    measurable_const

private noncomputable def stateStepKernel {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (t : Fin T) :
    Kernel (Ωalg × History K t.val) (Fin K × ℝ) where
  toFun uh :=
    (Measure.dirac (sch.alg.arm t uh.1 uh.2)).prod
      (channelOutDist sch ν vNoise t (sch.alg.arm t uh.1 uh.2) (sch.alg.sideInfo t uh.1 uh.2))
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have harm := sch.measurable_arm t
    have hchan : Measurable (fun uh : Ωalg × History K t.val ↦
        channelOutDist sch ν vNoise t (sch.alg.arm t uh.1 uh.2)
          (sch.alg.sideInfo t uh.1 uh.2)) :=
      (measurable_channelOutDist sch ν vNoise t).comp (harm.prodMk (sch.measurable_sideInfo t))
    have heval (uh : Ωalg × History K t.val) :
        ((Measure.dirac (sch.alg.arm t uh.1 uh.2)).prod
          (channelOutDist sch ν vNoise t (sch.alg.arm t uh.1 uh.2)
            (sch.alg.sideInfo t uh.1 uh.2))) A =
          ∑ k : Fin K, if sch.alg.arm t uh.1 uh.2 = k then
            channelOutDist sch ν vNoise t (sch.alg.arm t uh.1 uh.2)
              (sch.alg.sideInfo t uh.1 uh.2) {y | (k, y) ∈ A} else 0 := by
      rw [Measure.prod_apply hA, lintegral_dirac' _ (measurable_of_countable _)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
    simp_rw [heval]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite (measurableSet_eq_fun harm measurable_const)
        ((Measure.measurable_coe (hA.preimage (measurable_const.prodMk measurable_id))).comp hchan)
        measurable_const

private instance isMarkovKernel_stateStepKernel {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (t : Fin T) :
    IsMarkovKernel (stateStepKernel sch ν vNoise t) :=
  ⟨fun _ ↦ by dsimp [stateStepKernel]; infer_instance⟩

private def roundObs {Ωalg : Type*} {K T : ℕ} (t : Fin T)
    (ω : GameSampleSpace Ωalg K T) : (Fin K → ℝ) × ℝ :=
  (fun k ↦ ω.2.1 (t, k), ω.2.2 t)

private lemma measurable_roundObs {Ωalg : Type*} [MeasurableSpace Ωalg] {K T : ℕ} (t : Fin T) :
    Measurable (roundObs (Ωalg := Ωalg) (K := K) t) :=
  (Measurable.of_eval fun k : Fin K ↦
    (measurable_pi_apply (t, k)).comp (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))

private lemma roundRewardNoise_law {Ωalg : Type*} [MeasurableSpace Ωalg]
    {K T : ℕ} {B : ℝ} (μalg : Measure Ωalg) [IsProbabilityMeasure μalg]
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (t : Fin T) :
    (protocolMeasure (T := T) μalg ν vNoise).map (roundObs t) =
      (Measure.pi fun k : Fin K ↦ ν.armDist k).prod (gaussianReal 0 vNoise) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  have hpm : protocolMeasure (T := T) μalg ν vNoise =
      μalg.prod ((Measure.pi fun p : Fin T × Fin K ↦ ν.armDist p.2).prod
        (Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise)) := rfl
  refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
  rw [Measure.map_apply (measurable_roundObs t) (hC.prod hD),
    show roundObs (Ωalg := Ωalg) t ⁻¹' (C ×ˢ D) = Set.univ ×ˢ
      (((fun f : Fin T × Fin K → ℝ ↦ fun k : Fin K ↦ f (t, k)) ⁻¹' C) ×ˢ
        ((fun z : Fin T → ℝ ↦ z t) ⁻¹' D)) by ext ω; simp [roundObs],
    hpm, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.map_apply (Measurable.of_eval fun k : Fin K ↦ measurable_pi_apply (t, k)) hC,
    ← Measure.map_apply (measurable_pi_apply t) hD,
    (measurePreserving_eval (fun _ : Fin T ↦ gaussianReal 0 vNoise) t).map_eq]
  congr 1
  refine congrArg (fun m ↦ m C)
    (Measure.pi_eq (μ := fun k : Fin K ↦ ν.armDist k) fun E hE ↦ ?_).symm
  rw [Measure.map_apply (f := fun f : Fin T × Fin K → ℝ ↦ fun k : Fin K ↦ f (t, k))
    (Measurable.of_eval fun k : Fin K ↦ measurable_pi_apply (t, k)) (MeasurableSet.univ_pi hE),
    show (fun f : Fin T × Fin K → ℝ ↦ fun k : Fin K ↦ f (t, k)) ⁻¹' (Set.univ.pi E) =
      (Set.univ : Set (Fin T × Fin K)).pi (fun p ↦ if p.1 = t then E p.2 else Set.univ) by
      ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun hf p ↦ ?_, fun hf k ↦ by simpa using hf (t, k)⟩
      split_ifs with hp
      · cases p with | mk t' k' => dsimp at hp; subst hp; exact hf k'
      · exact Set.mem_univ _,
    Measure.pi_pi (fun p : Fin T × Fin K ↦ ν.armDist p.2),
    Fintype.prod_prod_type (fun p : Fin T × Fin K ↦
      ν.armDist p.2 (if p.1 = t then E p.2 else Set.univ)),
    Finset.prod_eq_single t]
  · simp
  · intro t' _ ht'; simp [ht']
  · intro ht; exact absurd (Finset.mem_univ t) ht

private lemma statePrefixLaw_succ_eq_map_compProd {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν : BanditInstance K B) (vNoise : ℝ≥0) (m : ℕ) (hm : m + 1 ≤ T) :
    statePrefixLaw sch ν vNoise (m + 1) hm =
      ((statePrefixLaw sch ν vNoise m (Nat.le_of_succ_le hm)).compProd
        (stateStepKernel sch ν vNoise ⟨m, hm⟩)).map (snocStateEquiv Ωalg K m) := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  set t : Fin T := ⟨m, hm⟩
  have : IsMarkovKernel (stateStepKernel sch ν vNoise t) :=
    isMarkovKernel_stateStepKernel sch ν vNoise t
  let μ := protocolMeasure (T := T) sch.μalg ν vNoise
  let U : GameSampleSpace Ωalg K T → Ωalg × History K m :=
    fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω m (Nat.le_of_succ_le hm))
  have hU : Measurable U := measurable_fst.prodMk (measurable_simulatePrefix sch m _)
  have hUW_law : μ.map (fun ω ↦ (U ω, roundObs t ω)) = (μ.map U).prod (μ.map (roundObs t)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable
      (measurable_roundObs t).aemeasurable).mp (indepFun_simulatePrefix_round sch ν vNoise t)
  let stepMap : (Ωalg × History K m) × ((Fin K → ℝ) × ℝ) →
      (Ωalg × History K m) × (Fin K × ℝ) :=
    fun p ↦ (p.1, (sch.alg.arm t p.1.1 p.1.2,
      sch.enc t (p.2.1 (sch.alg.arm t p.1.1 p.1.2)) (sch.alg.sideInfo t p.1.1 p.1.2) + p.2.2))
  have hstepMap : Measurable stepMap := by
    classical
    have harm : Measurable (fun p : (Ωalg × History K m) × ((Fin K → ℝ) × ℝ) ↦
        sch.alg.arm t p.1.1 p.1.2) := (sch.measurable_arm t).comp measurable_fst
    have hside : Measurable (fun p : (Ωalg × History K m) × ((Fin K → ℝ) × ℝ) ↦
        sch.alg.sideInfo t p.1.1 p.1.2) := (sch.measurable_sideInfo t).comp measurable_fst
    have hx : Measurable (fun p : (Ωalg × History K m) × ((Fin K → ℝ) × ℝ) ↦
        p.2.1 (sch.alg.arm t p.1.1 p.1.2)) := by
      rw [show (fun p : (Ωalg × History K m) × ((Fin K → ℝ) × ℝ) ↦
          p.2.1 (sch.alg.arm t p.1.1 p.1.2)) =
          fun p ↦ ∑ k : Fin K, if sch.alg.arm t p.1.1 p.1.2 = k then p.2.1 k else 0 by ext p; simp]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.ite (measurableSet_eq_fun harm measurable_const)
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) measurable_const
    exact measurable_fst.prodMk
      (harm.prodMk (((sch.measurable_enc t).comp (hx.prodMk hside)).add
        (measurable_snd.comp measurable_snd)))
  have hcomp_eq : (fun ω : GameSampleSpace Ωalg K T ↦
      (ω.1, simulatePrefix sch.alg sch.enc ω (m + 1) hm)) =
      (snocStateEquiv Ωalg K m) ∘ (stepMap ∘ (fun ω ↦ (U ω, roundObs t ω))) := by
    funext ω; refine Prod.ext rfl (funext fun i ↦ ?_); rfl
  rw [statePrefixLaw, hcomp_eq,
    ← Measure.map_map (snocStateEquiv Ωalg K m).measurable
      (hstepMap.comp (hU.prodMk (measurable_roundObs t))),
    ← Measure.map_map hstepMap (hU.prodMk (measurable_roundObs t)),
    hUW_law, roundRewardNoise_law sch.μalg ν vNoise t]
  congr 1
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hstepMap hE, Measure.compProd_apply hE, Measure.prod_apply (hstepMap hE)]
  refine lintegral_congr fun uh ↦ ?_
  let a := sch.alg.arm t uh.1 uh.2
  let s := sch.alg.sideInfo t uh.1 uh.2
  let g₁ : (Fin K → ℝ) × ℝ → ℝ × ℝ := fun x_z ↦ (x_z.1 a, x_z.2)
  let g₂ : ℝ × ℝ → Fin K × ℝ := fun xz ↦ (a, sch.enc t xz.1 s + xz.2)
  have hg₁ : Measurable g₁ := ((measurable_pi_apply a).comp measurable_fst).prodMk measurable_snd
  have henc_s : Measurable (fun xz : ℝ × ℝ ↦ sch.enc t xz.1 s + xz.2) :=
    ((sch.measurable_enc t).comp (measurable_fst.prodMk measurable_const)).add measurable_snd
  have hg₂ : Measurable g₂ := measurable_const.prodMk henc_s
  have hproj_a : ((Measure.pi fun k : Fin K ↦ ν.armDist k).prod (gaussianReal 0 vNoise)).map g₁ =
      (ν.armDist a).prod (gaussianReal 0 vNoise) := by
    refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
    rw [Measure.map_apply hg₁ (hC.prod hD),
      show g₁ ⁻¹' (C ×ˢ D) = ((fun x : Fin K → ℝ ↦ x a) ⁻¹' C) ×ˢ D by ext xz; rfl,
      Measure.prod_prod, ← Measure.map_apply (measurable_pi_apply a) hC,
      (measurePreserving_eval (fun k : Fin K ↦ ν.armDist k) a).map_eq]
  have hstep_uh : ((ν.armDist a).prod (gaussianReal 0 vNoise)).map g₂ =
      stateStepKernel sch ν vNoise t uh := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hg₂ hB]
    dsimp [stateStepKernel]
    rw [Measure.prod_apply hB, lintegral_dirac' _ (measurable_of_countable _), channelOutDist,
      Measure.map_apply henc_s (hB.preimage measurable_prodMk_left)]
    rfl
  rw [← hstep_uh, ← hproj_a, Measure.map_map hg₂ hg₁,
    Measure.map_apply (hg₂.comp hg₁) (hE.preimage measurable_prodMk_left)]
  rfl

private lemma klDiv_statePrefixLaw_le_sum_lintegral {Ωalg S : Type*} [MeasurableSpace Ωalg]
    [MeasurableSpace S] {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T)
    (ν ν' : BanditInstance K B) (vNoise : ℝ≥0) (j : Fin K)
    (hagree : ∀ k : Fin K, k ≠ j → ν.armDist k = ν'.armDist k) (n : ℕ) (hn : n ≤ T) :
    klDiv (statePrefixLaw sch ν vNoise n hn) (statePrefixLaw sch ν' vNoise n hn) ≤
      ∑ s : Fin n,
        let t : Fin T := ⟨s.val, Nat.lt_of_lt_of_le s.isLt hn⟩
        ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
          (fun ω' ↦ klDiv
            (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
            (channelOutDist sch ν' vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))) ω
          ∂(@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  have : ∀ k : Fin K, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
  have : ∀ k : Fin K, IsProbabilityMeasure (ν'.armDist k) := fun k ↦ (ν'.arm_valid k).isProb
  induction n with
  | zero =>
    have h0 : statePrefixLaw sch ν vNoise 0 hn = statePrefixLaw sch ν' vNoise 0 hn := by
      have hpm (ρ : BanditInstance K B) : protocolMeasure (T := T) sch.μalg ρ vNoise =
          sch.μalg.prod ((Measure.pi fun p : Fin T × Fin K ↦ ρ.armDist p.2).prod
            (Measure.pi fun _ : Fin T ↦ gaussianReal 0 vNoise)) := rfl
      refine Measure.ext fun E hE ↦ ?_
      rw [statePrefixLaw, statePrefixLaw,
        Measure.map_apply (measurable_fst.prodMk (measurable_simulatePrefix sch 0 hn)) hE,
        Measure.map_apply (measurable_fst.prodMk (measurable_simulatePrefix sch 0 hn)) hE,
        show (fun ω : GameSampleSpace Ωalg K T ↦ (ω.1, simulatePrefix sch.alg sch.enc ω 0 hn)) ⁻¹'
          E = {u : Ωalg | (u, fun i ↦ Fin.elim0 i) ∈ E} ×ˢ Set.univ by
            ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]; rfl,
        hpm ν, hpm ν', Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ]
    simp [h0]
  | succ m ih =>
    set hm' : m ≤ T := Nat.le_of_succ_le hn
    set t : Fin T := ⟨m, hn⟩
    have : IsMarkovKernel (stateStepKernel sch ν vNoise t) :=
      isMarkovKernel_stateStepKernel sch ν vNoise t
    have : IsMarkovKernel (stateStepKernel sch ν' vNoise t) :=
      isMarkovKernel_stateStepKernel sch ν' vNoise t
    rw [statePrefixLaw_succ_eq_map_compProd sch ν vNoise m hn,
      statePrefixLaw_succ_eq_map_compProd sch ν' vNoise m hn]
    have hmap_le := klDiv_map_le
      ((statePrefixLaw sch ν vNoise m hm').compProd (stateStepKernel sch ν vNoise t))
      ((statePrefixLaw sch ν' vNoise m hm').compProd (stateStepKernel sch ν' vNoise t))
      (snocStateEquiv Ωalg K m).measurable
    rw [TauCeti.klDiv_compProd_eq_add_lintegral] at hmap_le
    let E : Set (Ωalg × History K m) := {uh | sch.alg.arm t uh.1 uh.2 = j}
    have hE : MeasurableSet E := measurableSet_eq_fun (sch.measurable_arm t) measurable_const
    let κj : Kernel S ℝ :=
      ⟨fun s ↦ channelOutDist sch ν vNoise t j s,
        (measurable_channelOutDist sch ν vNoise t).comp (measurable_const.prodMk measurable_id)⟩
    let κj' : Kernel S ℝ :=
      ⟨fun s ↦ channelOutDist sch ν' vNoise t j s,
        (measurable_channelOutDist sch ν' vNoise t).comp (measurable_const.prodMk measurable_id)⟩
    have : IsMarkovKernel κj := ⟨fun _ ↦ isProbabilityMeasure_channelOutDist _ _ _ _ _ _⟩
    have : IsMarkovKernel κj' := ⟨fun _ ↦ isProbabilityMeasure_channelOutDist _ _ _ _ _ _⟩
    let g : Ωalg × History K m → ℝ≥0∞ := fun uh ↦
      klDiv (channelOutDist sch ν vNoise t j (sch.alg.sideInfo t uh.1 uh.2))
        (channelOutDist sch ν' vNoise t j (sch.alg.sideInfo t uh.1 uh.2))
    have hg : Measurable g :=
      (ProbabilityTheory.Kernel.measurable_klDiv κj κj').comp (sch.measurable_sideInfo t)
    have hprod_kl (uh : Ωalg × History K m) :
        klDiv (stateStepKernel sch ν vNoise t uh) (stateStepKernel sch ν' vNoise t uh) =
          E.indicator g uh := by
      have h1 : klDiv (stateStepKernel sch ν vNoise t uh) (stateStepKernel sch ν' vNoise t uh) =
          klDiv (channelOutDist sch ν vNoise t (sch.alg.arm t uh.1 uh.2)
              (sch.alg.sideInfo t uh.1 uh.2))
            (channelOutDist sch ν' vNoise t (sch.alg.arm t uh.1 uh.2)
              (sch.alg.sideInfo t uh.1 uh.2)) := by
        dsimp [stateStepKernel]; rw [Measure.klDiv_prod_right]; simp
      rw [h1]
      by_cases ha : sch.alg.arm t uh.1 uh.2 = j
      · simp [E, g, ha]
      · simp [E, ha,
          show channelOutDist sch ν vNoise t (sch.alg.arm t uh.1 uh.2)
              (sch.alg.sideInfo t uh.1 uh.2) =
            channelOutDist sch ν' vNoise t (sch.alg.arm t uh.1 uh.2)
              (sch.alg.sideInfo t uh.1 uh.2) by simp [channelOutDist, hagree _ ha]]
    have hstep_eq :
        ∫⁻ uh, klDiv (stateStepKernel sch ν vNoise t uh) (stateStepKernel sch ν' vNoise t uh)
          ∂(statePrefixLaw sch ν vNoise m hm') =
        ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
          (fun ω' ↦ klDiv
            (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
            (channelOutDist sch ν' vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))) ω
          ∂(@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
      simp_rw [hprod_kl]
      rw [statePrefixLaw,
        lintegral_map (hg.indicator hE)
          (measurable_fst.prodMk (measurable_simulatePrefix sch m hm'))]
      rfl
    rw [Fin.sum_univ_castSucc]
    exact hmap_le.trans (add_le_add (ih hm') hstep_eq.le)

/-- **Exact chain-rule divergence bound for bandit transcripts**: when two bandit instances `ν`
and `ν'` agree on every arm `k ≠ j`, the transcript KL divergence `D(P_ν^T ‖ P_{ν'}^T)` is at
most the sum over rounds `t` of the expected conditional channel-output divergence given that arm
`j` is pulled (`A_t = j`). -/
theorem klDiv_transcriptLaw_le_sum_lintegral
    {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T) (ν ν' : BanditInstance K B)
    (vNoise : ℝ≥0) (j : Fin K) (hagree : ∀ k : Fin K, k ≠ j → ν.armDist k = ν'.armDist k) :
    klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) ≤
      ∑ t : Fin T,
        ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
          (fun ω' ↦ klDiv
            (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
            (channelOutDist sch ν' vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))) ω
          ∂(@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
  have htr : ∀ ρ : BanditInstance K B,
      transcriptLaw sch ρ vNoise = (statePrefixLaw sch ρ vNoise T le_rfl).map Prod.snd := by
    intro ρ; have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
    have htr_def : transcriptLaw sch ρ vNoise =
        (protocolMeasure (T := T) sch.μalg ρ vNoise).map (runTranscript sch.alg sch.enc) := rfl
    rw [htr_def, statePrefixLaw,
      Measure.map_map measurable_snd
        (measurable_fst.prodMk (measurable_simulatePrefix sch T le_rfl))]
    rfl
  rw [htr ν, htr ν']
  exact (klDiv_map_le _ _ measurable_snd).trans
    (klDiv_statePrefixLaw_le_sum_lintegral sch ν ν' vNoise j hagree T le_rfl)

/-- **Lemma B.1 (`\ref{e:KL_ineq}`) under uniform single-round divergence cap**: if two bandit
instances `ν` and `ν'` agree on every arm `k ≠ j`, and `Dmax : ℝ≥0∞` upper-bounds
`klDiv (channelOutDist sch ν vNoise t j s) (channelOutDist sch ν' vNoise t j s)` for every round
`t` and side information `s`, then
`klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) ≤
(∑ t : Fin T, (protocolMeasure (T := T) sch.μalg ν vNoise) {ω | chosenArm sch.alg sch.enc t ω = j})
* Dmax`. -/
theorem klDiv_transcriptLaw_le {Ωalg S : Type*} [MeasurableSpace Ωalg] [MeasurableSpace S]
    {K T : ℕ} {B : ℝ} (sch : ChannelScheme Ωalg K S T) (ν ν' : BanditInstance K B)
    (vNoise : ℝ≥0) (j : Fin K) (hagree : ∀ k : Fin K, k ≠ j → ν.armDist k = ν'.armDist k)
    {Dmax : ℝ≥0∞}
    (hD : ∀ (t : Fin T) (s : S),
      klDiv (channelOutDist sch ν vNoise t j s) (channelOutDist sch ν' vNoise t j s) ≤ Dmax) :
    klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) ≤
      (∑ t : Fin T,
        (@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise)
          {ω | chosenArm sch.alg sch.enc t ω = j}) * Dmax := by
  refine (klDiv_transcriptLaw_le_sum_lintegral sch ν ν' vNoise j hagree).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hE : MeasurableSet {ω' : GameSampleSpace Ωalg K T | chosenArm sch.alg sch.enc t ω' = j} :=
    measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const
  calc ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator
          (fun ω' ↦ klDiv
            (channelOutDist sch ν vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))
            (channelOutDist sch ν' vNoise t j (chosenSideInfo sch.alg sch.enc t ω'))) ω
          ∂(@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise)
      ≤ ∫⁻ ω, ({ω' | chosenArm sch.alg sch.enc t ω' = j}).indicator (fun _ ↦ Dmax) ω
          ∂(@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) :=
        lintegral_mono fun ω ↦ Set.indicator_le_indicator' fun _ ↦ hD t _
    _ = (@protocolMeasure Ωalg _ K T 1 B sch.μalg sch.isProb_alg ν vNoise)
          {ω | chosenArm sch.alg sch.enc t ω = j} * Dmax := by
        rw [lintegral_indicator_const hE Dmax, mul_comm]

end TranscriptChainRule

end Papers.arxiv_2304_12680
