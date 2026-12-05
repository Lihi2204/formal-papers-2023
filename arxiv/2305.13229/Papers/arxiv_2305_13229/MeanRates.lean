module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import Papers.arxiv_2305_13229.Basic

import PaperLib.Probability.Renewal.KeyRenewal
import PaperLib.Probability.Renewal.StoppedWalk
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Count

/-!
# First-Order and Sublinear-Rate Expectation Asymptotics (`arXiv:2305.13229`, Section 5)

This module formalizes Lemma 5.6, Theorem 5.3, and Theorem 5.4 of Svante Janson, *On a central
limit theorem in renewal theory* (`main.tex`, `arXiv:2305.13229v1`,
Section 5 `\label{Smean}`):

1. **Lemma 5.6 (`\label{LEr}`)**: for i.i.d. interarrival-mark pairs $(T_n, Y_n)$ with
   $P(T_0 = 0) < 1$, $0 < r \le 1$, and finite moments $\mathbb{E}[T_0] < \infty$,
   $\mathbb{E}[|Y_0|] < \infty$, and $\mathbb{E}[T_0^{1 - r} |Y_0|] < \infty$, we have
   $$\mathbb{E}[Y_{N(t)}] / t^r \to 0 \qquad \text{as } t \to \infty$$
   (0-indexed `Y (renewalCountNat T t ω) ω`, corresponding to paper $Y_{\tau(t)}$). For $r = 1$,
   this follows directly from Gut's stopped-increment bound
   (`TauCeti.Probability.tendsto_integral_abs_eval_renewalCountNat_div`); for $0 < r < 1$, we
   truncate $h(s) = \mathbb{E}[|Y_0| \mathbf{1}_{\{T_0 > s\}}]$ to
   $h_{r,\varepsilon}(s) = (\varepsilon \text{ at } 0,\ \min(s^{-r}, \varepsilon)\text{ for }s > 0)
   \cdot h(s)$, apply the non-lattice and lattice key renewal theorems, and let
   $\varepsilon \to 0^+$ via dominated convergence.
2. **Integrability and Theorem 5.3 (`\label{TE1}`)**: for a càdlàg process $Z$ with regenerative
   increments (`HasRegenerativeIncrements Z ξ P`) having $\mathbb{E}[M_0] < \infty$, $Z(t)$ is
   integrable for every $t \ge 0$, and when $\mathbb{E}[\xi_0] < \infty$,
   $$(\mathbb{E}[Z(t)] - a t) / t \to 0 \qquad \text{as } t \to \infty,$$
   where $a = \mathrm{regenDrift}\ Z\ \xi\ P = \mathbb{E}[Z(\xi_0)] / \mathbb{E}[\xi_0]$.
3. **Theorem 5.4 (`\label{TEr}`)**: for $0 < r \le 1$:
   - **(i) `\label{TEr1}`**: if $\mathbb{E}[\xi_0^{2 - r}] < \infty$, $\mathbb{E}[M_0] < \infty$,
     and $\mathbb{E}[\xi_0^{1 - r} M_0] < \infty$, then $(\mathbb{E}[Z(t)] - a t) / t^r \to 0$.
   - **(ii) `\label{TEr2}`**: in particular, $(\mathbb{E}[Z(t)] - a t) / t^r \to 0$ whenever
     $\mathbb{E}[\xi_0^p] < \infty$ and $\mathbb{E}[M_0^q] < \infty$ for exponents $p \ge 2 - r$
     and $q \ge 1$ satisfying $p (1 - 1 / q) \ge 1 - r$.
4. **Non-degenerate witness**: `HasRegenerativeIncrements.exists_mean_rates_witness` jointly
   inhabits all hypotheses and conclusions of Theorem 5.3, Theorem 5.4(i), and Theorem 5.4(ii)
   on a unit-interarrival Bernoulli(2, 0; 1/2) jump process with drift $a = 1$ and cycle
   variance $1$.

## Main declarations

* **Lemma 5.6 (`\label{LEr}`)**: `tendsto_integral_eval_renewalCountNat_div_rpow`.
* **Theorem 5.3 (`\label{TE1}`)**:
  `HasRegenerativeIncrements.integrable_eval`,
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_div_self`.
* **Theorem 5.4 (`\label{TEr}`) and witness**:
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_div_rpow`,
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_div_rpow_of_lp`,
  `HasRegenerativeIncrements.exists_mean_rates_witness`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Lemma `\label{LEr}` and proof (`\label{ler}`, `\label{ma1}`–`\label{ma6}`, lines 1592–1685):
  `tendsto_integral_eval_renewalCountNat_div_rpow`.
* Theorem `\label{TE1}` and proof (`\label{te1}`, `\label{hM}`, `\label{e1}`–`\label{e4}`,
  lines 1466–1475, 1520–1570):
  `HasRegenerativeIncrements.integrable_eval`,
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_div_self`.
* Theorem `\label{TEr}`, parts `\label{TEr1}` and `\label{TEr2}`, and proof (`\label{ter}`,
  `\label{pqr}`, lines 1483–1503, 1573–1590):
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_div_rpow`,
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_div_rpow_of_lp`.
* Non-degenerate joint-hypothesis witness for Theorems `\label{TE1}` and `\label{TEr}`:
  `HasRegenerativeIncrements.exists_mean_rates_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Lemma 5.6: Sublinear-rate expectation vanishing for renewal-indexed marks -/

section SublinearMarkRate

private def tailAbsMark {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T₀ : Ω → ℝ≥0) (Y₀ : Ω → ℝ) (s : ℝ≥0) : ℝ :=
  ∫ ω, {ω' | s < T₀ ω'}.indicator (fun ω' ↦ |Y₀ ω'|) ω ∂P

private lemma tailAbsMark_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T₀ : Ω → ℝ≥0) (Y₀ : Ω → ℝ) (s : ℝ≥0) :
    0 ≤ tailAbsMark P T₀ Y₀ s :=
  integral_nonneg fun ω ↦ by
    by_cases hlt : s < T₀ ω <;> simp [hlt, abs_nonneg]

private lemma tailAbsMark_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ} (hT₀ : Measurable T₀) (hY₀ : Integrable Y₀ P) :
    Antitone (tailAbsMark P T₀ Y₀) := by
  intro s₁ s₂ hle
  have hint : ∀ s : ℝ≥0, Integrable ({ω' | s < T₀ ω'}.indicator (fun ω' ↦ |Y₀ ω'|)) P := fun s ↦
    hY₀.abs.indicator (measurableSet_lt measurable_const hT₀)
  refine integral_mono (hint s₂) (hint s₁) fun ω ↦ ?_
  by_cases h2 : s₂ < T₀ ω
  · have h1 : s₁ < T₀ ω := lt_of_le_of_lt hle h2
    rw [indicator_of_mem h2, indicator_of_mem h1]
  · rw [indicator_of_notMem h2]
    by_cases h1 : s₁ < T₀ ω
    · rw [indicator_of_mem h1]; exact abs_nonneg _
    · rw [indicator_of_notMem h1]

private lemma measurable_tailAbsMark {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ} (hT₀ : Measurable T₀) (hY₀ : Integrable Y₀ P) :
    Measurable (tailAbsMark P T₀ Y₀) :=
  (tailAbsMark_antitone hT₀ hY₀).measurable

private lemma lintegral_Ioo_rpow_neg_eq {r a : ℝ} (hr1 : r < 1) (ha : 0 ≤ a) :
    (∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal (x ^ (-r))) =
      ENNReal.ofReal (a ^ (1 - r) / (1 - r)) := by
  have hr_gt : -1 < -r := by linarith
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x ^ (-r)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' hr_gt
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ x ^ (-r)) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hint_iv
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (-r)) (Ioo 0 a) volume :=
    hint_Ioc.mono_set Ioo_subset_Ioc_self
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioo 0 a)), 0 ≤ x ^ (-r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact Real.rpow_nonneg hx.1.le (-r)
  have hval : (∫ x in Ioo (0 : ℝ) a, x ^ (-r)) = a ^ (1 - r) / (1 - r) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha,
      integral_rpow (Or.inl hr_gt)]
    have hpow0 : (0 : ℝ) ^ (-r + 1) = 0 := Real.zero_rpow (by linarith)
    have hexp : -r + 1 = 1 - r := by ring
    rw [hpow0, sub_zero, hexp]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn]

private lemma integrableOn_rpow_mul_tailAbsMark {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hY₀_meas : Measurable Y₀) (hY₀ : Integrable Y₀ P)
    {r : ℝ} (hr1 : r < 1)
    (hTY : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) P) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-r) * tailAbsMark P T₀ Y₀ x.toNNReal) (Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-r) * tailAbsMark P T₀ Y₀ x.toNNReal
  have hf_meas : Measurable f :=
    (measurable_id.pow_const (-r)).mul
      ((measurable_tailAbsMark hT₀ hY₀).comp measurable_real_toNNReal)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let G : ℝ × Ω → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.1 ^ (-r) * {ω' | p.1.toNNReal < T₀ ω'}.indicator (fun ω' ↦ |Y₀ ω'|) p.2)
  have hG_meas : Measurable G :=
    ENNReal.measurable_ofReal.comp
      (((measurable_id.pow_const (-r)).comp measurable_fst).mul
        (Measurable.indicator (continuous_abs.measurable.comp (hY₀_meas.comp measurable_snd))
          (measurableSet_lt (measurable_real_toNNReal.comp measurable_fst)
            (hT₀.comp measurable_snd))))
  have hslice_x : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ‖f x‖ₑ = ∫⁻ ω, G (x, ω) ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hxr_nn : 0 ≤ x ^ (-r) := Real.rpow_nonneg hx.le (-r)
    have hfx_nn : 0 ≤ f x := mul_nonneg hxr_nn (tailAbsMark_nonneg P T₀ Y₀ x.toNNReal)
    have hint_ω : Integrable
        (fun ω ↦ x ^ (-r) * {ω' | x.toNNReal < T₀ ω'}.indicator (fun ω' ↦ |Y₀ ω'|) ω) P :=
      (hY₀.abs.indicator (measurableSet_lt measurable_const hT₀)).const_mul _
    have hnn_ω : ∀ ω, 0 ≤ x ^ (-r) * {ω' | x.toNNReal < T₀ ω'}.indicator (fun ω' ↦ |Y₀ ω'|) ω :=
      fun ω ↦ mul_nonneg hxr_nn (by by_cases hlt : x.toNNReal < T₀ ω <;> simp [hlt, abs_nonneg])
    rw [Real.eNorm_of_nonneg hfx_nn]
    have hfx_eq : f x =
        ∫ ω, x ^ (-r) * {ω' | x.toNNReal < T₀ ω'}.indicator (fun ω' ↦ |Y₀ ω'|) ω ∂P := by
      dsimp only [f, tailAbsMark]; rw [← integral_const_mul]
    rw [hfx_eq, ofReal_integral_eq_lintegral_ofReal hint_ω (Eventually.of_forall hnn_ω)]
  have hslice_ω (ω : Ω) : (∫⁻ x in Ioi (0 : ℝ), G (x, ω)) =
      ENNReal.ofReal (1 / (1 - r)) * ENNReal.ofReal ((T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) := by
    have hpt : EqOn (fun x : ℝ ↦ G (x, ω))
        (fun x : ℝ ↦ ENNReal.ofReal |Y₀ ω| *
          (Iio (T₀ ω : ℝ)).indicator (fun y : ℝ ↦ ENNReal.ofReal (y ^ (-r))) x) (Ioi 0) := by
      intro x (hx : 0 < x)
      have hiff : x.toNNReal < T₀ ω ↔ x < (T₀ ω : ℝ) := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.le]
      dsimp only [G]
      by_cases hlt : x < (T₀ ω : ℝ)
      · have hlt' : x.toNNReal < T₀ ω := hiff.mpr hlt
        rw [indicator_of_mem hlt', indicator_of_mem (mem_Iio.mpr hlt),
          ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      · have hlt' : ¬ x.toNNReal < T₀ ω := mt hiff.mp hlt
        rw [indicator_of_notMem hlt', indicator_of_notMem (mem_Iio.not.mpr hlt), mul_zero,
          ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      lintegral_Ioo_rpow_neg_eq hr1 (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc (∫⁻ x in Ioi (0 : ℝ), ‖f x‖ₑ)
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ ω, G (x, ω) ∂P := lintegral_congr_ae hslice_x
    _ = ∫⁻ ω, ENNReal.ofReal (1 / (1 - r)) *
          ENNReal.ofReal ((T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) ∂P := by
        rw [lintegral_lintegral_swap hG_meas.aemeasurable]
        exact lintegral_congr hslice_ω
    _ = ENNReal.ofReal (1 / (1 - r)) *
          ∫⁻ ω, ENNReal.ofReal ((T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := by
        have hfin : (∫⁻ ω, ENNReal.ofReal ((T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) ∂P) < ∞ := by
          have hnn : ∀ ω, 0 ≤ (T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω| := fun ω ↦
            mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (abs_nonneg _)
          simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (hnn _)] using hTY.hasFiniteIntegral
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

private def truncCap (r ε : ℝ) (s : ℝ≥0) : ℝ :=
  if s = 0 then ε else min ((s : ℝ) ^ (-r)) ε

private lemma truncCap_nonneg {r ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0) :
    0 ≤ truncCap r ε s := by
  dsimp only [truncCap]; split_ifs
  · exact hε
  · exact le_min (Real.rpow_nonneg (NNReal.coe_nonneg s) (-r)) hε

private lemma truncCap_antitone {r ε : ℝ} (hr0 : 0 < r) :
    Antitone (truncCap r ε) := by
  intro s₁ s₂ hle
  dsimp only [truncCap]
  by_cases hs1 : s₁ = 0
  · subst hs1; simp only [ite_true]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  · have hs2 : s₂ ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hs1).trans_le hle)
    simp only [hs1, hs2, ite_false]
    refine min_le_min ?_ le_rfl
    exact Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs1))
      (NNReal.coe_le_coe.mpr hle) (by linarith)

private lemma rpow_neg_le_truncCap {r ε : ℝ} (hr0 : 0 < r) (hε : 0 < ε)
    {t s : ℝ≥0} (ht : ε ^ (-1 / r) ≤ (t : ℝ)) (hst : s ≤ t) :
    (t : ℝ) ^ (-r) ≤ truncCap r ε s := by
  have htr_le : (t : ℝ) ^ (-r) ≤ ε := by
    calc (t : ℝ) ^ (-r)
        ≤ (ε ^ (-1 / r)) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hε _) ht (by linarith)
      _ = ε ^ ((-1 / r) * (-r)) := (Real.rpow_mul hε.le _ _).symm
      _ = ε := by
          have hmul : (-1 / r) * (-r) = 1 := by field_simp [hr0.ne']
          rw [hmul, Real.rpow_one]
  dsimp only [truncCap]
  split_ifs with hs
  · exact htr_le
  · refine le_min ?_ htr_le
    exact Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))
      (NNReal.coe_le_coe.mpr hst) (by linarith)

private def truncTailAbsMark {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T₀ : Ω → ℝ≥0) (Y₀ : Ω → ℝ) (r ε : ℝ) (s : ℝ≥0) : ℝ :=
  truncCap r ε s * tailAbsMark P T₀ Y₀ s

private lemma truncTailAbsMark_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T₀ : Ω → ℝ≥0) (Y₀ : Ω → ℝ) {r ε : ℝ} (hε : 0 ≤ ε) (s : ℝ≥0) :
    0 ≤ truncTailAbsMark P T₀ Y₀ r ε s :=
  mul_nonneg (truncCap_nonneg hε s) (tailAbsMark_nonneg P T₀ Y₀ s)

private lemma truncTailAbsMark_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ} (hT₀ : Measurable T₀) (hY₀ : Integrable Y₀ P)
    {r ε : ℝ} (hr0 : 0 < r) (hε : 0 ≤ ε) :
    Antitone (truncTailAbsMark P T₀ Y₀ r ε) := by
  intro s₁ s₂ hle
  exact mul_le_mul (truncCap_antitone hr0 hle) (tailAbsMark_antitone hT₀ hY₀ hle)
    (tailAbsMark_nonneg P T₀ Y₀ s₂) (truncCap_nonneg hε s₁)

private lemma truncTailAbsMark_le_rpow_Ioi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T₀ : Ω → ℝ≥0) (Y₀ : Ω → ℝ) (r ε : ℝ) {x : ℝ} (hx : 0 < x) :
    truncTailAbsMark P T₀ Y₀ r ε x.toNNReal ≤ x ^ (-r) * tailAbsMark P T₀ Y₀ x.toNNReal := by
  have hx_ne : x.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hx).ne'
  dsimp only [truncTailAbsMark, truncCap]
  rw [ite_eq_right_iff.mpr fun h ↦ (hx_ne h).elim, Real.coe_toNNReal x hx.le]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (tailAbsMark_nonneg P T₀ Y₀ _)

private lemma integrableOn_truncTailAbsMark {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hY₀_meas : Measurable Y₀) (hY₀ : Integrable Y₀ P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hTY : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) P) :
    IntegrableOn (fun x : ℝ ↦ truncTailAbsMark P T₀ Y₀ r ε x.toNNReal) (Ioi 0) := by
  have hdom := integrableOn_rpow_mul_tailAbsMark hT₀ hY₀_meas hY₀ hr1 hTY
  have hmeas : Measurable (fun x : ℝ ↦ truncTailAbsMark P T₀ Y₀ r ε x.toNNReal) :=
    (truncTailAbsMark_antitone hT₀ hY₀ hr0 hε).measurable.comp measurable_real_toNNReal
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (truncTailAbsMark_nonneg P T₀ Y₀ hε _)]
  exact truncTailAbsMark_le_rpow_Ioi P T₀ Y₀ r ε hx

private lemma tendsto_integral_truncTailAbsMark_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hY₀_meas : Measurable Y₀) (hY₀ : Integrable Y₀ P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hTY : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) P) :
    Tendsto (fun n : ℕ ↦
        ∫ x in Ioi (0 : ℝ), truncTailAbsMark P T₀ Y₀ r (1 / ((n : ℝ) + 1)) x.toNNReal)
      atTop (𝓝 0) := by
  let dom : ℝ → ℝ := fun x ↦ x ^ (-r) * tailAbsMark P T₀ Y₀ x.toNNReal
  have hdom := integrableOn_rpow_mul_tailAbsMark hT₀ hY₀_meas hY₀ hr1 hTY
  have h0 : (∫ _ in Ioi (0 : ℝ), (0 : ℝ)) = 0 := integral_zero _ _
  nth_rw 2 [← h0]
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x ↦ truncTailAbsMark P T₀ Y₀ r (1 / ((n : ℝ) + 1)) x.toNNReal)
    (f := fun _ ↦ (0 : ℝ)) (bound := dom)
    (fun n ↦ (integrableOn_truncTailAbsMark hT₀ hY₀_meas hY₀ hr0 hr1 (by positivity)
      hTY).aestronglyMeasurable)
    hdom
    (fun n ↦ ?_)
    ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (truncTailAbsMark_nonneg P T₀ Y₀ (by positivity) _)]
    exact truncTailAbsMark_le_rpow_Ioi P T₀ Y₀ r _ hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hx_ne : x.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hx).ne'
    have hlim_eps : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_min : Tendsto (fun n : ℕ ↦ min (x ^ (-r)) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = min (x ^ (-r)) 0 by
        exact (min_eq_right (Real.rpow_nonneg hx.le (-r))).symm]
      exact tendsto_const_nhds.min hlim_eps
    have heq : (fun n : ℕ ↦ truncTailAbsMark P T₀ Y₀ r (1 / ((n : ℝ) + 1)) x.toNNReal) =
        fun n : ℕ ↦ min (x ^ (-r)) (1 / ((n : ℝ) + 1)) * tailAbsMark P T₀ Y₀ x.toNNReal := by
      ext n; dsimp only [truncTailAbsMark, truncCap]
      rw [ite_eq_right_iff.mpr fun h ↦ (hx_ne h).elim, Real.coe_toNNReal x hx.le]
    rw [heq]
    simpa only [zero_mul] using hlim_min.mul_const (tailAbsMark P T₀ Y₀ x.toNNReal)

private lemma summable_rpow_mul_tailAbsMark_nat_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hY₀_meas : Measurable Y₀) (hY₀ : Integrable Y₀ P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hTY : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) P)
    {d : ℝ≥0} (hd : 0 < d) :
    Summable (fun k : ℕ ↦ (((k : ℝ≥0) * d : ℝ≥0) : ℝ) ^ (-r) *
      tailAbsMark P T₀ Y₀ ((k : ℝ≥0) * d)) := by
  let g₁ : ℝ≥0 → ℝ := fun s ↦ ((s + d : ℝ≥0) : ℝ) ^ (-r) * tailAbsMark P T₀ Y₀ (s + d)
  have hg₁_nn : ∀ s, 0 ≤ g₁ s := fun s ↦
    mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) (-r)) (tailAbsMark_nonneg P T₀ Y₀ _)
  have hg₁_anti : Antitone g₁ := by
    intro s₁ s₂ hle
    have hadd : s₁ + d ≤ s₂ + d := add_le_add_left hle d
    have h1 : ((s₂ + d : ℝ≥0) : ℝ) ^ (-r) ≤ ((s₁ + d : ℝ≥0) : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr (add_pos_of_nonneg_of_pos zero_le hd))
        (NNReal.coe_le_coe.mpr hadd) (by linarith)
    exact mul_le_mul h1 (tailAbsMark_antitone hT₀ hY₀ hadd)
      (tailAbsMark_nonneg P T₀ Y₀ _) (Real.rpow_nonneg (NNReal.coe_nonneg _) (-r))
  have hg₁_int : IntegrableOn (fun x : ℝ ↦ g₁ x.toNNReal) (Ioi 0) := by
    have hdom := integrableOn_rpow_mul_tailAbsMark hT₀ hY₀_meas hY₀ hr1 hTY
    have hmeas : Measurable (fun x : ℝ ↦ g₁ x.toNNReal) :=
      hg₁_anti.measurable.comp measurable_real_toNNReal
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (hg₁_nn _)]
    have hle_x : x.toNNReal ≤ x.toNNReal + d := le_self_add
    have h1 : ((x.toNNReal + d : ℝ≥0) : ℝ) ^ (-r) ≤ x ^ (-r) := by
      calc ((x.toNNReal + d : ℝ≥0) : ℝ) ^ (-r)
          ≤ ((x.toNNReal : ℝ≥0) : ℝ) ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hx))
              (NNReal.coe_le_coe.mpr hle_x) (by linarith)
        _ = x ^ (-r) := by rw [Real.coe_toNNReal x hx.le]
    exact mul_le_mul h1 (tailAbsMark_antitone hT₀ hY₀ hle_x)
      (tailAbsMark_nonneg P T₀ Y₀ _) (Real.rpow_nonneg hx.le (-r))
  have hsum_shift : Summable (fun k : ℕ ↦ g₁ ((k : ℝ≥0) * d)) :=
    summable_nat_mul_of_antitone_integrableOn hg₁_anti hg₁_nn hg₁_int hd
  rw [← summable_nat_add_iff 1]
  refine hsum_shift.congr fun k ↦ ?_
  dsimp only [g₁]
  have hcast : ((k + 1 : ℕ) : ℝ≥0) * d = (k : ℝ≥0) * d + d := by push_cast; ring
  rw [hcast]

private lemma tendsto_tsum_truncTailAbsMark_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℝ≥0} {Y₀ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hY₀_meas : Measurable Y₀) (hY₀ : Integrable Y₀ P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hTY : Integrable (fun ω ↦ (T₀ ω : ℝ) ^ (1 - r) * |Y₀ ω|) P)
    {d : ℝ≥0} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦
        ∑' k : ℕ, truncTailAbsMark P T₀ Y₀ r (1 / ((n : ℝ) + 1)) ((k : ℝ≥0) * d))
      atTop (𝓝 0) := by
  let bound : ℕ → ℝ := fun k ↦
    if k = 0 then tailAbsMark P T₀ Y₀ 0
    else (((k : ℝ≥0) * d : ℝ≥0) : ℝ) ^ (-r) * tailAbsMark P T₀ Y₀ ((k : ℝ≥0) * d)
  have hbound_sum : Summable bound := by
    have h1 := summable_rpow_mul_tailAbsMark_nat_mul hT₀ hY₀_meas hY₀ hr0 hr1 hTY hd
    rw [← summable_nat_add_iff 1] at h1 ⊢
    refine h1.congr fun k ↦ ?_
    dsimp only [bound]
    rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim]
  rw [← tsum_zero]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k ↦ ?_)
    (Eventually.of_forall fun n k ↦ ?_)
  · have hlim_eps : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    by_cases hk : k = 0
    · subst hk
      have heq : (fun n : ℕ ↦
          truncTailAbsMark P T₀ Y₀ r (1 / ((n : ℝ) + 1)) (((0 : ℕ) : ℝ≥0) * d)) =
          fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * tailAbsMark P T₀ Y₀ 0 := by
        ext n; simp [truncTailAbsMark, truncCap]
      rw [heq]; simpa only [zero_mul] using hlim_eps.mul_const (tailAbsMark P T₀ Y₀ 0)
    · have hkd_ne : (k : ℝ≥0) * d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) hd.ne'
      have hlim_min : Tendsto
          (fun n : ℕ ↦ min ((((k : ℝ≥0) * d : ℝ≥0) : ℝ) ^ (-r)) (1 / ((n : ℝ) + 1)))
          atTop (𝓝 0) := by
        rw [show (0 : ℝ) = min ((((k : ℝ≥0) * d : ℝ≥0) : ℝ) ^ (-r)) 0 by
          exact (min_eq_right (Real.rpow_nonneg (NNReal.coe_nonneg _) (-r))).symm]
        exact tendsto_const_nhds.min hlim_eps
      have heq : (fun n : ℕ ↦ truncTailAbsMark P T₀ Y₀ r (1 / ((n : ℝ) + 1)) ((k : ℝ≥0) * d)) =
          fun n : ℕ ↦ min ((((k : ℝ≥0) * d : ℝ≥0) : ℝ) ^ (-r)) (1 / ((n : ℝ) + 1)) *
            tailAbsMark P T₀ Y₀ ((k : ℝ≥0) * d) := by
        ext n; dsimp only [truncTailAbsMark, truncCap]
        rw [ite_eq_right_iff.mpr fun h ↦ (hkd_ne h).elim]
      rw [heq]; simpa only [zero_mul] using hlim_min.mul_const (tailAbsMark P T₀ Y₀ ((k : ℝ≥0) * d))
  · rw [Real.norm_of_nonneg (truncTailAbsMark_nonneg P T₀ Y₀ (by positivity) _)]
    dsimp only [bound]
    by_cases hk : k = 0
    · subst hk
      dsimp only [truncTailAbsMark, truncCap]
      simp only [Nat.cast_zero, zero_mul, ite_true]
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hle1 (tailAbsMark_nonneg P T₀ Y₀ 0)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      have hkd_ne : (k : ℝ≥0) * d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) hd.ne'
      dsimp only [truncTailAbsMark, truncCap]
      rw [ite_eq_right_iff.mpr fun h ↦ (hkd_ne h).elim]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (tailAbsMark_nonneg P T₀ Y₀ _)

private lemma integral_abs_eval_div_rpow_le_renewalConv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (hY_int : Integrable (Y 0) P)
    {r ε : ℝ} (hr0 : 0 < r) (hε : 0 < ε)
    {t : ℝ≥0} (ht : ε ^ (-1 / r) ≤ (t : ℝ)) :
    (∫ ω, |Y (renewalCountNat T t ω) ω| ∂P) / (t : ℝ) ^ r ≤
      renewalConv (truncTailAbsMark P (T 0) (Y 0) r ε) (P.map (T 0)).renewalMeasure t := by
  have := hindep.isProbabilityMeasure
  have ht_pos : 0 < (t : ℝ) := (Real.rpow_pos_of_pos hε _).trans_le ht
  have hF0 : (P.map (T 0)) {0} < 1 := by rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
  have hU_fin : (P.map (T 0)).renewalMeasure (Iic t) < ∞ :=
    (P.map (T 0)).renewalMeasure_Iic_lt_top hF0 t
  have hindep_abs : iIndepFun (fun n ω ↦ (T n ω, |Y n ω|)) P :=
    hindep.comp (fun _ p ↦ (p.1, |p.2|))
      (fun _ ↦ measurable_fst.prodMk (continuous_abs.measurable.comp measurable_snd))
  have hid_abs : ∀ n, IdentDistrib (fun ω ↦ (T n ω, |Y n ω|)) (fun ω ↦ (T 0 ω, |Y 0 ω|)) P P :=
    fun n ↦ (hid n).comp (measurable_fst.prodMk (continuous_abs.measurable.comp measurable_snd))
  have hconv_eq := (integrable_and_integral_eval_renewalCountNat_eq_renewalConv hT
    (fun n ↦ continuous_abs.measurable.comp (hY n)) hindep_abs hid_abs hzero hY_int.abs t).2
  change ∫ ω, |Y (renewalCountNat T t ω) ω| ∂P =
    renewalConv (tailAbsMark P (T 0) (Y 0)) (P.map (T 0)).renewalMeasure t at hconv_eq
  rw [hconv_eq, div_eq_inv_mul, ← Real.rpow_neg ht_pos.le,
    renewalConv_def, renewalConv_def, ← integral_const_mul]
  have hint1 : IntegrableOn (fun s ↦ (t : ℝ) ^ (-r) * tailAbsMark P (T 0) (Y 0) (t - s))
      (Iic t) (P.map (T 0)).renewalMeasure :=
    (integrableOn_Iic_sub (measurable_tailAbsMark (hT 0) hY_int)
      (fun s _ ↦ by
        rw [abs_of_nonneg (tailAbsMark_nonneg P (T 0) (Y 0) s)]
        exact tailAbsMark_antitone (hT 0) hY_int bot_le) hU_fin.ne).const_mul _
  have hint2 : IntegrableOn (fun s ↦ truncTailAbsMark P (T 0) (Y 0) r ε (t - s))
      (Iic t) (P.map (T 0)).renewalMeasure :=
    integrableOn_Iic_sub
      (truncTailAbsMark_antitone (hT 0) hY_int hr0 hε.le).measurable
      (fun s _ ↦ by
        rw [abs_of_nonneg (truncTailAbsMark_nonneg P (T 0) (Y 0) hε.le s)]
        exact truncTailAbsMark_antitone (hT 0) hY_int hr0 hε.le bot_le) hU_fin.ne
  refine setIntegral_mono_on hint1 hint2 measurableSet_Iic fun s _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (rpow_neg_le_truncCap hr0 hε ht tsub_le_self)
    (tailAbsMark_nonneg P (T 0) (Y 0) (t - s))

/-- **Lemma 5.6 (`\label{LEr}`)**: for i.i.d. interarrival-mark pairs $(T_n, Y_n)$ with
$P(T_0 = 0) < 1$, $0 < r \le 1$, and finite moments $\mathbb{E}[T_0] < \infty$,
$\mathbb{E}[|Y_0|] < \infty$, and $\mathbb{E}[T_0^{1 - r} |Y_0|] < \infty$, we have
$\mathbb{E}[Y_{N(t)}] / t^r \to 0$ as $t \to \infty$ (0-indexed `Y (renewalCountNat T t ω) ω`,
corresponding to paper $Y_{\tau(t)}$). -/
theorem tendsto_integral_eval_renewalCountNat_div_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hY : ∀ n, Measurable (Y n))
    (hindep : iIndepFun (fun n ω ↦ (T n ω, Y n ω)) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ (T n ω, Y n ω)) (fun ω ↦ (T 0 ω, Y 0 ω)) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hY_int : Integrable (Y 0) P)
    (hTY_int : Integrable (fun ω ↦ (T 0 ω : ℝ) ^ (1 - r) * |Y 0 ω|) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Y (renewalCountNat T t ω) ω ∂P) / (t : ℝ) ^ r) atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · have habs_lim := tendsto_integral_abs_eval_renewalCountNat_div hT hY hindep hid hzero hY_int
    refine squeeze_zero_norm (fun t ↦ ?_) habs_lim
    rw [Real.norm_eq_abs, abs_div, Real.rpow_one, abs_of_nonneg (NNReal.coe_nonneg t)]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (NNReal.coe_nonneg t)
  · have hF_prob : IsProbabilityMeasure (P.map (T 0)) :=
      ⟨by rw [Measure.map_apply (hT 0) MeasurableSet.univ]; simp⟩
    have hF0 : (P.map (T 0)) {0} < 1 := by
      rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)]
    let c : ℝ := ((∫⁻ u, (u : ℝ≥0∞) ∂(P.map (T 0)))⁻¹).toReal
    have hnorm_le (t : ℝ≥0) :
        ‖(∫ ω, Y (renewalCountNat T t ω) ω ∂P) / (t : ℝ) ^ r‖ ≤
          (∫ ω, |Y (renewalCountNat T t ω) ω| ∂P) / (t : ℝ) ^ r := by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg t) r)]
      exact div_le_div_of_nonneg_right abs_integral_le_integral_abs
        (Real.rpow_nonneg (NNReal.coe_nonneg t) r)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    by_cases hlat : (P.map (T 0)).IsLattice
    · obtain ⟨d, hmax⟩ := hlat.exists_isGreatest_of_measure_zero_lt_one hF0
      have ha : (P.map (T 0)).IsLatticeSpan d := hmax.1
      have htsum_zero := tendsto_tsum_truncTailAbsMark_zero (hT 0) (hY 0) hY_int hr0 hr_lt hTY_int
        ha.pos
      have hlim_zero : Tendsto (fun n : ℕ ↦
          (d : ℝ) * c * ∑' k : ℕ, truncTailAbsMark P (T 0) (Y 0) r (1 / ((n : ℝ) + 1))
            ((k : ℝ≥0) * d)) atTop (𝓝 0) := by
        simpa only [mul_zero] using htsum_zero.const_mul ((d : ℝ) * c)
      obtain ⟨n, hn⟩ := (hlim_zero.eventually (gt_mem_nhds hδ)).exists
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hev := ha.eventually_renewalConv_lt_of_antitone hmax
        (truncTailAbsMark_antitone (hT 0) hY_int hr0 hε.le)
        (truncTailAbsMark_nonneg P (T 0) (Y 0) hε.le)
        (integrableOn_truncTailAbsMark (hT 0) (hY 0) hY_int hr0 hr_lt hε.le hTY_int) hn
      rw [eventually_atTop] at hev
      obtain ⟨t₀, ht₀⟩ := hev
      refine ⟨max t₀ ⟨ε ^ (-1 / r), by positivity⟩, fun t ht ↦ ?_⟩
      rw [dist_zero_right]
      have ht_ge1 : t₀ ≤ t := (le_max_left _ _).trans ht
      have ht_ge2 : ε ^ (-1 / r) ≤ (t : ℝ) := by
        exact_mod_cast (le_max_right t₀ ⟨ε ^ (-1 / r), by positivity⟩).trans ht
      exact (hnorm_le t).trans_lt
        ((integral_abs_eval_div_rpow_le_renewalConv hT hY hindep hid hzero hY_int hr0 hε
          ht_ge2).trans_lt (ht₀ t ht_ge1))
    · have hint_zero :=
        tendsto_integral_truncTailAbsMark_zero (hT 0) (hY 0) hY_int hr0 hr_lt hTY_int
      have hlim_zero : Tendsto (fun n : ℕ ↦
          c * ∫ x in Ioi (0 : ℝ), truncTailAbsMark P (T 0) (Y 0) r (1 / ((n : ℝ) + 1)) x.toNNReal)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hint_zero.const_mul c
      obtain ⟨n, hn⟩ := (hlim_zero.eventually (gt_mem_nhds (half_pos hδ))).exists
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hconv_lim := (P.map (T 0)).tendsto_renewalConv_of_not_isLattice hlat
        (truncTailAbsMark_antitone (hT 0) hY_int hr0 hε.le)
        (truncTailAbsMark_nonneg P (T 0) (Y 0) hε.le)
        (integrableOn_truncTailAbsMark (hT 0) (hY 0) hY_int hr0 hr_lt hε.le hTY_int)
      have hev : ∀ᶠ t : ℝ≥0 in atTop,
          renewalConv (truncTailAbsMark P (T 0) (Y 0) r ε) (P.map (T 0)).renewalMeasure t < δ :=
        hconv_lim.eventually (gt_mem_nhds (lt_trans hn (half_lt_self hδ)))
      rw [eventually_atTop] at hev
      obtain ⟨t₀, ht₀⟩ := hev
      refine ⟨max t₀ ⟨ε ^ (-1 / r), by positivity⟩, fun t ht ↦ ?_⟩
      rw [dist_zero_right]
      have ht_ge1 : t₀ ≤ t := (le_max_left _ _).trans ht
      have ht_ge2 : ε ^ (-1 / r) ≤ (t : ℝ) := by
        exact_mod_cast (le_max_right t₀ ⟨ε ^ (-1 / r), by positivity⟩).trans ht
      exact (hnorm_le t).trans_lt
        ((integral_abs_eval_div_rpow_le_renewalConv hT hY hindep hid hzero hY_int hr0 hε
          ht_ge2).trans_lt (ht₀ t ht_ge1))

end SublinearMarkRate

/-! ### 2. Integrability of `Z(t)`, Theorem 5.3 (`\label{TE1}`), and Theorem 5.4 (`\label{TEr}`) -/

namespace HasRegenerativeIncrements

section MeanAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}

private lemma integrable_regenCycleInc_zero (h : HasRegenerativeIncrements Z ξ P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    Integrable (regenCycleInc Z ξ 0) P :=
  hM_int.mono' (h.measurable_regenCycleInc 0).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact h.abs_inc_le_regenCycleSup 0 ω)

private lemma integrable_eval_first (h : HasRegenerativeIncrements Z ξ P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    Integrable (fun ω ↦ Z (ξ 0 ω) ω) P := by
  have heq : (fun ω ↦ Z (ξ 0 ω) ω) = regenCycleInc Z ξ 0 :=
    funext fun ω ↦ (regenCycleInc_zero ξ (h.zero_eq ω)).symm
  rw [heq]; exact h.integrable_regenCycleInc_zero hM_int

/-- For any process $Z$ with regenerative increments having $\mathbb{E}[M_0] < \infty$, the
fixed-time marginal $Z(t)$ is integrable for every $t \in \mathbb{R}_{\ge 0}$. -/
theorem integrable_eval (h : HasRegenerativeIncrements Z ξ P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) (t : ℝ≥0) :
    Integrable (Z t) P := by
  have hsum_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), regenCycleInc Z ξ k ω) P :=
    integrable_sum_range_renewalCountNat_succ h.measurable_ξ h.measurable_regenCycleInc
      h.iIndepFun_pair_inc h.identDistrib_pair_inc h.measure_ξ_zero_lt_one
      (h.integrable_regenCycleInc_zero hM_int) t
  have hsup_int : Integrable (fun ω ↦ 2 * regenCycleSup Z ξ (renewalCountNat ξ t ω) ω) P :=
    ((integrable_and_integral_eval_renewalCountNat_eq_renewalConv h.measurable_ξ
      h.measurable_regenCycleSup h.iIndepFun_pair_sup h.identDistrib_pair_sup
      h.measure_ξ_zero_lt_one hM_int t).1).const_mul 2
  have hdiff_int : Integrable
      (fun ω ↦ Z t ω - Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) P := by
    refine hsup_int.mono' ?_ ?_
    · exact ((h.measurable_Z t).sub
        (measurable_eval_of_isRightContinuous h.measurable_Z
          (fun ω ↦ (h.cadlag ω).isRightContinuous)
          (Measurable.eval_index
            (measurable_pi_iff.mpr fun k ↦ measurable_arrival h.measurable_ξ k)
            ((measurable_renewalCountNat h.measurable_ξ t).add_const 1)))).aestronglyMeasurable
    · filter_upwards [h.ae_tendsto_arrival_atTop] with ω hω
      rw [Real.norm_eq_abs]
      exact h.abs_sub_arrival_renewalCountNat_succ_le hω t
  have hsum_eq : (fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), regenCycleInc Z ξ k ω) =
      fun ω ↦ Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω :=
    funext fun ω ↦ by
      rw [← regenCycleSum_def]
      exact regenCycleSum_eq ξ (renewalCountNat ξ t ω + 1) (h.zero_eq ω)
  rw [hsum_eq] at hsum_int
  have hrecomb : Z t = (fun ω ↦ Z t ω - Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) +
      fun ω ↦ Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω :=
    funext fun ω ↦ (sub_add_cancel _ _).symm
  rw [hrecomb]
  exact hdiff_int.add hsum_int

private lemma integral_regenCentered_first_eq_zero (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    ∫ ω, regenCentered Z (regenDrift Z ξ P) (ξ 0 ω) ω ∂P = 0 := by
  have hμ_ne : regenMean ξ P ≠ 0 := (h.regenMean_pos hξ_int).ne'
  simp only [regenCentered_apply]
  rw [integral_sub (h.integrable_eval_first hM_int) (hξ_int.const_mul (regenDrift Z ξ P)),
    integral_const_mul, regenDrift_def, ← regenMean_def, div_mul_cancel₀ _ hμ_ne, sub_self]

private lemma integrable_regenCycleSup_regenCentered_drift (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    Integrable (regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ 0) P :=
  let a : ℝ := regenDrift Z ξ P
  have hhat : HasRegenerativeIncrements (regenCentered Z a) ξ P := h.sub_linear a
  (hM_int.add (hξ_int.const_mul |a|)).mono'
    (hhat.measurable_regenCycleSup 0).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hhat.regenCycleSup_nonneg 0 ω)]
      exact h.regenCycleSup_regenCentered_le a 0 ω)

private lemma abs_integral_sub_mul_le (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) (t : ℝ≥0) :
    |∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)| ≤
      2 * ∫ ω, regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ
        (renewalCountNat ξ t ω) ω ∂P := by
  have := h.isProbabilityMeasure
  let a : ℝ := regenDrift Z ξ P
  let Zhat : ℝ≥0 → Ω → ℝ := regenCentered Z a
  have hhat : HasRegenerativeIncrements Zhat ξ P := h.sub_linear a
  have hMhat_int : Integrable (regenCycleSup Zhat ξ 0) P :=
    h.integrable_regenCycleSup_regenCentered_drift hξ_int hM_int
  have hwald : ∫ ω, Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω ∂P = 0 := by
    have hsum_eq : (fun ω ↦ Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) =
        fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), regenCycleInc Zhat ξ k ω :=
      funext fun ω ↦ by
        rw [← regenCycleSum_def]
        exact (regenCycleSum_eq ξ (renewalCountNat ξ t ω + 1) (hhat.zero_eq ω)).symm
    rw [hsum_eq, integral_sum_range_renewalCountNat_succ hhat.measurable_ξ
      hhat.measurable_regenCycleInc hhat.iIndepFun_pair_inc hhat.identDistrib_pair_inc
      hhat.measure_ξ_zero_lt_one (hhat.integrable_regenCycleInc_zero hMhat_int) t]
    have h0 : ∫ ω, regenCycleInc Zhat ξ 0 ω ∂P = 0 := by
      have heq0 : regenCycleInc Zhat ξ 0 = fun ω ↦ Zhat (ξ 0 ω) ω :=
        funext fun ω ↦ regenCycleInc_zero ξ (hhat.zero_eq ω)
      rw [heq0]; exact h.integral_regenCentered_first_eq_zero hξ_int hM_int
    rw [h0, mul_zero]
  have hsum_int : Integrable (fun ω ↦ Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) P := by
    have hsum_eq : (fun ω ↦ Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) =
        fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), regenCycleInc Zhat ξ k ω :=
      funext fun ω ↦ by
        rw [← regenCycleSum_def]
        exact (regenCycleSum_eq ξ (renewalCountNat ξ t ω + 1) (hhat.zero_eq ω)).symm
    rw [hsum_eq]
    exact integrable_sum_range_renewalCountNat_succ hhat.measurable_ξ
      hhat.measurable_regenCycleInc hhat.iIndepFun_pair_inc hhat.identDistrib_pair_inc
      hhat.measure_ξ_zero_lt_one (hhat.integrable_regenCycleInc_zero hMhat_int) t
  have hsup_int : Integrable (fun ω ↦ regenCycleSup Zhat ξ (renewalCountNat ξ t ω) ω) P :=
    (integrable_and_integral_eval_renewalCountNat_eq_renewalConv hhat.measurable_ξ
      hhat.measurable_regenCycleSup hhat.iIndepFun_pair_sup hhat.identDistrib_pair_sup
      hhat.measure_ξ_zero_lt_one hMhat_int t).1
  have hsub_eq : ∫ ω, Z t ω ∂P - a * (t : ℝ) =
      ∫ ω, (Zhat t ω - Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) ∂P := by
    rw [integral_sub (hhat.integrable_eval hMhat_int t) hsum_int, hwald, sub_zero]
    simp only [Zhat, regenCentered_apply]
    rw [integral_sub (h.integrable_eval hM_int t) (integrable_const (a * (t : ℝ))),
      integral_const, probReal_univ, one_smul]
  rw [hsub_eq, ← integral_const_mul]
  calc |∫ ω, (Zhat t ω - Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) ∂P|
      ≤ ∫ ω, |Zhat t ω - Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, 2 * regenCycleSup Zhat ξ (renewalCountNat ξ t ω) ω ∂P := by
        refine integral_mono_ae ?_ (hsup_int.const_mul 2) ?_
        · have hm_diff : Measurable
              (fun ω ↦ |Zhat t ω - Zhat (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω|) :=
            ((hhat.measurable_Z t).sub
              (measurable_eval_of_isRightContinuous hhat.measurable_Z
                (fun ω ↦ (hhat.cadlag ω).isRightContinuous)
                (Measurable.eval_index
                  (measurable_pi_iff.mpr fun k ↦ measurable_arrival hhat.measurable_ξ k)
                  ((measurable_renewalCountNat hhat.measurable_ξ t).add_const 1)))).norm
          refine (hsup_int.const_mul 2).mono' hm_diff.aestronglyMeasurable ?_
          filter_upwards [hhat.ae_tendsto_arrival_atTop] with ω hω
          rw [Real.norm_eq_abs, abs_abs]
          exact hhat.abs_sub_arrival_renewalCountNat_succ_le hω t
        · filter_upwards [hhat.ae_tendsto_arrival_atTop] with ω hω
          exact hhat.abs_sub_arrival_renewalCountNat_succ_le hω t

private lemma tendsto_integral_sub_mul_div_of_tendsto_sup_div (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P)
    {f : ℝ≥0 → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hlim : Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ
        (renewalCountNat ξ t ω) ω ∂P) / f t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / f t)
      atTop (𝓝 0) := by
  have hlim2 : Tendsto (fun t : ℝ≥0 ↦
      2 * ((∫ ω, regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ
        (renewalCountNat ξ t ω) ω ∂P) / f t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul 2
  refine squeeze_zero_norm (fun t ↦ ?_) hlim2
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hf t), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.abs_integral_sub_mul_le hξ_int hM_int t) (hf t)

/-- **Theorem 5.3 (`\label{TE1}`)**: for a càdlàg process $Z$ with regenerative increments over
$\xi$ having finite mean interarrival time $\mathbb{E}[\xi_0] < \infty$ and finite cycle-supremum
expectation $\mathbb{E}[M_0] < \infty$,
$$(\mathbb{E}[Z(t)] - a t) / t \to 0 \qquad \text{as } t \to \infty,$$
where $a = \mathrm{regenDrift}\ Z\ \xi\ P$. -/
theorem tendsto_integral_sub_mul_div_self (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ))
      atTop (𝓝 0) := by
  let hhat : HasRegenerativeIncrements (regenCentered Z (regenDrift Z ξ P)) ξ P :=
    h.sub_linear (regenDrift Z ξ P)
  have habs_lim := tendsto_integral_abs_eval_renewalCountNat_div hhat.measurable_ξ
    hhat.measurable_regenCycleSup hhat.iIndepFun_pair_sup hhat.identDistrib_pair_sup
    hhat.measure_ξ_zero_lt_one (h.integrable_regenCycleSup_regenCentered_drift hξ_int hM_int)
  have heq : (fun t : ℝ≥0 ↦
      (∫ ω, |regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ
        (renewalCountNat ξ t ω) ω| ∂P) / (t : ℝ)) =
      fun t : ℝ≥0 ↦
        (∫ ω, regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ
          (renewalCountNat ξ t ω) ω ∂P) / (t : ℝ) := by
    ext t; congr 2; ext ω; exact abs_of_nonneg (hhat.regenCycleSup_nonneg _ ω)
  rw [heq] at habs_lim
  exact h.tendsto_integral_sub_mul_div_of_tendsto_sup_div hξ_int hM_int
    (fun t ↦ NNReal.coe_nonneg t) habs_lim

private lemma integrable_of_integrable_rpow_ge_one {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {p : ℝ} (hp : 1 ≤ p) (hXp : Integrable (fun ω ↦ (X ω) ^ p) P) [IsProbabilityMeasure P] :
    Integrable X P := by
  refine ((integrable_const (1 : ℝ)).add hXp).mono' hX_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hX_nn ω)]
  dsimp only [Pi.add_apply]
  rcases le_total (X ω) 1 with h1 | h1
  · linarith [Real.rpow_nonneg (hX_nn ω) p]
  · have hle : X ω ≤ (X ω) ^ p := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hp
    linarith

/-- **Theorem 5.4(i) (`\label{TEr1}`)**: for $0 < r \le 1$, if $\mathbb{E}[\xi_0^{2 - r}] < \infty$,
$\mathbb{E}[M_0] < \infty$, and $\mathbb{E}[\xi_0^{1 - r} M_0] < \infty$, then
$$(\mathbb{E}[Z(t)] - a t) / t^r \to 0 \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_integral_sub_mul_div_rpow (h : HasRegenerativeIncrements Z ξ P)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hξ_r_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 - r)) P)
    (hM_int : Integrable (regenCycleSup Z ξ 0) P)
    (hξM_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (1 - r) * regenCycleSup Z ξ 0 ω) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ) ^ r)
      atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  have hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P :=
    integrable_of_integrable_rpow_ge_one (h.measurable_ξ 0).coe_nnreal_real
      (fun ω ↦ NNReal.coe_nonneg _) (by linarith) hξ_r_int
  let a : ℝ := regenDrift Z ξ P
  let hhat : HasRegenerativeIncrements (regenCentered Z a) ξ P := h.sub_linear a
  have hξMhat_int : Integrable
      (fun ω ↦ (ξ 0 ω : ℝ) ^ (1 - r) * |regenCycleSup (regenCentered Z a) ξ 0 ω|) P := by
    refine (hξM_int.add (hξ_r_int.const_mul |a|)).mono'
      (((h.measurable_ξ 0).coe_nnreal_real.pow_const (1 - r)).mul
        (continuous_abs.measurable.comp (hhat.measurable_regenCycleSup 0))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hx_nn : 0 ≤ (ξ 0 ω : ℝ) := NNReal.coe_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_nn _) (abs_nonneg _)),
      abs_of_nonneg (hhat.regenCycleSup_nonneg 0 ω)]
    have hpow_mul : (ξ 0 ω : ℝ) ^ (1 - r) * (ξ 0 ω : ℝ) = (ξ 0 ω : ℝ) ^ (2 - r) := by
      rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
      · rw [← hx0, mul_zero, Real.zero_rpow (by linarith)]
      · nth_rw 2 [← Real.rpow_one (ξ 0 ω : ℝ)]
        rw [← Real.rpow_add hx_pos]
        congr 1; ring
    calc (ξ 0 ω : ℝ) ^ (1 - r) * regenCycleSup (regenCentered Z a) ξ 0 ω
        ≤ (ξ 0 ω : ℝ) ^ (1 - r) * (regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ)) :=
          mul_le_mul_of_nonneg_left (h.regenCycleSup_regenCentered_le a 0 ω)
            (Real.rpow_nonneg hx_nn _)
      _ = (ξ 0 ω : ℝ) ^ (1 - r) * regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ) ^ (2 - r) := by
          rw [mul_add, ← mul_assoc, mul_comm ((ξ 0 ω : ℝ) ^ (1 - r)) |a|, mul_assoc, hpow_mul]
  have hlem := tendsto_integral_eval_renewalCountNat_div_rpow hhat.measurable_ξ
    hhat.measurable_regenCycleSup hhat.iIndepFun_pair_sup hhat.identDistrib_pair_sup
    hhat.measure_ξ_zero_lt_one hr0 hr1
    (h.integrable_regenCycleSup_regenCentered_drift hξ_int hM_int) hξMhat_int
  exact h.tendsto_integral_sub_mul_div_of_tendsto_sup_div hξ_int hM_int
    (fun t ↦ Real.rpow_nonneg (NNReal.coe_nonneg t) r) hlem

private lemma integrable_rpow_le_of_nonneg {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {s p : ℝ} (hs : 0 ≤ s) (hsp : s ≤ p) (hXp : Integrable (fun ω ↦ (X ω) ^ p) P)
    [IsProbabilityMeasure P] :
    Integrable (fun ω ↦ (X ω) ^ s) P := by
  refine ((integrable_const (1 : ℝ)).add hXp).mono'
    (hX_meas.pow_const s).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hX_nn ω) s)]
  dsimp only [Pi.add_apply]
  rcases le_total (X ω) 1 with h1 | h1
  · linarith [Real.rpow_le_one (hX_nn ω) h1 hs, Real.rpow_nonneg (hX_nn ω) p]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 hsp]

private lemma memLp_of_integrable_rpow_nonneg {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {p : ℝ} (hp : 0 < p) (hXp : Integrable (fun ω ↦ (X ω) ^ p) P) :
    MemLp X (ENNReal.ofReal p) P := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : eLpNorm X (ENNReal.ofReal p) P < ∞ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_top
      hX_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    have heq : (fun ω ↦ ‖X ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal ((X ω) ^ p) := by
      ext ω
      rw [Real.eNorm_of_nonneg (hX_nn ω), ENNReal.ofReal_rpow_of_nonneg (hX_nn ω) hp.le]
    rw [heq]
    have hfin := hXp.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    simpa only [Real.eNorm_of_nonneg (Real.rpow_nonneg (hX_nn _) p)] using hfin
  exact memLp_iff.mpr hlt

/-- **Theorem 5.4(ii) (`\label{TEr2}`)**: for $0 < r \le 1$, if there exist exponents $p \ge 2 - r$
and $q \ge 1$ satisfying $p (1 - 1 / q) \ge 1 - r$ such that $\mathbb{E}[\xi_0^p] < \infty$ and
$\mathbb{E}[M_0^q] < \infty$, then
$$(\mathbb{E}[Z(t)] - a t) / t^r \to 0 \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_integral_sub_mul_div_rpow_of_lp (h : HasRegenerativeIncrements Z ξ P)
    {r p q : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hp : 2 - r ≤ p) (hq : 1 ≤ q)
    (hpqr : 1 - r ≤ p * (1 - 1 / q))
    (hξp : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ p) P)
    (hMq : Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ q) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ) ^ r)
      atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  have hξ_r_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 - r)) P :=
    integrable_rpow_le_of_nonneg (h.measurable_ξ 0).coe_nnreal_real
      (fun _ ↦ NNReal.coe_nonneg _) (by linarith) hp hξp
  have hM_int : Integrable (regenCycleSup Z ξ 0) P :=
    integrable_of_integrable_rpow_ge_one (h.measurable_regenCycleSup 0)
      (h.regenCycleSup_nonneg 0) hq hMq
  have hξM_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (1 - r) * regenCycleSup Z ξ 0 ω) P := by
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · have hr_eq : r = 1 := by
        have hle0 : 1 - r ≤ 0 := by simpa using hpqr
        linarith
      subst hr_eq
      simpa only [sub_self, Real.rpow_zero, one_mul] using hM_int
    · let q' : ℝ := q / (q - 1)
      have hq_pos : 0 < q := zero_lt_one.trans hq_gt
      have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt
      have hq'_pos : 0 < q' := div_pos hq_pos hq_sub_pos
      have hconj : q'.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · dsimp only [q']; rw [one_lt_div hq_sub_pos]; linarith
        · dsimp only [q']; field_simp [hq_sub_pos.ne', hq_pos.ne']; ring
      have hq'_mul_le : q' * (1 - r) ≤ p := by
        have h1 : 1 - 1 / q = (q - 1) / q := by field_simp [hq_pos.ne']
        rw [h1, ← mul_div_assoc] at hpqr
        have hpq : (1 - r) * q ≤ p * (q - 1) := (le_div_iff₀ hq_pos).mp hpqr
        dsimp only [q']
        rw [div_mul_eq_mul_div, div_le_iff₀ hq_sub_pos]
        linarith
      have hξ_q'_int : Integrable (fun ω ↦ ((ξ 0 ω : ℝ) ^ (1 - r)) ^ q') P := by
        have heq : (fun ω ↦ ((ξ 0 ω : ℝ) ^ (1 - r)) ^ q') =
            fun ω ↦ (ξ 0 ω : ℝ) ^ (q' * (1 - r)) := by
          ext ω; rw [← Real.rpow_mul (NNReal.coe_nonneg _), mul_comm]
        rw [heq]
        exact integrable_rpow_le_of_nonneg (h.measurable_ξ 0).coe_nnreal_real
          (fun _ ↦ NNReal.coe_nonneg _) (mul_nonneg hq'_pos.le (sub_nonneg.mpr hr1))
          hq'_mul_le hξp
      have hmem1 : MemLp (fun ω ↦ (ξ 0 ω : ℝ) ^ (1 - r)) (ENNReal.ofReal q') P :=
        memLp_of_integrable_rpow_nonneg ((h.measurable_ξ 0).coe_nnreal_real.pow_const (1 - r))
          (fun _ ↦ Real.rpow_nonneg (NNReal.coe_nonneg _) _) hq'_pos hξ_q'_int
      have hmem2 : MemLp (regenCycleSup Z ξ 0) (ENNReal.ofReal q) P :=
        memLp_of_integrable_rpow_nonneg (h.measurable_regenCycleSup 0)
          (h.regenCycleSup_nonneg 0) hq_pos hMq
      have := hconj.ennrealOfReal
      exact hmem1.integrable_mul hmem2
  exact h.tendsto_integral_sub_mul_div_rpow hr0 hr1 hξ_r_int hM_int hξM_int

end MeanAsymptotics

/-! ### 3. Non-degenerate intended-domain witness for Theorems 5.3 and 5.4 -/

section Witness

private def stepJumpCyclePath (x : ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then x else 0, by
    have heq : (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then x else 0) =
        fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then x else 0) ⌊1 * (t : ℝ)⌋₊ := by
      ext t
      by_cases ht : (1 : ℝ≥0) ≤ t
      · have h1 : 1 ≤ ⌊1 * (t : ℝ)⌋₊ := by
          rw [one_mul, Nat.one_le_floor_iff]; exact NNReal.coe_le_coe.mpr ht
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      · have h1 : ¬ 1 ≤ ⌊1 * (t : ℝ)⌋₊ := by
          rw [one_mul, Nat.one_le_floor_iff]; exact_mod_cast ht
        dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    rw [heq]
    exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then x else 0) zero_le_one⟩

private lemma measurable_stepJumpCyclePath : Measurable stepJumpCyclePath := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap stepJumpCyclePath
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun x : ℝ ↦ if (1 : ℝ≥0) ≤ t then x else 0)
  by_cases ht : (1 : ℝ≥0) ≤ t
  · rw [show (fun x : ℝ ↦ if (1 : ℝ≥0) ≤ t then x else 0) = id by ext x; simp [ht]]
    exact measurable_id
  · rw [show (fun x : ℝ ↦ if (1 : ℝ≥0) ≤ t then x else 0) = fun _ ↦ 0 by ext x; simp [ht]]
    exact measurable_const

/-- Non-degenerate intended-domain witness jointly inhabiting all hypotheses and conclusions of
`tendsto_integral_sub_mul_div_self`, `tendsto_integral_sub_mul_div_rpow`, and
`tendsto_integral_sub_mul_div_rpow_of_lp` on a unit-interarrival Bernoulli$(2, 0; 1/2)$ jump
regenerative process with mean interarrival time $1$, nonzero drift $1$, and strictly positive
cycle variance. -/
theorem exists_mean_rates_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      regenMean ξ P = 1 ∧
      regenDrift Z ξ P = 1 ∧
      0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P ∧
      Integrable (regenCycleSup Z ξ 0) P ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ))
        atTop (𝓝 0) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 - r)) P ∧
        Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (1 - r) * regenCycleSup Z ξ 0 ω) P ∧
        Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ) ^ r)
          atTop (𝓝 0)) ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (2 : ℝ)) P ∧
      Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ (2 : ℝ)) P ∧
      Tendsto (fun t : ℝ≥0 ↦
          (∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) / (t : ℝ) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
  let μ₀ : Measure ℝ := bernoulliMeasure (2 : ℝ) 0 ⟨1 / 2, by constructor <;> norm_num⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀ := inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let ξ : ℕ → (ℕ → ℝ) → ℝ≥0 := fun _ _ ↦ 1
  let Z : ℝ≥0 → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, ω k
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by simp [Z]
  have hZ_cad : ∀ ω, IsCadlag (fun t ↦ Z t ω) := fun ω ↦ by
    have heq : (fun t : ℝ≥0 ↦ Z t ω) =
        fun t : ℝ≥0 ↦ (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ω k) ⌊1 * (t : ℝ)⌋₊ := by
      ext t; simp [Z]
    rw [heq]
    exact isCadlag_floor_mul (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ω k) zero_le_one
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k
  have hξ_meas : ∀ n, Measurable (ξ n) := fun _ ↦ measurable_const
  have harr : ∀ n ω, arrival ξ n ω = (n : ℝ≥0) := fun n ω ↦ by simp [arrival_def, ξ]
  have hcycle_eq : ∀ n ω,
      (ξ n ω, regenCyclePath Z ξ hZ_cad n ω) =
        (fun x : ℝ ↦ ((1 : ℝ≥0), stepJumpCyclePath x)) (ω n) := by
    intro n ω
    refine Prod.ext rfl (SkorokhodSpace.ext fun t ↦ ?_)
    simp only [regenCyclePath_apply, stepJumpCyclePath, SkorokhodSpace.coe_mk, ξ, harr]
    have hZn : Z (n : ℝ≥0) ω = ∑ k ∈ Finset.range n, ω k := by simp [Z]
    rw [hZn]
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, min_eq_right ht]
      have hfloor : ⌊(((1 : ℝ≥0) + (n : ℝ≥0) : ℝ≥0) : ℝ)⌋₊ = n + 1 := by
        rw [NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast, add_comm, ← Nat.cast_add_one,
          Nat.floor_natCast]
      dsimp only [Z]
      rw [hfloor, Finset.sum_range_succ, add_sub_cancel_left]
    · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim, min_eq_left (not_le.mp ht).le]
      have hfloor : ⌊((t + (n : ℝ≥0) : ℝ≥0) : ℝ)⌋₊ = n := by
        rw [Nat.floor_eq_iff (NNReal.coe_nonneg _)]
        push_cast
        refine ⟨by linarith [NNReal.coe_nonneg t], ?_⟩
        linarith [show (t : ℝ) < 1 from NNReal.coe_lt_coe.mpr (not_le.mp ht)]
      dsimp only [Z]
      rw [hfloor, sub_self]
  have hpair_meas : Measurable (fun x : ℝ ↦ ((1 : ℝ≥0), stepJumpCyclePath x)) :=
    measurable_const.prodMk measurable_stepJumpCyclePath
  have hregen : HasRegenerativeIncrements Z ξ P :=
    { zero_eq := hZ0
      cadlag := hZ_cad
      measurable_Z := hZ_meas
      measurable_ξ := hξ_meas
      ae_pos_ξ := Eventually.of_forall fun _ ↦ zero_lt_one
      iIndepFun_cycle := by
        have hcomp : (fun n ω ↦ (ξ n ω, regenCyclePath Z ξ hZ_cad n ω)) =
            fun n ω ↦ (fun x : ℝ ↦ ((1 : ℝ≥0), stepJumpCyclePath x)) (ω n) :=
          funext fun n ↦ funext fun ω ↦ hcycle_eq n ω
        rw [hcomp]
        exact (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp _ fun _ ↦ hpair_meas
      identDistrib_cycle := fun n ↦ by
        simp_rw [hcycle_eq]
        exact (μ₀.identDistrib_eval_infinitePi n 0).comp hpair_meas }
  have hmean : regenMean ξ P = 1 := by simp [regenMean_def, ξ]
  have hZξ0 : ∀ ω, Z (ξ 0 ω) ω = ω 0 := fun ω ↦ by simp [Z, ξ]
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P μ₀ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) 0
  have hdrift : regenDrift Z ξ P = 1 := by
    rw [regenDrift_def, hmean, div_one]
    simp_rw [hZξ0]
    have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) μ₀ P := hmp0.hasLaw
    rw [hlaw0.integral_eq, integral_bernoulliMeasure]
    dsimp [μ₀]; norm_num
  have hM0_eq : ∀ ω, regenCycleSup Z ξ 0 ω = |ω 0| := fun ω ↦ by
    rw [regenCycleSup_eq_skorokhodSupIcc Z ξ hZ_cad 0 ω]
    have hpath : regenCyclePath Z ξ hZ_cad 0 ω = stepJumpCyclePath (ω 0) :=
      congrArg Prod.snd (hcycle_eq 0 ω)
    rw [hpath]
    refine le_antisymm (skorokhodSupIcc_le fun s _ ↦ ?_) ?_
    · dsimp only [stepJumpCyclePath, SkorokhodSpace.coe_mk]
      split_ifs <;> simp [abs_nonneg]
    · have h1 := le_skorokhodSupIcc (le_rfl : (1 : ℝ≥0) ≤ 1) (stepJumpCyclePath (ω 0))
      simpa [stepJumpCyclePath, ξ] using h1
  have hξ1 : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := by simp [ξ]
  have hξr : ∀ p : ℝ, Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ p) P := fun p ↦ by simp [ξ]
  have hM1 : Integrable (regenCycleSup Z ξ 0) P := by
    have heq : regenCycleSup Z ξ 0 = fun ω ↦ |ω 0| := funext hM0_eq
    rw [heq]
    exact hmp0.integrable_comp_of_integrable (g := fun x : ℝ ↦ |x|)
      (integrable_bernoulliMeasure _ _ _ _)
  have hMr : ∀ q : ℝ, Integrable (fun ω ↦ (regenCycleSup Z ξ 0 ω) ^ q) P := fun q ↦ by
    simp_rw [hM0_eq]
    exact hmp0.integrable_comp_of_integrable (g := fun x : ℝ ↦ |x| ^ q)
      (integrable_bernoulliMeasure _ _ _ _)
  have hξMr : ∀ r : ℝ,
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ (1 - r) * regenCycleSup Z ξ 0 ω) P := fun r ↦ by
    simpa [ξ] using hM1
  have hvar_pos : 0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] := by
    simp_rw [hZξ0, hdrift, ξ, NNReal.coe_one, mul_one]
    rw [variance_sub_const (measurable_pi_apply 0).aestronglyMeasurable]
    have hlaw0 : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) μ₀ P := hmp0.hasLaw
    have hid_L2 : MemLp id 2 μ₀ :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (integrable_bernoulliMeasure _ _ _ (fun x : ℝ ↦ x ^ 2))
    rw [hlaw0.variance_eq, variance_eq_sub hid_L2]
    have hsq_int : ∫ x : ℝ, (id ^ 2) x ∂μ₀ = 2 := by
      change ∫ x : ℝ, x ^ 2 ∂μ₀ = 2
      rw [integral_bernoulliMeasure]; dsimp [μ₀]; norm_num
    have hmean_one : μ₀[id] = 1 := by
      change ∫ x : ℝ, id x ∂μ₀ = 1
      rw [integral_bernoulliMeasure]; dsimp [μ₀]; norm_num
    rw [hsq_int, hmean_one]
    norm_num
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, Z, ξ, hregen, hmean, hdrift, hvar_pos, hξ1, hM1,
    hregen.tendsto_integral_sub_mul_div_self hξ1 hM1,
    fun r hr0 hr1 ↦ ⟨hξr (2 - r), hξMr r,
      hregen.tendsto_integral_sub_mul_div_rpow hr0 hr1 (hξr (2 - r)) hM1 (hξMr r)⟩,
    hξr 2, hMr 2,
    hregen.tendsto_integral_sub_mul_div_rpow_of_lp (r := 1 / 2) (p := 2) (q := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hξr 2) (hMr 2)⟩

end Witness

end HasRegenerativeIncrements

end Papers.arxiv_2305_13229

end
