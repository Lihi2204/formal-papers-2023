module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import Papers.arxiv_2305_13229.MeanRates
public import TauCeti.Probability.Renewal.Lattice.Basic

import PaperLib.Probability.Renewal.KeyRenewal
import PaperLib.Probability.Renewal.StoppedWalk
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Count
import TauCeti.Probability.Renewal.Equation

/-!
# Second-Order Expectation Asymptotics (`arXiv:2305.13229`, Theorem 5.1)

This module formalizes Theorem 5.1 of Svante Janson, *On a central limit theorem in renewal theory*
(`main.tex`, `arXiv:2305.13229v1`, Section 5 `\label{Smean}`,
lines 1405–1447 and 1751–1824):

Given a càdlàg process $Z$ with regenerative increments (`HasRegenerativeIncrements Z ξ P`)
satisfying $\mathbb{E}[\xi_0^2] < \infty$, $\mathbb{E}[M_0] < \infty$, and
$\mathbb{E}[\xi_0 M_0] < \infty$ (implied in particular when $\xi_0, M_0 \in L^2(P)$), let
$\mu = \mathrm{regenMean}\ \xi\ P$ and $a = \mathrm{regenDrift}\ Z\ \xi\ P$. Then:

1. **Non-arithmetic case (`\label{te2}`, `tendsto_integral_sub_mul_of_not_isLattice`)**:
   when the law of $\xi_0$ is non-lattice,
   $$\mathbb{E}[Z(t)] - a t \to a \frac{\mathbb{E}[\xi_0^2]}{2\mu}
     + \frac{1}{\mu} \mathbb{E}\!\left[\int_0^{\xi_0} Z(s)\,ds - \xi_0 Z(\xi_0)\right]
     \qquad \text{as } t \to \infty.$$
2. **Arithmetic case (`\label{ted}`, `tendsto_integral_sub_mul_nat_mul_of_isLatticeSpan`)**:
   when the law of $\xi_0$ is lattice with greatest span $d > 0$, along $t = n d$ ($n \to \infty$),
   $$\mathbb{E}[Z(n d)] - a (n d) \to a \frac{\mathbb{E}[\xi_0^2]}{2\mu}
     + \frac{a d}{2} + \frac{1}{\mu} \mathbb{E}\!\left[d \sum_{k=1}^{\lfloor \xi_0 / d \rfloor - 1}
       Z(k d) - \xi_0 Z(\xi_0)\right]$$
   and equivalently
   $$\mathbb{E}[Z(n d)] - a (n d) \to a \frac{\mathbb{E}[\xi_0^2]}{2\mu}
     - \frac{a d}{2} + \frac{1}{\mu} \mathbb{E}\!\left[d \sum_{k=1}^{\lfloor \xi_0 / d \rfloor}
       Z(k d) - \xi_0 Z(\xi_0)\right].$$
3. **Uniform $O(1)$ bound (`\label{teO}`, `isBigO_integral_sub_mul`)**:
   $\mathbb{E}[Z(t)] - a t = O(1)$ as $t \to \infty$ in both the non-lattice and lattice regimes.
4. **Parenthetical $L^2$ criterion (`integrable_mul_regenCycleSup_of_memLp_two`)**:
   $\xi_0, M_0 \in L^2(P)$ imply $\mathbb{E}[M_0] < \infty$ and $\mathbb{E}[\xi_0 M_0] < \infty$.
5. **Non-degenerate intended-domain witnesses**:
   `exists_not_isLattice_second_order_witness` (unit-rate exponential Poisson counting process)
   and `exists_isLatticeSpan_second_order_witness` (unit-interarrival Bernoulli(2, 0; 1/2) jump
   process with greatest span $d = 1$) jointly satisfy all hypotheses and conclusions of the
   non-lattice, lattice, and $O(1)$ theorems with $\mu = 1$, $a = 1$, and cycle variance $1 > 0$.

## Main declarations

* **Theorem 5.1(i) (`\label{te2}`)**:
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_of_not_isLattice`.
* **Theorem 5.1(ii) (`\label{ted}`)**:
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_nat_mul_of_isLatticeSpan`.
* **Theorem 5.1 $O(1)$ bound (`\label{teO}`)**:
  `HasRegenerativeIncrements.isBigO_integral_sub_mul`.
* **Parenthetical $L^2$ criterion**:
  `HasRegenerativeIncrements.integrable_mul_regenCycleSup_of_memLp_two`.
* **Non-degenerate witnesses**:
  `HasRegenerativeIncrements.exists_not_isLattice_second_order_witness`,
  `HasRegenerativeIncrements.exists_isLatticeSpan_second_order_witness`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Theorem `\label{TE2}`, equation `\label{teO}`, `\label{te2}`, `\label{ted}`, and proof
  (`\label{mb1}`–`\label{mb4d}`, lines 1405–1447, 1751–1824):
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_of_not_isLattice`,
  `HasRegenerativeIncrements.tendsto_integral_sub_mul_nat_mul_of_isLatticeSpan`,
  `HasRegenerativeIncrements.isBigO_integral_sub_mul`,
  `HasRegenerativeIncrements.integrable_mul_regenCycleSup_of_memLp_two`,
  `HasRegenerativeIncrements.exists_not_isLattice_second_order_witness`,
  `HasRegenerativeIncrements.exists_isLatticeSpan_second_order_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace HasRegenerativeIncrements

section SecondOrderMean

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}

/-! ### 1. Moment helpers and parenthetical $L^2$ criterion -/

private lemma integrable_coe_of_integrable_sq (h : HasRegenerativeIncrements Z ξ P)
    (hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P) :
    Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := by
  have := h.isProbabilityMeasure
  refine ((integrable_const (1 : ℝ)).add hξ2).mono'
    (h.measurable_ξ 0).coe_nnreal_real.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hx : 0 ≤ (ξ 0 ω : ℝ) := NNReal.coe_nonneg _
  rw [Real.norm_of_nonneg hx]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg ((ξ 0 ω : ℝ) - 1)]

private lemma inv_lintegral_map_eq_inv_regenMean (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P) :
    ((∫⁻ u, (u : ℝ≥0∞) ∂(P.map (ξ 0)))⁻¹).toReal = (regenMean ξ P)⁻¹ := by
  have hmean_nn : 0 ≤ regenMean ξ P := by
    rw [regenMean_def]; exact integral_nonneg fun _ ↦ NNReal.coe_nonneg _
  have hlint_eq : (∫⁻ u, (u : ℝ≥0∞) ∂(P.map (ξ 0))) = ENNReal.ofReal (regenMean ξ P) := by
    rw [lintegral_map measurable_coe_nnreal_ennreal (h.measurable_ξ 0), regenMean_def,
      ofReal_integral_eq_lintegral_ofReal hξ_int
        (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    simp_rw [ENNReal.ofReal_coe_nnreal]
  rw [hlint_eq, ENNReal.toReal_inv, ENNReal.toReal_ofReal hmean_nn]

/-- Parenthetical $L^2$ criterion in Theorem 5.1: if $\xi_0$ and $M_0$ lie in $L^2(P)$, then
$\mathbb{E}[M_0] < \infty$ and $\mathbb{E}[\xi_0 M_0] < \infty$. -/
theorem integrable_mul_regenCycleSup_of_memLp_two (h : HasRegenerativeIncrements Z ξ P)
    (hξ2 : MemLp (fun ω ↦ (ξ 0 ω : ℝ)) 2 P)
    (hM2 : MemLp (regenCycleSup Z ξ 0) 2 P) :
    Integrable (regenCycleSup Z ξ 0) P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P := by
  have := h.isProbabilityMeasure
  exact ⟨hM2.integrable one_le_two, hξ2.integrable_mul hM2⟩

/-! ### 2. Residual forcing function, envelope integrability, and càdlàg property -/

private def cycleSupTail (ξ : ℕ → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (s : ℝ≥0) : ℝ :=
  ∫ ω, {ω' | s < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω ∂P

private lemma cycleSupTail_nonneg (h : HasRegenerativeIncrements Z ξ P) (s : ℝ≥0) :
    0 ≤ cycleSupTail ξ Z P s :=
  integral_nonneg fun ω ↦ by
    by_cases hlt : s < ξ 0 ω <;> simp [hlt, h.regenCycleSup_nonneg 0 ω]

private lemma cycleSupTail_antitone (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) :
    Antitone (cycleSupTail ξ Z P) := by
  intro s₁ s₂ hle
  have hint : ∀ s : ℝ≥0, Integrable ({ω' | s < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0)) P :=
    fun s ↦ hM.indicator (measurableSet_lt measurable_const (h.measurable_ξ 0))
  refine integral_mono (hint s₂) (hint s₁) fun ω ↦ ?_
  by_cases h2 : s₂ < ξ 0 ω
  · have h1 : s₁ < ξ 0 ω := lt_of_le_of_lt hle h2
    rw [indicator_of_mem h2, indicator_of_mem h1]
  · rw [indicator_of_notMem h2]
    by_cases h1 : s₁ < ξ 0 ω
    · rw [indicator_of_mem h1]; exact h.regenCycleSup_nonneg 0 ω
    · rw [indicator_of_notMem h1]

private lemma integrableOn_cycleSupTail (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P) :
    IntegrableOn (fun x : ℝ ↦ cycleSupTail ξ Z P x.toNNReal) (Ioi 0) := by
  have := h.isProbabilityMeasure
  have hmeas : Measurable (fun x : ℝ ↦ cycleSupTail ξ Z P x.toNNReal) :=
    (cycleSupTail_antitone h hM).measurable.comp measurable_real_toNNReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let G : ℝ × Ω → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ({ω' | p.1.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) p.2)
  have hG_meas : Measurable G :=
    ENNReal.measurable_ofReal.comp
      (Measurable.indicator ((h.measurable_regenCycleSup 0).comp measurable_snd)
        (measurableSet_lt (measurable_real_toNNReal.comp measurable_fst)
          ((h.measurable_ξ 0).comp measurable_snd)))
  have hslice_x : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖cycleSupTail ξ Z P x.toNNReal‖ₑ = ∫⁻ ω, G (x, ω) ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hint_ω : Integrable ({ω' | x.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0)) P :=
      hM.indicator (measurableSet_lt measurable_const (h.measurable_ξ 0))
    have hnn_ω : ∀ ω, 0 ≤ {ω' | x.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω :=
      fun ω ↦ by by_cases hlt : x.toNNReal < ξ 0 ω <;> simp [hlt, h.regenCycleSup_nonneg 0 ω]
    rw [Real.eNorm_of_nonneg (cycleSupTail_nonneg h _)]
    exact ofReal_integral_eq_lintegral_ofReal hint_ω (Eventually.of_forall hnn_ω)
  have hslice_ω (ω : Ω) : (∫⁻ x in Ioi (0 : ℝ), G (x, ω)) =
      ENNReal.ofReal ((ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) := by
    have hpt : EqOn (fun x : ℝ ↦ G (x, ω))
        (fun x : ℝ ↦ ENNReal.ofReal (regenCycleSup Z ξ 0 ω) *
          (Iio (ξ 0 ω : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) x) (Ioi 0) := by
      intro x (hx : 0 < x)
      have hiff : x.toNNReal < ξ 0 ω ↔ x < (ξ 0 ω : ℝ) := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.le]
      dsimp only [G]
      by_cases hlt : x < (ξ 0 ω : ℝ)
      · rw [indicator_of_mem (hiff.mpr hlt), indicator_of_mem (mem_Iio.mpr hlt), mul_one]
      · rw [indicator_of_notMem (mt hiff.mp hlt), indicator_of_notMem (mem_Iio.not.mpr hlt),
          ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul,
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), mul_comm]
  calc (∫⁻ x in Ioi (0 : ℝ), ‖cycleSupTail ξ Z P x.toNNReal‖ₑ)
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ ω, G (x, ω) ∂P := lintegral_congr_ae hslice_x
    _ = ∫⁻ ω, ENNReal.ofReal ((ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) ∂P := by
        rw [lintegral_lintegral_swap hG_meas.aemeasurable]
        exact lintegral_congr hslice_ω
    _ < ∞ := by
        have hnn : ∀ ω, 0 ≤ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := fun ω ↦
          mul_nonneg (NNReal.coe_nonneg _) (h.regenCycleSup_nonneg 0 ω)
        simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (hnn _)] using hξM.hasFiniteIntegral

private def cycleResidual (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (P : Measure Ω)
    (s : ℝ≥0) : ℝ :=
  ∫ ω, {ω' | s < ξ 0 ω'}.indicator (fun ω' ↦ Z s ω' - Z (ξ 0 ω') ω') ω ∂P

private lemma abs_sub_first_le_two_mul_sup (h : HasRegenerativeIncrements Z ξ P)
    {s : ℝ≥0} {ω : Ω} (hs : s < ξ 0 ω) :
    |Z s ω - Z (ξ 0 ω) ω| ≤ 2 * regenCycleSup Z ξ 0 ω := by
  have h1 : |Z s ω| ≤ regenCycleSup Z ξ 0 ω := by
    have hb := h.abs_sub_le_regenCycleSup (n := 0) (t := s) (ω := ω)
      (by simp) (by simpa [arrival_succ] using hs.le)
    simpa [h.zero_eq ω] using hb
  have h2 : |Z (ξ 0 ω) ω| ≤ regenCycleSup Z ξ 0 ω := by
    have hb := h.abs_sub_le_regenCycleSup (n := 0) (t := ξ 0 ω) (ω := ω)
      (by simp) (by simp [arrival_succ])
    simpa [h.zero_eq ω] using hb
  linarith [abs_sub (Z s ω) (Z (ξ 0 ω) ω)]

private lemma abs_cycleResidual_le (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) (s : ℝ≥0) :
    |cycleResidual Z ξ P s| ≤ 2 * cycleSupTail ξ Z P s := by
  have hint_res : Integrable
      ({ω' | s < ξ 0 ω'}.indicator (fun ω' ↦ Z s ω' - Z (ξ 0 ω') ω')) P := by
    refine (hM.const_mul 2).mono'
      (((h.measurable_Z s).sub (measurable_eval_of_isRightContinuous h.measurable_Z
        (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0))).indicator
        (measurableSet_lt measurable_const (h.measurable_ξ 0))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hlt : s < ξ 0 ω
    · rw [indicator_of_mem hlt]; exact h.abs_sub_first_le_two_mul_sup hlt
    · rw [indicator_of_notMem hlt, abs_zero]
      exact mul_nonneg zero_le_two (h.regenCycleSup_nonneg 0 ω)
  have hint_dom : Integrable
      (fun ω ↦ 2 * {ω' | s < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω) P :=
    (hM.indicator (measurableSet_lt measurable_const (h.measurable_ξ 0))).const_mul 2
  dsimp only [cycleResidual, cycleSupTail]
  rw [← integral_const_mul]
  calc |∫ ω, {ω' | s < ξ 0 ω'}.indicator (fun ω' ↦ Z s ω' - Z (ξ 0 ω') ω') ω ∂P|
      ≤ ∫ ω, |{ω' | s < ξ 0 ω'}.indicator (fun ω' ↦ Z s ω' - Z (ξ 0 ω') ω') ω| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, 2 * {ω' | s < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω ∂P := by
        refine integral_mono hint_res.norm hint_dom fun ω ↦ ?_
        by_cases hlt : s < ξ 0 ω
        · rw [indicator_of_mem hlt, indicator_of_mem hlt]
          exact h.abs_sub_first_le_two_mul_sup hlt
        · simp [hlt]

private lemma isCadlag_cycleResidual (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) :
    IsCadlag (cycleResidual Z ξ P) := by
  have hmeas_elem (s : ℝ≥0) : AEStronglyMeasurable
      ({ω' | s < ξ 0 ω'}.indicator (fun ω' ↦ Z s ω' - Z (ξ 0 ω') ω')) P :=
    (((h.measurable_Z s).sub (measurable_eval_of_isRightContinuous h.measurable_Z
      (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0))).indicator
      (measurableSet_lt measurable_const (h.measurable_ξ 0))).aestronglyMeasurable
  have hbound (s : ℝ≥0) (ω : Ω) :
      ‖{ω' | s < ξ 0 ω'}.indicator (fun ω' ↦ Z s ω' - Z (ξ 0 ω') ω') ω‖ ≤
        2 * regenCycleSup Z ξ 0 ω := by
    rw [Real.norm_eq_abs]
    by_cases hlt : s < ξ 0 ω
    · rw [indicator_of_mem hlt]; exact h.abs_sub_first_le_two_mul_sup hlt
    · rw [indicator_of_notMem hlt, abs_zero]
      exact mul_nonneg zero_le_two (h.regenCycleSup_nonneg 0 ω)
  refine ⟨fun s₀ ↦ ?_, fun s₀ ↦ ?_⟩
  · rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
    intro u hu
    obtain ⟨hu_lim, hu_mem⟩ := tendsto_nhdsWithin_iff.mp hu
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * regenCycleSup Z ξ 0 ω)
      (fun n ↦ hmeas_elem (u n)) (hM.const_mul 2)
      (fun n ↦ Eventually.of_forall (hbound (u n))) (Eventually.of_forall fun ω ↦ ?_)
    by_cases hlt : s₀ < ξ 0 ω
    · have hev_lt : ∀ᶠ n in atTop, u n < ξ 0 ω := hu_lim.eventually (Iio_mem_nhds hlt)
      have hZ_lim : Tendsto (fun n ↦ Z (u n) ω) atTop (𝓝 (Z s₀ ω)) :=
        ((h.cadlag ω).isRightContinuous s₀).tendsto.comp hu
      have hev_eq : (fun n ↦ {ω' | u n < ξ 0 ω'}.indicator
          (fun ω' ↦ Z (u n) ω' - Z (ξ 0 ω') ω') ω) =ᶠ[atTop]
          fun n ↦ Z (u n) ω - Z (ξ 0 ω) ω :=
        hev_lt.mono fun n hn ↦ indicator_of_mem hn _
      rw [indicator_of_mem hlt]
      exact (hZ_lim.sub_const (Z (ξ 0 ω) ω)).congr' hev_eq.symm
    · have hle : ξ 0 ω ≤ s₀ := not_lt.mp hlt
      have hev0 : (fun n ↦ {ω' | u n < ξ 0 ω'}.indicator
          (fun ω' ↦ Z (u n) ω' - Z (ξ 0 ω') ω') ω) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
        hu_mem.mono fun n (hn : s₀ < u n) ↦
          indicator_of_notMem (not_lt.mpr (hle.trans hn.le)) _
      rw [indicator_of_notMem hlt]
      exact tendsto_const_nhds.congr' hev0.symm
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s₀) with rfl | hs₀_pos
    · refine ⟨cycleResidual Z ξ P 0, ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot
    · let limFn : Ω → ℝ := fun ω ↦
        if s₀ ≤ ξ 0 ω then Function.leftLim (fun t ↦ Z t ω) s₀ - Z (ξ 0 ω) ω else 0
      refine ⟨∫ ω, limFn ω ∂P, tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_⟩
      obtain ⟨hu_lim, hu_mem⟩ := tendsto_nhdsWithin_iff.mp hu
      have hpt_lim : ∀ ω, Tendsto
          (fun n ↦ {ω' | u n < ξ 0 ω'}.indicator (fun ω' ↦ Z (u n) ω' - Z (ξ 0 ω') ω') ω)
          atTop (𝓝 (limFn ω)) := by
        intro ω
        dsimp only [limFn]
        split_ifs with hle
        · have hZ_lim : Tendsto (fun n ↦ Z (u n) ω) atTop
              (𝓝 (Function.leftLim (fun t ↦ Z t ω) s₀)) :=
            ((h.cadlag ω).tendsto_nhdsLT_leftLim s₀).comp hu
          have hev_eq : (fun n ↦ {ω' | u n < ξ 0 ω'}.indicator
              (fun ω' ↦ Z (u n) ω' - Z (ξ 0 ω') ω') ω) =ᶠ[atTop]
              fun n ↦ Z (u n) ω - Z (ξ 0 ω) ω :=
            hu_mem.mono fun n (hn : u n < s₀) ↦ indicator_of_mem (hn.trans_le hle) _
          exact (hZ_lim.sub_const _).congr' hev_eq.symm
        · have hlt : ξ 0 ω < s₀ := not_le.mp hle
          have hev_gt : ∀ᶠ n in atTop, ξ 0 ω < u n := hu_lim.eventually (Ioi_mem_nhds hlt)
          have hev0 : (fun n ↦ {ω' | u n < ξ 0 ω'}.indicator
              (fun ω' ↦ Z (u n) ω' - Z (ξ 0 ω') ω') ω) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
            hev_gt.mono fun n hn ↦ indicator_of_notMem (not_lt.mpr hn.le) _
          exact tendsto_const_nhds.congr' hev0.symm
      exact tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * regenCycleSup Z ξ 0 ω)
        (fun n ↦ hmeas_elem (u n)) (hM.const_mul 2)
        (fun n ↦ Eventually.of_forall (hbound (u n))) (Eventually.of_forall hpt_lim)

/-! ### 3. Renewal convolution representation when drift is zero -/

private lemma integral_eq_renewalConv_of_integral_first_eq_zero
    (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (ha0 : ∫ ω, Z (ξ 0 ω) ω ∂P = 0) (t : ℝ≥0) :
    ∫ ω, Z t ω ∂P =
      renewalConv (cycleResidual Z ξ P) (P.map (ξ 0)).renewalMeasure t := by
  let f : ℝ≥0 → ℝ≥0 → SkorokhodSpace ℝ → ℝ := fun s u w ↦ w s - w u
  let B : ℝ≥0 → SkorokhodSpace ℝ → ℝ := fun u w ↦ 2 * skorokhodSupIcc u w
  have hf_meas : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace ℝ ↦ f p.1 p.2.1 p.2.2) :=
    (measurable_skorokhod_eval_prod.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
      (measurable_skorokhod_eval_prod.comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))
  have hB_meas : Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ B p.1 p.2) :=
    measurable_const.mul measurable_skorokhodSupIcc
  have hle : ∀ s u w, s < u → |f s u w| ≤ B u w := fun s u w hsu ↦ by
    dsimp only [f, B]
    have h1 : |w s| ≤ skorokhodSupIcc u w := le_skorokhodSupIcc hsu.le w
    have h2 : |w u| ≤ skorokhodSupIcc u w := le_skorokhodSupIcc (le_rfl : u ≤ u) w
    linarith [abs_sub (w s) (w u)]
  have hB_int : Integrable (fun ω ↦ B (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω)) P := by
    have heq : (fun ω ↦ B (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω)) =
        fun ω ↦ 2 * regenCycleSup Z ξ 0 ω := by
      ext ω; dsimp only [B]; rw [regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag 0 ω]
    rw [heq]; exact hM.const_mul 2
  have hconv := (integrable_and_integral_renewalCountNat_eq_renewalConv h.measurable_ξ
    h.measurable_regenCyclePath h.iIndepFun_cycle h.identDistrib_cycle
    h.measure_ξ_zero_lt_one hf_meas hB_meas hle hB_int t).2
  have hlhs_ae : (fun ω ↦ Z t ω - Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) =ᵐ[P]
      fun ω ↦ f (t - arrival ξ (renewalCountNat ξ t ω) ω) (ξ (renewalCountNat ξ t ω) ω)
        (regenCyclePath Z ξ h.cadlag (renewalCountNat ξ t ω) ω) := by
    filter_upwards [h.ae_tendsto_arrival_atTop] with ω hω
    let N := renewalCountNat ξ t ω
    have hle1 : arrival ξ N ω ≤ t := arrival_renewalCountNat_le hω t
    have hlt2 : t < arrival ξ (N + 1) ω := lt_arrival_renewalCountNat_succ hω t
    have hsub_lt : t - arrival ξ N ω < ξ N ω := by
      rw [tsub_lt_iff_left hle1]; simpa [arrival_succ] using hlt2
    dsimp only [f]
    rw [regenCyclePath_apply, regenCyclePath_apply, min_eq_left hsub_lt.le,
      tsub_add_cancel_of_le hle1, min_self, arrival_succ, add_comm (arrival ξ N ω) (ξ N ω)]
    ring
  have hrhs_eq : (fun s ↦ ∫ ω, {ω' | s < ξ 0 ω'}.indicator
      (fun ω' ↦ f s (ξ 0 ω') (regenCyclePath Z ξ h.cadlag 0 ω')) ω ∂P) = cycleResidual Z ξ P := by
    ext s; dsimp only [cycleResidual, f]; congr 1; ext ω
    by_cases hlt : s < ξ 0 ω
    · rw [indicator_of_mem hlt, indicator_of_mem hlt]
      simp [regenCyclePath_apply, min_eq_left hlt.le, h.zero_eq ω]
    · rw [indicator_of_notMem hlt, indicator_of_notMem hlt]
  have hsum_eq : (fun ω ↦ Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) =
      fun ω ↦ ∑ k ∈ Finset.range (renewalCountNat ξ t ω + 1), regenCycleInc Z ξ k ω :=
    funext fun ω ↦ by
      rw [← regenCycleSum_def]
      exact (regenCycleSum_eq ξ (renewalCountNat ξ t ω + 1) (h.zero_eq ω)).symm
  have hinc0_int : Integrable (regenCycleInc Z ξ 0) P :=
    hM.mono' (h.measurable_regenCycleInc 0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact h.abs_inc_le_regenCycleSup 0 ω)
  have hwald : ∫ ω, Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω ∂P = 0 := by
    rw [hsum_eq, integral_sum_range_renewalCountNat_succ h.measurable_ξ h.measurable_regenCycleInc
      h.iIndepFun_pair_inc h.identDistrib_pair_inc h.measure_ξ_zero_lt_one hinc0_int t]
    have h0 : ∫ ω, regenCycleInc Z ξ 0 ω ∂P = 0 := by
      have heq0 : regenCycleInc Z ξ 0 = fun ω ↦ Z (ξ 0 ω) ω :=
        funext fun ω ↦ regenCycleInc_zero ξ (h.zero_eq ω)
      rw [heq0]; exact ha0
    rw [h0, mul_zero]
  have hsum_int : Integrable (fun ω ↦ Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω) P := by
    rw [hsum_eq]
    exact integrable_sum_range_renewalCountNat_succ h.measurable_ξ h.measurable_regenCycleInc
      h.iIndepFun_pair_inc h.identDistrib_pair_inc h.measure_ξ_zero_lt_one hinc0_int t
  rw [hrhs_eq, ← integral_congr_ae hlhs_ae,
    integral_sub (h.integrable_eval hM t) hsum_int, hwald, sub_zero] at hconv
  exact hconv

/-! ### 4. Fubini evaluation of the limiting integral and lattice series -/

private lemma setIntegral_cycleResidual_eq (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P) :
    (∫ s in Ioi (0 : ℝ), cycleResidual Z ξ P s.toNNReal) =
      ∫ ω, (skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P := by
  have := h.isProbabilityMeasure
  let F : ℝ × Ω → ℝ := fun p ↦
    {ω' | p.1.toNNReal < ξ 0 ω'}.indicator (fun ω' ↦ Z p.1.toNNReal ω' - Z (ξ 0 ω') ω') p.2
  have hF_meas : Measurable F := by
    have hm1 : Measurable (fun p : ℝ × Ω ↦ Z p.1.toNNReal p.2) :=
      measurable_eval_of_isRightContinuous (fun t ↦ (h.measurable_Z t).comp measurable_snd)
        (fun p ↦ (h.cadlag p.2).isRightContinuous) (measurable_real_toNNReal.comp measurable_fst)
    have hm2 : Measurable (fun p : ℝ × Ω ↦ Z (ξ 0 p.2) p.2) :=
      (measurable_eval_of_isRightContinuous h.measurable_Z
        (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0)).comp measurable_snd
    exact Measurable.indicator (hm1.sub hm2)
      (measurableSet_lt (measurable_real_toNNReal.comp measurable_fst)
        ((h.measurable_ξ 0).comp measurable_snd))
  have hdom_int : Integrable
      (fun p : ℝ × Ω ↦ 2 * {ω' | p.1.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have hmeas_d : Measurable
        (fun p : ℝ × Ω ↦ 2 * {ω' | p.1.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) p.2) :=
      measurable_const.mul
        (Measurable.indicator ((h.measurable_regenCycleSup 0).comp measurable_snd)
          (measurableSet_lt (measurable_real_toNNReal.comp measurable_fst)
            ((h.measurable_ξ 0).comp measurable_snd)))
    refine ⟨hmeas_d.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas_d.eNorm.aemeasurable]
    have hfin := ((integrableOn_cycleSupTail h hM hξM).const_mul 2).hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt ?_ hfin
    refine setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ?_
    have hint_ω : Integrable ({ω' | x.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0)) P :=
      hM.indicator (measurableSet_lt measurable_const (h.measurable_ξ 0))
    have hnn_ω : ∀ ω, 0 ≤ 2 * {ω' | x.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω :=
      fun ω ↦ mul_nonneg zero_le_two (by
        by_cases hlt : x.toNNReal < ξ 0 ω <;> simp [hlt, h.regenCycleSup_nonneg 0 ω])
    have heq_x : (∫⁻ ω, ‖2 * {ω' | x.toNNReal < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω‖ₑ ∂P) =
        ‖2 * cycleSupTail ξ Z P x.toNNReal‖ₑ := by
      simp_rw [Real.eNorm_of_nonneg (hnn_ω _)]
      rw [Real.eNorm_of_nonneg (mul_nonneg zero_le_two (cycleSupTail_nonneg h _)),
        ← ofReal_integral_eq_lintegral_ofReal (hint_ω.const_mul 2) (Eventually.of_forall hnn_ω)]
      dsimp only [cycleSupTail]; rw [integral_const_mul]
    rw [heq_x]
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    refine hdom_int.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [F]
    by_cases hlt : p.1.toNNReal < ξ 0 p.2
    · rw [indicator_of_mem hlt, indicator_of_mem hlt]
      exact h.abs_sub_first_le_two_mul_sup hlt
    · simp [hlt]
  rw [show (∫ s in Ioi (0 : ℝ), cycleResidual Z ξ P s.toNNReal) =
      ∫ s in Ioi (0 : ℝ), ∫ ω, F (s, ω) ∂P from rfl,
    integral_integral_swap hF_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hpt : EqOn (fun s : ℝ ↦ F (s, ω))
      ((Ioo (0 : ℝ) (ξ 0 ω : ℝ)).indicator (fun s : ℝ ↦ Z s.toNNReal ω - Z (ξ 0 ω) ω)) (Ioi 0) := by
    intro s (hs : 0 < s)
    have hiff : s.toNNReal < ξ 0 ω ↔ s < (ξ 0 ω : ℝ) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.le]
    dsimp only [F]
    by_cases hlt : s < (ξ 0 ω : ℝ)
    · rw [indicator_of_mem (hiff.mpr hlt),
        indicator_of_mem (s := Ioo (0 : ℝ) (ξ 0 ω : ℝ)) ⟨hs, hlt⟩]
    · rw [indicator_of_notMem (mt hiff.mp hlt),
        indicator_of_notMem (s := Ioo (0 : ℝ) (ξ 0 ω : ℝ)) (fun hmem ↦ hlt hmem.2)]
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Ioo_inter_Ioi, max_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg (ξ 0 ω)),
    skorokhodIntegralIcc_def]
  have hint_iv1 : IntervalIntegrable (fun s : ℝ ↦ Z s.toNNReal ω) volume 0 (ξ 0 ω : ℝ) := by
    have hbdd : ∀ s ∈ Ioc (0 : ℝ) (ξ 0 ω : ℝ), ‖Z s.toNNReal ω‖ ≤ regenCycleSup Z ξ 0 ω := by
      intro s hs; rw [Real.norm_eq_abs]
      have hle : s.toNNReal ≤ ξ 0 ω := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
        exact hs.2
      have hb := h.abs_sub_le_regenCycleSup (n := 0) (t := s.toNNReal) (ω := ω)
        (by simp) (by simpa [arrival_succ] using hle)
      simpa [h.zero_eq ω] using hb
    have hmeas_s : Measurable (fun s : ℝ ↦ Z s.toNNReal ω) :=
      measurable_eval_of_isRightContinuous (fun _ ↦ measurable_const)
        (fun _ ↦ (h.cadlag ω).isRightContinuous) measurable_real_toNNReal
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg _)]
    exact Measure.integrableOn_of_bounded (by simp) hmeas_s.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc hbdd)
  rw [intervalIntegral.integral_sub hint_iv1 intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hs
  have hle : s.toNNReal ≤ ξ 0 ω := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]
    exact hs.2
  simp [regenCyclePath_apply, min_eq_left hle, h.zero_eq ω]

private lemma tsum_cycleResidual_nat_mul_eq (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P)
    {d : ℝ≥0} (hspan : (P.map (ξ 0)).IsLatticeSpan d) :
    (d : ℝ) * (∑' k : ℕ, cycleResidual Z ξ P ((k : ℝ≥0) * d)) =
      ∫ ω, ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P := by
  have := h.isProbabilityMeasure
  let f : ℕ → Ω → ℝ := fun k ω ↦
    {ω' | (k : ℝ≥0) * d < ξ 0 ω'}.indicator
      (fun ω' ↦ Z ((k : ℝ≥0) * d) ω' - Z (ξ 0 ω') ω') ω
  have hf_int (k : ℕ) : Integrable (f k) P := by
    refine (hM.const_mul 2).mono'
      (((h.measurable_Z _).sub (measurable_eval_of_isRightContinuous h.measurable_Z
        (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0))).indicator
        (measurableSet_lt measurable_const (h.measurable_ξ 0))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [f]
    by_cases hlt : (k : ℝ≥0) * d < ξ 0 ω
    · rw [indicator_of_mem hlt]; exact h.abs_sub_first_le_two_mul_sup hlt
    · rw [indicator_of_notMem hlt, abs_zero]
      exact mul_nonneg zero_le_two (h.regenCycleSup_nonneg 0 ω)
  have hsum_norm : (∑' k : ℕ, ∫⁻ ω, ‖f k ω‖ₑ ∂P) ≠ ∞ := by
    have hsum_tail := summable_nat_mul_of_antitone_integrableOn (cycleSupTail_antitone h hM)
      (cycleSupTail_nonneg h) (integrableOn_cycleSupTail h hM hξM) hspan.pos
    have hle_k (k : ℕ) :
        (∫⁻ ω, ‖f k ω‖ₑ ∂P) ≤ ENNReal.ofReal (2 * cycleSupTail ξ Z P ((k : ℝ≥0) * d)) := by
      have hint_dom : Integrable
          (fun ω ↦ 2 * {ω' | (k : ℝ≥0) * d < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω) P :=
        (hM.indicator (measurableSet_lt measurable_const (h.measurable_ξ 0))).const_mul 2
      have hnn_dom : ∀ ω, 0 ≤ 2 * {ω' | (k : ℝ≥0) * d < ξ 0 ω'}.indicator (regenCycleSup Z ξ 0) ω :=
        fun ω ↦ mul_nonneg zero_le_two (by
          by_cases hlt : (k : ℝ≥0) * d < ξ 0 ω <;> simp [hlt, h.regenCycleSup_nonneg 0 ω])
      have hdom_eq : (∫⁻ ω, ENNReal.ofReal (2 * {ω' | (k : ℝ≥0) * d < ξ 0 ω'}.indicator
          (regenCycleSup Z ξ 0) ω) ∂P) =
          ENNReal.ofReal (2 * cycleSupTail ξ Z P ((k : ℝ≥0) * d)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (Eventually.of_forall hnn_dom)]
        dsimp only [cycleSupTail]; rw [integral_const_mul]
      rw [← hdom_eq]
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [f]
      by_cases hlt : (k : ℝ≥0) * d < ξ 0 ω
      · rw [indicator_of_mem hlt, indicator_of_mem hlt]; exact h.abs_sub_first_le_two_mul_sup hlt
      · simp [hlt]
    have htsum_fin : (∑' k : ℕ, ENNReal.ofReal (2 * cycleSupTail ξ Z P ((k : ℝ≥0) * d))) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg zero_le_two (cycleSupTail_nonneg h _))
        (hsum_tail.mul_left 2)]
      exact ENNReal.ofReal_lt_top
    exact ((tsum_le_tsum hle_k).trans_lt htsum_fin).ne
  have hae_mem : ∀ᵐ ω ∂P, ξ 0 ω ∈ range fun m : ℕ ↦ (m : ℝ≥0) * d :=
    (ae_map_iff (h.measurable_ξ 0).aemeasurable
      (Set.Countable.measurableSet (countable_range _))).mp hspan.ae_mem_range
  rw [show (∑' k : ℕ, cycleResidual Z ξ P ((k : ℝ≥0) * d)) = ∑' k : ℕ, ∫ ω, f k ω ∂P from rfl,
    ← integral_tsum (fun k ↦ (hf_int k).aestronglyMeasurable) hsum_norm, ← integral_const_mul]
  refine integral_congr_ae (hae_mem.mono fun ω ⟨m, hm⟩ ↦ ?_)
  dsimp only
  have hm_eq : ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊ = m := by
    rw [← hm, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr hspan.pos.ne'), Nat.floor_natCast]
  rw [hm_eq]
  have hts : (∑' k : ℕ, f k ω) = ∑ k ∈ Finset.range m, (Z ((k : ℝ≥0) * d) ω - Z (ξ 0 ω) ω) := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : (k : ℝ≥0) * d < ξ 0 ω := by
        rw [← hm]
        exact (mul_lt_mul_iff_left₀ hspan.pos).2 (by exact_mod_cast Finset.mem_range.mp hk)
      dsimp only [f]; exact indicator_of_mem hlt _
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hle : ξ 0 ω ≤ (k : ℝ≥0) * d := by
        rw [← hm]; exact (mul_le_mul_iff_left₀ hspan.pos).2 (by exact_mod_cast hk)
      dsimp only [f]; exact indicator_of_notMem (not_lt.mpr hle) _
  rw [hts, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_sub, ← mul_assoc, mul_comm (d : ℝ) (m : ℝ)]
  have hmd : (m : ℝ) * (d : ℝ) = (ξ 0 ω : ℝ) := by
    rw [← hm, NNReal.coe_mul, NNReal.coe_natCast]
  rw [hmd]
  congr 2
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · rw [Finset.sum_range_eq_add_Ico _ hm_pos]
    simp [h.zero_eq ω]

/-! ### 5. Main Theorem 5.1 (`\label{TE2}`): Non-lattice, lattice, and $O(1)$ asymptotics -/

private lemma integrable_eval_first_of_integrable_sup (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) :
    Integrable (fun ω ↦ Z (ξ 0 ω) ω) P :=
  hM.mono' (measurable_eval_of_isRightContinuous h.measurable_Z
    (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact h.abs_eval_first_le_regenCycleSup ω)

private lemma integral_regenCentered_drift_first_eq_zero (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) :
    ∫ ω, regenCentered Z (regenDrift Z ξ P) (ξ 0 ω) ω ∂P = 0 := by
  have hμ_ne : regenMean ξ P ≠ 0 := (h.regenMean_pos hξ_int).ne'
  have hZ0_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P :=
    h.integrable_eval_first_of_integrable_sup hM
  simp only [regenCentered_apply]
  rw [integral_sub hZ0_int (hξ_int.const_mul (regenDrift Z ξ P)), integral_const_mul,
    regenDrift_def, ← regenMean_def, div_mul_cancel₀ _ hμ_ne, sub_self]

private lemma integrable_regenCycleSup_regenCentered_drift (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) :
    Integrable (regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ 0) P :=
  let a : ℝ := regenDrift Z ξ P
  have hhat : HasRegenerativeIncrements (regenCentered Z a) ξ P := h.sub_linear a
  (hM.add (hξ_int.const_mul |a|)).mono'
    (hhat.measurable_regenCycleSup 0).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hhat.regenCycleSup_nonneg 0 ω)]
      exact h.regenCycleSup_regenCentered_le a 0 ω)

private lemma integrable_mul_regenCycleSup_regenCentered_drift
    (h : HasRegenerativeIncrements Z ξ P)
    (hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P) :
    Integrable (fun ω ↦
      (ξ 0 ω : ℝ) * regenCycleSup (regenCentered Z (regenDrift Z ξ P)) ξ 0 ω) P := by
  let a : ℝ := regenDrift Z ξ P
  have hhat : HasRegenerativeIncrements (regenCentered Z a) ξ P := h.sub_linear a
  refine (hξM.add (hξ2.const_mul |a|)).mono'
    ((h.measurable_ξ 0).coe_nnreal_real.mul (hhat.measurable_regenCycleSup 0)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hx : 0 ≤ (ξ 0 ω : ℝ) := NNReal.coe_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hx (hhat.regenCycleSup_nonneg 0 ω))]
  calc (ξ 0 ω : ℝ) * regenCycleSup (regenCentered Z a) ξ 0 ω
      ≤ (ξ 0 ω : ℝ) * (regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ)) :=
        mul_le_mul_of_nonneg_left (h.regenCycleSup_regenCentered_le a 0 ω) hx
    _ = (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω + |a| * (ξ 0 ω : ℝ) ^ 2 := by ring

private lemma integral_sub_mul_eq_renewalConv_drift (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P) (t : ℝ≥0) :
    ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ) =
      renewalConv (cycleResidual (regenCentered Z (regenDrift Z ξ P)) ξ P)
        (P.map (ξ 0)).renewalMeasure t := by
  have := h.isProbabilityMeasure
  let hhat : HasRegenerativeIncrements (regenCentered Z (regenDrift Z ξ P)) ξ P :=
    h.sub_linear (regenDrift Z ξ P)
  rw [← hhat.integral_eq_renewalConv_of_integral_first_eq_zero
    (h.integrable_regenCycleSup_regenCentered_drift hξ_int hM)
    (h.integral_regenCentered_drift_first_eq_zero hξ_int hM) t]
  simp only [regenCentered_apply]
  rw [integral_sub (h.integrable_eval hM t) (integrable_const (regenDrift Z ξ P * (t : ℝ))),
    integral_const, probReal_univ, one_smul]

/-- **Theorem 5.1(i) (`\label{te2}`)**: for a càdlàg process $Z$ with regenerative increments over
$\xi$ having non-arithmetic interarrival law and finite moments $\mathbb{E}[\xi_0^2] < \infty$,
$\mathbb{E}[M_0] < \infty$, and $\mathbb{E}[\xi_0 M_0] < \infty$,
$$\mathbb{E}[Z(t)] - a t \to a \frac{\mathbb{E}[\xi_0^2]}{2 \mu}
  + \frac{1}{\mu} \mathbb{E}\!\left[\int_0^{\xi_0} Z(s)\,ds - \xi_0 Z(\xi_0)\right]
  \qquad \text{as } t \to \infty.$$ -/
theorem tendsto_integral_sub_mul_of_not_isLattice (h : HasRegenerativeIncrements Z ξ P)
    (hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P)
    (hnotlat : ¬ (P.map (ξ 0)).IsLattice) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) atTop
      (𝓝 (regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
        (regenMean ξ P)⁻¹ * ∫ ω,
          ((∫ s in (0 : ℝ)..(ξ 0 ω : ℝ), Z s.toNNReal ω) -
            (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P)) := by
  have := h.isProbabilityMeasure
  have hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := h.integrable_coe_of_integrable_sq hξ2
  let a : ℝ := regenDrift Z ξ P
  let Zhat : ℝ≥0 → Ω → ℝ := regenCentered Z a
  have hhat : HasRegenerativeIncrements Zhat ξ P := h.sub_linear a
  have hMhat : Integrable (regenCycleSup Zhat ξ 0) P :=
    h.integrable_regenCycleSup_regenCentered_drift hξ_int hM
  have hξMhat : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Zhat ξ 0 ω) P :=
    h.integrable_mul_regenCycleSup_regenCentered_drift hξ2 hξM
  have hlim_hat := (P.map (ξ 0)).tendsto_renewalConv_of_not_isLattice_of_isCadlag_of_abs_le_antitone
    hnotlat (hhat.isCadlag_cycleResidual hMhat) (hhat.abs_cycleResidual_le hMhat)
    ((cycleSupTail_antitone hhat hMhat).const_mul (zero_le_two : (0 : ℝ) ≤ 2))
    (fun s ↦ mul_nonneg zero_le_two (cycleSupTail_nonneg hhat s))
    ((integrableOn_cycleSupTail hhat hMhat hξMhat).const_mul 2)
  rw [h.inv_lintegral_map_eq_inv_regenMean hξ_int,
    hhat.setIntegral_cycleResidual_eq hMhat hξMhat] at hlim_hat
  have hfn_eq : (fun t : ℝ≥0 ↦ ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) =
      renewalConv (cycleResidual Zhat ξ P) (P.map (ξ 0)).renewalMeasure :=
    funext (h.integral_sub_mul_eq_renewalConv_drift hξ_int hM)
  have hconst_eq : (regenMean ξ P)⁻¹ * ∫ ω,
        (skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Zhat ξ hhat.cadlag 0 ω) -
          (ξ 0 ω : ℝ) * Zhat (ξ 0 ω) ω) ∂P =
      regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
        (regenMean ξ P)⁻¹ * ∫ ω,
          (skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) -
            (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P := by
    have hpt_ω (ω : Ω) :
        skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Zhat ξ hhat.cadlag 0 ω) -
          (ξ 0 ω : ℝ) * Zhat (ξ 0 ω) ω =
        (skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) + (a / 2) * (ξ 0 ω : ℝ) ^ 2 := by
      have hiv : skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Zhat ξ hhat.cadlag 0 ω) =
          skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) -
            a * ((ξ 0 ω : ℝ) ^ 2 / 2) := by
        rw [skorokhodIntegralIcc_def, skorokhodIntegralIcc_def]
        have heq_s : ∀ s ∈ Set.uIcc 0 (ξ 0 ω : ℝ),
            regenCyclePath Zhat ξ hhat.cadlag 0 ω s.toNNReal =
              regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal - a * s := by
          intro s hs
          rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hs
          have hle : s.toNNReal ≤ ξ 0 ω := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]
            exact hs.2
          simp only [regenCyclePath_apply, Zhat, regenCentered_apply, min_eq_left hle,
            arrival_zero, add_zero, h.zero_eq ω, sub_zero, Real.coe_toNNReal s hs.1,
            NNReal.coe_zero, mul_zero]
        have hint1 : IntervalIntegrable
            (fun s : ℝ ↦ regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal) volume 0 (ξ 0 ω : ℝ) := by
          have hbdd : ∀ s ∈ Ioc (0 : ℝ) (ξ 0 ω : ℝ),
              ‖regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal‖ ≤ regenCycleSup Z ξ 0 ω := by
            intro s hs; rw [Real.norm_eq_abs]
            have hle : s.toNNReal ≤ ξ 0 ω := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
              exact hs.2
            exact le_skorokhodSupIcc hle _ |>.trans_eq
              (regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag 0 ω).symm
          have hmeas_s : Measurable (fun s : ℝ ↦ regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal) :=
            measurable_eval_of_isRightContinuous (fun _ ↦ measurable_const)
              (fun _ ↦ (regenCyclePath Z ξ h.cadlag 0 ω).isRightContinuous)
              measurable_real_toNNReal
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg _)]
          exact Measure.integrableOn_of_bounded (by simp) hmeas_s.aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc hbdd)
        rw [intervalIntegral.integral_congr heq_s,
          intervalIntegral.integral_sub hint1
            ((continuous_id'.intervalIntegrable 0 (ξ 0 ω : ℝ)).const_mul a),
          intervalIntegral.integral_const_mul, integral_id]
        simp [sq]
      rw [hiv]
      simp only [Zhat, regenCentered_apply]
      ring
    simp_rw [hpt_ω]
    have hint_part1 : Integrable
        (fun ω ↦ skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) P := by
      refine (hξM.const_mul 2).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact ((measurable_skorokhodIntegralIcc.comp
          ((h.measurable_ξ 0).prodMk (h.measurable_regenCyclePath 0))).sub
          ((h.measurable_ξ 0).coe_nnreal_real.mul
            (measurable_eval_of_isRightContinuous h.measurable_Z
              (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        have h1 : |skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω)| ≤
            (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := by
          rw [skorokhodIntegralIcc_def, intervalIntegral.integral_of_le (NNReal.coe_nonneg _),
            ← Real.norm_eq_abs]
          calc ‖∫ s in Ioc (0 : ℝ) (ξ 0 ω : ℝ), regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal‖
              ≤ ∫ s in Ioc (0 : ℝ) (ξ 0 ω : ℝ), ‖regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Ioc (0 : ℝ) (ξ 0 ω : ℝ), regenCycleSup Z ξ 0 ω := by
                have hbd : ∀ s ∈ Ioc (0 : ℝ) (ξ 0 ω : ℝ),
                    ‖regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal‖ ≤ regenCycleSup Z ξ 0 ω := by
                  intro s hs; rw [Real.norm_eq_abs]
                  have hle : s.toNNReal ≤ ξ 0 ω := by
                    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
                  exact le_skorokhodSupIcc hle _ |>.trans_eq
                    (regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag 0 ω).symm
                have hmeas_s : Measurable (fun s : ℝ ↦
                    ‖regenCyclePath Z ξ h.cadlag 0 ω s.toNNReal‖) :=
                  continuous_norm.measurable.comp
                    (measurable_eval_of_isRightContinuous (fun _ ↦ measurable_const)
                      (fun _ ↦ (regenCyclePath Z ξ h.cadlag 0 ω).isRightContinuous)
                      measurable_real_toNNReal)
                refine setIntegral_mono_on ?_ (integrableOn_const (hs := by simp))
                  measurableSet_Ioc hbd
                exact Measure.integrableOn_of_bounded (by simp) hmeas_s.aestronglyMeasurable
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
                    rw [norm_norm]; exact hbd s hs)
            _ = (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := by
                rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal (NNReal.coe_nonneg _), smul_eq_mul]
        have h2 : |(ξ 0 ω : ℝ) * Z (ξ 0 ω) ω| ≤ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := by
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
          exact mul_le_mul_of_nonneg_left (h.abs_eval_first_le_regenCycleSup ω)
            (NNReal.coe_nonneg _)
        linarith [abs_sub (skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω))
          ((ξ 0 ω : ℝ) * Z (ξ 0 ω) ω)]
    have hμ_ne : regenMean ξ P ≠ 0 := (h.regenMean_pos hξ_int).ne'
    rw [integral_add hint_part1 (hξ2.const_mul (a / 2)), integral_const_mul, mul_add, add_comm]
    congr 1
    dsimp only [a]
    field_simp [hμ_ne]
  rw [← hfn_eq, hconst_eq] at hlim_hat
  have hsk_eq : ∀ ω,
      skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) =
        ∫ s in (0 : ℝ)..(ξ 0 ω : ℝ), Z s.toNNReal ω := fun ω ↦ by
    rw [skorokhodIntegralIcc_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hs
    have hle : s.toNNReal ≤ ξ 0 ω := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]
      exact hs.2
    simp [regenCyclePath_apply, min_eq_left hle, h.zero_eq ω]
  have hint_eq :
      (∫ ω, (skorokhodIntegralIcc (ξ 0 ω) (regenCyclePath Z ξ h.cadlag 0 ω) -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P) =
        ∫ ω, ((∫ s in (0 : ℝ)..(ξ 0 ω : ℝ), Z s.toNNReal ω) -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hsk_eq ω])
  rw [hint_eq] at hlim_hat
  exact hlim_hat

private lemma measurable_sum_Ico_floor (h : HasRegenerativeIncrements Z ξ P) (d : ℝ≥0) :
    Measurable (fun ω ↦
      ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω) := by
  have hN : Measurable (fun ω ↦ ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊) :=
    Nat.measurable_floor.comp ((h.measurable_ξ 0).coe_nnreal_real.div_const (d : ℝ))
  have hg : ∀ n : ℕ, Measurable (fun ω ↦ ∑ k ∈ Finset.Ico 1 n, Z ((k : ℝ≥0) * d) ω) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp_rw [Finset.sum_Ico_succ_top hn]
        exact ih.add (h.measurable_Z _)
  intro s hs
  have heq : (fun ω ↦ ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω) ⁻¹' s =
      ⋃ n : ℕ, ((fun ω ↦ ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊) ⁻¹' {n}) ∩
        ((fun ω ↦ ∑ k ∈ Finset.Ico 1 n, Z ((k : ℝ≥0) * d) ω) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hω ↦ ⟨⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, rfl, hω⟩, fun ⟨n, hn, hω⟩ ↦ hn ▸ hω⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hN (measurableSet_singleton n)).inter (hg n hs)

private lemma integrable_lattice_sum_Ico_sub (h : HasRegenerativeIncrements Z ξ P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P)
    {d : ℝ≥0} (hspan : (P.map (ξ 0)).IsLatticeSpan d) :
    Integrable (fun ω ↦
      (d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) P := by
  have hae_mem : ∀ᵐ ω ∂P, ξ 0 ω ∈ range fun m : ℕ ↦ (m : ℝ≥0) * d :=
    (ae_map_iff (h.measurable_ξ 0).aemeasurable
      (Set.Countable.measurableSet (countable_range _))).mp hspan.ae_mem_range
  refine ((hξM.const_mul 2).add (hM.const_mul (d : ℝ))).mono' ?_ ?_
  · exact ((measurable_const.mul (measurable_sum_Ico_floor h d)).sub
      ((h.measurable_ξ 0).coe_nnreal_real.mul
        (measurable_eval_of_isRightContinuous h.measurable_Z
          (fun ω ↦ (h.cadlag ω).isRightContinuous) (h.measurable_ξ 0)))).aestronglyMeasurable
  · filter_upwards [hae_mem] with ω ⟨m, hm⟩
    have hm_eq : ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊ = m := by
      rw [← hm, NNReal.coe_mul, NNReal.coe_natCast,
        mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr hspan.pos.ne'), Nat.floor_natCast]
    rw [Real.norm_eq_abs, hm_eq]
    have hterm_le : ∀ k ∈ Finset.Ico 1 m, |Z ((k : ℝ≥0) * d) ω| ≤ regenCycleSup Z ξ 0 ω := by
      intro k hk
      have hle : (k : ℝ≥0) * d ≤ ξ 0 ω := by
        rw [← hm]; exact (mul_le_mul_iff_left₀ hspan.pos).2
          (by exact_mod_cast (Finset.mem_Ico.mp hk).2.le)
      have hb := h.abs_sub_le_regenCycleSup (n := 0) (t := (k : ℝ≥0) * d) (ω := ω)
        (by simp) (by simpa [arrival_succ] using hle)
      simpa [h.zero_eq ω] using hb
    have hsum_le : (d : ℝ) * |∑ k ∈ Finset.Ico 1 m, Z ((k : ℝ≥0) * d) ω| ≤
        (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := by
      calc (d : ℝ) * |∑ k ∈ Finset.Ico 1 m, Z ((k : ℝ≥0) * d) ω|
          ≤ (d : ℝ) * ∑ k ∈ Finset.Ico 1 m, |Z ((k : ℝ≥0) * d) ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (NNReal.coe_nonneg _)
        _ ≤ (d : ℝ) * ∑ _ ∈ Finset.Ico 1 m, regenCycleSup Z ξ 0 ω :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (NNReal.coe_nonneg _)
        _ ≤ (d : ℝ) * ((m : ℝ) * regenCycleSup Z ξ 0 ω) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ?_ (h.regenCycleSup_nonneg 0 ω)) (NNReal.coe_nonneg _)
            exact Nat.cast_le.mpr (Nat.sub_le m 1)
        _ = (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := by
            rw [← hm, NNReal.coe_mul, NNReal.coe_natCast]; ring
    have h2 : |(ξ 0 ω : ℝ) * Z (ξ 0 ω) ω| ≤ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h.abs_eval_first_le_regenCycleSup ω) (NNReal.coe_nonneg _)
    dsimp only [Pi.add_apply]
    calc |(d : ℝ) * ∑ k ∈ Finset.Ico 1 m, Z ((k : ℝ≥0) * d) ω - (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω|
        ≤ |(d : ℝ) * ∑ k ∈ Finset.Ico 1 m, Z ((k : ℝ≥0) * d) ω| + |(ξ 0 ω : ℝ) * Z (ξ 0 ω) ω| :=
          abs_sub _ _
      _ ≤ 2 * ((ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) + (d : ℝ) * regenCycleSup Z ξ 0 ω := by
          rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
          linarith [mul_nonneg (NNReal.coe_nonneg d) (h.regenCycleSup_nonneg 0 ω)]

private lemma lattice_sum_Ico_eq_Icc (h : HasRegenerativeIncrements Z ξ P)
    (hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P)
    {d : ℝ≥0} (hspan : (P.map (ξ 0)).IsLatticeSpan d) :
    regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
      regenDrift Z ξ P * (d : ℝ) / 2 +
      (regenMean ξ P)⁻¹ * ∫ ω,
        ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P =
    regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) -
      regenDrift Z ξ P * (d : ℝ) / 2 +
      (regenMean ξ P)⁻¹ * ∫ ω,
        ((d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P := by
  have := h.isProbabilityMeasure
  have hμ_ne : regenMean ξ P ≠ 0 := (h.regenMean_pos hξ_int).ne'
  have hae_mem : ∀ᵐ ω ∂P, ξ 0 ω ∈ range fun m : ℕ ↦ (m : ℝ≥0) * d :=
    (ae_map_iff (h.measurable_ξ 0).aemeasurable
      (Set.Countable.measurableSet (countable_range _))).mp hspan.ae_mem_range
  have hpt : (fun ω ↦
      ((d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) -
      ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω)) =ᵐ[P]
      fun ω ↦ (d : ℝ) * Z (ξ 0 ω) ω := by
    filter_upwards [hae_mem, h.ae_pos_ξ] with ω ⟨m, hm⟩ hpos
    have hm_pos : 0 < m := by
      by_contra! hm0
      have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
      subst hm0'; simp [← hm] at hpos
    have hm_eq : ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊ = m := by
      rw [← hm, NNReal.coe_mul, NNReal.coe_natCast,
        mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr hspan.pos.ne'), Nat.floor_natCast]
    dsimp only at hm
    rw [hm_eq, ← Finset.insert_right_Ico hm_pos, Finset.sum_insert Finset.right_notMem_Ico,
      mul_add, hm]
    ring
  have hZ0_int : Integrable (fun ω ↦ Z (ξ 0 ω) ω) P :=
    h.integrable_eval_first_of_integrable_sup hM
  have hsum_Ico_int := h.integrable_lattice_sum_Ico_sub hM hξM hspan
  have hsum_Icc_int : Integrable (fun ω ↦
      (d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) P := by
    have heq : (fun ω ↦
        (d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) =ᵐ[P]
        (fun ω ↦ (d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) + (fun ω ↦ (d : ℝ) * Z (ξ 0 ω) ω) :=
      hpt.mono fun ω hω ↦ by dsimp only [Pi.add_apply]; linarith
    exact (hsum_Ico_int.add (hZ0_int.const_mul (d : ℝ))).congr heq.symm
  have hdiff_int := integral_congr_ae hpt
  rw [integral_sub hsum_Icc_int hsum_Ico_int, integral_const_mul] at hdiff_int
  have hdrift_mul : regenDrift Z ξ P * (d : ℝ) =
      (regenMean ξ P)⁻¹ * ((d : ℝ) * ∫ ω, Z (ξ 0 ω) ω ∂P) := by
    rw [regenDrift_def]; field_simp [hμ_ne]
  have hscaled : (regenMean ξ P)⁻¹ *
      (∫ ω, ((d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P) -
    (regenMean ξ P)⁻¹ *
      (∫ ω, ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
        (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P) = regenDrift Z ξ P * (d : ℝ) := by
    rw [← mul_sub, hdiff_int, ← hdrift_mul]
  linarith

/-- **Theorem 5.1(ii) (`\label{ted}`)**: for a càdlàg process $Z$ with regenerative increments over
$\xi$ whose interarrival law is lattice with greatest span $d > 0$ and having finite moments
$\mathbb{E}[\xi_0^2] < \infty$, $\mathbb{E}[M_0] < \infty$, and $\mathbb{E}[\xi_0 M_0] < \infty$,
both equivalent arithmetic second-order limit formulas hold along $t = n d$ as $n \to \infty$. -/
theorem tendsto_integral_sub_mul_nat_mul_of_isLatticeSpan (h : HasRegenerativeIncrements Z ξ P)
    (hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P)
    {d : ℝ≥0} (hmax : IsGreatest {b | (P.map (ξ 0)).IsLatticeSpan b} d) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Z ((n : ℝ≥0) * d) ω ∂P -
        regenDrift Z ξ P * (((n : ℝ≥0) * d : ℝ≥0) : ℝ)) atTop
      (𝓝 (regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
        regenDrift Z ξ P * (d : ℝ) / 2 +
        (regenMean ξ P)⁻¹ * ∫ ω,
          ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
            (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P)) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, Z ((n : ℝ≥0) * d) ω ∂P -
        regenDrift Z ξ P * (((n : ℝ≥0) * d : ℝ≥0) : ℝ)) atTop
      (𝓝 (regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) -
        regenDrift Z ξ P * (d : ℝ) / 2 +
        (regenMean ξ P)⁻¹ * ∫ ω,
          ((d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
            (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P)) := by
  have := h.isProbabilityMeasure
  have hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := h.integrable_coe_of_integrable_sq hξ2
  let a : ℝ := regenDrift Z ξ P
  let Zhat : ℝ≥0 → Ω → ℝ := regenCentered Z a
  have hhat : HasRegenerativeIncrements Zhat ξ P := h.sub_linear a
  have hMhat : Integrable (regenCycleSup Zhat ξ 0) P :=
    h.integrable_regenCycleSup_regenCentered_drift hξ_int hM
  have hξMhat : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Zhat ξ 0 ω) P :=
    h.integrable_mul_regenCycleSup_regenCentered_drift hξ2 hξM
  have hsum_abs : Summable (fun k : ℕ ↦ |cycleResidual Zhat ξ P ((k : ℝ≥0) * d)|) :=
    ((summable_nat_mul_of_antitone_integrableOn (cycleSupTail_antitone hhat hMhat)
      (cycleSupTail_nonneg hhat) (integrableOn_cycleSupTail hhat hMhat hξMhat)
      hmax.1.pos).mul_left 2).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) (fun k ↦ hhat.abs_cycleResidual_le hMhat _)
  have hres_meas : Measurable (cycleResidual Zhat ξ P) :=
    measurable_eval_of_isRightContinuous (fun _ ↦ measurable_const)
      (fun _ ↦ (hhat.isCadlag_cycleResidual hMhat).isRightContinuous) measurable_id
  have hlim_hat := hmax.1.tendsto_renewalConv_nat_mul hmax hres_meas hsum_abs
  rw [h.inv_lintegral_map_eq_inv_regenMean hξ_int,
    mul_assoc (d : ℝ) (regenMean ξ P)⁻¹ _, mul_left_comm (d : ℝ) (regenMean ξ P)⁻¹ _,
    hhat.tsum_cycleResidual_nat_mul_eq hMhat hξMhat hmax.1] at hlim_hat
  have hfn_eq : (fun n : ℕ ↦ ∫ ω, Z ((n : ℝ≥0) * d) ω ∂P -
        regenDrift Z ξ P * (((n : ℝ≥0) * d : ℝ≥0) : ℝ)) =
      fun n : ℕ ↦ renewalConv (cycleResidual Zhat ξ P) (P.map (ξ 0)).renewalMeasure
        ((n : ℝ≥0) * d) :=
    funext fun n ↦ h.integral_sub_mul_eq_renewalConv_drift hξ_int hM ((n : ℝ≥0) * d)
  have hae_mem : ∀ᵐ ω ∂P, ξ 0 ω ∈ range fun m : ℕ ↦ (m : ℝ≥0) * d :=
    (ae_map_iff (h.measurable_ξ 0).aemeasurable
      (Set.Countable.measurableSet (countable_range _))).mp hmax.1.ae_mem_range
  have hconst_eq : (regenMean ξ P)⁻¹ * ∫ ω,
        ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Zhat ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Zhat (ξ 0 ω) ω) ∂P =
      regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
        regenDrift Z ξ P * (d : ℝ) / 2 +
        (regenMean ξ P)⁻¹ * ∫ ω,
          ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
            (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P := by
    have hsum_k : ∀ m : ℕ, (2 : ℝ) * ∑ k ∈ Finset.Ico 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · rw [Finset.sum_Ico_succ_top hm_pos, mul_add, ih]
          push_cast; ring
    have hpt_ae : (fun ω ↦
        (d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Zhat ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Zhat (ξ 0 ω) ω) =ᵐ[P]
        fun ω ↦ ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) +
          (a / 2) * (ξ 0 ω : ℝ) ^ 2 + (a * (d : ℝ) / 2) * (ξ 0 ω : ℝ) := by
      filter_upwards [hae_mem] with ω ⟨m, hm⟩
      have hm_eq : ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊ = m := by
        rw [← hm, NNReal.coe_mul, NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr hmax.1.pos.ne'), Nat.floor_natCast]
      rw [hm_eq]
      simp only [Zhat, regenCentered_apply, Finset.sum_sub_distrib, Finset.mul_sum,
        NNReal.coe_mul, NNReal.coe_natCast]
      have hlin : ∑ k ∈ Finset.Ico 1 m, a * ((k : ℝ) * (d : ℝ)) =
          (a * (d : ℝ) / 2) * ((m : ℝ) * ((m : ℝ) - 1)) := by
        have h1 : ∑ k ∈ Finset.Ico 1 m, a * ((k : ℝ) * (d : ℝ)) =
            (a * (d : ℝ) / 2) * (2 * ∑ k ∈ Finset.Ico 1 m, (k : ℝ)) := by
          rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        rw [h1, hsum_k m]
      rw [hlin, ← hm, NNReal.coe_mul, NNReal.coe_natCast]
      simp_rw [mul_comm (_ : ℝ≥0) d]
      rw [← Finset.mul_sum]
      ring
    rw [integral_congr_ae hpt_ae]
    have hμ_ne : regenMean ξ P ≠ 0 := (h.regenMean_pos hξ_int).ne'
    have hpart1 := h.integrable_lattice_sum_Ico_sub hM hξM hmax.1
    have hpart12 : Integrable (fun ω ↦
        ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
          (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) + (a / 2) * (ξ 0 ω : ℝ) ^ 2) P :=
      hpart1.add (hξ2.const_mul (a / 2))
    have hpart3 : Integrable (fun ω ↦ (a * (d : ℝ) / 2) * (ξ 0 ω : ℝ)) P :=
      hξ_int.const_mul (a * (d : ℝ) / 2)
    rw [integral_add hpart12 hpart3, integral_add hpart1 (hξ2.const_mul (a / 2)),
      integral_const_mul, integral_const_mul, ← regenMean_def, mul_add, mul_add]
    have hterm_μ : (regenMean ξ P)⁻¹ * ((a * (d : ℝ) / 2) * regenMean ξ P) = a * (d : ℝ) / 2 := by
      field_simp [hμ_ne]
    have hterm_sq : (regenMean ξ P)⁻¹ * ((a / 2) * ∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) =
        a * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) := by
      field_simp [hμ_ne]
    rw [hterm_μ, hterm_sq]
    dsimp only [a]
    ring
  rw [← hfn_eq, hconst_eq] at hlim_hat
  refine ⟨hlim_hat, ?_⟩
  rwa [← h.lattice_sum_Ico_eq_Icc hξ_int hM hξM hmax.1]

/-- **Theorem 5.1 $O(1)$ bound (`\label{teO}`)**: for a càdlàg process $Z$ with regenerative
increments over $\xi$ having finite moments $\mathbb{E}[\xi_0^2] < \infty$,
$\mathbb{E}[M_0] < \infty$, and $\mathbb{E}[\xi_0 M_0] < \infty$,
$$\mathbb{E}[Z(t)] - a t = O(1) \qquad \text{as } t \to \infty.$$ -/
theorem isBigO_integral_sub_mul (h : HasRegenerativeIncrements Z ξ P)
    (hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P)
    (hM : Integrable (regenCycleSup Z ξ 0) P)
    (hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P) :
    (fun t : ℝ≥0 ↦ ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) =O[atTop] (1 : ℝ≥0 → ℝ) := by
  by_cases hlat : (P.map (ξ 0)).IsLattice
  · have := h.isProbabilityMeasure
    have hF0 : (P.map (ξ 0)) {0} < 1 := by
      rw [Measure.map_apply (h.measurable_ξ 0) (measurableSet_singleton 0)]
      exact h.measure_ξ_zero_lt_one
    obtain ⟨d, hmax⟩ := hlat.exists_isGreatest_of_measure_zero_lt_one hF0
    have hξ_int : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := h.integrable_coe_of_integrable_sq hξ2
    let Zhat : ℝ≥0 → Ω → ℝ := regenCentered Z (regenDrift Z ξ P)
    have hhat : HasRegenerativeIncrements Zhat ξ P := h.sub_linear (regenDrift Z ξ P)
    have hMhat : Integrable (regenCycleSup Zhat ξ 0) P :=
      h.integrable_regenCycleSup_regenCentered_drift hξ_int hM
    have hξMhat : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Zhat ξ 0 ω) P :=
      h.integrable_mul_regenCycleSup_regenCentered_drift hξ2 hξM
    let env : ℝ≥0 → ℝ := fun s ↦ 2 * cycleSupTail ξ Zhat P s
    have henv_anti : Antitone env :=
      (cycleSupTail_antitone hhat hMhat).const_mul (zero_le_two : (0 : ℝ) ≤ 2)
    have henv_nn : ∀ s, 0 ≤ env s := fun s ↦ mul_nonneg zero_le_two (cycleSupTail_nonneg hhat s)
    have henv_int : IntegrableOn (fun x : ℝ ↦ env x.toNNReal) (Ioi 0) :=
      (integrableOn_cycleSupTail hhat hMhat hξMhat).const_mul 2
    have hsum_env : Summable (fun k : ℕ ↦ |env ((k : ℝ≥0) * d)|) := by
      have hs := summable_nat_mul_of_antitone_integrableOn henv_anti henv_nn henv_int hmax.1.pos
      exact hs.congr fun k ↦ (abs_of_nonneg (henv_nn _)).symm
    have hlim_env := hmax.1.tendsto_renewalConv_nat_mul hmax henv_anti.measurable hsum_env
    obtain ⟨C, hC⟩ := hlim_env.bddAbove_range
    refine Asymptotics.isBigO_iff.mpr ⟨max C 0, Eventually.of_forall fun t ↦ ?_⟩
    rw [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs,
      h.integral_sub_mul_eq_renewalConv_drift hξ_int hM t]
    have hU_fin : (P.map (ξ 0)).renewalMeasure (Iic t) < ∞ :=
      (P.map (ξ 0)).renewalMeasure_Iic_lt_top hF0 t
    have hres_meas : Measurable (cycleResidual Zhat ξ P) :=
      measurable_eval_of_isRightContinuous (fun _ ↦ measurable_const)
        (fun _ ↦ (hhat.isCadlag_cycleResidual hMhat).isRightContinuous) measurable_id
    have hint_res : IntegrableOn (fun s ↦ cycleResidual Zhat ξ P (t - s))
        (Iic t) (P.map (ξ 0)).renewalMeasure :=
      integrableOn_Iic_sub hres_meas
        (fun s _ ↦ (hhat.abs_cycleResidual_le hMhat s).trans (henv_anti bot_le)) hU_fin.ne
    have hint_env : IntegrableOn (fun s ↦ env (t - s))
        (Iic t) (P.map (ξ 0)).renewalMeasure :=
      integrableOn_Iic_sub henv_anti.measurable
        (fun s _ ↦ by rw [abs_of_nonneg (henv_nn s)]; exact henv_anti bot_le) hU_fin.ne
    calc |renewalConv (cycleResidual Zhat ξ P) (P.map (ξ 0)).renewalMeasure t|
        ≤ ∫ s in Iic t, |cycleResidual Zhat ξ P (t - s)| ∂(P.map (ξ 0)).renewalMeasure := by
          rw [renewalConv_def, ← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ renewalConv env (P.map (ξ 0)).renewalMeasure t := by
          rw [renewalConv_def]
          exact setIntegral_mono_on hint_res.norm hint_env measurableSet_Iic fun s _ ↦
            hhat.abs_cycleResidual_le hMhat (t - s)
      _ ≤ renewalConv env (P.map (ξ 0)).renewalMeasure ((⌊(t : ℝ) / (d : ℝ)⌋₊ : ℝ≥0) * d) :=
          hmax.1.renewalConv_le_renewalConv_floor_mul hF0 henv_anti henv_nn t
      _ ≤ C := hC ⟨⌊(t : ℝ) / (d : ℝ)⌋₊, rfl⟩
      _ ≤ max C 0 := le_max_left C 0
  · exact (h.tendsto_integral_sub_mul_of_not_isLattice hξ2 hM hξM hlat).isBigO_one ℝ

end SecondOrderMean

/-! ### 6. Non-degenerate non-lattice and lattice intended-domain witnesses -/

section SecondOrderWitness

private def stepCyclePath (u : ℝ≥0) (x : ℝ) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ if u ≤ t ∧ 0 < u then x else 0, by
    by_cases hu : 0 < u
    · have hu_r : 0 < (u : ℝ) := NNReal.coe_pos.mpr hu
      have heq : (fun t : ℝ≥0 ↦ if u ≤ t ∧ 0 < u then x else 0) =
          fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then x else 0) ⌊(1 / (u : ℝ)) * (t : ℝ)⌋₊ := by
        ext t; simp only [hu, and_true, Nat.one_le_floor_iff, one_div]
        simp [← NNReal.coe_le_coe, inv_mul_eq_div, one_le_div hu_r]
      rw [heq]
      exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then x else 0) (one_div_pos.mpr hu_r).le
    · rw [show (fun t : ℝ≥0 ↦ if u ≤ t ∧ 0 < u then x else 0) = fun _ ↦ 0 by
        ext t; simp [hu]]
      exact IsCadlag.const⟩

private lemma measurable_stepCyclePath :
    Measurable (fun p : ℝ≥0 × ℝ ↦ stepCyclePath p.1 p.2) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun p : ℝ≥0 × ℝ ↦ stepCyclePath p.1 p.2)
    (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun p : ℝ≥0 × ℝ ↦ if p.1 ≤ t ∧ 0 < p.1 then p.2 else 0)
  exact Measurable.ite
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_fst))
    measurable_snd measurable_const

/-- Non-degenerate non-lattice intended-domain witness jointly inhabiting all hypotheses and
conclusions of `tendsto_integral_sub_mul_of_not_isLattice` and `isBigO_integral_sub_mul` on a
unit-rate exponential Poisson counting process with $\mu = 1$, $a = 1$, and cycle variance
$\mathrm{Var}[Z(\xi_0) - a \xi_0] = 1 > 0$. -/
theorem exists_not_isLattice_second_order_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      regenMean ξ P = 1 ∧
      regenDrift Z ξ P = 1 ∧
      0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P ∧
      Integrable (regenCycleSup Z ξ 0) P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P ∧
      ¬ (P.map (ξ 0)).IsLattice ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) atTop
        (𝓝 (regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
          (regenMean ξ P)⁻¹ * ∫ ω,
            ((∫ s in (0 : ℝ)..(ξ 0 ω : ℝ), Z s.toNNReal ω) -
              (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P)) ∧
      (fun t : ℝ≥0 ↦ ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) =O[atTop] (1 : ℝ≥0 → ℝ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ₀ : Measure ℝ≥0 := nnrealExpMeasure 1
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_nnrealExpMeasure one_pos
  let P : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let ξ : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n ω ↦ ω n
  have hξ_meas : ∀ n, Measurable (ξ n) := fun n ↦ measurable_pi_apply n
  have hξ_indep : iIndepFun ξ P := iIndepFun_eval_infinitePi _
  have hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) P P := fun n ↦ μ₀.identDistrib_eval_infinitePi n 0
  have hmap_coe : μ₀.map ((↑) : ℝ≥0 → ℝ) = expMeasure 1 := by
    rw [show μ₀ = nnrealExpMeasure 1 from rfl, nnrealExpMeasure_def,
      Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure 1] with x hx using Real.coe_toNNReal x hx.le
  have hlaw_exp : ∀ n, HasLaw (fun ω ↦ (ξ n ω : ℝ)) (expMeasure 1) P := fun n ↦
    ⟨(hξ_meas n).coe_nnreal_real.aemeasurable, by
      change P.map (((↑) : ℝ≥0 → ℝ) ∘ ξ n) = expMeasure 1
      rw [← Measure.map_map measurable_coe_nnreal_real (hξ_meas n),
        Measure.infinitePi_map_eval _ n, hmap_coe]⟩
  have hae_pos : ∀ᵐ ω ∂P, ∀ n, 0 < ξ n ω :=
    ae_all_iff.mpr fun n ↦ (ae_pos_of_hasLaw_expMeasure (hlaw_exp n)).mono
      fun _ hω ↦ NNReal.coe_pos.mp hω
  have hae_nonexp : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival ξ n ω) atTop atTop :=
    TauCeti.Probability.ae_tendsto_arrival_atTop hξ_indep hξ_id
      (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlaw_exp 0))
  let good : Set (ℕ → ℝ≥0) :=
    (⋂ n : ℕ, {ω | (0 : ℝ≥0) < ξ n ω}) ∩ {ω | Tendsto (fun n ↦ arrival ξ n ω) atTop atTop}
  have hgood_meas : MeasurableSet good :=
    (MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (hξ_meas n)).inter
      (measurableSet_tendsto (atTop : Filter ℝ≥0) (measurable_arrival hξ_meas))
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good :=
    (hae_pos.and hae_nonexp).mono fun _ h ↦ ⟨mem_iInter.mpr h.1, h.2⟩
  let Z : ℝ≥0 → (ℕ → ℝ≥0) → ℝ := fun t ↦ good.indicator fun ω ↦ (renewalCountNat ξ t ω : ℝ)
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by
    by_cases hω : ω ∈ good
    · have hN0 : renewalCountNat ξ 0 ω = 0 := (renewalCountNat_eq_iff hω.2).mpr
        ⟨by simp, by simpa [arrival_succ] using mem_iInter.mp hω.1 0⟩
      simp [Z, indicator_of_mem hω, hN0]
    · simp [Z, indicator_of_notMem hω]
  have hZ_cad : ∀ ω, IsCadlag (fun t ↦ Z t ω) := fun ω ↦ by
    by_cases hω : ω ∈ good
    · have hm : Monotone fun t : ℝ≥0 ↦ (renewalCountNat ξ t ω : ℝ) :=
        fun _ _ h ↦ Nat.cast_le.mpr (monotone_renewalCountNat ξ ω h)
      simpa only [Z, indicator_of_mem hω] using
        (⟨fun t ↦ (continuous_of_discreteTopology (α := ℕ) (β := ℝ)).continuousAt
            |>.comp_continuousWithinAt
            ((continuousWithinAt_renewalCountNat_Ici ξ t ω).mono Ioi_subset_Ici_self),
          fun t ↦ ⟨_, hm.tendsto_nhdsLT t⟩⟩ :
          IsCadlag fun t ↦ (renewalCountNat ξ t ω : ℝ))
    · simpa only [Z, indicator_of_notMem hω] using
        (IsCadlag.const : IsCadlag fun _ : ℝ≥0 ↦ (0 : ℝ))
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    (Measurable.of_discrete.comp (measurable_renewalCountNat hξ_meas t)).indicator hgood_meas
  have hcycle_ae : ∀ n, (fun ω ↦ (ξ n ω, regenCyclePath Z ξ hZ_cad n ω)) =ᵐ[P]
      fun ω ↦ (ξ n ω, stepCyclePath (ξ n ω) 1) := fun n ↦ by
    filter_upwards [hgood_ae] with ω hω
    have hpos_ω : ∀ k, 0 < ξ k ω := mem_iInter.mp hω.1
    refine Prod.ext rfl (SkorokhodSpace.ext fun t ↦ ?_)
    have hZ_eq : ∀ s, Z s ω = (renewalCountNat ξ s ω : ℝ) := fun s ↦ indicator_of_mem hω _
    have hN_base : renewalCountNat ξ (arrival ξ n ω) ω = n :=
      (renewalCountNat_eq_iff hω.2).mpr ⟨le_rfl, by simpa [arrival_succ] using hpos_ω n⟩
    rw [regenCyclePath_apply, hZ_eq, hZ_eq, hN_base]
    change _ = if ξ n ω ≤ t ∧ 0 < ξ n ω then (1 : ℝ) else 0
    by_cases ht : ξ n ω ≤ t
    · have hmin : min t (ξ n ω) + arrival ξ n ω = arrival ξ (n + 1) ω := by
        rw [min_eq_right ht, arrival_succ, add_comm]
      have hN_top : renewalCountNat ξ (arrival ξ (n + 1) ω) ω = n + 1 :=
        (renewalCountNat_eq_iff hω.2).mpr ⟨le_rfl, by simpa [arrival_succ] using hpos_ω (n + 1)⟩
      rw [hmin, hN_top, ite_eq_left_iff.mpr (· ⟨ht, hpos_ω n⟩ |>.elim)]; push_cast; ring
    · have hlt : t < ξ n ω := lt_of_not_ge ht
      have hN_mid : renewalCountNat ξ (min t (ξ n ω) + arrival ξ n ω) ω = n := by
        rw [min_eq_left hlt.le]; exact (renewalCountNat_eq_iff hω.2).mpr
          ⟨le_add_self, by simpa [arrival_succ, add_comm] using add_lt_add_left hlt (arrival ξ n ω)⟩
      rw [hN_mid, sub_self, ite_eq_right_iff.mpr (ht ·.1 |>.elim)]
  have hpair_meas : Measurable (fun u : ℝ≥0 ↦ (u, stepCyclePath u 1)) :=
    measurable_id.prodMk (measurable_stepCyclePath.comp (measurable_id.prodMk measurable_const))
  have hregen : HasRegenerativeIncrements Z ξ P :=
    { zero_eq := hZ0, cadlag := hZ_cad, measurable_Z := hZ_meas, measurable_ξ := hξ_meas
      ae_pos_ξ := hae_pos.mono fun _ h ↦ h 0
      iIndepFun_cycle := (hξ_indep.comp (fun _ u ↦ (u, stepCyclePath u 1))
        fun _ ↦ hpair_meas).congr fun n ↦ (hcycle_ae n).symm
      identDistrib_cycle := fun n ↦
        (IdentDistrib.of_ae_eq
          ((hpair_meas.comp (hξ_meas n)).aemeasurable.congr (hcycle_ae n).symm)
          (hcycle_ae n)).trans <|
          ((hξ_id n).comp hpair_meas).trans
            (IdentDistrib.of_ae_eq (hpair_meas.comp (hξ_meas 0)).aemeasurable (hcycle_ae 0).symm) }
  have hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P := by
    have hexp2 : Integrable (fun x : ℝ ↦ x ^ 2) (expMeasure 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_expMeasure one_pos)
    exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (hlaw_exp 0).aemeasurable).mp (by simpa only [(hlaw_exp 0).map_eq] using hexp2)
  have hξ1 : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P := hregen.integrable_coe_of_integrable_sq hξ2
  have hmean : regenMean ξ P = 1 := by
    rw [regenMean_def, (hlaw_exp 0).integral_eq, integral_id_expMeasure one_pos, inv_one]
  have hZξ0_ae : (fun ω ↦ Z (ξ 0 ω) ω) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    hgood_ae.mono fun ω hω ↦ by
      have hN1 : renewalCountNat ξ (ξ 0 ω) ω = 1 := by
        rw [show ξ 0 ω = arrival ξ 1 ω by simp [arrival_succ]]
        exact (renewalCountNat_eq_iff hω.2).mpr
          ⟨le_rfl, by simpa [arrival_succ] using mem_iInter.mp hω.1 1⟩
      simp [Z, indicator_of_mem hω, hN1]
  have hdrift : regenDrift Z ξ P = 1 := by
    rw [regenDrift_def, hmean, div_one, integral_congr_ae hZξ0_ae, integral_const, probReal_univ,
      one_smul]
  have hvar_pos : 0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] := by
    have hae_diff : (fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)) =ᵐ[P]
        fun ω ↦ -(ξ 0 ω : ℝ) + 1 :=
      hZξ0_ae.mono fun ω (hω : Z (ξ 0 ω) ω = 1) ↦ by simp_rw [hω, hdrift]; ring
    rw [variance_congr hae_diff,
      variance_add_const (X := fun ω ↦ -(ξ 0 ω : ℝ))
        (hξ_meas 0).coe_nnreal_real.neg.aestronglyMeasurable 1,
      variance_fun_neg, (hlaw_exp 0).variance_eq, variance_id_expMeasure one_pos]
    norm_num
  have hM_le_ae : ∀ᵐ ω ∂P, regenCycleSup Z ξ 0 ω ≤ 1 := by
    filter_upwards [hcycle_ae 0] with ω hω
    have hpath : regenCyclePath Z ξ hZ_cad 0 ω = stepCyclePath (ξ 0 ω) 1 := congrArg Prod.snd hω
    rw [regenCycleSup_eq_skorokhodSupIcc Z ξ hZ_cad 0 ω, hpath]
    refine skorokhodSupIcc_le fun s _ ↦ ?_
    dsimp only [stepCyclePath, SkorokhodSpace.coe_mk]
    split_ifs <;> norm_num
  have hM : Integrable (regenCycleSup Z ξ 0) P :=
    (integrable_const (1 : ℝ)).mono' (hregen.measurable_regenCycleSup 0).aestronglyMeasurable
      (hM_le_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (hregen.regenCycleSup_nonneg 0 ω)]; exact hω)
  have hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P :=
    hξ1.mono'
      (((hξ_meas 0).coe_nnreal_real.mul (hregen.measurable_regenCycleSup 0)).aestronglyMeasurable)
      (hM_le_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg
          (mul_nonneg (NNReal.coe_nonneg _) (hregen.regenCycleSup_nonneg 0 ω))]
        exact mul_le_of_le_one_right (NNReal.coe_nonneg _) hω)
  have hnotlat : ¬ (P.map (ξ 0)).IsLattice := by
    rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) 0]
    exact Measure.not_isLattice_nnrealExpMeasure one_pos
  exact ⟨ℕ → ℝ≥0, inferInstance, P, inferInstance, Z, ξ, hregen, hmean, hdrift, hvar_pos,
    hξ2, hM, hξM, hnotlat,
    hregen.tendsto_integral_sub_mul_of_not_isLattice hξ2 hM hξM hnotlat,
    hregen.isBigO_integral_sub_mul hξ2 hM hξM⟩

/-- Non-degenerate lattice intended-domain witness jointly inhabiting all hypotheses and
conclusions of `tendsto_integral_sub_mul_nat_mul_of_isLatticeSpan` and `isBigO_integral_sub_mul`
on a unit-interarrival Bernoulli$(2, 0; 1/2)$ jump regenerative process with greatest span $d = 1$,
mean interarrival time $\mu = 1$, drift $a = 1$, and cycle variance $1 > 0$. -/
theorem exists_isLatticeSpan_second_order_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (d : ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      d = 1 ∧
      regenMean ξ P = 1 ∧
      regenDrift Z ξ P = 1 ∧
      0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P ∧
      Integrable (regenCycleSup Z ξ 0) P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P ∧
      IsGreatest {b | (P.map (ξ 0)).IsLatticeSpan b} d ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, Z ((n : ℝ≥0) * d) ω ∂P -
          regenDrift Z ξ P * (((n : ℝ≥0) * d : ℝ≥0) : ℝ)) atTop
        (𝓝 (regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) +
          regenDrift Z ξ P * (d : ℝ) / 2 +
          (regenMean ξ P)⁻¹ * ∫ ω,
            ((d : ℝ) * ∑ k ∈ Finset.Ico 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
              (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P)) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, Z ((n : ℝ≥0) * d) ω ∂P -
          regenDrift Z ξ P * (((n : ℝ≥0) * d : ℝ≥0) : ℝ)) atTop
        (𝓝 (regenDrift Z ξ P * (∫ ω, (ξ 0 ω : ℝ) ^ 2 ∂P) / (2 * regenMean ξ P) -
          regenDrift Z ξ P * (d : ℝ) / 2 +
          (regenMean ξ P)⁻¹ * ∫ ω,
            ((d : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊(ξ 0 ω : ℝ) / (d : ℝ)⌋₊, Z ((k : ℝ≥0) * d) ω -
              (ξ 0 ω : ℝ) * Z (ξ 0 ω) ω) ∂P)) ∧
      (fun t : ℝ≥0 ↦ ∫ ω, Z t ω ∂P - regenDrift Z ξ P * (t : ℝ)) =O[atTop] (1 : ℝ≥0 → ℝ) := by
  let μ₀ : Measure ℝ := bernoulliMeasure (2 : ℝ) 0 ⟨1 / 2, by constructor <;> norm_num⟩
  have : IsProbabilityMeasure μ₀ := inferInstance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let ξ : ℕ → (ℕ → ℝ) → ℝ≥0 := fun _ _ ↦ 1
  let Z : ℝ≥0 → (ℕ → ℝ) → ℝ := fun t ω ↦ ∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, ω k
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by simp [Z]
  have hZ_cad : ∀ ω, IsCadlag (fun t ↦ Z t ω) := fun ω ↦
    (show (fun t : ℝ≥0 ↦ Z t ω) =
        fun t : ℝ≥0 ↦ (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ω k) ⌊(1 : ℝ) * (t : ℝ)⌋₊ from
      funext fun t ↦ by simp [Z]) ▸
    isCadlag_floor_mul (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ω k) zero_le_one
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k
  have hξ_meas : ∀ n, Measurable (ξ n) := fun _ ↦ measurable_const
  have harr : ∀ n ω, arrival ξ n ω = (n : ℝ≥0) := fun n ω ↦ by simp [arrival_def, ξ]
  have hcycle_eq : ∀ n ω,
      (ξ n ω, regenCyclePath Z ξ hZ_cad n ω) =
        (fun x : ℝ ↦ ((1 : ℝ≥0), stepCyclePath 1 x)) (ω n) := by
    intro n ω
    refine Prod.ext rfl (SkorokhodSpace.ext fun t ↦ ?_)
    simp only [regenCyclePath_apply, stepCyclePath, SkorokhodSpace.coe_mk, ξ, harr,
      zero_lt_one, and_true]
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
  have hpair_meas : Measurable (fun x : ℝ ↦ ((1 : ℝ≥0), stepCyclePath 1 x)) :=
    measurable_const.prodMk (measurable_stepCyclePath.comp (measurable_const.prodMk measurable_id))
  have hregen : HasRegenerativeIncrements Z ξ P :=
    { zero_eq := hZ0, cadlag := hZ_cad, measurable_Z := hZ_meas, measurable_ξ := hξ_meas
      ae_pos_ξ := Eventually.of_forall fun _ ↦ zero_lt_one
      iIndepFun_cycle :=
        (show (fun n ω ↦ (ξ n ω, regenCyclePath Z ξ hZ_cad n ω)) =
            fun n ω ↦ (fun x : ℝ ↦ ((1 : ℝ≥0), stepCyclePath 1 x)) (ω n) from
          funext fun n ↦ funext fun ω ↦ hcycle_eq n ω) ▸
        (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ₀)).comp _ fun _ ↦ hpair_meas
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
    rw [hmp0.hasLaw.integral_eq, integral_bernoulliMeasure]
    dsimp [μ₀]; norm_num
  have hξ2 : Integrable (fun ω ↦ (ξ 0 ω : ℝ) ^ 2) P := by simp [ξ]
  have hM1 : Integrable (regenCycleSup Z ξ 0) P := by
    have habs_int : Integrable (fun ω : ℕ → ℝ ↦ |ω 0|) P :=
      hmp0.integrable_comp_of_integrable (g := fun x : ℝ ↦ |x|)
        (integrable_bernoulliMeasure _ _ _ _)
    refine habs_int.mono' (hregen.measurable_regenCycleSup 0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hpath : regenCyclePath Z ξ hZ_cad 0 ω = stepCyclePath 1 (ω 0) :=
      congrArg Prod.snd (hcycle_eq 0 ω)
    rw [Real.norm_of_nonneg (hregen.regenCycleSup_nonneg 0 ω),
      regenCycleSup_eq_skorokhodSupIcc Z ξ hZ_cad 0 ω, hpath]
    refine skorokhodSupIcc_le fun s _ ↦ ?_
    dsimp only [stepCyclePath, SkorokhodSpace.coe_mk]
    split_ifs <;> simp [abs_nonneg]
  have hξM : Integrable (fun ω ↦ (ξ 0 ω : ℝ) * regenCycleSup Z ξ 0 ω) P := by
    simpa [ξ] using hM1
  have hmax : IsGreatest {b | (P.map (ξ 0)).IsLatticeSpan b} (1 : ℝ≥0) := by
    rw [show ξ 0 = fun _ ↦ (1 : ℝ≥0) from rfl, Measure.map_const, measure_univ, one_smul]
    exact Measure.isGreatest_setOf_isLatticeSpan_dirac one_pos
  have hvar_pos : 0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] := by
    simp_rw [hZξ0, hdrift, ξ, NNReal.coe_one, mul_one]
    rw [variance_sub_const (measurable_pi_apply 0).aestronglyMeasurable, hmp0.hasLaw.variance_eq,
      variance_eq_sub ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (integrable_bernoulliMeasure _ _ _ (fun x : ℝ ↦ x ^ 2)))]
    have hsq_int : ∫ x : ℝ, (id ^ 2) x ∂μ₀ = 2 := by
      change ∫ x : ℝ, x ^ 2 ∂μ₀ = 2; rw [integral_bernoulliMeasure]; dsimp [μ₀]; norm_num
    have hmean_one : μ₀[id] = 1 := by
      change ∫ x : ℝ, id x ∂μ₀ = 1; rw [integral_bernoulliMeasure]; dsimp [μ₀]; norm_num
    rw [hsq_int, hmean_one]; norm_num
  have hlim := hregen.tendsto_integral_sub_mul_nat_mul_of_isLatticeSpan hξ2 hM1 hξM hmax
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, Z, ξ, 1, hregen, rfl, hmean, hdrift, hvar_pos,
    hξ2, hM1, hξM, hmax, hlim.1, hlim.2, hregen.isBigO_integral_sub_mul hξ2 hM1 hξM⟩

end SecondOrderWitness

end HasRegenerativeIncrements

end Papers.arxiv_2305_13229

end
