module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas L. Guidotti, Juan Acebrón, José
   Monteiro, "A Stochastic Method for Solving Time-Fractional Differential Equations",
   arXiv:2303.15458, https://arxiv.org/abs/2303.15458, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MittagLeffler
public import Papers.arxiv_2303_15458.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mittag-Leffler Waiting-Time Bridges, Convolution Engine, and Path-Space Measures

Provides the waiting-time probability bridges, Volterra-convolution analysis engine, and genuine
path-space probabilistic formulation supporting Section 3.1 (`\label{theorem1}`,
`sections/method.tex:28-118`) of Guidotti, Acebrón, and Monteiro, *A Stochastic Method for Solving
Time-Fractional Differential Equations* (`arXiv:2303.15458`):

1. **Unconditional waiting-time density and survival bridges** (`sections/method.tex:48-55`):
   bridges `mlDensity` and `mlSurvival` to `ProbabilityTheory.mittagLefflerPDFReal` and
   `ProbabilityTheory.mittagLefflerMeasure` for $0 < \alpha \le 1$ and $d < 0$.
2. **Mittag-Leffler convolution and Volterra-series engine**: establishes continuity, exponential
   growth bounds, dominated convergence, renewal integral equations, and Laplace-domain identities
   for general matrix-weighted Mittag-Leffler Volterra convolution iterates `convIter` and series
   `convSeries`.
3. **Genuine path-space probabilistic representation** (`\label{prob_rep}`,
   `sections/method.tex:30-39`): constructs the product sojourn-time probability measure
   `sojournMeasure` on $\mathbb{R}^{\eta + 1}$ from `ProbabilityTheory.mittagLefflerMeasure`,
   proves that the probability of the exact $\eta$-jump event $\{T_\eta \le t < T_{\eta + 1}\}$
   equals the $\eta$-fold Mittag-Leffler convolution integral `pathSojournProb`, and bridges
   `weightedPathExpectation` to `convIter`.

## Main declarations

- `Papers.arxiv_2303_15458.mlDensity_eq_mittagLefflerPDFReal_of_pos`,
  `Papers.arxiv_2303_15458.mlDensity_nonneg`,
  `Papers.arxiv_2303_15458.mlSurvival_nonneg`,
  `Papers.arxiv_2303_15458.mlSurvival_le_one`,
  `Papers.arxiv_2303_15458.tendsto_mlSurvival_atTop`,
  `Papers.arxiv_2303_15458.integral_mlDensity_Ioc_zero`,
  `Papers.arxiv_2303_15458.integral_mlDensity_Ioi_zero`,
  `Papers.arxiv_2303_15458.integral_mlDensity_Ioi_uncond`,
  `Papers.arxiv_2303_15458.realLaplaceTransform_mlDensity_uncond`: unconditional waiting-time
  density and survival bridges.
- `Papers.arxiv_2303_15458.sojournMeasure`,
  `Papers.arxiv_2303_15458.etaJumpsEvent`,
  `Papers.arxiv_2303_15458.pathJumpProb`,
  `Papers.arxiv_2303_15458.pathWeight`,
  `Papers.arxiv_2303_15458.pathSojournProb`,
  `Papers.arxiv_2303_15458.sojournMeasure_etaJumpsEvent_eq`,
  `Papers.arxiv_2303_15458.weightedPathExpectation`,
  `Papers.arxiv_2303_15458.weightedPathExpectation_succ`: genuine path-space probability
  measures and recursive jump-expectation identities.
-/

public section

open Filter LaplaceTransform Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Nat Real Topology

namespace Papers.arxiv_2303_15458

variable {n : Type*}

/-! ### Section 1: Unconditional Waiting-Time Density and Survival Bridges -/

/-- For $s > 0$, the sojourn density `mlDensity α d s` coincides with the canonical
Mittag-Leffler probability density `mittagLefflerPDFReal α (-d) s` (`sections/method.tex:48`). -/
theorem mlDensity_eq_mittagLefflerPDFReal_of_pos {α d s : ℝ} (hs : 0 < s) :
    mlDensity α d s = mittagLefflerPDFReal α (-d) s := by
  rw [mlDensity_def, mittagLefflerPDFReal_of_pos α (-d) hs, neg_neg]

/-- For $0 < \alpha \le 1$ and $d < 0$, the waiting-time density $f_i(s)$ is non-negative for all
$s > 0$ (`sections/method.tex:48-51`). -/
theorem mlDensity_nonneg {α d s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) (hs : 0 < s) :
    0 ≤ mlDensity α d s := by
  rw [mlDensity_eq_mittagLefflerPDFReal_of_pos hs]
  exact mittagLefflerPDFReal_nonneg hα (neg_pos.mpr hd) s

/-- For $0 < \alpha \le 1$ and $d < 0$, the survival probability $E_\alpha(d t^\alpha)$ is
non-negative for all $t \ge 0$ (`sections/method.tex:53-55`). -/
theorem mlSurvival_nonneg {α d t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) (ht : 0 ≤ t) :
    0 ≤ mlSurvival α d t := by
  rw [mlSurvival_def]
  have hx : 0 ≤ (-d) * t ^ α := mul_nonneg (neg_pos.mpr hd).le (Real.rpow_nonneg ht α)
  have harg : d * t ^ α = -((-d) * t ^ α) := by ring
  rw [harg]
  exact mittagLefflerOne_neg_nonneg hα hx

/-- For $0 < \alpha \le 1$ and $d < 0$, the survival probability satisfies
$E_\alpha(d t^\alpha) \le 1$ for all $t \ge 0$ (`sections/method.tex:53-55`). -/
theorem mlSurvival_le_one {α d t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) (ht : 0 ≤ t) :
    mlSurvival α d t ≤ 1 := by
  rw [mlSurvival_def]
  have hx : 0 ≤ (-d) * t ^ α := mul_nonneg (neg_pos.mpr hd).le (Real.rpow_nonneg ht α)
  have harg : d * t ^ α = -((-d) * t ^ α) := by ring
  rw [harg]
  exact mittagLefflerOne_neg_le_one hα hx

/-- For $0 < \alpha \le 1$ and $d < 0$, the survival function decays to $0$ as $t \to \infty$
(`sections/method.tex:53-55`). -/
theorem tendsto_mlSurvival_atTop {α d : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) :
    Tendsto (mlSurvival α d) atTop (𝓝 0) := by
  have harg : Tendsto (fun t : ℝ ↦ (-d) * t ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα.1).const_mul_atTop (neg_pos.mpr hd)
  refine (tendsto_mittagLefflerOne_neg_atTop hα).comp harg |>.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mlSurvival_def]
  congr 1
  ring

/-- Cumulative distribution integral $\int_0^t f_i(s)\,ds = 1 - E_\alpha(d t^\alpha)$ for all
$t \ge 0$ (`sections/method.tex:48-55`). -/
theorem integral_mlDensity_Ioc_zero {α d t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0)
    (ht : 0 ≤ t) :
    ∫ s in Ioc 0 t, mlDensity α d s = 1 - mlSurvival α d t := by
  have hcongr : ∫ s in Ioc 0 t, mlDensity α d s =
      ∫ s in Ioc 0 t, mittagLefflerPDFReal α (-d) s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ mlDensity_eq_mittagLefflerPDFReal_of_pos hs.1
  rw [hcongr, integral_mittagLefflerPDFReal_Ioc hα (neg_pos.mpr hd) ht, neg_neg, mlSurvival_def]

/-- Total probability normalization $\int_0^\infty f_i(s)\,ds = 1$ (`sections/method.tex:50`). -/
theorem integral_mlDensity_Ioi_zero {α d : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) :
    ∫ s in Ioi 0, mlDensity α d s = 1 := by
  have hcongr : ∫ s in Ioi 0, mlDensity α d s =
      ∫ s in Ioi 0, mittagLefflerPDFReal α (-d) s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ mlDensity_eq_mittagLefflerPDFReal_of_pos hs
  rw [hcongr, integral_mittagLefflerPDFReal_Ioi hα (neg_pos.mpr hd)]

/-- Tail survival probability $\int_t^\infty f_i(s)\,ds = E_\alpha(d t^\alpha)$ for all $t > 0$
(`sections/method.tex:54`). -/
theorem integral_mlDensity_Ioi_uncond {α d t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0)
    (ht : 0 < t) :
    ∫ s in Ioi t, mlDensity α d s = mlSurvival α d t :=
  integral_mlDensity_Ioi hα.1 ht (fun _ hs ↦ mlDensity_nonneg hα hd hs)
    (tendsto_mlSurvival_atTop hα hd)

/-- Unconditional Laplace transform $\mathscr{L}\{f_i\}(s) = \frac{-d}{-d + s^\alpha}$ for all
$s \ge 0$, $0 < \alpha \le 1$, and $d < 0$ (`sections/method.tex:48, 103-107`). -/
theorem realLaplaceTransform_mlDensity_uncond {α d s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0)
    (hs : 0 ≤ s) :
    realLaplaceTransform (mlDensity α d) s = (-d) / (-d + s ^ α) := by
  rw [realLaplaceTransform_def]
  have hcongr : ∫ t in Ioi 0, Real.exp (-s * t) * mlDensity α d t =
      ∫ t in Ioi 0, Real.exp (-s * t) * mittagLefflerPDFReal α (-d) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [mlDensity_eq_mittagLefflerPDFReal_of_pos ht]
  rw [hcongr, integral_exp_neg_mul_mittagLefflerPDFReal hα (neg_pos.mpr hd) hs]

/-! ### Mittag-Leffler Convolution and Volterra-Series Engine -/

lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integrable_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    have hint_s := integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma measurable_indicator_of_continuousOn_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {g : X → ℝ}
    (hg : ContinuousOn g U) :
    Measurable (U.indicator g) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hopen_inter : IsOpen (U ∩ g ⁻¹' V) := by
    rw [continuousOn_iff] at hg
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨W, hW_open, hxW, hW_sub⟩ := hg x hx.1 V hV hx.2
    refine ⟨W ∩ U, ?_, hW_open.inter hU, ⟨hxW, hx.1⟩⟩
    intro y hy
    exact ⟨hy.2, hW_sub ⟨hy.1, hy.2⟩⟩
  by_cases h0 : (0 : ℝ) ∈ V
  · have hpre : U.indicator g ⁻¹' V = (U ∩ g ⁻¹' V) ∪ Uᶜ := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, h0]
    rw [hpre]
    exact hopen_inter.measurableSet.union hU.measurableSet.compl
  · have hpre : U.indicator g ⁻¹' V = U ∩ g ⁻¹' V := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, h0]
    rw [hpre]
    exact hopen_inter.measurableSet

lemma continuous_mlSurvival {α : ℝ} (hα : 0 < α) (d : ℝ) : Continuous (mlSurvival α d) := by
  have hfun : mlSurvival α d = fun t ↦ Real.mittagLefflerOne α (d * t ^ α) := by
    ext t
    exact mlSurvival_def α d t
  rw [hfun]
  exact (Real.contDiff_mittagLefflerOne hα).continuous.comp
    (continuous_const.mul (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα.le))

private lemma continuousOn_mlDensity_Ioi {α : ℝ} (hα : 0 < α) (d : ℝ) :
    ContinuousOn (mlDensity α d) (Ioi 0) :=
  (continuousOn_mittagLefflerPDFReal hα (-d)).congr fun _ hs ↦
    mlDensity_eq_mittagLefflerPDFReal_of_pos hs

private lemma integrableOn_mlDensity_Ioi {α d : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) :
    IntegrableOn (mlDensity α d) (Ioi 0) volume :=
  (integrableOn_mittagLefflerPDFReal hα (neg_pos.mpr hd)).congr_fun
    (fun _ hs ↦ (mlDensity_eq_mittagLefflerPDFReal_of_pos hs).symm) measurableSet_Ioi

private lemma integrableOn_exp_neg_mul_mlDensity {α d s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hd : d < 0) (hs : 0 ≤ s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * mlDensity α d t) (Ioi 0) volume :=
  (integrableOn_exp_neg_mul_mittagLefflerPDFReal hα (neg_pos.mpr hd) hs).congr_fun
    (fun _ ht ↦ by rw [mlDensity_eq_mittagLefflerPDFReal_of_pos ht]) measurableSet_Ioi

lemma integrableOn_exp_neg_mul_of_exp_bound {f : ℝ → ℝ} {C s₀ s : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hbound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (s₀ * t))
    (hs : s₀ < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
  have hint_dom : IntegrableOn (fun t ↦ C * Real.exp (-(s - s₀) * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(s - s₀)) (by linarith) 0).const_mul C
  refine Integrable.mono' hint_dom ?_ ?_
  · exact ((Continuous.continuousOn (by fun_prop)).mul
      (hf.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t) * |f t|
        ≤ Real.exp (-s * t) * (C * Real.exp (s₀ * t)) :=
          mul_le_mul_of_nonneg_left (hbound t ht0) (Real.exp_pos _).le
      _ = C * (Real.exp (-s * t) * Real.exp (s₀ * t)) := by ring
      _ = C * Real.exp (-(s - s₀) * t) := by
          rw [← Real.exp_add]
          congr 2
          ring

lemma integrableOn_mlDensity_mul_comp_sub {α d t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    (hd : d < 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    IntegrableOn (fun s ↦ mlDensity α d s * f (t - s)) (Ioc 0 t) volume := by
  by_cases ht : t ≤ 0
  · rw [Ioc_eq_empty (by linarith)]
    exact integrableOn_empty
  push Not at ht
  have hf_comp : ContinuousOn (fun s ↦ f (t - s)) (Icc 0 t) :=
    hf.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
      simp only [mem_Ici, sub_nonneg]
      exact hs.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_comp
  have hint_dens : IntegrableOn (mlDensity α d) (Ioc 0 t) volume :=
    (integrableOn_mlDensity_Ioi hα hd).mono_set Ioc_subset_Ioi_self
  refine Integrable.mono' (hint_dens.const_mul M) ?_ ?_
  · exact hint_dens.aestronglyMeasurable.mul
      ((hf_comp.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn : 0 ≤ mlDensity α d s := mlDensity_nonneg hα hd hs.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM s (Ioc_subset_Icc_self hs)) hnn

lemma continuousOn_mlConv {α d : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ s in Ioc 0 t, mlDensity α d s * f (t - s)) (Ici 0) := by
  intro t₀ ht₀
  have hrewrite : ∀ t ∈ Ici (0 : ℝ),
      (∫ s in Ioc 0 t, mlDensity α d s * f (t - s)) =
        ∫ s in Ioi (0 : ℝ),
          (Iic t).indicator (fun s ↦ mlDensity α d s * f (t - s)) s := by
    intro t _
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  refine ContinuousWithinAt.congr ?_ hrewrite (hrewrite t₀ ht₀)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (Icc_subset_Ici_self : Icc 0 (t₀ + 1) ⊆ Ici 0))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_refl 0, by linarith [mem_Ici.mp ht₀]⟩)
  have hint_bound : Integrable (fun s ↦ M * mlDensity α d s) (volume.restrict (Ioi 0)) :=
    (integrableOn_mlDensity_Ioi hα hd).const_mul M
  have hmeas : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀,
      AEStronglyMeasurable ((Iic t).indicator (fun s ↦ mlDensity α d s * f (t - s)))
        (volume.restrict (Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t _
    have hind_int : Integrable ((Ioc 0 t).indicator (fun s ↦ mlDensity α d s * f (t - s)))
        volume :=
      (integrableOn_mlDensity_mul_comp_sub hα hd hf).integrable_indicator measurableSet_Ioc
    refine (hind_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs0, hst⟩),
        Set.indicator_of_mem (show s ∈ Iic t from hst)]
    · rw [Set.indicator_of_notMem (show s ∉ Ioc 0 t from fun h ↦ hst h.2),
        Set.indicator_of_notMem (show s ∉ Iic t from hst)]
  have hbound : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀, ∀ᵐ s ∂volume.restrict (Ioi 0),
      ‖(Iic t).indicator (fun s ↦ mlDensity α d s * f (t - s)) s‖ ≤ M * mlDensity α d s := by
    have hlt : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀, t ∈ Icc 0 (t₀ + 1) := by
      have hupper : Iio (t₀ + 1) ∈ 𝓝 t₀ := Iio_mem_nhds (by linarith)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hupper] with t ht1 ht2
      exact ⟨ht1, ht2.le⟩
    filter_upwards [hlt] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn : 0 ≤ mlDensity α d s := mlDensity_nonneg hα hd hs
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (show s ∈ Iic t from hst), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hnn, mul_comm M]
      have hts : t - s ∈ Icc 0 (t₀ + 1) := ⟨sub_nonneg.mpr hst, by linarith [ht.2, mem_Ioi.mp hs]⟩
      exact mul_le_mul_of_nonneg_left (hM (t - s) hts) hnn
    · rw [Set.indicator_of_notMem (show s ∉ Iic t from hst), norm_zero]
      exact mul_nonneg hM0 hnn
  have hlim : ∀ᵐ s ∂volume.restrict (Ioi 0),
      Tendsto (fun t ↦ (Iic t).indicator (fun s ↦ mlDensity α d s * f (t - s)) s)
        (𝓝[Ici (0 : ℝ)] t₀)
        (𝓝 ((Iic t₀).indicator (fun s ↦ mlDensity α d s * f (t₀ - s)) s)) := by
    have hne : ∀ᵐ s ∂volume.restrict (Ioi 0), s ≠ t₀ := by
      have h0 : volume.restrict (Ioi (0 : ℝ)) {t₀} = 0 :=
        le_antisymm ((Measure.le_iff'.mp Measure.restrict_le_self {t₀}).trans_eq
          (measure_singleton t₀)) bot_le
      exact ae_iff.mpr (by simp [h0])
    filter_upwards [hne] with s hsne
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · rw [Set.indicator_of_mem (show s ∈ Iic t₀ from hlt.le)]
      have hmem : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀, s ≤ t := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
        exact ht.le
      have hcont_f : ContinuousAt f (t₀ - s) :=
        hf.continuousAt (Ici_mem_nhds (sub_pos.mpr hlt))
      have htend : Tendsto (fun t ↦ mlDensity α d s * f (t - s)) (𝓝[Ici (0 : ℝ)] t₀)
          (𝓝 (mlDensity α d s * f (t₀ - s))) := by
        refine tendsto_const_nhds.mul ?_
        exact hcont_f.tendsto.comp
          ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine htend.congr' ?_
      filter_upwards [hmem] with t ht
      exact (Set.indicator_of_mem (show s ∈ Iic t from ht)
        (fun s ↦ mlDensity α d s * f (t - s))).symm
    · rw [Set.indicator_of_notMem (show s ∉ Iic t₀ from not_le.mpr hgt)]
      have hnotmem : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] t₀, ¬s ≤ t := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
        exact not_le.mpr ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnotmem] with t ht
      exact (Set.indicator_of_notMem (show s ∉ Iic t from ht)
        (fun s ↦ mlDensity α d s * f (t - s))).symm
  exact tendsto_integral_filter_of_dominated_convergence (fun s ↦ M * mlDensity α d s)
    hmeas hbound hint_bound hlim

lemma abs_mlConv_le {α d C s₀ : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0) (t : ℝ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hC : 0 ≤ C) (hs₀ : 0 ≤ s₀)
    (hbound : ∀ u ≥ 0, |f u| ≤ C * Real.exp (s₀ * u)) :
    |∫ s in Ioc 0 t, mlDensity α d s * f (t - s)| ≤
      C * Real.exp (s₀ * t) * ((-d) / (-d + s₀ ^ α)) := by
  have hint_rhs : IntegrableOn (fun s ↦ C * Real.exp (s₀ * t) *
      (Real.exp (-s₀ * s) * mlDensity α d s)) (Ioc 0 t) volume :=
    ((integrableOn_exp_neg_mul_mlDensity hα hd hs₀).mono_set Ioc_subset_Ioi_self).const_mul _
  have hint_lhs : IntegrableOn (fun s ↦ |mlDensity α d s * f (t - s)|) (Ioc 0 t) volume :=
    (integrableOn_mlDensity_mul_comp_sub hα hd hf).norm
  have hle1 : |∫ s in Ioc 0 t, mlDensity α d s * f (t - s)| ≤
      ∫ s in Ioc 0 t, |mlDensity α d s * f (t - s)| :=
    abs_integral_le_integral_abs
  have hle2 : ∫ s in Ioc 0 t, |mlDensity α d s * f (t - s)| ≤
      ∫ s in Ioc 0 t, C * Real.exp (s₀ * t) * (Real.exp (-s₀ * s) * mlDensity α d s) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun s hs ↦ ?_
    have hnn : 0 ≤ mlDensity α d s := mlDensity_nonneg hα hd hs.1
    rw [abs_mul, abs_of_nonneg hnn]
    calc mlDensity α d s * |f (t - s)|
        ≤ mlDensity α d s * (C * Real.exp (s₀ * (t - s))) :=
          mul_le_mul_of_nonneg_left (hbound (t - s) (sub_nonneg.mpr hs.2)) hnn
      _ = C * Real.exp (s₀ * t) * (Real.exp (-s₀ * s) * mlDensity α d s) := by
          have hexp : Real.exp (s₀ * (t - s)) = Real.exp (s₀ * t) * Real.exp (-s₀ * s) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
  have hle3 : ∫ s in Ioc 0 t, Real.exp (-s₀ * s) * mlDensity α d s ≤
      ∫ s in Ioi 0, Real.exp (-s₀ * s) * mlDensity α d s := by
    refine setIntegral_mono_set (integrableOn_exp_neg_mul_mlDensity hα hd hs₀) ?_
      (Eventually.of_forall Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (mlDensity_nonneg hα hd hs)
  calc |∫ s in Ioc 0 t, mlDensity α d s * f (t - s)|
      ≤ ∫ s in Ioc 0 t, C * Real.exp (s₀ * t) * (Real.exp (-s₀ * s) * mlDensity α d s) :=
        hle1.trans hle2
    _ = C * Real.exp (s₀ * t) * ∫ s in Ioc 0 t, Real.exp (-s₀ * s) * mlDensity α d s :=
        integral_const_mul _ _
    _ ≤ C * Real.exp (s₀ * t) * ∫ s in Ioi 0, Real.exp (-s₀ * s) * mlDensity α d s :=
        mul_le_mul_of_nonneg_left hle3 (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * Real.exp (s₀ * t) * ((-d) / (-d + s₀ ^ α)) := by
        rw [← realLaplaceTransform_def, realLaplaceTransform_mlDensity_uncond hα hd hs₀]

lemma realLaplaceTransform_mlConv {α d C s₀ s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hd : d < 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hs₀ : 0 ≤ s₀)
    (hbound : ∀ u ≥ 0, |f u| ≤ C * Real.exp (s₀ * u)) (hs : s₀ < s) :
    realLaplaceTransform (fun t ↦ ∫ τ in Ioc 0 t, mlDensity α d τ * f (t - τ)) s =
      realLaplaceTransform (mlDensity α d) s * realLaplaceTransform f s := by
  have hs_pos : 0 < s := lt_of_le_of_lt hs₀ hs
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ if p.1 < p.2 then Real.exp (-s * p.2) * mlDensity α d p.1 * f (p.2 - p.1) else 0
  have hint_dens : Integrable (fun τ ↦ Real.exp (-s * τ) * mlDensity α d τ) μ₀ :=
    integrableOn_exp_neg_mul_mlDensity hα hd hs_pos.le
  have hint_f : Integrable (fun u ↦ Real.exp (-s * u) * f u) μ₀ :=
    integrableOn_exp_neg_mul_of_exp_bound hf hbound hs
  have hF_meas : AEStronglyMeasurable F (μ₀.prod μ₀) := by
    let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        Real.exp (-s * p.2) * mlDensity α d p.1 * f (p.2 - p.1)) U := by
      refine ((Continuous.continuousOn (by fun_prop)).mul ?_).mul ?_
      · exact (continuousOn_mlDensity_Ioi hα.1 d).comp continuous_fst.continuousOn fun p hp ↦ hp.1
      · exact hf.comp (continuous_snd.sub continuous_fst).continuousOn fun p hp ↦
          sub_nonneg.mpr hp.2.le
    have hmeas_ind : Measurable
        (U.indicator fun p : ℝ × ℝ ↦ Real.exp (-s * p.2) * mlDensity α d p.1 * f (p.2 - p.1)) :=
      measurable_indicator_of_continuousOn_isOpen hU_open hcont
    refine hmeas_ind.aestronglyMeasurable.congr ?_
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 ∧ 0 < p.2 := by
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      exact hp
    filter_upwards [hae_prod] with p hp
    dsimp only [F]
    by_cases hlt : p.1 < p.2
    · rw [Set.indicator_of_mem (show p ∈ U from ⟨hp.1, hlt⟩)]
      simp [hlt]
    · rw [Set.indicator_of_notMem (show p ∉ U from fun h ↦ hlt h.2)]
      simp [hlt]
  have hF_int : Integrable F (μ₀.prod μ₀) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF_meas.eNorm]
    have hinner : ∀ τ ∈ Ioi (0 : ℝ),
        ∫⁻ t, ‖F (τ, t)‖ₑ ∂μ₀ =
          ‖Real.exp (-s * τ) * mlDensity α d τ‖ₑ * ∫⁻ u, ‖Real.exp (-s * u) * f u‖ₑ ∂μ₀ := by
      intro τ hτ
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      have hind : (fun t ↦ ‖F (τ, t)‖ₑ) =
          (Ioi τ).indicator (fun t ↦ ‖Real.exp (-s * t) * mlDensity α d τ * f (t - τ)‖ₑ) := by
        ext t
        dsimp only [F]
        by_cases hlt : τ < t <;> simp [hlt]
      rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Ioi_inter_Ioi, max_eq_left hτ_pos.le]
      have hmp := measurePreserving_add_right (volume : Measure ℝ) τ
      have hpre : (· + τ) ⁻¹' Ioi τ = Ioi 0 := by
        ext u
        simp
      have hshift : ∫⁻ t in Ioi τ, ‖Real.exp (-s * t) * mlDensity α d τ * f (t - τ)‖ₑ =
          ∫⁻ u in Ioi 0, ‖Real.exp (-s * (u + τ)) * mlDensity α d τ * f u‖ₑ := by
        have h := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight τ)
          (fun t ↦ ‖Real.exp (-s * t) * mlDensity α d τ * f (t - τ)‖ₑ) (Ioi τ)
        rw [hpre] at h
        simpa [add_sub_cancel_right] using h.symm
      rw [hshift]
      have hfac : ∀ u, ‖Real.exp (-s * (u + τ)) * mlDensity α d τ * f u‖ₑ =
          ‖Real.exp (-s * τ) * mlDensity α d τ‖ₑ * ‖Real.exp (-s * u) * f u‖ₑ := by
        intro u
        rw [← eNorm_mul]
        congr 1
        have hexp : Real.exp (-s * (u + τ)) = Real.exp (-s * τ) * Real.exp (-s * u) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      simp_rw [hfac]
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
    have hcongr : ∫⁻ τ, ∫⁻ t, ‖F (τ, t)‖ₑ ∂μ₀ ∂μ₀ =
        ∫⁻ τ, ‖Real.exp (-s * τ) * mlDensity α d τ‖ₑ *
          (∫⁻ u, ‖Real.exp (-s * u) * f u‖ₑ ∂μ₀) ∂μ₀ :=
      setLIntegral_congr_fun measurableSet_Ioi hinner
    rw [hcongr, lintegral_mul_const' _ _ hint_f.2.ne]
    exact ENNReal.mul_lt_top hint_dens.2 hint_f.2
  have hswap := integral_integral_swap (f := fun τ t ↦ F (τ, t)) hF_int
  have hlhs : ∫ t, ∫ τ, F (τ, t) ∂μ₀ ∂μ₀ =
      realLaplaceTransform (fun t ↦ ∫ τ in Ioc 0 t, mlDensity α d τ * f (t - τ)) s := by
    rw [realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hind : (fun τ ↦ F (τ, t)) =
        (Iio t).indicator (fun τ ↦ Real.exp (-s * t) * (mlDensity α d τ * f (t - τ))) := by
      ext τ
      dsimp only [F]
      by_cases hlt : τ < t
      · simp [hlt, mul_assoc]
      · simp [hlt]
    have hIio : Iio t ∩ Ioi 0 = Ioo 0 t := by
      ext x
      simp [and_comm]
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hIio, integral_const_mul, integral_Ioc_eq_integral_Ioo]
  have hrhs : ∫ τ, ∫ t, F (τ, t) ∂μ₀ ∂μ₀ =
      realLaplaceTransform (mlDensity α d) s * realLaplaceTransform f s := by
    have hinner : ∀ τ ∈ Ioi (0 : ℝ),
        ∫ t, F (τ, t) ∂μ₀ =
          (Real.exp (-s * τ) * mlDensity α d τ) * realLaplaceTransform f s := by
      intro τ hτ
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      have hind : (fun t ↦ F (τ, t)) =
          (Ioi τ).indicator (fun t ↦ Real.exp (-s * t) * mlDensity α d τ * f (t - τ)) := by
        ext t
        dsimp only [F]
        by_cases hlt : τ < t <;> simp [hlt]
      rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Ioi_inter_Ioi, max_eq_left hτ_pos.le]
      have hmp := measurePreserving_add_right (volume : Measure ℝ) τ
      have hpre : (· + τ) ⁻¹' Ioi τ = Ioi 0 := by
        ext u
        simp
      have hshift : ∫ t in Ioi τ, Real.exp (-s * t) * mlDensity α d τ * f (t - τ) =
          ∫ u in Ioi 0, Real.exp (-s * (u + τ)) * mlDensity α d τ * f u := by
        have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight τ)
          (fun t ↦ Real.exp (-s * t) * mlDensity α d τ * f (t - τ)) (Ioi τ)
        rw [hpre] at h
        simpa [add_sub_cancel_right] using h.symm
      rw [hshift, realLaplaceTransform_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hexp : Real.exp (-s * (u + τ)) = Real.exp (-s * τ) * Real.exp (-s * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
      ← realLaplaceTransform_def (mlDensity α d) s]
  rw [← hlhs, ← hrhs, hswap]

/-! ### Unified Volterra-Convolution Series Engine -/

section UnifiedEngine

variable [Fintype n]

/-- General $\eta$-step matrix-weighted Mittag-Leffler convolution iterate. -/
noncomputable def convIter (α : ℝ) (A K : Matrix n n ℝ) (v : n → ℝ) : ℕ → ℝ → n → ℝ
  | 0, t, i => mlSurvival α (A i i) t * v i
  | η + 1, t, i =>
    ∫ s in Ioc 0 t, mlDensity α (A i i) s * ∑ l : n, K i l * convIter α A K v η (t - s) l

@[simp]
lemma convIter_zero (α : ℝ) (A K : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) (i : n) :
    convIter α A K v 0 t i = mlSurvival α (A i i) t * v i := by
  rfl

lemma convIter_succ (α : ℝ) (A K : Matrix n n ℝ) (v : n → ℝ) (η : ℕ) (t : ℝ) (i : n) :
    convIter α A K v (η + 1) t i =
      ∫ s in Ioc 0 t, mlDensity α (A i i) s * ∑ l : n, K i l * convIter α A K v η (t - s) l := by
  rfl

/-- Total Volterra-convolution series $\sum_{\eta = 0}^\infty \mathrm{convIter}(\eta)$. -/
noncomputable def convSeries (α : ℝ) (A K : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) (i : n) : ℝ :=
  ∑' η : ℕ, convIter α A K v η t i

lemma convSeries_def (α : ℝ) (A K : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) (i : n) :
    convSeries α A K v t i = ∑' η : ℕ, convIter α A K v η t i := by
  rfl

lemma continuousOn_convIter {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (K : Matrix n n ℝ) (v : n → ℝ) (η : ℕ) (i : n) :
    ContinuousOn (fun t ↦ convIter α A K v η t i) (Ici 0) := by
  induction η generalizing i with
  | zero =>
    exact ((continuous_mlSurvival hα.1 (A i i)).mul continuous_const).continuousOn
  | succ η ih =>
    have hf : ContinuousOn (fun u ↦ ∑ l : n, K i l * convIter α A K v η u l) (Ici 0) :=
      continuousOn_sum_finset Finset.univ fun l _ ↦ continuousOn_const.mul (ih l)
    exact continuousOn_mlConv hα ((hasNegDiag_iff A).mp hA i) hf

lemma exists_conv_dominating_rate {α : ℝ} (hα : 0 < α) (A K : Matrix n n ℝ) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ (∀ i : n, -A i i ≤ s₀ ^ α) ∧
      ∀ i : n, ((-A i i) / (-A i i + s₀ ^ α)) * (∑ l : n, |K i l|) ≤ 1 / 2 := by
  let M_A : ℝ := 1 + ∑ i : n, |A i i|
  let M_K : ℝ := 1 + ∑ i : n, ∑ l : n, |K i l|
  have hMA : 0 < M_A := by
    have hnn : 0 ≤ ∑ i : n, |A i i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hMK : 1 ≤ M_K := by
    have hnn : 0 ≤ ∑ i : n, ∑ l : n, |K i l| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let B : ℝ := 2 * M_A * M_K
  have hB : 0 < B := by positivity
  refine ⟨B ^ α⁻¹, Real.rpow_nonneg hB.le _, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    have hle : |A i i| ≤ ∑ k : n, |A k k| :=
      Finset.single_le_sum (f := fun k ↦ |A k k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hneg : -A i i ≤ M_A := by linarith [neg_le_abs (A i i)]
    nlinarith
  · rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    have hleA : -A i i ≤ M_A := by
      have h1 : |A i i| ≤ ∑ k : n, |A k k| :=
        Finset.single_le_sum (f := fun k ↦ |A k k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [neg_le_abs (A i i)]
    have hleK : ∑ l : n, |K i l| ≤ M_K := by
      have h1 : ∑ l : n, |K i l| ≤ ∑ p : n, ∑ l : n, |K p l| :=
        Finset.single_le_sum (f := fun p ↦ ∑ l : n, |K p l|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith
    by_cases hneg : 0 < -A i i
    · have hden : 0 < -A i i + B := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    · push Not at hneg
      have hden : 0 < -A i i + B := by
        have h1 : |A i i| ≤ ∑ k : n, |A k k| :=
          Finset.single_le_sum (f := fun k ↦ |A k k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 : A i i ≤ M_A := by linarith [le_abs_self (A i i)]
        nlinarith
      have hnonpos : (-A i i) / (-A i i + B) * (∑ l : n, |K i l|) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hneg hden.le)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      linarith

lemma abs_convIter_le {α s₀ : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (K : Matrix n n ℝ)
    (hA : HasNegDiag A) (hs₀ : 0 ≤ s₀)
    (hdom : ∀ i : n, ((-A i i) / (-A i i + s₀ ^ α)) * (∑ l : n, |K i l|) ≤ 1 / 2)
    (v : n → ℝ) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    |convIter α A K v η t i| ≤ (∑ j : n, |v j|) * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t) := by
  let V : ℝ := ∑ j : n, |v j|
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  induction η generalizing t i with
  | zero =>
    rw [convIter_zero, pow_zero, mul_one, abs_mul,
      abs_of_nonneg (mlSurvival_nonneg hα ((hasNegDiag_iff A).mp hA i) ht)]
    have hvi : |v i| ≤ V :=
      Finset.single_le_sum (f := fun j ↦ |v j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    calc mlSurvival α (A i i) t * |v i|
        ≤ 1 * V := mul_le_mul (mlSurvival_le_one hα ((hasNegDiag_iff A).mp hA i) ht) hvi
          (abs_nonneg _) zero_le_one
      _ = V * 1 := by ring
      _ ≤ V * Real.exp (s₀ * t) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hs₀ ht)) hV
  | succ η ih =>
    rw [convIter_succ]
    have hf : ContinuousOn (fun u ↦ ∑ l : n, K i l * convIter α A K v η u l) (Ici 0) :=
      continuousOn_sum_finset Finset.univ fun l _ ↦
        continuousOn_const.mul (continuousOn_convIter hα hA K v η l)
    let R : ℝ := ∑ l : n, |K i l|
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hbound : ∀ u ≥ 0, |∑ l : n, K i l * convIter α A K v η u l| ≤
        (R * (V * (1 / 2 : ℝ) ^ η)) * Real.exp (s₀ * u) := by
      intro u hu
      calc |∑ l : n, K i l * convIter α A K v η u l|
          ≤ ∑ l : n, |K i l * convIter α A K v η u l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : n, |K i l| * (V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * u)) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (ih hu l) (abs_nonneg _)
        _ = (R * (V * (1 / 2 : ℝ) ^ η)) * Real.exp (s₀ * u) := by
            rw [← Finset.sum_mul]
            ring
    have habs := abs_mlConv_le hα ((hasNegDiag_iff A).mp hA i) t hf (by positivity) hs₀ hbound
    calc |∫ s in Ioc 0 t, mlDensity α (A i i) s * ∑ l : n, K i l * convIter α A K v η (t - s) l|
        ≤ (R * (V * (1 / 2 : ℝ) ^ η)) * Real.exp (s₀ * t) *
            ((-A i i) / (-A i i + s₀ ^ α)) := habs
      _ = (V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t)) *
            (((-A i i) / (-A i i + s₀ ^ α)) * R) := by ring
      _ ≤ (V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (hdom i) (by positivity)
      _ = V * (1 / 2 : ℝ) ^ (η + 1) * Real.exp (s₀ * t) := by ring

lemma summable_norm_convIter {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (K : Matrix n n ℝ)
    (hA : HasNegDiag A) (v : n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    Summable fun η : ℕ ↦ ‖convIter α A K v η t i‖ := by
  obtain ⟨s₀, hs₀, _, hdom⟩ := exists_conv_dominating_rate hα.1 A K
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun η ↦ by simpa only [Real.norm_eq_abs] using abs_convIter_le hα K hA hs₀ hdom v η ht i) ?_
  have hgeo : Summable fun η : ℕ ↦ ((∑ j : n, |v j|) * Real.exp (s₀ * t)) * (1 / 2 : ℝ) ^ η :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact hgeo.congr fun η ↦ by ring

lemma abs_convSeries_le {α s₀ : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (K : Matrix n n ℝ)
    (hA : HasNegDiag A) (hs₀ : 0 ≤ s₀)
    (hdom : ∀ i : n, ((-A i i) / (-A i i + s₀ ^ α)) * (∑ l : n, |K i l|) ≤ 1 / 2)
    (v : n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    |convSeries α A K v t i| ≤ (2 * ∑ j : n, |v j|) * Real.exp (s₀ * t) := by
  let V : ℝ := ∑ j : n, |v j|
  have hsum_norm := summable_norm_convIter hα K hA v ht i
  have hsum_geo : Summable fun η : ℕ ↦ V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left V).mul_right _
  calc |convSeries α A K v t i|
      = ‖∑' η : ℕ, convIter α A K v η t i‖ := rfl
    _ ≤ ∑' η : ℕ, ‖convIter α A K v η t i‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' η : ℕ, V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t) :=
        Summable.tsum_le_tsum (fun η ↦ abs_convIter_le hα K hA hs₀ hdom v η ht i) hsum_norm hsum_geo
    _ = V * (∑' η : ℕ, (1 / 2 : ℝ) ^ η) * Real.exp (s₀ * t) := by
        rw [tsum_mul_right, tsum_mul_left]
    _ = (2 * V) * Real.exp (s₀ * t) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

lemma continuousOn_convSeries {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (K : Matrix n n ℝ)
    (hA : HasNegDiag A) (v : n → ℝ) (i : n) :
    ContinuousOn (fun t ↦ convSeries α A K v t i) (Ici 0) := by
  obtain ⟨s₀, hs₀, _, hdom⟩ := exists_conv_dominating_rate hα.1 A K
  let V : ℝ := ∑ j : n, |v j|
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  intro t₀ ht₀
  have hcont_Icc : ContinuousOn (fun t ↦ convSeries α A K v t i) (Icc 0 (t₀ + 1)) := by
    have hcont_unif : Continuous (fun t : Icc (0 : ℝ) (t₀ + 1) ↦ convSeries α A K v t.1 i) := by
      refine continuous_tsum
        (f := fun η (t : Icc (0 : ℝ) (t₀ + 1)) ↦ convIter α A K v η t.1 i)
        (u := fun η ↦ V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * (t₀ + 1))) ?_ ?_ ?_
      · intro η
        exact (continuousOn_convIter hα hA K v η i).comp_continuous continuous_subtype_val
          fun t ↦ t.2.1
      · exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left V).mul_right _
      · intro η t
        rw [Real.norm_eq_abs]
        calc |convIter α A K v η t.1 i|
            ≤ V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t.1) :=
              abs_convIter_le hα K hA hs₀ hdom v η t.2.1 i
          _ ≤ V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * (t₀ + 1)) := by
              gcongr
              exact t.2.2
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_unif
  have hnhds : Icc 0 (t₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] t₀ := by
    have hupper : Iio (t₀ + 1) ∈ 𝓝 t₀ := Iio_mem_nhds (by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hupper] with t ht1 ht2
    exact ⟨ht1, ht2.le⟩
  exact (hcont_Icc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds

lemma convSeries_zero {α : ℝ} (hα : 0 < α) (A K : Matrix n n ℝ) (v : n → ℝ) (i : n) :
    convSeries α A K v 0 i = v i := by
  rw [convSeries_def, tsum_eq_single 0]
  · simp [convIter_zero, mlSurvival_zero hα]
  · intro η hη
    cases η with
    | zero => exact absurd rfl hη
    | succ η => simp [convIter_succ]

lemma convSeries_renewal_eq {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ} (K : Matrix n n ℝ)
    (hA : HasNegDiag A) (v : n → ℝ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    convSeries α A K v t i =
      mlSurvival α (A i i) t * v i +
        ∫ s in Ioc 0 t, mlDensity α (A i i) s * ∑ l : n, K i l * convSeries α A K v (t - s) l := by
  obtain ⟨s₀, hs₀, _, hdom⟩ := exists_conv_dominating_rate hα.1 A K
  have hsum := (summable_norm_convIter hα K hA v ht i).of_norm
  rw [convSeries_def, hsum.tsum_eq_zero_add, convIter_zero]
  congr 1
  let F : ℕ → ℝ → ℝ := fun η s ↦
    mlDensity α (A i i) s * ∑ l : n, K i l * convIter α A K v η (t - s) l
  have hF_int : ∀ η : ℕ, Integrable (F η) (volume.restrict (Ioc 0 t)) := fun η ↦
    integrableOn_mlDensity_mul_comp_sub hα ((hasNegDiag_iff A).mp hA i)
      (continuousOn_sum_finset Finset.univ fun l _ ↦
        continuousOn_const.mul (continuousOn_convIter hα hA K v η l))
  let V : ℝ := ∑ j : n, |v j|
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := ∑ l : n, |K i l|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF_norm : Summable fun η : ℕ ↦ ∫ s in Ioc 0 t, ‖F η s‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (f := fun η ↦ V * (1 / 2 : ℝ) ^ (η + 1) * Real.exp (s₀ * t)) (fun η ↦ ?_) ?_
    · have hf_abs : ContinuousOn (fun u ↦ ∑ l : n, |K i l| * |convIter α A K v η u l|) (Ici 0) :=
        continuousOn_sum_finset Finset.univ fun l _ ↦
          continuousOn_const.mul (continuousOn_convIter hα hA K v η l).abs
      have hbound : ∀ u ≥ 0, |(∑ l : n, |K i l| * |convIter α A K v η u l|)| ≤
          (R * (V * (1 / 2 : ℝ) ^ η)) * Real.exp (s₀ * u) := by
        intro u hu
        have hnn : 0 ≤ ∑ l : n, |K i l| * |convIter α A K v η u l| :=
          Finset.sum_nonneg fun l _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [abs_of_nonneg hnn]
        calc ∑ l : n, |K i l| * |convIter α A K v η u l|
            ≤ ∑ l : n, |K i l| * (V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * u)) :=
              Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (abs_convIter_le hα K hA hs₀ hdom v η hu l) (abs_nonneg _)
          _ = (R * (V * (1 / 2 : ℝ) ^ η)) * Real.exp (s₀ * u) := by
              rw [← Finset.sum_mul]
              ring
      have hle_int : ∫ s in Ioc 0 t, ‖F η s‖ ≤
          ∫ s in Ioc 0 t, mlDensity α (A i i) s *
            ∑ l : n, |K i l| * |convIter α A K v η (t - s) l| := by
        refine setIntegral_mono_on (hF_int η).norm
          (integrableOn_mlDensity_mul_comp_sub hα ((hasNegDiag_iff A).mp hA i) hf_abs)
          measurableSet_Ioc fun s hs ↦ ?_
        have hnn : 0 ≤ mlDensity α (A i i) s :=
          mlDensity_nonneg hα ((hasNegDiag_iff A).mp hA i) hs.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [abs_mul]
      have habs :=
        abs_mlConv_le hα ((hasNegDiag_iff A).mp hA i) t hf_abs (by positivity) hs₀ hbound
      calc ∫ s in Ioc 0 t, ‖F η s‖
          ≤ ∫ s in Ioc 0 t, mlDensity α (A i i) s *
              ∑ l : n, |K i l| * |convIter α A K v η (t - s) l| := hle_int
        _ ≤ |(∫ s in Ioc 0 t, mlDensity α (A i i) s *
              ∑ l : n, |K i l| * |convIter α A K v η (t - s) l|)| := le_abs_self _
        _ ≤ (R * (V * (1 / 2 : ℝ) ^ η)) * Real.exp (s₀ * t) *
              ((-A i i) / (-A i i + s₀ ^ α)) := habs
        _ = (V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t)) *
              (((-A i i) / (-A i i + s₀ ^ α)) * R) := by ring
        _ ≤ (V * (1 / 2 : ℝ) ^ η * Real.exp (s₀ * t)) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (hdom i) (by positivity)
        _ = V * (1 / 2 : ℝ) ^ (η + 1) * Real.exp (s₀ * t) := by ring
    · have hgeo : Summable fun η : ℕ ↦ (V * (1 / 2 : ℝ) * Real.exp (s₀ * t)) * (1 / 2 : ℝ) ^ η :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      exact hgeo.congr fun η ↦ by ring
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_norm
  have hpoint : ∀ s ∈ Ioc 0 t,
      (∑' η : ℕ, F η s) =
        mlDensity α (A i i) s * ∑ l : n, K i l * convSeries α A K v (t - s) l := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    simp_rw [F, tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum fun l _ ↦
      ((summable_norm_convIter hα K hA v hts l).of_norm).mul_left _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tsum_mul_left, convSeries_def]
  have hstep : (∑' η : ℕ, convIter α A K v (η + 1) t i) = ∫ s in Ioc 0 t, ∑' η : ℕ, F η s :=
    htsum.tsum_eq
  rw [hstep]
  exact setIntegral_congr_fun measurableSet_Ioc hpoint

lemma realLaplaceTransform_convSeries_eq {α s₀ s : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (K : Matrix n n ℝ) (hA : HasNegDiag A) (hs₀ : 0 ≤ s₀)
    (hdomA : ∀ i : n, -A i i ≤ s₀ ^ α)
    (hdomK : ∀ i : n, ((-A i i) / (-A i i + s₀ ^ α)) * (∑ l : n, |K i l|) ≤ 1 / 2)
    (v : n → ℝ) (hs : s₀ < s) (i : n) :
    realLaplaceTransform (fun t ↦ convSeries α A K v t i) s =
      realLaplaceTransform (mlSurvival α (A i i)) s * v i +
        realLaplaceTransform (mlDensity α (A i i)) s *
          ∑ l : n, K i l * realLaplaceTransform (fun t ↦ convSeries α A K v t l) s := by
  let V : ℝ := ∑ j : n, |v j|
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := ∑ l : n, |K i l|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hconv_cont : ContinuousOn (fun u ↦ ∑ l : n, K i l * convSeries α A K v u l) (Ici 0) :=
    continuousOn_sum_finset Finset.univ fun l _ ↦
      continuousOn_const.mul (continuousOn_convSeries hα K hA v l)
  have hconv_bound : ∀ u ≥ 0, |∑ l : n, K i l * convSeries α A K v u l| ≤
      (R * (2 * V)) * Real.exp (s₀ * u) := by
    intro u hu
    calc |∑ l : n, K i l * convSeries α A K v u l|
        ≤ ∑ l : n, |K i l * convSeries α A K v u l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : n, |K i l| * ((2 * V) * Real.exp (s₀ * u)) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_convSeries_le hα K hA hs₀ hdomK v hu l)
            (abs_nonneg _)
      _ = (R * (2 * V)) * Real.exp (s₀ * u) := by
          rw [← Finset.sum_mul]
          ring
  have hlap_conv := realLaplaceTransform_mlConv hα ((hasNegDiag_iff A).mp hA i) hconv_cont hs₀
    hconv_bound hs
  have hlap_lin : realLaplaceTransform (fun u ↦ ∑ l : n, K i l * convSeries α A K v u l) s =
      ∑ l : n, K i l * realLaplaceTransform (fun t ↦ convSeries α A K v t l) s := by
    rw [realLaplaceTransform_def]
    have heq : ∫ u in Ioi 0, Real.exp (-s * u) * (∑ l : n, K i l * convSeries α A K v u l) =
        ∫ u in Ioi 0, ∑ l : n, K i l * (Real.exp (-s * u) * convSeries α A K v u l) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq, integral_sum_finset Finset.univ]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, realLaplaceTransform_def]
    · intro l _
      exact (integrableOn_exp_neg_mul_of_exp_bound (continuousOn_convSeries hα K hA v l)
        (fun u hu ↦ abs_convSeries_le hα K hA hs₀ hdomK v hu l) hs).const_mul _
  have hint_surv : IntegrableOn (fun u ↦ Real.exp (-s * u) * (mlSurvival α (A i i) u * v i))
      (Ioi 0) volume :=
    integrableOn_exp_neg_mul_of_exp_bound
      ((continuous_mlSurvival hα.1 (A i i)).mul continuous_const).continuousOn
      (fun u hu ↦ by
        rw [abs_mul, abs_of_nonneg (mlSurvival_nonneg hα ((hasNegDiag_iff A).mp hA i) hu)]
        calc mlSurvival α (A i i) u * |v i|
            ≤ 1 * |v i| :=
              mul_le_mul_of_nonneg_right (mlSurvival_le_one hα ((hasNegDiag_iff A).mp hA i) hu)
                (abs_nonneg _)
          _ = |v i| * 1 := by ring
          _ ≤ |v i| * Real.exp (s₀ * u) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hs₀ hu)) (abs_nonneg _)) hs
  have hint_conv : IntegrableOn (fun u ↦ Real.exp (-s * u) *
      ∫ τ in Ioc 0 u, mlDensity α (A i i) τ *
        ∑ l : n, K i l * convSeries α A K v (u - τ) l) (Ioi 0) volume :=
    integrableOn_exp_neg_mul_of_exp_bound
      (continuousOn_mlConv hα ((hasNegDiag_iff A).mp hA i) hconv_cont)
      (fun u _ ↦ by
        have habs := abs_mlConv_le hα ((hasNegDiag_iff A).mp hA i) u hconv_cont (by positivity) hs₀
          hconv_bound
        have hle1 : (-A i i) / (-A i i + s₀ ^ α) ≤ 1 := by
          have hpos : 0 < -A i i + s₀ ^ α := by
            linarith [neg_pos.mpr ((hasNegDiag_iff A).mp hA i), hdomA i]
          rw [div_le_one hpos]
          linarith [Real.rpow_nonneg hs₀ α]
        exact habs.trans (mul_le_of_le_one_right (by positivity) hle1)) hs
  rw [realLaplaceTransform_def]
  have hcongr : ∫ u in Ioi 0, Real.exp (-s * u) * convSeries α A K v u i =
      ∫ u in Ioi 0, (Real.exp (-s * u) * (mlSurvival α (A i i) u * v i) +
        Real.exp (-s * u) * ∫ τ in Ioc 0 u, mlDensity α (A i i) τ *
          ∑ l : n, K i l * convSeries α A K v (u - τ) l) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [convSeries_renewal_eq hα K hA v (mem_Ioi.mp hu).le i, mul_add]
  have hlap_surv : ∫ u in Ioi 0, Real.exp (-s * u) * (mlSurvival α (A i i) u * v i) =
      realLaplaceTransform (mlSurvival α (A i i)) s * v i := by
    rw [realLaplaceTransform_def, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [hcongr, integral_add hint_surv hint_conv, hlap_surv,
    ← realLaplaceTransform_def (fun u ↦ ∫ τ in Ioc 0 u, mlDensity α (A i i) τ *
      ∑ l : n, K i l * convSeries α A K v (u - τ) l) s,
    hlap_conv, hlap_lin]

lemma convIter_neg_kernel (α : ℝ) (A K : Matrix n n ℝ) (v : n → ℝ) (η : ℕ) (t : ℝ) (i : n) :
    convIter α A (-K) v η t i = (-1 : ℝ) ^ η * convIter α A K v η t i := by
  induction η generalizing t i with
  | zero => simp [convIter_zero]
  | succ η ih =>
    rw [convIter_succ, convIter_succ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hsum : ∑ l : n, (-K) i l * convIter α A (-K) v η (t - s) l =
        (-1 : ℝ) ^ (η + 1) * ∑ l : n, K i l * convIter α A K v η (t - s) l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.neg_apply, ih, pow_succ]
      ring
    rw [hsum]
    ring

end UnifiedEngine

/-! ### Section 3: Genuine Path-Space Probabilistic Formulation -/

/-- Product of independent Mittag-Leffler sojourn-time probability measures along a discrete
trajectory $x = (x_0, x_1, \dots, x_\eta)$ (`\label{prob_rep}`, `sections/method.tex:30-38`). -/
noncomputable def sojournMeasure (α : ℝ) (A : Matrix n n ℝ) {η : ℕ}
    (x : Fin (η + 1) → n) : Measure (Fin (η + 1) → ℝ) :=
  Measure.pi fun k ↦ mittagLefflerMeasure α (-A (x k) (x k))

lemma sojournMeasure_def (α : ℝ) (A : Matrix n n ℝ) {η : ℕ} (x : Fin (η + 1) → n) :
    sojournMeasure α A x = Measure.pi fun k ↦ mittagLefflerMeasure α (-A (x k) (x k)) := by
  rfl

/-- Event $\{T_\eta \le t < T_{\eta + 1}\}$ that exactly $\eta$ jumps occur in $[0, t]$, where
$T_k = \sum_{j < k} S_j$ (`sections/method.tex:32-38`). -/
def etaJumpsEvent (η : ℕ) (t : ℝ) : Set (Fin (η + 1) → ℝ) :=
  {s | (∑ k : Fin η, s k.castSucc) ≤ t ∧ t < ∑ k : Fin (η + 1), s k}

lemma etaJumpsEvent_def (η : ℕ) (t : ℝ) :
    etaJumpsEvent η t = {s | (∑ k : Fin η, s k.castSucc) ≤ t ∧ t < ∑ k : Fin (η + 1), s k} := by
  rfl

@[simp]
lemma mem_etaJumpsEvent_iff (η : ℕ) (t : ℝ) (s : Fin (η + 1) → ℝ) :
    s ∈ etaJumpsEvent η t ↔ (∑ k : Fin η, s k.castSucc) ≤ t ∧ t < ∑ k : Fin (η + 1), s k := by
  rfl

/-- Recursive $\eta$-fold Mittag-Leffler sojourn convolution along a state trajectory $x$. -/
noncomputable def pathSojournProb (α : ℝ) (A : Matrix n n ℝ) :
    ∀ {η : ℕ}, (Fin (η + 1) → n) → ℝ → ℝ
  | 0, x, t => mlSurvival α (A (x 0) (x 0)) t
  | _ + 1, x, t =>
    ∫ s in Ioc 0 t, mlDensity α (A (x 0) (x 0)) s *
      pathSojournProb α A (fun k ↦ x k.succ) (t - s)

@[simp]
lemma pathSojournProb_zero (α : ℝ) (A : Matrix n n ℝ) (x : Fin 1 → n) (t : ℝ) :
    pathSojournProb α A x t = mlSurvival α (A (x 0) (x 0)) t := by
  rfl

lemma pathSojournProb_succ (α : ℝ) (A : Matrix n n ℝ) {η : ℕ} (x : Fin (η + 2) → n) (t : ℝ) :
    pathSojournProb α A x t =
      ∫ s in Ioc 0 t, mlDensity α (A (x 0) (x 0)) s *
        pathSojournProb α A (fun k ↦ x k.succ) (t - s) := by
  rfl

private lemma measurableSet_etaJumpsEvent (η : ℕ) (t : ℝ) : MeasurableSet (etaJumpsEvent η t) := by
  have h1 : Measurable fun s : Fin (η + 1) → ℝ ↦ ∑ k : Fin η, s k.castSucc :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k.castSucc
  have h2 : Measurable fun s : Fin (η + 1) → ℝ ↦ ∑ k : Fin (η + 1), s k :=
    Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)

private lemma continuousOn_pathSojournProb {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) {η : ℕ} (x : Fin (η + 1) → n) :
    ContinuousOn (pathSojournProb α A x) (Ici 0) := by
  induction η with
  | zero =>
    exact (continuous_mlSurvival hα.1 (A (x 0) (x 0))).continuousOn
  | succ η ih =>
    exact continuousOn_mlConv hα ((hasNegDiag_iff A).mp hA (x 0)) (ih fun k ↦ x k.succ)

private lemma sojournMeasure_isProb {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) {η : ℕ} (x : Fin (η + 1) → n) :
    IsProbabilityMeasure (sojournMeasure α A x) := by
  have : ∀ k : Fin (η + 1), IsProbabilityMeasure (mittagLefflerMeasure α (-A (x k) (x k))) :=
    fun k ↦ isProbabilityMeasure_mittagLefflerMeasure hα
      (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x k)))
  rw [sojournMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma sojournMeasure_etaJumpsEvent_eq_zero_of_neg {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (hA : HasNegDiag A) {η : ℕ} (x : Fin (η + 1) → n) {u : ℝ} (hu : u < 0) :
    sojournMeasure α A x (etaJumpsEvent η u) = 0 := by
  have : ∀ k : Fin (η + 1), IsProbabilityMeasure (mittagLefflerMeasure α (-A (x k) (x k))) :=
    fun k ↦ isProbabilityMeasure_mittagLefflerMeasure hα
      (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x k)))
  have hsub : etaJumpsEvent η u ⊆ (Set.pi Set.univ fun _ : Fin (η + 1) ↦ Ioi (0 : ℝ))ᶜ := by
    intro s hs hpos
    have hnn : 0 ≤ ∑ k : Fin η, s k.castSucc :=
      Finset.sum_nonneg fun k _ ↦ (hpos k.castSucc (Set.mem_univ _)).le
    linarith [hs.1]
  have hpi : sojournMeasure α A x (Set.pi Set.univ fun _ : Fin (η + 1) ↦ Ioi (0 : ℝ)) = 1 := by
    rw [sojournMeasure_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := by ext r; simp
    rw [← compl_compl (Ioi (0 : ℝ)), prob_compl_eq_one_sub measurableSet_Ioi.compl, hcompl,
      mittagLefflerMeasure_Iic_zero, tsub_zero]
  have hcompl0 : sojournMeasure α A x (Set.pi Set.univ fun _ : Fin (η + 1) ↦ Ioi (0 : ℝ))ᶜ = 0 := by
    have := sojournMeasure_isProb hα hA x
    rw [prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi), hpi, tsub_self]
  exact measure_mono_null hsub hcompl0

/-- Exact path-space probability identity: under the product Mittag-Leffler sojourn measure
`sojournMeasure α A x`, the probability of the $\eta$-jump event $\{T_\eta \le t < T_{\eta + 1}\}$
equals the $\eta$-fold Mittag-Leffler convolution integral `pathSojournProb α A x t`
(`sections/method.tex:30-39, 43-68`). -/
theorem sojournMeasure_etaJumpsEvent_eq {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) {η : ℕ} (x : Fin (η + 1) → n) {t : ℝ} (ht : 0 ≤ t) :
    (sojournMeasure α A x (etaJumpsEvent η t)).toReal = pathSojournProb α A x t := by
  induction η generalizing t with
  | zero =>
    have : IsProbabilityMeasure (mittagLefflerMeasure α (-A (x 0) (x 0))) :=
      isProbabilityMeasure_mittagLefflerMeasure hα (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x 0)))
    have : ∀ k : Fin 1, IsProbabilityMeasure (mittagLefflerMeasure α (-A (x k) (x k))) :=
      fun k ↦ isProbabilityMeasure_mittagLefflerMeasure hα
        (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x k)))
    have hset : etaJumpsEvent 0 t = Set.pi Set.univ (fun _ : Fin 1 ↦ Ioi t) := by
      ext s
      simp [etaJumpsEvent, ht]
    rw [hset, sojournMeasure_def, Measure.pi_pi, Fin.prod_univ_one,
      mittagLefflerMeasure_Ioi hα (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x 0))) ht,
      ENNReal.toReal_ofReal]
    · rw [pathSojournProb_zero, mlSurvival_def, neg_neg]
    · rw [neg_neg, ← mlSurvival_def]
      exact mlSurvival_nonneg hα ((hasNegDiag_iff A).mp hA (x 0)) ht
  | succ η ih =>
    let μ : Fin (η + 2) → Measure ℝ := fun k ↦ mittagLefflerMeasure α (-A (x k) (x k))
    have : ∀ k : Fin (η + 2), IsProbabilityMeasure (μ k) := fun k ↦
      isProbabilityMeasure_mittagLefflerMeasure hα (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x k)))
    have : IsProbabilityMeasure (sojournMeasure α A (fun k ↦ x k.succ)) :=
      sojournMeasure_isProb hα hA (fun k ↦ x k.succ)
    let μ₀ : Measure ℝ := μ 0
    let μ' : Measure (Fin (η + 1) → ℝ) := sojournMeasure α A (fun k ↦ x k.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (η + 2) ↦ ℝ) 0
    have hmp : MeasurePreserving e (sojournMeasure α A x) (μ₀.prod μ') := by
      have h := measurePreserving_piFinSuccAbove μ 0
      simpa only [sojournMeasure_def, μ, μ₀, μ', Fin.succAbove_zero] using h
    let S : Set (ℝ × (Fin (η + 1) → ℝ)) := e.symm ⁻¹' etaJumpsEvent (η + 1) t
    have hS_meas : MeasurableSet S := e.symm.measurable (measurableSet_etaJumpsEvent (η + 1) t)
    have hmeas_eq : sojournMeasure α A x (etaJumpsEvent (η + 1) t) = (μ₀.prod μ') S := by
      have hpre : e ⁻¹' S = etaJumpsEvent (η + 1) t := by
        ext s
        simp [S]
      rw [← hpre]
      exact hmp.measure_preimage hS_meas.nullMeasurableSet
    have hslice : ∀ s₀ : ℝ, Prod.mk s₀ ⁻¹' S = etaJumpsEvent η (t - s₀) := by
      intro s₀
      ext s'
      have hcons : e.symm (s₀, s') = Fin.cons s₀ s' := by
        ext k
        cases k using Fin.cases with
        | zero => simp [e]
        | succ k => simp [e]
      change e.symm (s₀, s') ∈ etaJumpsEvent (η + 1) t ↔ s' ∈ etaJumpsEvent η (t - s₀)
      rw [hcons, mem_etaJumpsEvent_iff, mem_etaJumpsEvent_iff]
      have h1 : ∑ k : Fin (η + 1), (Fin.cons s₀ s' : Fin (η + 2) → ℝ) k.castSucc =
          s₀ + ∑ k : Fin η, s' k.castSucc := by
        rw [Fin.sum_univ_succ]
        simp
      have h2 : ∑ k : Fin (η + 2), (Fin.cons s₀ s' : Fin (η + 2) → ℝ) k =
          s₀ + ∑ k : Fin (η + 1), s' k := by
        rw [Fin.sum_univ_succ]
        simp
      rw [h1, h2]
      constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
    rw [hmeas_eq, Measure.prod_apply hS_meas]
    let g : ℝ → ℝ := fun s₀ ↦ (μ' (Prod.mk s₀ ⁻¹' S)).toReal
    have hg_meas : Measurable g := (measurable_measure_prodMk_left hS_meas).ennreal_toReal
    have hg_nonneg : ∀ s₀, 0 ≤ g s₀ := fun _ ↦ ENNReal.toReal_nonneg
    have hg_le_one : ∀ s₀, g s₀ ≤ 1 := fun s₀ ↦ by
      dsimp only [g]
      have h1 : μ' (Prod.mk s₀ ⁻¹' S) ≤ 1 := prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have hg_int : Integrable g μ₀ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable ?_
      filter_upwards with s₀
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg s₀)]
      exact hg_le_one s₀
    have hlint_eq : ∫⁻ s₀, μ' (Prod.mk s₀ ⁻¹' S) ∂μ₀ = ENNReal.ofReal (∫ s₀, g s₀ ∂μ₀) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
      refine lintegral_congr fun s₀ ↦ ?_
      exact (ENNReal.ofReal_toReal (measure_ne_top μ' _)).symm
    rw [hlint_eq, ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)]
    rw [integral_mittagLefflerMeasure_eq_setIntegral hα
      (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x 0))) g]
    have hsplit : ∫ s₀ in Ioi (0 : ℝ), g s₀ * mittagLefflerPDFReal α (-A (x 0) (x 0)) s₀ =
        ∫ s₀ in Ioc 0 t, g s₀ * mittagLefflerPDFReal α (-A (x 0) (x 0)) s₀ := by
      have hunion : Ioc 0 t ∪ Ioi t = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi ht
      have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
      have hint_Ioi : IntegrableOn
          (fun s₀ ↦ g s₀ * mittagLefflerPDFReal α (-A (x 0) (x 0)) s₀) (Ioi 0) volume := by
        refine Integrable.mono'
          (integrableOn_mittagLefflerPDFReal hα (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x 0))))
          (hg_meas.aestronglyMeasurable.mul
            (stronglyMeasurable_mittagLefflerPDFReal hα.1 _).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s₀ _
        have hpdf : 0 ≤ mittagLefflerPDFReal α (-A (x 0) (x 0)) s₀ :=
          mittagLefflerPDFReal_nonneg hα (neg_pos.mpr ((hasNegDiag_iff A).mp hA (x 0))) s₀
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg s₀), abs_of_nonneg hpdf]
        exact mul_le_of_le_one_left hpdf (hg_le_one s₀)
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi
        (hint_Ioi.mono_set (by rw [← hunion]; exact subset_union_left))
        (hint_Ioi.mono_set (by rw [← hunion]; exact subset_union_right))]
      have hzero : ∫ s₀ in Ioi t, g s₀ * mittagLefflerPDFReal α (-A (x 0) (x 0)) s₀ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s₀ hs₀ ↦ ?_
        have hneg : t - s₀ < 0 := sub_neg.mpr hs₀
        have hz : μ' (etaJumpsEvent η (t - s₀)) = 0 :=
          sojournMeasure_etaJumpsEvent_eq_zero_of_neg hα hA (fun k ↦ x k.succ) hneg
        dsimp only [g]
        rw [hslice s₀, hz, ENNReal.toReal_zero, zero_mul]
      rw [hzero, add_zero]
    rw [hsplit, pathSojournProb_succ]
    refine setIntegral_congr_fun measurableSet_Ioc fun s₀ hs₀ ↦ ?_
    rw [← mlDensity_eq_mittagLefflerPDFReal_of_pos hs₀.1, mul_comm]
    congr 1
    dsimp only [g]
    rw [hslice s₀]
    exact ih (fun k ↦ x k.succ) (sub_nonneg.mpr hs₀.2)

section PathExpectations

variable [Fintype n] [DecidableEq n]

/-- Embedded Markov-chain transition probability $\prod_{k=0}^{\eta-1} q_{x_k, x_{k+1}}$ along a
state path $x = (x_0, \dots, x_\eta)$ (`sections/method.tex:34-36`). -/
noncomputable def pathJumpProb (A : Matrix n n ℝ) {η : ℕ} (x : Fin (η + 1) → n) : ℝ :=
  ∏ k : Fin η, transitionMatrix A (x k.castSucc) (x k.succ)

lemma pathJumpProb_def (A : Matrix n n ℝ) {η : ℕ} (x : Fin (η + 1) → n) :
    pathJumpProb A x = ∏ k : Fin η, transitionMatrix A (x k.castSucc) (x k.succ) := by
  rfl

/-- Path functional weight $\bigl(\prod_{k=0}^{\eta-1} w_{x_k} g_{x_k, x_{k+1}}\bigr) u_{x_\eta}$
for a diagonal weight vector $w$ (`\label{prob_rep}`, `sections/method.tex:36`). -/
noncomputable def pathWeight (w : n → ℝ) (A : Matrix n n ℝ) {η : ℕ} (x : Fin (η + 1) → n)
    (u : n → ℝ) : ℝ :=
  (∏ k : Fin η, w (x k.castSucc) * signMatrix A (x k.castSucc) (x k.succ)) * u (x (Fin.last η))

omit [Fintype n] in
lemma pathWeight_def (w : n → ℝ) (A : Matrix n n ℝ) {η : ℕ} (x : Fin (η + 1) → n) (u : n → ℝ) :
    pathWeight w A x u =
      (∏ k : Fin η, w (x k.castSucc) * signMatrix A (x k.castSucc) (x k.succ)) *
        u (x (Fin.last η)) := by
  rfl

lemma convIter_eq_sum_path {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (K : Matrix n n ℝ) (v : n → ℝ) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    convIter α A K v η t i =
      ∑ x : {x : Fin (η + 1) → n // x 0 = i},
        (∏ k : Fin η, K (x.1 k.castSucc) (x.1 k.succ)) * v (x.1 (Fin.last η)) *
          pathSojournProb α A x.1 t := by
  induction η generalizing t i with
  | zero =>
    let x₀ : {x : Fin 1 → n // x 0 = i} := ⟨fun _ ↦ i, rfl⟩
    have huniv : (Finset.univ : Finset {x : Fin 1 → n // x 0 = i}) = {x₀} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      ext k
      rw [Fin.eq_zero k]
      exact y.2
    rw [huniv, Finset.sum_singleton]
    simp [convIter_zero, x₀, mul_comm]
  | succ η ih =>
    rw [convIter_succ]
    let e : {x : Fin (η + 2) → n // x 0 = i} ≃ Σ l : n, {y : Fin (η + 1) → n // y 0 = l} :=
      { toFun := fun x ↦ ⟨x.1 1, ⟨fun k ↦ x.1 k.succ, rfl⟩⟩
        invFun := fun p ↦ ⟨Fin.cons i p.2.1, rfl⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          ext k
          cases k using Fin.cases with
          | zero => exact x.2.symm
          | succ k => rfl
        right_inv := fun p ↦ by
          rcases p with ⟨l, ⟨y, hy⟩⟩
          subst hy
          rfl }
    have hsum_eq :
        (∑ x : {x : Fin (η + 2) → n // x 0 = i},
          (∏ k : Fin (η + 1), K (x.1 k.castSucc) (x.1 k.succ)) * v (x.1 (Fin.last (η + 1))) *
            pathSojournProb α A x.1 t) =
        ∑ l : n, ∑ y : {y : Fin (η + 1) → n // y 0 = l},
          (K i l * (∏ k : Fin η, K (y.1 k.castSucc) (y.1 k.succ))) * v (y.1 (Fin.last η)) *
            ∫ s in Ioc 0 t, mlDensity α (A i i) s * pathSojournProb α A y.1 (t - s) := by
      rw [Fintype.sum_equiv e _ (fun p ↦
        (K i p.1 * (∏ k : Fin η, K (p.2.1 k.castSucc) (p.2.1 k.succ))) * v (p.2.1 (Fin.last η)) *
          ∫ s in Ioc 0 t, mlDensity α (A i i) s * pathSojournProb α A p.2.1 (t - s)),
        Fintype.sum_sigma]
      intro x
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, pathSojournProb_succ, Fin.castSucc_zero,
        x.2, Fin.succ_castSucc, Fin.succ_last]
      rfl
    rw [hsum_eq]
    have hpull : ∀ l : n,
        (∑ y : {y : Fin (η + 1) → n // y 0 = l},
          (K i l * (∏ k : Fin η, K (y.1 k.castSucc) (y.1 k.succ))) * v (y.1 (Fin.last η)) *
            ∫ s in Ioc 0 t, mlDensity α (A i i) s * pathSojournProb α A y.1 (t - s)) =
        ∫ s in Ioc 0 t, mlDensity α (A i i) s * (K i l * convIter α A K v η (t - s) l) := by
      intro l
      have hterm : ∀ y : {y : Fin (η + 1) → n // y 0 = l},
          (K i l * (∏ k : Fin η, K (y.1 k.castSucc) (y.1 k.succ))) * v (y.1 (Fin.last η)) *
              ∫ s in Ioc 0 t, mlDensity α (A i i) s * pathSojournProb α A y.1 (t - s) =
            ∫ s in Ioc 0 t,
              ((K i l * (∏ k : Fin η, K (y.1 k.castSucc) (y.1 k.succ))) * v (y.1 (Fin.last η))) *
                (mlDensity α (A i i) s * pathSojournProb α A y.1 (t - s)) :=
        fun y ↦ (integral_const_mul _ _).symm
      simp_rw [hterm]
      rw [← integral_sum_finset Finset.univ]
      · refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [ih (sub_nonneg.mpr hs.2) l, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      · intro y _
        exact (integrableOn_mlDensity_mul_comp_sub hα ((hasNegDiag_iff A).mp hA i)
          (continuousOn_pathSojournProb hα hA y.1)).const_mul _
    simp_rw [hpull]
    rw [← integral_sum_finset Finset.univ]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Finset.mul_sum]
    · intro l _
      exact integrableOn_mlDensity_mul_comp_sub hα ((hasNegDiag_iff A).mp hA i)
        (continuousOn_const.mul (continuousOn_convIter hα hA K v η l))

/-- Genuine path-space expectation of the $\eta$-jump weighted functional over all trajectories
starting at state $i$, under the product Mittag-Leffler sojourn probability measure
`sojournMeasure` (`\label{prob_rep}`, `sections/method.tex:36`). -/
noncomputable def weightedPathExpectation (α : ℝ) (A : Matrix n n ℝ) (w u : n → ℝ) (η : ℕ)
    (t : ℝ) (i : n) : ℝ :=
  ∑ x : {x : Fin (η + 1) → n // x 0 = i},
    pathWeight w A x.1 u * pathJumpProb A x.1 *
      (sojournMeasure α A x.1 (etaJumpsEvent η t)).toReal

lemma weightedPathExpectation_def (α : ℝ) (A : Matrix n n ℝ) (w u : n → ℝ) (η : ℕ)
    (t : ℝ) (i : n) :
    weightedPathExpectation α A w u η t i =
      ∑ x : {x : Fin (η + 1) → n // x 0 = i},
        pathWeight w A x.1 u * pathJumpProb A x.1 *
          (sojournMeasure α A x.1 (etaJumpsEvent η t)).toReal := by
  rfl

/-- Bridge theorem identifying the genuine path-space expectation `weightedPathExpectation` with
the $\eta$-step Volterra convolution iterate for kernel $K_{il} = w_i g_{il} q_{il}$
(`sections/method.tex:36, 69-88`). -/
lemma weightedPathExpectation_eq_convIter {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1)
    {A : Matrix n n ℝ} (hA : HasNegDiag A) (w u : n → ℝ) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    weightedPathExpectation α A w u η t i =
      convIter α A (Matrix.of fun r c ↦ w r * signMatrix A r c * transitionMatrix A r c)
        u η t i := by
  rw [weightedPathExpectation_def, convIter_eq_sum_path hα hA _ u η ht i]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sojournMeasure_etaJumpsEvent_eq hα hA x.1 ht, pathWeight_def, pathJumpProb_def]
  have hprod : (∏ k : Fin η, w (x.1 k.castSucc) * signMatrix A (x.1 k.castSucc) (x.1 k.succ)) *
      (∏ k : Fin η, transitionMatrix A (x.1 k.castSucc) (x.1 k.succ)) =
      ∏ k : Fin η, (w (x.1 k.castSucc) * signMatrix A (x.1 k.castSucc) (x.1 k.succ) *
        transitionMatrix A (x.1 k.castSucc) (x.1 k.succ)) :=
    (Finset.prod_mul_distrib).symm
  simp only [Matrix.of_apply]
  rw [← hprod]
  ring

/-- Recursive integral identity for `weightedPathExpectation`: the $(\eta + 1)$-jump path-space
expectation equals the Mittag-Leffler waiting-time convolution of the $\eta$-jump expectation
weighted by $w_i g_{il} q_{il}$ (`sections/method.tex:70-88`). -/
theorem weightedPathExpectation_succ {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) {A : Matrix n n ℝ}
    (hA : HasNegDiag A) (w u : n → ℝ) (η : ℕ) {t : ℝ} (ht : 0 ≤ t) (i : n) :
    weightedPathExpectation α A w u (η + 1) t i =
      ∫ s in Ioc 0 t, mlDensity α (A i i) s *
        ∑ l : n, (w i * signMatrix A i l * transitionMatrix A i l) *
          weightedPathExpectation α A w u η (t - s) l := by
  rw [weightedPathExpectation_eq_convIter hα hA w u (η + 1) ht i, convIter_succ]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [weightedPathExpectation_eq_convIter hα hA w u η (sub_nonneg.mpr hs.2) l]
  rfl

end PathExpectations

end Papers.arxiv_2303_15458
