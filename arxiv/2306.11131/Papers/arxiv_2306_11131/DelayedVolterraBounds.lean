module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
   Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
   arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_11131.DelayedVolterraDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2306_11131.DelayedVolterraWellPosed
import Papers.arxiv_2306_11131.SingularGronwall

/-!
# Global A Priori $L^p$ Bounds and Sharpness for Delayed Weakly Singular Volterra Equations

This module proves the global a priori $L^p([-h, T]; E)$ trajectory bound `(4.7)` (`\label{eq8}`)
of Theorem 4.1 (`\label{t4}`) in Javad A. Asadzade, Jasarat J. Gasimov, and Nazim I. Mahmudov,
*Delayed Gronwall inequality with weakly singular kernel* (`arXiv:2306.11131v1`), across all
$p \ge 1$, together with a sharpness counterexample showing that the multiplicative constant $K$
must multiply $\|\zeta\|_{L^p(-h, T)}$ as well as $1 + \|d(\upsilon, \upsilon_0)\|_{L^p(0, T)}$.

## Main declarations

* `delayedVolterraSolution_lp_le_of_generator`, `delayedVolterraSolution_lp_le`: global a priori
  $L^p([-h, T]; E)$ trajectory bound `(4.7)` (`\label{eq8}`) across all $p \ge 1$.
* `not_delayedVolterraSolution_lp_le_unit_zeta`: explicit counterexample on $E = U = \mathbb{R}$
  showing that
  $\|\xi\|_{L^p(-h, T)} \le \|\zeta\|_{L^p(-h, T)} + K(1 + \|d(\upsilon, \upsilon_0)\|_{L^p(0, T)})$
  fails for every $K > 0$ when $\zeta$ is scaled by a large constant.
* `delayedVolterraSolution_lp_le_witness`: unconditional non-degenerate joint-hypothesis witness
  for `delayedVolterraSolution_lp_le`.

## Source correspondence

* Section 4, Theorem 4.1 (`\label{t4}`, `main.tex:319-324`):
  `delayedVolterraSolution_lp_le` and `not_delayedVolterraSolution_lp_le_unit_zeta`.

## Formalization notes

* In Theorem 4.1, Eq. `(4.7)` (`\label{eq8}`, `main.tex:323`), the printed inequality writes
  $\|\xi\|_p \le \|\zeta\|_p + K(1 + \|d(\upsilon, \upsilon_0)\|_{L^p(0, T)})$ without a
  multiplicative constant in front of $\|\zeta\|_p$; for $\kappa(t, s, x, y, u) = x$ and
  constant $\zeta(t) = M$, $\|\xi\|_p \ge (413/128)^{1/3} M > M$ as $M \to \infty$,
  so $K$ must also multiply $\|\zeta\|_p$.
-/

public section

namespace Papers.arxiv_2306_11131

open MeasureTheory
open scoped ENNReal

/-! ### Section 4: Global A Priori $L^p([-h, T]; E)$ Trajectory Bound `(4.7)` -/

section AprioriBounds

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]

omit [NormedSpace ℝ E] [MetricSpace U] [MeasurableSpace U]
  [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U] in
private lemma integral_rpow_nonneg {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) (f : α → F) (s : ℝ) :
    0 ≤ (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

omit [NormedSpace ℝ E] [MetricSpace U] [MeasurableSpace U]
  [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U] in
private lemma eLpNorm_eq_ofReal_integral_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    eLpNorm f (ENNReal.ofReal s) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs0.le, one_div]

omit [NormedSpace ℝ E] [MetricSpace U] [MeasurableSpace U]
  [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U] in
private lemma integral_rpow_le_of_eLpNorm_le_measure {α β F G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ₁ : Measure α} {μ₂ : Measure β} {f : α → F} {g : β → G} {s c : ℝ}
    (hs : 1 ≤ s) (hc : 0 ≤ c)
    (hf : MemLp f (ENNReal.ofReal s) μ₁) (hg : MemLp g (ENNReal.ofReal s) μ₂)
    (hle : eLpNorm f (ENNReal.ofReal s) μ₁ ≤ ENNReal.ofReal c * eLpNorm g (ENNReal.ofReal s) μ₂) :
    (∫ x, ‖f x‖ ^ s ∂μ₁) ^ (1 / s) ≤ c * (∫ y, ‖g y‖ ^ s ∂μ₂) ^ (1 / s) := by
  rw [eLpNorm_eq_ofReal_integral_rpow hs hf, eLpNorm_eq_ofReal_integral_rpow hs hg,
    ← ENNReal.ofReal_mul hc] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_rpow_nonneg μ₂ g s))).mp hle

omit [NormedSpace ℝ E] [MetricSpace U] [MeasurableSpace U]
  [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U] in
private lemma memLp_and_eLpNorm_shift_le {F : Type*} [NormedAddCommGroup F]
    {p h a b : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) {z : ℝ → F}
    (hz : MemLp z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) b))) :
    MemLp (fun s ↦ z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) ∧
      eLpNorm (fun s ↦ z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) ≤
        eLpNorm z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) b)) := by
  let Z : ℝ → F := (Set.Icc (-h) b).indicator z
  have hZ : MemLp Z (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hz
  have hmp : MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
  have hZ_shift : MemLp (fun s ↦ Z (s - h)) (ENNReal.ofReal p) volume :=
    hZ.comp_measurePreserving hmp
  have hae : (fun s ↦ Z (s - h)) =ᵐ[volume.restrict (Set.Ioo a b)] fun s ↦ z (s - h) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hmem : s - h ∈ Set.Icc (-h) b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact Set.indicator_of_mem hmem z
  refine ⟨(hZ_shift.mono_measure Measure.restrict_le_self).ae_eq hae, ?_⟩
  calc eLpNorm (fun s ↦ z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b))
      = eLpNorm (fun s ↦ Z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) :=
        eLpNorm_congr_ae hae.symm
    _ ≤ eLpNorm (fun s ↦ Z (s - h)) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm Z (ENNReal.ofReal p) volume :=
        eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable hmp
    _ = eLpNorm z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) b)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet

private lemma delayedVolterraSolution_step_lp_bound
    {ν p q r h a b T C_L : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T) (hCL0 : 0 ≤ C_L)
    (hθ : 2 * C_L * ((b - a) ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ 1 / 2)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hL₀_q : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hL_mul : ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
        MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
        (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p))
    (hζ : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)))
    (hυ : MemControlLp u₀ p T υ)
    (hξ : IsDelayedVolterraSolution ν p h b κ ζ υ ξ) :
    let C_T : ℝ := (T ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r)
    let N_L₀ : ℝ := (∫ s in Set.Ioo 0 T, |L₀ s| ^ q) ^ (1 / q)
    (∫ t in Set.Icc (-h) b, ‖ξ t‖ ^ p) ^ (1 / p) ≤
      2 * (1 + 2 * C_T * C_L) * (∫ t in Set.Icc (-h) a, ‖ξ t‖ ^ p) ^ (1 / p) +
        2 * (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) +
        4 * C_T * N_L₀ +
        4 * C_T * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
  intro C_T N_L₀
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  let μa : Measure ℝ := volume.restrict (Set.Icc (-h) a)
  let μb : Measure ℝ := volume.restrict (Set.Icc (-h) b)
  let μstep : Measure ℝ := volume.restrict (Set.Ioo a b)
  let μT : Measure ℝ := volume.restrict (Set.Icc (-h) T)
  have hb0 : 0 < b := ha.trans_lt hab
  have hT0 : 0 < T := hb0.trans_le hbT
  have hsub_ab : Set.Icc (-h) a ⊆ Set.Icc (-h) b := Set.Icc_subset_Icc_right hab.le
  have hsub_step_b : Set.Ioo a b ⊆ Set.Icc (-h) b := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have hsub_step_0b : Set.Ioo a b ⊆ Set.Ioo 0 b := Set.Ioo_subset_Ioo_left ha
  have hsub_bT : Set.Icc (-h) b ⊆ Set.Icc (-h) T := Set.Icc_subset_Icc_right hbT
  have hξ_a : MemLp ξ pE μa := hξ.memLp.mono_measure (Measure.restrict_mono hsub_ab le_rfl)
  have hξ_step : MemLp ξ pE μstep :=
    hξ.memLp.mono_measure (Measure.restrict_mono hsub_step_b le_rfl)
  have hζ_step : MemLp ζ pE μstep :=
    hζ.mono_measure (Measure.restrict_mono (hsub_step_b.trans hsub_bT) le_rfl)
  obtain ⟨hae_int, hmem_I_0b, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp hq hpqr
    hh hb0 hbT hCL0 hG hL₀_q hL_mul hυ hξ.memLp
  have hmem_I_step : MemLp (delayedVolterraIntegral ν h κ υ ξ) pE μstep :=
    hmem_I_0b.mono_measure (Measure.restrict_mono hsub_step_0b le_rfl)
  obtain ⟨hυ_meas, hυ_lp⟩ := memControlLp_iff.mp hυ
  have hα_pos : 0 < 1 - r * (1 - ν) := by linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
  have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
  -- Split `(0, t) = (0, a) ∪ (a, t)` for `t ∈ (a, b)`:
  let Kfull : ℝ × ℝ → E := fun w ↦ κ w.1 w.2 (ξ w.2) (ξ (w.2 - h)) (υ w.2)
  let Kpre : ℝ × ℝ → E := {w : ℝ × ℝ | w.2 < a}.indicator Kfull
  have hsub_0b : Set.Ioo 0 b ⊆ Set.Icc (-h) b := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hKfull_meas : AEStronglyMeasurable Kfull (volume.restrict (volterraSimplex b)) :=
    aestronglyMeasurable_generator_comp_simplex hh hbT hG
      (hξ.memLp.mono_measure (Measure.restrict_mono hsub_0b le_rfl)).aestronglyMeasurable
      hξ.memLp.aestronglyMeasurable
      (hυ_meas.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hbT) le_rfl))
  have hKpre_meas : AEStronglyMeasurable Kpre (volume.restrict (volterraSimplex b)) :=
    hKfull_meas.indicator (measurableSet_lt measurable_snd measurable_const)
  let gpre : ℝ → ℝ := (Set.Ioo 0 a).indicator fun s ↦ ‖ξ s‖ + ‖ξ (s - h)‖ + dist (υ s) u₀
  have hsub_0a_a : Set.Ioo 0 a ⊆ Set.Icc (-h) a := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hsub_0a_T : Set.Ioo 0 a ⊆ Set.Ioo 0 T :=
    Set.Ioo_subset_Ioo_right (hab.le.trans hbT)
  have hξ_0a : MemLp ξ pE (volume.restrict (Set.Ioo 0 a)) :=
    hξ_a.mono_measure (Measure.restrict_mono hsub_0a_a le_rfl)
  have hξh_0a : MemLp (fun s ↦ ξ (s - h)) pE (volume.restrict (Set.Ioo 0 a)) := by
    let Z : ℝ → E := (Set.Icc (-h) a).indicator ξ
    have hZ : MemLp Z pE volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hξ_a
    have hmp : MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
    refine ((hZ.comp_measurePreserving hmp).mono_measure Measure.restrict_le_self).ae_eq ?_
    filter_upwards [ae_restrict_mem (s := Set.Ioo 0 a) measurableSet_Ioo] with s hs
    exact Set.indicator_of_mem (s := Set.Icc (-h) a)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
  have hυ_0a : MemLp (fun s ↦ dist (υ s) u₀) pE (volume.restrict (Set.Ioo 0 a)) :=
    hυ_lp.mono_measure (Measure.restrict_mono hsub_0a_T le_rfl)
  have hgpre_0b : MemLp gpre pE (volume.restrict (Set.Ioo 0 b)) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      ((hξ_0a.norm.add hξh_0a.norm).add hυ_0a)).mono_measure Measure.restrict_le_self
  obtain ⟨hLgpre_0b, hLgpre_bound⟩ := hL_mul (Set.Ioo_subset_Ioo_right hbT) hgpre_0b
  let φpre : ℝ → ℝ := (Set.Ioo 0 a).indicator L₀ + fun s ↦ L s * gpre s
  have hL₀_0b : MemLp ((Set.Ioo 0 a).indicator L₀) (ENNReal.ofReal q)
      (volume.restrict (Set.Ioo 0 b)) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      (hL₀_q.mono_measure (Measure.restrict_mono hsub_0a_T le_rfl))).mono_measure
      Measure.restrict_le_self
  have hφpre_0b : MemLp φpre (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 b)) :=
    hL₀_0b.add hLgpre_0b
  have hdom_pre : ∀ t ∈ Set.Ioo (0 : ℝ) (0 + b), ∀ s ∈ Set.Ioo 0 t,
      ‖Kpre (t, s)‖ ≤ φpre s := by
    intro t ht s hs
    by_cases hsa : s < a
    · have hmem_s : (t, s) ∈ {w : ℝ × ℝ | w.2 < a} := hsa
      have hmem_0a : s ∈ Set.Ioo 0 a := ⟨hs.1, hsa⟩
      dsimp [Kpre]
      rw [Set.indicator_of_mem hmem_s]
      dsimp [φpre, Kfull, gpre]
      rw [Set.indicator_of_mem hmem_0a, Set.indicator_of_mem hmem_0a]
      exact hG.norm_le (mem_volterraSimplex_iff.mpr ⟨hs.1.le, hs.2, by linarith [ht.2]⟩)
        (ξ s) (ξ (s - h)) (υ s)
    · have hnot_s : (t, s) ∉ {w : ℝ × ℝ | w.2 < a} := hsa
      have hnot_0a : s ∉ Set.Ioo 0 a := fun hm ↦ hsa hm.2
      dsimp [Kpre]
      rw [Set.indicator_of_notMem hnot_s, norm_zero]
      dsimp [φpre, gpre]
      rw [Set.indicator_of_notMem hnot_0a, Set.indicator_of_notMem hnot_0a,
        mul_zero, add_zero]
  obtain ⟨-, hmem_S_pre, hbound_S_pre⟩ :=
    volterraSlice_memLp_and_bound hν hr1 hr2 hp hq hpqr le_rfl hb0 (by linarith)
      hKpre_meas hφpre_0b hdom_pre
  rw [zero_add] at hmem_S_pre hbound_S_pre
  -- Second slice on `(a, t)` for `t ∈ (a, b)`:
  let gpost : ℝ → ℝ := fun s ↦ ‖ξ s‖ + ‖ξ (s - h)‖ + dist (υ s) u₀
  have hξh_step : MemLp (fun s ↦ ξ (s - h)) pE μstep := by
    let Z : ℝ → E := (Set.Icc (-h) b).indicator ξ
    have hZ : MemLp Z pE volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hξ.memLp
    have hmp : MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
    refine ((hZ.comp_measurePreserving hmp).mono_measure Measure.restrict_le_self).ae_eq ?_
    filter_upwards [ae_restrict_mem (s := Set.Ioo a b) measurableSet_Ioo] with s hs
    exact Set.indicator_of_mem (s := Set.Icc (-h) b)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
  have hυ_step : MemLp (fun s ↦ dist (υ s) u₀) pE μstep :=
    hυ_lp.mono_measure
      (Measure.restrict_mono (hsub_step_0b.trans (Set.Ioo_subset_Ioo_right hbT)) le_rfl)
  obtain ⟨hLgpost_step, hLgpost_bound⟩ := hL_mul
    (hsub_step_0b.trans (Set.Ioo_subset_Ioo_right hbT))
    ((hξ_step.norm.add hξh_step.norm).add hυ_step)
  let φpost : ℝ → ℝ := fun s ↦ L₀ s + L s * gpost s
  have hL₀_step : MemLp L₀ (ENNReal.ofReal q) μstep :=
    hL₀_q.mono_measure (Measure.restrict_mono
      (hsub_step_0b.trans (Set.Ioo_subset_Ioo_right hbT)) le_rfl)
  have hφpost_step : MemLp φpost (ENNReal.ofReal q) μstep := hL₀_step.add hLgpost_step
  have hdom_post : ∀ t ∈ Set.Ioo a (a + (b - a)), ∀ s ∈ Set.Ioo a t,
      ‖Kfull (t, s)‖ ≤ φpost s := fun t ht s hs ↦
    hG.norm_le (mem_volterraSimplex_iff.mpr ⟨ha.trans hs.1.le, hs.2, by linarith [ht.2]⟩)
      (ξ s) (ξ (s - h)) (υ s)
  obtain ⟨-, hmem_S_post, hbound_S_post⟩ :=
    volterraSlice_memLp_and_bound hν hr1 hr2 hp hq hpqr ha (sub_pos.mpr hab) le_rfl
      hKfull_meas hφpost_step hdom_post
  rw [add_sub_cancel] at hmem_S_post hbound_S_post
  -- Pointwise norm bound on `μstep`:
  let S_pre : ℝ → E := fun t ↦ ∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - ν)) • Kpre (t, s)
  let S_post : ℝ → E := fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • Kfull (t, s)
  have hae_step_norm : ∀ᵐ t ∂μstep,
      ‖ξ t‖ ≤ ‖ζ t‖ + (‖S_pre t‖ + ‖S_post t‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono (hsub_step_0b.trans Set.Ioo_subset_Icc_self) le_rfl)
        hξ.ae_eq_nonneg,
      ae_mono (Measure.restrict_mono hsub_step_0b le_rfl) hae_int] with t ht hξt hint_t
    rw [hξt]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [delayedVolterraIntegral_def]
    have hunion_ae : (Set.Ioo 0 a ∪ Set.Ioo a t : Set ℝ) =ᵐ[volume] Set.Ioo 0 t := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp
      · rw [← Set.Ioo_union_Ico_eq_Ioo ha_pos ht.1.le]
        refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ico
        rfl
    have hdisj : Disjoint (Set.Ioo 0 a) (Set.Ioo a t) :=
      Set.disjoint_left.mpr fun _ hs₁ hs₂ ↦ hs₁.2.not_gt hs₂.1
    rw [← Measure.restrict_congr_set hunion_ae,
      setIntegral_union hdisj measurableSet_Ioo
        (hint_t.mono_set fun _ hs ↦ ⟨hs.1, hs.2.trans ht.1⟩)
        (hint_t.mono_set (Set.Ioo_subset_Ioo_left ha))]
    have hpre_eq : (∫ s in Set.Ioo 0 a, (t - s) ^ (-(1 - ν)) • Kfull (t, s)) = S_pre t := by
      have hint_pre1 :
          IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • Kpre (t, s)) (Set.Ioo 0 a) volume :=
        (hint_t.mono_set (Set.Ioo_subset_Ioo_right ht.1.le)).congr_fun
          (fun s hs ↦ by
            dsimp [Kpre]
            rw [Set.indicator_of_mem (s := {w : ℝ × ℝ | w.2 < a}) hs.2])
          measurableSet_Ioo
      have hint_pre2 :
          IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • Kpre (t, s)) (Set.Ioo a t) volume :=
        (integrableOn_zero : IntegrableOn (0 : ℝ → E) (Set.Ioo a t) volume).congr_fun
          (fun s hs ↦ by
            dsimp [Kpre]
            rw [Set.indicator_of_notMem (s := {w : ℝ × ℝ | w.2 < a}) hs.1.not_gt, smul_zero])
          measurableSet_Ioo
      have hzero_pre2 : ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • Kpre (t, s) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          dsimp [Kpre]
          rw [Set.indicator_of_notMem (s := {w : ℝ × ℝ | w.2 < a}) hs.1.not_gt, smul_zero]
      dsimp [S_pre]
      rw [← Measure.restrict_congr_set hunion_ae,
        setIntegral_union hdisj measurableSet_Ioo hint_pre1 hint_pre2, hzero_pre2, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp [Kpre]
        rw [Set.indicator_of_mem (s := {w : ℝ × ℝ | w.2 < a}) hs.2]
    rw [hpre_eq]
    exact norm_add_le _ _
  have hS_pre_step : MemLp S_pre pE μstep :=
    hmem_S_pre.mono_measure (Measure.restrict_mono hsub_step_0b le_rfl)
  have hS_post_step : MemLp S_post pE μstep := hmem_S_post
  have hrhs_step : MemLp (fun t ↦ ‖ζ t‖ + (‖S_pre t‖ + ‖S_post t‖)) pE μstep :=
    (hζ_step.norm).add (hS_pre_step.norm.add hS_post_step.norm)
  have hstep_eLp : eLpNorm ξ pE μstep ≤
      eLpNorm (fun t ↦ ‖ζ t‖ + (‖S_pre t‖ + ‖S_post t‖)) pE μstep := by
    refine eLpNorm_mono_ae hξ_step.aestronglyMeasurable ?_
    filter_upwards [hae_step_norm] with t ht
    have hnn : 0 ≤ ‖ζ t‖ + (‖S_pre t‖ + ‖S_post t‖) := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using ht
  have hstep_real : (∫ t in Set.Ioo a b, ‖ξ t‖ ^ p) ^ (1 / p) ≤
      (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) +
        (∫ t in Set.Ioo 0 b, ‖S_pre t‖ ^ p) ^ (1 / p) +
        (∫ t in Set.Ioo a b, ‖S_post t‖ ^ p) ^ (1 / p) := by
    have h1 := integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hξ_step hrhs_step
      (by simpa [ENNReal.ofReal_one, one_mul] using hstep_eLp)
    rw [one_mul] at h1
    simp only [Real.norm_eq_abs] at h1
    dsimp only [μstep] at h1
    have ht1 := integral_rpow_add_le hp hζ_step.norm (hS_pre_step.norm.add hS_post_step.norm)
    have ht2 := integral_rpow_add_le hp hS_pre_step.norm hS_post_step.norm
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_norm] at ht1 ht2
    dsimp only [μstep] at ht1 ht2
    have hζ_le : (∫ t in Set.Ioo a b, ‖ζ t‖ ^ p) ^ (1 / p) ≤
        (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) := by
      have heLp : eLpNorm ζ pE μstep ≤ ENNReal.ofReal 1 * eLpNorm ζ pE μT := by
        rw [ENNReal.ofReal_one, one_mul]
        exact eLpNorm_mono_measure ζ (Measure.restrict_mono (hsub_step_b.trans hsub_bT) le_rfl)
      simpa only [one_mul] using
        integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hζ_step hζ heLp
    have hSpre_le : (∫ t in Set.Ioo a b, ‖S_pre t‖ ^ p) ^ (1 / p) ≤
        (∫ t in Set.Ioo 0 b, ‖S_pre t‖ ^ p) ^ (1 / p) := by
      have heLp : eLpNorm S_pre pE μstep ≤
          ENNReal.ofReal 1 * eLpNorm S_pre pE (volume.restrict (Set.Ioo 0 b)) := by
        rw [ENNReal.ofReal_one, one_mul]
        exact eLpNorm_mono_measure S_pre (Measure.restrict_mono hsub_step_0b le_rfl)
      simpa only [one_mul] using
        integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hS_pre_step hmem_S_pre heLp
    linarith
  -- Combine `[-h, a]` and `(a, b)` into `[-h, b]`:
  have hunion_ab : (Set.Icc (-h) a ∪ Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Icc (-h) b := by
    rw [← Set.Icc_union_Ioc_eq_Icc (by linarith : -h ≤ a) hab.le]
    refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ioc
    rfl
  have hb_le_sum : (∫ t in Set.Icc (-h) b, ‖ξ t‖ ^ p) ^ (1 / p) ≤
      (∫ t in Set.Icc (-h) a, ‖ξ t‖ ^ p) ^ (1 / p) +
        (∫ t in Set.Ioo a b, ‖ξ t‖ ^ p) ^ (1 / p) := by
    let f₁ : ℝ → E := (Set.Icc (-h) a).indicator ξ
    let f₂ : ℝ → E := (Set.Ioo a b).indicator ξ
    have hf₁ : MemLp f₁ pE volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hξ_a
    have hf₂ : MemLp f₂ pE volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hξ_step
    have hsum_ae : (Set.Icc (-h) b).indicator ξ =ᵐ[volume] f₁ + f₂ := by
      filter_upwards [hunion_ab.mem_iff] with t hiff
      by_cases hta : t ∈ Set.Icc (-h) a
      · have hnot : t ∉ Set.Ioo a b := fun hm ↦ hta.2.not_gt hm.1
        simp [f₁, f₂, hsub_ab hta, hta, hnot]
      · by_cases hts : t ∈ Set.Ioo a b
        · simp [f₁, f₂, hsub_step_b hts, hta, hts]
        · have hnot_b : t ∉ Set.Icc (-h) b := fun hb ↦ by
            rcases hiff.mpr hb with h1 | h2
            · exact hta h1
            · exact hts h2
          simp [f₁, f₂, hnot_b, hta, hts]
    have htri := integral_rpow_add_le hp hf₁ hf₂
    have h1 : (∫ t, ‖f₁ t + f₂ t‖ ^ p) ^ (1 / p) =
        (∫ t in Set.Icc (-h) b, ‖ξ t‖ ^ p) ^ (1 / p) := by
      have h_eq : eLpNorm (f₁ + f₂) pE volume = eLpNorm ξ pE μb := by
        rw [← eLpNorm_congr_ae hsum_ae,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
      rw [eLpNorm_eq_ofReal_integral_rpow hp (hf₁.add hf₂),
        eLpNorm_eq_ofReal_integral_rpow hp hξ.memLp] at h_eq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_rpow_nonneg _ _ _)
        (integral_rpow_nonneg _ _ _)).mp h_eq
    have h2 : (∫ t, ‖f₁ t‖ ^ p) ^ (1 / p) = (∫ t in Set.Icc (-h) a, ‖ξ t‖ ^ p) ^ (1 / p) := by
      have h_eq : eLpNorm f₁ pE volume = eLpNorm ξ pE μa :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet
      rw [eLpNorm_eq_ofReal_integral_rpow hp hf₁,
        eLpNorm_eq_ofReal_integral_rpow hp hξ_a] at h_eq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_rpow_nonneg _ _ _)
        (integral_rpow_nonneg _ _ _)).mp h_eq
    have h3 : (∫ t, ‖f₂ t‖ ^ p) ^ (1 / p) = (∫ t in Set.Ioo a b, ‖ξ t‖ ^ p) ^ (1 / p) := by
      have h_eq : eLpNorm f₂ pE volume = eLpNorm ξ pE μstep :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet
      rw [eLpNorm_eq_ofReal_integral_rpow hp hf₂,
        eLpNorm_eq_ofReal_integral_rpow hp hξ_step] at h_eq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_rpow_nonneg _ _ _)
        (integral_rpow_nonneg _ _ _)).mp h_eq
    linarith
  -- Bound `hbound_S_pre` in terms of `‖ξ‖_{L^p(-h, a)}` and `C_T`:
  have hfac_b_le : (b ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ C_T := by
    dsimp [C_T]
    gcongr
  have hL₀_pre_le : (∫ s in Set.Ioo 0 b, |φpre s| ^ q) ^ (1 / q) ≤
      N_L₀ + C_L * (2 * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) +
        (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) := by
    have htri := integral_rpow_add_le hq hL₀_0b hLgpre_0b
    simp only [Real.norm_eq_abs] at htri
    change (∫ s in Set.Ioo 0 b, |φpre s| ^ q) ^ (1 / q) ≤
      (∫ s in Set.Ioo 0 b, |(Set.Ioo 0 a).indicator L₀ s| ^ q) ^ (1 / q) +
        (∫ s in Set.Ioo 0 b, |L s * gpre s| ^ q) ^ (1 / q) at htri
    have hL0_le : (∫ s in Set.Ioo 0 b, |(Set.Ioo 0 a).indicator L₀ s| ^ q) ^ (1 / q) ≤ N_L₀ := by
      have hind : (fun s ↦ |(Set.Ioo 0 a).indicator L₀ s| ^ q) =
          (Set.Ioo 0 a).indicator (fun s ↦ |L₀ s| ^ q) := by
        ext s; by_cases hs : s ∈ Set.Ioo 0 a
        · simp [hs]
        · simp [hs, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
      rw [hind, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hab.le)]
      have hint_q : IntegrableOn (fun s ↦ |L₀ s| ^ q) (Set.Ioo 0 T) volume := by
        rw [IntegrableOn]
        simpa [ENNReal.toReal_ofReal (zero_lt_one.trans_le hq).le, Real.norm_eq_abs] using
          hL₀_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hq)).ne'
            ENNReal.ofReal_ne_top
      have hset_le := setIntegral_mono_set hint_q
        (Filter.Eventually.of_forall fun _ ↦ by positivity) hsub_0a_T.eventuallySubset
      exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity)
        hset_le (by positivity)
    have hgpre_real : (∫ s in Set.Ioo 0 b, |gpre s| ^ p) ^ (1 / p) ≤
        2 * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) +
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
      have hind : (fun s ↦ |gpre s| ^ p) =
          (Set.Ioo 0 a).indicator (fun s ↦ |‖ξ s‖ + ‖ξ (s - h)‖ + dist (υ s) u₀| ^ p) := by
        ext s; by_cases hs : s ∈ Set.Ioo 0 a
        · simp [gpre, hs]
        · simp [gpre, hs, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
      rw [hind, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hab.le)]
      have ht1 := integral_rpow_add_le hp (hξ_0a.norm.add hξh_0a.norm) hυ_0a
      have ht2 := integral_rpow_add_le hp hξ_0a.norm hξh_0a.norm
      simp only [Real.norm_eq_abs, Pi.add_apply, abs_norm] at ht1 ht2
      have h1 : (∫ s in Set.Ioo 0 a, ‖ξ s‖ ^ p) ^ (1 / p) ≤
          (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) := by
        have heLp : eLpNorm ξ pE (volume.restrict (Set.Ioo 0 a)) ≤
            ENNReal.ofReal 1 * eLpNorm ξ pE μa := by
          rw [ENNReal.ofReal_one, one_mul]
          exact eLpNorm_mono_measure ξ (Measure.restrict_mono hsub_0a_a le_rfl)
        simpa only [one_mul] using
          integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hξ_0a hξ_a heLp
      have h2 : (∫ s in Set.Ioo 0 a, ‖ξ (s - h)‖ ^ p) ^ (1 / p) ≤
          (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) := by
        have heLp : eLpNorm (fun s ↦ ξ (s - h)) pE (volume.restrict (Set.Ioo 0 a)) ≤
            ENNReal.ofReal 1 * eLpNorm ξ pE μa := by
          rw [ENNReal.ofReal_one, one_mul]
          exact (memLp_and_eLpNorm_shift_le hh le_rfl hξ_a).2
        simpa only [one_mul] using
          integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hξh_0a hξ_a heLp
      have h3 : (∫ s in Set.Ioo 0 a, |dist (υ s) u₀| ^ p) ^ (1 / p) ≤
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
        have heLp : eLpNorm (fun s ↦ dist (υ s) u₀) pE (volume.restrict (Set.Ioo 0 a)) ≤
            ENNReal.ofReal 1 *
              eLpNorm (fun s ↦ dist (υ s) u₀) pE (volume.restrict (Set.Ioo 0 T)) := by
          rw [ENNReal.ofReal_one, one_mul]
          exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub_0a_T le_rfl)
        simpa only [Real.norm_eq_abs, one_mul] using
          integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hυ_0a hυ_lp heLp
      linarith
    linarith [hLgpre_bound.trans (mul_le_mul_of_nonneg_left hgpre_real hCL0)]
  have hSpre_final : (∫ t in Set.Ioo 0 b, ‖S_pre t‖ ^ p) ^ (1 / p) ≤
      C_T * N_L₀ + 2 * C_T * C_L * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) +
        C_T * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
    have hnn : 0 ≤ (∫ s in Set.Ioo 0 b, |φpre s| ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
    have h1 := hbound_S_pre.trans (mul_le_mul_of_nonneg_right hfac_b_le hnn)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hL₀_pre_le hCT_nn)
    linarith [show C_T * (N_L₀ + C_L * (2 * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) +
        (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p))) =
      C_T * N_L₀ + 2 * C_T * C_L * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) +
        C_T * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) by ring]
  -- Bound `hbound_S_post` using `hθ ≤ 1 / 2`:
  have hfac_step_le : ((b - a) ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ C_T := by
    dsimp [C_T]
    gcongr
    linarith
  have hφpost_real : (∫ s in Set.Ioo a b, |φpost s| ^ q) ^ (1 / q) ≤
      N_L₀ + C_L * (2 * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) +
        (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) := by
    have htri := integral_rpow_add_le hq hL₀_step hLgpost_step
    simp only [Real.norm_eq_abs] at htri
    change (∫ s in Set.Ioo a b, |φpost s| ^ q) ^ (1 / q) ≤
      (∫ s in Set.Ioo a b, |L₀ s| ^ q) ^ (1 / q) +
        (∫ s in Set.Ioo a b, |L s * gpost s| ^ q) ^ (1 / q) at htri
    dsimp [gpost] at htri
    have hL0_le : (∫ s in Set.Ioo a b, |L₀ s| ^ q) ^ (1 / q) ≤ N_L₀ := by
      have heLp_L0 : eLpNorm L₀ (ENNReal.ofReal q) μstep ≤
          ENNReal.ofReal 1 * eLpNorm L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) := by
        rw [ENNReal.ofReal_one, one_mul]
        exact eLpNorm_mono_measure L₀
          (Measure.restrict_mono (hsub_step_0b.trans (Set.Ioo_subset_Ioo_right hbT)) le_rfl)
      simpa only [Real.norm_eq_abs, one_mul] using
        integral_rpow_le_of_eLpNorm_le_measure hq zero_le_one hL₀_step hL₀_q heLp_L0
    have hgpost_real : (∫ s in Set.Ioo a b, |gpost s| ^ p) ^ (1 / p) ≤
        2 * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) +
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
      have ht1 := integral_rpow_add_le hp (hξ_step.norm.add hξh_step.norm) hυ_step
      have ht2 := integral_rpow_add_le hp hξ_step.norm hξh_step.norm
      simp only [Real.norm_eq_abs, Pi.add_apply, abs_norm] at ht1 ht2
      have h1 : (∫ s in Set.Ioo a b, ‖ξ s‖ ^ p) ^ (1 / p) ≤
          (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) := by
        have heLp : eLpNorm ξ pE μstep ≤ ENNReal.ofReal 1 * eLpNorm ξ pE μb := by
          rw [ENNReal.ofReal_one, one_mul]
          exact eLpNorm_mono_measure ξ (Measure.restrict_mono hsub_step_b le_rfl)
        simpa only [one_mul] using
          integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hξ_step hξ.memLp heLp
      have h2 : (∫ s in Set.Ioo a b, ‖ξ (s - h)‖ ^ p) ^ (1 / p) ≤
          (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) := by
        have heLp : eLpNorm (fun s ↦ ξ (s - h)) pE μstep ≤ ENNReal.ofReal 1 * eLpNorm ξ pE μb := by
          rw [ENNReal.ofReal_one, one_mul]
          exact (memLp_and_eLpNorm_shift_le hh ha hξ.memLp).2
        simpa only [one_mul] using
          integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hξh_step hξ.memLp heLp
      have h3 : (∫ s in Set.Ioo a b, |dist (υ s) u₀| ^ p) ^ (1 / p) ≤
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
        have heLp : eLpNorm (fun s ↦ dist (υ s) u₀) pE μstep ≤
            ENNReal.ofReal 1 *
              eLpNorm (fun s ↦ dist (υ s) u₀) pE (volume.restrict (Set.Ioo 0 T)) := by
          rw [ENNReal.ofReal_one, one_mul]
          exact eLpNorm_mono_measure (fun s ↦ dist (υ s) u₀)
            (Measure.restrict_mono (hsub_step_0b.trans (Set.Ioo_subset_Ioo_right hbT)) le_rfl)
        simpa only [Real.norm_eq_abs, one_mul] using
          integral_rpow_le_of_eLpNorm_le_measure hp zero_le_one hυ_step hυ_lp heLp
      linarith
    simp only [Pi.add_apply] at hLgpost_bound
    linarith [hLgpost_bound.trans (mul_le_mul_of_nonneg_left hgpost_real hCL0)]
  have hSpost_final : (∫ t in Set.Ioo a b, ‖S_post t‖ ^ p) ^ (1 / p) ≤
      C_T * N_L₀ + (1 / 2) * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) +
        C_T * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
    let F_step : ℝ := ((b - a) ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r)
    have hF_nn : 0 ≤ F_step := by dsimp [F_step]; positivity
    have h1 := hbound_S_post.trans (mul_le_mul_of_nonneg_left hφpost_real hF_nn)
    have hNL₀_nn : 0 ≤ N_L₀ :=
      Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
    have hξb_nn : 0 ≤ (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) :=
      integral_rpow_nonneg _ _ _
    have hυT_nn : 0 ≤ (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
    have hterm1 : F_step * N_L₀ ≤ C_T * N_L₀ := mul_le_mul_of_nonneg_right hfac_step_le hNL₀_nn
    have hterm2 : 2 * C_L * F_step * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) ≤
        (1 / 2) * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) :=
      mul_le_mul_of_nonneg_right hθ hξb_nn
    have hterm3 : F_step * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) ≤
        C_T * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_step_le hCL0) hυT_nn
    have hexp : F_step * (N_L₀ + C_L * (2 * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) +
        (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p))) =
      F_step * N_L₀ + 2 * C_L * F_step * (∫ s in Set.Icc (-h) b, ‖ξ s‖ ^ p) ^ (1 / p) +
        F_step * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by ring
    linarith
  have hring_a : 2 * (1 + 2 * C_T * C_L) * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) =
      2 * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p) +
        2 * (2 * C_T * C_L * (∫ s in Set.Icc (-h) a, ‖ξ s‖ ^ p) ^ (1 / p)) := by ring
  linarith

/-- **Theorem 4.1 (`\label{t4}`), Global A Priori $L^p([-h, T]; E)$ Estimate `(4.7)` (`\label{eq8}`)
across all $p \ge 1$.**
There exists a uniform constant $K > 0$ depending only on $(\nu, p, h, T, u_0, L_0, L, \kappa)$
such that for every $\zeta \in L^p([-h, T]; E)$, $\upsilon \in \mathscr{U}^p[0, T]$, and strong
solution $\xi$ of `(4.1)` on $[-h, T]$,
$$\|\xi\|_{L^p(-h, T)} \le K \left( \|\zeta\|_{L^p(-h, T)} + 1 +
  \|d(\upsilon, \upsilon_0)\|_{L^p(0, T)} \right).$$ -/
theorem delayedVolterraSolution_lp_le_of_generator
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 ≤ p) (hh : 0 ≤ h) (hT : 0 < T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ) :
    ∃ K > 0, ∀ {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E},
      MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemControlLp u₀ p T υ →
      IsDelayedVolterraSolution ν p h T κ ζ υ ξ →
      (∫ t in Set.Icc (-h) T, ‖ξ t‖ ^ p) ^ (1 / p) ≤
        K * ((∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) + 1 +
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) := by
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν hp
  obtain ⟨δ, hδ0, hθ⟩ := exists_contraction_step_size hν hr1 hr2 hCL0
  let C_T : ℝ := (T ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r)
  let N_L₀ : ℝ := (∫ s in Set.Ioo 0 T, |L₀ s| ^ q) ^ (1 / q)
  have hα_pos : 0 < 1 - r * (1 - ν) := by linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
  have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
  have hNL₀_nn : 0 ≤ N_L₀ :=
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
  let A : ℝ := 2 * (1 + 2 * C_T * C_L)
  let B : ℝ := max 2 (max (4 * C_T * N_L₀) (4 * C_T * C_L))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hstep_m : ∀ m : ℕ, ∃ K_m > 0, ∀ {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E},
      MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemControlLp u₀ p T υ →
      IsDelayedVolterraSolution ν p h (min T ((m : ℝ) * δ)) κ ζ υ ξ →
      (∫ t in Set.Icc (-h) (min T ((m : ℝ) * δ)), ‖ξ t‖ ^ p) ^ (1 / p) ≤
        K_m * ((∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) + 1 +
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, zero_lt_one, fun {ζ υ ξ} _ _ hξ ↦ ?_⟩
      have hmin0 : min T (((0 : ℕ) : ℝ) * δ) = 0 := by simp [hT.le]
      rw [hmin0] at hξ ⊢
      have hint0 : ∫ t in Set.Icc (-h) 0, ‖ξ t‖ ^ p = 0 := by
        have h0 : ∀ᵐ t ∂volume.restrict (Set.Icc (-h) 0), ξ t = 0 :=
          (isDelayedVolterraSolution_iff.mp hξ).2.1
        refine integral_eq_zero_of_ae (h0.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht, norm_zero, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
        rfl
      rw [hint0, Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans_le hp)).ne', one_mul]
      have hζ_nn : 0 ≤ (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) := integral_rpow_nonneg _ _ _
      have hυ_nn : 0 ≤ (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) :=
        Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
      linarith
    | succ m ih =>
      obtain ⟨K_m, hKm_pos, hIH⟩ := ih
      refine ⟨A * K_m + B, by positivity, fun {ζ υ ξ} hζ hυ hξ ↦ ?_⟩
      let a : ℝ := min T ((m : ℝ) * δ)
      let b : ℝ := min T (((m + 1 : ℕ) : ℝ) * δ)
      have ha0 : 0 ≤ a := le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδ0.le)
      have hab : a ≤ b := min_le_min_left T
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hδ0.le)
      have hbT : b ≤ T := min_le_left _ _
      let S_rhs : ℝ := (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) + 1 +
        (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)
      have hSrhs_pos : 0 < S_rhs := by
        have h1 : 0 ≤ (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) := integral_rpow_nonneg _ _ _
        have h2 : 0 ≤ (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) :=
          Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
        dsimp [S_rhs]; linarith
      rcases hab.eq_or_lt with h_eq | h_lt
      · change (∫ t in Set.Icc (-h) b, ‖ξ t‖ ^ p) ^ (1 / p) ≤ (A * K_m + B) * S_rhs
        rw [← h_eq]
        have hξa : IsDelayedVolterraSolution ν p h a κ ζ υ ξ := h_eq ▸ hξ
        have h1 := hIH hζ hυ hξa
        have hA2 : 2 ≤ A := by
          have hprod : 0 ≤ C_T * C_L := mul_nonneg hCT_nn hCL0
          dsimp [A]; linarith
        have hKm_le : K_m ≤ A * K_m + B := by nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right hKm_le hSrhs_pos.le)
      · have hba_le : b - a ≤ δ := by
          have hb_le : b ≤ ((m + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have ha_eq : a = (m : ℝ) * δ := by
            rcases le_total T ((m : ℝ) * δ) with hTm | hmT
            · exact absurd (min_eq_left hTm) (by linarith [hbT])
            · exact min_eq_right hmT
          push_cast at hb_le; linarith
        have hθ' : 2 * C_L * ((b - a) ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_pos.mpr h_lt).le hba_le hα_pos.le)
              hα_pos.le) (by positivity)) (by positivity)).trans hθ
        have hstep := delayedVolterraSolution_step_lp_bound hν hr1 hr2 hp hq1 hpqr
          hh ha0 h_lt hbT hCL0 hθ' hG hL₀_q hL_mul hζ hυ hξ
        dsimp only at hstep
        have hξa_bound := hIH hζ hυ (hξ.mono_horizon hab)
        have hζ_nn : 0 ≤ (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) := integral_rpow_nonneg _ _ _
        have hυ_nn : 0 ≤ (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) :=
          Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity) _
        have hB1 : 2 ≤ B := le_max_left _ _
        have hB2 : 4 * C_T * N_L₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
        have hB3 : 4 * C_T * C_L ≤ B := (le_max_right _ _).trans (le_max_right _ _)
        have hB_sum : 2 * (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) +
            4 * C_T * N_L₀ +
            4 * C_T * C_L * (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) ≤ B * S_rhs := by
          dsimp [S_rhs]
          nlinarith
        change (∫ t in Set.Icc (-h) b, ‖ξ t‖ ^ p) ^ (1 / p) ≤ (A * K_m + B) * S_rhs
        calc (∫ t in Set.Icc (-h) b, ‖ξ t‖ ^ p) ^ (1 / p)
            ≤ A * (∫ t in Set.Icc (-h) a, ‖ξ t‖ ^ p) ^ (1 / p) + B * S_rhs := by linarith
          _ ≤ A * (K_m * S_rhs) + B * S_rhs := by gcongr
          _ = (A * K_m + B) * S_rhs := by ring
  obtain ⟨m, hm⟩ := exists_nat_ge (T / δ)
  have hTm : T ≤ (m : ℝ) * δ := (div_le_iff₀ hδ0).mp hm
  obtain ⟨K, hK_pos, hK⟩ := hstep_m m
  refine ⟨K, hK_pos, fun {ζ υ ξ} hζ hυ hξ ↦ ?_⟩
  have hres := hK hζ hυ (min_eq_left hTm ▸ hξ)
  rwa [min_eq_left hTm] at hres

/-- **Theorem 4.1 (`\label{t4}`), Global A Priori $L^p([-h, T]; E)$ Estimate `(4.7)` (`\label{eq8}`)
under Assumption `(H)`.**
Includes the necessary multiplicative factor $K$ on $\|\zeta\|_{L^p(-h, T)}$
(cf. `README.md`, `## Formalization Notes`). -/
theorem delayedVolterraSolution_lp_le
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 ≤ h) (hT : 0 < T)
    (hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ) :
    ∃ K > 0, ∀ {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E},
      MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemControlLp u₀ p T υ →
      IsDelayedVolterraSolution ν p h T κ ζ υ ξ →
      (∫ t in Set.Icc (-h) T, ‖ξ t‖ ^ p) ^ (1 / p) ≤
        K * ((∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) + 1 +
          (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) :=
  delayedVolterraSolution_lp_le_of_generator hν
    ((one_lt_one_div hν.1 hν.2).trans (isSmoothDelayedVolterraGenerator_iff.mp hH).1).le
    hh hT (hH.isDelayedVolterraGenerator hν)

end AprioriBounds

/-! ### Section 4: Sharpness Counterexample for Eq. `(4.7)` Without a Constant on $\|\zeta\|_p$ -/

section SharpnessCounterexample

/-- **Sharpness counterexample for Eq. `(4.7)` (`\label{eq8}`, `main.tex:323`).**
On $E = U = \mathbb{R}$ with $\nu = 1/2$, $p = 3 > 1/\nu$, $h = 0$, $T = 1$, $u_0 = 0$,
$L_0 = 0$, $L = 1$, and smooth autonomous linear generator $\kappa(t, s, x, y, u) = x$, the
inequality $\|\xi\|_{L^p(0, 1)} \le \|\zeta\|_{L^p(0, 1)} + K(1 + \|d(\upsilon, u_0)\|_{L^p(0, 1)})$
fails for every constant $K > 0$: constant forcing $\zeta_M(t) = M$ forces
$\xi_M(t) \ge M (1 + 2\sqrt{t})$ almost everywhere on $[0, 1]$, so
$\|\xi_M\|_{L^3(0, 1)} \ge c_0 M$ with $c_0 = (413 / 128)^{1/3} > 1$, contradicting
$c_0 M \le M + K$ for large $M > 0$. -/
theorem not_delayedVolterraSolution_lp_le_unit_zeta :
    let ν : ℝ := 1 / 2
    let p : ℝ := 3
    let h : ℝ := 0
    let T : ℝ := 1
    let u₀ : ℝ := 0
    let L₀ : ℝ → ℝ := fun _ ↦ 0
    let L : ℝ → ℝ := fun _ ↦ 1
    let κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ x _ _ ↦ x
    ν ∈ Set.Ioo 0 1 ∧ 0 ≤ h ∧ 0 < T ∧
      IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ ∧
      ¬ ∃ K > 0, ∀ {ζ : ℝ → ℝ} {υ : ℝ → ℝ} {ξ : ℝ → ℝ},
        MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
        MemControlLp u₀ p T υ →
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ →
        (∫ t in Set.Icc (-h) T, ‖ξ t‖ ^ p) ^ (1 / p) ≤
          (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) +
            K * (1 + (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) := by
  intro ν p h T u₀ L₀ L κ
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hh : 0 ≤ h := le_rfl
  have hT : 0 < T := by norm_num [T]
  have hp_gt : 1 / ν < p := by norm_num [ν, p]
  have hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ := by
    simpa [L₀, L, κ] using (isSmoothDelayedVolterraGenerator_linear (E := ℝ) T u₀ 1 0 hp_gt)
  refine ⟨hν, hh, hT, hH, ?_⟩
  rintro ⟨K, hK_pos, hbound⟩
  let c₀ : ℝ := (413 / 128 : ℝ) ^ (1 / 3 : ℝ)
  have hc₀_gt1 : 1 < c₀ := by
    dsimp [c₀]
    have h1 : (1 : ℝ) ^ (1 / 3 : ℝ) < (413 / 128 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    simpa using h1
  let M : ℝ := (K + 1) / (c₀ - 1)
  have hM_pos : 0 < M := div_pos (by linarith) (sub_pos.mpr hc₀_gt1)
  let ζ : ℝ → ℝ := fun _ ↦ M
  let υ : ℝ → ℝ := fun _ ↦ u₀
  have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (-h) T)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hζ_mem : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) := memLp_const M
  have hυ_mem : MemControlLp u₀ p T υ := memControlLp_const u₀ p T
  obtain ⟨⟨ξ, hξ⟩, -⟩ := exists_unique_delayedVolterraSolution hν hh hT hH hζ_mem hυ_mem
  have hG := hH.isDelayedVolterraGenerator hν
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν (by norm_num [p])
  obtain ⟨hae_int, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2
    (by norm_num [p]) hq1 hpqr hh hT le_rfl hCL0 hG hL₀_q hL_mul hυ_mem hξ.memLp
  -- Show `ξ t ≥ M` for a.e. `t ∈ [0, 1]` via `weakly_singular_lq_gronwall` on `w = max (M - ξ) 0`:
  have hsub_01 : Set.Ioo 0 1 ⊆ Set.Icc (-h) T :=
    fun s hs ↦ ⟨by linarith [hs.1, hh], by linarith [hs.2]⟩
  have hξ_Ioo : MemLp ξ (ENNReal.ofReal 3) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [p, T] using hξ.memLp.mono_measure (Measure.restrict_mono hsub_01 le_rfl)
  let w : ℝ → ℝ := fun t ↦ max (M - ξ t) 0
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ le_max_right _ _
  have hw_mem : MemLp w (ENNReal.ofReal (3 / (3 - 1))) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    have hw3 : MemLp w (ENNReal.ofReal 3) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine ((memLp_const M).sub hξ_Ioo).mono
        (((aestronglyMeasurable_const.sub hξ_Ioo.aestronglyMeasurable).sup
          aestronglyMeasurable_const)) ?_
      filter_upwards with t
      dsimp [w]
      have hnn : 0 ≤ max (M - ξ t) 0 := le_max_right _ _
      change |max (M - ξ t) 0| ≤ |M - ξ t|
      rw [abs_of_nonneg hnn]
      exact max_le (le_abs_self (M - ξ t)) (abs_nonneg (M - ξ t))
    exact hw3.mono_exponent (ENNReal.ofReal_le_ofReal (by norm_num))
  have hw_ineq : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      w t ≤ 0 + ∫ s in Set.Ioo 0 t, (1 : ℝ) * w s / (t - s) ^ (1 - (1 / 2 : ℝ)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hξ.ae_eq_nonneg,
      hae_int] with t ht hξt hint_t
    have hint_M : IntegrableOn (fun s ↦ M / (t - s) ^ (1 - (1 / 2 : ℝ))) (Set.Ioo 0 t) volume := by
      have hint_r : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 t) volume := by
        have hvol : volume.restrict (Set.Ioo 0 t) = volume.restrict (Set.Ioc 0 t) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc
        rw [IntegrableOn, hvol]
        have hint_iv :
            IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume (t - t) (t - 0) :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
        rw [sub_self, sub_zero] at hint_iv
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hint_iv
      refine IntegrableOn.congr_fun (hint_r.const_mul M) (fun s hs ↦ ?_) measurableSet_Ioo
      have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1, Real.rpow_neg (sub_nonneg.mpr hs.2.le), mul_comm, inv_mul_eq_div]
    have hint_ξ :
        IntegrableOn (fun s ↦ ξ s / (t - s) ^ (1 - (1 / 2 : ℝ))) (Set.Ioo 0 t) volume := by
      refine hint_t.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      have hts : 0 < t - s := sub_pos.mpr hs.2
      dsimp [κ, ν]; rw [Real.rpow_neg hts.le, inv_mul_eq_div]
    have hint_w : IntegrableOn (fun s ↦ (1 : ℝ) * w s / (t - s) ^ (1 - (1 / 2 : ℝ)))
        (Set.Ioo 0 t) volume := by
      have hmeas_w : AEStronglyMeasurable
          (fun s ↦ (1 : ℝ) * w s / (t - s) ^ (1 - (1 / 2 : ℝ)))
          (volume.restrict (Set.Ioo 0 t)) := by
        have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioo 0 t)) :=
          (aestronglyMeasurable_const.sub
            (hξ_Ioo.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le)
              le_rfl)).aestronglyMeasurable).sup aestronglyMeasurable_const
        have hpow_meas : AEStronglyMeasurable (fun s : ℝ ↦ (t - s) ^ (1 - (1 / 2 : ℝ)))
            (volume.restrict (Set.Ioo 0 t)) :=
          (by fun_prop : Continuous fun s : ℝ ↦ (t - s) ^ (1 - (1 / 2 : ℝ))).aestronglyMeasurable
        exact ((aestronglyMeasurable_const.mul hw_meas).aemeasurable.div
          hpow_meas.aemeasurable).aestronglyMeasurable
      refine ((hint_M.sub hint_ξ).congr_fun
        (fun _ _ ↦ (sub_div _ _ _).symm) measurableSet_Ioo).abs.mono' hmeas_w ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < (t - s) ^ (1 - (1 / 2 : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
      dsimp [w]
      rw [one_mul, abs_of_nonneg (div_nonneg (le_max_right _ _) hts.le), abs_div, abs_of_pos hts]
      exact div_le_div_of_nonneg_right
        (max_le (le_abs_self (M - ξ s)) (abs_nonneg (M - ξ s))) hts.le
    dsimp [w]
    have h0_le_int : (0 : ℝ) ≤ 0 + ∫ s in Set.Ioo 0 t,
        (1 : ℝ) * max (M - ξ s) 0 / (t - s) ^ (1 - (1 / 2 : ℝ)) := by
      rw [zero_add]
      exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg (mul_nonneg zero_le_one (le_max_right _ _))
          (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    refine max_le ?_ h0_le_int
    rw [hξt, delayedVolterraIntegral_def]
    dsimp [ζ, κ, ν]
    have hM_nn : 0 ≤ ∫ s in Set.Ioo 0 t, M / (t - s) ^ (1 - (1 / 2 : ℝ)) :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        div_nonneg hM_pos.le (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hdiff_le : ∫ s in Set.Ioo 0 t, (M - ξ s) / (t - s) ^ (1 - (1 / 2 : ℝ)) ≤
        ∫ s in Set.Ioo 0 t, (1 : ℝ) * max (M - ξ s) 0 / (t - s) ^ (1 - (1 / 2 : ℝ)) := by
      refine setIntegral_mono_on
        ((hint_M.sub hint_ξ).congr_fun (fun _ _ ↦ (sub_div _ _ _).symm) measurableSet_Ioo)
        hint_w measurableSet_Ioo fun s hs ↦ ?_
      rw [one_mul]
      exact div_le_div_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have hsplit_M : (∫ s in Set.Ioo 0 t, M / (t - s) ^ (1 - (1 / 2 : ℝ))) -
        (∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - (1 / 2 : ℝ))) * ξ s) =
        ∫ s in Set.Ioo 0 t, (M - ξ s) / (t - s) ^ (1 - (1 / 2 : ℝ)) := by
      have hξ_eq : (∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - (1 / 2 : ℝ))) * ξ s) =
          ∫ s in Set.Ioo 0 t, ξ s / (t - s) ^ (1 - (1 / 2 : ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [Real.rpow_neg (sub_pos.mpr hs.2).le, inv_mul_eq_div]
      rw [hξ_eq, ← integral_sub hint_M hint_ξ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only; ring
    linarith
  have hL_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 3)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    exact memLp_const 1
  have h0_mem : MemLp (fun _ : ℝ ↦ (0 : ℝ)) (ENNReal.ofReal (3 / (3 - 1)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := MemLp.zero
  obtain ⟨K', -, hw_gron⟩ := weakly_singular_lq_gronwall
    (β := 1 / 2) (q := 3) (T := 1) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) hw_nn hL_mem h0_mem hw_mem hw_ineq
  have hξ_ge_M : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), M ≤ ξ t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hw_gron
    filter_upwards [hw_gron] with t ht
    have hzero_int : (∫ s in Set.Ioo 0 t, (1 : ℝ) * (0 : ℝ) / (t - s) ^ (1 - (1 / 2 : ℝ))) = 0 := by
      simp
    rw [hzero_int, mul_zero, add_zero] at ht
    have hle0 : M - ξ t ≤ 0 := (le_max_left _ _).trans ht
    linarith
  have hξ_rpow_lower : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      M * (1 + 2 * t ^ (1 / 2 : ℝ)) ≤ ξ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hξ.ae_eq_nonneg,
      hae_int] with t ht hξt hint_t
    have hint_ξ : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * ξ s) (Set.Ioo 0 t) volume := by
      refine hint_t.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp [κ, ν]; norm_num
    have hint_M : IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * M) (Set.Ioo 0 t) volume := by
      have hvol : volume.restrict (Set.Ioo 0 t) = volume.restrict (Set.Ioc 0 t) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      rw [IntegrableOn, hvol]
      have hint_iv :
          IntervalIntegrable (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume (t - t) (t - 0) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
      rw [sub_self, sub_zero] at hint_iv
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp (hint_iv.mul_const M)
    have hsub_0t : Set.Ioo 0 t ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right ht.2.le
    have hmono : ∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * M ≤
        ∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * ξ s := by
      refine integral_mono_ae hint_M hint_ξ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono hsub_0t le_rfl) hξ_ge_M] with s hs hsM
      exact mul_le_mul_of_nonneg_left hsM (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
    have heval_M : (∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * M) =
        2 * t ^ (1 / 2 : ℝ) * M := by
      have hvol : volume.restrict (Set.Ioo 0 t) = volume.restrict (Set.Ioc 0 t) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      have hexp : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
      rw [integral_mul_const, hvol,
        ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-(1 / 2 : ℝ))) t,
        sub_self, sub_zero, integral_rpow (Or.inl hexp)]
      have h_exp_add : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [h_exp_add, Real.zero_rpow (by norm_num), sub_zero]
      ring
    rw [hξt, delayedVolterraIntegral_def]
    dsimp [ζ, κ, ν]
    have h1 : (∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - (1 / 2 : ℝ))) * ξ s) =
        ∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * ξ s :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by norm_num
    rw [h1]
    linarith
  -- Compute lower bound on `∫ t in Icc 0 1, ‖ξ t‖ ^ 3`:
  have hint_ξ3 : IntegrableOn (fun t ↦ ‖ξ t‖ ^ (3 : ℝ)) (Set.Icc (0 : ℝ) 1) volume := by
    rw [IntegrableOn]
    simpa [p, h, T] using hξ.memLp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  have hsplit_01 : (∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ)) =
      (∫ t in Set.Ioo (0 : ℝ) (1 / 16), ‖ξ t‖ ^ (3 : ℝ)) +
        ∫ t in Set.Ioo (1 / 16 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ) := by
    have hunion : (Set.Ioo (0 : ℝ) (1 / 16) ∪ Set.Ioo (1 / 16 : ℝ) 1 : Set ℝ) =ᵐ[volume]
        Set.Icc (0 : ℝ) 1 := by
      have h1 : (Set.Ioo (0 : ℝ) (1 / 16) ∪ Set.Ioo (1 / 16 : ℝ) 1 : Set ℝ) =ᵐ[volume]
          Set.Ioo (0 : ℝ) 1 := by
        rw [← Set.Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 16)
          (by norm_num : (1 / 16 : ℝ) ≤ 1)]
        refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ico
        rfl
      exact h1.trans Ioo_ae_eq_Icc
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 16)) (Set.Ioo (1 / 16 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
    rw [← Measure.restrict_congr_set hunion,
      setIntegral_union hdisj measurableSet_Ioo
        (hint_ξ3.mono_set fun _ hs ↦ ⟨hs.1.le, by linarith [hs.2]⟩)
        (hint_ξ3.mono_set fun _ hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)]
  have hpart1 : (1 / 16 : ℝ) * M ^ (3 : ℝ) ≤
      ∫ t in Set.Ioo (0 : ℝ) (1 / 16), ‖ξ t‖ ^ (3 : ℝ) := by
    have h1 : (∫ _ in Set.Ioo (0 : ℝ) (1 / 16), M ^ (3 : ℝ)) ≤
        ∫ t in Set.Ioo (0 : ℝ) (1 / 16), ‖ξ t‖ ^ (3 : ℝ) := by
      refine integral_mono_ae (integrableOn_const (by simp))
        (hint_ξ3.mono_set fun _ hs ↦ ⟨hs.1.le, by linarith [hs.2]⟩) ?_
      filter_upwards [ae_mono (Measure.restrict_mono
        (Set.Ioo_subset_Ioo_right (by norm_num)) le_rfl) hξ_ge_M] with t ht
      have hnorm : M ≤ ‖ξ t‖ := ht.trans (Real.le_norm_self _)
      exact Real.rpow_le_rpow hM_pos.le hnorm (by norm_num)
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at h1
    linarith
  have hpart2 : (15 / 16 : ℝ) * ((3 / 2 * M) ^ (3 : ℝ)) ≤
      ∫ t in Set.Ioo (1 / 16 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ) := by
    have h1 : (∫ _ in Set.Ioo (1 / 16 : ℝ) 1, (3 / 2 * M) ^ (3 : ℝ)) ≤
        ∫ t in Set.Ioo (1 / 16 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ) := by
      refine integral_mono_ae (integrableOn_const (by simp))
        (hint_ξ3.mono_set fun _ hs ↦ ⟨by linarith [hs.1], hs.2.le⟩) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left (by norm_num)) le_rfl)
          hξ_rpow_lower] with t ht hlow
      have hsqrt : (1 / 4 : ℝ) ≤ t ^ (1 / 2 : ℝ) := by
        have hsq : ((1 / 16 : ℝ)) ^ (1 / 2 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) ht.1.le (by norm_num)
        have hval : ((1 / 16 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 4 := by
          rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hnorm : 3 / 2 * M ≤ ‖ξ t‖ := by
        calc 3 / 2 * M ≤ M * (1 + 2 * t ^ (1 / 2 : ℝ)) := by nlinarith
          _ ≤ ξ t := hlow
          _ ≤ ‖ξ t‖ := Real.le_norm_self _
      exact Real.rpow_le_rpow (by positivity) hnorm (by norm_num)
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at h1
    linarith
  have hLHS_ge : c₀ * M ≤ (∫ t in Set.Icc (-h) T, ‖ξ t‖ ^ p) ^ (1 / p) := by
    have hpow : (c₀ * M) ^ (3 : ℝ) = 413 / 128 * M ^ (3 : ℝ) := by
      dsimp [c₀]
      rw [Real.mul_rpow (by positivity) hM_pos.le, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3_eq : (3 / 2 * M) ^ (3 : ℝ) = 27 / 8 * M ^ (3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le]
      norm_num
    have hsum_ge : (c₀ * M) ^ (3 : ℝ) ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ) := by
      linarith [hsplit_01, hpart1, hpart2, hpow, h3_eq]
    have hrew : (∫ t in Set.Icc (-h) T, ‖ξ t‖ ^ p) ^ (1 / p) =
        (∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      simp [h, T, p]
    rw [hrew]
    calc c₀ * M = ((c₀ * M) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsum_ge (by norm_num)
  have hRHS_eq : (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) +
      K * (1 + (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p)) = M + K := by
    have hζ_val : (∫ t in Set.Icc (-h) T, ‖ζ t‖ ^ p) ^ (1 / p) = M := by
      have hset : Set.Icc (-h) T = Set.Icc (0 : ℝ) 1 := by simp [h, T]
      rw [hset]
      dsimp [ζ, p]
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul, abs_of_pos hM_pos]
      norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      norm_num
    have hυ_val : (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) = 0 := by
      dsimp [υ, p, T]
      simp [Real.zero_rpow]
    rw [hζ_val, hυ_val, add_zero, mul_one]
  have hmain := hbound hζ_mem hυ_mem hξ
  have hcontra : c₀ * M ≤ M + K := by linarith
  have hdiff_eq : (c₀ - 1) * M = K + 1 := by
    dsimp [M]
    exact mul_div_cancel₀ (K + 1) (sub_ne_zero.mpr hc₀_gt1.ne')
  linarith

end SharpnessCounterexample

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for `delayedVolterraSolution_lp_le`,
combining `delayedVolterra_wellPosed_witness` ($h = 1 > 0$, $T = 2$, $\nu = 1/2$, $p = 3$,
$L_0 = 1$, $L = 2$, $\zeta_2 = 2$, $\upsilon_2 = 1 \neq u_0$) with the global $L^p$ bound
`(4.7)`. -/
theorem delayedVolterraSolution_lp_le_witness :
    let ν : ℝ := 1 / 2
    let p : ℝ := 3
    let h : ℝ := 1
    let T : ℝ := 2
    let u₀ : ℝ := 0
    let L₀ : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ → ℝ := fun _ ↦ 2
    let κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ x y u ↦ 1 + x / 2 + y / 2 + u / 2
    let ζ : ℝ → ℝ := fun _ ↦ 2
    let υ : ℝ → ℝ := fun _ ↦ 1
    ν ∈ Set.Ioo 0 1 ∧ 0 ≤ h ∧ 0 < T ∧
      IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ ∧
      MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) ∧
      MemControlLp u₀ p T υ ∧
      (∃ ξ : ℝ → ℝ, IsDelayedVolterraSolution ν p h T κ ζ υ ξ) ∧
      ∃ K > 0, ∀ {ζ' : ℝ → ℝ} {υ' : ℝ → ℝ} {ξ' : ℝ → ℝ},
        MemLp ζ' (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
        MemControlLp u₀ p T υ' →
        IsDelayedVolterraSolution ν p h T κ ζ' υ' ξ' →
        (∫ t in Set.Icc (-h) T, ‖ξ' t‖ ^ p) ^ (1 / p) ≤
          K * ((∫ t in Set.Icc (-h) T, ‖ζ' t‖ ^ p) ^ (1 / p) + 1 +
            (∫ s in Set.Ioo 0 T, |dist (υ' s) u₀| ^ p) ^ (1 / p)) := by
  obtain ⟨hν, hh_pos, hhT, -, hH, -, -, hζ₂, -, hυ₂, _, ξ₂, -, hξ₂, -⟩ :=
    delayedVolterra_wellPosed_witness
  have hh : (0 : ℝ) ≤ 1 := hh_pos.le
  have hT : (0 : ℝ) < 2 := hh_pos.trans hhT
  exact ⟨hν, hh, hT, hH, hζ₂, hυ₂, ⟨ξ₂, hξ₂⟩, delayedVolterraSolution_lp_le hν hh hT hH⟩

end NonVacuityWitness

end Papers.arxiv_2306_11131
