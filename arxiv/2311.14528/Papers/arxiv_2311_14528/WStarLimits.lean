module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.BVLimits
public import Papers.arxiv_2311_14528.MaterialDeriv

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Gronwall Inequality and Uniform Left Asymptotic Limit `\eqref{e:limitew}`

This module establishes:

* `gronwall_nonneg_le_const_add_integral`: an elementary integral Gronwall inequality for
  nonnegative continuous functions on `[0, T]`.
* `tendsto_wStar_atBot_uniform`: uniform-in-`t ∈ [0, T]` left spatial asymptotic limit
  `\lim_{x → -∞} w_*(t, x) = u_-` (`\eqref{e:limitew}` in `JEDP20.tex`), proved via kernel
  pullback stability along characteristics and Gronwall's inequality.
* `tendsto_wStar_atBot` and `tendsto_wStar_atBot_uniform_of_tendsto_atBot`: pointwise and
  stronger-datum specializations.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

section Gronwall

/-- Elementary integral Gronwall inequality on `[0, T]`: if `f ≥ 0` is continuous on `[0, T]`
and `f t ≤ E + C * ∫ τ in 0..t, f τ` with `E, C ≥ 0`, then `f t ≤ exp ((C + 1) * t) * E`. -/
theorem gronwall_nonneg_le_const_add_integral {T E C : ℝ} (hT : 0 ≤ T) (_hE : 0 ≤ E) (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t)
    (hf_le : ∀ t ∈ Set.Icc 0 T, f t ≤ E + C * ∫ τ in (0 : ℝ)..t, f τ) :
    ∀ t ∈ Set.Icc 0 T, f t ≤ Real.exp ((C + 1) * t) * E := by
  let C' : ℝ := C + 1
  have hC' : 0 < C' := by dsimp [C']; linarith
  let fExt : ℝ → ℝ := fun τ ↦ f (Set.projIcc 0 T hT τ)
  have hfExt_cont : Continuous fExt :=
    hf_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun τ ↦ (Set.projIcc 0 T hT τ).2
  have hfExt_eq : ∀ τ ∈ Set.Icc 0 T, fExt τ = f τ := fun τ hτ ↦ by
    dsimp [fExt]; rw [Set.projIcc_of_mem hT hτ]
  let IExt : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, fExt s
  have hIExt_eq : ∀ t ∈ Set.Icc 0 T, IExt t = ∫ s in (0 : ℝ)..t, f s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦
      hfExt_eq s (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs))
  have hIExt_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ IExt t := fun t ht ↦ hIExt_eq t ht ▸
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hf_nn s (Icc_subset_Icc_right ht.2 hs)
  let G : ℝ → ℝ := fun τ ↦ Real.exp (-C' * τ) * IExt τ + (E / C') * Real.exp (-C' * τ)
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G
      (Real.exp (-C' * τ) * (fExt τ - C' * IExt τ - E)) τ := fun τ ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-C' * s)) (-C' * Real.exp (-C' * τ)) τ :=
      ((by simpa using (hasDerivAt_id τ).const_mul (-C') :
        HasDerivAt (fun s : ℝ ↦ -C' * s) (-C') τ).exp).congr_deriv (by ring)
    refine ((hexp.mul (hfExt_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt).add
      (hexp.const_mul (E / C'))).congr_deriv (by field_simp; ring)
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (continuous_iff_continuousAt.mpr fun τ ↦ (hG_deriv τ).continuousAt).continuousOn
      (fun τ _ ↦ (hG_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Set.Icc 0 T := interior_subset hτ
    rw [(hG_deriv τ).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hle1 := hf_le τ hτ_mem
    rw [← hIExt_eq τ hτ_mem, ← hfExt_eq τ hτ_mem] at hle1
    linarith [mul_le_mul_of_nonneg_right (by dsimp [C']; linarith : C ≤ C') (hIExt_nn τ hτ_mem)]
  intro t ht
  have hGt : G t ≤ E / C' :=
    (hG_anti (left_mem_Icc.mpr hT) ht ht.1).trans_eq (by dsimp [G, IExt]; simp)
  have hmul : IExt t + E / C' ≤ Real.exp (C' * t) * (E / C') := by
    rw [show G t = Real.exp (-C' * t) * (IExt t + E / C') by dsimp [G]; ring] at hGt
    have h2 := mul_le_mul_of_nonneg_left hGt (Real.exp_pos (C' * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show C' * t + -C' * t = 0 by ring, Real.exp_zero,
      one_mul] at h2
  have hmulC : C' * IExt t + E ≤ Real.exp (C' * t) * E := by
    have h2 := mul_le_mul_of_nonneg_left hmul hC'.le
    rwa [show C' * (IExt t + E / C') = C' * IExt t + E by field_simp,
      show C' * (Real.exp (C' * t) * (E / C')) = Real.exp (C' * t) * E by field_simp] at h2
  have hft := hf_le t ht; rw [← hIExt_eq t ht] at hft
  linarith [mul_le_mul_of_nonneg_right (by dsimp [C']; linarith : C ≤ C') (hIExt_nn t ht)]

end Gronwall

section LeftAsymptoticHelpers

private lemma deriv_ge_of_expanding {g : ℝ → ℝ} {c : ℝ}
    (hexp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁)
    {y : ℝ} (hd : DifferentiableAt ℝ g y) : c ≤ deriv g y := by
  have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (y + h) - g y)) (𝓝[>] 0) (𝓝 (deriv g y)) := by
    simpa [smul_eq_mul] using
      hd.hasDerivAt.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  have hh0 : 0 < h := mem_Ioi.mp hh
  rw [← div_eq_inv_mul, le_div_iff₀ hh0]
  have h1 := hexp y (y + h) (by linarith)
  rwa [add_sub_cancel_left] at h1

private lemma integral_comp_sub_le_of_expanding {k : ℝ → ℝ} (hk_meas : Measurable k)
    (hk_int : Integrable k volume) (hk_nn : ∀ z : ℝ, 0 ≤ k z)
    {g : ℝ → ℝ} {c : ℝ} {K : NNReal} (hc : 0 < c) (hg_lip : LipschitzWith K g)
    (hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁) (x : ℝ) :
    Integrable (fun y : ℝ ↦ k (x - g y)) volume ∧
      ∫ y : ℝ, k (x - g y) ≤ (1 / c) * ∫ z : ℝ, k z := by
  have hg_mono : Monotone g := fun y₁ y₂ h12 ↦ by
    have := mul_nonneg hc.le (sub_nonneg.mpr h12); linarith [hg_exp y₁ y₂ h12]
  let f : ℝ → ℝ := fun z ↦ k (x - z)
  have hf_meas : Measurable f := hk_meas.comp (measurable_const.sub measurable_id)
  have hf_int : Integrable f volume := by
    simpa [f, sub_eq_add_neg] using hk_int.comp_sub_left x
  have hf_eq : ∫ z : ℝ, f z = ∫ z : ℝ, k z := by
    simpa [f, sub_eq_add_neg] using MeasureTheory.integral_sub_left_eq_self k volume x
  have hcov : (⋃ n : ℕ, Ioc (-(n : ℝ)) (n : ℝ)) = univ := by
    ext y; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, by linarith [neg_le_abs y], (le_abs_self y).trans hn.le⟩
  have hmono_s : Monotone (fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ)) := fun i j hij ↦
    Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)
  have hlint : ∫⁻ y : ℝ, ‖f (g y)‖ₑ ≤ ENNReal.ofReal ((1 / c) * ∫ z : ℝ, k z) := by
    rw [← setLIntegral_univ, ← hcov, setLIntegral_iUnion_of_directed _ hmono_s.directed_le]
    refine iSup_le fun n ↦ ?_
    have hn_le : -(n : ℝ) ≤ n := neg_le_self (Nat.cast_nonneg n)
    have hg_ac : AbsolutelyContinuousOnInterval g (-(n : ℝ)) n :=
      (hg_lip.lipschitzOnWith (s := uIcc (-(n : ℝ)) n)).absolutelyContinuousOnInterval
    have hsub := hg_ac.integral_deriv_smul_comp_of_monotoneOn hn_le (hg_mono.monotoneOn _)
      hf_int.intervalIntegrable
    have hrhs_le : ∫ z in (g (-(n : ℝ)))..(g n), f z ≤ ∫ z : ℝ, k z := by
      rw [intervalIntegral.integral_of_le (hg_mono hn_le), ← hf_eq]
      exact setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ hk_nn _)
    have hfg_deriv : IntervalIntegrable (fun y ↦ deriv g y * f (g y)) volume (-(n : ℝ)) n := by
      simpa [smul_eq_mul] using hg_ac.intervalIntegrable_deriv_smul_comp_of_monotoneOn
        hn_le (hg_mono.monotoneOn _) hf_int.intervalIntegrable
    have hfg_int : IntervalIntegrable (fun y ↦ f (g y)) volume (-(n : ℝ)) n := by
      refine (hfg_deriv.const_mul c⁻¹).mono_fun'
        (hf_meas.comp hg_lip.continuous.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hg_lip.ae_differentiableAt_real] with y hy
      have hknn : 0 ≤ f (g y) := hk_nn _
      rw [Real.norm_eq_abs, abs_of_nonneg hknn]
      calc f (g y) = c⁻¹ * (c * f (g y)) := by field_simp
        _ ≤ c⁻¹ * (deriv g y * f (g y)) := by gcongr; exact deriv_ge_of_expanding hg_exp hy
    have hmul_le : c * ∫ y in (-(n : ℝ))..n, f (g y) ≤
        ∫ y in (-(n : ℝ))..n, deriv g y * f (g y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae hn_le (hfg_int.const_mul c) hfg_deriv ?_
      filter_upwards [hg_lip.ae_differentiableAt_real] with y hy
      exact mul_le_mul_of_nonneg_right (deriv_ge_of_expanding hg_exp hy) (hk_nn _)
    have hfin_int : ∫ y in (-(n : ℝ))..n, f (g y) ≤ (1 / c) * ∫ z : ℝ, k z := by
      have h1 : c * ∫ y in (-(n : ℝ))..n, f (g y) ≤ ∫ z : ℝ, k z := by
        simpa [smul_eq_mul] using hmul_le.trans (hsub ▸ hrhs_le)
      rw [one_div_mul_eq_div, le_div_iff₀ hc]; linarith
    have hset : ∫⁻ y in Ioc (-(n : ℝ)) n, ‖f (g y)‖ₑ =
        ENNReal.ofReal (∫ y in (-(n : ℝ))..n, f (g y)) := by
      rw [intervalIntegral.integral_of_le hn_le, ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hn_le).mp hfg_int)
        (Eventually.of_forall fun _ ↦ hk_nn _)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hk_nn _)]
    exact hset ▸ ENNReal.ofReal_le_ofReal hfin_int
  have hfg_int_all : Integrable (fun y : ℝ ↦ f (g y)) volume :=
    ⟨(hf_meas.comp hg_lip.continuous.measurable).aestronglyMeasurable,
      lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  refine ⟨hfg_int_all, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (one_div_nonneg.mpr hc.le) (integral_nonneg hk_nn)),
    ofReal_integral_eq_lintegral_ofReal hfg_int_all (Eventually.of_forall fun _ ↦ hk_nn _)]
  exact (le_of_eq (lintegral_congr_ae (Eventually.of_forall fun y ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hk_nn _)]))).trans hlint

private lemma continuousOn_Ici_of_lip {f : ℝ → ℝ} {L : ℝ}
    (hlip : ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → |f t₁ - f t₂| ≤ L * |t₁ - t₂|) :
    ContinuousOn f (Ici (0 : ℝ)) := by
  refine Metric.continuousOn_iff.mpr fun t₀ ht₀ δ hδ ↦
    ⟨δ / (|L| + 1), by positivity, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f t - f t₀| ≤ L * |t - t₀| := hlip t ht t₀ ht₀
    _ ≤ |L| * |t - t₀| := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
    _ ≤ (|L| + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|L| + 1) * (δ / (|L| + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

private def leftTailOsc (w : ℝ → ℝ → ℝ) (uMinus t R : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ |w t x - uMinus|) '' Iic (-R))

private lemma leftTailOsc_bddAbove {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1) {t : ℝ} (ht : 0 ≤ t) (R : ℝ) :
    BddAbove ((fun x : ℝ ↦ |w t x - uMinus|) '' Iic (-R)) :=
  ⟨1, by rintro _ ⟨x, _, rfl⟩; rw [abs_le]; constructor <;> linarith [hw_bd t ht x]⟩

private lemma leftTailOsc_nonempty (w : ℝ → ℝ → ℝ) (uMinus t R : ℝ) :
    ((fun x : ℝ ↦ |w t x - uMinus|) '' Iic (-R)).Nonempty :=
  ⟨|w t (-R) - uMinus|, -R, le_rfl, rfl⟩

private lemma leftTailOsc_bounds {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1) {t : ℝ} (ht : 0 ≤ t) (R : ℝ) :
    0 ≤ leftTailOsc w uMinus t R ∧ leftTailOsc w uMinus t R ≤ 1 := by
  refine ⟨(abs_nonneg _).trans (le_csSup (leftTailOsc_bddAbove hw_bd huMinus_bd ht R)
    ⟨-R, le_rfl, rfl⟩), csSup_le (leftTailOsc_nonempty w uMinus t R) ?_⟩
  rintro _ ⟨x, _, rfl⟩; rw [abs_le]; constructor <;> linarith [hw_bd t ht x]

private lemma abs_sub_le_leftTailOsc {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {R x : ℝ} (hx : x ≤ -R) :
    |w t x - uMinus| ≤ leftTailOsc w uMinus t R :=
  le_csSup (leftTailOsc_bddAbove hw_bd huMinus_bd ht R) ⟨x, hx, rfl⟩

private lemma leftTailOsc_antitone_right {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    leftTailOsc w uMinus t R₂ ≤ leftTailOsc w uMinus t R₁ :=
  csSup_le_csSup (leftTailOsc_bddAbove hw_bd huMinus_bd ht R₁)
    (leftTailOsc_nonempty w uMinus t R₂) (image_mono (Iic_subset_Iic.mpr (neg_le_neg hR)))

private lemma leftTailOsc_time_lip {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1) {L_w M_V : ℝ}
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (R : ℝ) :
    |leftTailOsc w uMinus t₁ R - leftTailOsc w uMinus t₂ R| ≤ (L_w * M_V) * |t₁ - t₂| := by
  have hle : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
      leftTailOsc w uMinus s₁ R ≤ leftTailOsc w uMinus s₂ R + (L_w * M_V) * |s₁ - s₂| := by
    intro s₁ s₂ _ hs₂
    refine csSup_le (leftTailOsc_nonempty w uMinus s₁ R) ?_; rintro _ ⟨x, hx, rfl⟩
    have hdiff : |w s₁ x - w s₂ x| ≤ (L_w * M_V) * |s₁ - s₂| := by
      simpa only [sub_self, abs_zero, zero_add, mul_assoc] using hw_lip s₁ s₂ x x
    calc |w s₁ x - uMinus| = |(w s₂ x - uMinus) + (w s₁ x - w s₂ x)| := by ring_nf
      _ ≤ |w s₂ x - uMinus| + |w s₁ x - w s₂ x| := abs_add_le _ _
      _ ≤ leftTailOsc w uMinus s₂ R + (L_w * M_V) * |s₁ - s₂| :=
          add_le_add (abs_sub_le_leftTailOsc hw_bd huMinus_bd hs₂ hx) hdiff
  exact abs_le.mpr ⟨by have h := hle t₂ t₁ ht₂ ht₁; rw [abs_sub_comm t₂ t₁] at h; linarith,
    by linarith [hle t₁ t₂ ht₁ ht₂]⟩

private def leftTailLim (w : ℝ → ℝ → ℝ) (uMinus t : ℝ) : ℝ :=
  ⨅ n : ℕ, leftTailOsc w uMinus t (n : ℝ)

private lemma leftTailLim_props {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1) {L_w M_V : ℝ}
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    {t : ℝ} (ht : 0 ≤ t) :
    (0 ≤ leftTailLim w uMinus t ∧ leftTailLim w uMinus t ≤ 1) ∧
    (∀ R : ℝ, leftTailLim w uMinus t ≤ leftTailOsc w uMinus t R) ∧
    Tendsto (fun n : ℕ ↦ leftTailOsc w uMinus t (n : ℝ)) atTop
      (𝓝 (leftTailLim w uMinus t)) ∧
    (∀ s : ℝ, 0 ≤ s →
      |leftTailLim w uMinus t - leftTailLim w uMinus s| ≤ (L_w * M_V) * |t - s|) := by
  have hbdd : ∀ τ : ℝ, 0 ≤ τ → BddBelow (Set.range fun n : ℕ ↦ leftTailOsc w uMinus τ (n : ℝ)) :=
    fun τ hτ ↦ ⟨0, by rintro _ ⟨n, rfl⟩; exact (leftTailOsc_bounds hw_bd huMinus_bd hτ n).1⟩
  have hanti : ∀ τ : ℝ, 0 ≤ τ → Antitone (fun n : ℕ ↦ leftTailOsc w uMinus τ (n : ℝ)) :=
    fun τ hτ m n hmn ↦ leftTailOsc_antitone_right hw_bd huMinus_bd hτ (Nat.cast_le.mpr hmn)
  have htend : Tendsto (fun n : ℕ ↦ leftTailOsc w uMinus t (n : ℝ)) atTop
      (𝓝 (leftTailLim w uMinus t)) := tendsto_atTop_ciInf (hanti t ht) (hbdd t ht)
  refine ⟨⟨le_ciInf fun n ↦ (leftTailOsc_bounds hw_bd huMinus_bd ht n).1,
      (ciInf_le (hbdd t ht) 0).trans
        (by simpa using (leftTailOsc_bounds hw_bd huMinus_bd ht 0).2)⟩,
    fun R ↦ ?_, htend, fun s hs ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge R
    exact (ciInf_le (hbdd t ht) n).trans (leftTailOsc_antitone_right hw_bd huMinus_bd ht hn)
  · exact le_of_tendsto (htend.sub (tendsto_atTop_ciInf (hanti s hs) (hbdd s hs))).abs
      (Eventually.of_forall fun n ↦ leftTailOsc_time_lip hw_bd huMinus_bd hw_lip ht hs (n : ℝ))

private lemma exists_ae_le_neg_sub_le {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    {uMinus : ℝ} (huMinus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ N₀ : ℕ, ∀ᵐ y : ℝ ∂volume, y ≤ -(N₀ : ℝ) → |u₀ y - uMinus| ≤ δ₀ := by
  have hmem := huMinus_lim (Metric.ball_mem_nhds uMinus hδ₀)
  rw [inf_comm, Filter.mem_map, Filter.mem_inf_principal, Filter.mem_atBot_sets] at hmem
  obtain ⟨R₀, hR₀⟩ := hmem
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-R₀)
  have hae_approx : ∀ᵐ y : ℝ ∂volume, y ∈ approxContSet u₀ univ := by
    rw [ae_iff, show {y : ℝ | y ∉ approxContSet u₀ univ} = univ \ approxContSet u₀ univ by
      ext y; simp]
    exact hu₀_meas.aemeasurable.measure_diff_approxContSet_eq_zero univ
  refine ⟨N₀, hae_approx.mono fun y hyS hy_le ↦ ?_⟩
  have hdist : dist (u₀ y) uMinus < δ₀ := hR₀ y (by linarith) hyS
  rw [Real.dist_eq] at hdist; exact hdist.le

private lemma leftTailOsc_step_bound {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (Function.uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧ (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    {T : ℝ} (_hT : 0 ≤ T) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {B₀ : ℝ}
    (hu₀_left : ∀ᵐ y : ℝ ∂volume, y ≤ -B₀ → |u₀ y - uMinus| ≤ δ₀)
    {B : ℝ} (hB : B₀ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (R : ℝ) :
    let M₁ : ℝ := max M_V |V uMinus|
    let c₀ : ℝ := Real.exp (-((K_V : ℝ) * L_w) * T)
    let C_k : ℝ := (4 * kernelBound η / ε) * (K_V : ℝ)
    leftTailOsc w uMinus t R ≤
      δ₀ + C_k * (∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ (B - M₁ * T)) +
        (1 / c₀ + 1) * ∫ z in Iic (-R + B + M₁ * T), kernelMeasRep ε η z := by
  intro M₁ c₀ C_k
  have hM₁_mv : M_V ≤ M₁ := le_max_left _ _
  have hM₁_vu : |V uMinus| ≤ M₁ := le_max_right _ _
  have hM₁_nn : 0 ≤ M₁ := hMV.trans hM₁_mv
  have hc₀ : 0 < c₀ := Real.exp_pos _
  have hw_space : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
  let g₁ : ℝ → ℝ := fun y ↦ charLine V w t y 0
  let g₀ : ℝ → ℝ := fun y ↦ y + V uMinus * t
  let g₂ : ℝ → ℝ := fun y ↦ if y ≤ -B then g₁ y else g₁ (-B) + (y + B)
  have hbds := charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_space t 0
  have hg₁_strict : StrictMono g₁ := hbds.1
  have hg₁_lip :
      LipschitzWith ⟨Real.exp (((K_V : ℝ) * L_w) * |t - 0|), (Real.exp_pos _).le⟩ g₁ := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total y₁ y₂ with h | h
    · rw [abs_sub_comm (g₁ y₁), abs_sub_comm y₁,
        abs_of_nonneg (sub_nonneg.mpr (hg₁_strict.monotone h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hbds.2 y₁ y₂ h).2
    · rw [abs_of_nonneg (sub_nonneg.mpr (hg₁_strict.monotone h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hbds.2 y₂ y₁ h).2
  have hg₁_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c₀ * (y₂ - y₁) ≤ g₁ y₂ - g₁ y₁ := fun y₁ y₂ hy ↦ by
    have hexp_le : c₀ ≤ Real.exp (-((K_V : ℝ) * L_w) * |t - 0|) := Real.exp_le_exp.mpr
      (by rw [sub_zero, abs_of_nonneg ht.1]; nlinarith [ht.2, mul_nonneg K_V.coe_nonneg hLw])
    exact (mul_le_mul_of_nonneg_right hexp_le (sub_nonneg.mpr hy)).trans (hbds.2 y₁ y₂ hy).1
  have hg₀_lip : LipschitzWith 1 g₀ :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simp [g₀, Real.dist_eq]
  have hg₀_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → (1 : ℝ) * (y₂ - y₁) ≤ g₀ y₂ - g₀ y₁ := fun y₁ y₂ _ ↦ by
    dsimp [g₀]; linarith
  have hg₀_strict : StrictMono g₀ := fun _ _ h ↦ by dsimp [g₀]; linarith
  have hg₂_strict : StrictMono g₂ := fun y₁ y₂ hy ↦ by
    dsimp [g₂]; split_ifs with h1 h2 h2
    · exact hg₁_strict hy
    · exact (hg₁_strict.monotone h1).trans_lt (by linarith)
    all_goals linarith
  have hg₂_cont : Continuous g₂ := Continuous.if_le hg₁_lip.continuous
    (continuous_const.add (continuous_id.add continuous_const)) continuous_id continuous_const
    fun y hy ↦ by rw [hy]; ring
  have hchar_time : ∀ τ ∈ Set.Icc 0 t, ∀ y : ℝ, |charLine V w τ y 0 - y| ≤ M₁ * T :=
    fun τ hτ y ↦ by
      have h1 := charLine_time_diff_le hV_lip hw_cont hw_space hV_bd τ y 0
      rw [sub_zero, abs_of_nonneg hτ.1] at h1
      exact h1.trans (mul_le_mul hM₁_mv (hτ.2.trans ht.2) hτ.1 hM₁_nn)
  let Δ : ℝ := (K_V : ℝ) * ∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ (B - M₁ * T)
  have hφ_int : IntervalIntegrable (fun τ ↦ leftTailOsc w uMinus τ (B - M₁ * T)) volume 0 t :=
    ((continuousOn_Ici_of_lip (fun s₁ hs₁ s₂ hs₂ ↦
      leftTailOsc_time_lip hw_bd huMinus_bd hw_lip hs₁ hs₂ (B - M₁ * T))).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hΔ_nn : 0 ≤ Δ := mul_nonneg K_V.coe_nonneg (intervalIntegral.integral_nonneg ht.1
    fun τ hτ ↦ (leftTailOsc_bounds hw_bd huMinus_bd hτ.1 _).1)
  have hg₁_g₀_le : ∀ y : ℝ, y ≤ -B → |g₁ y - g₀ y| ≤ Δ := fun y hy ↦ by
    have hflow_cont : Continuous (fun τ ↦ charLine V w τ y 0) :=
      continuous_iff_continuousAt.mpr fun τ ↦
        (charLine_hasDerivAt_of_lip hV_lip hw_cont hw_space y 0 τ).continuousAt
    have hcomp_cont : Continuous (fun τ ↦ V (w τ (charLine V w τ y 0))) :=
      hV_lip.continuous.comp (hw_cont.comp (continuous_id.prodMk hflow_cont))
    have hsub : g₁ y - g₀ y = ∫ τ in (0 : ℝ)..t, (V (w τ (charLine V w τ y 0)) - V uMinus) := by
      dsimp [g₁, g₀]
      rw [charLine_eq_integral_of_lip hV_lip hw_cont hw_space t y 0,
        show y + V uMinus * t = y + ∫ _ in (0 : ℝ)..t, V uMinus by simp [mul_comm],
        add_sub_add_left_eq_sub, intervalIntegral.integral_sub
          (hcomp_cont.intervalIntegrable 0 t) intervalIntegrable_const]
    rw [hsub, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    have hmono : ∫ τ in (0 : ℝ)..t, ‖V (w τ (charLine V w τ y 0)) - V uMinus‖ ≤
        ∫ τ in (0 : ℝ)..t, (K_V : ℝ) * leftTailOsc w uMinus τ (B - M₁ * T) := by
      refine intervalIntegral.integral_mono_on ht.1
        ((hcomp_cont.sub continuous_const).norm.intervalIntegrable 0 t)
        (hφ_int.const_mul (K_V : ℝ)) fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs]
      have hV := hV_lip.dist_le_mul (w τ (charLine V w τ y 0)) uMinus
      rw [Real.dist_eq, Real.dist_eq] at hV
      exact hV.trans (mul_le_mul_of_nonneg_left (abs_sub_le_leftTailOsc hw_bd huMinus_bd hτ.1
        (by linarith [(abs_le.mp (hchar_time τ hτ y)).2])) K_V.coe_nonneg)
    exact hmono.trans_eq (intervalIntegral.integral_const_mul (K_V : ℝ) _)
  have hg₂_g₀_le : ∀ y : ℝ, |g₂ y - g₀ y| ≤ Δ := fun y ↦ by
    dsimp [g₂]; split_ifs with hy
    · exact hg₁_g₀_le y hy
    · rw [show (g₁ (-B) + (y + B)) - g₀ y = g₁ (-B) - g₀ (-B) by dsimp [g₀]; ring]
      exact hg₁_g₀_le (-B) le_rfl
  obtain ⟨hkm_int, _, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  refine csSup_le (leftTailOsc_nonempty w uMinus t R) ?_; rintro _ ⟨x, hxR, rfl⟩
  have hw_eq := wStar_eq_integral_nonlocalKernel_charLine hε hV_lip hη hu₀_meas hu₀_bd
    hw_cont hLw hw_space hu_props ht.1 x
  change w t x = ∫ y : ℝ, nonlocalKernel ε η (x - g₁ y) * u₀ y at hw_eq
  have hf₁_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - g₁ y) * u₀ y) volume :=
    (hη.integral_nonlocalKernel_comp_bounds_of_expanding hε hc₀ hg₁_lip hg₁_exp
      hu₀_meas hu₀_bd x).1
  have hk₀_eq_sub : (fun y : ℝ ↦ nonlocalKernel ε η (x - g₀ y)) =
      fun y ↦ nonlocalKernel ε η ((x - V uMinus * t) - y) := by ext y; dsimp [g₀]; ring_nf
  have hk₀_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - g₀ y)) volume := by
    rw [hk₀_eq_sub]; simpa [sub_eq_add_neg] using
      (hη.integrable_nonlocalKernel hε).comp_sub_left (x - V uMinus * t)
  have hk₀_one : ∫ y : ℝ, nonlocalKernel ε η (x - g₀ y) = 1 := by
    rw [hk₀_eq_sub]; simpa [sub_eq_add_neg] using (MeasureTheory.integral_sub_left_eq_self
      (nonlocalKernel ε η) volume (x - V uMinus * t)).trans (hη.integral_nonlocalKernel hε)
  have hf₀_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - g₀ y) * uMinus) volume :=
    hk₀_int.mul_const uMinus
  have huMinus_eq : uMinus = ∫ y : ℝ, nonlocalKernel ε η (x - g₀ y) * uMinus := by
    rw [integral_mul_const, hk₀_one, one_mul]
  let f₁ : ℝ → ℝ := fun y ↦ nonlocalKernel ε η (x - g₁ y) * u₀ y
  let f₀ : ℝ → ℝ := fun y ↦ nonlocalKernel ε η (x - g₀ y) * uMinus
  have hdiff_int : Integrable (fun y : ℝ ↦ |f₁ y - f₀ y|) volume := (hf₁_int.sub hf₀_int).abs
  have hsplit : |w t x - uMinus| ≤
      (∫ y in Iic (-B), |f₁ y - f₀ y|) + (∫ y in Ioi (-B), |f₁ y - f₀ y|) := by
    rw [hw_eq, huMinus_eq, ← integral_sub hf₁_int hf₀_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Real.norm_eq_abs]
    have hcompl := integral_add_compl (s := Iic (-B)) measurableSet_Iic hdiff_int
    rw [compl_Iic] at hcompl; exact hcompl.symm.le
  have hleft_bd : ∫ y in Iic (-B), |f₁ y - f₀ y| ≤ (4 * kernelBound η / ε) * Δ + δ₀ := by
    obtain ⟨habs_int, habs_le⟩ := hη.integral_abs_nonlocalKernel_comp_sub_le_of_expanding hε
      (c := 1) one_pos hg₀_lip hg₀_exp hg₂_strict hg₂_cont x hΔ_nn hg₂_g₀_le
    have hk₀δ_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η (x - g₀ y) * δ₀) volume :=
      hk₀_int.mul_const δ₀
    have hae_le : ∀ᵐ y ∂(volume.restrict (Iic (-B))),
        |f₁ y - f₀ y| ≤ |nonlocalKernel ε η (x - g₀ y) - nonlocalKernel ε η (x - g₂ y)| +
          nonlocalKernel ε η (x - g₀ y) * δ₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hu₀_bd,
        ae_restrict_of_ae hu₀_left] with y hy hyu hyle
      have hyB : y ≤ -B := mem_Iic.mp hy
      have hdecomp : f₁ y - f₀ y =
          (nonlocalKernel ε η (x - g₂ y) - nonlocalKernel ε η (x - g₀ y)) * u₀ y +
            nonlocalKernel ε η (x - g₀ y) * (u₀ y - uMinus) := by
        dsimp [f₁, f₀, g₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hyB h]; ring
      have hk_nn : 0 ≤ nonlocalKernel ε η (x - g₀ y) := hη.nonlocalKernel_nonneg hε _
      refine (hdecomp ▸ abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_sub_comm (nonlocalKernel ε η (x - g₂ y)), abs_of_nonneg hyu.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hyu.2
      · rw [abs_mul, abs_of_nonneg hk_nn]
        exact mul_le_mul_of_nonneg_left (hyle (hyB.trans (neg_le_neg hB))) hk_nn
    have hmono := integral_mono_ae hdiff_int.restrict (habs_int.add hk₀δ_int).restrict hae_le
    have h1 : ∫ y in Iic (-B), |nonlocalKernel ε η (x - g₀ y) - nonlocalKernel ε η (x - g₂ y)| ≤
        (4 * kernelBound η / ε) * Δ := by
      rw [one_mul] at habs_le
      exact (setIntegral_le_integral (s := Iic (-B)) habs_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans habs_le
    have h2 : ∫ y in Iic (-B), nonlocalKernel ε η (x - g₀ y) * δ₀ ≤ δ₀ :=
      (setIntegral_le_integral (s := Iic (-B)) hk₀δ_int (Eventually.of_forall fun _ ↦
        mul_nonneg (hη.nonlocalKernel_nonneg hε _) hδ₀.le)).trans_eq
        (by rw [integral_mul_const, hk₀_one, one_mul])
    exact (hmono.trans_eq (integral_add habs_int.restrict hk₀δ_int.restrict)).trans
      (add_le_add h1 h2)
  have hright_bd : ∫ y in Ioi (-B), |f₁ y - f₀ y| ≤
      (1 / c₀ + 1) * ∫ z in Iic (-R + B + M₁ * T), kernelMeasRep ε η z := by
    let M_R : ℝ := -R + B + M₁ * T
    let k : ℝ → ℝ := (Iic M_R).indicator (kernelMeasRep ε η)
    have hk_meas : Measurable k := (hη.measurable_kernelMeasRep ε).indicator measurableSet_Iic
    have hk_int : Integrable k volume := hkm_int.indicator measurableSet_Iic
    have hk_nn : ∀ z : ℝ, 0 ≤ k z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ hkm_nn _) z
    have hk_eq : ∫ z : ℝ, k z = ∫ z in Iic M_R, kernelMeasRep ε η z :=
      integral_indicator measurableSet_Iic
    have hp₁ := integral_comp_sub_le_of_expanding hk_meas hk_int hk_nn hc₀ hg₁_lip hg₁_exp x
    have hp₀ := integral_comp_sub_le_of_expanding hk_meas hk_int hk_nn one_pos hg₀_lip hg₀_exp x
    have hae_sub : ∀ {g : ℝ → ℝ}, StrictMono g → ∀ᵐ y : ℝ ∂volume, x - g y ≠ 0 := fun hg ↦
      ae_iff.mpr (Set.Subsingleton.measure_zero (fun y₁ h1 y₂ h2 ↦ by
        simp only [not_not, sub_eq_zero] at h1 h2; exact hg.injective (h1.symm.trans h2)) volume)
    have hterm_le : ∀ {z u : ℝ}, 0 ≤ u → u ≤ 1 → z ≠ 0 → z ∈ Iic M_R →
        |nonlocalKernel ε η z * u| ≤ k z := fun {z u} hu0 hu1 hz0 hzM ↦ by
      rw [abs_mul, abs_of_nonneg (hη.nonlocalKernel_nonneg hε _), abs_of_nonneg hu0]
      refine (mul_le_of_le_one_right (hη.nonlocalKernel_nonneg hε _) hu1).trans_eq ?_
      dsimp [k]
      rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hz0, Set.indicator_of_mem hzM]
    have hae_le : ∀ᵐ y ∂(volume.restrict (Ioi (-B))),
        |f₁ y - f₀ y| ≤ k (x - g₁ y) + k (x - g₀ y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hu₀_bd,
        ae_restrict_of_ae (hae_sub hg₁_strict), ae_restrict_of_ae (hae_sub hg₀_strict)] with
          y hy hyu h1 h0
      have hg₁_mem : x - g₁ y ∈ Iic M_R := by
        have := (abs_le.mp (hchar_time t ⟨ht.1, le_rfl⟩ (-B))).1
        have := hg₁_strict (mem_Ioi.mp hy)
        dsimp [M_R, g₁] at *; rw [mem_Iic]; linarith [mem_Iic.mp hxR]
      have hg₀_mem : x - g₀ y ∈ Iic M_R := by
        have := (abs_le.mp hM₁_vu).1
        have : -M₁ * T ≤ V uMinus * t := by nlinarith [ht.1, ht.2, hM₁_nn]
        have : -B < y := mem_Ioi.mp hy
        dsimp [M_R, g₀]; rw [mem_Iic]; linarith [mem_Iic.mp hxR]
      exact (abs_sub (f₁ y) (f₀ y)).trans (add_le_add
        (hterm_le hyu.1 hyu.2 h1 hg₁_mem) (hterm_le huMinus_bd.1 huMinus_bd.2 h0 hg₀_mem))
    have hmono := integral_mono_ae hdiff_int.restrict (hp₁.1.add hp₀.1).restrict hae_le
    have h1 : ∫ y in Ioi (-B), k (x - g₁ y) ≤ (1 / c₀) * ∫ z in Iic M_R, kernelMeasRep ε η z :=
      (setIntegral_le_integral hp₁.1 (Eventually.of_forall fun _ ↦ hk_nn _)).trans (hk_eq ▸ hp₁.2)
    have h2 : ∫ y in Ioi (-B), k (x - g₀ y) ≤ 1 * ∫ z in Iic M_R, kernelMeasRep ε η z :=
      (setIntegral_le_integral (s := Ioi (-B)) hp₀.1
        (Eventually.of_forall fun _ ↦ hk_nn _)).trans
        (by simpa only [div_one, hk_eq] using hp₀.2)
    exact (hmono.trans_eq (integral_add hp₁.1.restrict hp₀.1.restrict)).trans
      ((add_le_add h1 h2).trans_eq (by ring))
  exact hsplit.trans ((add_le_add hleft_bd hright_bd).trans_eq (by dsimp [Δ, C_k]; ring))

end LeftAsymptoticHelpers

section LeftAsymptoticLimit

/-- **Uniform left asymptotic limit (`\eqref{e:limitew}`)**: for a global Lagrangian solution
`(u, w)` with bounded velocity `|V(w)| ≤ M_V` and admissible kernel `η`, if `u₀(y) → u_-` along
`approxContSet u₀ univ ⊓ atBot`, then `w(t, x) → u_-` as `x → -∞` uniformly for `t ∈ [0, T]`. -/
theorem tendsto_wStar_atBot_uniform {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    (huMinus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus))
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (Function.uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, x ≤ -R → |w t x - uMinus| ≤ δ := by
  let M₁ : ℝ := max M_V |V uMinus|
  let c₀ : ℝ := Real.exp (-((K_V : ℝ) * L_w) * T)
  let C_k : ℝ := (4 * kernelBound η / ε) * (K_V : ℝ)
  have hM₁_nn : 0 ≤ M₁ := hMV.trans (le_max_left _ _)
  have hCk_nn : 0 ≤ C_k := mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (kernelBound_nonneg η)) hε.le) K_V.coe_nonneg
  obtain ⟨hkm_int, _, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  have hψ_step : ∀ {δ₀ : ℝ}, 0 < δ₀ → ∀ t ∈ Set.Icc 0 T,
      leftTailLim w uMinus t ≤ δ₀ + C_k * ∫ τ in (0 : ℝ)..t, leftTailLim w uMinus τ := by
    intro δ₀ hδ₀ t ht
    obtain ⟨N₀, hu₀_left⟩ := exists_ae_le_neg_sub_le hu₀_meas huMinus_lim hδ₀
    have hB_step : ∀ n : ℕ, leftTailLim w uMinus t ≤
        δ₀ + C_k * ∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ ((N₀ : ℝ) + n) := by
      intro n
      let B : ℝ := (N₀ : ℝ) + M₁ * T + n
      have hB : (N₀ : ℝ) ≤ B := by dsimp [B]; linarith [mul_nonneg hM₁_nn hT]
      have hB_sub : B - M₁ * T = (N₀ : ℝ) + n := by dsimp [B]; ring
      have hR_step : ∀ m : ℕ, leftTailLim w uMinus t ≤
          δ₀ + C_k * (∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ ((N₀ : ℝ) + n)) +
            (1 / c₀ + 1) * ∫ z in Iic (-(m : ℝ) + B + M₁ * T), kernelMeasRep ε η z := by
        intro m
        refine (leftTailLim_props hw_bd huMinus_bd hw_lip ht.1).2.1 (m : ℝ) |>.trans ?_
        have hst := leftTailOsc_step_bound hε hV_lip hη hu₀_meas hu₀_bd huMinus_bd hw_bd hw_cont
          hLw hMV hw_lip hV_bd hu_props hT hδ₀ hu₀_left hB ht (m : ℝ)
        change leftTailOsc w uMinus t (m : ℝ) ≤
          δ₀ + C_k * (∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ (B - M₁ * T)) +
            (1 / c₀ + 1) * ∫ z in Iic (-(m : ℝ) + B + M₁ * T), kernelMeasRep ε η z at hst
        rwa [hB_sub] at hst
      have htail_lim : Tendsto (fun m : ℕ ↦
          ∫ z in Iic (-(m : ℝ) + B + M₁ * T), kernelMeasRep ε η z) atTop (𝓝 0) := by
        have hpt : ∀ᵐ z : ℝ ∂volume, Tendsto (fun m : ℕ ↦
            (Iic (-(m : ℝ) + B + M₁ * T)).indicator (kernelMeasRep ε η) z) atTop (𝓝 (0 : ℝ)) :=
          Eventually.of_forall fun z ↦ by
            obtain ⟨M, hM⟩ := exists_nat_gt (B + M₁ * T - z)
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
            have hm_real : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
            have hnot : z ∉ Iic (-(m : ℝ) + B + M₁ * T) := by rw [mem_Iic, not_le]; linarith
            dsimp only; rw [Set.indicator_of_notMem hnot]
        have hlim0 := tendsto_integral_of_dominated_convergence (kernelMeasRep ε η)
          (fun m ↦ (hkm_int.indicator measurableSet_Iic).aestronglyMeasurable) hkm_int
          (fun m ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs]
            by_cases hz : z ∈ Iic (-(m : ℝ) + B + M₁ * T)
            · rw [Set.indicator_of_mem hz, abs_of_nonneg (hkm_nn z)]
            · rw [Set.indicator_of_notMem hz, abs_zero]; exact hkm_nn z) hpt
        simp_rw [← integral_indicator measurableSet_Iic]
        simpa only [integral_zero] using hlim0
      have hRHS_lim : Tendsto (fun m : ℕ ↦
          δ₀ + C_k * (∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ ((N₀ : ℝ) + n)) +
            (1 / c₀ + 1) * ∫ z in Iic (-(m : ℝ) + B + M₁ * T), kernelMeasRep ε η z) atTop
          (𝓝 (δ₀ + C_k * ∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ ((N₀ : ℝ) + n))) := by
        simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x :=
          δ₀ + C_k * ∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ ((N₀ : ℝ) + n))).add
          ((tendsto_const_nhds (x := 1 / c₀ + 1)).mul htail_lim)
      exact ge_of_tendsto hRHS_lim (Eventually.of_forall hR_step)
    have hosc_int_lim : Tendsto (fun n : ℕ ↦
        ∫ τ in (0 : ℝ)..t, leftTailOsc w uMinus τ ((N₀ : ℝ) + n)) atTop
        (𝓝 (∫ τ in (0 : ℝ)..t, leftTailLim w uMinus τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun n ↦ (((continuousOn_Ici_of_lip (fun s₁ hs₁ s₂ hs₂ ↦
          leftTailOsc_time_lip hw_bd huMinus_bd hw_lip hs₁ hs₂ ((N₀ : ℝ) + n))).mono
          (by rw [uIoc_of_le ht.1]; exact fun _ hτ ↦ hτ.1.le)).aestronglyMeasurable
          measurableSet_uIoc))
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le ht.1] at hτ
          have hbd := leftTailOsc_bounds hw_bd huMinus_bd hτ.1.le ((N₀ : ℝ) + n)
          rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2)
        intervalIntegrable_const (Eventually.of_forall fun τ hτ ↦ by
          rw [uIoc_of_le ht.1] at hτ
          rw [show (fun n : ℕ ↦ leftTailOsc w uMinus τ ((N₀ : ℝ) + n)) =
              fun n : ℕ ↦ leftTailOsc w uMinus τ ((n + N₀ : ℕ) : ℝ) by
            ext n; congr 1; push_cast; ring]
          exact (leftTailLim_props hw_bd huMinus_bd hw_lip hτ.1.le).2.2.1.comp
            (tendsto_add_atTop_nat N₀))
    exact ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul hosc_int_lim))
      (Eventually.of_forall hB_step)
  have hψ_gronwall : ∀ t ∈ Set.Icc 0 T,
      leftTailLim w uMinus t ≤ 0 + C_k * ∫ τ in (0 : ℝ)..t, leftTailLim w uMinus τ := by
    intro t ht; rw [zero_add]
    exact le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ (hψ_step hδ₀ t ht).trans_eq (add_comm _ _)
  have hψ_cont : ContinuousOn (leftTailLim w uMinus) (Set.Icc 0 T) :=
    (continuousOn_Ici_of_lip fun s₁ hs₁ s₂ hs₂ ↦
      (leftTailLim_props hw_bd huMinus_bd hw_lip hs₁).2.2.2 s₂ hs₂).mono Icc_subset_Ici_self
  have hψ_zero : ∀ t ∈ Set.Icc 0 T, leftTailLim w uMinus t = 0 := fun t ht ↦
    le_antisymm ((gronwall_nonneg_le_const_add_integral hT le_rfl hCk_nn hψ_cont
      (fun τ hτ ↦ (leftTailLim_props hw_bd huMinus_bd hw_lip hτ.1).1.1) hψ_gronwall t ht).trans
      (by rw [mul_zero])) (leftTailLim_props hw_bd huMinus_bd hw_lip ht.1).1.1
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (L_w * M_V) * T / δ)
  let step : ℝ := T / ((K : ℝ) + 1)
  let tGrid (j : ℕ) : ℝ := (j : ℝ) * step
  have htGrid_mem : ∀ j ∈ Finset.range (K + 2), tGrid j ∈ Set.Icc 0 T := fun j hj ↦
    ⟨mul_nonneg (Nat.cast_nonneg j) (div_nonneg hT (by positivity)),
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (div_nonneg hT (by positivity))).trans_eq (mul_div_cancel₀ T (by positivity))⟩
  have hgrid_cover : ∀ t ∈ Set.Icc 0 T,
      ∃ j ∈ Finset.range (K + 2), |t - tGrid j| ≤ step := fun t ht ↦ by
    rcases eq_or_lt_of_le hT with rfl | hT_pos
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp [le_antisymm ht.2 ht.1, tGrid, step]⟩
    · have hstep_pos : 0 < step := div_pos hT_pos (by positivity)
      let j : ℕ := ⌊t / step⌋₊
      have hj_le : j ≤ K + 1 := Nat.floor_le_of_le ((div_le_iff₀ hstep_pos).mpr (ht.2.trans_eq
        (by rw [← mul_div_cancel₀ T (by positivity : (K : ℝ) + 1 ≠ 0)]; push_cast; rfl)))
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj_le), ?_⟩
      have h1 : tGrid j ≤ t :=
        (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht.1 hstep_pos.le))
      have h2 : t < tGrid (j + 1) := by
        simpa [tGrid] using (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one (t / step))
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [show tGrid (j + 1) - tGrid j = step by dsimp [tGrid]; push_cast; ring]
  have hgrid_radius : ∀ j ∈ Finset.range (K + 2),
      ∃ n : ℕ, leftTailOsc w uMinus (tGrid j) (n : ℝ) ≤ δ / 2 := fun j hj ↦ by
    have hlim := (leftTailLim_props hw_bd huMinus_bd hw_lip (htGrid_mem j hj).1).2.2.1
    rw [hψ_zero (tGrid j) (htGrid_mem j hj)] at hlim
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hlim (Metric.ball_mem_nhds 0 (half_pos hδ)))
    have hdist := hn n le_rfl
    rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (leftTailOsc_bounds hw_bd huMinus_bd (htGrid_mem j hj).1 n).1] at hdist
    exact ⟨n, hdist.le⟩
  classical
  let nOf (j : ℕ) : ℕ :=
    if hj : j ∈ Finset.range (K + 2) then Classical.choose (hgrid_radius j hj) else 0
  let N_max : ℕ := (Finset.range (K + 2)).sup nOf
  refine ⟨(N_max : ℝ), fun t ht x hx ↦ ?_⟩
  obtain ⟨j, hj, hjt⟩ := hgrid_cover t ht
  have hj_bound : leftTailOsc w uMinus (tGrid j) (N_max : ℝ) ≤ δ / 2 := by
    refine (leftTailOsc_antitone_right hw_bd huMinus_bd (htGrid_mem j hj).1
      (Nat.cast_le.mpr (Finset.le_sup (f := nOf) hj))).trans ?_
    dsimp [nOf]; split_ifs
    exact Classical.choose_spec (hgrid_radius j hj)
  have hstep_bound : (L_w * M_V) * step ≤ δ / 2 := by
    have hmul : 2 * (L_w * M_V) * T < ((K : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).mp (hK.trans (lt_add_one (K : ℝ)))
    rw [show (L_w * M_V) * step = (2 * (L_w * M_V) * T) / (2 * ((K : ℝ) + 1)) by
      dsimp [step]; field_simp]
    exact ((div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)).le
  have htime_lip : |leftTailOsc w uMinus t (N_max : ℝ) -
      leftTailOsc w uMinus (tGrid j) (N_max : ℝ)| ≤ δ / 2 :=
    (leftTailOsc_time_lip hw_bd huMinus_bd hw_lip ht.1 (htGrid_mem j hj).1 (N_max : ℝ)).trans
      ((mul_le_mul_of_nonneg_left hjt (mul_nonneg hLw hMV)).trans hstep_bound)
  exact (abs_sub_le_leftTailOsc hw_bd huMinus_bd ht.1 hx).trans
    (by linarith [(abs_le.mp htime_lip).2])

/-- Pointwise left asymptotic limit `\lim_{x → -∞} w(t, x) = u_-` for every `t ≥ 0`
(`\eqref{e:limitew}`). -/
theorem tendsto_wStar_atBot {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    (huMinus_lim : Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atBot) (𝓝 uMinus))
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (Function.uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y)) :
    ∀ t : ℝ, 0 ≤ t → Tendsto (w t) atBot (𝓝 uMinus) := by
  intro t ht; rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨R, hR⟩ := tendsto_wStar_atBot_uniform hε hV_lip hη hu₀_meas hu₀_bd huMinus_bd
    huMinus_lim hw_bd hw_cont hLw hMV hw_lip hV_bd hu_props (le_max_right t 0)
    (δ / 2) (half_pos hδ)
  exact eventually_atBot.mpr ⟨-R, fun x hx ↦
    (Real.dist_eq (w t x) uMinus ▸ hR t ⟨ht, le_max_left t 0⟩ x hx).trans_lt (half_lt_self hδ)⟩

/-- Uniform left asymptotic limit specialized to initial data with a classical limit
`Tendsto u₀ atBot (𝓝 uMinus)`. -/
theorem tendsto_wStar_atBot_uniform_of_tendsto_atBot {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    {uMinus : ℝ} (huMinus_bd : 0 ≤ uMinus ∧ uMinus ≤ 1)
    (huMinus_lim : Tendsto u₀ atBot (𝓝 uMinus))
    {u w : ℝ → ℝ → ℝ} (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1)
    (hw_cont : Continuous (Function.uncurry w))
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V)
    (hu_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u t x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, x ≤ -R → |w t x - uMinus| ≤ δ :=
  tendsto_wStar_atBot_uniform hε hV_lip hη hu₀_meas hu₀_bd huMinus_bd
    (huMinus_lim.mono_left inf_le_right) hw_bd hw_cont hLw hMV hw_lip hV_bd hu_props hT

end LeftAsymptoticLimit

end Papers.arxiv_2311_14528
