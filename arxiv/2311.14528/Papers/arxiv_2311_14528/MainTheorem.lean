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

public import Papers.arxiv_2311_14528.KernelApprox
public import Papers.arxiv_2311_14528.TVRegular
public import Papers.arxiv_2311_14528.WeakUniqueness

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import Mathlib.Tactic

/-!
# Theorem 2.1 and Lipschitz Regularity for `arXiv:2311.14528` (`\S\ref{ss:app}`)

This module completes the rigorous proof of Theorem 2.1 (`\label{t:main}`, `\eqref{e:tv}`) and
global Lipschitz regularity (`\S\ref{s:heu}`) of `arXiv:2311.14528v1` for general admissible
data `u₀` (`\eqref{e:u0}`, `TotVar u₀ < ∞`) and convex admissible kernels `η` (`\eqref{e:eta}`,
`\eqref{eqn:convex}`):

* `lagrangian_w_sup_diff_le`: quantitative `L^∞([0, T] × ℝ)` stability estimate comparing two
  global Lagrangian solutions `(u₁, w₁)` and `(u₂, w₂)` with distinct kernels `η₁, η₂` and
  initial data `u₀₁, u₀₂`, proved via characteristic Gronwall and expanding-pullback kernel bounds.
* `tendsto_wStar_approx_uniform`: uniform convergence on compact time strips `[0, T] × ℝ` of
  regularized Lagrangian solutions `(u_n, w_n)` for `(ηApprox η n, u₀Approx u₀ uPlus n)` to
  `(uStar, wStar)`.
* `theorem_2_1_lagrangian`, `theorem_2_1_totalVariation_nonincreasing`, and
  `theorem_wStar_lipschitz`: existence, uniqueness, global `[0, 1]` bounds, global space-time
  Lipschitz regularity, and whole-line total-variation monotonicity `TotVar(w(t)) ≤ TotVar(w(0)) ≤
  TotVar(u₀)` for every weak solution of `\eqref{e:nlc}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Non-negative Time Extension (`wPos`) and Global Lagrangian Bridge -/

section WPosBridge

private def wPos (w : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  w (max 0 τ) x

private lemma wPos_eq_of_nonneg {w : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wPos w t x = w t x := by
  simp [wPos, max_eq_right ht]

private lemma wPos_bounds {w : ℝ → ℝ → ℝ}
    (hw_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1) (τ x : ℝ) :
    0 ≤ wPos w τ x ∧ wPos w τ x ≤ 1 :=
  hw_bd (max 0 τ) (le_max_left 0 τ) x

private lemma wPos_lip {w : ℝ → ℝ → ℝ} {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (t₁ t₂ x₁ x₂ : ℝ) :
    |wPos w t₁ x₁ - wPos w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by
  have hmax : |max 0 t₁ - max 0 t₂| ≤ |t₁ - t₂| := by
    rcases le_total 0 t₁ with h1 | h1 <;> rcases le_total 0 t₂ with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left h1, max_eq_left h2]
  calc |wPos w t₁ x₁ - wPos w t₂ x₂|
      ≤ L_w * (|x₁ - x₂| + M_V * |max 0 t₁ - max 0 t₂|) := hw_lip (max 0 t₁) (max 0 t₂) x₁ x₂
    _ ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|) := by gcongr

private lemma vel_bound_of_unit_bounds {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) :
    |V u| ≤ picardVelBound V K_V := by
  have hV := hV_lip.dist_le_mul u 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hu.1] at hV
  calc |V u| = |(V u - V 0) + V 0| := by ring_nf
    _ ≤ |V u - V 0| + |V 0| := abs_add_le _ _
    _ ≤ (K_V : ℝ) * 1 + |V 0| := by gcongr; exact hV.trans (by nlinarith [K_V.coe_nonneg])
    _ ≤ picardVelBound V K_V := by rw [picardVelBound_def]; linarith [K_V.coe_nonneg]

private lemma exists_wPos_lagrangian_solution {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V) (hV_anti : Antitone V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ x ∂volume, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    let L_w : ℝ := 8 * kernelBound η / ε
    let M_V : ℝ := picardVelBound V K_V
    ∃ u w : ℝ → ℝ → ℝ,
      AEStronglyMeasurable (uncurry u) (volume.restrict (Ici (0 : ℝ) ×ˢ univ)) ∧
      (∀ t : ℝ, 0 ≤ t → AEStronglyMeasurable (u t) volume ∧
        (∀ᵐ x ∂volume, 0 ≤ u t x ∧ u t x ≤ 1) ∧
        (∀ x : ℝ, nonlocalConv ε η (u t) x = w t x) ∧
        (∀ a b : ℝ, a ≤ b →
          ∫ x in a..b, u t x =
            ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y)) ∧
      (∀ t x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1) ∧
      (∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|)) ∧
      (∀ τ x : ℝ, |V (w τ x)| ≤ M_V) ∧
      (∀ x : ℝ, w 0 x = nonlocalConv ε η u₀ x) ∧
      (∀ t s y : ℝ, |charLine V w t y s - y| ≤ M_V * |t - s|) ∧
      (∀ uPlus R : ℝ, (0 ≤ uPlus ∧ uPlus ≤ 1) → (∀ᵐ z ∂volume, R < z → u₀ z = uPlus) →
        (∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, R ≤ y → charLine V w t y 0 = y + V uPlus * t) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, R + V uPlus * t ≤ x → w t x = uPlus)) := by
  intro L_w M_V
  obtain ⟨u, wRaw, hu_meas, huRaw_props, hwRaw_bd, hwRaw_lip, _, hwRaw₀_eq, _, _, _, htail⟩ :=
    exists_global_lagrangian_solution hε hV_lip hV_anti hη hu₀_meas hu₀_bd
  have hLw : 0 ≤ L_w := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  have hMV : 0 ≤ M_V := (picardVelBound_pos V K_V).le
  let w : ℝ → ℝ → ℝ := wPos wRaw
  have hw_bd : ∀ t x : ℝ, 0 ≤ w t x ∧ w t x ≤ 1 := wPos_bounds hwRaw_bd
  have hw_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w t₁ x₁ - w t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|) :=
    wPos_lip hLw hMV hwRaw_lip
  have hw_cont : Continuous (uncurry w) := continuous_uncurry_of_joint_lip hLw hMV hw_lip
  have hwRaw_cont : Continuous (uncurry wRaw) :=
    continuous_uncurry_of_joint_lip hLw hMV hwRaw_lip
  have hw_sp : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw_lip τ τ x₁ x₂
  have hwRaw_sp : ∀ τ x₁ x₂ : ℝ, |wRaw τ x₁ - wRaw τ x₂| ≤ L_w * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hwRaw_lip τ τ x₁ x₂
  have hw_eq : ∀ τ : ℝ, 0 ≤ τ → ∀ x : ℝ, w τ x = wRaw τ x := fun τ hτ x ↦
    wPos_eq_of_nonneg hτ x
  have hX_eq : ∀ t s y : ℝ, 0 ≤ t → 0 ≤ s → charLine V w t y s = charLine V wRaw t y s :=
    fun t s y ht hs ↦
      charLine_eq_of_eq_on_nonneg hV_lip hw_cont hwRaw_cont hw_sp hwRaw_sp hw_eq ht hs y
  have hV_bd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V := fun τ x ↦
    vel_bound_of_unit_bounds hV_lip (hw_bd τ x)
  refine ⟨u, w, hu_meas, fun t ht ↦ ?_, hw_bd, hw_lip, hV_bd, fun x ↦ ?_,
    fun t s y ↦ charLine_time_diff_le hV_lip hw_cont hw_sp hV_bd t y s,
    fun uPlus R huPlus htail_u₀ ↦ ?_⟩
  · obtain ⟨hm, hbd, hconv, hint⟩ := huRaw_props t ht
    refine ⟨hm, hbd, fun x ↦ ?_, fun a b hab ↦ ?_⟩
    · rw [hw_eq t ht x]; exact hconv x
    · rw [hX_eq 0 t a le_rfl ht, hX_eq 0 t b le_rfl ht]; exact hint a b hab
  · rw [hw_eq 0 le_rfl x]; exact hwRaw₀_eq x
  · obtain ⟨hXt, hwt, _⟩ := htail uPlus R huPlus htail_u₀
    exact ⟨fun t ht y hy ↦ by rw [hX_eq t 0 y ht le_rfl]; exact hXt t ht y hy,
      fun t ht x hx ↦ by rw [hw_eq t ht x]; exact hwt t ht x hx⟩

end WPosBridge

/-! ### Expanding-Pullback `L¹` Estimate for Two Admissible Kernels -/

section PullbackL1Estimate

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

private lemma integral_abs_nonlocalKernel_sub_comp_le_of_expanding {ε : ℝ} (hε : 0 < ε)
    {η₁ η₂ : ℝ → ℝ} (hη₁ : IsAdmissibleKernel η₁) (hη₂ : IsAdmissibleKernel η₂)
    {g : ℝ → ℝ} {c : ℝ} {K : NNReal} (hc : 0 < c) (hg_lip : LipschitzWith K g)
    (hg_exp : ∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ g y₂ - g y₁) (x : ℝ) :
    Integrable (fun y : ℝ ↦
      |nonlocalKernel ε η₁ (x - g y) - nonlocalKernel ε η₂ (x - g y)|) volume ∧
    ∫ y : ℝ, |nonlocalKernel ε η₁ (x - g y) - nonlocalKernel ε η₂ (x - g y)| ≤
      (1 / c) * ∫ z : ℝ, |η₁ z - η₂ z| := by
  let k : ℝ → ℝ := fun z ↦ |kernelMeasRep ε η₁ z - kernelMeasRep ε η₂ z|
  have hk_meas : Measurable k :=
    continuous_abs.measurable.comp
      ((hη₁.measurable_kernelMeasRep ε).sub (hη₂.measurable_kernelMeasRep ε))
  have hk_int : Integrable k volume :=
    ((hη₁.integrable_kernelMeasRep hε).1.sub (hη₂.integrable_kernelMeasRep hε).1).abs
  have hk_nn : ∀ z : ℝ, 0 ≤ k z := fun _ ↦ abs_nonneg _
  have hcomp := integral_comp_sub_le_of_expanding hk_meas hk_int hk_nn hc hg_lip hg_exp x
  have hg_strict : StrictMono g := fun y₁ y₂ hlt ↦ by
    have hpos : 0 < c * (y₂ - y₁) := mul_pos hc (sub_pos.mpr hlt)
    linarith [hg_exp y₁ y₂ hlt.le]
  have hae_ne : ∀ᵐ y : ℝ ∂volume, g y ≠ x := by
    have hsub : ({y : ℝ | g y = x} : Set ℝ).Subsingleton := fun _ hy₁ _ hy₂ ↦
      hg_strict.injective (hy₁.trans hy₂.symm)
    simp only [ae_iff, not_not]
    exact hsub.measure_zero volume
  have hae_comp :
      (fun y : ℝ ↦ |nonlocalKernel ε η₁ (x - g y) - nonlocalKernel ε η₂ (x - g y)|) =ᵐ[volume]
        fun y : ℝ ↦ k (x - g y) := by
    filter_upwards [hae_ne] with y hy
    have hne : x - g y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    dsimp [k]
    rw [hη₁.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hne,
      hη₂.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hne]
  have hscale : ∫ z : ℝ, k z = ∫ z : ℝ, |η₁ z - η₂ z| := by
    have hne0 : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := ae_iff.mpr (by simp)
    have hae_z : k =ᵐ[volume] fun z : ℝ ↦ ε⁻¹ * |η₁ (ε⁻¹ * z) - η₂ (ε⁻¹ * z)| := by
      filter_upwards [hne0] with z hz
      dsimp [k]
      rw [← hη₁.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hz,
        ← hη₂.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε hz,
        nonlocalKernel_apply, nonlocalKernel_apply, ← mul_sub, abs_mul,
        abs_of_nonneg (one_div_nonneg.mpr hε.le), one_div]
      simp only [div_eq_inv_mul]
    rw [integral_congr_ae hae_z, integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun t ↦ |η₁ t - η₂ t|) ε⁻¹,
      inv_inv, abs_of_pos hε, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  refine ⟨hcomp.1.congr hae_comp.symm, ?_⟩
  rw [integral_congr_ae hae_comp, ← hscale]
  exact hcomp.2

end PullbackL1Estimate

/-! ### Quantitative Stability for Global Lagrangian Solutions (`§4.2`) -/

section QuantitativeStability

private lemma continuousOn_Icc_of_lip {T L : ℝ}
    {f : ℝ → ℝ} (hlip : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T, |f t₁ - f t₂| ≤ L * |t₁ - t₂|) :
    ContinuousOn f (Icc (0 : ℝ) T) := by
  refine Metric.continuousOn_iff.mpr fun t₀ ht₀ δ hδ ↦
    ⟨δ / (|L| + 1), by positivity, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f t - f t₀| ≤ L * |t - t₀| := hlip t ht t₀ ht₀
    _ ≤ |L| * |t - t₀| := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
    _ ≤ (|L| + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|L| + 1) * (δ / (|L| + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma charLine_expanding_and_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_w : ℝ} (hLw : 0 ≤ L_w) (hw_sp : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_w * |x₁ - x₂|)
    {t T : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let c : ℝ := Real.exp (-((K_V : ℝ) * L_w) * T)
    let K : ℝ := Real.exp (((K_V : ℝ) * L_w) * T)
    StrictMono (fun y ↦ charLine V w t y 0) ∧
    Continuous (fun y ↦ charLine V w t y 0) ∧
    LipschitzWith ⟨K, (Real.exp_pos _).le⟩ (fun y ↦ charLine V w t y 0) ∧
    (∀ y₁ y₂ : ℝ, y₁ ≤ y₂ → c * (y₂ - y₁) ≤ charLine V w t y₂ 0 - charLine V w t y₁ 0) := by
  intro c K
  have hexp := charLine_exp_bounds_of_lip hV_lip hw_cont hLw hw_sp t 0
  have hKL_nn : 0 ≤ (K_V : ℝ) * L_w := mul_nonneg K_V.coe_nonneg hLw
  have hc_le : c ≤ Real.exp (-((K_V : ℝ) * L_w) * |t - 0|) := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero, abs_of_nonneg ht.1]
    nlinarith [ht.2]
  have hK_le : Real.exp (((K_V : ℝ) * L_w) * |t - 0|) ≤ K := by
    refine Real.exp_le_exp.mpr ?_
    rw [sub_zero, abs_of_nonneg ht.1]
    nlinarith [ht.2]
  have hlip : LipschitzWith ⟨K, (Real.exp_pos _).le⟩ (fun y ↦ charLine V w t y 0) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total y₁ y₂ with h12 | h21
    · have h := (hexp.2 y₁ y₂ h12).2
      have hnn : 0 ≤ charLine V w t y₂ 0 - charLine V w t y₁ 0 :=
        sub_nonneg.mpr (hexp.1.monotone h12)
      rw [abs_sub_comm (charLine V w t y₁ 0), abs_of_nonneg hnn, abs_sub_comm y₁,
        abs_of_nonneg (sub_nonneg.mpr h12)]
      exact h.trans (mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr h12))
    · have h := (hexp.2 y₂ y₁ h21).2
      have hnn : 0 ≤ charLine V w t y₁ 0 - charLine V w t y₂ 0 :=
        sub_nonneg.mpr (hexp.1.monotone h21)
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact h.trans (mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr h21))
  refine ⟨hexp.1, hlip.continuous, hlip, fun y₁ y₂ h12 ↦
    le_trans (mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr h12)) (hexp.2 y₁ y₂ h12).1⟩

private lemma ae_nonlocalKernel_comp_le {ε : ℝ} (hε : 0 < ε)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {g : ℝ → ℝ} (hg_strict : StrictMono g) (x : ℝ) :
    ∀ᵐ y : ℝ ∂volume, nonlocalKernel ε η (x - g y) ≤ kernelBound η / ε := by
  have hae_ne : ∀ᵐ y : ℝ ∂volume, g y ≠ x := by
    have hsub : ({y : ℝ | g y = x} : Set ℝ).Subsingleton := fun _ hy₁ _ hy₂ ↦
      hg_strict.injective (hy₁.trans hy₂.symm)
    simp only [ae_iff, not_not]
    exact hsub.measure_zero volume
  filter_upwards [hae_ne] with y hy
  have hne : (x - g y) / ε ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hy)) hε.ne'
  rw [nonlocalKernel_apply, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hε.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hη.le_kernelBound_of_neg hlt
  · have hnot : (x - g y) / ε ∉ tsupport η := fun hm ↦ by
      linarith [mem_Iic.mp (hη.tsupport_subset hm)]
    rw [image_eq_zero_of_notMem_tsupport hnot]
    exact kernelBound_nonneg η

/-- Quantitative `L^∞([0, T] × ℝ)` stability estimate comparing two global Lagrangian solutions
`(u₁, w₁)` and `(u₂, w₂)` with admissible kernels `η₁, η₂` and initial data `u₀₁, u₀₂`. -/
theorem lagrangian_w_sup_diff_le {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η₁ η₂ : ℝ → ℝ} (hη₁ : IsAdmissibleKernel η₁) (hη₂ : IsAdmissibleKernel η₂)
    {u₀₁ u₀₂ : ℝ → ℝ}
    (hu₀₁_meas : AEStronglyMeasurable u₀₁ volume)
    (hu₀₁_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀₁ y ∧ u₀₁ y ≤ 1)
    (hu₀₂_meas : AEStronglyMeasurable u₀₂ volume)
    (hu₀₂_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀₂ y ∧ u₀₂ y ≤ 1)
    {u₁ w₁ u₂ w₂ : ℝ → ℝ → ℝ}
    (hw₁_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w₁ t x ∧ w₁ t x ≤ 1)
    (hw₂_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ w₂ t x ∧ w₂ t x ≤ 1)
    {L_w₁ M_V₁ L_w₂ M_V₂ : ℝ}
    (hLw₁ : 0 ≤ L_w₁) (hMV₁ : 0 ≤ M_V₁)
    (hw₁_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w₁ t₁ x₁ - w₁ t₂ x₂| ≤ L_w₁ * (|x₁ - x₂| + M_V₁ * |t₁ - t₂|))
    (hLw₂ : 0 ≤ L_w₂) (hMV₂ : 0 ≤ M_V₂)
    (hw₂_lip : ∀ t₁ t₂ x₁ x₂ : ℝ, |w₂ t₁ x₁ - w₂ t₂ x₂| ≤ L_w₂ * (|x₁ - x₂| + M_V₂ * |t₁ - t₂|))
    (hu₁_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u₁ t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u₁ t x ∧ u₁ t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η₁ (u₁ t) x = w₁ t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u₁ t x = ∫ y in (charLine V w₁ 0 a t)..(charLine V w₁ 0 b t), u₀₁ y))
    (hu₂_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (u₂ t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ u₂ t x ∧ u₂ t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η₂ (u₂ t) x = w₂ t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, u₂ t x = ∫ y in (charLine V w₂ 0 a t)..(charLine V w₂ 0 b t), u₀₂ y))
    {T : ℝ} (hT : 0 ≤ T) (B : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hu₀_tail : ∀ᵐ y : ℝ ∂volume, y ∉ Icc (-B) B → |u₀₁ y - u₀₂ y| ≤ γ) :
    let c₁ : ℝ := Real.exp (-((K_V : ℝ) * L_w₁) * T)
    let c₂ : ℝ := Real.exp (-((K_V : ℝ) * L_w₂) * T)
    let C_D : ℝ :=
      (4 * kernelBound η₁ / (c₁ * ε)) * (Real.exp (((K_V : ℝ) * L_w₁ + 1) * T) * (K_V : ℝ))
    let E : ℝ := (kernelBound η₁ / ε) * (∫ y in Icc (-B) B, |u₀₁ y - u₀₂ y|) +
      γ / c₂ + (1 / c₂) * ∫ z : ℝ, |η₁ z - η₂ z|
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |w₁ t x - w₂ t x| ≤ Real.exp ((C_D + 1) * T) * E := by
  intro c₁ c₂ C_D E
  have hw₁_cont : Continuous (uncurry w₁) := continuous_uncurry_of_joint_lip hLw₁ hMV₁ hw₁_lip
  have hw₂_cont : Continuous (uncurry w₂) := continuous_uncurry_of_joint_lip hLw₂ hMV₂ hw₂_lip
  have hw₁_sp : ∀ τ x₁ x₂ : ℝ, |w₁ τ x₁ - w₁ τ x₂| ≤ L_w₁ * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw₁_lip τ τ x₁ x₂
  have hw₂_sp : ∀ τ x₁ x₂ : ℝ, |w₂ τ x₁ - w₂ τ x₂| ≤ L_w₂ * |x₁ - x₂| := fun τ x₁ x₂ ↦ by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using hw₂_lip τ τ x₁ x₂
  let D : ℝ → ℝ := fun t ↦ sSup (Set.range fun x : ℝ ↦ |w₁ t x - w₂ t x|)
  have hD_bdd : ∀ t : ℝ, 0 ≤ t → BddAbove (Set.range fun x : ℝ ↦ |w₁ t x - w₂ t x|) :=
    fun t ht ↦ ⟨1, by
      rintro _ ⟨x, rfl⟩
      rw [abs_le]
      constructor <;> linarith [hw₁_bd t ht x, hw₂_bd t ht x]⟩
  have hD_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ D t := fun t ht ↦
    (abs_nonneg _).trans (le_csSup (hD_bdd t ht.1) ⟨0, rfl⟩)
  have hpt_le_D : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |w₁ t x - w₂ t x| ≤ D t := fun t ht x ↦
    le_csSup (hD_bdd t ht) ⟨x, rfl⟩
  have hD_lip : ∀ t₁ ∈ Icc (0 : ℝ) T, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |D t₁ - D t₂| ≤ (L_w₁ * M_V₁ + L_w₂ * M_V₂) * |t₁ - t₂| := by
    have hle : ∀ s₁ ∈ Icc (0 : ℝ) T, ∀ s₂ ∈ Icc (0 : ℝ) T,
        D s₁ ≤ D s₂ + (L_w₁ * M_V₁ + L_w₂ * M_V₂) * |s₁ - s₂| := by
      intro s₁ _ s₂ hs₂
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have hd1 : |w₁ s₁ x - w₁ s₂ x| ≤ (L_w₁ * M_V₁) * |s₁ - s₂| := by
        simpa only [sub_self, abs_zero, zero_add, mul_assoc] using hw₁_lip s₁ s₂ x x
      have hd2 : |w₂ s₁ x - w₂ s₂ x| ≤ (L_w₂ * M_V₂) * |s₁ - s₂| := by
        simpa only [sub_self, abs_zero, zero_add, mul_assoc] using hw₂_lip s₁ s₂ x x
      calc |w₁ s₁ x - w₂ s₁ x|
          = |(w₁ s₂ x - w₂ s₂ x) + (w₁ s₁ x - w₁ s₂ x) - (w₂ s₁ x - w₂ s₂ x)| := by ring_nf
        _ ≤ |w₁ s₂ x - w₂ s₂ x| + |w₁ s₁ x - w₁ s₂ x| + |w₂ s₁ x - w₂ s₂ x| := by
            linarith [abs_sub ((w₁ s₂ x - w₂ s₂ x) + (w₁ s₁ x - w₁ s₂ x)) (w₂ s₁ x - w₂ s₂ x),
              abs_add_le (w₁ s₂ x - w₂ s₂ x) (w₁ s₁ x - w₁ s₂ x)]
        _ ≤ D s₂ + (L_w₁ * M_V₁) * |s₁ - s₂| + (L_w₂ * M_V₂) * |s₁ - s₂| :=
            add_le_add (add_le_add (hpt_le_D s₂ hs₂.1 x) hd1) hd2
        _ = D s₂ + (L_w₁ * M_V₁ + L_w₂ * M_V₂) * |s₁ - s₂| := by ring
    intro t₁ ht₁ t₂ ht₂
    exact abs_le.mpr ⟨by have h := hle t₂ ht₂ t₁ ht₁; rw [abs_sub_comm t₂ t₁] at h; linarith,
      by linarith [hle t₁ ht₁ t₂ ht₂]⟩
  have hD_cont : ContinuousOn D (Icc 0 T) := continuousOn_Icc_of_lip hD_lip
  have hX_diff : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : ℝ,
      |charLine V w₁ t y 0 - charLine V w₂ t y 0| ≤
        (Real.exp (((K_V : ℝ) * L_w₁ + 1) * T) * (K_V : ℝ)) * ∫ s in (0 : ℝ)..t, D s := by
    intro t ht y
    let X₁ : ℝ → ℝ := fun τ ↦ charLine V w₁ τ y 0
    let X₂ : ℝ → ℝ := fun τ ↦ charLine V w₂ τ y 0
    let φ : ℝ → ℝ := fun τ ↦ |X₁ τ - X₂ τ|
    have hX₁_cont : Continuous X₁ := continuous_iff_continuousAt.mpr fun τ ↦
      (charLine_hasDerivAt_of_lip hV_lip hw₁_cont hw₁_sp y 0 τ).continuousAt
    have hX₂_cont : Continuous X₂ := continuous_iff_continuousAt.mpr fun τ ↦
      (charLine_hasDerivAt_of_lip hV_lip hw₂_cont hw₂_sp y 0 τ).continuousAt
    have hφ_cont : ContinuousOn φ (Icc 0 t) := (hX₁_cont.sub hX₂_cont).abs.continuousOn
    have hD_int_t : IntervalIntegrable D volume 0 t :=
      (hD_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hED_nn : 0 ≤ (K_V : ℝ) * ∫ s in (0 : ℝ)..t, D s := mul_nonneg K_V.coe_nonneg
      (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        hD_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    have hφ_le : ∀ τ ∈ Icc (0 : ℝ) t,
        φ τ ≤ (K_V : ℝ) * (∫ s in (0 : ℝ)..t, D s) +
          ((K_V : ℝ) * L_w₁) * ∫ s in (0 : ℝ)..τ, φ s := by
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      have h1 : X₁ τ = y + ∫ s in (0 : ℝ)..τ, V (w₁ s (X₁ s)) :=
        charLine_eq_integral_of_lip hV_lip hw₁_cont hw₁_sp τ y 0
      have h2 : X₂ τ = y + ∫ s in (0 : ℝ)..τ, V (w₂ s (X₂ s)) :=
        charLine_eq_integral_of_lip hV_lip hw₂_cont hw₂_sp τ y 0
      have hc1 : Continuous (fun s ↦ V (w₁ s (X₁ s))) :=
        hV_lip.continuous.comp (hw₁_cont.comp (continuous_id.prodMk hX₁_cont))
      have hc2 : Continuous (fun s ↦ V (w₂ s (X₂ s))) :=
        hV_lip.continuous.comp (hw₂_cont.comp (continuous_id.prodMk hX₂_cont))
      have hsub_eq : X₁ τ - X₂ τ =
          ∫ s in (0 : ℝ)..τ, (V (w₁ s (X₁ s)) - V (w₂ s (X₂ s))) := by
        rw [h1, h2, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ)]
      have hD_int_τ : IntervalIntegrable D volume 0 τ :=
        (hD_cont.mono
          (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτT.2)).intervalIntegrable
      have hφ_int_τ : IntervalIntegrable φ volume 0 τ :=
        (hφ_cont.mono (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)).intervalIntegrable
      have hmono_int : ∫ s in (0 : ℝ)..τ, |V (w₁ s (X₁ s)) - V (w₂ s (X₂ s))| ≤
          ∫ s in (0 : ℝ)..τ, ((K_V : ℝ) * D s + ((K_V : ℝ) * L_w₁) * φ s) := by
        refine intervalIntegral.integral_mono_on hτ.1
          ((hc1.sub hc2).abs.intervalIntegrable 0 τ)
          ((hD_int_τ.const_mul (K_V : ℝ)).add (hφ_int_τ.const_mul ((K_V : ℝ) * L_w₁))) ?_
        intro s hs
        have hV_s := hV_lip.dist_le_mul (w₁ s (X₁ s)) (w₂ s (X₂ s))
        rw [Real.dist_eq, Real.dist_eq] at hV_s
        have hsp : |w₁ s (X₁ s) - w₁ s (X₂ s)| ≤ L_w₁ * φ s := hw₁_sp s (X₁ s) (X₂ s)
        have hsup : |w₁ s (X₂ s) - w₂ s (X₂ s)| ≤ D s :=
          hpt_le_D s hs.1 (X₂ s)
        have htri : |w₁ s (X₁ s) - w₂ s (X₂ s)| ≤ L_w₁ * φ s + D s := by
          calc |w₁ s (X₁ s) - w₂ s (X₂ s)|
              ≤ |w₁ s (X₁ s) - w₁ s (X₂ s)| + |w₁ s (X₂ s) - w₂ s (X₂ s)| :=
                abs_sub_le _ _ _
            _ ≤ L_w₁ * φ s + D s := add_le_add hsp hsup
        calc |V (w₁ s (X₁ s)) - V (w₂ s (X₂ s))|
            ≤ (K_V : ℝ) * (L_w₁ * φ s + D s) :=
              hV_s.trans (mul_le_mul_of_nonneg_left htri K_V.coe_nonneg)
          _ = (K_V : ℝ) * D s + ((K_V : ℝ) * L_w₁) * φ s := by ring
      have hD_mono : ∫ s in (0 : ℝ)..τ, D s ≤ ∫ s in (0 : ℝ)..t, D s := by
        have hD_int_τt : IntervalIntegrable D volume τ t :=
          (hD_cont.mono
            (by rw [uIcc_of_le hτ.2]; exact Icc_subset_Icc hτ.1 ht.2)).intervalIntegrable
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hD_int_τ hD_int_τt
        have htail_nn : 0 ≤ ∫ s in τ..t, D s :=
          intervalIntegral.integral_nonneg hτ.2 fun s hs ↦
            hD_nn s ⟨hτ.1.trans hs.1, hs.2.trans ht.2⟩
        linarith
      calc φ τ = |∫ s in (0 : ℝ)..τ, (V (w₁ s (X₁ s)) - V (w₂ s (X₂ s)))| := by
            dsimp [φ]; rw [hsub_eq]
        _ ≤ ∫ s in (0 : ℝ)..τ, |V (w₁ s (X₁ s)) - V (w₂ s (X₂ s))| :=
            intervalIntegral.abs_integral_le_integral_abs hτ.1
        _ ≤ ∫ s in (0 : ℝ)..τ, ((K_V : ℝ) * D s + ((K_V : ℝ) * L_w₁) * φ s) := hmono_int
        _ = (K_V : ℝ) * (∫ s in (0 : ℝ)..τ, D s) +
              ((K_V : ℝ) * L_w₁) * ∫ s in (0 : ℝ)..τ, φ s := by
            rw [intervalIntegral.integral_add (hD_int_τ.const_mul _) (hφ_int_τ.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ (K_V : ℝ) * (∫ s in (0 : ℝ)..t, D s) +
              ((K_V : ℝ) * L_w₁) * ∫ s in (0 : ℝ)..τ, φ s := by
            gcongr
    have hgr := gronwall_nonneg_le_const_add_integral ht.1 hED_nn (mul_nonneg K_V.coe_nonneg hLw₁)
      hφ_cont (fun _ _ ↦ abs_nonneg _) hφ_le t (right_mem_Icc.mpr ht.1)
    have hexp_le : Real.exp (((K_V : ℝ) * L_w₁ + 1) * t) ≤
        Real.exp (((K_V : ℝ) * L_w₁ + 1) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    calc φ t ≤ Real.exp (((K_V : ℝ) * L_w₁ + 1) * t) * ((K_V : ℝ) * ∫ s in (0 : ℝ)..t, D s) := hgr
      _ ≤ Real.exp (((K_V : ℝ) * L_w₁ + 1) * T) * ((K_V : ℝ) * ∫ s in (0 : ℝ)..t, D s) := by
          gcongr
      _ = (Real.exp (((K_V : ℝ) * L_w₁ + 1) * T) * (K_V : ℝ)) * ∫ s in (0 : ℝ)..t, D s := by ring
  have hD_gronwall : ∀ t ∈ Icc (0 : ℝ) T, D t ≤ E + C_D * ∫ s in (0 : ℝ)..t, D s := by
    intro t ht
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    let g₁ : ℝ → ℝ := fun y ↦ charLine V w₁ t y 0
    let g₂ : ℝ → ℝ := fun y ↦ charLine V w₂ t y 0
    obtain ⟨_, _, hg₁_lip, hg₁_exp⟩ := charLine_expanding_and_lip hV_lip hw₁_cont hLw₁ hw₁_sp ht
    obtain ⟨hg₂_strict, hg₂_cont, hg₂_lip, hg₂_exp⟩ :=
      charLine_expanding_and_lip hV_lip hw₂_cont hLw₂ hw₂_sp ht
    have hc₁_pos : 0 < c₁ := Real.exp_pos _
    have hc₂_pos : 0 < c₂ := Real.exp_pos _
    have hw₁_eq : w₁ t x = ∫ y : ℝ, nonlocalKernel ε η₁ (x - g₁ y) * u₀₁ y :=
      wStar_eq_integral_nonlocalKernel_charLine hε hV_lip hη₁ hu₀₁_meas hu₀₁_bd hw₁_cont
        hLw₁ hw₁_sp hu₁_props ht.1 x
    have hw₂_eq : w₂ t x = ∫ y : ℝ, nonlocalKernel ε η₂ (x - g₂ y) * u₀₂ y :=
      wStar_eq_integral_nonlocalKernel_charLine hε hV_lip hη₂ hu₀₂_meas hu₀₂_bd hw₂_cont
        hLw₂ hw₂_sp hu₂_props ht.1 x
    have hΔ_nn : 0 ≤ (Real.exp (((K_V : ℝ) * L_w₁ + 1) * T) * (K_V : ℝ)) *
        ∫ s in (0 : ℝ)..t, D s :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le K_V.coe_nonneg)
        (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hD_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    have hTermA : |w₁ t x - ∫ y : ℝ, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y| ≤
        C_D * ∫ s in (0 : ℝ)..t, D s := by
      rw [hw₁_eq]
      have hst := (hη₁.nonlocalConv_comp_lipschitz_and_diff_le hε hu₀₁_meas hu₀₁_bd).2
        hc₁_pos hg₁_lip hg₁_exp hg₂_strict hg₂_cont hΔ_nn
        (fun y ↦ by rw [abs_sub_comm]; exact hX_diff t ht y) x
      exact hst.trans_eq (by dsimp [C_D]; ring)
    have hk₁_one := hη₁.integral_nonlocalKernel_comp_bounds_of_expanding hε hc₂_pos hg₂_lip hg₂_exp
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩) x
    have hk₁_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y)) volume := by
      simpa only [mul_one] using hk₁_one.1
    have hk₁_le : ∫ y : ℝ, nonlocalKernel ε η₁ (x - g₂ y) ≤ 1 / c₂ := by
      simpa only [mul_one] using hk₁_one.2.2
    have h12_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) volume :=
      (hη₁.integral_nonlocalKernel_comp_bounds_of_expanding hε hc₂_pos hg₂_lip hg₂_exp
        hu₀₁_meas hu₀₁_bd x).1
    have h22_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) volume :=
      (hη₁.integral_nonlocalKernel_comp_bounds_of_expanding hε hc₂_pos hg₂_lip hg₂_exp
        hu₀₂_meas hu₀₂_bd x).1
    have h23_int : Integrable (fun y : ℝ ↦ nonlocalKernel ε η₂ (x - g₂ y) * u₀₂ y) volume :=
      (hη₂.integral_nonlocalKernel_comp_bounds_of_expanding hε hc₂_pos hg₂_lip hg₂_exp
        hu₀₂_meas hu₀₂_bd x).1
    have hae_u_diff : ∀ᵐ y : ℝ ∂volume, |u₀₁ y - u₀₂ y| ≤ 1 := by
      filter_upwards [hu₀₁_bd, hu₀₂_bd] with y hy1 hy2
      rw [abs_le]; constructor <;> linarith
    have habs_int :
        Integrable (fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * |u₀₁ y - u₀₂ y|) volume := by
      refine hk₁_int.mono'
        (hk₁_int.aestronglyMeasurable.mul
          (continuous_abs.comp_aestronglyMeasurable (hu₀₁_meas.sub hu₀₂_meas))) ?_
      filter_upwards [hae_u_diff] with y hy
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hη₁.nonlocalKernel_nonneg hε (x - g₂ y)), abs_abs]
      exact mul_le_of_le_one_right (hη₁.nonlocalKernel_nonneg hε (x - g₂ y)) hy
    have hTermB : |(∫ y : ℝ, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) -
        ∫ y : ℝ, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y| ≤
        (kernelBound η₁ / ε) * (∫ y in Icc (-B) B, |u₀₁ y - u₀₂ y|) + γ / c₂ := by
      rw [← integral_sub h12_int h22_int]
      have heq_sub : (fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y -
            nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) =
          fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * (u₀₁ y - u₀₂ y) := by ext y; ring
      rw [heq_sub, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq_norm : (fun y : ℝ ↦ ‖nonlocalKernel ε η₁ (x - g₂ y) * (u₀₁ y - u₀₂ y)‖) =
          fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * |u₀₁ y - u₀₂ y| := by
        ext y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη₁.nonlocalKernel_nonneg hε (x - g₂ y))]
      rw [heq_norm, ← integral_add_compl (s := Icc (-B) B) measurableSet_Icc habs_int]
      have hint_on_B : IntegrableOn (fun y : ℝ ↦ |u₀₁ y - u₀₂ y|) (Icc (-B) B) volume := by
        refine (integrableOn_const (C := 1) isCompact_Icc.measure_lt_top.ne).mono'
          (continuous_abs.comp_aestronglyMeasurable (hu₀₁_meas.sub hu₀₂_meas)).restrict
          (ae_restrict_of_ae ?_)
        filter_upwards [hae_u_diff] with y hy
        rw [Real.norm_eq_abs, abs_abs]; exact hy
      have hB_le : ∫ y in Icc (-B) B, nonlocalKernel ε η₁ (x - g₂ y) * |u₀₁ y - u₀₂ y| ≤
          (kernelBound η₁ / ε) * ∫ y in Icc (-B) B, |u₀₁ y - u₀₂ y| := by
        rw [← integral_const_mul]
        refine integral_mono_ae habs_int.integrableOn (hint_on_B.const_mul _) ?_
        filter_upwards [ae_restrict_of_ae (ae_nonlocalKernel_comp_le hε hη₁ hg₂_strict x)]
          with y hy
        exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      have hBc_le : ∫ y in (Icc (-B) B)ᶜ, nonlocalKernel ε η₁ (x - g₂ y) * |u₀₁ y - u₀₂ y| ≤
          γ / c₂ := by
        have h1 : ∫ y in (Icc (-B) B)ᶜ, nonlocalKernel ε η₁ (x - g₂ y) * |u₀₁ y - u₀₂ y| ≤
            ∫ y in (Icc (-B) B)ᶜ, γ * nonlocalKernel ε η₁ (x - g₂ y) := by
          refine integral_mono_ae habs_int.integrableOn (hk₁_int.integrableOn.const_mul _) ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc.compl]
          filter_upwards [hu₀_tail] with y hy hmem
          rw [mul_comm γ _]
          exact mul_le_mul_of_nonneg_left (hy hmem) (hη₁.nonlocalKernel_nonneg hε (x - g₂ y))
        have h2 : ∫ y in (Icc (-B) B)ᶜ, γ * nonlocalKernel ε η₁ (x - g₂ y) ≤ γ * (1 / c₂) := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ hγ
          exact (setIntegral_le_integral hk₁_int
            (Eventually.of_forall fun y ↦ hη₁.nonlocalKernel_nonneg hε (x - g₂ y))).trans hk₁_le
        exact h1.trans (h2.trans_eq (by ring))
      exact add_le_add hB_le hBc_le
    have hTermC : |(∫ y : ℝ, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) - w₂ t x| ≤
        (1 / c₂) * ∫ z : ℝ, |η₁ z - η₂ z| := by
      rw [hw₂_eq, ← integral_sub h22_int h23_int]
      have heq_sub : (fun y : ℝ ↦ nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y -
            nonlocalKernel ε η₂ (x - g₂ y) * u₀₂ y) =
          fun y : ℝ ↦ (nonlocalKernel ε η₁ (x - g₂ y) -
            nonlocalKernel ε η₂ (x - g₂ y)) * u₀₂ y := by
        ext y; ring
      rw [heq_sub, ← Real.norm_eq_abs]
      have hkc := integral_abs_nonlocalKernel_sub_comp_le_of_expanding hε hη₁ hη₂ hc₂_pos
        hg₂_lip hg₂_exp x
      have hsub_int : Integrable (fun y : ℝ ↦
          ‖(nonlocalKernel ε η₁ (x - g₂ y) - nonlocalKernel ε η₂ (x - g₂ y)) * u₀₂ y‖) volume :=
        ((h22_int.sub h23_int).congr (Eventually.of_forall fun y ↦ by dsimp; ring)).norm
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae hsub_int hkc.1 ?_).trans hkc.2
      filter_upwards [hu₀₂_bd] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hy.2
    calc |w₁ t x - w₂ t x|
        = |(w₁ t x - ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) +
            ((∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) -
              ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) +
            ((∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) - w₂ t x)| := by ring_nf
      _ ≤ |w₁ t x - ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y| +
            |(∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) -
              ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y| +
            |(∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) - w₂ t x| := by
          linarith [abs_add_le
            ((w₁ t x - ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) +
              ((∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) -
                ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y))
            ((∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y) - w₂ t x),
            abs_add_le (w₁ t x - ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y)
              ((∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₁ y) -
                ∫ y, nonlocalKernel ε η₁ (x - g₂ y) * u₀₂ y)]
      _ ≤ (C_D * ∫ s in (0 : ℝ)..t, D s) +
            ((kernelBound η₁ / ε) * (∫ y in Icc (-B) B, |u₀₁ y - u₀₂ y|) + γ / c₂) +
            (1 / c₂) * ∫ z : ℝ, |η₁ z - η₂ z| := add_le_add (add_le_add hTermA hTermB) hTermC
      _ = E + C_D * ∫ s in (0 : ℝ)..t, D s := by dsimp [E]; ring
  have hE_nn : 0 ≤ E := by
    have h1 : 0 ≤ (kernelBound η₁ / ε) * ∫ y in Icc (-B) B, |u₀₁ y - u₀₂ y| :=
      mul_nonneg (div_nonneg (kernelBound_nonneg η₁) hε.le)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    have h2 : 0 ≤ γ / c₂ := div_nonneg hγ (Real.exp_pos _).le
    have h3 : 0 ≤ (1 / c₂) * ∫ z : ℝ, |η₁ z - η₂ z| :=
      mul_nonneg (one_div_nonneg.mpr (Real.exp_pos _).le) (integral_nonneg fun _ ↦ abs_nonneg _)
    dsimp [E]; linarith
  have hCD_nn : 0 ≤ C_D :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η₁))
      (mul_pos (Real.exp_pos _) hε).le) (mul_nonneg (Real.exp_pos _).le K_V.coe_nonneg)
  intro t ht x
  have hgrD := gronwall_nonneg_le_const_add_integral hT hE_nn hCD_nn hD_cont hD_nn hD_gronwall t ht
  have hexp_T : Real.exp ((C_D + 1) * t) ≤ Real.exp ((C_D + 1) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  exact (hpt_le_D t ht.1 x).trans (hgrD.trans (mul_le_mul_of_nonneg_right hexp_T hE_nn))

end QuantitativeStability

/-! ### Uniform Convergence of Regularized Approximations (`\S\ref{ss:app}`) -/

section UniformApproximation

/-- Uniform convergence on every compact time strip `[0, T] × ℝ` of the regularized Lagrangian
solutions `(u_n, w_n)` (corresponding to `ηApprox η n` and `u₀Approx u₀ uPlus n`) to any
global Lagrangian solution `(uStar, wStar)`. -/
theorem tendsto_wStar_approx_uniform {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsAdmissibleVelocity V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uStar wStar : ℝ → ℝ → ℝ}
    (hwStar_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1)
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hwStar_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |wStar t₁ x₁ - wStar t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (huStar_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (uStar t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ uStar t x ∧ uStar t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (uStar t) x = wStar t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, uStar t x =
          ∫ y in (charLine V wStar 0 a t)..(charLine V wStar 0 b t), u₀ y)) :
    ∃ uPlus : ℝ, (0 ≤ uPlus ∧ uPlus ≤ 1) ∧
      Tendsto u₀ (𝓟 (approxContSet u₀ univ) ⊓ atTop) (𝓝 uPlus) ∧
      ∃ uₙ wₙ : ℕ → ℝ → ℝ → ℝ,
        (∀ n : ℕ, ∀ t x : ℝ, 0 ≤ wₙ n t x ∧ wₙ n t x ≤ 1) ∧
        (∀ n : ℕ, ∃ Lₙ Mₙ : ℝ, 0 ≤ Lₙ ∧ 0 ≤ Mₙ ∧
          (∀ t₁ t₂ x₁ x₂ : ℝ,
            |wₙ n t₁ x₁ - wₙ n t₂ x₂| ≤ Lₙ * (|x₁ - x₂| + Mₙ * |t₁ - t₂|)) ∧
          (∀ τ x : ℝ, |V (wₙ n τ x)| ≤ Mₙ)) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
          AEStronglyMeasurable (uₙ n t) volume ∧
          (∀ᵐ x ∂volume, 0 ≤ uₙ n t x ∧ uₙ n t x ≤ 1) ∧
          (∀ x : ℝ, nonlocalConv ε (ηApprox η n) (uₙ n t) x = wₙ n t x) ∧
          (∀ a b : ℝ, a ≤ b →
            ∫ x in a..b, uₙ n t x =
              ∫ y in (charLine V (wₙ n) 0 a t)..(charLine V (wₙ n) 0 b t),
                u₀Approx u₀ uPlus n y)) ∧
        (∀ n : ℕ, ∀ x : ℝ,
          wₙ n 0 x = nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n) x) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, (n : ℝ) + 2 ≤ y →
          charLine V (wₙ n) t y 0 = y + V uPlus * t) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, (n : ℝ) + 2 + V uPlus * t ≤ x →
          wₙ n t x = uPlus) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
          ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, |wₙ n t x - wStar t x| ≤ δ) := by
  obtain ⟨K_V, hV_lip⟩ := hV.exists_lipschitzWith
  obtain ⟨uMinus, uPlus, _, huPlus_bd, huMinus_lim, huPlus_lim⟩ := exists_bv_limits hu₀
  have hsol : ∀ n : ℕ, ∃ un wn : ℝ → ℝ → ℝ,
      (∀ t x : ℝ, 0 ≤ wn t x ∧ wn t x ≤ 1) ∧
      (∀ t₁ t₂ x₁ x₂ : ℝ, |wn t₁ x₁ - wn t₂ x₂| ≤
        (8 * kernelBound (ηApprox η n) / ε) *
          (|x₁ - x₂| + picardVelBound V K_V * |t₁ - t₂|)) ∧
      (∀ τ x : ℝ, |V (wn τ x)| ≤ picardVelBound V K_V) ∧
      (∀ t : ℝ, 0 ≤ t →
        AEStronglyMeasurable (un t) volume ∧
        (∀ᵐ x ∂volume, 0 ≤ un t x ∧ un t x ≤ 1) ∧
        (∀ x : ℝ, nonlocalConv ε (ηApprox η n) (un t) x = wn t x) ∧
        (∀ a b : ℝ, a ≤ b →
          ∫ x in a..b, un t x =
            ∫ y in (charLine V wn 0 a t)..(charLine V wn 0 b t), u₀Approx u₀ uPlus n y)) ∧
      (∀ x : ℝ, wn 0 x = nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n) x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ y : ℝ, (n : ℝ) + 2 ≤ y → charLine V wn t y 0 = y + V uPlus * t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, (n : ℝ) + 2 + V uPlus * t ≤ x → wn t x = uPlus) := by
    intro n
    have hηn := isAdmissibleKernel_ηApprox hη n
    have hu₀n := isAdmissibleDatum_u₀Approx hu₀ huPlus_lim n
    have hreg := isRegularDatum_u₀Approx hu₀ huPlus_bd n
    obtain ⟨un, wn, _, hun_props, hwn_bd, hwn_lip, hVn_bd, hwn0, _, htail_n⟩ :=
      exists_wPos_lagrangian_solution hε hV_lip hV.antitone hηn hu₀n.aestronglyMeasurable
        hu₀n.ae_bounds
    obtain ⟨hX_tail, hw_tail⟩ := htail_n uPlus ((n : ℝ) + 2) huPlus_bd
      (Eventually.of_forall fun z hz ↦ hreg.eq_const_of_le hz.le)
    exact ⟨un, wn, hwn_bd, hwn_lip, hVn_bd, hun_props, hwn0, hX_tail, hw_tail⟩
  choose uₙ wₙ hwₙ_bd hwₙ_lip hwₙ_Vbd huₙ_props hwₙ0 hXₙ_tail hwₙ_tail using hsol
  refine ⟨uPlus, huPlus_bd, huPlus_lim, uₙ, wₙ, hwₙ_bd, fun n ↦ ?_, huₙ_props, hwₙ0,
    hXₙ_tail, hwₙ_tail, ?_⟩
  · refine ⟨8 * kernelBound (ηApprox η n) / ε, picardVelBound V K_V,
      div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg _)) hε.le,
      (picardVelBound_pos V K_V).le, hwₙ_lip n, hwₙ_Vbd n⟩
  · intro T hT δ hδ
    let c₁ : ℝ := Real.exp (-((K_V : ℝ) * L_w) * T)
    let C_D : ℝ :=
      (4 * kernelBound η / (c₁ * ε)) * (Real.exp (((K_V : ℝ) * L_w + 1) * T) * (K_V : ℝ))
    let C_exp : ℝ := Real.exp ((C_D + 1) * T)
    let L_max : ℝ := 16 * kernelBound η / ε
    let c_min : ℝ := Real.exp (-((K_V : ℝ) * L_max) * T)
    have hCexp_pos : 0 < C_exp := Real.exp_pos _
    have hcmin_pos : 0 < c_min := Real.exp_pos _
    let γ : ℝ := c_min * (δ / (3 * C_exp))
    have hγ : 0 < γ := by positivity
    obtain ⟨B, _, N₀, hN₀⟩ := exists_tail_close_u₀Approx hu₀ huMinus_lim huPlus_lim hγ
    have hlim_u : Tendsto (fun n : ℕ ↦
        C_exp * (kernelBound η / ε) * ∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y|)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_setIntegral_abs_u₀Approx_sub hu₀ uPlus B)
    have hlim_η : Tendsto (fun n : ℕ ↦
        C_exp * (1 / c_min) * ∫ z : ℝ, |ηApprox η n z - η z|) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_integral_abs_ηApprox_sub hη)
    have hev_u : ∀ᶠ n : ℕ in atTop,
        C_exp * (kernelBound η / ε) * ∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y| ≤
          δ / 3 := by
      filter_upwards [hlim_u (Iio_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))] with n hn
      exact (mem_Iio.mp hn).le
    have hev_η : ∀ᶠ n : ℕ in atTop,
        C_exp * (1 / c_min) * ∫ z : ℝ, |ηApprox η n z - η z| ≤ δ / 3 := by
      filter_upwards [hlim_η (Iio_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))] with n hn
      exact (mem_Iio.mp hn).le
    filter_upwards [eventually_ge_atTop N₀, hev_u, hev_η] with n hn₀ hnu hnη t ht x
    have hηn := isAdmissibleKernel_ηApprox hη n
    have hu₀n := isAdmissibleDatum_u₀Approx hu₀ huPlus_lim n
    let Lₙ : ℝ := 8 * kernelBound (ηApprox η n) / ε
    let M_V : ℝ := picardVelBound V K_V
    have hLₙ_nn : 0 ≤ Lₙ := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg _)) hε.le
    have hLₙ_le : Lₙ ≤ L_max := by
      dsimp [Lₙ, L_max]
      have hk := kernelBound_ηApprox_le hη n
      calc 8 * kernelBound (ηApprox η n) / ε
          ≤ 8 * (2 * kernelBound η) / ε := by gcongr
        _ = 16 * kernelBound η / ε := by ring
    let c₂ : ℝ := Real.exp (-((K_V : ℝ) * Lₙ) * T)
    have hcmin_le_c₂ : c_min ≤ c₂ := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (K_V : ℝ) * Lₙ ≤ (K_V : ℝ) * L_max :=
        mul_le_mul_of_nonneg_left hLₙ_le K_V.coe_nonneg
      nlinarith [hT]
    have htail_sym : ∀ᵐ y : ℝ ∂volume, y ∉ Icc (-B) B → |u₀ y - u₀Approx u₀ uPlus n y| ≤ γ :=
      (hN₀ n hn₀).mono fun y hy hmem ↦ by rw [abs_sub_comm]; exact hy hmem
    have hstab := lagrangian_w_sup_diff_le hε hV_lip hη hηn
      hu₀.aestronglyMeasurable hu₀.ae_bounds hu₀n.aestronglyMeasurable hu₀n.ae_bounds
      hwStar_bd (fun t _ x ↦ hwₙ_bd n t x) hLw hMV hwStar_lip hLₙ_nn
      (picardVelBound_pos V K_V).le (hwₙ_lip n) huStar_props (huₙ_props n) hT B hγ.le
      htail_sym t ht x
    have hI_u : ∫ y in Icc (-B) B, |u₀ y - u₀Approx u₀ uPlus n y| =
        ∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y| := by
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ abs_sub_comm _ _
    have hI_η : ∫ z : ℝ, |η z - ηApprox η n z| = ∫ z : ℝ, |ηApprox η n z - η z| := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ abs_sub_comm _ _)
    have hinv_le : 1 / c₂ ≤ 1 / c_min := one_div_le_one_div_of_le hcmin_pos hcmin_le_c₂
    have hγ_le : γ / c₂ ≤ γ / c_min := div_le_div_of_nonneg_left hγ.le hcmin_pos hcmin_le_c₂
    have hγ_eq : C_exp * (γ / c_min) = δ / 3 := by
      dsimp [γ]; field_simp
    have hIη_nn : 0 ≤ ∫ z : ℝ, |ηApprox η n z - η z| := integral_nonneg fun _ ↦ abs_nonneg _
    rw [abs_sub_comm]
    calc |wStar t x - wₙ n t x|
        ≤ C_exp * ((kernelBound η / ε) * (∫ y in Icc (-B) B, |u₀ y - u₀Approx u₀ uPlus n y|) +
            γ / c₂ + (1 / c₂) * ∫ z : ℝ, |η z - ηApprox η n z|) := hstab
      _ = C_exp * ((kernelBound η / ε) * (∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y|) +
            γ / c₂ + (1 / c₂) * ∫ z : ℝ, |ηApprox η n z - η z|) := by rw [hI_u, hI_η]
      _ ≤ C_exp * ((kernelBound η / ε) * (∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y|) +
            γ / c_min + (1 / c_min) * ∫ z : ℝ, |ηApprox η n z - η z|) := by
          gcongr
      _ = C_exp * (kernelBound η / ε) * (∫ y in Icc (-B) B, |u₀Approx u₀ uPlus n y - u₀ y|) +
            C_exp * (γ / c_min) +
            C_exp * (1 / c_min) * ∫ z : ℝ, |ηApprox η n z - η z| := by ring
      _ ≤ δ / 3 + δ / 3 + δ / 3 := by linarith [hnu, hnη, hγ_eq]
      _ = δ := by ring

end UniformApproximation

/-! ### Theorem 2.1 (`\label{t:main,e:tv}`) and Global Lipschitz Regularity -/

section MainTheorem21

private lemma totalVariationOn_wStar_le_at_zero {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsAdmissibleVelocity V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {uStar wStar : ℝ → ℝ → ℝ}
    (hwStar_bd : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1)
    {L_w M_V : ℝ} (hLw : 0 ≤ L_w) (hMV : 0 ≤ M_V)
    (hwStar_lip : ∀ t₁ t₂ x₁ x₂ : ℝ,
      |wStar t₁ x₁ - wStar t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|))
    (hwStar0 : ∀ x : ℝ, wStar 0 x = nonlocalConv ε η u₀ x)
    (huStar_props : ∀ t : ℝ, 0 ≤ t →
      AEStronglyMeasurable (uStar t) volume ∧
      (∀ᵐ x ∂volume, 0 ≤ uStar t x ∧ uStar t x ≤ 1) ∧
      (∀ x : ℝ, nonlocalConv ε η (uStar t) x = wStar t x) ∧
      (∀ a b : ℝ, a ≤ b →
        ∫ x in a..b, uStar t x =
          ∫ y in (charLine V wStar 0 a t)..(charLine V wStar 0 b t), u₀ y))
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.totalVariationOn volume ⊤ (wStar t) ≤
      TauCeti.totalVariationOn volume ⊤ (wStar 0) := by
  obtain ⟨K_V, hV_lip⟩ := hV.exists_lipschitzWith
  obtain ⟨uPlus, huPlus_bd, huPlus_lim, uₙ, wₙ, hwₙ_bd, hwₙ_lip_ex, huₙ_props, hwₙ0,
      hXₙ_tail, hwₙ_tail, hunif⟩ :=
    tendsto_wStar_approx_uniform hε hV hη hu₀ hwStar_bd hLw hMV hwStar_lip huStar_props
  choose Lₙ Mₙ hLₙ hMₙ hwₙ_lip hwₙ_Vbd using hwₙ_lip_ex
  have hwStar_cont : Continuous (uncurry wStar) :=
    continuous_uncurry_of_joint_lip hLw hMV hwStar_lip
  have hloc_star : LocallyIntegrableOn (wStar t) (⊤ : TopologicalSpace.Opens ℝ) volume :=
    (hwStar_cont.comp
      (continuous_const.prodMk continuous_id)).locallyIntegrable.locallyIntegrableOn _
  have hloc_n : ∀ᶠ n : ℕ in atTop,
      LocallyIntegrableOn (wₙ n t) (⊤ : TopologicalSpace.Opens ℝ) volume := by
    refine Eventually.of_forall fun n ↦ ?_
    have hc := continuous_uncurry_of_joint_lip (hLₙ n) (hMₙ n) (hwₙ_lip n)
    exact (hc.comp
      (continuous_const.prodMk continuous_id)).locallyIntegrable.locallyIntegrableOn _
  have hL1_loc : ∀ K : Set ℝ, IsCompact K → K ⊆ (⊤ : TopologicalSpace.Opens ℝ) →
      Tendsto (fun n : ℕ ↦ ∫⁻ x in K, ‖wₙ n t x - wStar t x‖ₑ ∂volume) atTop (𝓝 0) := by
    intro K hK _
    rw [ENNReal.tendsto_nhds_zero]
    intro r hr
    let V_K : ℝ := (volume K).toReal + 1
    let a : ℝ≥0∞ := min r 1
    have ha_pos : 0 < a := lt_min hr zero_lt_one
    have ha_ne_top : a ≠ ⊤ := (min_le_right r 1 |>.trans_lt ENNReal.one_lt_top).ne
    have ha_real_pos : 0 < a.toReal := ENNReal.toReal_pos ha_pos.ne' ha_ne_top
    have hVK_pos : 0 < V_K := by positivity
    let δ : ℝ := a.toReal / V_K
    have hδ : 0 < δ := div_pos ha_real_pos hVK_pos
    filter_upwards [hunif t ht δ hδ] with n hn
    have hK_le : volume K ≤ ENNReal.ofReal V_K := by
      rw [← ENNReal.ofReal_toReal hK.measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [V_K]; linarith)
    calc ∫⁻ x in K, ‖wₙ n t x - wStar t x‖ₑ ∂volume
        ≤ ∫⁻ _ in K, ENNReal.ofReal δ ∂volume := by
          refine setLIntegral_mono' hK.measurableSet fun x _ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hn t ⟨ht, le_rfl⟩ x)
      _ = ENNReal.ofReal δ * volume K := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal V_K := mul_le_mul_of_nonneg_left hK_le zero_le
      _ = ENNReal.ofReal (δ * V_K) := (ENNReal.ofReal_mul hδ.le).symm
      _ = ENNReal.ofReal a.toReal := by congr 1; dsimp [δ]; field_simp
      _ = a := ENNReal.ofReal_toReal ha_ne_top
      _ ≤ r := min_le_left r 1
  have htv_n : ∀ n : ℕ,
      TauCeti.totalVariationOn volume ⊤ (wₙ n t) ≤
        TauCeti.totalVariationOn volume ⊤
          (nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n)) := by
    intro n
    have hηn := isAdmissibleKernel_ηApprox hη n
    have hηn_conv := isConvexKernel_ηApprox hη hη_conv n
    have hηn_reg := isRegularKernel_ηApprox hη n
    have hu₀n := isAdmissibleDatum_u₀Approx hu₀ huPlus_lim n
    have hreg := isRegularDatum_u₀Approx hu₀ huPlus_bd n
    have hc := continuous_uncurry_of_joint_lip (hLₙ n) (hMₙ n) (hwₙ_lip n)
    have hle := totalVariationOn_wStar_le_of_regular hε hV_lip hV.antitone hηn hηn_conv hηn_reg
      hu₀n hreg (fun s _ x ↦ hwₙ_bd n s x) hc (hLₙ n) (hMₙ n) (hwₙ_lip n) (hwₙ_Vbd n)
      (huₙ_props n) (hXₙ_tail n) (hwₙ_tail n) t ht
    have hw0_fun : wₙ n 0 = nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n) :=
      funext (hwₙ0 n)
    rwa [hw0_fun] at hle
  have hwStar0_fun : wStar 0 = nonlocalConv ε η u₀ := funext hwStar0
  calc TauCeti.totalVariationOn volume ⊤ (wStar t)
      ≤ Filter.liminf (fun n : ℕ ↦ TauCeti.totalVariationOn volume ⊤ (wₙ n t)) atTop :=
        TauCeti.totalVariationOn_le_liminf hloc_n hloc_star hL1_loc
    _ ≤ Filter.liminf (fun n : ℕ ↦ TauCeti.totalVariationOn volume ⊤
          (nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n))) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall htv_n)
    _ ≤ Filter.limsup (fun n : ℕ ↦ TauCeti.totalVariationOn volume ⊤
          (nonlocalConv ε (ηApprox η n) (u₀Approx u₀ uPlus n))) atTop :=
        Filter.liminf_le_limsup
    _ ≤ TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) :=
        limsup_totalVariationOn_nonlocalConv_approx_le hε hη hu₀ huPlus_bd huPlus_lim
    _ = TauCeti.totalVariationOn volume ⊤ (wStar 0) := by rw [hwStar0_fun]

/-- **Theorem 2.1 (Lagrangian formulation, `\label{t:main,e:tv}`)**: for every `ε > 0`,
admissible velocity `V` (`\eqref{e:V}`), convex admissible kernel `η` (`\eqref{e:eta}`,
`\eqref{eqn:convex}`), and admissible BV datum `u₀` (`\eqref{e:u0}`, `TotVar u₀ < ∞`), there
exists a unique global weak Lagrangian solution `(uStar, wStar)` of `\eqref{e:nlc}`–`\eqref{e:w}`
satisfying global `[0, 1]` bounds, global space-time Lipschitz regularity, and total-variation
non-increase `TotVar(wStar t) ≤ TotVar(wStar 0) ≤ TotVar(u₀)` for all `t ≥ 0`. -/
theorem theorem_2_1_lagrangian {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsAdmissibleVelocity V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀) :
    ∃ uStar wStar : ℝ → ℝ → ℝ,
      IsWeakNonlocalLwrSolution ε V η u₀ uStar ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume, 0 ≤ uStar t x ∧ uStar t x ≤ 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, nonlocalConv ε η (uStar t) x = wStar t x) ∧
      (∀ t x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1) ∧
      (∀ x : ℝ, wStar 0 x = nonlocalConv ε η u₀ x) ∧
      (∃ L_w M_V : ℝ, 0 ≤ L_w ∧ 0 ≤ M_V ∧
        ∀ t₁ t₂ x₁ x₂ : ℝ,
          |wStar t₁ x₁ - wStar t₂ x₂| ≤ L_w * (|x₁ - x₂| + M_V * |t₁ - t₂|)) ∧
      (∀ u : ℝ → ℝ → ℝ, IsWeakNonlocalLwrSolution ε V η u₀ u →
        (∀ᵐ p ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)), u p.1 p.2 = uStar p.1 p.2) ∧
        (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          u t =ᵐ[volume] uStar t ∧ ∀ x : ℝ, nonlocalConv ε η (u t) x = wStar t x)) ∧
      (∀ t : ℝ, 0 ≤ t →
        TauCeti.totalVariationOn volume ⊤ (wStar t) ≤
          TauCeti.totalVariationOn volume ⊤ (wStar 0)) ∧
      TauCeti.totalVariationOn volume ⊤ (wStar 0) ≤ TauCeti.totalVariationOn volume ⊤ u₀ := by
  obtain ⟨K_V, hV_lip⟩ := hV.exists_lipschitzWith
  obtain ⟨uStar, wStar, huStar_meas, huStar_props, hwStar_bd, hwStar_lip, hV_bd, hwStar0,
      hX_time, _⟩ :=
    exists_wPos_lagrangian_solution hε hV_lip hV.antitone hη hu₀.aestronglyMeasurable hu₀.ae_bounds
  let L_w : ℝ := 8 * kernelBound η / ε
  let M_V : ℝ := picardVelBound V K_V
  have hLw : 0 ≤ L_w := div_nonneg (mul_nonneg (by norm_num) (kernelBound_nonneg η)) hε.le
  have hMV : 0 ≤ M_V := (picardVelBound_pos V K_V).le
  have huStar_weak : IsWeakNonlocalLwrSolution ε V η u₀ uStar :=
    lagrangian_isWeakNonlocalLwrSolution hε hV_lip hη hu₀.aestronglyMeasurable hu₀.ae_bounds hLw
      huStar_meas huStar_props (fun τ _ x ↦ hV_bd τ x) hwStar_lip hX_time
  have hwStar_bd_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1 :=
    fun t _ x ↦ hwStar_bd t x
  have htv_t : ∀ t : ℝ, 0 ≤ t →
      TauCeti.totalVariationOn volume ⊤ (wStar t) ≤
        TauCeti.totalVariationOn volume ⊤ (wStar 0) := fun t ht ↦
    totalVariationOn_wStar_le_at_zero hε hV hη hη_conv hu₀ hwStar_bd_nonneg hLw hMV hwStar_lip
      hwStar0 huStar_props ht
  have hwStar0_fun : wStar 0 = nonlocalConv ε η u₀ := funext hwStar0
  have htv_0 : TauCeti.totalVariationOn volume ⊤ (wStar 0) ≤
      TauCeti.totalVariationOn volume ⊤ u₀ := by
    rw [hwStar0_fun]
    exact totalVariationOn_nonlocalConv_le_of_admissible hε hη hu₀.memLp_top
  refine ⟨uStar, wStar, huStar_weak, fun t ht ↦ (huStar_props t ht).2.1,
    fun t ht ↦ (huStar_props t ht).2.2.1, hwStar_bd, hwStar0, ⟨L_w, M_V, hLw, hMV, hwStar_lip⟩,
    fun u hu ↦ weakSolution_eq_of_lagrangian_rep hε hV_lip hV.antitone hη hu₀.aestronglyMeasurable
      hu₀.ae_bounds huStar_weak (fun t ht ↦ (huStar_props t ht).2.2.1) hwStar_bd_nonneg hLw
      hwStar_lip hu, htv_t, htv_0⟩

/-- **Theorem 2.1 (`\label{t:main}`, `\eqref{e:tv}`)**: for every `ε > 0`, admissible velocity `V`
(`\eqref{e:V}`), convex admissible kernel `η` (`\eqref{e:eta}`, `\eqref{eqn:convex}`), admissible
BV initial datum `u₀` (`\eqref{e:u0}`, `TotVar u₀ < ∞`), and weak solution `u` of `\eqref{e:nlc}`,
`TotVar (nonlocalConv ε η (u t)) ≤ TotVar (nonlocalConv ε η u₀)` for almost every `t > 0`. -/
theorem theorem_2_1_totalVariation_nonincreasing {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsAdmissibleVelocity V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀)
    {u : ℝ → ℝ → ℝ} (hu : IsWeakNonlocalLwrSolution ε V η u₀ u) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η (u t)) ≤
        TauCeti.totalVariationOn volume ⊤ (nonlocalConv ε η u₀) := by
  obtain ⟨_, wStar, _, _, _, _, hwStar0, _, huniq, htv_t, _⟩ :=
    theorem_2_1_lagrangian hε hV hη hη_conv hu₀
  have hwStar0_fun : wStar 0 = nonlocalConv ε η u₀ := funext hwStar0
  filter_upwards [(huniq u hu).2, ae_restrict_mem measurableSet_Ioi] with t ht ht_pos
  have hwt : nonlocalConv ε η (u t) = wStar t := funext ht.2
  rw [hwt, ← hwStar0_fun]
  exact htv_t t (mem_Ioi.mp ht_pos).le

/-- **Global Lipschitz Regularity (`\S\ref{s:heu}`, `w_ε ∈ W^{1,∞}(ℝ_+ × ℝ)`)**: the
canonical continuous representative `wStar` of `u * η_ε` is globally bounded in `[0, 1]`, globally
Lipschitz on `ℝ × ℝ`, solves `\eqref{e:w}` for the unique weak solution `uStar` (identifying every
weak solution `u` a.e.), and satisfies `TotVar(wStar t) ≤ TotVar(wStar 0) ≤ TotVar(u₀)` for all
`t ≥ 0`. -/
theorem theorem_wStar_lipschitz {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} (hV : IsAdmissibleVelocity V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) (hη_conv : IsConvexKernel η)
    {u₀ : ℝ → ℝ} (hu₀ : IsAdmissibleDatum u₀) :
    ∃ uStar wStar : ℝ → ℝ → ℝ,
      IsWeakNonlocalLwrSolution ε V η u₀ uStar ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, nonlocalConv ε η (uStar t) x = wStar t x) ∧
      (∀ x : ℝ, wStar 0 x = nonlocalConv ε η u₀ x) ∧
      (∀ t x : ℝ, 0 ≤ wStar t x ∧ wStar t x ≤ 1) ∧
      (∃ L : NNReal, LipschitzWith L (uncurry wStar)) ∧
      (∀ u : ℝ → ℝ → ℝ, IsWeakNonlocalLwrSolution ε V η u₀ u →
        (∀ᵐ p ∂(volume.restrict (Ici (0 : ℝ) ×ˢ univ)), u p.1 p.2 = uStar p.1 p.2) ∧
        (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
          u t =ᵐ[volume] uStar t ∧ ∀ x : ℝ, nonlocalConv ε η (u t) x = wStar t x)) ∧
      (∀ t : ℝ, 0 ≤ t →
        TauCeti.totalVariationOn volume ⊤ (wStar t) ≤
          TauCeti.totalVariationOn volume ⊤ (wStar 0)) ∧
      TauCeti.totalVariationOn volume ⊤ (wStar 0) ≤ TauCeti.totalVariationOn volume ⊤ u₀ := by
  obtain ⟨uStar, wStar, huStar_weak, _, huStar_conv, hwStar_bd, hwStar0,
      ⟨L_w, M_V, hLw, hMV, hwStar_lip⟩, huniq, htv_t, htv_0⟩ :=
    theorem_2_1_lagrangian hε hV hη hη_conv hu₀
  refine ⟨uStar, wStar, huStar_weak, huStar_conv, hwStar0, hwStar_bd, ?_, huniq, htv_t, htv_0⟩
  refine ⟨⟨L_w * (1 + M_V), by positivity⟩, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  rw [Real.dist_eq, uncurry_apply_pair, uncurry_apply_pair, Prod.dist_eq, Real.dist_eq,
    Real.dist_eq]
  have h1 : |p₁.2 - p₂.2| ≤ max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := le_max_right _ _
  have h2 : |p₁.1 - p₂.1| ≤ max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := le_max_left _ _
  calc |wStar p₁.1 p₁.2 - wStar p₂.1 p₂.2|
      ≤ L_w * (|p₁.2 - p₂.2| + M_V * |p₁.1 - p₂.1|) := hwStar_lip p₁.1 p₂.1 p₁.2 p₂.2
    _ ≤ L_w * (max |p₁.1 - p₂.1| |p₁.2 - p₂.2| + M_V * max |p₁.1 - p₂.1| |p₁.2 - p₂.2|) := by
        gcongr
    _ = L_w * (1 + M_V) * max |p₁.1 - p₂.1| |p₁.2 - p₂.2| := by ring

end MainTheorem21

end Papers.arxiv_2311_14528
