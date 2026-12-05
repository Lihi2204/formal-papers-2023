module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Duca, Eugenio Pozzoli,
   "Small-Time Controllability for the Nonlinear Schrödinger Equation on \(\mathbb{R}^N\) via
   Bilinear Electromagnetic Fields", arXiv:2307.15819v2, https://arxiv.org/abs/2307.15819v2, DOI:
   https://doi.org/10.1137/23m1590305. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15819.WellPosedness

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Global Bootstrap and Integral Bounds for Nonlinear Small-Time Limits

This module establishes the global-in-time bootstrap existence lemma
(`exists_isNlsMildSolution_const_of_bound`), the quadratic integral estimate on the polynomial
nonlinearity (`norm_integral_nlsNonlin_sq_le`), and small helper inequalities used in the proof of
Proposition 4.1 (`lemma:limit-nonlinear1`) of `arXiv:2307.15819`.

## Main declarations

* `Papers.«arxiv-2307.15819».exists_isNlsMildSolution_const_of_bound`: bootstrap extension on
  `[0, \delta]` from an a priori bound on mild solutions for constant controls.
* `Papers.«arxiv-2307.15819».norm_integral_nlsNonlin_sq_le`: Cauchy–Schwarz quadratic bound on the
  Duhamel nonlinear integral over `[0, \delta t]`.
* `Papers.«arxiv-2307.15819».sq_integral_le_sub_mul_integral_sq`: interval Cauchy–Schwarz
  inequality for continuous scalar functions.

## Source correspondence

* Section 4 (`sec:NLS`, Proposition 4.1 / `\label{lemma:limit-nonlinear1}`, eqs. (4.2)–(4.5)).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal NNReal Topology

namespace Papers.arxiv_2307_15819

theorem sq_integral_le_sub_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  have hint1 : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hnn : ∀ c : ℝ, 0 ≤ ∫ x in a..b, (f x + c) ^ 2 := fun c ↦
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexp : ∀ c : ℝ,
      ∫ x in a..b, (f x + c) ^ 2 =
        (∫ x in a..b, f x ^ 2) + 2 * c * (∫ x in a..b, f x) + c ^ 2 * (b - a) := by
    intro c
    have hfun : (fun x ↦ (f x + c) ^ 2) = fun x ↦ f x ^ 2 + (2 * c) * f x + c ^ 2 := by
      ext x; ring
    rw [hfun, intervalIntegral.integral_add (hint2.add (hint1.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_add hint2 (hint1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    have h0 := hnn (-(∫ x in a..b, f x) / (b - a))
    rw [hexp] at h0
    have hcalc : (∫ x in a..b, f x ^ 2) +
        2 * (-(∫ x in a..b, f x) / (b - a)) * (∫ x in a..b, f x) +
        (-(∫ x in a..b, f x) / (b - a)) ^ 2 * (b - a) =
        (∫ x in a..b, f x ^ 2) - (∫ x in a..b, f x) ^ 2 / (b - a) := by
      field_simp [hba.ne']; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hba] at h0
    linarith

theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem norm_add4_sq_le_four {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := norm_add_sq_le_two (a + b) (c + d)
  have h2 := norm_add_sq_le_two a b
  have h3 := norm_add_sq_le_two c d
  have hassoc : a + b + c + d = (a + b) + (c + d) := by abel
  rw [hassoc]; linarith

theorem norm_pow_add_le_pow {E : Type*} [NormedAddCommGroup E] (x y : E) (m : ℕ) :
    ‖x + y‖ ^ m ≤ 2 ^ m * (‖x‖ ^ m + ‖y‖ ^ m) := by
  have h1 : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := by ring
  have h2 : ‖x + y‖ ^ m ≤ (2 * max ‖x‖ ‖y‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
  rw [mul_pow] at h2
  have hmax : max ‖x‖ ‖y‖ ^ m ≤ ‖x‖ ^ m + ‖y‖ ^ m := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) m)
    · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) m)
  exact h2.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma exists_isNlsMildSolution_on_step {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) {u₀ : ℝ} {u : Fin N → ℝ} {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    (hstep : (|u₀| * ‖potentialMulOp N s‖ +
      |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p) +
      |κ| * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p + 1)) * T ≤ 1 / (2 * (B + 1)))
    (φ₀ : StateSpace N s) (hφ₀ : ‖φ₀‖ ≤ B) :
    ∃ ψ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p (constControl N u₀ u) φ₀ T ψ := by
  let ctrl := constControl N u₀ u
  let R : ℝ := B + 1
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  let L : ℝ := |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * R ^ (2 * p)
  let Bnl : ℝ := |κ| * algebraConst N hs ^ (2 * p) * R ^ (2 * p + 1)
  let K₀ : ℝ := |u₀| * ‖potentialMulOp N s‖ + max L Bnl
  have ha := (pos_algebraConst N hs).le
  have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hBnl0 : 0 ≤ Bnl := by dsimp only [Bnl]; positivity
  have hK₀ : 0 ≤ K₀ := by
    have h1 : 0 ≤ |u₀| * ‖potentialMulOp N s‖ := by positivity
    have h2 : 0 ≤ max L Bnl := le_max_of_le_left hL0
    dsimp only [K₀]; linarith
  have hK₀_le : K₀ * T ≤ 1 / (2 * R) := by
    have hmax : max L Bnl ≤ L + Bnl := max_le (le_add_of_nonneg_right hBnl0)
      (le_add_of_nonneg_left hL0)
    have hle : K₀ ≤ |u₀| * ‖potentialMulOp N s‖ + L + Bnl := by dsimp only [K₀]; linarith
    exact (mul_le_mul_of_nonneg_right hle hT.le).trans hstep
  have hw_half_le : K₀ * T ≤ 1 / 2 :=
    hK₀_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hpw := IsPiecewiseConstantOn.const hT.le u₀ u
  obtain ⟨hctrl₁, hctrl₂⟩ := hpw.intervalIntegrable
  let Ball : Set C(Icc 0 T, StateSpace N s) := {f | ∀ t : Icc 0 T, ‖f t‖ ≤ R}
  have hBall_closed : IsClosed Ball := by
    simp only [Ball, Set.ofPred_forall]
    exact isClosed_iInter fun t ↦
      isClosed_le (continuous_norm.comp (continuous_eval_const t)) continuous_const
  have hBall_complete : CompleteSpace Ball := hBall_closed.completeSpace_coe
  let f₀ : C(Icc 0 T, StateSpace N s) := ContinuousMap.const (Icc 0 T) φ₀
  have hf₀_mem : f₀ ∈ Ball := fun _ ↦ by simp [f₀, R]; linarith
  let clamp : ℝ → Icc 0 T := fun r ↦
    ⟨max 0 (min T r), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_mem : ∀ {r : ℝ} (hr : r ∈ Icc 0 T), clamp r = ⟨r, hr⟩ := fun hr ↦ by
    ext; simp [clamp, min_eq_right hr.2, max_eq_right hr.1]
  let extFn : C(Icc 0 T, StateSpace N s) → ℝ → StateSpace N s := fun f r ↦ f (clamp r)
  have hext_cont : ∀ f : C(Icc 0 T, StateSpace N s), ContinuousOn (extFn f) (Icc 0 T) := fun f ↦
    (f.continuous.comp hclamp_cont).continuousOn
  have hext_norm : ∀ (f : Ball) (r : ℝ), ‖extFn f.1 r‖ ≤ R := fun f r ↦ f.2 (clamp r)
  let picardRaw : C(Icc 0 T, StateSpace N s) → ℝ → StateSpace N s := fun f t ↦
    controlPropagator N s ctrl t 0 φ₀ +
      ∫ τ in (0 : ℝ)..t, nlsRhs N hs κ p ctrl t τ (extFn f τ)
  have hsplit_ev : ∀ (f : C(Icc 0 T, StateSpace N s)) {t₁ t₂ : ℝ},
      t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T → t₁ ≤ t₂ →
      picardRaw f t₂ = controlPropagator N s ctrl t₂ t₁ (picardRaw f t₁) +
        ∫ τ in t₁..t₂, nlsRhs N hs κ p ctrl t₂ τ (extFn f τ) := by
    intro f t₁ t₂ ht₁ ht₂ h12
    dsimp only [picardRaw]
    have hint_f := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f) ht₂
    have hint_01 :
        IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t₂ τ (extFn f τ)) volume 0 t₁ :=
      hint_f.mono_set (by rw [uIcc_of_le ht₂.1, uIcc_of_le ht₁.1]; exact Icc_subset_Icc_right h12)
    have hint_12 :
        IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t₂ τ (extFn f τ)) volume t₁ t₂ :=
      hint_f.mono_set (by rw [uIcc_of_le ht₂.1, uIcc_of_le h12]; exact Icc_subset_Icc_left ht₁.1)
    have hint_f1 := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f) ht₁
    have hcomp0 : controlPropagator N s ctrl t₂ t₁ (controlPropagator N s ctrl t₁ 0 φ₀) =
        controlPropagator N s ctrl t₂ 0 φ₀ := by
      rw [← ContinuousLinearMap.comp_apply, controlPropagator_comp]
      intro j; refine (hctrl₂ j).mono_set ?_
      rw [uIcc_of_le hT.le, min_eq_right (le_min ht₂.1 ht₁.1), uIcc_of_le (le_max_right _ _)]
      exact Icc_subset_Icc_right (max_le (max_le ht₂.2 ht₁.2) hT.le)
    have hcomp_int :
        controlPropagator N s ctrl t₂ t₁
            (∫ τ in (0 : ℝ)..t₁, nlsRhs N hs κ p ctrl t₁ τ (extFn f τ)) =
          ∫ τ in (0 : ℝ)..t₁, nlsRhs N hs κ p ctrl t₂ τ (extFn f τ) := by
      rw [← (controlPropagator N s ctrl t₂ t₁).intervalIntegral_comp_comm hint_f1]
      refine intervalIntegral.integral_congr_ae (.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le ht₁.1] at hτ
      rw [nlsRhs_def, nlsRhs_def, map_smul, ← ContinuousLinearMap.comp_apply,
        controlPropagator_comp]
      intro j; refine (hctrl₂ j).mono_set ?_
      have hmin : min (min t₂ t₁) τ = τ := min_eq_right (le_min (hτ.2.trans h12) hτ.2)
      have hmax : max (max t₂ t₁) τ = t₂ := by
        simp only [max_eq_left h12, max_eq_left (hτ.2.trans h12)]
      rw [hmin, hmax, uIcc_of_le hT.le, uIcc_of_le (hτ.2.trans h12)]
      exact Icc_subset_Icc hτ.1.le ht₂.2
    rw [map_add, hcomp0, hcomp_int,
      ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
    abel
  have hpicard_cont : ∀ f : Ball, ContinuousOn (picardRaw f.1) (Icc 0 T) := by
    intro f t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let K_bd : ℝ := K₀ * R + 1
    have hK_bd : 0 < K_bd := by dsimp only [K_bd]; positivity
    have hU_cont : ContinuousOn (fun t ↦ controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀))
        (Icc 0 T) :=
      (continuousOn_controlPropagator_apply N s ctrl hT.le hctrl₂ (picardRaw f.1 t₀)).comp
        (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, ht₀⟩
    obtain ⟨δ₁, hδ₁, hprop₁⟩ := Metric.continuousWithinAt_iff.mp (hU_cont t₀ ht₀) (ε / 2)
      (half_pos hε)
    let δ₂ : ℝ := ε / (2 * K_bd)
    have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    have hd₁ : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
    have hd₂ : dist t t₀ < δ₂ := hdist.trans_le (min_le_right _ _)
    have hrhs_bd : ∀ t' τ, ‖nlsRhs N hs κ p ctrl t' τ (extFn f.1 τ)‖ ≤ K_bd := fun t' τ ↦ by
      refine (norm_nlsRhs_le N hs κ p ctrl t' τ (extFn f.1 τ)).trans ?_
      have hfn := hext_norm f τ
      have hpow : 0 ≤ |κ| * algebraConst N hs ^ (2 * p) := by positivity
      have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
          max L Bnl * R := by
        calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
            ≤ Bnl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfn _) hpow
          _ ≤ Bnl * R := le_mul_of_one_le_right hBnl0 hR1
          _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
      have hctrl_eq : (ctrl τ).1 = u₀ := rfl
      calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
              |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
          ≤ |u₀| * ‖potentialMulOp N s‖ * R + max L Bnl * R := by
            rw [hctrl_eq]; gcongr
        _ = K₀ * R := by dsimp only [K₀]; ring
        _ ≤ K_bd := by dsimp only [K_bd]; linarith
    rcases le_total t₀ t with hle | hge
    · rw [hsplit_ev f.1 ht₀ ht hle, dist_eq_norm]
      have htri : (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) +
          ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)) - picardRaw f.1 t₀ =
          (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
            controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) +
          ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ) := by
        rw [controlPropagator_self, ContinuousLinearMap.id_apply]; abel
      rw [htri]
      have hint_f := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) ht
      have hint_0t :
          IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)) volume t₀ t :=
        hint_f.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc_left ht₀.1)
      have hdist_le : t - t₀ < δ₂ := by
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hd₂
      calc ‖(controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) +
            ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖
          ≤ ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖ := norm_add_le _ _
        _ < ε / 2 + K_bd * (t - t₀) := by
            refine add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hprop₁ ht hd₁) ?_
            refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
            exact (intervalIntegral.integral_mono_on hle hint_0t.norm intervalIntegrable_const
              fun τ _ ↦ hrhs_bd t τ).trans_eq (by simp [mul_comm])
        _ < ε / 2 + K_bd * δ₂ := by gcongr
        _ = ε := by dsimp only [δ₂]; field_simp; ring
    · have hpt₀ := hsplit_ev f.1 ht ht₀ hge
      have hU_pt₀ : controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) =
          picardRaw f.1 t +
            controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)) := by
        rw [hpt₀, map_add, ← ContinuousLinearMap.comp_apply, controlPropagator_comp,
          controlPropagator_self, ContinuousLinearMap.id_apply]
        intro j; refine (hctrl₂ j).mono_set ?_
        rw [uIcc_of_le hT.le, uIcc_of_le (le_trans (min_le_right _ _) (le_max_right _ _))]
        exact Icc_subset_Icc (le_min (le_min ht.1 ht₀.1) ht.1)
          (max_le (max_le ht.2 ht₀.2) ht.2)
      have hdiff_eq : picardRaw f.1 t - picardRaw f.1 t₀ =
          (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
            controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) -
          controlPropagator N s ctrl t t₀
            (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)) := by
        rw [hU_pt₀, controlPropagator_self, ContinuousLinearMap.id_apply]; abel
      rw [dist_eq_norm, hdiff_eq]
      have hint_f₀ := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) ht₀
      have hint_t0 :
          IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)) volume t t₀ :=
        hint_f₀.mono_set (by rw [uIcc_of_le ht₀.1, uIcc_of_le hge]; exact Icc_subset_Icc_left ht.1)
      have hdist_le : t₀ - t < δ₂ := by
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at hd₂
      calc ‖(controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) -
            controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ))‖
          ≤ ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ))‖ := norm_sub_le _ _
        _ = ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)‖ := by
            rw [norm_controlPropagator_apply]
        _ < ε / 2 + K_bd * (t₀ - t) := by
            refine add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hprop₁ ht hd₁) ?_
            refine (intervalIntegral.norm_integral_le_integral_norm hge).trans ?_
            exact (intervalIntegral.integral_mono_on hge hint_t0.norm intervalIntegrable_const
              fun τ _ ↦ hrhs_bd t₀ τ).trans_eq (by simp [mul_comm])
        _ < ε / 2 + K_bd * δ₂ := by gcongr
        _ = ε := by dsimp only [δ₂]; field_simp; ring
  let Φ : Ball → Ball := fun f ↦
    ⟨⟨fun t : Icc 0 T ↦ picardRaw f.1 t.1,
        continuousOn_iff_continuous_domRestrict.mp (hpicard_cont f)⟩,
      fun t ↦ by
        dsimp only [ContinuousMap.coe_mk, picardRaw]
        have hint_f := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) t.2
        have hR_half : ‖φ₀‖ + (1 / (2 * R)) * R ≤ R := by
          have hRne : R ≠ 0 := hR0.ne'
          dsimp only [R] at hRne ⊢
          field_simp; linarith
        calc ‖controlPropagator N s ctrl t.1 0 φ₀ +
                ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖
            ≤ ‖controlPropagator N s ctrl t.1 0 φ₀‖ +
                ‖∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖ := norm_add_le _ _
          _ ≤ ‖φ₀‖ + ∫ τ in (0 : ℝ)..t.1, ‖nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖ := by
              rw [norm_controlPropagator_apply]; gcongr
              exact intervalIntegral.norm_integral_le_integral_norm t.2.1
          _ ≤ ‖φ₀‖ + ∫ _ in (0 : ℝ)..t.1, K₀ * R := by
              gcongr
              refine intervalIntegral.integral_mono_on t.2.1 hint_f.norm intervalIntegrable_const
                fun τ _ ↦ ?_
              refine (norm_nlsRhs_le N hs κ p ctrl t.1 τ (extFn f.1 τ)).trans ?_
              have hfn := hext_norm f τ
              have hpow : 0 ≤ |κ| * algebraConst N hs ^ (2 * p) := by positivity
              have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
                  max L Bnl * R := by
                calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                    ≤ Bnl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfn _)
                      hpow
                  _ ≤ Bnl * R := le_mul_of_one_le_right hBnl0 hR1
                  _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
              have hctrl_eq : (ctrl τ).1 = u₀ := rfl
              calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
                      |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
                  ≤ |u₀| * ‖potentialMulOp N s‖ * R + max L Bnl * R := by
                    rw [hctrl_eq]; gcongr
                _ = K₀ * R := by dsimp only [K₀]; ring
          _ = ‖φ₀‖ + (K₀ * t.1) * R := by
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
          _ ≤ ‖φ₀‖ + (K₀ * T) * R := by gcongr; exact t.2.2
          _ ≤ ‖φ₀‖ + (1 / (2 * R)) * R := by gcongr
          _ ≤ R := hR_half⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro t
    rw [dist_eq_norm]
    change ‖picardRaw f.1 t.1 - picardRaw g.1 t.1‖ ≤ _
    dsimp only [picardRaw]
    have h1 := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) t.2
    have h2 := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont g.1) t.2
    have hsub : (controlPropagator N s ctrl t.1 0 φ₀ +
        ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)) -
        (controlPropagator N s ctrl t.1 0 φ₀ +
        ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)) =
        ∫ τ in (0 : ℝ)..t.1,
          (nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) -
            nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)) := by
      rw [add_sub_add_comm, sub_self, zero_add, ← intervalIntegral.integral_sub h1 h2]
    rw [hsub]
    calc ‖∫ τ in (0 : ℝ)..t.1,
            (nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) -
              nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ))‖
        ≤ ∫ τ in (0 : ℝ)..t.1,
            ‖nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) - nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ ≤ ∫ _ in (0 : ℝ)..t.1, K₀ * dist f.1 g.1 := by
          refine intervalIntegral.integral_mono_on t.2.1 (h1.sub h2).norm intervalIntegrable_const
            fun τ _ ↦ ?_
          refine (norm_nlsRhs_sub_le N hs κ p ctrl t.1 τ (extFn f.1 τ) (extFn g.1 τ)).trans ?_
          have hm : max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖ ≤ R := max_le (hext_norm f τ) (hext_norm g τ)
          have hm0 : 0 ≤ max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖ := le_max_of_le_left (norm_nonneg _)
          have hdist_pt : ‖extFn f.1 τ - extFn g.1 τ‖ ≤ dist f.1 g.1 := by
            rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp τ)
          have hL_le : |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) *
              (max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖) ^ (2 * p) ≤ max L Bnl := by
            refine (le_trans ?_ (le_max_left L Bnl))
            dsimp only [L]; gcongr
          have hctrl_eq : (ctrl τ).1 = u₀ := rfl
          refine mul_le_mul ?_ hdist_pt (norm_nonneg _) hK₀
          dsimp only [K₀]
          rw [hctrl_eq]
          exact add_le_add le_rfl hL_le
      _ = (K₀ * t.1) * dist f.1 g.1 := by
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ (K₀ * T) * dist f.1 g.1 := by gcongr; exact t.2.2
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist f g := by
          rw [Subtype.dist_eq]; exact mul_le_mul_of_nonneg_right hw_half_le dist_nonneg
  obtain ⟨f_star, hf_fix, -⟩ := hcontr.exists_fixedPoint ⟨f₀, hf₀_mem⟩ (edist_ne_top _ _)
  refine ⟨extFn f_star.1, isNlsMildSolution_iff.mpr ⟨hT.le, hext_cont f_star.1, fun t ht ↦ ?_⟩⟩
  have hfix_t := congrArg (fun g : Ball ↦ g.1 ⟨t, ht⟩) hf_fix
  change picardRaw f_star.1 t = f_star.1 ⟨t, ht⟩ at hfix_t
  have heq_t : extFn f_star.1 t = f_star.1 ⟨t, ht⟩ := by dsimp only [extFn]; rw [hclamp_mem ht]
  rw [heq_t, ← hfix_t]

/-- Global-time bootstrap extension for constant controls: if an a priori bound `B` holds on
`[0, T]` for every mild solution on `[0, T]` (`0 < T \le \delta`) starting from `\psi_0`, then a
mild solution exists on `[0, \delta]`. -/
theorem exists_isNlsMildSolution_const_of_bound {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (u₀ : ℝ) (u : Fin N → ℝ) (ψ₀ : StateSpace N s) {δ : ℝ} (hδ : 0 < δ)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (T : ℝ), 0 < T → T ≤ δ → ∀ (ψ : ℝ → StateSpace N s),
      IsNlsMildSolution N hs κ p (constControl N u₀ u) ψ₀ T ψ → ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ B) :
    ∃ ψ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p (constControl N u₀ u) ψ₀ δ ψ := by
  let ctrl := constControl N u₀ u
  let Cw : ℝ := |u₀| * ‖potentialMulOp N s‖ +
    |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p) +
    |κ| * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p + 1) + 1
  have ha := (pos_algebraConst N hs).le
  have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
  have hCw_pos : 0 < Cw := by dsimp only [Cw]; positivity
  let step : ℝ := 1 / (2 * (B + 1) * Cw)
  have hstep_pos : 0 < step := by positivity
  have hstep_cond : ∀ (t : ℝ), 0 < t → t ≤ step →
      (|u₀| * ‖potentialMulOp N s‖ +
        |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p) +
        |κ| * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p + 1)) * t ≤ 1 / (2 * (B + 1)) := by
    intro t ht htle
    have h1 : |u₀| * ‖potentialMulOp N s‖ +
        |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p) +
        |κ| * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p + 1) ≤ Cw := by
      dsimp only [Cw]; linarith
    calc _ ≤ Cw * step := mul_le_mul h1 htle ht.le hCw_pos.le
      _ = 1 / (2 * (B + 1)) := by
          dsimp only [step]
          have hB1 : B + 1 ≠ 0 := by linarith
          field_simp [hCw_pos.ne', hB1]
  have hshift_const : ∀ (a : ℝ) (r : ℝ), concatControlHalfOpen N a ctrl ctrl r = ctrl r := by
    intro a r
    by_cases h : r < a
    · rw [concatControlHalfOpen_apply_of_lt h]
    · rw [concatControlHalfOpen_apply_of_ge (not_lt.mp h)]; rfl
  have hstep_ind : ∀ m : ℕ, ∀ (T : ℝ), 0 ≤ T → T ≤ δ → T ≤ m * step →
      ∃ ψ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ := by
    intro m
    induction m with
    | zero =>
        intro T hT0 _ hTm
        simp only [Nat.cast_zero, zero_mul] at hTm
        have hTzero : T = 0 := le_antisymm hTm hT0
        subst hTzero
        refine ⟨fun _ ↦ ψ₀, isNlsMildSolution_iff.mpr ⟨le_rfl, continuousOn_const, fun t ht ↦ ?_⟩⟩
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0; simp
    | succ m ih =>
        intro T hT0 hTδ hTm
        by_cases hT_prev : T ≤ (m : ℝ) * step
        · exact ih T hT0 hTδ hT_prev
        · push Not at hT_prev
          let T₁ : ℝ := (m : ℝ) * step
          have hT₁_nn : 0 ≤ T₁ := by positivity
          have hT₁_le : T₁ ≤ δ := hT_prev.le.trans hTδ
          obtain ⟨ψ₁, hψ₁⟩ := ih T₁ hT₁_nn hT₁_le le_rfl
          have hψ₁_bd : ‖ψ₁ T₁‖ ≤ B := by
            rcases eq_or_lt_of_le hT₁_nn with h0 | hpos
            · have hT1_0 : T₁ = 0 := h0.symm
              rw [hT1_0, hψ₁.apply_zero]
              obtain ⟨T_loc, hT_loc_pos, hT_loc_le, ψ_loc, hψ_loc⟩ :=
                exists_isNlsMildSolution hs κ p hδ
                  (IsPiecewiseConstantOn.const hδ.le u₀ u).intervalIntegrable.1
                  (IsPiecewiseConstantOn.const hδ.le u₀ u).intervalIntegrable.2 ψ₀
              have h0b := hbound T_loc hT_loc_pos hT_loc_le ψ_loc hψ_loc 0 ⟨le_rfl, hT_loc_pos.le⟩
              rwa [hψ_loc.apply_zero] at h0b
            · exact hbound T₁ hpos hT₁_le ψ₁ hψ₁ T₁ ⟨hT₁_nn, le_rfl⟩
          let T₂ : ℝ := T - T₁
          have hT₂_pos : 0 < T₂ := sub_pos.mpr hT_prev
          have hT₂_le : T₂ ≤ step := by
            have : T ≤ ((m : ℝ) + 1) * step := by simpa [Nat.cast_add, Nat.cast_one] using hTm
            dsimp only [T₂, T₁]; linarith
          obtain ⟨ψ₂, hψ₂⟩ := exists_isNlsMildSolution_on_step hs κ p hB hT₂_pos
            (hstep_cond T₂ hT₂_pos hT₂_le) (ψ₁ T₁) hψ₁_bd
          have hpw₁ := IsPiecewiseConstantOn.const hT₁_nn u₀ u
          have hpw₂ := IsPiecewiseConstantOn.const hT₂_pos.le u₀ u
          have hcat := isNlsMildSolution_concat hpw₁.intervalIntegrable.1
            hpw₁.intervalIntegrable.2 hpw₂.intervalIntegrable.1 hpw₂.intervalIntegrable.2
            hψ₁ hψ₂
          rw [show T₁ + T₂ = T by dsimp only [T₂]; ring] at hcat
          refine ⟨fun t ↦ if t ≤ T₁ then ψ₁ t else ψ₂ (t - T₁),
            isNlsMildSolution_iff.mpr ⟨hcat.nonneg, hcat.continuousOn, fun t ht ↦ ?_⟩⟩
          have hpt := hcat.duhamel ht
          have hmom : ∀ a b,
              controlMomentumIntegral N (concatControlHalfOpen N T₁ ctrl ctrl) a b =
                controlMomentumIntegral N ctrl a b := fun a b ↦ by
            ext j; simp only [controlMomentumIntegral_def, hshift_const]
          have hprop : ∀ a b,
              controlPropagator N s (concatControlHalfOpen N T₁ ctrl ctrl) a b =
                controlPropagator N s ctrl a b := fun a b ↦ by
            rw [controlPropagator_def, controlPropagator_def, hmom]
          rw [hpt, hprop t 0]
          congr 1
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [nlsRhs_def, nlsRhs_def, hprop t τ, hshift_const]
  obtain ⟨m, hm⟩ := exists_nat_ge (δ / step)
  exact hstep_ind m δ hδ.le le_rfl ((div_le_iff₀ hstep_pos).mp hm)

/-- Cauchy–Schwarz quadratic estimate on the Duhamel nonlinear integral over `[0, \delta t]`. -/
theorem norm_integral_nlsNonlin_sq_le {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) (ctrl : ControlLaw N) (u₀ : ℝ) (u : Fin N → ℝ)
    (hctrl : ctrl = constControl N u₀ u)
    {t δ T : ℝ} (ht0 : 0 ≤ t) (hδ : 0 < δ) (hdtT : δ * t ≤ T)
    {ψ : ℝ → StateSpace N s} (hψ : ContinuousOn ψ (Icc 0 T)) :
    ‖∫ τ in (0 : ℝ)..(δ * t),
        (-Complex.I) • controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ))‖ ^ 2 ≤
      κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * t *
        ∫ r in (0 : ℝ)..t, ‖ψ (δ * r)‖ ^ (4 * p + 2) := by
  let h : ℝ → ℝ := fun τ ↦ ‖nlsNonlin N hs κ p (ψ τ)‖
  have hdt0 : 0 ≤ δ * t := mul_nonneg hδ.le ht0
  have hψ_dt : ContinuousOn ψ (Icc 0 (δ * t)) := hψ.mono (Icc_subset_Icc_right hdtT)
  have hint_nonlin : ContinuousOn (fun τ ↦ nlsNonlin N hs κ p (ψ τ)) (Icc 0 (δ * t)) := by
    intro τ₀ hτ₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hψ_lim := hψ_dt τ₀ hτ₀
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ τ in 𝓝[Icc 0 (δ * t)] τ₀, max ‖ψ τ‖ ‖ψ τ₀‖ ≤ M := by
      have hn : Tendsto (fun τ ↦ ‖ψ τ‖) (𝓝[Icc 0 (δ * t)] τ₀) (𝓝 ‖ψ τ₀‖) :=
        continuous_norm.continuousAt.tendsto.comp hψ_lim
      refine ⟨‖ψ τ₀‖ + 1, ?_⟩
      filter_upwards [(tendsto_order.mp hn).2 (‖ψ τ₀‖ + 1) (by linarith)] with τ hτ
      exact max_le hτ.le (by linarith)
    have hbound : ∀ᶠ τ in 𝓝[Icc 0 (δ * t)] τ₀,
        ‖nlsNonlin N hs κ p (ψ τ) - nlsNonlin N hs κ p (ψ τ₀)‖ ≤
          |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * M ^ (2 * p) *
            ‖ψ τ - ψ τ₀‖ := by
      filter_upwards [hM] with τ hτM
      refine (norm_nlsNonlin_sub_le hs κ p (ψ τ) (ψ τ₀)).trans ?_
      have hM0 : 0 ≤ M := le_trans (le_max_of_le_right (norm_nonneg _)) hτM
      have ha := (pos_algebraConst N hs).le
      have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
      gcongr
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim).const_mul _
  have hh_cont : ContinuousOn h (Icc 0 (δ * t)) := continuous_norm.comp_continuousOn hint_nonlin
  have hctrl_2 : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T := by
    rw [hctrl]; exact (IsPiecewiseConstantOn.const (hdt0.trans hdtT) u₀ u).intervalIntegrable.2
  have hU_cont : ContinuousOn (fun τ ↦
      (-Complex.I) • controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ)))
      (Icc 0 (δ * t)) := by
    refine ContinuousOn.smul (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-Complex.I : ℂ)) _)
      fun τ₀ hτ₀ ↦ ?_
    have hU_path : Tendsto
        (fun τ ↦ controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ₀)))
        (𝓝[Icc 0 (δ * t)] τ₀)
        (𝓝 (controlPropagator N s ctrl (δ * t) τ₀ (nlsNonlin N hs κ p (ψ τ₀)))) :=
      (((continuousOn_controlPropagator_apply N s ctrl (hdt0.trans hdtT) hctrl_2
        (nlsNonlin N hs κ p (ψ τ₀))).comp (continuousOn_const.prodMk continuousOn_id)
        fun τ (hτ : τ ∈ Icc 0 (δ * t)) ↦ ⟨⟨hdt0, hdtT⟩, ⟨hτ.1, hτ.2.trans hdtT⟩⟩) τ₀ hτ₀).tendsto
    have hnl_lim := hint_nonlin τ₀ hτ₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ τ : ℝ,
        ‖controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ)) -
          controlPropagator N s ctrl (δ * t) τ₀ (nlsNonlin N hs κ p (ψ τ₀))‖ ≤
          ‖nlsNonlin N hs κ p (ψ τ) - nlsNonlin N hs κ p (ψ τ₀)‖ +
          ‖controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ₀)) -
            controlPropagator N s ctrl (δ * t) τ₀ (nlsNonlin N hs κ p (ψ τ₀))‖ := by
      intro τ
      have htri : controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ)) -
          controlPropagator N s ctrl (δ * t) τ₀ (nlsNonlin N hs κ p (ψ τ₀)) =
          controlPropagator N s ctrl (δ * t) τ
            (nlsNonlin N hs κ p (ψ τ) - nlsNonlin N hs κ p (ψ τ₀)) +
          (controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ₀)) -
            controlPropagator N s ctrl (δ * t) τ₀ (nlsNonlin N hs κ p (ψ τ₀))) := by
        rw [map_sub]; abel
      rw [htri]
      exact (norm_add_le _ _).trans_eq (by rw [norm_controlPropagator_apply])
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hnl_lim).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hU_path)
  have hint_norm :
      ‖∫ τ in (0 : ℝ)..(δ * t),
          (-Complex.I) • controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ))‖ ≤
        ∫ τ in (0 : ℝ)..(δ * t), h τ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hdt0).trans_eq ?_
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_controlPropagator_apply]
  have hcs := sq_integral_le_sub_mul_integral_sq hdt0 hh_cont
  rw [sub_zero] at hcs
  have hsq1 :
      ‖∫ τ in (0 : ℝ)..(δ * t),
          (-Complex.I) • controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ))‖ ^ 2 ≤
        (δ * t) * ∫ τ in (0 : ℝ)..(δ * t), h τ ^ 2 := by
    have hnn1 : 0 ≤ ‖∫ τ in (0 : ℝ)..(δ * t),
        (-Complex.I) • controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ))‖ :=
      norm_nonneg _
    exact (pow_le_pow_left₀ hnn1 hint_norm 2).trans hcs
  have hh_sq_le :
      ∫ τ in (0 : ℝ)..(δ * t), h τ ^ 2 ≤
        κ ^ 2 * algebraConst N hs ^ (4 * p) * δ *
          ∫ r in (0 : ℝ)..t, ‖ψ (δ * r)‖ ^ (4 * p + 2) := by
    have hsub_int : (∫ τ in (0 : ℝ)..(δ * t), h τ ^ 2) =
        δ * ∫ r in (0 : ℝ)..t, h (δ * r) ^ 2 := by
      have h1 := intervalIntegral.smul_integral_comp_mul_left
        (f := fun τ ↦ h τ ^ 2) δ (a := 0) (b := t)
      rw [mul_zero, smul_eq_mul] at h1
      exact h1.symm
    rw [hsub_int]
    have hmaps : Set.MapsTo (fun r : ℝ ↦ δ * r) (Icc 0 t) (Icc 0 (δ * t)) :=
      fun r hr ↦ ⟨mul_nonneg hδ.le hr.1, mul_le_mul_of_nonneg_left hr.2 hδ.le⟩
    have hh_comp_cont : ContinuousOn (fun r ↦ h (δ * r) ^ 2) (Icc 0 t) :=
      (hh_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps).pow 2
    have hψ_comp_cont : ContinuousOn (fun r ↦ ‖ψ (δ * r)‖ ^ (4 * p + 2)) (Icc 0 t) :=
      ((continuous_norm.comp_continuousOn (hψ_dt.comp
        (continuous_const.mul continuous_id).continuousOn hmaps)).pow (4 * p + 2))
    calc δ * ∫ r in (0 : ℝ)..t, h (δ * r) ^ 2
        ≤ δ * ∫ r in (0 : ℝ)..t,
            (κ ^ 2 * algebraConst N hs ^ (4 * p)) * ‖ψ (δ * r)‖ ^ (4 * p + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hδ.le
          refine intervalIntegral.integral_mono_on ht0 (hh_comp_cont.intervalIntegrable_of_Icc ht0)
            ((hψ_comp_cont.intervalIntegrable_of_Icc ht0).const_mul _) fun r _ ↦ ?_
          dsimp only [h]
          have hn1 := norm_nlsNonlin_le hs κ p (ψ (δ * r))
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hn1 2
          calc ‖nlsNonlin N hs κ p (ψ (δ * r))‖ ^ 2
              ≤ (|κ| * algebraConst N hs ^ (2 * p) * ‖ψ (δ * r)‖ ^ (2 * p + 1)) ^ 2 := hpow
            _ = κ ^ 2 * algebraConst N hs ^ (4 * p) * ‖ψ (δ * r)‖ ^ (4 * p + 2) := by
                rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← pow_mul]
                have h4p : 2 * p * 2 = 4 * p := by omega
                have h4p2 : (2 * p + 1) * 2 = 4 * p + 2 := by omega
                rw [h4p, h4p2]
      _ = κ ^ 2 * algebraConst N hs ^ (4 * p) * δ *
            ∫ r in (0 : ℝ)..t, ‖ψ (δ * r)‖ ^ (4 * p + 2) := by
          rw [intervalIntegral.integral_const_mul]; ring
  calc ‖∫ τ in (0 : ℝ)..(δ * t),
          (-Complex.I) • controlPropagator N s ctrl (δ * t) τ (nlsNonlin N hs κ p (ψ τ))‖ ^ 2
      ≤ (δ * t) * ∫ τ in (0 : ℝ)..(δ * t), h τ ^ 2 := hsq1
    _ ≤ (δ * t) * (κ ^ 2 * algebraConst N hs ^ (4 * p) * δ *
          ∫ r in (0 : ℝ)..t, ‖ψ (δ * r)‖ ^ (4 * p + 2)) :=
        mul_le_mul_of_nonneg_left hh_sq_le hdt0
    _ = κ ^ 2 * algebraConst N hs ^ (4 * p) * δ ^ 2 * t *
          ∫ r in (0 : ℝ)..t, ‖ψ (δ * r)‖ ^ (4 * p + 2) := by ring

end Papers.arxiv_2307_15819
