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
# Persistence Under Initial Perturbations and Small-Time Reachability

This module develops the general global-bootstrap existence theorem from a priori `H^s` bounds for
arbitrary bounded interval-integrable controls, the persistence of mild solutions under small
perturbations of the initial datum (`exists_isNlsMildSolution_near_solution`), and the
small-time approximate reachability relation `IsSmallTimeReachable` together with its reflexivity,
transitivity, and closure properties used in the proof of Theorem 1.1 (`thm:main-result`) of
`arXiv:2307.15819`.

## Main declarations

* `Papers.«arxiv-2307.15819».IsNlsMildSolution.mono`: restriction of a mild solution to `[0, T']`
  for `0 \le T' \le T`.
* `Papers.«arxiv-2307.15819».exists_isNlsMildSolution_of_bound`: global existence on `[0, T]` for
  any bounded interval-integrable control from an a priori bound on local mild solutions.
* `Papers.«arxiv-2307.15819».exists_isNlsMildSolution_near_solution`: persistence and Lipschitz
  stability of a mild solution on `[0, T]` for small initial-data perturbations under a piecewise
  constant control.
* `Papers.«arxiv-2307.15819».IsSmallTimeReachable`: small-time approximate reachability for
  `(NLS)` with piecewise constant controls, along with `.refl`, `.trans`, `.of_closure`, and
  `.to_Ico`.

## Source correspondence

* Section 2 (`prop:well`) and Section 6 (`sec:proof`, eqs. (6.1)–(6.6)): persistence of solutions
  under small initial perturbations and transitivity of small-time reachability via control
  concatenation.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap FourierTransform BesselPotentialSpace ENNReal NNReal Topology

namespace Papers.arxiv_2307_15819

/-- Restriction of a mild solution on `[0, T]` to a subinterval `[0, T']` (`0 ≤ T' ≤ T`). -/
theorem IsNlsMildSolution.mono {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ctrl : ControlLaw N} {ψ₀ : StateSpace N s} {T T' : ℝ} {ψ : ℝ → StateSpace N s}
    (hψ : IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ) (hT'0 : 0 ≤ T') (hT'T : T' ≤ T) :
    IsNlsMildSolution N hs κ p ctrl ψ₀ T' ψ := by
  rw [isNlsMildSolution_iff]
  refine ⟨hT'0, hψ.continuousOn.mono (Icc_subset_Icc_right hT'T), fun t ht ↦ ?_⟩
  exact hψ.duhamel ⟨ht.1, ht.2.trans hT'T⟩

private lemma exists_isNlsMildSolution_on_step_general {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) {ctrl : ControlLaw N} {M₀ B T : ℝ} (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B)
    (hT : 0 < T) (hctrl₁ : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T)
    (hctrl₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T)
    (hctrl_bd : ∀ τ ∈ Icc 0 T, |(ctrl τ).1| ≤ M₀)
    (hstep : (M₀ * ‖potentialMulOp N s‖ +
      |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p) +
      |κ| * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p + 1)) * T ≤ 1 / (2 * (B + 1)))
    (φ₀ : StateSpace N s) (hφ₀ : ‖φ₀‖ ≤ B) :
    ∃ ψ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p ctrl φ₀ T ψ := by
  let R : ℝ := B + 1
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  let L : ℝ := |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * R ^ (2 * p)
  let Bnl : ℝ := |κ| * algebraConst N hs ^ (2 * p) * R ^ (2 * p + 1)
  let K₀ : ℝ := M₀ * ‖potentialMulOp N s‖ + max L Bnl
  have ha := (pos_algebraConst N hs).le
  have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hBnl0 : 0 ≤ Bnl := by dsimp only [Bnl]; positivity
  have hK₀ : 0 ≤ K₀ := add_nonneg (mul_nonneg hM₀ (norm_nonneg _)) (le_max_of_le_left hL0)
  have hK₀_le : K₀ * T ≤ 1 / (2 * R) := by
    have hmax : max L Bnl ≤ L + Bnl :=
      max_le (le_add_of_nonneg_right hBnl0) (le_add_of_nonneg_left hL0)
    exact (mul_le_mul_of_nonneg_right (by dsimp only [K₀]; linarith) hT.le).trans hstep
  have hw_half_le : K₀ * T ≤ 1 / 2 :=
    hK₀_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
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
  have hrhs_norm_bd : ∀ (f : Ball) (t' τ : ℝ), τ ∈ Icc 0 T →
      ‖nlsRhs N hs κ p ctrl t' τ (extFn f.1 τ)‖ ≤ K₀ * R := fun f t' τ hτ ↦ by
    refine (norm_nlsRhs_le N hs κ p ctrl t' τ (extFn f.1 τ)).trans ?_
    have hfn := hext_norm f τ
    have hBnl_le : |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1) ≤
        max L Bnl * R := by
      calc |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
          ≤ Bnl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfn _)
            (by positivity)
        _ ≤ Bnl * R := le_mul_of_one_le_right hBnl0 hR1
        _ ≤ max L Bnl * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0.le
    have hctrl_τ := hctrl_bd τ hτ
    calc |(ctrl τ).1| * ‖potentialMulOp N s‖ * ‖extFn f.1 τ‖ +
            |κ| * algebraConst N hs ^ (2 * p) * ‖extFn f.1 τ‖ ^ (2 * p + 1)
        ≤ M₀ * ‖potentialMulOp N s‖ * R + max L Bnl * R := by gcongr
      _ = K₀ * R := by dsimp only [K₀]; ring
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
    obtain ⟨δ₁, hδ₁, hprop₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hU_cont t₀ ht₀) (ε / 2) (half_pos hε)
    let δ₂ : ℝ := ε / (2 * K_bd)
    have hδ₂ : 0 < δ₂ := by positivity
    have hint_sub : ∀ {a b t' : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → t' ∈ Icc 0 T → a ≤ b → b ≤ t' →
        ‖∫ τ in a..b, nlsRhs N hs κ p ctrl t' τ (extFn f.1 τ)‖ ≤ K_bd * (b - a) := by
      intro a b t' ha_m hb_m ht'_m hab hbt'
      have hint_b := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) ht'_m
      have hint_ab :
          IntervalIntegrable (fun τ ↦ nlsRhs N hs κ p ctrl t' τ (extFn f.1 τ)) volume a b :=
        hint_b.mono_set
          (by rw [uIcc_of_le ht'_m.1, uIcc_of_le hab]; exact Icc_subset_Icc ha_m.1 hbt')
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
      have hle_K : ∀ τ ∈ Icc a b, ‖nlsRhs N hs κ p ctrl t' τ (extFn f.1 τ)‖ ≤ K_bd :=
        fun τ hτ ↦ (hrhs_norm_bd f t' τ ⟨ha_m.1.trans hτ.1, hτ.2.trans hb_m.2⟩).trans
          (by dsimp only [K_bd]; linarith)
      exact (intervalIntegral.integral_mono_on hab hint_ab.norm intervalIntegrable_const
        hle_K).trans_eq (by simp [mul_comm])
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
    have hd₁ : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
    have hd₂ : dist t t₀ < δ₂ := hdist.trans_le (min_le_right _ _)
    rcases le_total t₀ t with hle | hge
    · rw [hsplit_ev f.1 ht₀ ht hle, dist_eq_norm]
      have htri : (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) +
          ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)) - picardRaw f.1 t₀ =
          (controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
            controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)) +
          ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ) := by
        rw [controlPropagator_self, ContinuousLinearMap.id_apply]; abel
      have hdist_le : t - t₀ < δ₂ := by
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hd₂
      rw [htri]
      calc ‖_ + ∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖
          ≤ ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖∫ τ in t₀..t, nlsRhs N hs κ p ctrl t τ (extFn f.1 τ)‖ := norm_add_le _ _
        _ < ε / 2 + K_bd * (t - t₀) :=
            add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hprop₁ ht hd₁)
              (hint_sub ht₀ ht ht hle le_rfl)
        _ < ε / 2 + K_bd * δ₂ := by gcongr
        _ = ε := by dsimp only [δ₂]; field_simp; ring
    · have hpt₀ := hsplit_ev f.1 ht ht₀ hge
      have hU_pt₀ : controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) =
          picardRaw f.1 t + controlPropagator N s ctrl t t₀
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
      have hdist_le : t₀ - t < δ₂ := by
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at hd₂
      rw [dist_eq_norm, hdiff_eq]
      calc ‖_ - controlPropagator N s ctrl t t₀
              (∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ))‖
          ≤ ‖controlPropagator N s ctrl t t₀ (picardRaw f.1 t₀) -
              controlPropagator N s ctrl t₀ t₀ (picardRaw f.1 t₀)‖ +
            ‖∫ τ in t..t₀, nlsRhs N hs κ p ctrl t₀ τ (extFn f.1 τ)‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_controlPropagator_apply])
        _ < ε / 2 + K_bd * (t₀ - t) :=
            add_lt_add_of_lt_of_le (by simpa [dist_eq_norm] using hprop₁ ht hd₁)
              (hint_sub ht ht₀ ht₀ hge le_rfl)
        _ < ε / 2 + K_bd * δ₂ := by gcongr
        _ = ε := by dsimp only [δ₂]; field_simp; ring
  let Φ : Ball → Ball := fun f ↦
    ⟨⟨fun t : Icc 0 T ↦ picardRaw f.1 t.1,
        continuousOn_iff_continuous_domRestrict.mp (hpicard_cont f)⟩,
      fun t ↦ by
        dsimp only [ContinuousMap.coe_mk, picardRaw]
        have hint_f := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) t.2
        have hR_half : ‖φ₀‖ + (1 / (2 * R)) * R ≤ R := by
          have hRne : R ≠ 0 := hR0.ne'; dsimp only [R] at hRne ⊢; field_simp; linarith
        calc ‖controlPropagator N s ctrl t.1 0 φ₀ +
                ∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖
            ≤ ‖controlPropagator N s ctrl t.1 0 φ₀‖ +
                ‖∫ τ in (0 : ℝ)..t.1, nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖ := norm_add_le _ _
          _ ≤ ‖φ₀‖ + ∫ τ in (0 : ℝ)..t.1, ‖nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ)‖ := by
              rw [norm_controlPropagator_apply]; gcongr
              exact intervalIntegral.norm_integral_le_integral_norm t.2.1
          _ ≤ ‖φ₀‖ + ∫ _ in (0 : ℝ)..t.1, K₀ * R := by
              gcongr
              exact intervalIntegral.integral_mono_on t.2.1 hint_f.norm intervalIntegrable_const
                fun τ hτ ↦ hrhs_norm_bd f t.1 τ ⟨hτ.1, hτ.2.trans t.2.2⟩
          _ = ‖φ₀‖ + (K₀ * t.1) * R := by
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
          _ ≤ ‖φ₀‖ + (K₀ * T) * R := by gcongr; exact t.2.2
          _ ≤ ‖φ₀‖ + (1 / (2 * R)) * R := by gcongr
          _ ≤ R := hR_half⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
    rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro t; rw [dist_eq_norm]; change ‖picardRaw f.1 t.1 - picardRaw g.1 t.1‖ ≤ _
    dsimp only [picardRaw]
    have h1 := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont f.1) t.2
    have h2 := intervalIntegrable_nlsRhs hs κ p hT.le hctrl₁ hctrl₂ (hext_cont g.1) t.2
    rw [add_sub_add_comm, sub_self, zero_add, ← intervalIntegral.integral_sub h1 h2]
    calc ‖∫ τ in (0 : ℝ)..t.1,
            (nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) -
              nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ))‖
        ≤ ∫ τ in (0 : ℝ)..t.1,
            ‖nlsRhs N hs κ p ctrl t.1 τ (extFn f.1 τ) - nlsRhs N hs κ p ctrl t.1 τ (extFn g.1 τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ ≤ ∫ _ in (0 : ℝ)..t.1, K₀ * dist f.1 g.1 := by
          refine intervalIntegral.integral_mono_on t.2.1 (h1.sub h2).norm intervalIntegrable_const
            fun τ hτ ↦ (norm_nlsRhs_sub_le N hs κ p ctrl t.1 τ (extFn f.1 τ) (extFn g.1 τ)).trans
              ?_
          have hm : max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖ ≤ R := max_le (hext_norm f τ) (hext_norm g τ)
          have hm0 : 0 ≤ max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖ := le_max_of_le_left (norm_nonneg _)
          have hdist_pt : ‖extFn f.1 τ - extFn g.1 τ‖ ≤ dist f.1 g.1 := by
            rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp τ)
          have hL_le : |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) *
              (max ‖extFn f.1 τ‖ ‖extFn g.1 τ‖) ^ (2 * p) ≤ max L Bnl := by
            refine le_trans ?_ (le_max_left L Bnl); dsimp only [L]; gcongr
          refine mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right
            (hctrl_bd τ ⟨hτ.1, hτ.2.trans t.2.2⟩) (norm_nonneg _)) hL_le)
            hdist_pt (norm_nonneg _) hK₀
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

/-- Global-time bootstrap extension for arbitrary bounded interval-integrable controls: if an
a priori bound `B` holds on `[0, T']` for every mild solution on `[0, T']` (`0 < T' \le T`)
starting from `\psi_0`, then a mild solution exists on `[0, T]`. -/
theorem exists_isNlsMildSolution_of_bound {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (κ : ℝ) (p : ℕ) {ctrl : ControlLaw N} (ψ₀ : StateSpace N s) {T : ℝ} (hT : 0 < T)
    (hctrl₁ : IntervalIntegrable (fun r ↦ (ctrl r).1) volume 0 T)
    (hctrl₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl r).2 j) volume 0 T)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hctrl_bd : ∀ τ ∈ Icc 0 T, |(ctrl τ).1| ≤ M₀)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (T' : ℝ), 0 < T' → T' ≤ T → ∀ (ψ : ℝ → StateSpace N s),
      IsNlsMildSolution N hs κ p ctrl ψ₀ T' ψ → ∀ t ∈ Icc 0 T', ‖ψ t‖ ≤ B) :
    ∃ ψ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p ctrl ψ₀ T ψ := by
  let Cw0 : ℝ := M₀ * ‖potentialMulOp N s‖ +
    |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p) +
    |κ| * algebraConst N hs ^ (2 * p) * (B + 1) ^ (2 * p + 1)
  let Cw : ℝ := Cw0 + 1
  have ha := (pos_algebraConst N hs).le
  have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
  have hCw_pos : 0 < Cw := by dsimp only [Cw, Cw0]; positivity
  let step : ℝ := 1 / (2 * (B + 1) * Cw)
  have hstep_pos : 0 < step := by positivity
  have hstep_cond : ∀ (t : ℝ), 0 < t → t ≤ step → Cw0 * t ≤ 1 / (2 * (B + 1)) := fun t ht htle ↦ by
    have hB1 : B + 1 ≠ 0 := by linarith
    calc Cw0 * t ≤ Cw * step := mul_le_mul (by dsimp only [Cw]; linarith) htle ht.le hCw_pos.le
      _ = 1 / (2 * (B + 1)) := by dsimp only [step]; field_simp [hCw_pos.ne', hB1]
  have hstep_ind : ∀ m : ℕ, ∀ (T' : ℝ), 0 ≤ T' → T' ≤ T → T' ≤ m * step →
      ∃ ψ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p ctrl ψ₀ T' ψ := by
    intro m
    induction m with
    | zero =>
        intro T' hT'0 _ hT'm
        simp only [Nat.cast_zero, zero_mul] at hT'm
        have hT'zero : T' = 0 := le_antisymm hT'm hT'0
        subst hT'zero
        refine ⟨fun _ ↦ ψ₀, isNlsMildSolution_iff.mpr ⟨le_rfl, continuousOn_const, fun t ht ↦ ?_⟩⟩
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
    | succ m ih =>
        intro T' hT'0 hT'T hT'm
        by_cases hT_prev : T' ≤ (m : ℝ) * step
        · exact ih T' hT'0 hT'T hT_prev
        · push Not at hT_prev
          let T₁ : ℝ := (m : ℝ) * step
          have hT₁_nn : 0 ≤ T₁ := by positivity
          have hT₁_le : T₁ ≤ T := hT_prev.le.trans hT'T
          obtain ⟨ψ₁, hψ₁⟩ := ih T₁ hT₁_nn hT₁_le le_rfl
          have hψ₁_bd : ‖ψ₁ T₁‖ ≤ B := by
            rcases eq_or_lt_of_le hT₁_nn with h0 | hpos
            · rw [← h0, hψ₁.apply_zero]
              obtain ⟨T_loc, hT_loc_pos, hT_loc_le, ψ_loc, hψ_loc⟩ :=
                exists_isNlsMildSolution hs κ p hT hctrl₁ hctrl₂ ψ₀
              have h0b := hbound T_loc hT_loc_pos hT_loc_le ψ_loc hψ_loc 0 ⟨le_rfl, hT_loc_pos.le⟩
              rwa [hψ_loc.apply_zero] at h0b
            · exact hbound T₁ hpos hT₁_le ψ₁ hψ₁ T₁ ⟨hT₁_nn, le_rfl⟩
          let T₂ : ℝ := T' - T₁
          have hT₂_pos : 0 < T₂ := sub_pos.mpr hT_prev
          have hT₂_le : T₂ ≤ step := by
            have : T' ≤ ((m : ℝ) + 1) * step := by simpa [Nat.cast_add, Nat.cast_one] using hT'm
            dsimp only [T₂, T₁]; linarith
          have hT₁₂_eq : T₁ + T₂ = T' := by dsimp only [T₂]; ring
          let ctrl' : ControlLaw N := fun r ↦ ctrl (T₁ + r)
          have hsub_icc : uIcc T₁ (T₁ + T₂) ⊆ uIcc 0 T := by
            rw [uIcc_of_le hT.le, uIcc_of_le (le_add_of_nonneg_right hT₂_pos.le)]
            exact Icc_subset_Icc hT₁_nn (by linarith)
          have hctrl'₁ : IntervalIntegrable (fun r ↦ (ctrl' r).1) volume 0 T₂ := by
            simpa only [ctrl', sub_self, add_sub_cancel_left] using
              (hctrl₁.mono_set hsub_icc).comp_add_left T₁
          have hctrl'₂ : ∀ j : Fin N, IntervalIntegrable (fun r ↦ (ctrl' r).2 j) volume 0 T₂ :=
            fun j ↦ by
              simpa only [ctrl', sub_self, add_sub_cancel_left] using
                ((hctrl₂ j).mono_set hsub_icc).comp_add_left T₁
          have hctrl'_bd : ∀ τ ∈ Icc 0 T₂, |(ctrl' τ).1| ≤ M₀ := fun τ hτ ↦
            hctrl_bd (T₁ + τ) ⟨add_nonneg hT₁_nn hτ.1, by linarith [hτ.2]⟩
          obtain ⟨ψ₂, hψ₂⟩ := exists_isNlsMildSolution_on_step_general hs κ p hM₀ hB hT₂_pos
            hctrl'₁ hctrl'₂ hctrl'_bd (hstep_cond T₂ hT₂_pos hT₂_le) (ψ₁ T₁) hψ₁_bd
          have hsub0 : uIcc 0 T₁ ⊆ uIcc 0 T := by
            rw [uIcc_of_le hT.le, uIcc_of_le hT₁_nn]; exact Icc_subset_Icc_right hT₁_le
          have hcat := isNlsMildSolution_concat (hctrl₁.mono_set hsub0)
            (fun j ↦ (hctrl₂ j).mono_set hsub0) hctrl'₁ hctrl'₂ hψ₁ hψ₂
          have hconcat_eq : concatControlHalfOpen N T₁ ctrl ctrl' = ctrl := by
            funext t
            by_cases h : t < T₁
            · exact concatControlHalfOpen_apply_of_lt h ctrl ctrl'
            · rw [concatControlHalfOpen_apply_of_ge (not_lt.mp h)]; dsimp only [ctrl']; simp
          rw [hconcat_eq, hT₁₂_eq] at hcat
          exact ⟨_, hcat⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (T / step)
  exact hstep_ind m T hT.le le_rfl ((div_le_iff₀ hstep_pos).mp hm)

/-- **Persistence under small initial perturbations (Section 2, `prop:well`, & Section 6).**
Given a mild solution `\psi` on `[0, T]` with initial datum `\eta` under a piecewise constant
control `ctrl`, there exist `C > 0` and `\delta > 0` such that for every `y` with
`\|y - \eta\|_{H^s} < \delta`, a mild solution `\varphi` from `y` exists on the whole `[0, T]`
and satisfies `\|\varphi(t) - \psi(t)\|_{H^s} \le C \|y - \eta\|_{H^s}` for all `t \in [0, T]`. -/
theorem exists_isNlsMildSolution_near_solution {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s}
    {κ : ℝ} {p : ℕ} {ctrl : ControlLaw N} {η : StateSpace N s} {T : ℝ}
    {ψ : ℝ → StateSpace N s} (hctrl : IsPiecewiseConstantOn N T ctrl)
    (hψ : IsNlsMildSolution N hs κ p ctrl η T ψ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y : StateSpace N s, ‖y - η‖ < δ →
      ∃ φ : ℝ → StateSpace N s, IsNlsMildSolution N hs κ p ctrl y T φ ∧
        ∀ t ∈ Icc 0 T, ‖φ t - ψ t‖ ≤ C * ‖y - η‖ := by
  rcases eq_or_lt_of_le hψ.nonneg with hT0 | hT
  · have hT_eq : T = 0 := hT0.symm
    subst hT_eq
    refine ⟨1, one_pos, 1, one_pos, fun y _ ↦ ⟨fun _ ↦ y, ?_, fun t ht ↦ ?_⟩⟩
    · refine isNlsMildSolution_iff.mpr ⟨le_rfl, continuousOn_const, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; simp
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      rw [hψ.apply_zero, one_mul]
  · obtain ⟨hctrl₁, hctrl₂⟩ := hctrl.intervalIntegrable
    obtain ⟨M₀, hM₀, hctrl_bd_all⟩ := hctrl.exists_bound
    have hctrl_bd : ∀ τ ∈ Icc 0 T, |(ctrl τ).1| ≤ M₀ := fun τ hτ ↦ (hctrl_bd_all τ hτ).1
    obtain ⟨Mψ', hMψ'⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
    let Mψ : ℝ := max 0 Mψ'
    have hMψ_nn : 0 ≤ Mψ := le_max_left _ _
    have hψ_bd : ∀ t ∈ Icc 0 T, ‖ψ t‖ ≤ Mψ := fun t ht ↦ (hMψ' t ht).trans (le_max_right _ _)
    let B : ℝ := Mψ + 1
    have hB : 0 ≤ B := by linarith
    let K : ℝ := M₀ * ‖potentialMulOp N s‖ +
      |κ| * (2 * p + 1 : ℝ) * algebraConst N hs ^ (2 * p) * B ^ (2 * p)
    have ha := (pos_algebraConst N hs).le
    have hp2 : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    let C : ℝ := Real.exp (K * T)
    have hC_pos : 0 < C := Real.exp_pos _
    have hC_ge1 : 1 ≤ C := Real.one_le_exp (mul_nonneg hK0 hT.le)
    let δ : ℝ := 1 / (2 * C)
    have hδ_pos : 0 < δ := by positivity
    have hnear_bd : ∀ (y : StateSpace N s), ‖y - η‖ < δ →
        ∀ (T' : ℝ), 0 < T' → T' ≤ T → ∀ (φ : ℝ → StateSpace N s),
        IsNlsMildSolution N hs κ p ctrl y T' φ → ∀ t ∈ Icc 0 T', ‖φ t - ψ t‖ < 1 := by
      intro y hy T' hT' hT'T φ hφ
      by_contra hnot; simp only [not_forall, not_lt] at hnot
      obtain ⟨t_bad, ht_bad, hge_bad⟩ := hnot
      let S_bad : Set ℝ := {t ∈ Icc 0 T' | 1 ≤ ‖φ t - ψ t‖}
      have hS_ne : S_bad.Nonempty := ⟨t_bad, ht_bad, hge_bad⟩
      have hS_bdd : BddBelow S_bad := ⟨0, fun x hx ↦ hx.1.1⟩
      let t₀ : ℝ := sInf S_bad
      have ht₀_mem : t₀ ∈ Icc 0 T' :=
        ⟨le_csInf hS_ne fun x hx ↦ hx.1.1,
          (csInf_le hS_bdd (show t_bad ∈ S_bad from ⟨ht_bad, hge_bad⟩)).trans ht_bad.2⟩
      have hdiff_cont : ContinuousOn (fun t ↦ ‖φ t - ψ t‖) (Icc 0 T') :=
        continuous_norm.comp_continuousOn
          (hφ.continuousOn.sub (hψ.continuousOn.mono (Icc_subset_Icc_right hT'T)))
      have ht₀_ge1 : 1 ≤ ‖φ t₀ - ψ t₀‖ :=
        ((hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
          hS_ne hS_bdd).2
      have hbefore : ∀ t ∈ Ico 0 t₀, ‖φ t - ψ t‖ < 1 := fun t ht ↦ by
        by_contra hge; push Not at hge
        linarith [ht.2, csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_mem.2⟩, hge⟩]
      rcases eq_or_lt_of_le ht₀_mem.1 with h0 | hpos
      · rw [← h0, hφ.apply_zero, hψ.apply_zero] at ht₀_ge1
        have hhalf : δ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hlim : Tendsto (fun t ↦ ‖φ t - ψ t‖) (𝓝[<] t₀) (𝓝 ‖φ t₀ - ψ t₀‖) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
        exact (hdiff_cont t₀ ht₀_mem).tendsto.mono_left
          (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_mem.2)))
      have hle_at_t₀ : ‖φ t₀ - ψ t₀‖ ≤ 1 := le_of_tendsto hlim
        (by filter_upwards [Ioo_mem_nhdsLT hpos] with t ht; exact (hbefore t ⟨ht.1.le, ht.2⟩).le)
      have hle_on : ∀ t ∈ Icc 0 t₀, ‖φ t - ψ t‖ ≤ 1 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hle_at_t₀
        · exact (hbefore t ⟨ht.1, hlt⟩).le
      have ht₀T : t₀ ≤ T := ht₀_mem.2.trans hT'T
      have hM_on : ∀ t ∈ Icc 0 t₀, max ‖φ t‖ ‖ψ t‖ ≤ B := fun t ht ↦ by
        have hψt := hψ_bd t ⟨ht.1, ht.2.trans ht₀T⟩
        have hφt : ‖φ t‖ ≤ B := calc
          ‖φ t‖ = ‖ψ t + (φ t - ψ t)‖ := by rw [add_sub_cancel]
          _ ≤ ‖ψ t‖ + ‖φ t - ψ t‖ := norm_add_le _ _
          _ ≤ Mψ + 1 := add_le_add hψt (hle_on t ht)
        exact max_le hφt (by linarith)
      have hsub_t₀ : uIcc 0 t₀ ⊆ uIcc 0 T := by
        rw [uIcc_of_le hT.le, uIcc_of_le ht₀_mem.1]; exact Icc_subset_Icc_right ht₀T
      have hgr := isNlsMildSolution_lipschitz_of_bound (hctrl₁.mono_set hsub_t₀)
        (fun j ↦ (hctrl₂ j).mono_set hsub_t₀) hM₀
        (fun τ hτ ↦ hctrl_bd τ ⟨hτ.1, hτ.2.trans ht₀T⟩)
        (hφ.mono ht₀_mem.1 ht₀_mem.2) (hψ.mono ht₀_mem.1 ht₀T) hM_on t₀ ⟨ht₀_mem.1, le_rfl⟩
      rw [max_eq_right hB] at hgr
      have hexp : Real.exp (K * t₀) ≤ C := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀T hK0)
      have hlt_half : ‖φ t₀ - ψ t₀‖ < 1 / 2 := calc
        ‖φ t₀ - ψ t₀‖ ≤ Real.exp (K * t₀) * ‖y - η‖ := hgr
        _ ≤ C * ‖y - η‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ < C * δ := mul_lt_mul_of_pos_left hy hC_pos
        _ = 1 / 2 := by dsimp only [δ]; field_simp [hC_pos.ne']
      linarith
    refine ⟨C, hC_pos, δ, hδ_pos, fun y hy ↦ ?_⟩
    have hbound_y : ∀ (T' : ℝ), 0 < T' → T' ≤ T → ∀ (φ : ℝ → StateSpace N s),
        IsNlsMildSolution N hs κ p ctrl y T' φ → ∀ t ∈ Icc 0 T', ‖φ t‖ ≤ B := by
      intro T' hT' hT'T φ hφ t ht
      have hlt1 := hnear_bd y hy T' hT' hT'T φ hφ t ht
      have hψt := hψ_bd t ⟨ht.1, ht.2.trans hT'T⟩
      calc ‖φ t‖ = ‖ψ t + (φ t - ψ t)‖ := by rw [add_sub_cancel]
        _ ≤ ‖ψ t‖ + ‖φ t - ψ t‖ := norm_add_le _ _
        _ ≤ Mψ + 1 := add_le_add hψt hlt1.le
    obtain ⟨φ, hφ⟩ := exists_isNlsMildSolution_of_bound hs κ p y hT hctrl₁ hctrl₂ hM₀ hctrl_bd hB
      hbound_y
    refine ⟨φ, hφ, fun t ht ↦ ?_⟩
    have hM_T : ∀ τ ∈ Icc 0 T, max ‖φ τ‖ ‖ψ τ‖ ≤ B := fun τ hτ ↦
      max_le (hbound_y T hT le_rfl φ hφ τ hτ) ((hψ_bd τ hτ).trans (by linarith))
    have hgr := isNlsMildSolution_lipschitz_of_bound hctrl₁ hctrl₂ hM₀ hctrl_bd hφ hψ hM_T t ht
    rw [max_eq_right hB] at hgr
    have hexp : Real.exp (K * t) ≤ C := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK0)
    exact hgr.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- Small-time approximate reachability for `(NLS)`: `\psi_1` is small-time reachable from
`\psi_0` if for every `\varepsilon > 0` and every time horizon `T > 0`, there exist
`\tau \in (0, T)`, a piecewise constant control `ctrl` on `[0, \tau]`, and a mild solution `\psi`
from `\psi_0` satisfying `\|\psi(\tau) - \psi_1\|_{H^s} < \varepsilon`. -/
def IsSmallTimeReachable (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ψ₀ ψ₁ : StateSpace N s) : Prop :=
  ∀ ε > 0, ∀ T > 0, ∃ τ ∈ Ioo (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
    IsPiecewiseConstantOn N τ ctrl ∧ IsNlsMildSolution N hs κ p ctrl ψ₀ τ ψ ∧ ‖ψ τ - ψ₁‖ < ε

theorem isSmallTimeReachable_def (N : ℕ) {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ) :
    IsSmallTimeReachable N hs κ p = fun ψ₀ ψ₁ ↦
      ∀ ε > 0, ∀ T > 0, ∃ τ ∈ Ioo (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
        IsPiecewiseConstantOn N τ ctrl ∧ IsNlsMildSolution N hs κ p ctrl ψ₀ τ ψ ∧
          ‖ψ τ - ψ₁‖ < ε := by
  funext ψ₀ ψ₁
  rw [IsSmallTimeReachable]

@[simp]
theorem isSmallTimeReachable_iff {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ψ₀ ψ₁ : StateSpace N s} :
    IsSmallTimeReachable N hs κ p ψ₀ ψ₁ ↔
      ∀ ε > 0, ∀ T > 0, ∃ τ ∈ Ioo (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
        IsPiecewiseConstantOn N τ ctrl ∧ IsNlsMildSolution N hs κ p ctrl ψ₀ τ ψ ∧
          ‖ψ τ - ψ₁‖ < ε := by
  rw [isSmallTimeReachable_def]

/-- Every state `\psi_0 \in H^s(\mathbb{R}^N, \mathbb{C})` is small-time reachable from itself
via the zero control on an arbitrarily short positive time interval. -/
theorem IsSmallTimeReachable.refl {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 < s) (κ : ℝ) (p : ℕ)
    (ψ₀ : StateSpace N s) :
    IsSmallTimeReachable N hs κ p ψ₀ ψ₀ := by
  rw [isSmallTimeReachable_iff]
  intro ε hε T hT
  let ctrl : ControlLaw N := constControl N 0 0
  have hpw := IsPiecewiseConstantOn.const hT.le (0 : ℝ) (0 : Fin N → ℝ)
  obtain ⟨τ₀, hτ₀_pos, _, ψ, hψ⟩ := exists_isNlsMildSolution hs κ p hT
    hpw.intervalIntegrable.1 hpw.intervalIntegrable.2 ψ₀
  have hlim : Tendsto ψ (𝓝[Icc 0 τ₀] 0) (𝓝 ψ₀) := by
    have hc := (hψ.continuousOn 0 ⟨le_rfl, hτ₀_pos.le⟩).tendsto
    rwa [hψ.apply_zero] at hc
  obtain ⟨δ, hδ_pos, hδ_prop⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp ((Metric.tendsto_nhds.mp hlim) ε hε)
  let τ : ℝ := min (τ₀ / 2) (min (T / 2) (δ / 2))
  have hτ_pos : 0 < τ := lt_min (half_pos hτ₀_pos) (lt_min (half_pos hT) (half_pos hδ_pos))
  have hτ_lt_T : τ < T := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hT))
  have hτ_le_τ₀ : τ ≤ τ₀ := (min_le_left _ _).trans (half_le_self hτ₀_pos.le)
  have hτ_lt_δ : τ < δ :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hdist : dist (ψ τ) ψ₀ < ε := by
    refine hδ_prop ⟨?_, ⟨hτ_pos.le, hτ_le_τ₀⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    exact hτ_lt_δ
  refine ⟨τ, ⟨hτ_pos, hτ_lt_T⟩, ctrl, ψ, IsPiecewiseConstantOn.const hτ_pos.le 0 0,
    hψ.mono hτ_pos.le hτ_le_τ₀, ?_⟩
  rwa [← dist_eq_norm]

/-- **Transitivity of small-time approximate reachability (Section 6).**
Concatenating a small-time piecewise constant control steering `\psi_0` close to `\psi_1` with a
control steering `\psi_1` close to `\psi_2`, using `exists_isNlsMildSolution_near_solution` to
absorb the initial discrepancy `\psi(\tau_1) - \psi_1`, yields a piecewise constant control
steering `\psi_0` arbitrarily close to `\psi_2` in arbitrarily small time. -/
theorem IsSmallTimeReachable.trans {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ψ₀ ψ₁ ψ₂ : StateSpace N s}
    (h01 : IsSmallTimeReachable N hs κ p ψ₀ ψ₁)
    (h12 : IsSmallTimeReachable N hs κ p ψ₁ ψ₂) :
    IsSmallTimeReachable N hs κ p ψ₀ ψ₂ := by
  rw [isSmallTimeReachable_iff] at h01 h12 ⊢
  intro ε hε T hT
  obtain ⟨τ₂, hτ₂, ctrl₂, ψ_2, hctrl₂, hψ_2, hclose₂⟩ :=
    h12 (ε / 2) (half_pos hε) (T / 2) (half_pos hT)
  obtain ⟨C, hC_pos, δ, hδ_pos, hnear⟩ := exists_isNlsMildSolution_near_solution hctrl₂ hψ_2
  let ε₁ : ℝ := min δ (ε / (2 * C))
  have hε₁_pos : 0 < ε₁ := lt_min hδ_pos (div_pos hε (by positivity))
  obtain ⟨τ₁, hτ₁, ctrl₁, ψ_1, hctrl₁, hψ_1, hclose₁⟩ :=
    h01 ε₁ hε₁_pos (T / 2) (half_pos hT)
  obtain ⟨φ, hφ, hφ_est⟩ := hnear (ψ_1 τ₁) (hclose₁.trans_le (min_le_left _ _))
  have hφ_err : ‖φ τ₂ - ψ_2 τ₂‖ < ε / 2 := calc
    ‖φ τ₂ - ψ_2 τ₂‖ ≤ C * ‖ψ_1 τ₁ - ψ₁‖ := hφ_est τ₂ ⟨hτ₂.1.le, le_rfl⟩
    _ < C * ε₁ := mul_lt_mul_of_pos_left hclose₁ hC_pos
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = ε / 2 := by field_simp [hC_pos.ne']
  let τ : ℝ := τ₁ + τ₂
  let ctrl : ControlLaw N := concatControlHalfOpen N τ₁ ctrl₁ ctrl₂
  let ψ : ℝ → StateSpace N s := fun t ↦ if t ≤ τ₁ then ψ_1 t else φ (t - τ₁)
  refine ⟨τ, ⟨add_pos hτ₁.1 hτ₂.1, by linarith [hτ₁.2, hτ₂.2]⟩, ctrl, ψ,
    hctrl₁.concatHalfOpen hτ₂.1 hctrl₂,
    isNlsMildSolution_concat hctrl₁.intervalIntegrable.1 hctrl₁.intervalIntegrable.2
      hctrl₂.intervalIntegrable.1 hctrl₂.intervalIntegrable.2 hψ_1 hφ, ?_⟩
  have hψ_at : ψ τ = φ τ₂ := by
    dsimp only [ψ, τ]
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [hτ₂.1])]
    simp
  rw [hψ_at]
  calc ‖φ τ₂ - ψ₂‖ = ‖(φ τ₂ - ψ_2 τ₂) + (ψ_2 τ₂ - ψ₂)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖φ τ₂ - ψ_2 τ₂‖ + ‖ψ_2 τ₂ - ψ₂‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hφ_err hclose₂
    _ = ε := add_halves ε

/-- Closure property of small-time approximate reachability: if `\psi_1` is the limit of states
that are small-time reachable from `\psi_0`, then `\psi_1` is itself small-time reachable from
`\psi_0`. -/
theorem IsSmallTimeReachable.of_closure {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ψ₀ ψ₁ : StateSpace N s}
    (h : ∀ ε > 0, ∃ y : StateSpace N s, ‖y - ψ₁‖ < ε ∧ IsSmallTimeReachable N hs κ p ψ₀ y) :
    IsSmallTimeReachable N hs κ p ψ₀ ψ₁ := by
  rw [isSmallTimeReachable_iff]
  intro ε hε T hT
  obtain ⟨y, hy_close, hy_reach⟩ := h (ε / 2) (half_pos hε)
  rw [isSmallTimeReachable_iff] at hy_reach
  obtain ⟨τ, hτ, ctrl, ψ, hctrl, hψ, hclose⟩ := hy_reach (ε / 2) (half_pos hε) T hT
  refine ⟨τ, hτ, ctrl, ψ, hctrl, hψ, ?_⟩
  calc ‖ψ τ - ψ₁‖ = ‖(ψ τ - y) + (y - ψ₁)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖ψ τ - y‖ + ‖y - ψ₁‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hclose hy_close
    _ = ε := add_halves ε

/-- Weakening the open arrival-time interval `(0, T)` in `IsSmallTimeReachable` to `[0, T)`. -/
theorem IsSmallTimeReachable.to_Ico {N : ℕ} {s : ℝ} {hs : (N : ℝ) / 2 < s} {κ : ℝ} {p : ℕ}
    {ψ₀ ψ₁ : StateSpace N s}
    (h : IsSmallTimeReachable N hs κ p ψ₀ ψ₁) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∃ τ ∈ Ico (0 : ℝ) T, ∃ (ctrl : ControlLaw N) (ψ : ℝ → StateSpace N s),
      IsPiecewiseConstantOn N τ ctrl ∧ IsNlsMildSolution N hs κ p ctrl ψ₀ τ ψ ∧ ‖ψ τ - ψ₁‖ < ε := by
  rw [isSmallTimeReachable_iff] at h
  obtain ⟨τ, hτ, ctrl, ψ, hctrl, hψ, hclose⟩ := h ε hε T hT
  exact ⟨τ, ⟨hτ.1.le, hτ.2⟩, ctrl, ψ, hctrl, hψ, hclose⟩

end Papers.arxiv_2307_15819
