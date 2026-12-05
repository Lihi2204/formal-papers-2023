module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.SturmLiouvilleStripBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Strip Absorption for Fourth-Derivative Forcing

This module builds on `SturmLiouvilleStripBounds` to prove the complex strip absorption bound
for $-(\alpha w')' + \beta w = -V^{(4)}$ with $O((m + 3)^2 / R_0^2)$ growth across iterated solves.

## Main declarations

- `complex_sl_strip_bound_of_fourthDeriv`, `exists_complex_sl_strip_bound_of_fourthDeriv`:
  complex strip absorption bounds preserving $O(m^2)$ growth across iterated solves.

## Source correspondence

- Supports Section 3.2 (`\label{thm:main0}`) outer asymptotic regularity bounds.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff Interval NNReal Topology
open Filter MeasureTheory Metric Set

public section

private lemma complex_sl_strip_identity_of_fourthDeriv {R₀ : ℝ} (hR₀ : 0 < R₀)
    {α_ext β_ext V_ext W P : ℂ → ℂ}
    (hα_ext : DifferentiableOn ℂ α_ext (stripDomain R₀))
    (hβ_ext : DifferentiableOn ℂ β_ext (stripDomain R₀))
    (hV_ext : DifferentiableOn ℂ V_ext (stripDomain R₀))
    (hW : DifferentiableOn ℂ W (stripDomain R₀))
    (hP : DifferentiableOn ℂ P (stripDomain R₀))
    (hα_ne : ∀ z ∈ stripDomain R₀, α_ext z ≠ 0)
    (hW_deriv : ∀ z ∈ stripDomain R₀, HasDerivAt W (P z / α_ext z) z)
    (hP_deriv : ∀ z ∈ stripDomain R₀,
      HasDerivAt P (β_ext z * W z + iteratedDeriv 4 V_ext z) z)
    {z : ℂ} (hz : z ∈ stripDomain R₀) :
    let x₀ := projI z
    let c₀ : ℂ := (x₀ : ℂ)
    let ζ : ℂ := z - c₀
    let γ : ℝ → ℂ := fun t ↦ c₀ + (t : ℂ) * ζ
    let Q : ℂ → ℂ := fun w ↦ P w - iteratedDeriv 3 V_ext w
    (W z = W c₀ + iteratedDeriv 2 V_ext z / α_ext z - iteratedDeriv 2 V_ext c₀ / α_ext c₀ +
      (∫ t in (0 : ℝ)..1,
        ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))) +
      (∫ t in (0 : ℝ)..1, ζ * (Q c₀ / α_ext (γ t))) +
      ∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q (γ t) - Q c₀ = ∫ s in (0 : ℝ)..t, ζ * (β_ext (γ s) * W (γ s)) := by
  intro x₀ c₀ ζ γ Q
  have hU_open : IsOpen (stripDomain R₀) := isOpen_stripDomain R₀
  have hV2_diff := differentiableOn_iteratedDeriv_of_isOpen hU_open hV_ext 2
  have hV3_diff := differentiableOn_iteratedDeriv_of_isOpen hU_open hV_ext 3
  have hQ_diff : DifferentiableOn ℂ Q (stripDomain R₀) := hP.sub hV3_diff
  have hx₀ : x₀ ∈ Icc (0 : ℝ) 1 := projI_mem_Icc z
  have hc₀ : c₀ ∈ stripDomain R₀ := Icc_subset_stripDomain hR₀ hx₀
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ stripDomain R₀ := fun t ht ↦ by
    have hsmul : γ t = (1 - t) • c₀ + t • z := by simp [γ, ζ, Complex.real_smul]; ring
    rw [hsmul]
    exact convex_stripDomain R₀ hc₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hQ_deriv : ∀ w ∈ stripDomain R₀, HasDerivAt Q (β_ext w * W w) w := fun w hw ↦ by
    have hV3_d : HasDerivAt (iteratedDeriv 3 V_ext) (iteratedDeriv 4 V_ext w) w := by
      have h4 : deriv (iteratedDeriv 3 V_ext) w = iteratedDeriv 4 V_ext w := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ (n := 3)]
      rw [← h4]
      exact (hV3_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    refine ((hP_deriv w hw).sub hV3_d).congr_deriv ?_; ring
  have hQ_ftc : ∀ t ∈ Icc (0 : ℝ) 1,
      Q (γ t) - Q c₀ = ∫ s in (0 : ℝ)..t, ζ * (β_ext (γ s) * W (γ s)) := fun t ht ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Q (γ u)) (ζ * (β_ext (γ s) * W (γ s))) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simpa [Complex.real_smul, smul_eq_mul] using
        hasDerivAt_comp_affine_ofReal (a := c₀) (b := ζ)
          (hQ_deriv (γ s) (hγ_mem s (Icc_subset_Icc_right ht.2 hs)))
    have hcont : ContinuousOn (fun s : ℝ ↦ ζ * (β_ext (γ s) * W (γ s))) (Icc (0 : ℝ) t) :=
      continuousOn_const.mul ((hβ_ext.continuousOn.comp hγ_cont.continuousOn fun s hs ↦
        hγ_mem s (Icc_subset_Icc_right ht.2 hs)).mul (hW.continuousOn.comp hγ_cont.continuousOn
        fun s hs ↦ hγ_mem s (Icc_subset_Icc_right ht.2 hs)))
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc ht.1)).symm
  have hW_ftc : W z - W c₀ = ∫ t in (0 : ℝ)..1, ζ * (P (γ t) / α_ext (γ t)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ W (γ s)) (ζ * (P (γ t) / α_ext (γ t))) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simpa [Complex.real_smul, smul_eq_mul] using
        hasDerivAt_comp_affine_ofReal (a := c₀) (b := ζ) (hW_deriv (γ t) (hγ_mem t ht))
    have hcont : ContinuousOn (fun t : ℝ ↦ ζ * (P (γ t) / α_ext (γ t))) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hP.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem t ht).div (hα_ext.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem t ht) fun t ht ↦ hα_ne (γ t) (hγ_mem t ht))
    simpa [γ, ζ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc zero_le_one)).symm
  have hV2_ibp : iteratedDeriv 2 V_ext z / α_ext z - iteratedDeriv 2 V_ext c₀ / α_ext c₀ =
      ∫ t in (0 : ℝ)..1, (ζ * (iteratedDeriv 3 V_ext (γ t) / α_ext (γ t)) -
        ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ iteratedDeriv 2 V_ext (γ s) / α_ext (γ s))
          (ζ * (iteratedDeriv 3 V_ext (γ t) / α_ext (γ t)) -
            ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hm := hγ_mem t ht
      have hV2_d : HasDerivAt (iteratedDeriv 2 V_ext) (iteratedDeriv 3 V_ext (γ t)) (γ t) := by
        have h3 : deriv (iteratedDeriv 2 V_ext) (γ t) = iteratedDeriv 3 V_ext (γ t) := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ (n := 2)]
        rw [← h3]
        exact (hV2_diff.differentiableAt (hU_open.mem_nhds hm)).hasDerivAt
      have hα_d : HasDerivAt α_ext (deriv α_ext (γ t)) (γ t) :=
        (hα_ext.differentiableAt (hU_open.mem_nhds hm)).hasDerivAt
      have hcomp := hasDerivAt_comp_affine_ofReal (a := c₀) (b := ζ)
        (hV2_d.fun_div hα_d (hα_ne (γ t) hm))
      refine hcomp.congr_deriv ?_; rw [smul_eq_mul]; field_simp [hα_ne (γ t) hm]
    have hcont : ContinuousOn (fun t : ℝ ↦ ζ * (iteratedDeriv 3 V_ext (γ t) / α_ext (γ t)) -
        ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t)))
        (Icc (0 : ℝ) 1) :=
      (continuousOn_const.mul ((hV3_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem t ht).div (hα_ext.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem t ht) fun t ht ↦ hα_ne (γ t) (hγ_mem t ht))).sub
        (continuousOn_const.mul ((((hα_ext.deriv hU_open).continuousOn.comp hγ_cont.continuousOn
          fun t ht ↦ hγ_mem t ht).div ((hα_ext.continuousOn.pow 2).comp hγ_cont.continuousOn
          fun t ht ↦ hγ_mem t ht) fun t ht ↦ pow_ne_zero 2 (hα_ne (γ t) (hγ_mem t ht))).mul
          (hV2_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hγ_mem t ht)))
    simpa [γ, ζ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc zero_le_one)).symm
  have hi_V3 : IntervalIntegrable (fun t : ℝ ↦ ζ * (iteratedDeriv 3 V_ext (γ t) / α_ext (γ t)))
      volume 0 1 :=
    (continuousOn_const.mul ((hV3_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
      hγ_mem t ht).div (hα_ext.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
      hγ_mem t ht) fun t ht ↦ hα_ne (γ t) (hγ_mem t ht))).intervalIntegrable_of_Icc zero_le_one
  have hi_αV2 : IntervalIntegrable (fun t : ℝ ↦
      ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))) volume 0 1 :=
    (continuousOn_const.mul ((((hα_ext.deriv hU_open).continuousOn.comp hγ_cont.continuousOn
      fun t ht ↦ hγ_mem t ht).div ((hα_ext.continuousOn.pow 2).comp hγ_cont.continuousOn
      fun t ht ↦ hγ_mem t ht) fun t ht ↦ pow_ne_zero 2 (hα_ne (γ t) (hγ_mem t ht))).mul
      (hV2_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
      hγ_mem t ht))).intervalIntegrable_of_Icc zero_le_one
  have hi_Qc₀ : IntervalIntegrable (fun t : ℝ ↦ ζ * (Q c₀ / α_ext (γ t))) volume 0 1 :=
    (continuousOn_const.mul (continuousOn_const.div (hα_ext.continuousOn.comp hγ_cont.continuousOn
      fun t ht ↦ hγ_mem t ht) fun t ht ↦ hα_ne (γ t) (hγ_mem t ht))).intervalIntegrable_of_Icc
      zero_le_one
  have hi_Qrem : IntervalIntegrable (fun t : ℝ ↦ ζ * ((Q (γ t) - Q c₀) / α_ext (γ t)))
      volume 0 1 :=
    (continuousOn_const.mul (((hQ_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
      hγ_mem t ht).sub continuousOn_const).div (hα_ext.continuousOn.comp hγ_cont.continuousOn
      fun t ht ↦ hγ_mem t ht) fun t ht ↦ hα_ne (γ t) (hγ_mem t ht))).intervalIntegrable_of_Icc
      zero_le_one
  have hsum_int : (∫ t in (0 : ℝ)..1, ζ * (P (γ t) / α_ext (γ t))) =
      (∫ t in (0 : ℝ)..1, ζ * (iteratedDeriv 3 V_ext (γ t) / α_ext (γ t))) +
        (∫ t in (0 : ℝ)..1, ζ * (Q c₀ / α_ext (γ t))) +
        ∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t)) := by
    rw [← intervalIntegral.integral_add hi_V3 hi_Qc₀,
      ← intervalIntegral.integral_add (hi_V3.add hi_Qc₀) hi_Qrem]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_; dsimp [Q]; ring
  rw [intervalIntegral.integral_sub hi_V3 hi_αV2] at hV2_ibp
  refine ⟨?_, hQ_ftc⟩
  have hW_eq_sub : W z = W c₀ + ∫ t in (0 : ℝ)..1, ζ * (P (γ t) / α_ext (γ t)) :=
    eq_add_of_sub_eq' hW_ftc
  have hI_V3 : ∫ t in (0 : ℝ)..1, ζ * (iteratedDeriv 3 V_ext (γ t) / α_ext (γ t)) =
      (iteratedDeriv 2 V_ext z / α_ext z - iteratedDeriv 2 V_ext c₀ / α_ext c₀) +
        ∫ t in (0 : ℝ)..1,
          ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t)) :=
    eq_add_of_sub_eq hV2_ibp.symm
  rw [hW_eq_sub, hsum_int, hI_V3]; ring

/-- Complex strip absorption bound for $-(\alpha w')' + \beta w = -V^{(4)}$, preserving
$O((m + 3)^2 / R_0^2)$ growth across iterated solves and updating the strip-weight exponent
from $m$ to $\max(m + 2, 3)$. -/
theorem complex_sl_strip_bound_of_fourthDeriv {α β : ℝ → ℝ} {R₀ Cα γα Cβ γβ αmin : ℝ}
    (hR₀ : 0 < R₀) (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    {α_ext β_ext : ℂ → ℂ}
    (hα_ext : DifferentiableOn ℂ α_ext (stripDomain R₀))
    (hβ_ext : DifferentiableOn ℂ β_ext (stripDomain R₀))
    (hα_lb_c : ∀ z ∈ stripDomain R₀, αmin / 2 ≤ ‖α_ext z‖)
    (hα'_ub_c : ∀ z ∈ stripDomain R₀, ‖deriv α_ext z‖ ≤ 2 * Cα / R₀)
    (hβ_ub_c : ∀ z ∈ stripDomain R₀, ‖β_ext z‖ ≤ 2 * Cβ)
    (hR₀_small : (8 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (V w : ℝ → ℝ) (V_ext W P : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
        0 ≤ M_V →
        ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
        DifferentiableOn ℂ V_ext (stripDomain R₀) →
        (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
        (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
        DifferentiableOn ℂ W (stripDomain R₀) →
        DifferentiableOn ℂ P (stripDomain R₀) →
        (∀ z ∈ stripDomain R₀, HasDerivAt W (P z / α_ext z) z) →
        (∀ z ∈ stripDomain R₀, HasDerivAt P (β_ext z * W z + iteratedDeriv 4 V_ext z) z) →
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) →
        (∀ x ∈ Icc (0 : ℝ) 1, P (x : ℂ) = ((α x * derivWithin w (Icc (0 : ℝ) 1) x : ℝ) : ℂ)) →
        ∀ z ∈ stripDomain R₀,
          ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
            (R₀ / stripDist R₀ z) ^ (max (m + 2) 3) := by
  obtain ⟨Cw, Cq, hCw, hCq, hreal⟩ :=
    sturmLiouville_real_bound_of_fourthDeriv hCα hγα hCβ hγβ hα hβ hαmin hα_lb_real hβ_lb_real
  set C2e : ℝ := 2 * Real.exp 1
  set C_step : ℝ :=
    2 * (C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2))
  have hC2e_pos : 0 < C2e := by positivity
  have hC2e_ge1 : 1 ≤ C2e := by have := Real.add_one_le_exp (1 : ℝ); dsimp [C2e]; linarith
  refine ⟨C_step, by positivity, fun V w V_ext W P m M_V hMV hV hw hode
      hV_ext hV_eq hV_bound hW hP hW_deriv hP_deriv hW_eq hP_eq z hz ↦ ?_⟩
  have hα_ne : ∀ w' ∈ stripDomain R₀, α_ext w' ≠ 0 := fun w' hw' ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hα_lb_c w' hw'))
  set k : ℕ := max (m + 2) 3
  have hk3 : 3 ≤ k := le_max_right _ _
  have hmk : m + 2 ≤ k := le_max_left _ _
  set E : ℝ := |w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hV2_c : ∀ w' ∈ stripDomain R₀,
      ‖iteratedDeriv 2 V_ext w'‖ ≤ C2e * E * (R₀ / stripDist R₀ w') ^ (m + 2) := fun w' hw' ↦ by
    have h1 := complex_iteratedDeriv2_strip_weight_le hR₀ hMV m hV_ext hV_bound hw'
    have h2 : ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V ≤ E := by
      dsimp [E]; linarith [abs_nonneg (w 0), abs_nonneg (w 1)]
    calc ‖iteratedDeriv 2 V_ext w'‖
        ≤ (2 * Real.exp 1 * ((m : ℝ) + 3) ^ 2 / R₀ ^ 2) * M_V *
            (R₀ / stripDist R₀ w') ^ (m + 2) := h1
      _ = C2e * (((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) * (R₀ / stripDist R₀ w') ^ (m + 2) := by
          dsimp [C2e]; ring
      _ ≤ C2e * E * (R₀ / stripDist R₀ w') ^ (m + 2) := by
          gcongr; exact pow_nonneg (div_nonneg hR₀.le (stripDist_pos hw').le) _
  have hV2_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 V (Icc (0 : ℝ) 1) x| ≤
      C2e * (((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) := fun x hx ↦ by
    have heq := complex_iteratedDeriv_eq_within_of_Icc hR₀ hV hV_ext hV_eq 2 x hx
    have h1 := complex_iteratedDeriv2_strip_weight_le hR₀ hMV m hV_ext hV_bound
      (Icc_subset_stripDomain hR₀ hx)
    rw [stripDist_of_mem_Icc R₀ hx, div_self hR₀.ne', one_pow, mul_one, heq,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans_eq (by dsimp [C2e]; ring)
  have hM2_le := supNormI_le (by positivity) hV2_Icc
  obtain ⟨hw_sup, hq_real⟩ := hreal V w hV hw hode
  have hE_scale : |w 0| + |w 1| + supNormI (iteratedDerivWithin 2 V (Icc (0 : ℝ) 1)) ≤ C2e * E := by
    dsimp [E]
    calc |w 0| + |w 1| + supNormI (iteratedDerivWithin 2 V (Icc (0 : ℝ) 1))
        ≤ C2e * (|w 0| + |w 1|) + C2e * (((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) := by
          gcongr; exact le_mul_of_one_le_left (by positivity) hC2e_ge1
      _ = C2e * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) := by ring
  have hr_bound : ∀ r : ℝ, ‖z - (projI z : ℂ)‖ < r → r < R₀ →
      ‖W z‖ ≤ C_step * E * (r / stripDist r z) ^ k := by
    intro r hzr_lt hrR
    have hz_r : z ∈ stripDomain r := mem_stripDomain_iff r z |>.mpr hzr_lt
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hzr_lt
    have hcomp := isCompact_closure_stripDomain r
    have hcl_sub : closure (stripDomain r) ⊆ stripDomain R₀ := closure_stripDomain_subset hrR
    have hne : (closure (stripDomain r)).Nonempty :=
      ⟨0, subset_closure (zero_mem_stripDomain hr_pos)⟩
    let Φ : ℂ → ℝ := fun w' ↦ ‖W w'‖ * (stripDist r w' / r) ^ k
    have hΦ_cont : ContinuousOn Φ (closure (stripDomain r)) :=
      ((hW.continuousOn.mono hcl_sub).norm).mul
        ((((continuous_stripDist r).div_const r).pow k).continuousOn)
    obtain ⟨zmax, hzmax_cl, hzmax_max⟩ := hcomp.exists_isMaxOn hne hΦ_cont
    set Mr : ℝ := Φ zmax
    have hMr_nn : 0 ≤ Mr := by
      have h0 : 0 ≤ Φ 0 := mul_nonneg (norm_nonneg _) (pow_nonneg (div_nonneg
        (stripDist_pos (zero_mem_stripDomain hr_pos)).le hr_pos.le) k)
      exact h0.trans (hzmax_max (subset_closure (zero_mem_stripDomain hr_pos)))
    have hW_strip_r : ∀ w' ∈ stripDomain r, ‖W w'‖ ≤ Mr * (r / stripDist r w') ^ k := by
      intro w' hw'
      have hd_pos : 0 < stripDist r w' := stripDist_pos hw'
      have hφ := hzmax_max (subset_closure hw')
      have heq_w : ‖W w'‖ = Φ w' * (r / stripDist r w') ^ k := by
        dsimp [Φ]; rw [mul_assoc, ← mul_pow]; field_simp [hr_pos.ne', hd_pos.ne']; simp
      rw [heq_w]
      exact mul_le_mul_of_nonneg_right hφ (pow_nonneg (div_nonneg hr_pos.le hd_pos.le) k)
    have hMr_le : Mr ≤ C_step * E := by
      rcases eq_or_lt_of_le hMr_nn with hMr0 | _
      · rw [← hMr0]; positivity
      · have hzmax_dist_ne : stripDist r zmax ≠ 0 := by
          intro hd0
          have : Mr = 0 := by dsimp [Mr, Φ]; rw [hd0, zero_div, zero_pow (by omega), mul_zero]
          linarith
        have hzmax_norm_le : ‖zmax - (projI zmax : ℂ)‖ ≤ r := by
          have hcont : Continuous (fun w' : ℂ ↦ ‖w' - (projI w' : ℂ)‖) :=
            (continuous_id.sub (Complex.continuous_ofReal.comp continuous_projI)).norm
          exact (isClosed_Iic.preimage hcont).closure_subset_iff.mpr
            (fun w' hw' ↦ (mem_stripDomain_iff r w' |>.mp hw').le) hzmax_cl
        have hzmax_r : zmax ∈ stripDomain r := by
          rw [mem_stripDomain_iff]
          have hd_ne : r - ‖zmax - (projI zmax : ℂ)‖ ≠ 0 := by
            simpa [stripDist_def] using hzmax_dist_ne
          exact lt_of_le_of_ne hzmax_norm_le fun heq ↦ hd_ne (sub_eq_zero.mpr heq.symm)
        have hzmax_R₀ : zmax ∈ stripDomain R₀ := stripDomain_mono hrR.le hzmax_r
        obtain ⟨hid, hQ_ftc⟩ := complex_sl_strip_identity_of_fourthDeriv hR₀ hα_ext hβ_ext hV_ext
          hW hP hα_ne hW_deriv hP_deriv hzmax_R₀
        set x₀ : ℝ := projI zmax
        have hx₀ : x₀ ∈ Icc (0 : ℝ) 1 := projI_mem_Icc zmax
        set c₀ : ℂ := (x₀ : ℂ)
        set ζ : ℂ := zmax - c₀
        set γ : ℝ → ℂ := fun t ↦ c₀ + (t : ℂ) * ζ
        set Q : ℂ → ℂ := fun w' ↦ P w' - iteratedDeriv 3 V_ext w'
        set a : ℝ := ‖ζ‖
        have ha_nn : 0 ≤ a := norm_nonneg _
        have ha_lt : a < r := mem_stripDomain_iff r zmax |>.mp hzmax_r
        set D : ℝ := r / stripDist r zmax
        have hDz_ge1 : 1 ≤ D := (one_le_div (stripDist_pos hzmax_r)).mpr (stripDist_le r zmax)
        have hD_eq : D = r / (r - a) := by dsimp [D]; rw [stripDist_def]
        have hγ_r : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ stripDomain r := fun t ht ↦ by
          have hsmul : γ t = (1 - t) • c₀ + t • zmax := by simp [γ, ζ, Complex.real_smul]; ring
          rw [hsmul]
          exact convex_stripDomain r (Icc_subset_stripDomain hr_pos hx₀) hzmax_r
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
        have hγ_R₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ stripDomain R₀ :=
          fun t ht ↦ stripDomain_mono hrR.le (hγ_r t ht)
        have hγ_dist : ∀ t ∈ Icc (0 : ℝ) 1, stripDist r (γ t) = r - t * a := fun t ht ↦ by
          simpa [γ, ζ, c₀, x₀, a] using stripDist_segment r zmax ht
        have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
        have hU_open : IsOpen (stripDomain R₀) := isOpen_stripDomain R₀
        have hV2_diff := differentiableOn_iteratedDeriv_of_isOpen hU_open hV_ext 2
        have hV3_diff := differentiableOn_iteratedDeriv_of_isOpen hU_open hV_ext 3
        have hQ_diff : DifferentiableOn ℂ Q (stripDomain R₀) := hP.sub hV3_diff
        have hWc₀_bd : ‖W c₀‖ ≤ C2e * Cw * E * D ^ k := by
          have h1 : ‖W c₀‖ ≤ Cw * (C2e * E) := by
            rw [hW_eq x₀ hx₀, Complex.norm_real, Real.norm_eq_abs]
            exact (abs_le_supNormI hw.continuousOn hx₀).trans
              (hw_sup.trans (mul_le_mul_of_nonneg_left hE_scale hCw.le))
          calc ‖W c₀‖ ≤ C2e * Cw * E := by linarith
            _ ≤ C2e * Cw * E * D ^ k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDz_ge1)
        have hV2z_bd : ‖iteratedDeriv 2 V_ext zmax / α_ext zmax‖ ≤
            C2e * (2 / αmin) * E * D ^ k := by
          rw [norm_div]
          have hrat := (pow_le_pow_left₀ (div_nonneg hR₀.le (stripDist_pos hzmax_R₀).le)
            (strip_ratio_mono hrR hzmax_r) _).trans (pow_le_pow_right₀ hDz_ge1 hmk)
          have h1 := (hV2_c zmax hzmax_R₀).trans (mul_le_mul_of_nonneg_left hrat (by positivity))
          calc ‖iteratedDeriv 2 V_ext zmax‖ / ‖α_ext zmax‖
              ≤ (C2e * E * D ^ k) / (αmin / 2) :=
                div_le_div₀ (by positivity) h1 (by positivity) (hα_lb_c zmax hzmax_R₀)
            _ = C2e * (2 / αmin) * E * D ^ k := by ring
        have hV2c₀_bd : ‖iteratedDeriv 2 V_ext c₀ / α_ext c₀‖ ≤
            C2e * (2 / αmin) * E * D ^ k := by
          rw [norm_div]
          have hc₀_R₀ := Icc_subset_stripDomain hR₀ hx₀
          have h1 : ‖iteratedDeriv 2 V_ext c₀‖ ≤ C2e * E := by
            simpa [c₀, stripDist_of_mem_Icc R₀ hx₀, div_self hR₀.ne'] using hV2_c c₀ hc₀_R₀
          calc ‖iteratedDeriv 2 V_ext c₀‖ / ‖α_ext c₀‖
              ≤ (C2e * E) / (αmin / 2) :=
                div_le_div₀ (by positivity) h1 (by positivity) (hα_lb_c c₀ hc₀_R₀)
            _ = C2e * (2 / αmin) * E := by ring
            _ ≤ C2e * (2 / αmin) * E * D ^ k :=
                le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDz_ge1)
        have hQc₀_bd : ‖Q c₀‖ ≤ C2e * Cq * E := by
          have heq3 := complex_iteratedDeriv_eq_within_of_Icc hR₀ hV hV_ext hV_eq 3 x₀ hx₀
          have hQc₀_eq : Q c₀ = ((α x₀ * derivWithin w (Icc (0 : ℝ) 1) x₀ -
              iteratedDerivWithin 3 V (Icc (0 : ℝ) 1) x₀ : ℝ) : ℂ) := by
            dsimp [Q, c₀]; rw [hP_eq x₀ hx₀, heq3]; push_cast; ring
          rw [hQc₀_eq, Complex.norm_real, Real.norm_eq_abs]
          exact (hq_real x₀ hx₀).trans
            ((mul_le_mul_of_nonneg_left hE_scale hCq.le).trans_eq (by ring))
        have hQc₀_int_bd : ‖∫ t in (0 : ℝ)..1, ζ * (Q c₀ / α_ext (γ t))‖ ≤
            C2e * ((2 * R₀ / αmin) * Cq) * E * D ^ k := by
          have h1 : ‖∫ t in (0 : ℝ)..1, ζ * (Q c₀ / α_ext (γ t))‖ ≤
              R₀ * ((C2e * Cq * E) / (αmin / 2)) := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const
              (C := R₀ * ((C2e * Cq * E) / (αmin / 2))) fun t ht ↦ ?_).trans (by simp)
            rw [uIoc_of_le zero_le_one] at ht
            have htm := Ioc_subset_Icc_self ht
            rw [norm_mul, norm_div]
            exact mul_le_mul (ha_lt.le.trans hrR.le) (div_le_div₀ (by positivity) hQc₀_bd
              (by positivity) (hα_lb_c (γ t) (hγ_R₀ t htm))) (by positivity) hR₀.le
          rw [show R₀ * ((C2e * Cq * E) / (αmin / 2)) =
              C2e * ((2 * R₀ / αmin) * Cq) * E by ring] at h1
          exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDz_ge1))
        have hα'V2_int_bd :
            ‖∫ t in (0 : ℝ)..1,
              ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))‖ ≤
            C2e * (8 * Cα / αmin ^ 2) * E * D ^ k := by
          set A₁ : ℝ := (2 * Cα / R₀) * (4 / αmin ^ 2) * (C2e * E)
          have hA₁_nn : 0 ≤ A₁ := by positivity
          have hcont_int : ContinuousOn (fun t : ℝ ↦
              ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t)))
              (Icc (0 : ℝ) 1) :=
            continuousOn_const.mul ((((hα_ext.deriv hU_open).continuousOn.comp hγ_cont.continuousOn
              fun t ht ↦ hγ_R₀ t ht).div ((hα_ext.continuousOn.pow 2).comp hγ_cont.continuousOn
              fun t ht ↦ hγ_R₀ t ht) fun t ht ↦ pow_ne_zero 2 (hα_ne (γ t) (hγ_R₀ t ht))).mul
              (hV2_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hγ_R₀ t ht))
          have hcont_rhs : ContinuousOn (fun t : ℝ ↦ A₁ * a * (r / (r - t * a)) ^ k)
              (Icc (0 : ℝ) 1) :=
            continuousOn_const.mul ((continuousOn_const.div (continuousOn_const.sub
              (continuousOn_id.mul continuousOn_const)) fun t ht ↦ by
                dsimp; rw [← hγ_dist t ht]
                exact (stripDist_pos (hγ_r t ht)).ne').pow k)
          have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
              ‖ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))‖ ≤
                A₁ * (a * (r / (r - t * a)) ^ k) := fun t ht ↦ by
            have htm := hγ_R₀ t ht
            have htr := hγ_r t ht
            rw [norm_mul, norm_mul, norm_div, norm_pow]
            have hα_inv2 : (‖α_ext (γ t)‖ ^ 2)⁻¹ ≤ 4 / αmin ^ 2 := by
              have h1 := div_le_div_of_nonneg_left zero_le_one
                (by positivity : (0 : ℝ) < (αmin / 2) ^ 2)
                (pow_le_pow_left₀ (by positivity) (hα_lb_c (γ t) htm) 2)
              simpa [one_div] using h1.trans_eq (by ring)
            have hV2_t : ‖iteratedDeriv 2 V_ext (γ t)‖ ≤ C2e * E * (r / (r - t * a)) ^ k := by
              have hrat1 : R₀ / stripDist R₀ (γ t) ≤ r / (r - t * a) := by
                simpa [hγ_dist t ht] using strip_ratio_mono hrR htr
              have hge1 : 1 ≤ r / (r - t * a) := by
                rw [← hγ_dist t ht]
                exact (one_le_div (stripDist_pos htr)).mpr (stripDist_le r (γ t))
              have hrat2 := (pow_le_pow_left₀ (div_nonneg hR₀.le (stripDist_pos htm).le) hrat1
                _).trans (pow_le_pow_right₀ hge1 hmk)
              exact (hV2_c (γ t) htm).trans (mul_le_mul_of_nonneg_left hrat2 (by positivity))
            have hprod_α :
                ‖deriv α_ext (γ t)‖ / ‖α_ext (γ t)‖ ^ 2 ≤ (2 * Cα / R₀) * (4 / αmin ^ 2) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul (hα'_ub_c (γ t) htm) hα_inv2
                (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
            calc a * ((‖deriv α_ext (γ t)‖ / ‖α_ext (γ t)‖ ^ 2) * ‖iteratedDeriv 2 V_ext (γ t)‖)
                ≤ a * (((2 * Cα / R₀) * (4 / αmin ^ 2)) * (C2e * E * (r / (r - t * a)) ^ k)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hprod_α hV2_t (norm_nonneg _) (by positivity)) ha_nn
              _ = A₁ * (a * (r / (r - t * a)) ^ k) := by dsimp [A₁]; ring
          have hint_le : ‖∫ t in (0 : ℝ)..1,
                ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t))‖ ≤
              A₁ * (a * ∫ t in (0 : ℝ)..1, (r / (r - t * a)) ^ k) := by
            calc ‖∫ t in (0 : ℝ)..1, _‖
                ≤ ∫ t in (0 : ℝ)..1,
                    ‖ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) *
                      iteratedDeriv 2 V_ext (γ t))‖ :=
                  intervalIntegral.norm_integral_le_integral_norm zero_le_one
              _ ≤ ∫ t in (0 : ℝ)..1, (A₁ * a * (r / (r - t * a)) ^ k) :=
                  intervalIntegral.integral_mono_on zero_le_one
                    (hcont_int.norm.intervalIntegrable_of_Icc zero_le_one)
                    (hcont_rhs.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦
                      (hpt t ht).trans_eq (by ring)
              _ = A₁ * (a * ∫ t in (0 : ℝ)..1, (r / (r - t * a)) ^ k) := by
                  rw [intervalIntegral.integral_const_mul]; ring
          have hwt := strip_weight_integral_le (by omega : 2 ≤ k) hr_pos ha_nn ha_lt
            zero_le_one le_rfl
          rw [one_mul, ← hD_eq] at hwt
          have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
            linarith
          have hwt2 : a * ∫ t in (0 : ℝ)..1, (r / (r - t * a)) ^ k ≤ R₀ * D ^ k :=
            hwt.trans (mul_le_mul ((div_le_self hr_pos.le hk1_ge1).trans hrR.le)
              (pow_le_pow_right₀ hDz_ge1 (Nat.sub_le k 1)) (by positivity) hR₀.le)
          calc ‖∫ t in (0 : ℝ)..1, _‖ ≤ A₁ * (R₀ * D ^ k) :=
                hint_le.trans (mul_le_mul_of_nonneg_left hwt2 hA₁_nn)
            _ = C2e * (8 * Cα / αmin ^ 2) * E * D ^ k := by
                dsimp [A₁]; field_simp [hR₀.ne']; ring
        have hQrem_int_bd : ‖∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))‖ ≤
            (1 / 2) * Mr * D ^ k := by
          have hQrem_pt : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q (γ t) - Q c₀‖ ≤
              (2 * Cβ * Mr) * (r / ((k : ℝ) - 1)) * (r / (r - t * a)) ^ (k - 1) := fun t ht ↦ by
            rw [hQ_ftc t ht]
            have hcont_s : ContinuousOn (fun s : ℝ ↦ ζ * (β_ext (γ s) * W (γ s)))
                (Icc (0 : ℝ) t) :=
              continuousOn_const.mul ((hβ_ext.continuousOn.comp hγ_cont.continuousOn fun s hs ↦
                hγ_R₀ s (Icc_subset_Icc_right ht.2 hs)).mul (hW.continuousOn.comp
                hγ_cont.continuousOn fun s hs ↦ hγ_R₀ s (Icc_subset_Icc_right ht.2 hs)))
            have hcont_srhs : ContinuousOn (fun s : ℝ ↦ (2 * Cβ * Mr) * a * (r / (r - s * a)) ^ k)
                (Icc (0 : ℝ) t) :=
              continuousOn_const.mul ((continuousOn_const.div (continuousOn_const.sub
                (continuousOn_id.mul continuousOn_const)) fun s hs ↦ by
                  dsimp; rw [← hγ_dist s (Icc_subset_Icc_right ht.2 hs)]
                  exact (stripDist_pos (hγ_r s (Icc_subset_Icc_right ht.2 hs))).ne').pow k)
            have hint_s : ‖∫ s in (0 : ℝ)..t, ζ * (β_ext (γ s) * W (γ s))‖ ≤
                (2 * Cβ * Mr) * (a * ∫ s in (0 : ℝ)..t, (r / (r - s * a)) ^ k) := by
              calc ‖∫ s in (0 : ℝ)..t, ζ * (β_ext (γ s) * W (γ s))‖
                  ≤ ∫ s in (0 : ℝ)..t, ‖ζ * (β_ext (γ s) * W (γ s))‖ :=
                    intervalIntegral.norm_integral_le_integral_norm ht.1
                _ ≤ ∫ s in (0 : ℝ)..t, ((2 * Cβ * Mr) * a * (r / (r - s * a)) ^ k) :=
                    intervalIntegral.integral_mono_on ht.1
                      (hcont_s.norm.intervalIntegrable_of_Icc ht.1)
                      (hcont_srhs.intervalIntegrable_of_Icc ht.1) fun s hs ↦ by
                        have hsm := Icc_subset_Icc_right ht.2 hs
                        rw [norm_mul, norm_mul]
                        have hWs := hW_strip_r (γ s) (hγ_r s hsm)
                        rw [hγ_dist s hsm] at hWs
                        calc a * (‖β_ext (γ s)‖ * ‖W (γ s)‖)
                            ≤ a * ((2 * Cβ) * (Mr * (r / (r - s * a)) ^ k)) := by
                              gcongr; exact hβ_ub_c (γ s) (hγ_R₀ s hsm)
                          _ = (2 * Cβ * Mr) * a * (r / (r - s * a)) ^ k := by ring
                _ = (2 * Cβ * Mr) * (a * ∫ s in (0 : ℝ)..t, (r / (r - s * a)) ^ k) := by
                    rw [intervalIntegral.integral_const_mul]; ring
            exact hint_s.trans ((mul_le_mul_of_nonneg_left
              (strip_weight_integral_le (by omega : 2 ≤ k) hr_pos ha_nn ha_lt ht.1 ht.2)
              (by positivity)).trans_eq (by ring))
          set A₂ : ℝ := (2 / αmin) * (2 * Cβ * Mr) * (r / ((k : ℝ) - 1))
          have hk1_ge2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
            linarith
          have hA₂_nn : 0 ≤ A₂ := by positivity
          have hcont_t : ContinuousOn (fun t : ℝ ↦ ζ * ((Q (γ t) - Q c₀) / α_ext (γ t)))
              (Icc (0 : ℝ) 1) :=
            continuousOn_const.mul (((hQ_diff.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
              hγ_R₀ t ht).sub continuousOn_const).div (hα_ext.continuousOn.comp
              hγ_cont.continuousOn fun t ht ↦ hγ_R₀ t ht) fun t ht ↦ hα_ne (γ t) (hγ_R₀ t ht))
          have hcont_trhs : ContinuousOn (fun t : ℝ ↦ A₂ * a * (r / (r - t * a)) ^ (k - 1))
              (Icc (0 : ℝ) 1) :=
            continuousOn_const.mul ((continuousOn_const.div (continuousOn_const.sub
              (continuousOn_id.mul continuousOn_const)) fun t ht ↦ by
                dsimp; rw [← hγ_dist t ht]
                exact (stripDist_pos (hγ_r t ht)).ne').pow (k - 1))
          have hint_t : ‖∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))‖ ≤
              A₂ * (a * ∫ t in (0 : ℝ)..1, (r / (r - t * a)) ^ (k - 1)) := by
            calc ‖∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))‖
                ≤ ∫ t in (0 : ℝ)..1, ‖ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))‖ :=
                  intervalIntegral.norm_integral_le_integral_norm zero_le_one
              _ ≤ ∫ t in (0 : ℝ)..1, (A₂ * a * (r / (r - t * a)) ^ (k - 1)) :=
                  intervalIntegral.integral_mono_on zero_le_one
                    (hcont_t.norm.intervalIntegrable_of_Icc zero_le_one)
                    (hcont_trhs.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ by
                      rw [norm_mul, norm_div]
                      have hdiv_le : ‖Q (γ t) - Q c₀‖ / ‖α_ext (γ t)‖ ≤
                          ((2 * Cβ * Mr) * (r / ((k : ℝ) - 1)) *
                            (r / (r - t * a)) ^ (k - 1)) / (αmin / 2) :=
                        div_le_div₀ ((norm_nonneg _).trans (hQrem_pt t ht))
                          (hQrem_pt t ht) (by positivity)
                          (hα_lb_c (γ t) (hγ_R₀ t ht))
                      calc a * (‖Q (γ t) - Q c₀‖ / ‖α_ext (γ t)‖)
                          ≤ a * (((2 * Cβ * Mr) * (r / ((k : ℝ) - 1)) *
                              (r / (r - t * a)) ^ (k - 1)) / (αmin / 2)) :=
                            mul_le_mul_of_nonneg_left hdiv_le ha_nn
                        _ = A₂ * a * (r / (r - t * a)) ^ (k - 1) := by dsimp [A₂]; ring
              _ = A₂ * (a * ∫ t in (0 : ℝ)..1, (r / (r - t * a)) ^ (k - 1)) := by
                  rw [intervalIntegral.integral_const_mul]; ring
          have hwt_t := strip_weight_integral_le (by omega : 2 ≤ k - 1) hr_pos ha_nn ha_lt
            zero_le_one le_rfl
          rw [one_mul, ← hD_eq] at hwt_t
          have hk2_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
          have hwt_t2 : a * ∫ t in (0 : ℝ)..1, (r / (r - t * a)) ^ (k - 1) ≤ r * D ^ k :=
            hwt_t.trans (mul_le_mul (div_le_self hr_pos.le hk2_ge1)
              (pow_le_pow_right₀ hDz_ge1 (Nat.le_trans (Nat.sub_le _ 1) (Nat.sub_le _ 1)))
              (by positivity) hr_pos.le)
          calc ‖∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))‖
              ≤ A₂ * (r * D ^ k) := hint_t.trans (mul_le_mul_of_nonneg_left hwt_t2 hA₂_nn)
            _ = (4 * Cβ / αmin) * (r ^ 2 / ((k : ℝ) - 1)) * Mr * D ^ k := by dsimp [A₂]; ring
            _ ≤ (4 * Cβ / αmin) * (R₀ ^ 2 / 2) * Mr * D ^ k := by
                have hdiv : r ^ 2 / ((k : ℝ) - 1) ≤ R₀ ^ 2 / 2 :=
                  div_le_div₀ (by positivity) (pow_le_pow_left₀ hr_pos.le hrR.le 2)
                    zero_lt_two hk1_ge2
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hdiv (by positivity)) hMr_nn)
                  (pow_nonneg (by positivity) k)
            _ = (2 * Cβ / αmin) * R₀ ^ 2 * Mr * D ^ k := by ring
            _ ≤ (1 / 2) * Mr * D ^ k := by
                have hR₀' : (8 * Cβ / αmin) * R₀ ^ 2 = 4 * ((2 * Cβ / αmin) * R₀ ^ 2) := by ring
                have hhalf : (2 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2 := by
                  have hnn : 0 ≤ (2 * Cβ / αmin) * R₀ ^ 2 := by positivity
                  linarith [hR₀_small]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hhalf hMr_nn) (pow_nonneg (by positivity) k)
        have hWz_bound : ‖W zmax‖ ≤
            (C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2) * E +
              (1 / 2) * Mr) * D ^ k := by
          have htri1 : ‖W zmax‖ ≤
              ‖(W c₀ + iteratedDeriv 2 V_ext zmax / α_ext zmax -
                iteratedDeriv 2 V_ext c₀ / α_ext c₀ +
                (∫ t in (0 : ℝ)..1,
                  ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t)))) +
                ∫ t in (0 : ℝ)..1, ζ * (Q c₀ / α_ext (γ t))‖ +
              ‖∫ t in (0 : ℝ)..1, ζ * ((Q (γ t) - Q c₀) / α_ext (γ t))‖ := by
            rw [hid]; exact norm_add_le _ _
          have htri2 := norm_add_le
            (W c₀ + iteratedDeriv 2 V_ext zmax / α_ext zmax -
              iteratedDeriv 2 V_ext c₀ / α_ext c₀ +
              ∫ t in (0 : ℝ)..1,
                ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t)))
            (∫ t in (0 : ℝ)..1, ζ * (Q c₀ / α_ext (γ t)))
          have htri3 := norm_add_le
            (W c₀ + iteratedDeriv 2 V_ext zmax / α_ext zmax - iteratedDeriv 2 V_ext c₀ / α_ext c₀)
            (∫ t in (0 : ℝ)..1,
              ζ * ((deriv α_ext (γ t) / α_ext (γ t) ^ 2) * iteratedDeriv 2 V_ext (γ t)))
          have htri4 := norm_sub_le (W c₀ + iteratedDeriv 2 V_ext zmax / α_ext zmax)
            (iteratedDeriv 2 V_ext c₀ / α_ext c₀)
          have htri5 := norm_add_le (W c₀) (iteratedDeriv 2 V_ext zmax / α_ext zmax)
          linarith [hWc₀_bd, hV2z_bd, hV2c₀_bd, hQc₀_int_bd, hα'V2_int_bd, hQrem_int_bd,
            show (C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2) * E +
                (1 / 2) * Mr) * D ^ k =
              C2e * Cw * E * D ^ k + C2e * (2 / αmin) * E * D ^ k +
                C2e * (2 / αmin) * E * D ^ k + C2e * (8 * Cα / αmin ^ 2) * E * D ^ k +
                C2e * ((2 * R₀ / αmin) * Cq) * E * D ^ k + (1 / 2) * Mr * D ^ k by ring]
        have hd_pos : 0 < stripDist r zmax := stripDist_pos hzmax_r
        have hMr_eq : Mr = ‖W zmax‖ * D⁻¹ ^ k := by
          dsimp [Mr, Φ, D]; rw [inv_div]
        have hD_pos : 0 < D := by dsimp [D]; positivity
        have hMr_step : Mr ≤
            C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2) * E +
              (1 / 2) * Mr := by
          have hcalc : ‖W zmax‖ * D⁻¹ ^ k ≤
              C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2) * E +
                (1 / 2) * Mr := by
            calc ‖W zmax‖ * D⁻¹ ^ k
                ≤ ((C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2) * E +
                    (1 / 2) * Mr) * D ^ k) * D⁻¹ ^ k :=
                  mul_le_mul_of_nonneg_right hWz_bound (by positivity)
              _ = C2e * (Cw + 4 / αmin + (2 * R₀ / αmin) * Cq + 8 * Cα / αmin ^ 2) * E +
                    (1 / 2) * Mr := by
                  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hD_pos.ne', one_pow, mul_one]
          rwa [← hMr_eq] at hcalc
        dsimp [C_step]; linarith
    exact (hW_strip_r z hz_r).trans (mul_le_mul_of_nonneg_right hMr_le
      (pow_nonneg (div_nonneg hr_pos.le (stripDist_pos hz_r).le) k))
  have hne_bot : (𝓝[<] R₀).NeBot := nhdsWithin_Iio_neBot (le_refl R₀)
  have htend : Tendsto (fun r : ℝ ↦ C_step * E * (r / stripDist r z) ^ k)
      (𝓝[<] R₀) (𝓝 (C_step * E * (R₀ / stripDist R₀ z) ^ k)) := by
    have hd_pos : 0 < stripDist R₀ z := stripDist_pos hz
    have ht_id : Tendsto (fun r : ℝ ↦ r) (𝓝[<] R₀) (𝓝 R₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have ht_den : Tendsto (fun r : ℝ ↦ stripDist r z) (𝓝[<] R₀) (𝓝 (stripDist R₀ z)) := by
      have : (fun r : ℝ ↦ stripDist r z) = fun r ↦ r - ‖z - (projI z : ℂ)‖ := by
        ext r; exact stripDist_def r z
      rw [this, stripDist_def]
      exact ht_id.sub tendsto_const_nhds
    exact tendsto_const_nhds.mul ((ht_id.div ht_den hd_pos.ne').pow k)
  refine ge_of_tendsto htend ?_
  have hz_mem_Ioo : R₀ ∈ Ioi ‖z - (projI z : ℂ)‖ := mem_stripDomain_iff R₀ z |>.mp hz
  have hev : ∀ᶠ r in 𝓝[<] R₀, ‖z - (projI z : ℂ)‖ < r ∧ r < R₀ :=
    eventually_nhdsWithin_iff.mpr ((isOpen_Ioi.eventually_mem hz_mem_Ioo).mono fun r hr hr_lt ↦
      ⟨hr, hr_lt⟩)
  exact hev.mono fun r ⟨h1, h2⟩ ↦ hr_bound r h1 h2

/-- Bundled holomorphic extension + strip absorption bound for $-(\alpha w')' + \beta w =
-V^{(4)}$ on `stripDomain R₀`. -/
theorem exists_complex_sl_strip_bound_of_fourthDeriv {α β : ℝ → ℝ} {R₀ Cα γα Cβ γβ αmin : ℝ}
    (hR₀ : 0 < R₀) (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    {α_ext β_ext : ℂ → ℂ}
    (hα_ext : DifferentiableOn ℂ α_ext (stripDomain R₀))
    (hβ_ext : DifferentiableOn ℂ β_ext (stripDomain R₀))
    (hα_eq : ∀ x ∈ Icc (0 : ℝ) 1, α_ext (x : ℂ) = (α x : ℂ))
    (hβ_eq : ∀ x ∈ Icc (0 : ℝ) 1, β_ext (x : ℂ) = (β x : ℂ))
    (hα_lb_c : ∀ z ∈ stripDomain R₀, αmin / 2 ≤ ‖α_ext z‖)
    (hα'_ub_c : ∀ z ∈ stripDomain R₀, ‖deriv α_ext z‖ ≤ 2 * Cα / R₀)
    (hβ_ub_c : ∀ z ∈ stripDomain R₀, ‖β_ext z‖ ≤ 2 * Cβ)
    (hR₀_small : (8 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2) :
    ∃ C_step : ℝ, 0 < C_step ∧
      ∀ (V w : ℝ → ℝ) (V_ext : ℂ → ℂ) (m : ℕ) (M_V : ℝ),
        0 ≤ M_V →
        ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
        DifferentiableOn ℂ V_ext (stripDomain R₀) →
        (∀ x ∈ Icc (0 : ℝ) 1, V_ext (x : ℂ) = (V x : ℂ)) →
        (∀ z ∈ stripDomain R₀, ‖V_ext z‖ ≤ M_V * (R₀ / stripDist R₀ z) ^ m) →
        ∃ W : ℂ → ℂ,
          DifferentiableOn ℂ W (stripDomain R₀) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
          ∀ z ∈ stripDomain R₀,
            ‖W z‖ ≤ C_step * (|w 0| + |w 1| + ((m : ℝ) + 3) ^ 2 / R₀ ^ 2 * M_V) *
              (R₀ / stripDist R₀ z) ^ (max (m + 2) 3) := by
  obtain ⟨C_step, hC_step, hbound⟩ := complex_sl_strip_bound_of_fourthDeriv hR₀ hCα hγα hCβ hγβ
    hα hβ hαmin hα_lb_real hβ_lb_real hα_ext hβ_ext hα_lb_c hα'_ub_c hβ_ub_c hR₀_small
  refine ⟨C_step, hC_step, fun V w V_ext m M_V hMV hV hw hode hV_ext hV_eq hV_bound ↦ ?_⟩
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  let g : ℝ → ℝ := fun x ↦ -iteratedDerivWithin 4 V s x
  let g_ext : ℂ → ℂ := fun z ↦ -iteratedDeriv 4 V_ext z
  have hg_cd : ContDiffOn ℝ ⊤ g s := (contDiffOn_iteratedDerivWithin hs hV 4).neg
  have hg_ext_diff : DifferentiableOn ℂ g_ext (stripDomain R₀) :=
    (differentiableOn_iteratedDeriv_of_isOpen (isOpen_stripDomain R₀) hV_ext 4).neg
  have hg_eq : ∀ x ∈ s, g_ext (x : ℂ) = (g x : ℂ) := fun x hx ↦ by
    dsimp [g, g_ext]
    rw [complex_iteratedDeriv_eq_within_of_Icc hR₀ hV hV_ext hV_eq 4 x hx]; push_cast; rfl
  have hode_g : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x := fun x hx ↦ by
    rw [hode x hx]; dsimp [g]; rw [(iteratedDeriv_eqOn_Ioo_and_abs_le hV 4).1 hx]
  have hα_ne : ∀ z ∈ stripDomain R₀, α_ext z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hα_lb_c z hz))
  have hα_pos_real : ∀ x ∈ s, 0 < α x := fun x hx ↦ lt_of_lt_of_le hαmin (hα_lb_real x hx)
  obtain ⟨W, P, hW, hP, hW_deriv, hP_deriv, hWP_eq⟩ :=
    exists_complex_sturmLiouville_ext hR₀ hα.contDiffOn hβ.contDiffOn hg_cd hw hα_pos_real hode_g
      hα_ext hβ_ext hg_ext_diff hα_ne hα_eq hβ_eq hg_eq
  have hP_deriv' : ∀ z ∈ stripDomain R₀,
      HasDerivAt P (β_ext z * W z + iteratedDeriv 4 V_ext z) z := fun z hz ↦ by
    simpa [g_ext, sub_neg_eq_add] using hP_deriv z hz
  exact ⟨W, hW, fun x hx ↦ (hWP_eq x hx).1, hbound V w V_ext W P m M_V hMV hV hw hode hV_ext
    hV_eq hV_bound hW hP hW_deriv hP_deriv' (fun x hx ↦ (hWP_eq x hx).1)
    (fun x hx ↦ (hWP_eq x hx).2)⟩


end

end Papers.arxiv_2311_06849
