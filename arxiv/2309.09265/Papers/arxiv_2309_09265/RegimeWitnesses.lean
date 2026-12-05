module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván León, Riccardo Muolo, Shigefumi Hata,
   Hiroya Nakao, "Higher-order interactions induce anomalous transitions to synchrony",
   arXiv:2309.09265 (v2), https://arxiv.org/abs/2309.09265, DOI:
   https://doi.org/10.1063/5.0176748. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09265.TwoClusterAndSlowSwitching
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Dynamical-Regime Witnesses and Phase-Diagram Verification

Formalization of concrete parameter-regime witnesses from Sections III–IV, Appendices B and D,
and Figs. 1, 2, B1, and B2 of León, Muolo, Hata, and Nakao (`arXiv:2309.09265v2`), together
with the counterexample refuting the blanket cross-fraction exclusion claim in Section IV and
Appendix D, all proved under standard Lean axioms.

## Main declarations

- `tristability_witness_K_045_beta_0`: at $K = 0.45$, $\beta = 0$, $\alpha = -5\pi/6 \in
  (-2.67, -2.35)$ (Section III and Fig. 1(b)), full synchronization, incoherence, and a two-cluster
  state ($p = 1/200$, $\Delta \in (7\pi/6, 5\pi/4)$) are simultaneously linearly stable.
- `bistability_sync_incoh_K_045_beta_0`: at $K = 0.45$, $\beta = 0$, $\alpha = -2\pi/3$
  (Section III and Fig. 1(b)), full synchronization and incoherence are both linearly stable.
- `tristability_witness_K_12_beta_0`, `bistability_sync_twoCluster_K_12_beta_0`: at $K = 1.2$,
  $\beta = 0$ (Appendix B, Fig. B1, and Section III), tristability at $\alpha = -3\pi/4$
  ($p = 1/10$, $\Delta \in (7\pi/6, 5\pi/4)$) and bistability of full synchronization with the
  $\Delta = \pi$ two-cluster state at $\alpha = 0$ (incoherence unstable).
- `slowSwitching_witness_K_neg045_alpha_neg15_beta_0`: at $K = -0.45$, $\alpha = -1.5$,
  $\beta = 0$ (Appendix B, Fig. B2, and Fig. 1(c)), slow switching satisfies all Appendix D
  conditions with $p = 1/2$.
- `monostable_twoCluster_witness_K_neg1_beta_0`: at $K = -1$, $\alpha = 0$, $\beta = 0$ (Fig. 2(a)),
  both full synchronization and incoherence are linearly unstable while $(p, \Delta) = (1/2, \pi/2)$
  is a linearly stable two-cluster state.
- `bistability_sync_twoCluster_negK_beta_1`: at $K = -0.6$, $\alpha = 0$, $\beta = 1$ (Section IV
  and Fig. 2(b)), full synchronization and an asymmetric two-cluster state ($p = 1/20$,
  $\Delta \in (\pi/2 - 3/16, \pi/2)$) are simultaneously linearly stable while incoherence is
  unstable, demonstrating the negative-$K$ bistability region absent at $\beta = 0$.
- `erratum_appendixD_slowSwitching_twoCluster_coexistence`: counterexample at
  $(K, \alpha, \beta) = (-1/2, -\pi/6, 0)$ where `IsStableSlowSwitching` holds at $p = 1/2$
  while `IsLinearlyStableTwoCluster` simultaneously holds at $p = 1/4$ with $\Delta \in
  (\pi/4, \pi/3)$.
-/

public section

namespace Papers.arxiv_2309_09265

/-! ### Trigonometric Value and Interval Helpers -/

private lemma cos_neg_five_pi_div_six : Real.cos (-(5 * Real.pi / 6)) = -(Real.sqrt 3 / 2) := by
  rw [Real.cos_neg, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_six]

private lemma sin_neg_five_pi_div_six : Real.sin (-(5 * Real.pi / 6)) = -(1 / 2 : ℝ) := by
  rw [Real.sin_neg, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_six]

private lemma cos_seven_pi_div_six : Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_six]

private lemma sin_seven_pi_div_six : Real.sin (7 * Real.pi / 6) = -(1 / 2 : ℝ) := by
  rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_six]

private lemma cos_seven_pi_div_three : Real.cos (2 * (7 * Real.pi / 6)) = 1 / 2 := by
  rw [show 2 * (7 * Real.pi / 6) = Real.pi / 3 + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_pi_div_three]

private lemma sin_seven_pi_div_three : Real.sin (2 * (7 * Real.pi / 6)) = Real.sqrt 3 / 2 := by
  rw [show 2 * (7 * Real.pi / 6) = Real.pi / 3 + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_three]

private lemma cos_five_pi_div_four : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_four]

private lemma sin_five_pi_div_four : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
  rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_four]

private lemma cos_five_pi_div_two : Real.cos (2 * (5 * Real.pi / 4)) = 0 := by
  rw [show 2 * (5 * Real.pi / 4) = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_pi_div_two]

private lemma sin_five_pi_div_two : Real.sin (2 * (5 * Real.pi / 4)) = 1 := by
  rw [show 2 * (5 * Real.pi / 4) = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_two]

private lemma cos_neg_three_pi_div_four : Real.cos (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
  rw [Real.cos_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]

private lemma sin_neg_three_pi_div_four : Real.sin (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
  rw [Real.sin_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_four]

private lemma cos_neg_two_pi_div_three : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
  rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sqrt3_gt_1732 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt3_lt_1733 : Real.sqrt 3 < (1733 / 1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma sqrt2_gt_1414 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt2_lt_1415 : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma continuous_clusterDiffRHS (K α β p : ℝ) :
    Continuous (fun Δ ↦ clusterDiffRHS K α β p Δ) := by
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def]
  fun_prop

private lemma exists_root_Ioo_of_signs {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (f b) (f a) := ⟨hb, ha⟩
  have hivt := intermediate_value_Ioo' hab hf.continuousOn hmem
  exact hivt

private lemma expand_clusterDiffRHS_zero_beta (K α p Δ : ℝ) :
    clusterDiffRHS K α 0 p Δ =
      (2 * p - 1) * Real.sin α - Real.sin Δ * Real.cos α -
        (2 * p - 1) * Real.cos Δ * Real.sin α -
        4 * p * (1 - p) * K * Real.sin Δ -
        ((1 - p) ^ 2 + p ^ 2) * K * Real.sin (2 * Δ) := by
  have hs1 : Real.sin (-Δ + α) = -Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α := by
    rw [show (-Δ + α : ℝ) = α - Δ by ring, Real.sin_sub]; ring
  have hs2 : Real.sin (Δ + α) = Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α :=
    Real.sin_add Δ α
  have hsneg2 : Real.sin (-2 * Δ) = -Real.sin (2 * Δ) := by
    rw [show (-2 * Δ : ℝ) = -(2 * Δ) by ring, Real.sin_neg]
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add, add_zero,
    Real.sin_zero, Real.sin_neg, hs1, hs2, hsneg2]
  ring

private lemma expand_clusterLocking_zero_beta (K α p Δ : ℝ) :
    clusterLockingEigenvalue K α 0 p Δ =
      -Real.cos Δ * Real.cos α - (1 - 2 * p) * Real.sin Δ * Real.sin α -
        4 * p * (1 - p) * K * Real.cos Δ -
        2 * ((1 - p) ^ 2 + p ^ 2) * K * Real.cos (2 * Δ) := by
  have hc1 : Real.cos (-Δ + α) = Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α := by
    rw [show (-Δ + α : ℝ) = α - Δ by ring, Real.cos_sub]; ring
  have hc2 : Real.cos (Δ + α) = Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α :=
    Real.cos_add Δ α
  have hcneg2 : Real.cos (-2 * Δ) = Real.cos (2 * Δ) := by
    rw [show (-2 * Δ : ℝ) = -(2 * Δ) by ring, Real.cos_neg]
  simp only [clusterLockingEigenvalue_def, add_zero, Real.cos_neg, hc1, hc2, hcneg2]
  ring

private lemma expand_clusterA_zero_beta (K α p Δ : ℝ) :
    clusterADisintegrationEigenvalue K α 0 p Δ =
      -p * Real.cos α - (1 - p) * (Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α) -
        2 * p ^ 2 * K - 4 * p * (1 - p) * K * Real.cos Δ -
        2 * (1 - p) ^ 2 * K * Real.cos (2 * Δ) := by
  have hc1 : Real.cos (-Δ + α) = Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α := by
    rw [show (-Δ + α : ℝ) = α - Δ by ring, Real.cos_sub]; ring
  have hcneg2 : Real.cos (-2 * Δ) = Real.cos (2 * Δ) := by
    rw [show (-2 * Δ : ℝ) = -(2 * Δ) by ring, Real.cos_neg]
  simp only [clusterADisintegrationEigenvalue_def, add_zero, Real.cos_zero, Real.cos_neg,
    hc1, hcneg2]
  ring

private lemma expand_clusterB_zero_beta (K α p Δ : ℝ) :
    clusterBDisintegrationEigenvalue K α 0 p Δ =
      -(1 - p) * Real.cos α - p * (Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α) -
        2 * (1 - p) ^ 2 * K - 4 * p * (1 - p) * K * Real.cos Δ -
        2 * p ^ 2 * K * Real.cos (2 * Δ) := by
  have hc2 : Real.cos (Δ + α) = Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α :=
    Real.cos_add Δ α
  simp only [clusterBDisintegrationEigenvalue_def, add_zero, Real.cos_zero, hc2]
  ring

/-! ### Phase-Diagram Multistability and Monostability Witnesses (Sections III–IV, App. B) -/

/-- Tristability at $K = 0.45$, $\beta = 0$, $\alpha = -5\pi/6 \in (-2.67, -2.35)$ (Section III
and Fig. 1(b)): full synchronization, incoherence, and a two-cluster state ($p = 1/200$,
$\Delta \in (7\pi/6, 5\pi/4)$) are all simultaneously linearly stable. -/
theorem tristability_witness_K_045_beta_0 :
    let K : ℝ := 9 / 20
    let α : ℝ := -(5 * Real.pi / 6)
    (-2.67 : ℝ) < α ∧ α < -2.35 ∧
      IsLinearlyStableFullSync K α 0 ∧
      IsLinearlyStableIncoherent α ∧
      ∃ Δ ∈ Set.Ioo (7 * Real.pi / 6) (5 * Real.pi / 4),
        IsLinearlyStableTwoCluster K α 0 (1 / 200) Δ := by
  intro K α
  have hpi_low : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_high : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hα_range : (-2.67 : ℝ) < α ∧ α < -2.35 := by
    dsimp only [α]
    constructor <;> linarith
  have hcosα := cos_neg_five_pi_div_six
  have hsinα := sin_neg_five_pi_div_six
  have hsync : IsLinearlyStableFullSync K α 0 := by
    simp only [isLinearlyStableFullSync_def, Real.cos_zero, mul_one]
    rw [hcosα]
    have hlt := sqrt3_lt_1733
    dsimp only [K]
    linarith
  have hincoh : IsLinearlyStableIncoherent α := by
    simp only [isLinearlyStableIncoherent_def]
    rw [hcosα]
    have hgt := sqrt3_gt_1732
    linarith
  have hleft : 0 < clusterDiffRHS K α 0 (1 / 200) (7 * Real.pi / 6) := by
    rw [expand_clusterDiffRHS_zero_beta, hcosα, hsinα, cos_seven_pi_div_six, sin_seven_pi_div_six,
      sin_seven_pi_div_three]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp only [K]
    nlinarith
  have hright : clusterDiffRHS K α 0 (1 / 200) (5 * Real.pi / 4) < 0 := by
    rw [expand_clusterDiffRHS_zero_beta, hcosα, hsinα, cos_five_pi_div_four, sin_five_pi_div_four,
      sin_five_pi_div_two]
    have h3l := sqrt3_gt_1732
    have h3u := sqrt3_lt_1733
    have h2l := sqrt2_gt_1414
    have h2u := sqrt2_lt_1415
    have hprod_low : 1.732 * 1.414 < Real.sqrt 3 * Real.sqrt 2 := by nlinarith
    have hprod_high : Real.sqrt 3 * Real.sqrt 2 < 1.733 * 1.415 := by nlinarith
    dsimp only [K]
    linarith
  obtain ⟨Δ, ⟨hΔ1, hΔ2⟩, hΔ0⟩ := exists_root_Ioo_of_signs
    (by linarith [Real.pi_pos]) (continuous_clusterDiffRHS K α 0 (1 / 200)) hleft hright
  have hcosΔ_ub : Real.cos Δ ≤ -(Real.sqrt 2 / 2) := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : Δ - Real.pi ≤ 5 * Real.pi / 4 - Real.pi)
    rw [Real.cos_sub_pi, Real.cos_sub_pi, cos_five_pi_div_four] at hm
    linarith
  have hcosΔ_lb : -(Real.sqrt 3 / 2) ≤ Real.cos Δ := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : 7 * Real.pi / 6 - Real.pi ≤ Δ - Real.pi)
    rw [Real.cos_sub_pi, Real.cos_sub_pi, cos_seven_pi_div_six] at hm
    linarith
  have hsinΔ_ub : Real.sin Δ ≤ -(1 / 2 : ℝ) := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : 7 * Real.pi / 6 - Real.pi ≤ Δ - Real.pi)
    rw [Real.sin_sub_pi, Real.sin_sub_pi, sin_seven_pi_div_six] at hm
    linarith
  have hsinΔ_lb : -(Real.sqrt 2 / 2) ≤ Real.sin Δ := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : Δ - Real.pi ≤ 5 * Real.pi / 4 - Real.pi)
    rw [Real.sin_sub_pi, Real.sin_sub_pi, sin_five_pi_div_four] at hm
    linarith
  have hcos2Δ_lb : 0 ≤ Real.cos (2 * Δ) := by
    have hcos2_anti : Real.cos (2 * (5 * Real.pi / 4)) ≤ Real.cos (2 * Δ) := by
      have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        (by linarith : 2 * Δ - 2 * Real.pi ≤ 2 * (5 * Real.pi / 4) - 2 * Real.pi)
      simpa [Real.cos_sub_two_pi] using hm
    rwa [cos_five_pi_div_two] at hcos2_anti
  have h3l := sqrt3_gt_1732
  have h3u := sqrt3_lt_1733
  have h2l := sqrt2_gt_1414
  have h2u := sqrt2_lt_1415
  have hprod_32_l : 1.732 * 1.414 < Real.sqrt 3 * Real.sqrt 2 := by nlinarith
  have hprod_32_u : Real.sqrt 3 * Real.sqrt 2 < 1.733 * 1.415 := by nlinarith
  have hcos_prod_u : Real.cos Δ * (Real.sqrt 3 / 2) ≤ -(Real.sqrt 2 / 2) * (Real.sqrt 3 / 2) :=
    mul_le_mul_of_nonneg_right hcosΔ_ub (by positivity)
  have hcos_prod_l : -(Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) ≤ Real.cos Δ * (Real.sqrt 3 / 2) :=
    mul_le_mul_of_nonneg_right hcosΔ_lb (by positivity)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : clusterLockingEigenvalue K α 0 (1 / 200) Δ < 0 := by
    rw [expand_clusterLocking_zero_beta, hcosα, hsinα]
    dsimp only [K]
    linarith
  have hA : clusterADisintegrationEigenvalue K α 0 (1 / 200) Δ < 0 := by
    rw [expand_clusterA_zero_beta, hcosα, hsinα]
    dsimp only [K]
    linarith
  have hB : clusterBDisintegrationEigenvalue K α 0 (1 / 200) Δ < 0 := by
    rw [expand_clusterB_zero_beta, hcosα, hsinα]
    dsimp only [K]
    linarith
  refine ⟨hα_range.1, hα_range.2, hsync, hincoh, Δ, ⟨hΔ1, hΔ2⟩,
    ⟨⟨by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos], hΔ0⟩,
      hL, hA, hB⟩⟩

/-- Bistability between full synchronization and incoherence at $K = 0.45$, $\beta = 0$,
$\alpha = -2\pi/3$ (Section III and Fig. 1(b)). -/
theorem bistability_sync_incoh_K_045_beta_0 :
    IsLinearlyStableFullSync (9 / 20) (-(2 * Real.pi / 3)) 0 ∧
      IsLinearlyStableIncoherent (-(2 * Real.pi / 3)) := by
  simp only [isLinearlyStableFullSync_def, isLinearlyStableIncoherent_def, Real.cos_zero,
    cos_neg_two_pi_div_three]
  norm_num

/-- Tristability at $K = 1.2$, $\beta = 0$, $\alpha = -3\pi/4$ (Appendix B, Fig. B1, and
Section III): full synchronization, incoherence, and a two-cluster state ($p = 1/10$,
$\Delta \in (7\pi/6, 5\pi/4)$) are simultaneously linearly stable. -/
theorem tristability_witness_K_12_beta_0 :
    let K : ℝ := 6 / 5
    let α : ℝ := -(3 * Real.pi / 4)
    IsLinearlyStableFullSync K α 0 ∧
      IsLinearlyStableIncoherent α ∧
      ∃ Δ ∈ Set.Ioo (7 * Real.pi / 6) (5 * Real.pi / 4),
        IsLinearlyStableTwoCluster K α 0 (1 / 10) Δ := by
  intro K α
  have hcosα := cos_neg_three_pi_div_four
  have hsinα := sin_neg_three_pi_div_four
  have h2l := sqrt2_gt_1414
  have h2u := sqrt2_lt_1415
  have h3l := sqrt3_gt_1732
  have h3u := sqrt3_lt_1733
  have hsync : IsLinearlyStableFullSync K α 0 := by
    simp only [isLinearlyStableFullSync_def, Real.cos_zero, mul_one]
    rw [hcosα]
    dsimp only [K]; linarith
  have hincoh : IsLinearlyStableIncoherent α := by
    simp only [isLinearlyStableIncoherent_def]
    rw [hcosα]
    linarith
  have hleft : 0 < clusterDiffRHS K α 0 (1 / 10) (7 * Real.pi / 6) := by
    rw [expand_clusterDiffRHS_zero_beta, hcosα, hsinα, cos_seven_pi_div_six, sin_seven_pi_div_six,
      sin_seven_pi_div_three]
    have hprod_l : 1.732 * 1.414 < Real.sqrt 3 * Real.sqrt 2 := by nlinarith
    have hprod_u : Real.sqrt 3 * Real.sqrt 2 < 1.733 * 1.415 := by nlinarith
    dsimp only [K]; linarith
  have hright : clusterDiffRHS K α 0 (1 / 10) (5 * Real.pi / 4) < 0 := by
    rw [expand_clusterDiffRHS_zero_beta, hcosα, hsinα, cos_five_pi_div_four, sin_five_pi_div_four,
      sin_five_pi_div_two]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [K]; nlinarith
  obtain ⟨Δ, ⟨hΔ1, hΔ2⟩, hΔ0⟩ := exists_root_Ioo_of_signs
    (by linarith [Real.pi_pos]) (continuous_clusterDiffRHS K α 0 (1 / 10)) hleft hright
  have hcosΔ_ub : Real.cos Δ ≤ -(Real.sqrt 2 / 2) := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : Δ - Real.pi ≤ 5 * Real.pi / 4 - Real.pi)
    rw [Real.cos_sub_pi, Real.cos_sub_pi, cos_five_pi_div_four] at hm
    linarith
  have hcosΔ_lb : -(Real.sqrt 3 / 2) ≤ Real.cos Δ := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : 7 * Real.pi / 6 - Real.pi ≤ Δ - Real.pi)
    rw [Real.cos_sub_pi, Real.cos_sub_pi, cos_seven_pi_div_six] at hm
    linarith
  have hsinΔ_ub : Real.sin Δ ≤ -(1 / 2 : ℝ) := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : 7 * Real.pi / 6 - Real.pi ≤ Δ - Real.pi)
    rw [Real.sin_sub_pi, Real.sin_sub_pi, sin_seven_pi_div_six] at hm
    linarith
  have hsinΔ_lb : -(Real.sqrt 2 / 2) ≤ Real.sin Δ := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith : Δ - Real.pi ≤ 5 * Real.pi / 4 - Real.pi)
    rw [Real.sin_sub_pi, Real.sin_sub_pi, sin_five_pi_div_four] at hm
    linarith
  have hcos2Δ_lb : 0 ≤ Real.cos (2 * Δ) := by
    have hcos2_anti : Real.cos (2 * (5 * Real.pi / 4)) ≤ Real.cos (2 * Δ) := by
      have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        (by linarith : 2 * Δ - 2 * Real.pi ≤ 2 * (5 * Real.pi / 4) - 2 * Real.pi)
      simpa [Real.cos_sub_two_pi] using hm
    rwa [cos_five_pi_div_two] at hcos2_anti
  have hprod_32_l : 1.732 * 1.414 < Real.sqrt 3 * Real.sqrt 2 := by nlinarith
  have hprod_32_u : Real.sqrt 3 * Real.sqrt 2 < 1.733 * 1.415 := by nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_prod_u : Real.cos Δ * (Real.sqrt 2 / 2) ≤ -(Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) :=
    mul_le_mul_of_nonneg_right hcosΔ_ub (by positivity)
  have hcos_prod_l : -(Real.sqrt 3 / 2) * (Real.sqrt 2 / 2) ≤ Real.cos Δ * (Real.sqrt 2 / 2) :=
    mul_le_mul_of_nonneg_right hcosΔ_lb (by positivity)
  have hsin_prod_u : Real.sin Δ * (Real.sqrt 2 / 2) ≤ -(1 / 2 : ℝ) * (Real.sqrt 2 / 2) :=
    mul_le_mul_of_nonneg_right hsinΔ_ub (by positivity)
  have hsin_prod_l : -(Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ≤ Real.sin Δ * (Real.sqrt 2 / 2) :=
    mul_le_mul_of_nonneg_right hsinΔ_lb (by positivity)
  have hL : clusterLockingEigenvalue K α 0 (1 / 10) Δ < 0 := by
    rw [expand_clusterLocking_zero_beta, hcosα, hsinα]
    dsimp only [K]; linarith
  have hA : clusterADisintegrationEigenvalue K α 0 (1 / 10) Δ < 0 := by
    rw [expand_clusterA_zero_beta, hcosα, hsinα]
    dsimp only [K]; linarith
  have hB : clusterBDisintegrationEigenvalue K α 0 (1 / 10) Δ < 0 := by
    rw [expand_clusterB_zero_beta, hcosα, hsinα]
    dsimp only [K]; linarith
  refine ⟨hsync, hincoh, Δ, ⟨hΔ1, hΔ2⟩,
    ⟨⟨by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos], hΔ0⟩,
      hL, hA, hB⟩⟩

/-- Bistability between full synchronization and the symmetric $\Delta = \pi$ two-cluster state
(while incoherence is unstable) at $K = 1.2$, $\alpha = 0$, $\beta = 0$ (Appendix B, Fig. B1,
and Fig. 2(a)). -/
theorem bistability_sync_twoCluster_K_12_beta_0 :
    IsLinearlyStableFullSync (6 / 5) 0 0 ∧
      ¬ IsLinearlyStableIncoherent 0 ∧
      IsLinearlyStableTwoCluster (6 / 5) 0 0 (1 / 10) Real.pi := by
  refine ⟨?_, ?_, ?_⟩
  · simp [isLinearlyStableFullSync_def]; norm_num
  · simp [isLinearlyStableIncoherent_def]
  · rw [isLinearlyStableTwoCluster_pi_iff (6 / 5) (1 / 10) (by norm_num) (by norm_num)]
    norm_num

private lemma clusterDiffRHS_half_zero_beta_loc (K α Δ : ℝ) :
    clusterDiffRHS K α 0 (1 / 2) Δ = -Real.sin Δ * (Real.cos α + K * (1 + Real.cos Δ)) := by
  rw [expand_clusterDiffRHS_zero_beta]
  have h2s : Real.sin (2 * Δ) = 2 * Real.sin Δ * Real.cos Δ := Real.sin_two_mul Δ
  rw [h2s]
  ring

private lemma clusterLockingEigenvalue_half_zero_beta_loc (K α Δ : ℝ) :
    clusterLockingEigenvalue K α 0 (1 / 2) Δ =
      -Real.cos Δ * Real.cos α - K * Real.cos Δ - K * (2 * Real.cos Δ ^ 2 - 1) := by
  rw [expand_clusterLocking_zero_beta, Real.cos_two_mul]
  ring

private lemma clusterADisintegration_half_zero_beta_loc (K α Δ : ℝ) :
    clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ =
      -(1 / 2) * Real.cos α - (1 / 2) * (Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α) -
        (1 / 2) * K - K * Real.cos Δ - (1 / 2) * K * (2 * Real.cos Δ ^ 2 - 1) := by
  rw [expand_clusterA_zero_beta, Real.cos_two_mul]
  ring

private lemma clusterBDisintegration_half_zero_beta_loc (K α Δ : ℝ) :
    clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ =
      -(1 / 2) * Real.cos α - (1 / 2) * (Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α) -
        (1 / 2) * K - K * Real.cos Δ - (1 / 2) * K * (2 * Real.cos Δ ^ 2 - 1) := by
  rw [expand_clusterB_zero_beta, Real.cos_two_mul]
  ring

/-- Slow switching at the exact Fig. B2 / Section III parameter $(K, \alpha, \beta) =
(-0.45, -1.5, 0)$ satisfies all Kori–Kuramoto heteroclinic cycle conditions in Appendix D
with $p = 1/2$. -/
theorem slowSwitching_witness_K_neg045_alpha_neg15_beta_0 :
    IsStableSlowSwitching (-(9 / 20 : ℝ)) (-(3 / 2 : ℝ)) 0 := by
  let K : ℝ := -(9 / 20 : ℝ)
  let α : ℝ := -(3 / 2 : ℝ)
  have hpi_l : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_u : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  set δ : ℝ := Real.pi / 2 - 3 / 2
  have hδ_l : (0.0707 : ℝ) < δ := by dsimp only [δ]; linarith
  have hδ_u : δ < (0.0709 : ℝ) := by dsimp only [δ]; linarith
  have hcosα_eq : Real.cos α = Real.sin δ := by
    dsimp only [α, δ]
    rw [Real.cos_neg, Real.sin_pi_div_two_sub]
  have hcosα_l : (0.0706 : ℝ) < Real.cos α := by
    rw [hcosα_eq]
    have hb := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.0707)
    have hmono : Real.sin (0.0707 : ℝ) ≤ Real.sin δ :=
      StrictMonoOn.monotoneOn Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδ_l.le
    linarith
  have hcosα_u : Real.cos α < (0.0709 : ℝ) := by
    rw [hcosα_eq]
    have hlt := Real.sin_lt (by linarith : 0 < δ)
    linarith
  have hsinα_u : Real.sin α < -(1 / 2 : ℝ) := by
    dsimp only [α]
    rw [Real.sin_neg]
    have hsin_gt : Real.sin (Real.pi / 3) < Real.sin (3 / 2 : ℝ) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.sin_pi_div_three] at hsin_gt
    have h3l := sqrt3_gt_1732
    linarith
  let c : ℝ := -1 + Real.cos α / (9 / 20 : ℝ)
  have hc_l : -(0.844 : ℝ) < c := by dsimp only [c]; linarith
  have hc_u : c < -(0.842 : ℝ) := by dsimp only [c]; linarith
  have hroot : Real.cos α + K * (1 + c) = 0 := by
    dsimp only [K, c]; ring
  let Δ₁ : ℝ := Real.arccos c
  let Δ₂ : ℝ := Real.pi
  let Δ₃ : ℝ := 2 * Real.pi - Δ₁
  have hc_ge : -1 ≤ c := by linarith
  have hc_le : c ≤ 1 := by linarith
  have hcosΔ₁ : Real.cos Δ₁ = c := Real.cos_arccos hc_ge hc_le
  have hΔ₁_pos : 0 < Δ₁ := by
    dsimp only [Δ₁]
    exact Real.arccos_pos.mpr (by linarith)
  have hΔ₁_lt_pi : Δ₁ < Real.pi := by
    dsimp only [Δ₁]
    exact Real.arccos_lt_pi.mpr (by linarith)
  have hsinΔ₁_pos : 0 < Real.sin Δ₁ := Real.sin_pos_of_pos_of_lt_pi hΔ₁_pos hΔ₁_lt_pi
  have hsinΔ₁_sq : Real.sin Δ₁ ^ 2 = 1 - c ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq Δ₁]
  have hsinΔ₁_gt : (1 / 2 : ℝ) < Real.sin Δ₁ := by
    have hsq : (1 / 2 : ℝ) ^ 2 < Real.sin Δ₁ ^ 2 := by rw [hsinΔ₁_sq]; nlinarith
    nlinarith
  have hcosΔ₃ : Real.cos Δ₃ = c := by
    dsimp only [Δ₃]; rw [Real.cos_two_pi_sub, hcosΔ₁]
  have hsinΔ₃ : Real.sin Δ₃ = -Real.sin Δ₁ := by
    dsimp only [Δ₃]; exact Real.sin_two_pi_sub Δ₁
  have hL1 : clusterLockingEigenvalue K α 0 (1 / 2) Δ₁ < 0 := by
    rw [clusterLockingEigenvalue_half_zero_beta_loc, hcosΔ₁]
    dsimp only [K]
    nlinarith
  have hL2 : 0 < clusterLockingEigenvalue K α 0 (1 / 2) Δ₂ := by
    rw [clusterLockingEigenvalue_half_zero_beta_loc]
    dsimp only [Δ₂, K]
    rw [Real.cos_pi]
    linarith
  have hL3 : clusterLockingEigenvalue K α 0 (1 / 2) Δ₃ < 0 := by
    rw [clusterLockingEigenvalue_half_zero_beta_loc, hcosΔ₃]
    dsimp only [K]
    nlinarith
  have hAB_sum : clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₁ +
      clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₁ =
      clusterLockingEigenvalue K α 0 (1 / 2) Δ₁ := by
    rw [clusterADisintegration_half_zero_beta_loc, clusterBDisintegration_half_zero_beta_loc,
      clusterLockingEigenvalue_half_zero_beta_loc, hcosΔ₁]
    linear_combination -hroot
  have hA1 : 0 < clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₁ := by
    rw [clusterADisintegration_half_zero_beta_loc, hcosΔ₁]
    dsimp only [K]
    nlinarith
  have hB1 : clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₁ < 0 := by
    linarith
  have hA3 : clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₃ < 0 := by
    have h_eq : clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₃ =
        clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₁ := by
      rw [clusterADisintegration_half_zero_beta_loc, clusterBDisintegration_half_zero_beta_loc,
        hcosΔ₃, hsinΔ₃, hcosΔ₁]
      ring
    linarith
  have hB3 : 0 < clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₃ := by
    have h_eq : clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₃ =
        clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₁ := by
      rw [clusterBDisintegration_half_zero_beta_loc, clusterADisintegration_half_zero_beta_loc,
        hcosΔ₃, hsinΔ₃, hcosΔ₁]
      ring
    linarith
  refine ⟨1 / 2, Δ₁, Δ₂, Δ₃, ?_, ?_, ?_, hΔ₁_lt_pi, ?_, ?_, hL2, hL1, hL3, hA1, hB1, hA3, hB3⟩
  · refine ⟨by norm_num, by norm_num, hΔ₁_pos, by linarith, ?_⟩
    rw [clusterDiffRHS_half_zero_beta_loc, hcosΔ₁, hroot, mul_zero]
  · refine ⟨by norm_num, by norm_num, Real.pi_pos, by dsimp only [Δ₂]; linarith [Real.pi_pos], ?_⟩
    rw [clusterDiffRHS_half_zero_beta_loc]
    simp [Δ₂]
  · refine ⟨by norm_num, by norm_num, by dsimp only [Δ₃]; linarith,
      by dsimp only [Δ₃]; linarith, ?_⟩
    rw [clusterDiffRHS_half_zero_beta_loc, hcosΔ₃, hroot, mul_zero]
  · dsimp only [Δ₂, Δ₃]; linarith
  · simp only [isLinearlyStableFullSync_def, Real.cos_zero, mul_one, not_lt]
    linarith

/-- Pure (monostable) two-cluster regime at $K = -1$, $\alpha = 0$, $\beta = 0$ (Fig. 2(a)):
both full synchronization and incoherence are linearly unstable, while $(p, \Delta) =
(1/2, \pi/2)$ is a linearly stable two-cluster state. -/
theorem monostable_twoCluster_witness_K_neg1_beta_0 :
    ¬ IsLinearlyStableFullSync (-1) 0 0 ∧
      ¬ IsLinearlyStableIncoherent 0 ∧
      IsLinearlyStableTwoCluster (-1) 0 0 (1 / 2) (Real.pi / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [isLinearlyStableFullSync_def]
  · simp [isLinearlyStableIncoherent_def]
  · refine ⟨⟨by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩,
      ?_, ?_, ?_⟩
    · rw [clusterDiffRHS_half_zero_beta_loc]
      simp [Real.cos_pi_div_two]
    · rw [clusterLockingEigenvalue_half_zero_beta_loc, Real.cos_pi_div_two]
      norm_num
    · rw [clusterADisintegration_half_zero_beta_loc, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · rw [clusterBDisintegration_half_zero_beta_loc, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num

/-- Negative-$K$ bistability between full synchronization and a two-cluster state at $\beta = 1$
($K = -0.6$, $\alpha = 0$; Section IV and Fig. 2(b)), demonstrating a wide negative-$K$
coexistence region that is absent for $\beta = 0$ when $\alpha = 0$. -/
theorem bistability_sync_twoCluster_negK_beta_1 :
    IsLinearlyStableFullSync (-(3 / 5 : ℝ)) 0 1 ∧
      ¬ IsLinearlyStableIncoherent 0 ∧
      ∃ Δ ∈ Set.Ioo (Real.pi / 2 - 3 / 16) (Real.pi / 2),
        IsLinearlyStableTwoCluster (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ := by
  have hpi_l : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_u : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hcos1_l : (1 / 2 : ℝ) < Real.cos 1 := by
    have hlt := Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith : (1 : ℝ) < Real.pi / 3)
    rwa [Real.cos_pi_div_three] at hlt
  have hcos1_u : Real.cos 1 ≤ 53 / 96 := by
    have hb := Real.cos_bound (by norm_num : |(1 : ℝ)| ≤ 1)
    have h1 : Real.cos 1 - (1 - 1 ^ 2 / 2) ≤ |(1 : ℝ)| ^ 4 * (5 / 96) := (abs_le.mp hb).2
    rw [abs_one] at h1
    linarith
  have hsin1_l : (823 / 1000 : ℝ) < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube zero_lt_one
    linarith
  have hsin1_u : Real.sin 1 < (844 / 1000 : ℝ) := by
    have hab := Real.sin_bound (by norm_num : |(1 : ℝ)| ≤ 1)
    have h1 := (abs_le.mp hab).2
    rw [abs_one] at h1
    linarith
  have hsync : IsLinearlyStableFullSync (-(3 / 5 : ℝ)) 0 1 := by
    simp only [isLinearlyStableFullSync_def, Real.cos_zero]
    linarith
  have hincoh : ¬ IsLinearlyStableIncoherent 0 := by
    simp [isLinearlyStableIncoherent_def]
  let ε : ℝ := 3 / 16
  let Δ₀ : ℝ := Real.pi / 2 - ε
  let Δ₁ : ℝ := Real.pi / 2
  have hsinΔ₀_l : (1 - ε ^ 2 / 2 - ε ^ 4 * (5 / 96) : ℝ) ≤ Real.sin Δ₀ := by
    have hsin_eq : Real.sin Δ₀ = Real.cos ε := by
      dsimp only [Δ₀]; rw [Real.sin_pi_div_two_sub]
    rw [hsin_eq]
    have hab := Real.cos_bound (by dsimp only [ε]; norm_num : |ε| ≤ 1)
    have h1 := (abs_le.mp hab).1
    have habs : |ε| = ε := abs_of_pos (by dsimp only [ε]; norm_num)
    rw [habs] at h1
    dsimp only [ε] at h1 ⊢
    linarith
  have hsinΔ₀_u : Real.sin Δ₀ ≤ 1 - ε ^ 2 / 2 + ε ^ 4 * (5 / 96) := by
    have hsin_eq : Real.sin Δ₀ = Real.cos ε := by
      dsimp only [Δ₀]; rw [Real.sin_pi_div_two_sub]
    rw [hsin_eq]
    have hab := Real.cos_bound (by dsimp only [ε]; norm_num : |ε| ≤ 1)
    have h1 := (abs_le.mp hab).2
    have habs : |ε| = ε := abs_of_pos (by dsimp only [ε]; norm_num)
    rw [habs] at h1
    dsimp only [ε] at h1 ⊢
    linarith
  have hcosΔ₀_u : Real.cos Δ₀ ≤ ε := by
    have hcos_eq : Real.cos Δ₀ = Real.sin ε := by
      dsimp only [Δ₀]; rw [Real.cos_pi_div_two_sub]
    rw [hcos_eq]
    exact (Real.sin_lt (by dsimp only [ε]; positivity)).le
  have hcosΔ₀_l : (0 : ℝ) ≤ Real.cos Δ₀ := by
    have hcos_eq : Real.cos Δ₀ = Real.sin ε := by
      dsimp only [Δ₀]; rw [Real.cos_pi_div_two_sub]
    rw [hcos_eq]
    exact (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [ε]; norm_num)
      (by dsimp only [ε]; linarith [Real.pi_pos])).le
  have hcos2Δ₀_u : Real.cos (2 * Δ₀) ≤ -(1 - (2 * ε) ^ 2 / 2 - (2 * ε) ^ 4 * (5 / 96)) := by
    have h2eq : Real.cos (2 * Δ₀) = -Real.cos (2 * ε) := by
      have harg : 2 * Δ₀ = Real.pi - 2 * ε := by dsimp only [Δ₀]; ring
      rw [harg, Real.cos_pi_sub]
    rw [h2eq]
    have hab := Real.cos_bound (by dsimp only [ε]; norm_num : |2 * ε| ≤ 1)
    have h1 := (abs_le.mp hab).1
    have habs : |2 * ε| = 2 * ε := abs_of_pos (by dsimp only [ε]; norm_num)
    rw [habs] at h1
    dsimp only [ε] at h1 ⊢
    linarith
  have hsin2Δ₀_l : (2 * ε - (2 * ε) ^ 3 / 6 - (2 * ε) ^ 5 / 100 : ℝ) ≤ Real.sin (2 * Δ₀) := by
    have h2eq : Real.sin (2 * Δ₀) = Real.sin (2 * ε) := by
      have harg : 2 * Δ₀ = Real.pi - 2 * ε := by dsimp only [Δ₀]; ring
      rw [harg, Real.sin_pi_sub]
    rw [h2eq]
    have hab := Real.sin_bound (by dsimp only [ε]; norm_num : |2 * ε| ≤ 1)
    have h1 := (abs_le.mp hab).1
    have habs : |2 * ε| = 2 * ε := abs_of_pos (by dsimp only [ε]; norm_num)
    rw [habs] at h1
    dsimp only [ε] at h1 ⊢
    linarith
  have h_expand_diff : ∀ Δ : ℝ, clusterDiffRHS (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ =
      (27 / 50 : ℝ) * Real.sin 1 - Real.sin Δ + (57 / 500 : ℝ) * (Real.sin Δ * Real.cos 1) -
        (27 / 50 : ℝ) * (Real.cos (2 * Δ) * Real.sin 1) +
        (543 / 1000 : ℝ) * (Real.sin (2 * Δ) * Real.cos 1) := by
    intro Δ
    have hs1 : Real.sin (-Δ + 1) = -Real.sin Δ * Real.cos 1 + Real.cos Δ * Real.sin 1 := by
      rw [show (-Δ + 1 : ℝ) = 1 - Δ by ring, Real.sin_sub]; ring
    have hs2 : Real.sin (Δ + 1) = Real.sin Δ * Real.cos 1 + Real.cos Δ * Real.sin 1 :=
      Real.sin_add Δ 1
    have hs3 : Real.sin (-2 * Δ + 1) = -Real.sin (2 * Δ) * Real.cos 1 +
        Real.cos (2 * Δ) * Real.sin 1 := by
      rw [show (-2 * Δ + 1 : ℝ) = 1 - 2 * Δ by ring, Real.sin_sub]; ring
    have hs4 : Real.sin (2 * Δ + 1) = Real.sin (2 * Δ) * Real.cos 1 +
        Real.cos (2 * Δ) * Real.sin 1 :=
      Real.sin_add (2 * Δ) 1
    simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add, add_zero,
      Real.sin_zero, Real.sin_neg, hs1, hs2, hs3, hs4]
    ring
  have hleft : 0 < clusterDiffRHS (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ₀ := by
    rw [h_expand_diff]
    have hsinΔ₀_nonneg : 0 ≤ Real.sin Δ₀ := by
      have : (0 : ℝ) ≤ 1 - ε ^ 2 / 2 - ε ^ 4 * (5 / 96) := by dsimp only [ε]; norm_num
      linarith
    have hp1 : (1 - ε ^ 2 / 2 - ε ^ 4 * (5 / 96)) * (1 / 2) ≤ Real.sin Δ₀ * Real.cos 1 :=
      mul_le_mul hsinΔ₀_l hcos1_l.le (by norm_num) hsinΔ₀_nonneg
    have hcos2Δ₀_neg : Real.cos (2 * Δ₀) ≤ 0 := by
      have : -(1 - (2 * ε) ^ 2 / 2 - (2 * ε) ^ 4 * (5 / 96)) ≤ (0 : ℝ) := by
        dsimp only [ε]; norm_num
      linarith
    have hp3 : Real.cos (2 * Δ₀) * Real.sin 1 ≤
        -(1 - (2 * ε) ^ 2 / 2 - (2 * ε) ^ 4 * (5 / 96)) * (823 / 1000) := by
      nlinarith
    have hsin2Δ₀_nonneg : 0 ≤ Real.sin (2 * Δ₀) := by
      have : (0 : ℝ) ≤ 2 * ε - (2 * ε) ^ 3 / 6 - (2 * ε) ^ 5 / 100 := by dsimp only [ε]; norm_num
      linarith
    have hp4 : (2 * ε - (2 * ε) ^ 3 / 6 - (2 * ε) ^ 5 / 100) * (1 / 2) ≤
        Real.sin (2 * Δ₀) * Real.cos 1 :=
      mul_le_mul hsin2Δ₀_l hcos1_l.le (by norm_num) hsin2Δ₀_nonneg
    dsimp only [ε] at hsinΔ₀_u hp1 hp3 hp4
    linarith
  have hright : clusterDiffRHS (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ₁ < 0 := by
    rw [h_expand_diff]
    dsimp only [Δ₁]
    rw [Real.sin_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    linarith
  obtain ⟨Δ, ⟨hΔ_l, hΔ_u⟩, hΔ0⟩ := exists_root_Ioo_of_signs
    (by dsimp only [Δ₀, Δ₁, ε]; norm_num)
    (continuous_clusterDiffRHS (-(3 / 5 : ℝ)) 0 1 (1 / 20)) hleft hright
  have hsinΔ_l : (1 - ε ^ 2 / 2 - ε ^ 4 * (5 / 96) : ℝ) ≤ Real.sin Δ := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by dsimp only [Δ₀, ε]; linarith [Real.pi_pos],
        by dsimp only [Δ₀, ε]; linarith [Real.pi_pos]⟩
      ⟨by dsimp only [Δ₀, ε] at hΔ_l; linarith [Real.pi_pos],
        by dsimp only [Δ₁] at hΔ_u; linarith [Real.pi_pos]⟩ hΔ_l.le
    linarith
  have hsinΔ_u : Real.sin Δ ≤ 1 := Real.sin_le_one Δ
  have hcosΔ_l : 0 ≤ Real.cos Δ := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by dsimp only [Δ₀, ε] at hΔ_l; linarith [Real.pi_pos],
        by dsimp only [Δ₁] at hΔ_u; linarith [Real.pi_pos]⟩
      ⟨by dsimp only [Δ₁]; linarith [Real.pi_pos], by dsimp only [Δ₁]; linarith [Real.pi_pos]⟩
      hΔ_u.le
    dsimp only [Δ₁] at hm
    rw [Real.cos_pi_div_two] at hm
    exact hm
  have hcosΔ_u : Real.cos Δ ≤ ε := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by dsimp only [Δ₀, ε]; linarith [Real.pi_pos],
        by dsimp only [Δ₀, ε]; linarith [Real.pi_pos]⟩
      ⟨by dsimp only [Δ₀, ε] at hΔ_l; linarith [Real.pi_pos],
        by dsimp only [Δ₁] at hΔ_u; linarith [Real.pi_pos]⟩ hΔ_l.le
    linarith
  have hcos2Δ_u : Real.cos (2 * Δ) ≤ -(1 - 2 * ε ^ 2) := by
    rw [Real.cos_two_mul]
    have hsq : Real.cos Δ ^ 2 ≤ ε ^ 2 := by nlinarith
    linarith
  have hsin2Δ_l : 0 ≤ Real.sin (2 * Δ) := by
    rw [Real.sin_two_mul]
    exact mul_nonneg (mul_nonneg two_pos.le (by dsimp only [ε] at hsinΔ_l; linarith)) hcosΔ_l
  have hsin2Δ_u : Real.sin (2 * Δ) ≤ 2 * ε := by
    rw [Real.sin_two_mul]
    have hp : Real.sin Δ * Real.cos Δ ≤ 1 * ε :=
      mul_le_mul hsinΔ_u hcosΔ_u hcosΔ_l zero_le_one
    linarith
  have hsinΔ_nonneg : 0 ≤ Real.sin Δ := by
    have : (0 : ℝ) ≤ 1 - ε ^ 2 / 2 - ε ^ 4 * (5 / 96) := by dsimp only [ε]; norm_num
    linarith
  have hcos2Δ_neg : Real.cos (2 * Δ) ≤ 0 := by
    have : -(1 - 2 * ε ^ 2) ≤ (0 : ℝ) := by dsimp only [ε]; norm_num
    linarith
  have hcos_p1 : Real.cos Δ * Real.cos 1 ≤ ε * (53 / 96) :=
    mul_le_mul hcosΔ_u hcos1_u (by linarith) (by dsimp only [ε]; norm_num)
  have hsin_p1_u : Real.sin Δ * Real.sin 1 ≤ 1 * (844 / 1000) :=
    mul_le_mul hsinΔ_u hsin1_u.le (by linarith) zero_le_one
  have hsin_p1_l : (1 - ε ^ 2 / 2 - ε ^ 4 * (5 / 96)) * (823 / 1000) ≤ Real.sin Δ * Real.sin 1 :=
    mul_le_mul hsinΔ_l hsin1_l.le (by norm_num) hsinΔ_nonneg
  have hcos2_p1 : Real.cos (2 * Δ) * Real.cos 1 ≤ -(1 - 2 * ε ^ 2) * (1 / 2) := by
    have hstep : Real.cos (2 * Δ) * Real.cos 1 ≤ Real.cos (2 * Δ) * (1 / 2) :=
      mul_le_mul_of_nonpos_left hcos1_l.le hcos2Δ_neg
    dsimp only [ε] at hcos2Δ_u ⊢
    linarith
  have hsin2_p1 : Real.sin (2 * Δ) * Real.sin 1 ≤ 2 * ε * (844 / 1000) :=
    mul_le_mul hsin2Δ_u hsin1_u.le (by linarith) (by dsimp only [ε]; norm_num)
  have hsin2_p1_nonneg : 0 ≤ Real.sin (2 * Δ) * Real.sin 1 :=
    mul_nonneg hsin2Δ_l (by linarith)
  dsimp only [ε] at hcos_p1 hsin_p1_l hcos2_p1 hsin2_p1
  have hL : clusterLockingEigenvalue (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ < 0 := by
    have hc1 : Real.cos (-Δ + 1) = Real.cos Δ * Real.cos 1 + Real.sin Δ * Real.sin 1 := by
      rw [show (-Δ + 1 : ℝ) = 1 - Δ by ring, Real.cos_sub]; ring
    have hc2 : Real.cos (Δ + 1) = Real.cos Δ * Real.cos 1 - Real.sin Δ * Real.sin 1 :=
      Real.cos_add Δ 1
    have hc3 : Real.cos (-2 * Δ + 1) = Real.cos (2 * Δ) * Real.cos 1 +
        Real.sin (2 * Δ) * Real.sin 1 := by
      rw [show (-2 * Δ + 1 : ℝ) = 1 - 2 * Δ by ring, Real.cos_sub]; ring
    have hc4 : Real.cos (2 * Δ + 1) = Real.cos (2 * Δ) * Real.cos 1 -
        Real.sin (2 * Δ) * Real.sin 1 :=
      Real.cos_add (2 * Δ) 1
    have hexp : clusterLockingEigenvalue (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ =
        -Real.cos Δ + (57 / 500 : ℝ) * (Real.cos Δ * Real.cos 1) +
          (543 / 500 : ℝ) * (Real.cos (2 * Δ) * Real.cos 1) +
          (27 / 25 : ℝ) * (Real.sin (2 * Δ) * Real.sin 1) := by
      simp only [clusterLockingEigenvalue_def, add_zero, Real.cos_neg, hc1, hc2, hc3, hc4]
      ring
    rw [hexp]
    linarith
  have hA : clusterADisintegrationEigenvalue (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ < 0 := by
    have hc1 : Real.cos (-Δ + 1) = Real.cos Δ * Real.cos 1 + Real.sin Δ * Real.sin 1 := by
      rw [show (-Δ + 1 : ℝ) = 1 - Δ by ring, Real.cos_sub]; ring
    have hc3 : Real.cos (-2 * Δ + 1) = Real.cos (2 * Δ) * Real.cos 1 +
        Real.sin (2 * Δ) * Real.sin 1 := by
      rw [show (-2 * Δ + 1 : ℝ) = 1 - 2 * Δ by ring, Real.cos_sub]; ring
    have hexp : clusterADisintegrationEigenvalue (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ =
        -(1 / 20 : ℝ) - (19 / 20 : ℝ) * Real.cos Δ + (3 / 1000 : ℝ) * Real.cos 1 +
          (57 / 500 : ℝ) * (Real.cos Δ * Real.cos 1) +
          (57 / 500 : ℝ) * (Real.sin Δ * Real.sin 1) +
          (1083 / 1000 : ℝ) * (Real.cos (2 * Δ) * Real.cos 1) +
          (1083 / 1000 : ℝ) * (Real.sin (2 * Δ) * Real.sin 1) := by
      simp only [clusterADisintegrationEigenvalue_def, add_zero, Real.cos_zero, Real.cos_neg,
        hc1, hc3]
      ring
    rw [hexp]
    linarith
  have hB : clusterBDisintegrationEigenvalue (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ < 0 := by
    have hc2 : Real.cos (Δ + 1) = Real.cos Δ * Real.cos 1 - Real.sin Δ * Real.sin 1 :=
      Real.cos_add Δ 1
    have hc4 : Real.cos (2 * Δ + 1) = Real.cos (2 * Δ) * Real.cos 1 -
        Real.sin (2 * Δ) * Real.sin 1 :=
      Real.cos_add (2 * Δ) 1
    have hexp : clusterBDisintegrationEigenvalue (-(3 / 5 : ℝ)) 0 1 (1 / 20) Δ =
        -(19 / 20 : ℝ) - (1 / 20 : ℝ) * Real.cos Δ + (1083 / 1000 : ℝ) * Real.cos 1 +
          (57 / 500 : ℝ) * (Real.cos Δ * Real.cos 1) -
          (57 / 500 : ℝ) * (Real.sin Δ * Real.sin 1) +
          (3 / 1000 : ℝ) * (Real.cos (2 * Δ) * Real.cos 1) -
          (3 / 1000 : ℝ) * (Real.sin (2 * Δ) * Real.sin 1) := by
      simp only [clusterBDisintegrationEigenvalue_def, add_zero, Real.cos_zero, hc2, hc4]
      ring
    rw [hexp]
    linarith
  refine ⟨hsync, hincoh, Δ, ⟨hΔ_l, hΔ_u⟩,
    ⟨⟨by norm_num, by norm_num, by dsimp only [Δ₀, ε] at hΔ_l; linarith [Real.pi_pos],
      by dsimp only [Δ₁] at hΔ_u; linarith [Real.pi_pos], hΔ0⟩, hL, hA, hB⟩⟩

/-! ### Cross-Fraction Coexistence Erratum (Section IV & Appendix D) -/

/-- Helper: at $(K, \alpha, \beta) = (-1/2, -\pi/6, 0)$, the Appendix D slow-switching conditions
hold with cluster fraction $p = 1/2$. -/
private lemma erratum_appendixD_slowSwitching_witness :
    IsStableSlowSwitching (-(1 / 2 : ℝ)) (-(Real.pi / 6)) 0 := by
  let K : ℝ := -(1 / 2 : ℝ)
  let α : ℝ := -(Real.pi / 6)
  have hcosα : Real.cos α = Real.sqrt 3 / 2 := by
    dsimp only [α]; rw [Real.cos_neg, Real.cos_pi_div_six]
  have hsinα : Real.sin α = -(1 / 2 : ℝ) := by
    dsimp only [α]; rw [Real.sin_neg, Real.sin_pi_div_six]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3_gt15 : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  let c : ℝ := Real.sqrt 3 - 1
  let Δ₁ : ℝ := Real.arccos c
  let Δ₂ : ℝ := Real.pi
  let Δ₃ : ℝ := 2 * Real.pi - Δ₁
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  have hcosΔ₁ : Real.cos Δ₁ = c := Real.cos_arccos (by linarith) (by linarith)
  have hΔ₁_pos : 0 < Δ₁ := Real.arccos_pos.mpr hc_lt1
  have hΔ₁_lt_pi : Δ₁ < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hsinΔ₁_pos : 0 < Real.sin Δ₁ := Real.sin_pos_of_pos_of_lt_pi hΔ₁_pos hΔ₁_lt_pi
  have hsinΔ₁_sq : Real.sin Δ₁ ^ 2 = 2 * Real.sqrt 3 - 3 := by
    have hpyth : Real.sin Δ₁ ^ 2 + Real.cos Δ₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq Δ₁
    rw [hcosΔ₁] at hpyth
    dsimp only [c] at hpyth
    nlinarith only [hpyth, hsq3]
  have hsinΔ₁_gt : 2 * Real.sqrt 3 - 3 < Real.sin Δ₁ := by
    have hpos : 0 < 2 * Real.sqrt 3 - 3 := by linarith
    have hsq : (2 * Real.sqrt 3 - 3) ^ 2 < Real.sin Δ₁ ^ 2 := by
      rw [hsinΔ₁_sq]
      nlinarith only [h3_gt15, h3_lt2, hsq3]
    nlinarith only [hpos, hsinΔ₁_pos, hsq]
  have hcosΔ₃ : Real.cos Δ₃ = c := by
    dsimp only [Δ₃]; rw [Real.cos_two_pi_sub, hcosΔ₁]
  have hsinΔ₃ : Real.sin Δ₃ = -Real.sin Δ₁ := by
    dsimp only [Δ₃]; exact Real.sin_two_pi_sub Δ₁
  have hroot : Real.cos α + K * (1 + c) = 0 := by
    rw [hcosα]; dsimp only [K, c]; ring
  have hL1 : clusterLockingEigenvalue K α 0 (1 / 2) Δ₁ < 0 := by
    rw [clusterLockingEigenvalue_half_zero_beta_loc, hcosΔ₁, hcosα]
    dsimp only [K, c]
    nlinarith only [h3_gt1, h3_lt2, hsq3]
  have hL2 : 0 < clusterLockingEigenvalue K α 0 (1 / 2) Δ₂ := by
    rw [clusterLockingEigenvalue_half_zero_beta_loc, hcosα]
    dsimp only [Δ₂, K]
    rw [Real.cos_pi]
    linarith
  have hL3 : clusterLockingEigenvalue K α 0 (1 / 2) Δ₃ < 0 := by
    rw [clusterLockingEigenvalue_half_zero_beta_loc, hcosΔ₃, hcosα]
    dsimp only [K, c]
    nlinarith only [h3_gt1, h3_lt2, hsq3]
  have hA1 : 0 < clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₁ := by
    rw [clusterADisintegration_half_zero_beta_loc, hcosΔ₁, hcosα, hsinα]
    dsimp only [K, c]
    nlinarith only [h3_gt15, h3_lt2, hsq3, hsinΔ₁_gt]
  have hAB_sum : clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₁ +
      clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₁ =
      clusterLockingEigenvalue K α 0 (1 / 2) Δ₁ := by
    rw [clusterADisintegration_half_zero_beta_loc, clusterBDisintegration_half_zero_beta_loc,
      clusterLockingEigenvalue_half_zero_beta_loc, hcosΔ₁]
    linear_combination -hroot
  have hB1 : clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₁ < 0 := by linarith
  have hA3 : clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₃ < 0 := by
    have h_eq : clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₃ =
        clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₁ := by
      rw [clusterADisintegration_half_zero_beta_loc, clusterBDisintegration_half_zero_beta_loc,
        hcosΔ₃, hsinΔ₃, hcosΔ₁]
      ring
    linarith
  have hB3 : 0 < clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₃ := by
    have h_eq : clusterBDisintegrationEigenvalue K α 0 (1 / 2) Δ₃ =
        clusterADisintegrationEigenvalue K α 0 (1 / 2) Δ₁ := by
      rw [clusterBDisintegration_half_zero_beta_loc, clusterADisintegration_half_zero_beta_loc,
        hcosΔ₃, hsinΔ₃, hcosΔ₁]
      ring
    linarith
  refine ⟨1 / 2, Δ₁, Δ₂, Δ₃, ?_, ?_, ?_, hΔ₁_lt_pi, ?_, ?_, hL2, hL1, hL3, hA1, hB1, hA3, hB3⟩
  · refine ⟨by norm_num, by norm_num, hΔ₁_pos, by linarith, ?_⟩
    rw [clusterDiffRHS_half_zero_beta_loc, hcosΔ₁, hroot, mul_zero]
  · refine ⟨by norm_num, by norm_num, Real.pi_pos, by dsimp only [Δ₂]; linarith [Real.pi_pos], ?_⟩
    rw [clusterDiffRHS_half_zero_beta_loc]
    simp [Δ₂]
  · refine ⟨by norm_num, by norm_num, by dsimp only [Δ₃]; linarith,
      by dsimp only [Δ₃]; linarith, ?_⟩
    rw [clusterDiffRHS_half_zero_beta_loc, hcosΔ₃, hroot, mul_zero]
  · dsimp only [Δ₂, Δ₃]; linarith
  · simp only [isLinearlyStableFullSync_def, Real.cos_zero, mul_one, not_lt]
    rw [hcosα]
    linarith

private lemma erratum_appendixD_exists_root :
    ∃ Δ ∈ Set.Ioo (Real.pi / 4 + 1 / 8) (Real.pi / 3),
      clusterDiffRHS (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) Δ = 0 := by
  have hcosα : Real.cos (-(Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_six]
  have hsinα : Real.sin (-(Real.pi / 6)) = -(1 / 2 : ℝ) := by
    rw [Real.sin_neg, Real.sin_pi_div_six]
  have hpi_l : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_u : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h3l := sqrt3_gt_1732
  have h3u := sqrt3_lt_1733
  have h2l := sqrt2_gt_1414
  have h2u := sqrt2_lt_1415
  have hcosδ_l : (1 - (1 / 8 : ℝ) ^ 2 / 2 - (1 / 8 : ℝ) ^ 4 * (5 / 96)) ≤ Real.cos (1 / 8) := by
    have hab := Real.cos_bound (by norm_num : |(1 / 8 : ℝ)| ≤ 1)
    have h1 := (abs_le.mp hab).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith only [h1]
  have hcosδ_u : Real.cos (1 / 8) ≤ 1 := Real.cos_le_one _
  have hsinδ_l :
      ((1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 - (1 / 8 : ℝ) ^ 5 / 100) ≤ Real.sin (1 / 8) := by
    have hab := Real.sin_bound (by norm_num : |(1 / 8 : ℝ)| ≤ 1)
    have h1 := (abs_le.mp hab).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith only [h1]
  have hsinδ_u : Real.sin (1 / 8) ≤ 1 / 8 := (Real.sin_lt (by norm_num)).le
  have hcosΔ₀_eq : Real.cos (Real.pi / 4 + 1 / 8) =
      (Real.sqrt 2 / 2) * (Real.cos (1 / 8) - Real.sin (1 / 8)) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsinΔ₀_eq : Real.sin (Real.pi / 4 + 1 / 8) =
      (Real.sqrt 2 / 2) * (Real.cos (1 / 8) + Real.sin (1 / 8)) := by
    rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hsin2Δ₀_eq : Real.sin (2 * (Real.pi / 4 + 1 / 8)) = Real.cos (1 / 4) := by
    rw [show 2 * (Real.pi / 4 + (1 / 8 : ℝ)) = Real.pi / 2 + 1 / 4 by ring,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hcos2δ_l : (1 - (1 / 4 : ℝ) ^ 2 / 2 - (1 / 4 : ℝ) ^ 4 * (5 / 96)) ≤ Real.cos (1 / 4) := by
    have hab := Real.cos_bound (by norm_num : |(1 / 4 : ℝ)| ≤ 1)
    have h1 := (abs_le.mp hab).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1; linarith only [h1]
  have hdiff_l : (867 / 1000 : ℝ) ≤ Real.cos (1 / 8) - Real.sin (1 / 8) := by
    linarith only [hcosδ_l, hsinδ_u]
  have hdiff_u : Real.cos (1 / 8) - Real.sin (1 / 8) ≤ (876 / 1000 : ℝ) := by
    linarith only [hcosδ_u, hsinδ_l]
  have hsum_l : (1116 / 1000 : ℝ) ≤ Real.cos (1 / 8) + Real.sin (1 / 8) := by
    linarith only [hcosδ_l, hsinδ_l]
  have hsum_u : Real.cos (1 / 8) + Real.sin (1 / 8) ≤ (1125 / 1000 : ℝ) := by
    linarith only [hcosδ_u, hsinδ_u]
  have hcosΔ₀_u : Real.cos (Real.pi / 4 + 1 / 8) ≤ (620 / 1000 : ℝ) := by
    rw [hcosΔ₀_eq]; nlinarith only [h2l, h2u, hdiff_l, hdiff_u]
  have hsinΔ₀_l : (789 / 1000 : ℝ) ≤ Real.sin (Real.pi / 4 + 1 / 8) := by
    rw [hsinΔ₀_eq]; nlinarith only [h2l, hsum_l]
  have hsinΔ₀_u : Real.sin (Real.pi / 4 + 1 / 8) ≤ (796 / 1000 : ℝ) := by
    rw [hsinΔ₀_eq]; nlinarith only [h2l, h2u, hsum_l, hsum_u]
  have hsin2Δ₀_l : (968 / 1000 : ℝ) ≤ Real.sin (2 * (Real.pi / 4 + 1 / 8)) := by
    rw [hsin2Δ₀_eq]; linarith only [hcos2δ_l]
  have hleft :
      0 < clusterDiffRHS (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) (Real.pi / 4 + 1 / 8) := by
    rw [expand_clusterDiffRHS_zero_beta, hcosα, hsinα]
    have hp1 :
        Real.sin (Real.pi / 4 + 1 / 8) * (Real.sqrt 3 / 2) ≤ (796 / 1000) * (1733 / 2000) := by
      nlinarith only [hsinΔ₀_u, h3u, hsinΔ₀_l]
    linarith only [hcosΔ₀_u, hsinΔ₀_l, hsin2Δ₀_l, hp1]
  have hright : clusterDiffRHS (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) (Real.pi / 3) < 0 := by
    rw [expand_clusterDiffRHS_zero_beta, hcosα, hsinα, Real.cos_pi_div_three, Real.sin_pi_div_three,
      show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
    nlinarith only [h3l, h3u]
  exact exists_root_Ioo_of_signs (by linarith only [hpi_l, hpi_u])
    (continuous_clusterDiffRHS (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4)) hleft hright

private lemma erratum_appendixD_twoCluster_witness :
    ∃ Δ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3),
      IsLinearlyStableTwoCluster (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) Δ := by
  obtain ⟨Δ, ⟨hΔ1, hΔ2⟩, hΔ0⟩ := erratum_appendixD_exists_root
  have hcosα : Real.cos (-(Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_six]
  have hsinα : Real.sin (-(Real.pi / 6)) = -(1 / 2 : ℝ) := by
    rw [Real.sin_neg, Real.sin_pi_div_six]
  have hpi_l : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_u : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h3l := sqrt3_gt_1732
  have h3u := sqrt3_lt_1733
  have h2l := sqrt2_gt_1414
  have h2u := sqrt2_lt_1415
  have hcosδ_u : Real.cos (1 / 8) ≤ 1 := Real.cos_le_one _
  have hsinδ_l :
      ((1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 - (1 / 8 : ℝ) ^ 5 / 100) ≤ Real.sin (1 / 8) := by
    have hab := Real.sin_bound (by norm_num : |(1 / 8 : ℝ)| ≤ 1)
    have h1 := (abs_le.mp hab).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith only [h1]
  have hsinδ_u : Real.sin (1 / 8) ≤ 1 / 8 := (Real.sin_lt (by norm_num)).le
  have hsin2δ_l :
      ((1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 - (1 / 4 : ℝ) ^ 5 / 100) ≤ Real.sin (1 / 4) := by
    have hab := Real.sin_bound (by norm_num : |(1 / 4 : ℝ)| ≤ 1)
    have h1 := (abs_le.mp hab).1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1; linarith only [h1]
  have hcosΔ₀_u : Real.cos (Real.pi / 4 + 1 / 8) ≤ (620 / 1000 : ℝ) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hdiff_l : (867 / 1000 : ℝ) ≤ Real.cos (1 / 8) - Real.sin (1 / 8) := by
      have hcosδ_l :
          (1 - (1 / 8 : ℝ) ^ 2 / 2 - (1 / 8 : ℝ) ^ 4 * (5 / 96)) ≤ Real.cos (1 / 8) := by
        have hab := Real.cos_bound (by norm_num : |(1 / 8 : ℝ)| ≤ 1)
        have h1 := (abs_le.mp hab).1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith only [h1]
      linarith only [hcosδ_l, hsinδ_u]
    have hdiff_u : Real.cos (1 / 8) - Real.sin (1 / 8) ≤ 876 / 1000 := by
      linarith only [hcosδ_u, hsinδ_l]
    nlinarith only [h2l, h2u, hdiff_l, hdiff_u]
  have hcos2Δ₀_u : Real.cos (2 * (Real.pi / 4 + 1 / 8)) ≤ -(247 / 1000 : ℝ) := by
    rw [show 2 * (Real.pi / 4 + (1 / 8 : ℝ)) = Real.pi / 2 + 1 / 4 by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linarith only [hsin2δ_l]
  have hcosΔ_l : (1 / 2 : ℝ) ≤ Real.cos Δ := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by linarith only [hΔ1, hpi_l], by linarith only [hΔ2, hpi_l]⟩
      ⟨by linarith only [hpi_l], by linarith only [hpi_l]⟩ hΔ2.le
    rwa [Real.cos_pi_div_three] at hm
  have hcosΔ_u : Real.cos Δ ≤ (620 / 1000 : ℝ) := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      ⟨by linarith only [hpi_l], by linarith only [hpi_l]⟩
      ⟨by linarith only [hΔ1, hpi_l], by linarith only [hΔ2, hpi_l]⟩ hΔ1.le
    linarith only [hm, hcosΔ₀_u]
  have hsinΔ_l : (789 / 1000 : ℝ) ≤ Real.sin Δ := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by linarith only [hpi_l], by linarith only [hpi_l]⟩
      ⟨by linarith only [hΔ1, hpi_l], by linarith only [hΔ2, hpi_l]⟩ hΔ1.le
    have hsinΔ₀ : (789 / 1000 : ℝ) ≤ Real.sin (Real.pi / 4 + 1 / 8) := by
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hcosδ_l :
          (1 - (1 / 8 : ℝ) ^ 2 / 2 - (1 / 8 : ℝ) ^ 4 * (5 / 96)) ≤ Real.cos (1 / 8) := by
        have hab := Real.cos_bound (by norm_num : |(1 / 8 : ℝ)| ≤ 1)
        have h1 := (abs_le.mp hab).1
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith only [h1]
      have hsum : (1116 / 1000 : ℝ) ≤ Real.cos (1 / 8) + Real.sin (1 / 8) := by
        linarith only [hcosδ_l, hsinδ_l]
      nlinarith only [h2l, hsum]
    linarith only [hm, hsinΔ₀]
  have hsinΔ_u : Real.sin Δ ≤ Real.sqrt 3 / 2 := by
    have hm := StrictMonoOn.monotoneOn Real.strictMonoOn_sin
      ⟨by linarith only [hΔ1, hpi_l], by linarith only [hΔ2, hpi_l]⟩
      ⟨by linarith only [hpi_l], by linarith only [hpi_l]⟩ hΔ2.le
    rwa [Real.sin_pi_div_three] at hm
  have hcos2Δ_u : Real.cos (2 * Δ) ≤ -(247 / 1000 : ℝ) := by
    have hm := StrictAntiOn.antitoneOn Real.strictAntiOn_cos
      (⟨by linarith only [hpi_l], by linarith only [hpi_l]⟩ :
        2 * (Real.pi / 4 + 1 / 8) ∈ Set.Icc 0 Real.pi)
      (⟨by linarith only [hΔ1, hpi_l], by linarith only [hΔ2, hpi_l]⟩ :
        2 * Δ ∈ Set.Icc 0 Real.pi)
      (by linarith only [hΔ1])
    linarith only [hm, hcos2Δ₀_u]
  have hcos_shift_nonneg : 0 ≤ Real.cos Δ * (Real.sqrt 3 / 2) + Real.sin Δ * -(1 / 2) := by
    have hshift : Real.cos Δ * (Real.sqrt 3 / 2) + Real.sin Δ * -(1 / 2) =
        Real.cos (Δ + Real.pi / 6) := by
      rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    rw [hshift]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [hΔ1, hpi_l], by linarith only [hΔ2]⟩
  have hL : clusterLockingEigenvalue (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) Δ < 0 := by
    rw [expand_clusterLocking_zero_beta, hcosα, hsinα]
    have hp1 : (1 / 2 : ℝ) * (1732 / 2000) ≤ Real.cos Δ * (Real.sqrt 3 / 2) := by
      nlinarith only [hcosΔ_l, h3l]
    linarith only [hp1, hsinΔ_u, h3u, hcosΔ_u, hcos2Δ_u]
  have hA : clusterADisintegrationEigenvalue (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) Δ < 0 := by
    rw [expand_clusterA_zero_beta, hcosα, hsinα]
    linarith only [h3l, hcos_shift_nonneg, hcosΔ_u, hcos2Δ_u]
  have hB : clusterBDisintegrationEigenvalue (-(1 / 2)) (-(Real.pi / 6)) 0 (1 / 4) Δ < 0 := by
    rw [expand_clusterB_zero_beta, hcosα, hsinα]
    have hp1 : (1 / 2 : ℝ) * (1732 / 2000) ≤ Real.cos Δ * (Real.sqrt 3 / 2) := by
      nlinarith only [hcosΔ_l, h3l]
    linarith only [h3l, hp1, hsinΔ_l, hcosΔ_u, hcos2Δ_u]
  have hΔ_gt_pi4 : Real.pi / 4 < Δ := by linarith only [hΔ1]
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_gt_pi4, hpi_l]
  have hΔ_lt_2pi : Δ < 2 * Real.pi := by linarith only [hΔ2, hpi_l]
  exact ⟨Δ, ⟨hΔ_gt_pi4, hΔ2⟩,
    ⟨⟨by norm_num, by norm_num, hΔ_pos, hΔ_lt_2pi, hΔ0⟩, hL, hA, hB⟩⟩

/-- Counterexample refuting the blanket claim in Section IV and Appendix D (`leon_et_al.tex`)
that the slow-switching conditions can only be satisfied when all two-cluster states are unstable:
at $(K, \alpha, \beta) = (-1/2, -\pi/6, 0)$, slow switching satisfies all Appendix D conditions
with cluster fraction $p = 1/2$, while simultaneously an asymmetric two-cluster state with
cluster fraction $p' = 1/4$ and separation $\Delta \in (\pi/4, \pi/3)$ is linearly stable. -/
theorem erratum_appendixD_slowSwitching_twoCluster_coexistence :
    let K : ℝ := -(1 / 2 : ℝ)
    let α : ℝ := -(Real.pi / 6)
    IsStableSlowSwitching K α 0 ∧
      ∃ Δ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 3),
        IsLinearlyStableTwoCluster K α 0 (1 / 4) Δ :=
  ⟨erratum_appendixD_slowSwitching_witness, erratum_appendixD_twoCluster_witness⟩

end Papers.arxiv_2309_09265
