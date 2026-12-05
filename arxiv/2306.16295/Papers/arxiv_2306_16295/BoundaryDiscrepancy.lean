module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_16295.Estimation
public import Papers.arxiv_2306_16295.Standardness

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Support

/-!
# Boundary Discrepancy Rate (`omega`) under Rolling Conditions and Hölder Density

Formalization of `omega` (lines 388–393, proof lines 714–739) and its convergence-rate corollary
in Section 4 of Cholaquidis, Moreno, and Pateiro-López, *On standardness: estimation of the
standardness constant and decidability aspects* (`arXiv:2306.16295`,
`arxiv_13_09_24.tex`):

- Under interior and exterior $R$-rolling conditions on a compact support $S \subseteq \mathbb{R}^d$
  ($d \ge 1$) and an $\alpha$-Hölder continuous positive density $f$ on $S$ ($\alpha \in (0, 1]$),
  if the small-radius minimizers $x_r \in S$ converge to a local minimum $x^* \in S$ of $f$, then
  condition `(H1)` holds and $\Omega(r) = O(r^\alpha)$ as $r \to 0^+$
  (`discrepancyOmega_isBigO_rpow_of_rolling_holder`), yielding the polynomial convergence rate
  $\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to 0$ whenever $\beta_n r_n^\alpha \to 0$
  (`tendsto_plugInStandardness_rate_ae_of_rolling_holder`).

## Main declarations

- `Papers.arxiv_2306_16295.discrepancyOmega_isBigO_rpow_of_rolling_holder`.
- `Papers.arxiv_2306_16295.tendsto_plugInStandardness_rate_ae_of_rolling_holder`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- `\label{omega}` (lines 388–393, proof lines 714–739):
  `discrepancyOmega_isBigO_rpow_of_rolling_holder`,
  `tendsto_plugInStandardness_rate_ae_of_rolling_holder`.

## Formalization Notes

- In Appendix A's proof of `\label{omega}` (lines 727–738), the intermediate spherical-cap
  deviation at $x^* \in \partial S$ is $O(r)$ rather than $O(r^{2d+1})$ and $x_r \to x^*$ need not
  satisfy $\|x_r - x^*\| < r$; `discrepancyOmega_isBigO_rpow_of_rolling_holder` establishes
  $\Omega(r) = O(r^\alpha)$ directly from the $O(r)$ rolling-ball volume estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open Asymptotics EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Private Geometric and Density Helpers for Proposition `omega` -/

section OmegaHelpers

variable {d : ℕ}

private lemma support_nonempty_of_isProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] : ν.support.Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)

private lemma measure_inter_support_eq (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    ν (A ∩ ν.support) = ν A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ A ∩ ν.support ∪ ν.supportᶜ := fun x hx ↦ by
    by_cases h : x ∈ ν.support
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp))

private lemma measureReal_inter_support_eq (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    ν.real (A ∩ ν.support) = ν.real A := by
  rw [measureReal_def, measureReal_def, measure_inter_support_eq]

private lemma bddBelow_ballRatio_image (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    BddBelow ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) :=
  ⟨0, Set.forall_mem_image.mpr fun _ _ ↦
    div_nonneg measureReal_nonneg (mul_pos (pow_pos hr d) (unitBallVol_pos d)).le⟩

private lemma ballRatioInf_le_of_mem {S : Set (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ballRatioInf S ν r ≤ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) := by
  rw [ballRatioInf_def]
  exact csInf_le (bddBelow_ballRatio_image S ν hr) (Set.mem_image_of_mem _ hx)

private lemma discrepancyOmega_eq_abs_ballRatioInf_sub [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hS : S = ν.support) {r : ℝ} (hr : 0 < r) :
    discrepancyOmega S ν r = |ballRatioInf S ν r - standardnessConstant S ν| := by
  have himg : ((fun x ↦ ν.real (Metric.closedBall x r ∩ S) /
      volume.real (Metric.closedBall x r)) '' S) =
      ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) := by
    ext y
    simp only [Set.mem_image]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [hS, measureReal_inter_support_eq, volume_real_closedBall_euclidean x hr.le]
  rw [discrepancyOmega_def, ballRatioInf_def, himg]

private lemma one_sub_mul_le_one_sub_pow {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih h1u
    rw [← pow_succ] at hmul
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg u)]

private lemma rpow_le_rpow_of_Ioc_zero_one {r α : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hα : α ∈ Set.Ioc 0 1) : r ≤ r ^ α := by
  have h := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα.2
  simpa only [Real.rpow_one] using h

private lemma exists_segment_mem_frontier {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsClosed S) {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hz : z ∉ S) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • x + t • z ∈ frontier S := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • z
  have hγ : Continuous γ := by fun_prop
  let T : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' S
  have hT_closed : IsClosed T := isClosed_Icc.inter (hS.preimage hγ)
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hx⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ hz (by simpa [γ, h1] using ht₀_mem.2)
  refine ⟨t₀, ⟨ht₀_mem.1.1, ht₀_lt⟩, ?_⟩
  rw [frontier_eq_closure_inter_closure, hS.closure_eq]
  refine ⟨ht₀_mem.2, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := min ((1 - t₀) / 2) (ε / (‖z - x‖ + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr ht₀_lt)) (div_pos hε (by positivity))
  have ht_Icc : t₀ + δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht₀_mem.1.1], by linarith [min_le_left ((1 - t₀) / 2) (ε / (‖z - x‖ + 1))]⟩
  have hnotT : t₀ + δ ∉ T := fun hm ↦ (lt_add_of_pos_right t₀ hδ_pos).not_ge (le_csSup hT_bdd hm)
  refine ⟨γ (t₀ + δ), fun hm ↦ hnotT ⟨ht_Icc, hm⟩, ?_⟩
  have hdiff : γ t₀ - γ (t₀ + δ) = -(δ • (z - x)) := by
    simp only [γ, sub_smul, one_smul, add_smul, smul_sub]; abel
  rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
  calc δ * ‖z - x‖ ≤ (ε / (‖z - x‖ + 1)) * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg (z - x)]

private lemma shifted_halfBall_volume_le_target [NeZero d]
    {x z : EuclideanSpace ℝ (Fin d)} {ε t : ℝ} (ht_pos : 0 < t) (htε : t < ε)
    (htL : t < ‖z - x‖) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖y - z‖ ^ 2 ≤ (‖z - x‖ - t) ^ 2 + (ε - t) ^ 2 → y ∈ B) :
    (1 / 2 : ℝ) * ((ε - t) ^ d * unitBallVol d) ≤
      volume.real (Metric.closedBall x ε ∩ B) := by
  set L : ℝ := ‖z - x‖
  have hL_pos : 0 < L := ht_pos.trans htL
  let u : EuclideanSpace ℝ (Fin d) := L⁻¹ • (z - x)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
  let H : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖y - (x + t • u)‖ ≤ ε - t ∧ 0 ≤ ⟪u, y - (x + t • u)⟫_ℝ}
  have hH_sub : H ⊆ Metric.closedBall x ε ∩ B := fun y ⟨hy_norm, hy_in⟩ ↦ by
    refine ⟨Metric.mem_closedBall.mpr ?_, hB y ?_⟩
    · rw [dist_eq_norm]
      calc ‖y - x‖ = ‖t • u + (y - (x + t • u))‖ := congrArg norm (by abel)
        _ ≤ ‖t • u‖ + ‖y - (x + t • u)‖ := norm_add_le _ _
        _ ≤ t + (ε - t) := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one]; gcongr
        _ = ε := add_sub_cancel t ε
    · set w : EuclideanSpace ℝ (Fin d) := y - (x + t • u)
      have hLu : L • u = z - x := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
      have hyz : y - z = w - (L - t) • u := by dsimp [w]; rw [sub_smul, hLu]; abel
      rw [hyz, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (sub_pos.mpr htL).le, hu, mul_one,
        real_inner_smul_right, real_inner_comm]
      have h1 : ‖w‖ ^ 2 ≤ (ε - t) ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg (norm_nonneg w), abs_of_pos (sub_pos.mpr htε)]; exact hy_norm)
      have h2 : 0 ≤ 2 * ((L - t) * ⟪u, w⟫_ℝ) :=
        mul_nonneg zero_le_two (mul_nonneg (sub_pos.mpr htL).le hy_in)
      linarith
  let H₀ : Set (EuclideanSpace ℝ (Fin d)) := {w | ‖w‖ ≤ ε - t ∧ 0 ≤ ⟪u, w⟫_ℝ}
  have hpre : (fun y ↦ y + -(x + t • u)) ⁻¹' H₀ = H := by ext y; simp [H₀, H, sub_eq_add_neg]
  have hcover : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε - t) ⊆ H₀ ∪ -H₀ :=
    fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rcases le_total 0 ⟪u, w⟫_ℝ with hpos | hneg
      · exact Or.inl ⟨hw, hpos⟩
      · exact Or.inr (Set.mem_neg.mpr ⟨by simpa using hw, by rw [inner_neg_right]; linarith⟩)
  have hmeas_le : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε - t)) ≤
      2 * volume H := by
    calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε - t))
        ≤ volume H₀ + volume (-H₀) := (measure_mono hcover).trans (measure_union_le _ _)
      _ = 2 * volume H := by rw [Measure.measure_neg, ← two_mul, ← hpre, measure_preimage_add_right]
  have hfin : volume (Metric.closedBall x ε ∩ B) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
  have hH_fin : volume H < ⊤ := (measure_mono hH_sub).trans_lt hfin
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hH_fin.ne) hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def,
    volume_real_closedBall_euclidean 0 (sub_pos.mpr htε).le] at hreal
  linarith [measureReal_mono hH_sub hfin.ne]

private lemma insideBallRolling_ratio_ge [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hroll : IsInsideBallRolling S R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {r : ℝ} (hr0 : 0 < r) (hrR : r < R / 4) :
    1 / 2 - ((d : ℝ) / R) * r ≤
      volume.real (Metric.closedBall x r ∩ S) / (r ^ d * unitBallVol d) := by
  obtain ⟨hR, hS_cl, hballs⟩ := isInsideBallRolling_iff.mp hroll
  have hv : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr0 d) (unitBallVol_pos d)
  have hfac_pos : 0 < 1 - 2 * r / R := by
    linarith [(div_lt_one hR).mpr (show 2 * r < R by linarith)]
  have hbern : 1 - (d : ℝ) * (2 * r / R) ≤ (1 - 2 * r / R) ^ d :=
    one_sub_mul_le_one_sub_pow (by rw [div_le_one hR]; linarith) d
  have hlin : 1 / 2 - ((d : ℝ) / R) * r ≤ (1 / 2 : ℝ) * (1 - 2 * r / R) ^ d := by
    have hmul : (1 / 2 : ℝ) * (1 - (d : ℝ) * (2 * r / R)) ≤ (1 / 2 : ℝ) * (1 - 2 * r / R) ^ d :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    have hid : (1 / 2 : ℝ) * (1 - (d : ℝ) * (2 * r / R)) = 1 / 2 - ((d : ℝ) / R) * r := by ring
    linarith
  suffices hpow : (1 / 2 : ℝ) * (1 - 2 * r / R) ^ d * (r ^ d * unitBallVol d) ≤
      volume.real (Metric.closedBall x r ∩ S) from
    hlin.trans ((le_div_iff₀ hv).mpr hpow)
  by_cases hsub : Metric.closedBall x r ⊆ S
  · rw [Set.inter_eq_left.mpr hsub, volume_real_closedBall_euclidean x hr0.le]
    have hpow_le : (1 - 2 * r / R) ^ d ≤ 1 :=
      pow_le_one₀ hfac_pos.le (sub_le_self 1 (by positivity))
    calc (1 / 2 : ℝ) * (1 - 2 * r / R) ^ d * (r ^ d * unitBallVol d)
        ≤ (1 / 2 : ℝ) * 1 * (r ^ d * unitBallVol d) := by gcongr
      _ ≤ r ^ d * unitBallVol d := by linarith
  · obtain ⟨x₀, hx₀B, hx₀S⟩ := Set.not_subset.mp hsub
    have hx₀_dist : ‖x₀ - x‖ ≤ r := dist_eq_norm x₀ x ▸ Metric.mem_closedBall.mp hx₀B
    obtain ⟨τ, ⟨hτ₀, hτ₁⟩, hs_fr⟩ := exists_segment_mem_frontier hS_cl hx hx₀S
    set s : EuclideanSpace ℝ (Fin d) := (1 - τ) • x + τ • x₀
    obtain ⟨z, _, hsB, hz_sub⟩ := hballs s hs_fr
    have hs_dist : ‖s - z‖ ≤ R := dist_eq_norm s z ▸ Metric.mem_closedBall.mp hsB
    have hx₀_gt : R < ‖x₀ - z‖ := by
      by_contra! hle
      exact hx₀S (hz_sub (Metric.mem_closedBall.mpr (dist_eq_norm x₀ z ▸ hle)))
    set α : ℝ := 1 - τ
    have hα_pos : 0 < α := sub_pos.mpr hτ₁
    have hsz_split : s - z = α • (x - z) + τ • (x₀ - z) := by
      simp only [s, α, sub_smul, one_smul, smul_sub]; abel
    have hconv_id : ‖s - z‖ ^ 2 =
        α * ‖x - z‖ ^ 2 + τ * ‖x₀ - z‖ ^ 2 - α * τ * ‖x - x₀‖ ^ 2 := by
      have hτ_eq : α + τ = 1 := sub_add_cancel 1 τ
      have hdiff : ‖x - x₀‖ ^ 2 = ‖x - z‖ ^ 2 - 2 * ⟪x - z, x₀ - z⟫_ℝ + ‖x₀ - z‖ ^ 2 := by
        rw [← sub_sub_sub_cancel_right x x₀ z, norm_sub_sq_real]
      rw [hsz_split, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le,
        Real.norm_of_nonneg hτ₀, real_inner_smul_left, real_inner_smul_right, hdiff]
      calc (α * ‖x - z‖) ^ 2 + 2 * (α * (τ * ⟪x - z, x₀ - z⟫_ℝ)) + (τ * ‖x₀ - z‖) ^ 2
          = α * (α + τ) * ‖x - z‖ ^ 2 + τ * (α + τ) * ‖x₀ - z‖ ^ 2 -
              α * τ * (‖x - z‖ ^ 2 - 2 * ⟪x - z, x₀ - z⟫_ℝ + ‖x₀ - z‖ ^ 2) := by ring
        _ = α * ‖x - z‖ ^ 2 + τ * ‖x₀ - z‖ ^ 2 -
              α * τ * (‖x - z‖ ^ 2 - 2 * ⟪x - z, x₀ - z⟫_ℝ + ‖x₀ - z‖ ^ 2) := by
            rw [hτ_eq, mul_one, mul_one]
    have hsz_sq : ‖s - z‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR]; exact hs_dist)
    have hx₀_sq : R ^ 2 ≤ ‖x₀ - z‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hR, abs_of_nonneg (norm_nonneg _)]; exact hx₀_gt.le)
    have hxx₀_sq : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sub_rev]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr0]; exact hx₀_dist)
    have hL_sq : ‖z - x‖ ^ 2 ≤ R ^ 2 + r ^ 2 := by
      rw [norm_sub_rev]
      have hmul : α * (‖x - z‖ ^ 2 - R ^ 2) ≤ α * r ^ 2 := by
        have h1 : 0 ≤ τ * (‖x₀ - z‖ ^ 2 - R ^ 2) := mul_nonneg hτ₀ (sub_nonneg.mpr hx₀_sq)
        have h2 : α * τ * ‖x - x₀‖ ^ 2 ≤ α * r ^ 2 := by
          calc α * τ * ‖x - x₀‖ ^ 2 ≤ α * 1 * r ^ 2 := by gcongr
            _ = α * r ^ 2 := by ring
        have h3 : α * (‖x - z‖ ^ 2 - R ^ 2) + τ * (‖x₀ - z‖ ^ 2 - R ^ 2) -
            α * τ * ‖x - x₀‖ ^ 2 = ‖s - z‖ ^ 2 - (α + τ) * R ^ 2 := by rw [hconv_id]; ring
        rw [sub_add_cancel 1 τ, one_mul] at h3
        linarith
      linarith [le_of_mul_le_mul_left hmul hα_pos]
    set L : ℝ := ‖z - x‖
    have hL_gt : R / 2 < L := by
      by_contra! hL_le
      refine hsub fun y hyB ↦ hz_sub <| Metric.mem_closedBall.mpr <| by
        rw [Metric.mem_closedBall, dist_eq_norm] at hyB; rw [dist_eq_norm]
        calc ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := dist_eq_norm y z ▸ dist_triangle y x z
          _ = ‖y - x‖ + L := by rw [norm_sub_rev x z]
          _ ≤ r + R / 2 := add_le_add hyB hL_le
          _ ≤ R := by linarith
    set t : ℝ := 2 * r ^ 2 / R
    have ht_pos : 0 < t := by positivity
    have htr : t < r := by dsimp [t]; rw [div_lt_iff₀ hR]; nlinarith
    have htL : t < L := lt_trans (lt_trans htr hrR) (by linarith)
    have hvol := shifted_halfBall_volume_le_target ht_pos htr htL (B := S) fun y hsq ↦ by
      refine hz_sub (Metric.mem_closedBall.mpr ?_)
      rw [dist_eq_norm]
      have hRt : R * t = 2 * r ^ 2 := by dsimp [t]; field_simp [hR.ne']
      have hlt_R2 : (L - t) ^ 2 + (r - t) ^ 2 < R ^ 2 := by
        have hlt1 : R * t < 2 * L * t := by nlinarith
        have hlt2 : 2 * t * (t - r) < 0 := mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr htr)
        nlinarith [hL_sq, hRt]
      exact le_of_lt ((sq_lt_sq₀ (norm_nonneg _) hR.le).mp (hsq.trans_lt hlt_R2))
    have hrt_eq : r - t = r * (1 - 2 * r / R) := by dsimp [t]; ring
    calc (1 / 2 : ℝ) * (1 - 2 * r / R) ^ d * (r ^ d * unitBallVol d)
        = (1 / 2 : ℝ) * ((r - t) ^ d * unitBallVol d) := by rw [hrt_eq, mul_pow]; ring
      _ ≤ volume.real (Metric.closedBall x r ∩ S) := hvol

private lemma outsideRolling_frontier_ratio_le [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hout : IsOutsideRolling S R)
    {s : EuclideanSpace ℝ (Fin d)} (hs_fr : s ∈ frontier S) :
    ∃ L' > 0, ∀ r : ℝ, 0 < r → r < L' →
      volume.real (Metric.closedBall s r ∩ S) / (r ^ d * unitBallVol d) ≤
        1 / 2 + ((d : ℝ) / (4 * L')) * r := by
  obtain ⟨_, hS_cl, hout_balls⟩ := isOutsideRolling_iff.mp hout
  have hsS : s ∈ S := (frontier_subset_closure.trans hS_cl.closure_eq.subset) hs_fr
  obtain ⟨z, hz_compl, hz_inter⟩ := hout_balls s hs_fr
  have hs_mem_z : s ∈ Metric.closedBall z R := (hz_inter.symm ▸ Set.mem_singleton s).1
  set L' : ℝ := ‖z - s‖
  have hL'_pos : 0 < L' := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz_compl (heq ▸ hsS))
  have hL'_le : L' ≤ R := by
    have h := Metric.mem_closedBall.mp hs_mem_z
    rwa [dist_eq_norm, norm_sub_rev] at h
  have hball_compl : Metric.ball z L' ⊆ Sᶜ := fun w hwB hwS ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hwB
    obtain ⟨t, ⟨ht₀, ht₁⟩, hq_fr⟩ := exists_segment_mem_frontier hS_cl hwS hz_compl
    have hqz : ‖(1 - t) • w + t • z - z‖ < L' := by
      have heq : (1 - t) • w + t • z - z = (1 - t) • (w - z) := by
        simp only [sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht₁).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 ht₀)).trans_lt hwB
    have hq_mem : (1 - t) • w + t • z ∈ Metric.closedBall z R ∩ frontier S :=
      ⟨Metric.mem_closedBall.mpr (dist_eq_norm _ z ▸ hqz.le.trans hL'_le), hq_fr⟩
    rw [hz_inter, Set.mem_singleton_iff] at hq_mem
    rw [hq_mem, norm_sub_rev] at hqz
    exact lt_irrefl L' hqz
  refine ⟨L', hL'_pos, fun r hr0 hrL ↦ ?_⟩
  set t' : ℝ := r ^ 2 / (2 * L')
  have ht'_pos : 0 < t' := by positivity
  have ht'r : t' < r := by dsimp [t']; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hvol := shifted_halfBall_volume_le_target ht'_pos ht'r (lt_trans ht'r hrL)
    (B := Sᶜ) fun y hsq ↦ hball_compl <| Metric.mem_ball.mpr <| by
      rw [dist_eq_norm]
      have h2Lt : 2 * L' * t' = r ^ 2 := by dsimp [t']; field_simp [hL'_pos.ne']
      have hlt_L2 : (L' - t') ^ 2 + (r - t') ^ 2 < L' ^ 2 := by
        have hneg : 2 * t' * (t' - r) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht'r)
        nlinarith [h2Lt]
      exact (sq_lt_sq₀ (norm_nonneg _) hL'_pos.le).mp (hsq.trans_lt hlt_L2)
  have hdisj : Disjoint (Metric.closedBall s r ∩ S) (Metric.closedBall s r \ S) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hv : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr0 d) (unitBallVol_pos d)
  have hsum : volume.real (Metric.closedBall s r ∩ S) +
      volume.real (Metric.closedBall s r \ S) = r ^ d * unitBallVol d := by
    rw [← measureReal_union hdisj (Metric.isClosed_closedBall.measurableSet.diff
      hS_cl.measurableSet)
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne,
      Set.inter_union_sdiff, volume_real_closedBall_euclidean s hr0.le]
  have hrt_eq : r - t' = r * (1 - r / (2 * L')) := by dsimp [t']; ring
  have hdiff_ge : (1 / 2 : ℝ) * (1 - r / (2 * L')) ^ d * (r ^ d * unitBallVol d) ≤
      volume.real (Metric.closedBall s r \ S) := by
    calc (1 / 2 : ℝ) * (1 - r / (2 * L')) ^ d * (r ^ d * unitBallVol d)
        = (1 / 2 : ℝ) * ((r - t') ^ d * unitBallVol d) := by rw [hrt_eq, mul_pow]; ring
      _ ≤ volume.real (Metric.closedBall s r ∩ Sᶜ) := hvol
      _ = volume.real (Metric.closedBall s r \ S) := rfl
  have hbern : 1 - (d : ℝ) * (r / (2 * L')) ≤ (1 - r / (2 * L')) ^ d :=
    one_sub_mul_le_one_sub_pow (by rw [div_le_one (by positivity)]; linarith) d
  have hlin : (1 / 2 : ℝ) * (1 - (d : ℝ) * (r / (2 * L'))) ≤
      (1 / 2 : ℝ) * (1 - r / (2 * L')) ^ d :=
    mul_le_mul_of_nonneg_left hbern (by positivity)
  rw [div_le_iff₀ hv]
  have hbound : (1 / 2 - ((d : ℝ) / (4 * L')) * r) * (r ^ d * unitBallVol d) ≤
      (1 / 2 : ℝ) * (1 - (d : ℝ) * (r / (2 * L'))) * (r ^ d * unitBallVol d) := by
    refine mul_le_mul_of_nonneg_right ?_ hv.le
    have hid : (1 / 2 : ℝ) * (1 - (d : ℝ) * (r / (2 * L'))) =
        1 / 2 - ((d : ℝ) / (4 * L')) * r := by ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hlin hv.le]

private lemma withDensity_closedBall_bounds
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_compact : IsCompact S)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S)
    (hf_pos : ∀ x ∈ S, 0 < f x)
    (hν : ν = (volume.restrict S).withDensity (fun t ↦ ENNReal.ofReal (f t)))
    {L α : ℝ} (hα : α ∈ Set.Ioc 0 1) (hL : 0 ≤ L)
    (hf_holder : ∀ x ∈ S, ∀ t ∈ S, |f x - f t| ≤ L * ‖x - t‖ ^ α)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) {r : ℝ} (hr : 0 < r) :
    (f y - L * r ^ α) * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) ≤
      ν.real (Metric.closedBall y r) / (r ^ d * unitBallVol d) ∧
    ν.real (Metric.closedBall y r) / (r ^ d * unitBallVol d) ≤
      (f y + L * r ^ α) * (volume.real (Metric.closedBall y r ∩ S) / (r ^ d * unitBallVol d)) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall y r ∩ S
  have hA_meas : MeasurableSet A :=
    Metric.isClosed_closedBall.measurableSet.inter hS_compact.isClosed.measurableSet
  have hA_fin : volume A < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA_fin⟩
  obtain ⟨M, hM⟩ := (hS_compact.image_of_continuousOn hf_cont).bddAbove
  have hInt : IntegrableOn f A volume := by
    refine Integrable.of_bound
      ((hf_cont.mono Set.inter_subset_right).aestronglyMeasurable hA_meas) (max M 0) ?_
    refine (ae_restrict_iff' hA_meas).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (hf_pos t ht.2).le]
    exact (hM (Set.mem_image_of_mem f ht.2)).trans (le_max_left M 0)
  have hnonneg : 0 ≤ᵐ[volume.restrict A] f :=
    (ae_restrict_iff' hA_meas).mpr (Eventually.of_forall fun t ht ↦ (hf_pos t ht.2).le)
  have hν_eq : ν.real (Metric.closedBall y r) = ∫ t in A, f t := by
    have hlint : ν (Metric.closedBall y r) = ∫⁻ t in A, ENNReal.ofReal (f t) := by
      rw [hν, withDensity_apply _ Metric.isClosed_closedBall.measurableSet,
        Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet]
    have hofReal : ENNReal.ofReal (∫ t in A, f t) = ν (Metric.closedBall y r) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).trans hlint.symm
    have hint_nn : 0 ≤ ∫ t in A, f t :=
      setIntegral_nonneg hA_meas fun t ht ↦ (hf_pos t ht.2).le
    rw [measureReal_def, ← hofReal, ENNReal.toReal_ofReal hint_nn]
  have hosc : ∀ t ∈ A, f y - L * r ^ α ≤ f t ∧ f t ≤ f y + L * r ^ α := by
    intro t ht
    have hdist : ‖y - t‖ ≤ r := by
      rw [norm_sub_rev]
      exact dist_eq_norm t y ▸ Metric.mem_closedBall.mp ht.1
    have hrpow : ‖y - t‖ ^ α ≤ r ^ α := Real.rpow_le_rpow (norm_nonneg _) hdist hα.1.le
    have habs : |f t - f y| ≤ L * r ^ α := by
      rw [abs_sub_comm]
      exact (hf_holder y hy t ht.2).trans (mul_le_mul_of_nonneg_left hrpow hL)
    exact ⟨by linarith [(abs_sub_le_iff.mp habs).2], by linarith [(abs_sub_le_iff.mp habs).1]⟩
  have hlow_int : (f y - L * r ^ α) * volume.real A ≤ ∫ t in A, f t := by
    have h := setIntegral_mono_on (integrableOn_const (hs := hA_fin.ne)) hInt hA_meas
      fun t ht ↦ (hosc t ht).1
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have hupp_int : ∫ t in A, f t ≤ (f y + L * r ^ α) * volume.real A := by
    have h := setIntegral_mono_on hInt (integrableOn_const (hs := hA_fin.ne)) hA_meas
      fun t ht ↦ (hosc t ht).2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have hv_pos : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr d) (unitBallVol_pos d)
  rw [hν_eq]
  refine ⟨?_, ?_⟩
  · calc (f y - L * r ^ α) * (volume.real A / (r ^ d * unitBallVol d))
        = ((f y - L * r ^ α) * volume.real A) / (r ^ d * unitBallVol d) := by ring
      _ ≤ (∫ t in A, f t) / (r ^ d * unitBallVol d) :=
          div_le_div_of_nonneg_right hlow_int hv_pos.le
  · calc (∫ t in A, f t) / (r ^ d * unitBallVol d)
        ≤ ((f y + L * r ^ α) * volume.real A) / (r ^ d * unitBallVol d) :=
          div_le_div_of_nonneg_right hupp_int hv_pos.le
      _ = (f y + L * r ^ α) * (volume.real A / (r ^ d * unitBallVol d)) := by ring

end OmegaHelpers

/-! ### 2. Main Boundary Discrepancy Theorems (`omega`) -/

section MainTheorems

/-- Proposition `omega`: let $S \subseteq \mathbb{R}^d$ ($d \ge 1$) be a compact set satisfying
interior and exterior $R$-rolling conditions, and let $\nu$ be a Borel probability measure
supported on $S$ with an $\alpha$-Hölder continuous positive density $f$ ($\alpha \in (0, 1]$).
If small-radius minimizers $x_r \in S$ of $\nu(\overline{B}(x, r)) / (r^d \omega_d)$ converge to a
local minimum $x^* \in S$ of $f$, then condition `(H1)` holds and
$\Omega(r) = O(r^\alpha)$ as $r \to 0^+$. -/
theorem discrepancyOmega_isBigO_rpow_of_rolling_holder {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_compact : IsCompact S)
    {R : ℝ} (hin : IsInsideBallRolling S R) (hout : IsOutsideRolling S R)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hS_supp : S = ν.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S)
    (hf_pos : ∀ x ∈ S, 0 < f x)
    (hν : ν = (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {L α : ℝ} (hα : α ∈ Set.Ioc 0 1) (hL : 0 ≤ L)
    (hf_holder : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖ ^ α)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    (hx_mem : ∀ᶠ r in 𝓝[>] 0, x r ∈ S)
    (hx_min : ∀ᶠ r in 𝓝[>] 0,
      ν.real (Metric.closedBall (x r) r) / (r ^ d * unitBallVol d) = ballRatioInf S ν r)
    (hx_lim : Tendsto x (𝓝[>] 0) (𝓝 xStar))
    (hxStar_mem : xStar ∈ S)
    (hxStar_locMin : ∃ η₀ > 0, ∀ y ∈ S, ‖y - xStar‖ < η₀ → f xStar ≤ f y) :
    SatisfiesH1 ν ∧ discrepancyOmega S ν =O[𝓝[>] 0] fun r : ℝ ↦ r ^ α := by
  have hR : 0 < R := (isInsideBallRolling_iff.mp hin).1
  obtain ⟨η₀, hη₀, hlocMin⟩ := hxStar_locMin
  have hfStar_pos : 0 < f xStar := hf_pos xStar hxStar_mem
  have hrpow_lim : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα.1.ne'] using
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα.1.le)).tendsto).mono_left nhdsWithin_le_nhds
  have hLrpow_lim : Tendsto (fun r : ℝ ↦ L * r ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hrpow_lim.const_mul L
  have hconclude : ∀ {c C : ℝ}, 0 < c → 0 ≤ C →
      (∀ᶠ r in 𝓝[>] 0, |ballRatioInf S ν r - c| ≤ C * r ^ α) →
      SatisfiesH1 ν ∧ discrepancyOmega S ν =O[𝓝[>] 0] fun r : ℝ ↦ r ^ α := by
    intro c C hc hC hev
    have hCr_lim : Tendsto (fun r : ℝ ↦ C * r ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hrpow_lim.const_mul C
    have hinf_lim : Tendsto (ballRatioInf S ν) (𝓝[>] 0) (𝓝 c) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hCr_lim
      filter_upwards [hev] with r hr
      simpa only [Real.norm_eq_abs] using hr
    have hinf_supp : Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) (𝓝 c) := hS_supp ▸ hinf_lim
    have hH1 : SatisfiesH1 ν := satisfiesH1_iff.mpr ⟨c, hc, hinf_supp⟩
    obtain ⟨_, hconst_supp⟩ := SatisfiesH1.isStandardWith_and_standardnessConstant_eq hc hinf_supp
    have hconst : standardnessConstant S ν = c := hS_supp ▸ hconst_supp
    refine ⟨hH1, isBigO_iff.mpr ⟨C, ?_⟩⟩
    filter_upwards [self_mem_nhdsWithin, hev] with r (hr0 : 0 < r) hr
    rw [discrepancyOmega_eq_abs_ballRatioInf_sub hS_supp hr0, hconst, Real.norm_of_nonneg
      (abs_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hr0.le α)]
    exact hr
  by_cases hxStar_int : xStar ∈ interior S
  · obtain ⟨δ₁, hδ₁, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior xStar hxStar_int
    refine hconclude hfStar_pos hL ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min (δ₁ / 3) 1 by positivity), hx_mem, hx_min,
      hx_lim.eventually (Metric.ball_mem_nhds xStar
        (lt_min (div_pos hδ₁ (by norm_num : (0 : ℝ) < 3)) hη₀))] with
      r ⟨hr0, hr_lt⟩ hxrS hxr_min hxr_close
    rw [dist_eq_norm, lt_min_iff] at hxr_close
    have hsub_star : Metric.closedBall xStar r ⊆ S := fun y hy ↦ by
      refine interior_subset (hball_int (Metric.mem_ball.mpr ?_))
      have hd : dist y xStar ≤ r := Metric.mem_closedBall.mp hy
      linarith [lt_min_iff.mp hr_lt]
    have hvol_star : volume.real (Metric.closedBall xStar r ∩ S) / (r ^ d * unitBallVol d) = 1 := by
      have hv : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr0 d) (unitBallVol_pos d)
      rw [Set.inter_eq_left.mpr hsub_star, volume_real_closedBall_euclidean xStar hr0.le,
        div_self hv.ne']
    have hupp := (ballRatioInf_le_of_mem hxStar_mem hr0).trans
      ((withDensity_closedBall_bounds hS_compact hf_cont hf_pos hν hα hL hf_holder
        hxStar_mem hr0).2)
    rw [hvol_star, mul_one] at hupp
    have hsub_xr : Metric.closedBall (x r) r ⊆ S := fun y hy ↦ by
      refine interior_subset (hball_int (Metric.mem_ball.mpr ?_))
      have hd : dist y (x r) ≤ r := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at hd ⊢
      have htri : ‖y - xStar‖ ≤ ‖y - x r‖ + ‖x r - xStar‖ := by
        simpa only [dist_eq_norm] using dist_triangle y (x r) xStar
      linarith [htri, (lt_min_iff.mp hr_lt).1, hxr_close.1]
    have hvol_xr : volume.real (Metric.closedBall (x r) r ∩ S) / (r ^ d * unitBallVol d) = 1 := by
      have hv : 0 < r ^ d * unitBallVol d := mul_pos (pow_pos hr0 d) (unitBallVol_pos d)
      rw [Set.inter_eq_left.mpr hsub_xr, volume_real_closedBall_euclidean (x r) hr0.le,
        div_self hv.ne']
    have hlow := (withDensity_closedBall_bounds hS_compact hf_cont hf_pos hν hα hL hf_holder
      hxrS hr0).1
    rw [hvol_xr, mul_one, hxr_min] at hlow
    have hf_min : f xStar ≤ f (x r) := hlocMin (x r) hxrS hxr_close.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hxStar_fr : xStar ∈ frontier S := by
      rw [frontier_eq_closure_inter_closure, hS_compact.isClosed.closure_eq, closure_compl]
      exact ⟨hxStar_mem, hxStar_int⟩
    obtain ⟨L', hL'_pos, hfr_le⟩ := outsideRolling_frontier_ratio_le hout hxStar_fr
    let C₁ : ℝ := (d : ℝ) / (4 * L')
    let C₃ : ℝ := (d : ℝ) / R
    let C_tot : ℝ := (1 / 2) * L + f xStar * C₁ + L * C₁ + f xStar * C₃
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hC₃_nn : 0 ≤ C₃ := by dsimp [C₃]; positivity
    have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
    refine hconclude (half_pos hfStar_pos) hCtot_nn ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < min (min (R / 4) L') 1 by positivity),
      hx_mem, hx_min, hx_lim.eventually (Metric.ball_mem_nhds xStar hη₀),
      hLrpow_lim.eventually (Iic_mem_nhds hfStar_pos)] with
      r ⟨hr0, hr_lt⟩ hxrS hxr_min hxr_close hLr_le
    rw [dist_eq_norm] at hxr_close
    have hrR : r < R / 4 := (lt_min_iff.mp (lt_min_iff.mp hr_lt).1).1
    have hrL' : r < L' := (lt_min_iff.mp (lt_min_iff.mp hr_lt).1).2
    have hr1 : r ≤ 1 := (lt_min_iff.mp hr_lt).2.le
    have hr_rpow : r ≤ r ^ α := rpow_le_rpow_of_Ioc_zero_one hr0 hr1 hα
    have hrpow_nn : 0 ≤ r ^ α := Real.rpow_nonneg hr0.le α
    have hrpow_mul_le : r ^ α * r ≤ r ^ α := by nlinarith
    have hupp_den := (ballRatioInf_le_of_mem hxStar_mem hr0).trans
      ((withDensity_closedBall_bounds hS_compact hf_cont hf_pos hν hα hL hf_holder
        hxStar_mem hr0).2)
    have hvol_star : volume.real (Metric.closedBall xStar r ∩ S) / (r ^ d * unitBallVol d) ≤
        1 / 2 + C₁ * r := hfr_le r hr0 hrL'
    have hupp_bound : ballRatioInf S ν r ≤ (1 / 2) * f xStar + C_tot * r ^ α := by
      have hfac_nn : 0 ≤ f xStar + L * r ^ α := by positivity
      calc ballRatioInf S ν r
          ≤ (f xStar + L * r ^ α) * (1 / 2 + C₁ * r) :=
            hupp_den.trans (mul_le_mul_of_nonneg_left hvol_star hfac_nn)
        _ = (1 / 2) * f xStar + (1 / 2) * L * r ^ α + (f xStar * C₁) * r +
              (L * C₁) * (r ^ α * r) := by ring
        _ ≤ (1 / 2) * f xStar + (1 / 2) * L * r ^ α + (f xStar * C₁) * r ^ α +
              (L * C₁) * r ^ α := by
            have h1 : (f xStar * C₁) * r ≤ (f xStar * C₁) * r ^ α :=
              mul_le_mul_of_nonneg_left hr_rpow (by positivity)
            have h2 : (L * C₁) * (r ^ α * r) ≤ (L * C₁) * r ^ α :=
              mul_le_mul_of_nonneg_left hrpow_mul_le (by positivity)
            linarith
        _ ≤ (1 / 2) * f xStar + C_tot * r ^ α := by
            dsimp [C_tot]
            have h3 : 0 ≤ (f xStar * C₃) * r ^ α := by positivity
            linarith
    have hlow_den := (withDensity_closedBall_bounds hS_compact hf_cont hf_pos hν hα hL hf_holder
      hxrS hr0).1
    rw [hxr_min] at hlow_den
    have hv_xr : 1 / 2 - C₃ * r ≤
        volume.real (Metric.closedBall (x r) r ∩ S) / (r ^ d * unitBallVol d) :=
      insideBallRolling_ratio_ge hin hxrS hr0 hrR
    have hv_nn : 0 ≤ volume.real (Metric.closedBall (x r) r ∩ S) / (r ^ d * unitBallVol d) :=
      div_nonneg measureReal_nonneg (mul_pos (pow_pos hr0 d) (unitBallVol_pos d)).le
    have hf_min : f xStar ≤ f (x r) := hlocMin (x r) hxrS hxr_close
    have hdiff_nn : 0 ≤ f xStar - L * r ^ α := sub_nonneg.mpr (Set.mem_Iic.mp hLr_le)
    have hlow_bound : (1 / 2) * f xStar - C_tot * r ^ α ≤ ballRatioInf S ν r := by
      calc (1 / 2) * f xStar - C_tot * r ^ α
          ≤ (1 / 2) * f xStar - (1 / 2) * L * r ^ α - (f xStar * C₃) * r ^ α := by
            dsimp [C_tot]
            have h1 : 0 ≤ (f xStar * C₁) * r ^ α := by positivity
            have h2 : 0 ≤ (L * C₁) * r ^ α := by positivity
            linarith
        _ ≤ (1 / 2) * f xStar - (1 / 2) * L * r ^ α - (f xStar * C₃) * r +
              (L * C₃) * (r ^ α * r) := by
            have h1 : (f xStar * C₃) * r ≤ (f xStar * C₃) * r ^ α :=
              mul_le_mul_of_nonneg_left hr_rpow (by positivity)
            have h2 : 0 ≤ (L * C₃) * (r ^ α * r) := by positivity
            linarith
        _ = (f xStar - L * r ^ α) * (1 / 2 - C₃ * r) := by ring
        _ ≤ (f xStar - L * r ^ α) *
              (volume.real (Metric.closedBall (x r) r ∩ S) / (r ^ d * unitBallVol d)) :=
            mul_le_mul_of_nonneg_left hv_xr hdiff_nn
        _ ≤ (f (x r) - L * r ^ α) *
              (volume.real (Metric.closedBall (x r) r ∩ S) / (r ^ d * unitBallVol d)) :=
            mul_le_mul_of_nonneg_right (by linarith) hv_nn
        _ ≤ ballRatioInf S ν r := hlow_den
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Rate corollary to Proposition `omega` and Theorem `th:esti`: under the hypotheses of
`discrepancyOmega_isBigO_rpow_of_rolling_holder`, if $\beta_n \to \infty$,
$n^{1/d} r_n^{2d} / (\beta_n^2 (\log n)^{1/d}) \to \infty$, and $\beta_n r_n^\alpha \to 0$, then
$\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to 0$ almost surely. -/
theorem tendsto_plugInStandardness_rate_ae_of_rolling_holder {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_compact : IsCompact S)
    {R : ℝ} (hin : IsInsideBallRolling S R) (hout : IsOutsideRolling S R)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f S)
    (hf_pos : ∀ x ∈ S, 0 < f x)
    (hν : ν = (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {L α : ℝ} (hα : α ∈ Set.Ioc 0 1) (hL : 0 ≤ L)
    (hf_holder : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ L * ‖x - y‖ ^ α)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    (hx_mem : ∀ᶠ r in 𝓝[>] 0, x r ∈ S)
    (hx_min : ∀ᶠ r in 𝓝[>] 0,
      ν.real (Metric.closedBall (x r) r) / (r ^ d * unitBallVol d) = ballRatioInf S ν r)
    (hx_lim : Tendsto x (𝓝[>] 0) (𝓝 xStar))
    (hxStar_mem : xStar ∈ S)
    (hxStar_locMin : ∃ η₀ > 0, ∀ y ∈ S, ‖y - xStar‖ < η₀ → f xStar ≤ f y)
    {r β : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hβ_lim : Tendsto β atTop atTop)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop)
    (hβ_rα : Tendsto (fun n : ℕ ↦ β n * (r n) ^ α) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦
        β n * |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - standardnessConstant S ν|)
        atTop (𝓝 0) := by
  obtain ⟨hH1, hΩ_bigO⟩ := discrepancyOmega_isBigO_rpow_of_rolling_holder hS_compact hin hout
    hS_supp hf_cont hf_pos hν hα hL hf_holder hx_mem hx_min hx_lim hxStar_mem hxStar_locMin
  exact tendsto_plugInStandardness_rate_ae_of_isBigO hS_compact hS_supp hr₀ hsphere hH1
    hr_pos hr_lim hβ_lim hrate hα.1 hΩ_bigO hβ_rα


end MainTheorems

end Papers.arxiv_2306_16295
