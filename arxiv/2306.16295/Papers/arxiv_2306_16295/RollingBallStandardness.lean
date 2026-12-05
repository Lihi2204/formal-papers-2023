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

public import Papers.arxiv_2306_16295.Standardness

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Support

/-!
# Rolling-Ball Bounds and Exact Uniform Standardness Constant

Formalization of the rolling-ball uniform standardness corollary (`\label{coro2}`, lines 351–354)
of Cholaquidis, Moreno, and Pateiro-López, *On standardness: estimation of the standardness constant
and decidability aspects* (`arXiv:2306.16295v3`,
`arxiv_13_09_24.tex`), with companion literal-rolling
counterexamples in `Papers/arxiv_2306_16295/StandardnessCounterexamples.lean`:

- Lower bound $\Upsilon(S, \nu) \ge \frac{1}{2 \mu(S)}$ for the uniform probability measure
  $\nu = \mu|_S / \mu(S)$ on a nonempty compact set satisfying the interior rolling-ball
  condition `IsInsideBallRolling S r` (`IsInsideBallRolling.standardnessConstant_uniform_ge`).
- Exact identity $\Upsilon(S, \nu) = \frac{1}{2 \mu(S)}$ and condition `(H1)` when both interior
  and exterior rolling-ball conditions hold (`IsInsideBallRolling.standardnessConstant_uniform_eq`).

## Main declarations

- `Papers.arxiv_2306_16295.IsInsideBallRolling.standardnessConstant_uniform_ge`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.standardnessConstant_uniform_eq`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 3, `\label{coro2}` (lines 351–354):
  `Papers.arxiv_2306_16295.IsInsideBallRolling.standardnessConstant_uniform_ge`,
  `Papers.arxiv_2306_16295.IsInsideBallRolling.standardnessConstant_uniform_eq`.

## Formalization Notes

1. In `\label{coro2}` (lines 351–354) of `arXiv:2306.16295v3`, compactness of $S$ (so
   $0 < \mu(S) < \infty$) is tacitly assumed, and the interior rolling-ball hypothesis must require
   every boundary point of $S$ to lie in a closed $r$-ball contained in $S$
   (`IsInsideBallRolling`); the literal complement formulation is examined in
   `Papers/arxiv_2306_16295/StandardnessCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### Rolling-Ball Bounds and Exact Uniform Standardness Constant -/

section RollingBallUniform

variable {d : ℕ}

private lemma bddBelow_ballRatio_image (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    BddBelow ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) :=
  ⟨0, Set.forall_mem_image.mpr fun _ _ ↦
    div_nonneg measureReal_nonneg (mul_pos (pow_pos hr d) (unitBallVol_pos d)).le⟩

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

private lemma exists_mem_frontier_norm_sub_le {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsClosed S) {x z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hz : z ∉ S) :
    ∃ y ∈ frontier S, ‖y - x‖ ≤ ‖z - x‖ := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, hy⟩ := exists_segment_mem_frontier hS hx hz
  refine ⟨(1 - t) • x + t • z, hy, ?_⟩
  have hdiff : (1 - t) • x + t • z - x = t • (z - x) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₁.le

private lemma frontier_nonempty_of_isCompact_nonempty [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hne : S.Nonempty) :
    (frontier S).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall x₀
  set M : ℝ := max R 0 + 1
  have hM_gt : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hM_pos : 0 < M := lt_of_le_of_lt (le_max_right R 0) (lt_add_one _)
  let z : EuclideanSpace ℝ (Fin d) := x₀ + M • EuclideanSpace.single 0 1
  have hz : z ∉ S := fun hzS ↦ by
    have hdist : dist z x₀ ≤ R := Metric.mem_closedBall.mp (hR hzS)
    rw [dist_eq_norm, show z - x₀ = M • EuclideanSpace.single 0 1 by simp [z],
      norm_smul, Real.norm_of_nonneg hM_pos.le, PiLp.norm_single, norm_one, mul_one] at hdist
    linarith
  obtain ⟨y, hy, -⟩ := exists_mem_frontier_norm_sub_le hS.isClosed hx₀ hz
  exact ⟨y, hy⟩

private lemma volume_pos_and_uniform_support [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S) (hne : S.Nonempty)
    (hstd : IsStandardWith S volume) :
    let ν := (volume S)⁻¹ • volume.restrict S
    0 < volume S ∧ volume S < ⊤ ∧ (volume.restrict S).support = S ∧
      IsProbabilityMeasure ν ∧ ν.support = S := by
  intro ν
  obtain ⟨_, lam, hlam, δ, hδ, h⟩ := isStandardWith_iff.mp hstd
  have hball_pos : ∀ x ∈ S, ∀ r > 0, 0 < volume (Metric.ball x r ∩ S) := fun x hx r hr ↦ by
    set ε : ℝ := min (r / 2) lam
    have hε : 0 < ε := lt_min (half_pos hr) hlam
    have hpos : 0 < ENNReal.ofReal δ * volume (Metric.closedBall x ε) := by
      rw [volume_closedBall_euclidean x hε.le]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne'
        (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hε d) (unitBallVol_pos d))).ne'
    exact hpos.trans_le ((h x hx ε hε (min_le_right _ _)).trans
      (measure_mono (Set.inter_subset_inter_left S
        (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))))))
  obtain ⟨x₀, hx₀⟩ := hne
  have hvol_pos : 0 < volume S :=
    (hball_pos x₀ hx₀ 1 zero_lt_one).trans_le (measure_mono Set.inter_subset_right)
  have hvol_lt : volume S < ⊤ := hS.measure_lt_top
  have hsupp_rest : (volume.restrict S).support = S := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · refine Measure.support_subset_of_isClosed hS.isClosed (ae_iff.mpr ?_)
      change volume.restrict S Sᶜ = 0
      rw [Measure.restrict_apply hS.isClosed.isOpen_compl.measurableSet, Set.compl_inter_self,
        measure_empty]
    · rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
      exact (hball_pos x hx r hr).trans_le
        ((Measure.restrict_apply Metric.isOpen_ball.measurableSet).symm.trans_le
          (measure_mono hsub))
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [smul_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne]⟩
  have hsupp : ν.support = S := by
    rw [Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr hvol_lt.ne), hsupp_rest]
  exact ⟨hvol_pos, hvol_lt, hsupp_rest, hprob, hsupp⟩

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

private lemma insideBallRolling_measureReal_ge [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hroll : IsInsideBallRolling S r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) {ε : ℝ} (hε₀ : 0 < ε) (hεr : ε < r / 4) :
    (1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d * (ε ^ d * unitBallVol d) ≤
      volume.real (Metric.closedBall x ε ∩ S) := by
  obtain ⟨hr, hS_cl, hballs⟩ := isInsideBallRolling_iff.mp hroll
  have hfac_pos : 0 < 1 - 2 * ε / r := by
    linarith [(div_lt_one hr).mpr (show 2 * ε < r by linarith)]
  by_cases hsub : Metric.closedBall x ε ⊆ S
  · rw [Set.inter_eq_left.mpr hsub, volume_real_closedBall_euclidean x hε₀.le]
    have hpow_le : (1 - 2 * ε / r) ^ d ≤ 1 :=
      pow_le_one₀ hfac_pos.le (sub_le_self 1 (by positivity))
    have hv : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε₀ d) (unitBallVol_pos d)
    calc (1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d * (ε ^ d * unitBallVol d)
        ≤ (1 / 2 : ℝ) * 1 * (ε ^ d * unitBallVol d) := by gcongr
      _ ≤ ε ^ d * unitBallVol d := by linarith
  · obtain ⟨x₀, hx₀B, hx₀S⟩ := Set.not_subset.mp hsub
    have hx₀_dist : ‖x₀ - x‖ ≤ ε := dist_eq_norm x₀ x ▸ Metric.mem_closedBall.mp hx₀B
    obtain ⟨τ, ⟨hτ₀, hτ₁⟩, hs_fr⟩ := exists_segment_mem_frontier hS_cl hx hx₀S
    set s : EuclideanSpace ℝ (Fin d) := (1 - τ) • x + τ • x₀
    obtain ⟨z, _, hsB, hz_sub⟩ := hballs s hs_fr
    have hs_dist : ‖s - z‖ ≤ r := dist_eq_norm s z ▸ Metric.mem_closedBall.mp hsB
    have hx₀_gt : r < ‖x₀ - z‖ := by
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
    have hsz_sq : ‖s - z‖ ^ 2 ≤ r ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hs_dist)
    have hx₀_sq : r ^ 2 ≤ ‖x₀ - z‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hr, abs_of_nonneg (norm_nonneg _)]; exact hx₀_gt.le)
    have hxx₀_sq : ‖x - x₀‖ ^ 2 ≤ ε ^ 2 := by
      rw [norm_sub_rev]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hε₀]; exact hx₀_dist)
    have hL_sq : ‖z - x‖ ^ 2 ≤ r ^ 2 + ε ^ 2 := by
      rw [norm_sub_rev]
      have hmul : α * (‖x - z‖ ^ 2 - r ^ 2) ≤ α * ε ^ 2 := by
        have h1 : 0 ≤ τ * (‖x₀ - z‖ ^ 2 - r ^ 2) := mul_nonneg hτ₀ (sub_nonneg.mpr hx₀_sq)
        have h2 : α * τ * ‖x - x₀‖ ^ 2 ≤ α * ε ^ 2 := by
          calc α * τ * ‖x - x₀‖ ^ 2 ≤ α * 1 * ε ^ 2 := by gcongr
            _ = α * ε ^ 2 := by ring
        have h3 : α * (‖x - z‖ ^ 2 - r ^ 2) + τ * (‖x₀ - z‖ ^ 2 - r ^ 2) -
            α * τ * ‖x - x₀‖ ^ 2 = ‖s - z‖ ^ 2 - (α + τ) * r ^ 2 := by rw [hconv_id]; ring
        rw [sub_add_cancel 1 τ, one_mul] at h3
        linarith
      linarith [le_of_mul_le_mul_left hmul hα_pos]
    set L : ℝ := ‖z - x‖
    have hL_gt : r / 2 < L := by
      by_contra! hL_le
      refine hsub fun y hyB ↦ hz_sub <| Metric.mem_closedBall.mpr <| by
        rw [Metric.mem_closedBall, dist_eq_norm] at hyB; rw [dist_eq_norm]
        calc ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := dist_eq_norm y z ▸ dist_triangle y x z
          _ = ‖y - x‖ + L := by rw [norm_sub_rev x z]
          _ ≤ ε + r / 2 := add_le_add hyB hL_le
          _ ≤ r := by linarith
    set t : ℝ := 2 * ε ^ 2 / r
    have ht_pos : 0 < t := by positivity
    have htε : t < ε := by dsimp [t]; rw [div_lt_iff₀ hr]; nlinarith
    have htL : t < L := lt_trans (lt_trans htε hεr) (by linarith)
    have hvol := shifted_halfBall_volume_le_target ht_pos htε htL (B := S) fun y hsq ↦ by
      refine hz_sub (Metric.mem_closedBall.mpr ?_)
      rw [dist_eq_norm]
      have hrt : r * t = 2 * ε ^ 2 := by dsimp [t]; field_simp [hr.ne']
      have hlt_r2 : (L - t) ^ 2 + (ε - t) ^ 2 < r ^ 2 := by
        have hlt1 : r * t < 2 * L * t := by nlinarith
        have hlt2 : 2 * t * (t - ε) < 0 := mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr htε)
        nlinarith [hL_sq, hrt]
      exact le_of_lt ((sq_lt_sq₀ (norm_nonneg _) hr.le).mp (hsq.trans_lt hlt_r2))
    have hεt_eq : ε - t = ε * (1 - 2 * ε / r) := by dsimp [t]; ring
    calc (1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d * (ε ^ d * unitBallVol d)
        = (1 / 2 : ℝ) * ((ε - t) ^ d * unitBallVol d) := by rw [hεt_eq, mul_pow]; ring
      _ ≤ volume.real (Metric.closedBall x ε ∩ S) := hvol

/-- Repaired first part of the rolling-ball corollary: if $S \subseteq \mathbb{R}^d$ ($d \ge 1$) is
compact and nonempty and satisfies the interior rolling-ball condition `IsInsideBallRolling S r`,
then $0 < \mu(S) < \infty$ and $\nu = \mu|_S / \mu(S)$ is a Borel probability measure with
$\mathrm{supp}(\nu) = S$, $S$ is standard with respect to $\nu$, and
$\Upsilon(S, \nu) \ge \frac{1}{2 \mu(S)}$. -/
theorem IsInsideBallRolling.standardnessConstant_uniform_ge [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hS : IsCompact S) (hne : S.Nonempty)
    (hroll : IsInsideBallRolling S r) :
    let ν := (volume S)⁻¹ • volume.restrict S
    0 < volume S ∧ volume S < ⊤ ∧ IsProbabilityMeasure ν ∧ ν.support = S ∧
      IsStandardWith S ν ∧ 1 / (2 * volume.real S) ≤ standardnessConstant S ν := by
  intro ν
  have hr : 0 < r := (isInsideBallRolling_iff.mp hroll).1
  have hstd_vol : IsStandardWith S volume := by
    refine isStandardWith_iff.mpr ⟨hS.isClosed.measurableSet, r / 8, by positivity,
      (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ d, by positivity, fun x hx ε hε hε_le ↦ ?_⟩
    have hlow := insideBallRolling_measureReal_ge hroll hx hε (by linarith)
    have h34 : (3 / 4 : ℝ) ≤ 1 - 2 * ε / r := by
      have hle : 2 * ε / r ≤ 1 / 4 := by rw [div_le_iff₀ hr]; linarith
      linarith
    have hpow : (3 / 4 : ℝ) ^ d ≤ (1 - 2 * ε / r) ^ d := pow_le_pow_left₀ (by positivity) h34 d
    have hv : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
    have hfin : volume (Metric.closedBall x ε ∩ S) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
    rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_measureReal hfin]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hv.le).trans
        hlow)
  obtain ⟨hvol_pos, hvol_lt, _, hprob, hsupp⟩ := volume_pos_and_uniform_support hS hne hstd_vol
  have hvol_real_pos : 0 < volume.real S := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hν_eval : ∀ (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      ν.real (Metric.closedBall x ε ∩ S) =
        volume.real (Metric.closedBall x ε ∩ S) / volume.real S := fun x ε ↦ by
    rw [measureReal_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply (Metric.isClosed_closedBall.measurableSet.inter
        hS.isClosed.measurableSet),
      Set.inter_assoc, Set.inter_self, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hadm : ∀ δ' : ℝ, 0 < δ' → δ' < 1 / (2 * volume.real S) →
      ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
        ENNReal.ofReal δ' * volume (Metric.closedBall x ε) ≤
          ν (Metric.closedBall x ε ∩ S) := by
    intro δ' hδ' hlt
    have hcont : Continuous (fun ε : ℝ ↦ ((1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d) / volume.real S) := by
      fun_prop
    have h0 : ((1 / 2 : ℝ) * (1 - 2 * (0 : ℝ) / r) ^ d) / volume.real S =
        1 / (2 * volume.real S) := by ring
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
      ((tendsto_order.mp (hcont.tendsto 0)).1 δ' (h0 ▸ hlt))
    refine ⟨min (η / 2) (r / 8), lt_min (half_pos hη) (by positivity), fun x hx ε hε hε_le ↦ ?_⟩
    have hε_η : ε < η := (hε_le.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
    have hε_r : ε < r / 4 := (hε_le.trans (min_le_right _ _)).trans_lt (by linarith)
    have hδ'_lt : δ' < ((1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d) / volume.real S :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; exact hε_η)
    have hv : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε d) (unitBallVol_pos d)
    have hreal_ineq : δ' * (ε ^ d * unitBallVol d) ≤ ν.real (Metric.closedBall x ε ∩ S) := by
      rw [hν_eval]
      calc δ' * (ε ^ d * unitBallVol d)
          ≤ (((1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d) / volume.real S) *
              (ε ^ d * unitBallVol d) := mul_le_mul_of_nonneg_right hδ'_lt.le hv.le
        _ = ((1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d * (ε ^ d * unitBallVol d)) / volume.real S :=
            div_mul_eq_mul_div _ _ _
        _ ≤ volume.real (Metric.closedBall x ε ∩ S) / volume.real S :=
            div_le_div_of_nonneg_right (insideBallRolling_measureReal_ge hroll hx hε hε_r)
              hvol_real_pos.le
    rw [volume_closedBall_euclidean x hε.le, ← ENNReal.ofReal_mul hδ'.le,
      ← ofReal_measureReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hreal_ineq
  obtain ⟨x₀, hx₀⟩ := hne
  have hbdd : BddAbove {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
      ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)} :=
    bddAbove_standardnessParams_of_exists ⟨x₀, hx₀, 1 / volume.real S, fun lam hlam ↦
      ⟨lam, hlam, le_rfl, by
        rw [hν_eval, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right
          ((measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne).trans_eq
            (volume_real_closedBall_euclidean x₀ hlam.le)) hvol_real_pos.le⟩⟩
  obtain ⟨lam₁, hlam₁, h₁⟩ := hadm (1 / (4 * volume.real S)) (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  refine ⟨hvol_pos, hvol_lt, hprob, hsupp,
    isStandardWith_iff.mpr ⟨hS.isClosed.measurableSet, lam₁, hlam₁,
      1 / (4 * volume.real S), by positivity, h₁⟩, ?_⟩
  rw [standardnessConstant_def]
  by_contra! hlt
  have hsup_nn : 0 ≤ standardnessConstant S ν := standardnessConstant_nonneg S ν
  rw [standardnessConstant_def] at hsup_nn
  set δ' : ℝ := (sSup {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
    ENNReal.ofReal δ * volume (Metric.closedBall x ε) ≤ ν (Metric.closedBall x ε ∩ S)} +
    1 / (2 * volume.real S)) / 2 with hδ'_def
  obtain ⟨lam', hlam', h'⟩ := hadm δ' (by linarith) (by linarith)
  linarith [le_csSup hbdd ⟨show 0 < δ' by linarith, lam', hlam', h'⟩]

/-- Repaired second part of the rolling-ball corollary: if $S \subseteq \mathbb{R}^d$ ($d \ge 1$)
is compact and nonempty and satisfies both `IsInsideBallRolling S r` and `IsOutsideRolling S r'`,
then $\nu = \mu|_S / \mu(S)$ satisfies condition `(H1)` and
$\Upsilon(S, \nu) = \frac{1}{2 \mu(S)}$. -/
theorem IsInsideBallRolling.standardnessConstant_uniform_eq [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {r r' : ℝ} (hS : IsCompact S) (hne : S.Nonempty)
    (hroll : IsInsideBallRolling S r) (hout : IsOutsideRolling S r') :
    let ν := (volume S)⁻¹ • volume.restrict S
    SatisfiesH1 ν ∧ standardnessConstant S ν = 1 / (2 * volume.real S) := by
  intro ν
  obtain ⟨hvol_pos, hvol_lt, hprob, hsupp, _, _⟩ :=
    IsInsideBallRolling.standardnessConstant_uniform_ge hS hne hroll
  have hr : 0 < r := (isInsideBallRolling_iff.mp hroll).1
  obtain ⟨_, hS_cl, hout_balls⟩ := isOutsideRolling_iff.mp hout
  have hvol_real_pos : 0 < volume.real S := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  obtain ⟨s, hs_fr⟩ := frontier_nonempty_of_isCompact_nonempty hS hne
  have hsS : s ∈ S := (frontier_subset_closure.trans hS_cl.closure_eq.subset) hs_fr
  obtain ⟨z, hz_compl, hz_inter⟩ := hout_balls s hs_fr
  have hs_mem_z : s ∈ Metric.closedBall z r' := (hz_inter.symm ▸ Set.mem_singleton s).1
  set L' : ℝ := ‖z - s‖
  have hL'_pos : 0 < L' := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hz_compl (heq ▸ hsS))
  have hL'_le : L' ≤ r' := by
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
    have hq_mem : (1 - t) • w + t • z ∈ Metric.closedBall z r' ∩ frontier S :=
      ⟨Metric.mem_closedBall.mpr (dist_eq_norm _ z ▸ hqz.le.trans hL'_le), hq_fr⟩
    rw [hz_inter, Set.mem_singleton_iff] at hq_mem
    rw [hq_mem, norm_sub_rev] at hqz
    exact lt_irrefl L' hqz
  have hν_ball : ∀ (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ),
      ν.real (Metric.closedBall x ε) =
        volume.real (Metric.closedBall x ε ∩ S) / volume.real S := fun x ε ↦ by
    rw [measureReal_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have htendsto : Tendsto (ballRatioInf S ν) (𝓝[>] 0) (𝓝 (1 / (2 * volume.real S))) := by
    let g_low : ℝ → ℝ := fun ε ↦ ((1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d) / volume.real S
    let g_upp : ℝ → ℝ := fun ε ↦ (1 - (1 / 2 : ℝ) * (1 - ε / (2 * L')) ^ d) / volume.real S
    have hlow_lim : Tendsto g_low (𝓝[>] 0) (𝓝 (1 / (2 * volume.real S))) := by
      have hc : Continuous g_low := by fun_prop
      have h0 : g_low 0 = 1 / (2 * volume.real S) := by dsimp [g_low]; ring
      exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hupp_lim : Tendsto g_upp (𝓝[>] 0) (𝓝 (1 / (2 * volume.real S))) := by
      have hc : Continuous g_upp := by fun_prop
      have h0 : g_upp 0 = 1 / (2 * volume.real S) := by dsimp [g_upp]; ring
      exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < r / 4 by positivity)] with ε ⟨hε₀, hεr⟩
      rw [ballRatioInf_def]
      refine le_csInf (hne.image _) (Set.forall_mem_image.mpr fun x hx ↦ ?_)
      have hv : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε₀ d) (unitBallVol_pos d)
      rw [hν_ball, div_div, le_div_iff₀ (mul_pos hvol_real_pos hv)]
      calc g_low ε * (volume.real S * (ε ^ d * unitBallVol d))
          = (1 / 2 : ℝ) * (1 - 2 * ε / r) ^ d * (ε ^ d * unitBallVol d) := by
            dsimp [g_low]; field_simp [hvol_real_pos.ne']
        _ ≤ volume.real (Metric.closedBall x ε ∩ S) :=
            insideBallRolling_measureReal_ge hroll hx hε₀ hεr
    · filter_upwards [Ioo_mem_nhdsGT hL'_pos] with ε ⟨hε₀, hεL⟩
      rw [ballRatioInf_def]
      refine (csInf_le (bddBelow_ballRatio_image S ν hε₀) (Set.mem_image_of_mem _ hsS)).trans ?_
      set t' : ℝ := ε ^ 2 / (2 * L')
      have ht'_pos : 0 < t' := by positivity
      have ht'ε : t' < ε := by dsimp [t']; rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hvol := shifted_halfBall_volume_le_target ht'_pos ht'ε (lt_trans ht'ε hεL)
        (B := Sᶜ) fun y hsq ↦ hball_compl <| Metric.mem_ball.mpr <| by
          rw [dist_eq_norm]
          have h2Lt : 2 * L' * t' = ε ^ 2 := by dsimp [t']; field_simp [hL'_pos.ne']
          have hlt_L2 : (L' - t') ^ 2 + (ε - t') ^ 2 < L' ^ 2 := by
            have hneg : 2 * t' * (t' - ε) < 0 :=
              mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht'ε)
            nlinarith [h2Lt]
          exact (sq_lt_sq₀ (norm_nonneg _) hL'_pos.le).mp (hsq.trans_lt hlt_L2)
      have hdisj : Disjoint (Metric.closedBall s ε ∩ S) (Metric.closedBall s ε \ S) :=
        disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      have hsum : volume.real (Metric.closedBall s ε ∩ S) +
          volume.real (Metric.closedBall s ε \ S) = ε ^ d * unitBallVol d := by
        rw [← measureReal_union hdisj (Metric.isClosed_closedBall.measurableSet.diff
          hS_cl.measurableSet)
          ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
          ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne,
          Set.inter_union_sdiff, volume_real_closedBall_euclidean s hε₀.le]
      have hεt_eq : ε - t' = ε * (1 - ε / (2 * L')) := by dsimp [t']; ring
      have hdiff_ge : (1 / 2 : ℝ) * (1 - ε / (2 * L')) ^ d * (ε ^ d * unitBallVol d) ≤
          volume.real (Metric.closedBall s ε \ S) := by
        calc (1 / 2 : ℝ) * (1 - ε / (2 * L')) ^ d * (ε ^ d * unitBallVol d)
            = (1 / 2 : ℝ) * ((ε - t') ^ d * unitBallVol d) := by rw [hεt_eq, mul_pow]; ring
          _ ≤ volume.real (Metric.closedBall s ε ∩ Sᶜ) := hvol
          _ = volume.real (Metric.closedBall s ε \ S) := rfl
      have hv : 0 < ε ^ d * unitBallVol d := mul_pos (pow_pos hε₀ d) (unitBallVol_pos d)
      rw [hν_ball, div_div, div_le_iff₀ (mul_pos hvol_real_pos hv)]
      calc volume.real (Metric.closedBall s ε ∩ S)
          ≤ (1 - (1 / 2 : ℝ) * (1 - ε / (2 * L')) ^ d) * (ε ^ d * unitBallVol d) := by linarith
        _ = g_upp ε * (volume.real S * (ε ^ d * unitBallVol d)) := by
            dsimp [g_upp]; field_simp [hvol_real_pos.ne']
  have htendsto_supp : Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0)
      (𝓝 (1 / (2 * volume.real S))) := hsupp.symm ▸ htendsto
  have hpos_target : 0 < 1 / (2 * volume.real S) := by positivity
  obtain ⟨_, hconst_supp⟩ :=
    SatisfiesH1.isStandardWith_and_standardnessConstant_eq hpos_target htendsto_supp
  rw [hsupp] at hconst_supp
  exact ⟨satisfiesH1_iff.mpr ⟨1 / (2 * volume.real S), hpos_target, htendsto_supp⟩, hconst_supp⟩

end RollingBallUniform

end Papers.arxiv_2306_16295
