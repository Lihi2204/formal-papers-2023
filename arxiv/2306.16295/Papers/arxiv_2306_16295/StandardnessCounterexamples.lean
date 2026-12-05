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

public import Papers.arxiv_2306_16295.Defs

import PaperLib.MeasureTheory.Constructions.CantorMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Support

/-!
# Counterexamples for Condition `(H1)`, Non-Convex Supports, and Literal Rolling Conditions

Sharpness counterexamples accompanying Section 3 (`\label{sec-back}`, lines 279–355) of
Cholaquidis, Moreno, and Pateiro-López, *On standardness: estimation of the standardness constant
and decidability aspects* (`arXiv:2306.16295v3`,
`arxiv_13_09_24.tex`):

- **Converse of `(H1)` (`\label{rem1}`, line 313)**: pushing the Cantor–Lebesgue measure forward
  to `EuclideanSpace ℝ (Fin 1)` yields a Borel probability measure supported on a compact subset of
  $[0, 1]$ whose support is standard with respect to $\nu$, yet whose normalized ball ratios
  diverge to $+\infty$ as $r \to 0^+$, so condition `(H1)` fails
  (`exists_isStandardWith_support_not_satisfiesH1`).
- **Non-convex compact uniform counterexample (`\label{lemgeo}`, lines 327–345)**:
  a compact non-convex set $S \subseteq \mathbb{R}$ with positive Lebesgue measure, uniform
  probability measure $\nu = \mu|_S / \mu(S)$ ($\mathrm{supp}(\nu) = S$, constant positive
  continuous density on $S$), and exact boundary ball-density limit $\mathcal{L}_{\partial S} = 1/2$
  for which condition `(H1)` fails and $\Upsilon(S, \nu) \le \frac{2}{5 \mu(S)} <
  \frac{1}{2 \mu(S)} = \min\left\{\frac{\mathcal{L}_{\partial S}}{\mu(S)}, \frac{1}{\mu(S)}\right\}$
  (`exists_isCompact_uniform_not_satisfiesH1_and_standardnessConstant_lt`).
- **Literal complement rolling-ball counterexample (`\label{coro2}`, lines 351–354)**: in every
  dimension $d \ge 1$, $S = \overline{B}(0, 1) \cup \{3 e_0\}$ is compact with $0 < \mu(S) < \infty$
  and satisfies both `IsInsideRolling S (1 / 2)` and `IsOutsideRolling S (1 / 2)`, yet for
  $\nu = \mu|_S / \mu(S)$ we have $\Upsilon(S, \nu) = 0 < \frac{1}{2 \mu(S)}$
  (`exists_isInsideRolling_uniform_standardnessConstant_lt`).

## Main declarations

- `Papers.arxiv_2306_16295.exists_isStandardWith_support_not_satisfiesH1`.
- `Papers.arxiv_2306_16295.exists_isCompact_uniform_not_satisfiesH1_and_standardnessConstant_lt`.
- `Papers.arxiv_2306_16295.exists_isInsideRolling_uniform_standardnessConstant_lt`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 3, `\label{rem1}` (lines 313–314):
  `Papers.arxiv_2306_16295.exists_isStandardWith_support_not_satisfiesH1`.
- Section 3, `\label{lemgeo}` and `\label{coro1}` (lines 327–345, proof line 651):
  `Papers.arxiv_2306_16295.exists_isCompact_uniform_not_satisfiesH1_and_standardnessConstant_lt`.
- Section 3, `\label{coro2}` (lines 351–354):
  `Papers.arxiv_2306_16295.exists_isInsideRolling_uniform_standardnessConstant_lt`.

## Formalization Notes

1. `\label{lemgeo}` (line 334, proof line 651) and `\label{coro1}` (line 344) of
   `arXiv:2306.16295v3` require geometric boundary control such as convexity of $S$; see
   `exists_isCompact_uniform_not_satisfiesH1_and_standardnessConstant_lt` and the convex repairs in
   `Papers/arxiv_2306_16295/Standardness.lean`.
2. `\label{coro2}` (lines 351–354) of `arXiv:2306.16295v3` requires compactness of $S$ and the
   interior ball condition `IsInsideBallRolling` rather than literal outside rolling of
   $\overline{S^c}$ (`IsInsideRolling`); see
   `exists_isInsideRolling_uniform_standardnessConstant_lt`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16295

open EuclideanGeometry Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Cantor-Measure Counterexample to the Converse of `(H1)` -/

section CantorCounterexample

private def euclFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := EuclideanSpace.single 0 x
  map_add' x y := by ext i; fin_cases i; simp
  map_smul' c x := by ext i; fin_cases i; simp
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' x := by simp

private lemma support_cantorMeasure_eq_cantorSet :
    TauCeti.cantorStieltjesFunction.measure.support = cantorSet := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · exact Measure.support_subset_of_isClosed isClosed_cantorSet
      (ae_iff.mpr TauCeti.cantorStieltjesFunction_measure_compl_cantorSet)
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    set r : ℝ := min ε 1
    have hr : 0 < r := lt_min hε zero_lt_one
    have hr_pos_val : 0 < ENNReal.ofReal ((1 / 2 : ℝ) * r ^ cantorDim) :=
      ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr cantorDim))
    exact hr_pos_val.trans_le ((le_cantorMeasure_ball hx hr
      ((min_le_right ε 1).trans (by norm_num))).trans
        (measure_mono ((Metric.ball_subset_ball (min_le_left ε 1)).trans hball)))

/-- The converse to the `(H1)` standardness lemma fails: pushing the Cantor–Lebesgue probability
measure forward to `EuclideanSpace ℝ (Fin 1)` yields a Borel probability measure $\nu$ supported on
a compact subset of $[0, 1]$ whose support is standard with respect to $\nu$, yet
$\inf_{x \in \mathrm{supp}(\nu)} \frac{\nu(\overline{B}(x, r))}{r \omega_1} \to +\infty$ as
$r \to 0^+$, so condition `(H1)` does not hold. -/
theorem exists_isStandardWith_support_not_satisfiesH1 :
    ∃ ν : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure ν ∧
      IsCompact ν.support ∧
      (∀ x ∈ ν.support, x 0 ∈ Set.Icc 0 1) ∧
      IsStandardWith ν.support ν ∧
      Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) atTop ∧
      ¬ SatisfiesH1 ν := by
  let μC : Measure ℝ := TauCeti.cantorStieltjesFunction.measure
  let e := euclFinOneEquiv
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := μC.map e
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply e.continuous.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have hsupp : ν.support = e '' cantorSet := by
    change (μC.map e.toHomeomorph).support = e.toHomeomorph '' cantorSet
    rw [Measure.support_map_homeomorph, support_cantorMeasure_eq_cantorSet]
  have hcomp : IsCompact ν.support := hsupp ▸ isCompact_cantorSet.image e.continuous
  have hIcc : ∀ y ∈ ν.support, y 0 ∈ Set.Icc 0 1 := by
    intro y hy; rw [hsupp] at hy; obtain ⟨x, hx, rfl⟩ := hy
    simpa [e, euclFinOneEquiv] using cantorSet_subset_unitInterval hx
  have hball_eq : ∀ (x r : ℝ),
      ν.real (Metric.closedBall (e x) r) = μC.real (Metric.closedBall x r) := fun x r ↦ by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply e.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    have hpre : e ⁻¹' Metric.closedBall (e x) r = Metric.closedBall x r := by
      ext z; simp [Metric.mem_closedBall]
    rw [hpre]
  have hstd : IsStandardWith ν.support ν := by
    rw [isStandardWith_iff_measureReal]
    refine ⟨Measure.isClosed_support.measurableSet, 1, zero_lt_one,
      (1 / 2 : ℝ) / unitBallVol 1, div_pos (by norm_num) (unitBallVol_pos 1),
      fun y hy ε hε hε₁ ↦ ?_⟩
    have hinter : ν (Metric.closedBall y ε ∩ ν.support) = ν (Metric.closedBall y ε) := by
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      have hsub : Metric.closedBall y ε ⊆ (Metric.closedBall y ε ∩ ν.support) ∪ ν.supportᶜ :=
        fun z hz ↦ by by_cases h : z ∈ ν.support <;> simp [h, hz]
      exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
        (by rw [Measure.measure_compl_support, add_zero])
    rw [measureReal_def, hinter, ← measureReal_def]
    rw [hsupp] at hy; obtain ⟨x, hx, rfl⟩ := hy
    rw [hball_eq, pow_one, div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_right₀ ε (unitBallVol_pos 1).ne']
    have hrpow : ε ≤ ε ^ cantorDim := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁ cantorDim_lt_one.le
    exact (mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans
      (cantorMeasureReal_closedBall_lower_bound hx hε (by linarith))
  have hdiv : Tendsto (ballRatioInf ν.support ν) (𝓝[>] 0) atTop := by
    have hne : ν.support.Nonempty := hsupp ▸ ⟨e 0, Set.mem_image_of_mem e zero_mem_cantorSet⟩
    have hlim_rpow : Tendsto (fun r : ℝ ↦ ((1 / 2 : ℝ) / unitBallVol 1) * r ^ (cantorDim - 1))
        (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr cantorDim_lt_one)).const_mul_atTop
        (div_pos (by norm_num) (unitBallVol_pos 1))
    refine Filter.tendsto_atTop_mono' _ ?_ hlim_rpow
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr₀, hr₁⟩
    rw [ballRatioInf_def]
    refine le_csInf (hne.image _) (Set.forall_mem_image.mpr fun y hy ↦ ?_)
    rw [hsupp] at hy; obtain ⟨x, hx, rfl⟩ := hy
    rw [hball_eq, pow_one]
    have hlow := cantorMeasureReal_closedBall_lower_bound hx hr₀ (by linarith)
    refine le_trans (le_of_eq ?_)
      (div_le_div_of_nonneg_right hlow (mul_pos hr₀ (unitBallVol_pos 1)).le)
    rw [Real.rpow_sub hr₀, Real.rpow_one]
    field_simp [(unitBallVol_pos 1).ne', hr₀.ne']
  exact ⟨ν, hprob, hcomp, hIcc, hstd, hdiv, fun hH1 ↦ by
    obtain ⟨δ, _, hlim⟩ := satisfiesH1_iff.mp hH1
    exact not_tendsto_nhds_of_tendsto_atTop hdiv δ hlim⟩

end CantorCounterexample

/-! ### 2. Compact Non-Convex Counterexample for Continuous and Uniform Densities -/

section NonConvexUniformCounterexample

private def gapCenter (k : ℕ) : ℝ := ((4 : ℝ) ^ (k + 1))⁻¹

private def gapScale (k : ℕ) : ℝ := ((64 : ℝ) ^ (k + 1))⁻¹

private def gapPair (k : ℕ) : Set ℝ :=
  Set.Ioo (gapCenter k - gapScale k) (gapCenter k - (2 / 5) * gapScale k) ∪
    Set.Ioo (gapCenter k + (2 / 5) * gapScale k) (gapCenter k + gapScale k)

private def doubleGapSet : Set ℝ := Set.Icc (-1 : ℝ) 2 \ ⋃ k : ℕ, gapPair k

private lemma gapCenter_pos (k : ℕ) : 0 < gapCenter k := by unfold gapCenter; positivity

private lemma gapScale_pos (k : ℕ) : 0 < gapScale k := by unfold gapScale; positivity

private lemma gapScale_le_div_sixteen_gapCenter (k : ℕ) :
    gapScale k ≤ (1 / 16 : ℝ) * gapCenter k := by
  unfold gapScale gapCenter
  have h64 : (64 : ℝ) ^ (k + 1) = (16 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
    rw [← mul_pow]; norm_num
  rw [h64, mul_inv, one_div]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (by positivity)
  calc (16 : ℝ) = (16 : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (16 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)

private lemma gapCenter_succ (k : ℕ) : gapCenter (k + 1) = (1 / 4 : ℝ) * gapCenter k := by
  unfold gapCenter; rw [pow_succ', mul_inv]; ring

private lemma gapScale_succ (k : ℕ) : gapScale (k + 1) = (1 / 64 : ℝ) * gapScale k := by
  unfold gapScale; rw [pow_succ', mul_inv]; ring

private lemma gap_sep_ineqs (k : ℕ) :
    gapCenter (k + 1) + 3 * gapScale (k + 1) < gapCenter k - 3 * gapScale k ∧
      2 * gapScale k < (gapCenter k - gapScale k) - (gapCenter (k + 1) + gapScale (k + 1)) := by
  have hc := gapCenter_pos k
  have hs := gapScale_pos k
  have hsc := gapScale_le_div_sixteen_gapCenter k
  rw [gapCenter_succ, gapScale_succ]
  exact ⟨by linarith, by linarith⟩

private lemma gap_right_strictAnti : StrictAnti (fun k ↦ gapCenter k + gapScale k) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    have h := (gap_sep_ineqs k).1
    linarith [gapScale_pos k, gapScale_pos (k + 1)]

private lemma gap_left_strictAnti : StrictAnti (fun k ↦ gapCenter k - gapScale k) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    have h := (gap_sep_ineqs k).1
    linarith [gapScale_pos k, gapScale_pos (k + 1)]

private lemma gapPair_subset_Ioo (k : ℕ) :
    gapPair k ⊆ Set.Ioo (gapCenter k - gapScale k) (gapCenter k + gapScale k) := by
  intro x hx
  have hs := gapScale_pos k
  rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma gapCenter_sub_gapScale_pos (k : ℕ) : 0 < gapCenter k - gapScale k := by
  linarith [gapCenter_pos k, gapScale_le_div_sixteen_gapCenter k]

private lemma gapCenter_add_gapScale_lt_half (k : ℕ) : gapCenter k + gapScale k < 1 / 2 := by
  have hle : gapCenter k + gapScale k ≤ gapCenter 0 + gapScale 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_rfl
    · exact (gap_right_strictAnti hk).le
  have h0 : gapCenter 0 + gapScale 0 = 17 / 64 := by unfold gapCenter gapScale; norm_num
  linarith

private lemma subintervals_subset_doubleGapSet :
    Set.Icc (-1 : ℝ) 0 ⊆ doubleGapSet ∧
    Set.Icc (gapCenter 0 + gapScale 0) 2 ⊆ doubleGapSet ∧
    (∀ k : ℕ, Set.Icc (gapCenter (k + 1) + gapScale (k + 1)) (gapCenter k - gapScale k) ⊆
      doubleGapSet) ∧
    (∀ k : ℕ, Set.Icc (gapCenter k - (2 / 5) * gapScale k)
      (gapCenter k + (2 / 5) * gapScale k) ⊆ doubleGapSet) := by
  refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · intro x ⟨hx₁, hx₂⟩
    refine ⟨⟨hx₁, by linarith⟩, Set.mem_iUnion.not.mpr fun ⟨m, hm⟩ ↦ ?_⟩
    linarith [(gapPair_subset_Ioo m hm).1, gapCenter_sub_gapScale_pos m]
  · intro x ⟨hx₁, hx₂⟩
    refine ⟨⟨by linarith [gapCenter_sub_gapScale_pos 0, gapScale_pos 0], hx₂⟩,
      Set.mem_iUnion.not.mpr fun ⟨m, hm⟩ ↦ ?_⟩
    have hm_ub : gapCenter m + gapScale m ≤ gapCenter 0 + gapScale 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact le_rfl
      · exact (gap_right_strictAnti hpos).le
    linarith [(gapPair_subset_Ioo m hm).2]
  · intro x ⟨hx₁, hx₂⟩
    refine ⟨⟨by linarith [gapCenter_sub_gapScale_pos (k + 1), gapScale_pos (k + 1)],
      by linarith [gapCenter_add_gapScale_lt_half k, gapScale_pos k]⟩,
      Set.mem_iUnion.not.mpr fun ⟨m, hm⟩ ↦ ?_⟩
    have hmI := gapPair_subset_Ioo m hm
    rcases le_or_gt m k with hmk | hmk
    · have hle : gapCenter k - gapScale k ≤ gapCenter m - gapScale m :=
        hmk.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (gap_left_strictAnti hlt).le
      linarith [hmI.1]
    · have hle : gapCenter m + gapScale m ≤ gapCenter (k + 1) + gapScale (k + 1) :=
        (Nat.succ_le_of_lt hmk).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
          fun hlt ↦ (gap_right_strictAnti hlt).le
      linarith [hmI.2]
  · intro x ⟨hx₁, hx₂⟩
    refine ⟨⟨by linarith [gapCenter_sub_gapScale_pos k, gapScale_pos k],
      by linarith [gapCenter_add_gapScale_lt_half k, gapScale_pos k]⟩,
      Set.mem_iUnion.not.mpr fun ⟨m, hm⟩ ↦ ?_⟩
    rcases eq_or_ne m k with rfl | hne
    · rcases hm with ⟨_, h₂⟩ | ⟨h₁, _⟩ <;> linarith
    · have hmI := gapPair_subset_Ioo m hm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsep := (gap_sep_ineqs m).1
        have hle : gapCenter k + gapScale k ≤ gapCenter (m + 1) + gapScale (m + 1) :=
          (Nat.succ_le_of_lt hlt).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
            fun h' ↦ (gap_right_strictAnti h' ).le
        linarith [hmI.1, gapScale_pos k, gapScale_pos (m + 1), gapScale_pos m]
      · have hsep := (gap_sep_ineqs k).1
        have hle : gapCenter m + gapScale m ≤ gapCenter (k + 1) + gapScale (k + 1) :=
          (Nat.succ_le_of_lt hgt).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
            fun h' ↦ (gap_right_strictAnti h').le
        linarith [hmI.2, gapScale_pos k, gapScale_pos (k + 1)]

private lemma mem_doubleGapSet_interval_decomp {x : ℝ} (hx : x ∈ doubleGapSet) :
    x ∈ Set.Icc (-1 : ℝ) 0 ∨
    x ∈ Set.Icc (gapCenter 0 + gapScale 0) 2 ∨
    (∃ k : ℕ, x ∈ Set.Icc (gapCenter (k + 1) + gapScale (k + 1)) (gapCenter k - gapScale k)) ∨
    (∃ k : ℕ, x ∈ Set.Icc (gapCenter k - (2 / 5) * gapScale k)
      (gapCenter k + (2 / 5) * gapScale k)) := by
  classical
  obtain ⟨⟨hx₁, hx₂⟩, hx_not_gap⟩ := hx
  by_cases hle0 : x ≤ 0
  · exact Or.inl ⟨hx₁, hle0⟩
  push Not at hle0
  by_cases hge0 : gapCenter 0 + gapScale 0 ≤ x
  · exact Or.inr (Or.inl ⟨hge0, hx₂⟩)
  push Not at hge0
  have hex : ∃ k : ℕ, gapCenter k - gapScale k ≤ x := by
    have hlim : Tendsto (fun k : ℕ ↦ ((4 : ℝ) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (4 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).2 x hle0).exists
    exact ⟨k, (sub_le_self _ (gapScale_pos k).le).trans hk.le⟩
  set k := Nat.find hex
  have hk_le : gapCenter k - gapScale k ≤ x := Nat.find_spec hex
  by_cases hk_upper : x ≤ gapCenter k + gapScale k
  · have hnot_k : x ∉ gapPair k := fun hm ↦ hx_not_gap (Set.mem_iUnion.mpr ⟨k, hm⟩)
    rcases eq_or_lt_of_le hk_le with heq | hgt_left
    · refine Or.inr (Or.inr (Or.inl ⟨k, ?_, heq.symm.le⟩))
      have hsep := (gap_sep_ineqs k).1
      linarith [gapScale_pos k, gapScale_pos (k + 1)]
    rcases eq_or_lt_of_le hk_upper with heq | hlt_right
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h0 ↦ by
        rw [h0] at heq; linarith
      rw [Nat.succ_eq_add_one] at hj
      rw [hj] at heq
      refine Or.inr (Or.inr (Or.inl ⟨j, heq.symm.le, ?_⟩))
      have hsep := (gap_sep_ineqs j).1
      linarith [gapScale_pos j, gapScale_pos (j + 1)]
    refine Or.inr (Or.inr (Or.inr ⟨k, ?_, ?_⟩))
    · by_contra! hlt; exact hnot_k (Or.inl ⟨hgt_left, hlt⟩)
    · by_contra! hgt; exact hnot_k (Or.inr ⟨hgt, hlt_right⟩)
  · push Not at hk_upper
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) fun h0 ↦ by
      rw [h0] at hk_upper; linarith
    rw [Nat.succ_eq_add_one] at hj
    have hlt_prev : x < gapCenter j - gapScale j :=
      not_le.mp (Nat.find_min hex (by omega))
    exact Or.inr (Or.inr (Or.inl ⟨j, by rw [← hj]; exact hk_upper.le, hlt_prev.le⟩))

private lemma isClosed_doubleGapSet : IsClosed doubleGapSet :=
  isClosed_Icc.sdiff (isOpen_iUnion fun _ ↦ isOpen_Ioo.union isOpen_Ioo)

private lemma frontier_doubleGapSet_subset :
    frontier doubleGapSet ⊆ ({-1, 2, 0} : Set ℝ) ∪
      ⋃ k : ℕ, {gapCenter k - gapScale k, gapCenter k - (2 / 5) * gapScale k,
        gapCenter k + (2 / 5) * gapScale k, gapCenter k + gapScale k} := by
  intro y hy
  have hy_mem : y ∈ doubleGapSet :=
    (frontier_subset_closure.trans isClosed_doubleGapSet.closure_eq.subset) hy
  have hy_not_int : y ∉ interior doubleGapSet := hy.2
  have hsub := subintervals_subset_doubleGapSet
  have not_in_Ioo : ∀ {a b : ℝ}, Set.Icc a b ⊆ doubleGapSet → y ∉ Set.Ioo a b := fun hAB hyI ↦
    hy_not_int (interior_mono hAB (by rwa [interior_Icc]))
  rcases mem_doubleGapSet_interval_decomp hy_mem with h1 | h2 | ⟨k, hk⟩ | ⟨k, hk⟩
  · rcases eq_or_lt_of_le h1.1 with rfl | hgt
    · exact Or.inl (by simp)
    rcases eq_or_lt_of_le h1.2 with rfl | hlt
    · exact Or.inl (by simp)
    exact absurd ⟨hgt, hlt⟩ (not_in_Ioo hsub.1)
  · rcases eq_or_lt_of_le h2.1 with heq | hgt
    · exact Or.inr (Set.mem_iUnion.mpr ⟨0, by simp [heq.symm]⟩)
    rcases eq_or_lt_of_le h2.2 with rfl | hlt
    · exact Or.inl (by simp)
    exact absurd ⟨hgt, hlt⟩ (not_in_Ioo hsub.2.1)
  · rcases eq_or_lt_of_le hk.1 with heq | hgt
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k + 1, by simp [heq.symm]⟩)
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k, by simp⟩)
    exact absurd ⟨hgt, hlt⟩ (not_in_Ioo (hsub.2.2.1 k))
  · rcases eq_or_lt_of_le hk.1 with rfl | hgt
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k, by simp⟩)
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k, by simp⟩)
    exact absurd ⟨hgt, hlt⟩ (not_in_Ioo (hsub.2.2.2 k))

private lemma neg_one_mem_frontier_doubleGapSet : (-1 : ℝ) ∈ frontier doubleGapSet := by
  rw [frontier_eq_closure_inter_closure, isClosed_doubleGapSet.closure_eq]
  refine ⟨subintervals_subset_doubleGapSet.1 ⟨le_rfl, by norm_num⟩,
    Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨-1 - ε / 2, fun hm ↦ by linarith [hm.1.1], ?_⟩⟩
  rw [Real.dist_eq, show (-1 : ℝ) - (-1 - ε / 2) = ε / 2 by ring, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private lemma tail_gapPair_volume_le (m₀ : ℕ) :
    volume (⋃ j : ℕ, gapPair (j + m₀)) ≤ ENNReal.ofReal (2 * gapScale m₀) := by
  have hsingle : ∀ m : ℕ, volume (gapPair m) ≤ ENNReal.ofReal ((6 / 5 : ℝ) * gapScale m) :=
    fun m ↦ by
      calc volume (gapPair m)
          ≤ volume (Set.Ioo (gapCenter m - gapScale m) (gapCenter m - (2 / 5) * gapScale m)) +
              volume (Set.Ioo (gapCenter m + (2 / 5) * gapScale m) (gapCenter m + gapScale m)) :=
            measure_union_le _ _
        _ = ENNReal.ofReal ((6 / 5 : ℝ) * gapScale m) := by
            rw [Real.volume_Ioo, Real.volume_Ioo,
              ← ENNReal.ofReal_add (by linarith [gapScale_pos m]) (by linarith [gapScale_pos m])]
            congr 1; ring
  have hshift : ∀ j : ℕ, gapScale (j + m₀) = gapScale m₀ * ((64 : ℝ)⁻¹) ^ j := fun j ↦ by
    unfold gapScale
    rw [show j + m₀ + 1 = (m₀ + 1) + j by omega, pow_add, mul_inv, inv_pow]
  have hhasSum : HasSum (fun j : ℕ ↦ (6 / 5 : ℝ) * gapScale (j + m₀))
      ((6 / 5 : ℝ) * gapScale m₀ * (1 - (64 : ℝ)⁻¹)⁻¹) := by
    simp_rw [hshift, ← mul_assoc]
    exact (hasSum_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  calc volume (⋃ j : ℕ, gapPair (j + m₀))
      ≤ ∑' j : ℕ, volume (gapPair (j + m₀)) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((6 / 5 : ℝ) * gapScale (j + m₀)) :=
        tsum_le_tsum fun j ↦ hsingle (j + m₀)
    _ = ENNReal.ofReal ((6 / 5 : ℝ) * gapScale m₀ * (1 - (64 : ℝ)⁻¹)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j ↦ mul_nonneg (by norm_num) (gapScale_pos (j + m₀)).le) hhasSum.summable,
          hhasSum.tsum_eq]
    _ ≤ ENNReal.ofReal (2 * gapScale m₀) :=
        ENNReal.ofReal_le_ofReal (by norm_num; linarith [gapScale_pos m₀])

private lemma volume_Icc_inter_doubleGapSet_ge_of_cutoff {L R : ℝ} (hL : -1 ≤ L) (hR : R ≤ 2)
    (m₀ : ℕ) (hcut : ∀ m < m₀, R ≤ gapCenter m - gapScale m) :
    ENNReal.ofReal ((R - L) - 2 * gapScale m₀) ≤ volume (Set.Icc L R ∩ doubleGapSet) := by
  have hcov : Set.Icc L R ⊆ (Set.Icc L R ∩ doubleGapSet) ∪ ⋃ j : ℕ, gapPair (j + m₀) := by
    intro x hx
    by_cases hxS : x ∈ doubleGapSet
    · exact Or.inl ⟨hx, hxS⟩
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hxIcc : x ∈ Set.Icc (-1 : ℝ) 2 := ⟨hL.trans hx.1, hx.2.trans hR⟩
      have hxG : x ∈ ⋃ m : ℕ, gapPair m := by
        by_contra hnot; exact hxS ⟨hxIcc, hnot⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxG
      have hm_ge : m₀ ≤ m := by
        by_contra! hlt
        linarith [(gapPair_subset_Ioo m hm).1, hcut m hlt, hx.2]
      exact ⟨m - m₀, by rwa [Nat.sub_add_cancel hm_ge]⟩
  have hle : ENNReal.ofReal (R - L) ≤
      volume (Set.Icc L R ∩ doubleGapSet) + ENNReal.ofReal (2 * gapScale m₀) := by
    calc ENNReal.ofReal (R - L)
        = volume (Set.Icc L R) := Real.volume_Icc.symm
      _ ≤ volume (Set.Icc L R ∩ doubleGapSet) + volume (⋃ j : ℕ, gapPair (j + m₀)) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ volume (Set.Icc L R ∩ doubleGapSet) + ENNReal.ofReal (2 * gapScale m₀) :=
          add_le_add_right (tail_gapPair_volume_le m₀) _
  by_cases hpos : 0 ≤ (R - L) - 2 * gapScale m₀
  · have hsplit : ENNReal.ofReal (R - L) =
        ENNReal.ofReal ((R - L) - 2 * gapScale m₀) + ENNReal.ofReal (2 * gapScale m₀) := by
      rw [← ENNReal.ofReal_add hpos (mul_nonneg zero_le_two (gapScale_pos m₀).le), sub_add_cancel]
    rw [hsplit] at hle
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hle
  · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp hpos))]
    exact zero_le

private lemma volume_Icc_inter_ge_of_mem_subinterval {a b x r : ℝ}
    (hsub : Set.Icc a b ⊆ doubleGapSet) (hx : x ∈ Set.Icc a b) (hr : 0 ≤ r) (hlen : r ≤ b - a) :
    ENNReal.ofReal r ≤ volume (Set.Icc (x - r) (x + r) ∩ doubleGapSet) := by
  have hinter : Set.Icc (max (x - r) a) (min (x + r) b) ⊆
      Set.Icc (x - r) (x + r) ∩ doubleGapSet := fun z ⟨hz₁, hz₂⟩ ↦
    ⟨⟨(le_max_left _ _).trans hz₁, hz₂.trans (min_le_left _ _)⟩,
      hsub ⟨(le_max_right _ _).trans hz₁, hz₂.trans (min_le_right _ _)⟩⟩
  refine le_trans ?_ (measure_mono hinter)
  rw [Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total (x - r) a with h₁ | h₁ <;> rcases le_total (x + r) b with h₂ | h₂
  · rw [max_eq_right h₁, min_eq_left h₂]; linarith [hx.1]
  · rw [max_eq_right h₁, min_eq_right h₂]; exact hlen
  · rw [max_eq_left h₁, min_eq_left h₂]; linarith
  · rw [max_eq_left h₁, min_eq_right h₂]; linarith [hx.2]

private lemma frontier_ball_volume_ge {y r : ℝ} (hy : y ∈ frontier doubleGapSet)
    (hr₀ : 0 < r) (hr_half : r ≤ 1 / 2) :
    ENNReal.ofReal r ≤ volume (Set.Icc (y - r) (y + r) ∩ doubleGapSet) := by
  have hsub := subintervals_subset_doubleGapSet
  rcases frontier_doubleGapSet_subset hy with hy0 | hyk
  · rcases hy0 with rfl | rfl | rfl
    · exact volume_Icc_inter_ge_of_mem_subinterval hsub.1 ⟨le_rfl, by norm_num⟩ hr₀.le
        (by linarith)
    · exact volume_Icc_inter_ge_of_mem_subinterval hsub.2.1
        ⟨by linarith [gapCenter_add_gapScale_lt_half 0], le_rfl⟩ hr₀.le
        (by linarith [gapCenter_add_gapScale_lt_half 0])
    · exact volume_Icc_inter_ge_of_mem_subinterval hsub.1 ⟨by norm_num, le_rfl⟩ hr₀.le
        (by linarith)
  · obtain ⟨k, hy_end⟩ := Set.mem_iUnion.mp hyk
    have hy_in_I : y ∈ Set.Icc (gapCenter k - gapScale k) (gapCenter k + gapScale k) := by
      have hs := gapScale_pos k
      rcases hy_end with rfl | rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    by_cases hr_small : r < 2 * gapScale k
    · have hs := gapScale_pos k
      have hleft_sub : Set.Icc (gapCenter k - 3 * gapScale k) (gapCenter k - gapScale k) ⊆
          doubleGapSet :=
        (Set.Icc_subset_Icc (by linarith [(gap_sep_ineqs k).1, gapScale_pos (k + 1)]) le_rfl).trans
          (hsub.2.2.1 k)
      have hright_sub : Set.Icc (gapCenter k + gapScale k) (gapCenter k + 3 * gapScale k) ⊆
          doubleGapSet := by
        rcases k with _ | j
        · exact (Set.Icc_subset_Icc le_rfl (by unfold gapCenter gapScale; norm_num)).trans hsub.2.1
        · exact (Set.Icc_subset_Icc le_rfl
            (by linarith [(gap_sep_ineqs j).1, gapScale_pos j])).trans (hsub.2.2.1 j)
      rcases hy_end with rfl | rfl | rfl | rfl
      · exact volume_Icc_inter_ge_of_mem_subinterval hleft_sub ⟨by linarith, le_rfl⟩ hr₀.le
          (by linarith)
      · by_cases hr_mid : r ≤ (4 / 5) * gapScale k
        · exact volume_Icc_inter_ge_of_mem_subinterval (hsub.2.2.2 k) ⟨le_rfl, by linarith⟩
            hr₀.le (by linarith)
        · push Not at hr_mid
          set A := Set.Icc (gapCenter k - (2 / 5) * gapScale k - r) (gapCenter k - gapScale k)
          set B := Set.Icc (gapCenter k - (2 / 5) * gapScale k) (gapCenter k + (2 / 5) * gapScale k)
          have hAB_sub : A ∪ B ⊆ Set.Icc (gapCenter k - (2 / 5) * gapScale k - r)
              (gapCenter k - (2 / 5) * gapScale k + r) ∩ doubleGapSet := by
            rintro z (hzA | hzB)
            · exact ⟨⟨hzA.1, by linarith [hzA.2]⟩,
                hleft_sub ⟨by linarith [hzA.1], hzA.2⟩⟩
            · exact ⟨⟨by linarith [hzB.1], by linarith [hzB.2]⟩, hsub.2.2.2 k hzB⟩
          have hdisj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦ by
            linarith [hzA.2, hzB.1]
          refine le_trans ?_ (measure_mono hAB_sub)
          rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · by_cases hr_mid : r ≤ (4 / 5) * gapScale k
        · exact volume_Icc_inter_ge_of_mem_subinterval (hsub.2.2.2 k) ⟨by linarith, le_rfl⟩
            hr₀.le (by linarith)
        · push Not at hr_mid
          set A := Set.Icc (gapCenter k - (2 / 5) * gapScale k) (gapCenter k + (2 / 5) * gapScale k)
          set B := Set.Icc (gapCenter k + gapScale k) (gapCenter k + (2 / 5) * gapScale k + r)
          have hAB_sub : A ∪ B ⊆ Set.Icc (gapCenter k + (2 / 5) * gapScale k - r)
              (gapCenter k + (2 / 5) * gapScale k + r) ∩ doubleGapSet := by
            rintro z (hzA | hzB)
            · exact ⟨⟨by linarith [hzA.1], by linarith [hzA.2]⟩, hsub.2.2.2 k hzA⟩
            · exact ⟨⟨by linarith [hzB.1], hzB.2⟩,
                hright_sub ⟨hzB.1, by linarith [hzB.2]⟩⟩
          have hdisj : Disjoint A B := Set.disjoint_left.mpr fun z hzA hzB ↦ by
            linarith [hzA.2, hzB.1]
          refine le_trans ?_ (measure_mono hAB_sub)
          rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · exact volume_Icc_inter_ge_of_mem_subinterval hright_sub ⟨le_rfl, by linarith⟩ hr₀.le
          (by linarith)
    · push Not at hr_small
      classical
      have hL_ge : -1 ≤ y - r := by linarith [hy_in_I.1, gapCenter_sub_gapScale_pos k]
      have hR_le : y + r ≤ 2 := by linarith [hy_in_I.2, gapCenter_add_gapScale_lt_half k]
      by_cases hall : ∀ m < k, y + r ≤ gapCenter m - gapScale m
      · refine le_trans ?_ (volume_Icc_inter_doubleGapSet_ge_of_cutoff hL_ge hR_le k hall)
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · push Not at hall
        have hex_m : ∃ m : ℕ, m < k ∧ gapCenter m - gapScale m < y + r := hall
        set m₀ := Nat.find hex_m
        obtain ⟨hm₀_lt, hm₀_gt⟩ := Nat.find_spec hex_m
        have hcut : ∀ m < m₀, y + r ≤ gapCenter m - gapScale m := fun m hm ↦
          not_lt.mp fun hgt ↦ Nat.find_min hex_m hm ⟨hm.trans hm₀_lt, hgt⟩
        have hy_le_m0 : y ≤ gapCenter (m₀ + 1) + gapScale (m₀ + 1) := by
          have hle : gapCenter k + gapScale k ≤ gapCenter (m₀ + 1) + gapScale (m₀ + 1) :=
            (Nat.succ_le_of_lt hm₀_lt).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
              fun hlt ↦ (gap_right_strictAnti hlt).le
          exact hy_in_I.2.trans hle
        have hr_gt_2s : 2 * gapScale m₀ < r := by
          linarith [(gap_sep_ineqs m₀).2]
        refine le_trans ?_ (volume_Icc_inter_doubleGapSet_ge_of_cutoff hL_ge hR_le m₀ hcut)
        exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma eight_scale_ball_volume_ge (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ doubleGapSet) :
    ENNReal.ofReal (8 * gapScale k) ≤
      volume (Set.Icc (x - 8 * gapScale k) (x + 8 * gapScale k) ∩ doubleGapSet) := by
  set r : ℝ := 8 * gapScale k
  have hr₀ : 0 < r := mul_pos (by norm_num) (gapScale_pos k)
  have hs_le0 : gapScale k ≤ (1 / 64 : ℝ) * gapScale 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.one_add, gapScale_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold gapScale
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le j)))
  have hr_small : r ≤ 1 / 512 := by
    dsimp [r]; unfold gapScale at hs_le0 ⊢; linarith
  have hsub := subintervals_subset_doubleGapSet
  rcases mem_doubleGapSet_interval_decomp hx with h1 | h2 | ⟨m, hm⟩ | ⟨m, hm⟩
  · exact volume_Icc_inter_ge_of_mem_subinterval hsub.1 h1 hr₀.le (by linarith)
  · exact volume_Icc_inter_ge_of_mem_subinterval hsub.2.1 h2 hr₀.le
      (by linarith [gapCenter_add_gapScale_lt_half 0])
  · rcases lt_or_ge m k with hmk | hmk
    · have hsm : 64 * gapScale k ≤ gapScale m := by
        have hstep : gapScale k ≤ gapScale (m + 1) :=
          (Nat.succ_le_of_lt hmk).eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ by
            unfold gapScale
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [gapScale_succ] at hstep; linarith
      exact volume_Icc_inter_ge_of_mem_subinterval (hsub.2.2.1 m) hm hr₀.le
        (by dsimp [r]; linarith [(gap_sep_ineqs m).2])
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
      have hx_ub : x ≤ gapCenter (j + 1) - gapScale (j + 1) :=
        hm.2.trans ((hmk.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (gap_left_strictAnti hlt).le))
      have hcut : ∀ i < j + 1, x + r ≤ gapCenter i - gapScale i := fun i hi ↦ by
        have hle : gapCenter j - gapScale j ≤ gapCenter i - gapScale i :=
          (Nat.le_of_lt_succ hi).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
            fun hlt ↦ (gap_left_strictAnti hlt).le
        have hsucc := gapScale_succ j
        dsimp [r]
        linarith [(gap_sep_ineqs j).1, gapScale_pos j]
      have hL : -1 ≤ x - r := by
        linarith [hm.1, gapCenter_sub_gapScale_pos (m + 1), gapScale_pos (m + 1)]
      have hR : x + r ≤ 2 := by linarith [hx_ub, gapCenter_add_gapScale_lt_half (j + 1)]
      refine le_trans ?_ (volume_Icc_inter_doubleGapSet_ge_of_cutoff hL hR (j + 1) hcut)
      exact ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith [gapScale_pos (j + 1)])
  · rcases lt_or_ge m k with hmk | hmk
    · have hsm : 64 * gapScale k ≤ gapScale m := by
        have hstep : gapScale k ≤ gapScale (m + 1) :=
          (Nat.succ_le_of_lt hmk).eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ by
            unfold gapScale
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [gapScale_succ] at hstep; linarith
      exact volume_Icc_inter_ge_of_mem_subinterval (hsub.2.2.2 m) hm hr₀.le
        (by dsimp [r]; linarith)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
      have hx_ub : x ≤ gapCenter (j + 1) + gapScale (j + 1) :=
        (hm.2.trans (by linarith [gapScale_pos m])).trans
          (hmk.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (gap_right_strictAnti hlt).le)
      have hcut : ∀ i < j + 1, x + r ≤ gapCenter i - gapScale i := fun i hi ↦ by
        have hle : gapCenter j - gapScale j ≤ gapCenter i - gapScale i :=
          (Nat.le_of_lt_succ hi).eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
            fun hlt ↦ (gap_left_strictAnti hlt).le
        have hsucc := gapScale_succ j
        dsimp [r]
        linarith [(gap_sep_ineqs j).1, gapScale_pos j]
      have hL : -1 ≤ x - r := by linarith [hm.1, gapCenter_sub_gapScale_pos m, gapScale_pos m]
      have hR : x + r ≤ 2 := by linarith [hx_ub, gapCenter_add_gapScale_lt_half (j + 1)]
      refine le_trans ?_ (volume_Icc_inter_doubleGapSet_ge_of_cutoff hL hR (j + 1) hcut)
      exact ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith [gapScale_pos (j + 1)])

private lemma neck_ball_volume_eq (k : ℕ) :
    volume (Set.Icc (gapCenter k - gapScale k) (gapCenter k + gapScale k) ∩ doubleGapSet) =
      ENNReal.ofReal ((4 / 5 : ℝ) * gapScale k) := by
  have hs := gapScale_pos k
  have hmid := subintervals_subset_doubleGapSet.2.2.2 k
  have hsub_union : Set.Icc (gapCenter k - gapScale k) (gapCenter k + gapScale k) ∩ doubleGapSet ⊆
      Set.Icc (gapCenter k - (2 / 5) * gapScale k) (gapCenter k + (2 / 5) * gapScale k) ∪
        ({gapCenter k - gapScale k} ∪ {gapCenter k + gapScale k}) := by
    rintro x ⟨⟨hx₁, hx₂⟩, hxS⟩
    have hnot_k : x ∉ gapPair k := fun hm ↦ hxS.2 (Set.mem_iUnion.mpr ⟨k, hm⟩)
    rcases eq_or_lt_of_le hx₁ with rfl | hgt
    · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le hx₂ with rfl | hlt
    · exact Or.inr (Or.inr rfl)
    refine Or.inl ⟨?_, ?_⟩
    · by_contra! h; exact hnot_k (Or.inl ⟨hgt, h⟩)
    · by_contra! h; exact hnot_k (Or.inr ⟨h, hlt⟩)
  refine le_antisymm ?_ ?_
  · calc volume (Set.Icc (gapCenter k - gapScale k) (gapCenter k + gapScale k) ∩ doubleGapSet)
        ≤ volume (Set.Icc (gapCenter k - (2 / 5) * gapScale k)
            (gapCenter k + (2 / 5) * gapScale k)) +
          (volume {gapCenter k - gapScale k} + volume {gapCenter k + gapScale k}) :=
          (measure_mono hsub_union).trans
            ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
      _ = ENNReal.ofReal ((4 / 5 : ℝ) * gapScale k) := by
          rw [Real.volume_Icc, measure_singleton, measure_singleton, add_zero, add_zero]
          congr 1; ring
  · have hinc : Set.Icc (gapCenter k - (2 / 5) * gapScale k)
        (gapCenter k + (2 / 5) * gapScale k) ⊆
        Set.Icc (gapCenter k - gapScale k) (gapCenter k + gapScale k) ∩ doubleGapSet :=
      fun x hx ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hmid hx⟩
    calc ENNReal.ofReal ((4 / 5 : ℝ) * gapScale k)
        = volume (Set.Icc (gapCenter k - (2 / 5) * gapScale k)
            (gapCenter k + (2 / 5) * gapScale k)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ volume (Set.Icc (gapCenter k - gapScale k) (gapCenter k + gapScale k) ∩ doubleGapSet) :=
          measure_mono hinc

private lemma volume_image_euclFinOneEquiv {A : Set ℝ} (hA : MeasurableSet A) :
    volume (euclFinOneEquiv '' A) = volume A := by
  have hpre : euclFinOneEquiv '' A = euclFinOneEquiv.symm ⁻¹' A := by
    ext v
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ by simpa using hx,
      fun hv ↦ ⟨euclFinOneEquiv.symm v, hv, euclFinOneEquiv.apply_symm_apply v⟩⟩
  rw [hpre, ← Measure.map_apply euclFinOneEquiv.symm.continuous.measurable hA,
    euclFinOneEquiv.symm.measurePreserving.map_eq]

private lemma euclFinOneEquiv_image_closedBall (x r : ℝ) :
    euclFinOneEquiv '' Metric.closedBall x r = Metric.closedBall (euclFinOneEquiv x) r := by
  ext v
  refine ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ by simpa using hz,
    fun hv ↦ ⟨euclFinOneEquiv.symm v, ?_, euclFinOneEquiv.apply_symm_apply v⟩⟩
  have hd : dist (euclFinOneEquiv.symm v) x = dist v (euclFinOneEquiv x) := by
    rw [← euclFinOneEquiv.dist_map (euclFinOneEquiv.symm v) x, euclFinOneEquiv.apply_symm_apply]
  exact Metric.mem_closedBall.mpr (hd ▸ Metric.mem_closedBall.mp hv)

private lemma euclFinOneEquiv_image_ball (x r : ℝ) :
    euclFinOneEquiv '' Metric.ball x r = Metric.ball (euclFinOneEquiv x) r := by
  ext v
  refine ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ by simpa using hz,
    fun hv ↦ ⟨euclFinOneEquiv.symm v, ?_, euclFinOneEquiv.apply_symm_apply v⟩⟩
  have hd : dist (euclFinOneEquiv.symm v) x = dist v (euclFinOneEquiv x) := by
    rw [← euclFinOneEquiv.dist_map (euclFinOneEquiv.symm v) x, euclFinOneEquiv.apply_symm_apply]
  exact Metric.mem_ball.mpr (hd ▸ Metric.mem_ball.mp hv)

private lemma unitBallVol_one : unitBallVol 1 = 2 := by
  have himg : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      euclFinOneEquiv '' Set.Icc (-1 : ℝ) 1 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = euclFinOneEquiv 0 := (map_zero _).symm
    rw [h0, ← euclFinOneEquiv_image_closedBall 0 1, Real.closedBall_eq_Icc]
    congr 2 <;> norm_num
  rw [unitBallVol_def, measureReal_def, himg, volume_image_euclFinOneEquiv measurableSet_Icc,
    Real.volume_Icc]
  norm_num

private lemma closedBall_inter_image_doubleGapSet_volume (x r : ℝ) :
    volume (Metric.closedBall (euclFinOneEquiv x) r ∩ (euclFinOneEquiv '' doubleGapSet)) =
      volume (Set.Icc (x - r) (x + r) ∩ doubleGapSet) := by
  rw [← euclFinOneEquiv_image_closedBall x r, ← Set.image_inter euclFinOneEquiv.injective,
    Real.closedBall_eq_Icc,
    volume_image_euclFinOneEquiv (measurableSet_Icc.inter isClosed_doubleGapSet.measurableSet)]

private lemma ball_inter_doubleGapSet_pos {x : ℝ} (hx : x ∈ doubleGapSet) {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.ball x r ∩ doubleGapSet) := by
  have hex_sub : ∃ a b : ℝ, a < b ∧ x ∈ Set.Icc a b ∧ Set.Icc a b ⊆ doubleGapSet := by
    have hsub := subintervals_subset_doubleGapSet
    rcases mem_doubleGapSet_interval_decomp hx with h1 | h2 | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨-1, 0, by norm_num, h1, hsub.1⟩
    · exact ⟨gapCenter 0 + gapScale 0, 2, by linarith [gapCenter_add_gapScale_lt_half 0],
        h2, hsub.2.1⟩
    · exact ⟨gapCenter (k + 1) + gapScale (k + 1), gapCenter k - gapScale k,
        by linarith [(gap_sep_ineqs k).2, gapScale_pos k], hk, hsub.2.2.1 k⟩
    · exact ⟨gapCenter k - (2 / 5) * gapScale k, gapCenter k + (2 / 5) * gapScale k,
        by linarith [gapScale_pos k], hk, hsub.2.2.2 k⟩
  obtain ⟨a, b, hab, hxI, hI_sub⟩ := hex_sub
  set r' : ℝ := min (r / 2) (b - a)
  have hr' : 0 < r' := lt_min (half_pos hr) (sub_pos.mpr hab)
  have hinc : Set.Icc (x - r') (x + r') ⊆ Metric.ball x r := by
    rw [← Real.closedBall_eq_Icc]
    exact Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))
  exact (ENNReal.ofReal_pos.mpr hr').trans_le
    ((volume_Icc_inter_ge_of_mem_subinterval hI_sub hxI hr'.le (min_le_right _ _)).trans
      (measure_mono (Set.inter_subset_inter_left doubleGapSet hinc)))

private lemma frontier_sInf_image_doubleGapSet_eq_half {r : ℝ} (hr₀ : 0 < r) (hr_half : r < 1 / 2) :
    sInf ((fun v ↦ volume.real (Metric.closedBall v r ∩ (euclFinOneEquiv '' doubleGapSet)) /
      (r ^ 1 * unitBallVol 1)) '' frontier (euclFinOneEquiv '' doubleGapSet)) = 1 / 2 := by
  let e := euclFinOneEquiv
  let S := e '' doubleGapSet
  have hfr_eq : frontier S = e '' frontier doubleGapSet := by
    change frontier (e.toHomeomorph '' doubleGapSet) = e.toHomeomorph '' frontier doubleGapSet
    rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure,
      ← Set.image_compl_eq e.toHomeomorph.bijective, ← e.toHomeomorph.image_closure,
      ← e.toHomeomorph.image_closure, ← Set.image_inter e.toHomeomorph.injective]
  have hS_fin : volume doubleGapSet ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hne_fr : (frontier S).Nonempty :=
    hfr_eq ▸ ⟨e (-1), Set.mem_image_of_mem e neg_one_mem_frontier_doubleGapSet⟩
  have hlow : ∀ v ∈ frontier S,
      (1 / 2 : ℝ) ≤ volume.real (Metric.closedBall v r ∩ S) / (r ^ 1 * unitBallVol 1) := by
    intro v hv
    rw [hfr_eq] at hv; obtain ⟨y, hy, rfl⟩ := hv
    have hvol := frontier_ball_volume_ge hy hr₀ hr_half.le
    have hfin : volume (Set.Icc (y - r) (y + r) ∩ doubleGapSet) ≠ ⊤ :=
      fun htop ↦ hS_fin (top_unique (htop ▸ measure_mono Set.inter_subset_right))
    have hreal : r ≤ volume.real (Metric.closedBall (e y) r ∩ S) := by
      rw [measureReal_def, closedBall_inter_image_doubleGapSet_volume]
      exact (ENNReal.toReal_ofReal hr₀.le).symm.trans_le (ENNReal.toReal_mono hfin hvol)
    rw [pow_one, unitBallVol_one, le_div_iff₀ (by positivity)]
    linarith
  refine le_antisymm ?_ (le_csInf (hne_fr.image _) (Set.forall_mem_image.mpr hlow))
  have hm1_mem : e (-1) ∈ frontier S :=
    hfr_eq ▸ Set.mem_image_of_mem e neg_one_mem_frontier_doubleGapSet
  refine (csInf_le ⟨0, Set.forall_mem_image.mpr fun v hv ↦ by linarith [hlow v hv]⟩
    (Set.mem_image_of_mem _ hm1_mem)).trans_eq ?_
  have hinter_m1 : Set.Icc (-1 - r) (-1 + r) ∩ doubleGapSet = Set.Icc (-1 : ℝ) (-1 + r) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨⟨_, hz₂⟩, hzS⟩ ↦ ⟨hzS.1.1, hz₂⟩, fun ⟨hz₁, hz₂⟩ ↦
      ⟨⟨by linarith, hz₂⟩, subintervals_subset_doubleGapSet.1 ⟨hz₁, by linarith⟩⟩⟩
  rw [measureReal_def, closedBall_inter_image_doubleGapSet_volume, hinter_m1, Real.volume_Icc,
    show (-1 + r) - (-1) = r by ring, ENNReal.toReal_ofReal hr₀.le, pow_one, unitBallVol_one]
  field_simp [hr₀.ne']

/-- Without convexity, both condition `(H1)` and the exact formulas for continuous and uniform
densities can fail on compact sets: there exists a compact set
$S \subseteq \mathbb{R}^1$ with $0 < \mu(S) < \infty$ whose uniform probability measure
$\nu = \mu|_S / \mu(S)$ satisfies $\mathrm{supp}(\nu) = S$ and whose boundary ball-density limit
is $\mathcal{L}_{\partial S} = 1 / 2 > 0$, yet `SatisfiesH1 ν` fails and
$\Upsilon(S, \nu) \le \frac{2}{5 \mu(S)} < \frac{1}{2 \mu(S)} =
\min\left\{\frac{\mathcal{L}_{\partial S}}{\mu(S)}, \frac{1}{\mu(S)}\right\}$. -/
theorem exists_isCompact_uniform_not_satisfiesH1_and_standardnessConstant_lt :
    ∃ S : Set (EuclideanSpace ℝ (Fin 1)),
      IsCompact S ∧
      0 < volume S ∧
      volume S < ⊤ ∧
      let ν := (volume S)⁻¹ • volume.restrict S
      IsProbabilityMeasure ν ∧
      ν.support = S ∧
      Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ S) /
        (r ^ 1 * unitBallVol 1)) '' frontier S)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      ¬ SatisfiesH1 ν ∧
      standardnessConstant S ν ≤ (2 / 5) / volume.real S ∧
      (2 / 5) / volume.real S < (1 / 2) / volume.real S := by
  let e := euclFinOneEquiv
  let S : Set (EuclideanSpace ℝ (Fin 1)) := e '' doubleGapSet
  have hS_comp : IsCompact S :=
    (isCompact_Icc.of_isClosed_subset isClosed_doubleGapSet Set.sdiff_subset).image e.continuous
  have hvol_S_eq : volume S = volume doubleGapSet :=
    volume_image_euclFinOneEquiv isClosed_doubleGapSet.measurableSet
  have hvol_pos : 0 < volume S := by
    rw [hvol_S_eq]
    have h1 : ENNReal.ofReal 1 ≤ volume doubleGapSet := by
      calc ENNReal.ofReal 1 = volume (Set.Icc (-1 : ℝ) 0) := by rw [Real.volume_Icc]; norm_num
        _ ≤ volume doubleGapSet := measure_mono subintervals_subset_doubleGapSet.1
    exact ENNReal.ofReal_pos.mpr zero_lt_one |>.trans_le h1
  have hvol_lt : volume S < ⊤ := hS_comp.measure_lt_top
  have hvol_real_pos : 0 < volume.real S := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := (volume S)⁻¹ • volume.restrict S
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [smul_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne]⟩
  have hsupp : ν.support = S := by
    rw [Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr hvol_lt.ne)]
    refine Set.Subset.antisymm ?_ fun v hv ↦ ?_
    · refine Measure.support_subset_of_isClosed hS_comp.isClosed (ae_iff.mpr ?_)
      change volume.restrict S Sᶜ = 0
      rw [Measure.restrict_apply hS_comp.isClosed.isOpen_compl.measurableSet,
        Set.compl_inter_self, measure_empty]
    · obtain ⟨x, hx, rfl⟩ := hv
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
      have himg_ball : e '' (Metric.ball x r ∩ doubleGapSet) = Metric.ball (e x) r ∩ S := by
        rw [Set.image_inter e.injective, euclFinOneEquiv_image_ball x r]
      have hpos : 0 < volume (Metric.ball (e x) r ∩ S) := by
        rw [← himg_ball, volume_image_euclFinOneEquiv
          (Metric.isOpen_ball.measurableSet.inter isClosed_doubleGapSet.measurableSet)]
        exact ball_inter_doubleGapSet_pos hx hr
      exact hpos.trans_le
        ((Measure.restrict_apply Metric.isOpen_ball.measurableSet).symm.trans_le
          (measure_mono hball))
  have hfr_lim : Tendsto (fun r ↦ sInf ((fun v ↦ volume.real (Metric.closedBall v r ∩ S) /
      (r ^ 1 * unitBallVol 1)) '' frontier S)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr₀, hr_half⟩
    exact (frontier_sInf_image_doubleGapSet_eq_half hr₀ hr_half).symm
  have hν_ball : ∀ (x r : ℝ), ν.real (Metric.closedBall (e x) r) =
      volume.real (Set.Icc (x - r) (x + r) ∩ doubleGapSet) / volume.real S := fun x r ↦ by
    rw [measureReal_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      closedBall_inter_image_doubleGapSet_volume, ← measureReal_def, inv_mul_eq_div]
  have hneck_mem : ∀ k : ℕ, e (gapCenter k) ∈ S := fun k ↦
    Set.mem_image_of_mem e (subintervals_subset_doubleGapSet.2.2.2 k
      ⟨by linarith [gapScale_pos k], by linarith [gapScale_pos k]⟩)
  have hneck_eval : ∀ k : ℕ, ν.real (Metric.closedBall (e (gapCenter k)) (gapScale k)) /
      (gapScale k ^ 1 * unitBallVol 1) = (2 / 5) / volume.real S := fun k ↦ by
    have hs := gapScale_pos k
    rw [hν_ball, measureReal_def, neck_ball_volume_eq k,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hs.le), pow_one, unitBallVol_one]
    field_simp [hs.ne', hvol_real_pos.ne']; ring
  have hscale_tendsto : Tendsto gapScale atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall gapScale_pos⟩
    unfold gapScale
    simpa [Function.comp_def, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (64 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
  have height_tendsto : Tendsto (fun k : ℕ ↦ 8 * gapScale (k + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
      mul_pos (by norm_num) (gapScale_pos (k + 1))⟩
    have h0 := (tendsto_nhdsWithin_iff.mp hscale_tendsto).1.comp (tendsto_add_atTop_nat 1)
    simpa using h0.const_mul (8 : ℝ)
  have hnot_H1 : ¬ SatisfiesH1 ν := by
    rintro ⟨δ, _, hlim⟩
    rw [hsupp] at hlim
    have hle_25 : δ ≤ (2 / 5) / volume.real S := by
      refine le_of_tendsto (hlim.comp hscale_tendsto) (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_def]
      rw [ballRatioInf_def, ← hneck_eval k]
      exact csInf_le ⟨0, Set.forall_mem_image.mpr fun _ _ ↦
        div_nonneg measureReal_nonneg
          (by rw [pow_one, unitBallVol_one]; exact mul_nonneg (gapScale_pos k).le zero_le_two)⟩
        (Set.mem_image_of_mem _ (hneck_mem k))
    have hge_12 : (1 / 2) / volume.real S ≤ δ := by
      refine ge_of_tendsto (hlim.comp height_tendsto) (Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_def]
      rw [ballRatioInf_def]
      have hne_S : S.Nonempty := ⟨e (-1), Set.mem_image_of_mem e
        (subintervals_subset_doubleGapSet.1 ⟨le_rfl, by norm_num⟩)⟩
      refine le_csInf (hne_S.image _) (Set.forall_mem_image.mpr fun v hv ↦ ?_)
      obtain ⟨x, hx, rfl⟩ := hv
      have hs := gapScale_pos (k + 1)
      have hvol := eight_scale_ball_volume_ge (k + 1) (Nat.le_add_left 1 k) hx
      have hfin : volume (Set.Icc (x - 8 * gapScale (k + 1)) (x + 8 * gapScale (k + 1)) ∩
          doubleGapSet) ≠ ⊤ := by
        rw [← closedBall_inter_image_doubleGapSet_volume]
        exact ((measure_mono Set.inter_subset_right).trans_lt hvol_lt).ne
      have hreal : 8 * gapScale (k + 1) ≤
          volume.real (Set.Icc (x - 8 * gapScale (k + 1)) (x + 8 * gapScale (k + 1)) ∩
            doubleGapSet) := by
        rw [measureReal_def]
        exact (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hs.le)).symm.trans_le
          (ENNReal.toReal_mono hfin hvol)
      have hden : 0 < 8 * gapScale (k + 1) * 2 :=
        mul_pos (mul_pos (by norm_num) hs) zero_lt_two
      rw [hν_ball, pow_one, unitBallVol_one, le_div_iff₀ hden, le_div_iff₀ hvol_real_pos]
      calc (1 / 2 : ℝ) / volume.real S * (8 * gapScale (k + 1) * 2) * volume.real S
          = 8 * gapScale (k + 1) := by field_simp [hvol_real_pos.ne']
        _ ≤ volume.real (Set.Icc (x - 8 * gapScale (k + 1)) (x + 8 * gapScale (k + 1)) ∩
              doubleGapSet) := hreal
    have hlt_strict : (2 / 5) / volume.real S < (1 / 2) / volume.real S :=
      div_lt_div_of_pos_right (by norm_num) hvol_real_pos
    linarith
  have hconst_le : standardnessConstant S ν ≤ (2 / 5) / volume.real S := by
    rw [standardnessConstant_def]
    set P := {δ : ℝ | 0 < δ ∧ ∃ lam > 0, ∀ v ∈ S, ∀ ε : ℝ, 0 < ε → ε ≤ lam →
      ENNReal.ofReal δ * volume (Metric.closedBall v ε) ≤ ν (Metric.closedBall v ε ∩ S)}
    have hupper : ∀ δ ∈ P, δ ≤ (2 / 5) / volume.real S := by
      rintro δ ⟨hδ, lam, hlam, h⟩
      obtain ⟨k, hk_lt⟩ := ((tendsto_order.mp (tendsto_nhdsWithin_iff.mp hscale_tendsto).1).2
        lam hlam).exists
      have hs := gapScale_pos k
      have hden_pos : 0 < gapScale k ^ 1 * unitBallVol 1 := by
        rw [pow_one, unitBallVol_one]; exact mul_pos hs zero_lt_two
      have h1 := h (e (gapCenter k)) (hneck_mem k) (gapScale k) hs hk_lt.le
      rw [volume_closedBall_euclidean _ hs.le, ← ENNReal.ofReal_mul hδ.le] at h1
      have h2 := ENNReal.toReal_mono (measure_ne_top ν _) h1
      rw [ENNReal.toReal_ofReal (mul_nonneg hδ.le hden_pos.le), ← measureReal_def] at h2
      have hle_ball : ν.real (Metric.closedBall (e (gapCenter k)) (gapScale k) ∩ S) ≤
          ν.real (Metric.closedBall (e (gapCenter k)) (gapScale k)) :=
        measureReal_mono Set.inter_subset_left (measure_ne_top ν _)
      have hdiv : δ ≤ ν.real (Metric.closedBall (e (gapCenter k)) (gapScale k)) /
          (gapScale k ^ 1 * unitBallVol 1) :=
        (le_div_iff₀ hden_pos).mpr (h2.trans hle_ball)
      rwa [hneck_eval k] at hdiv
    by_cases hemp : P.Nonempty
    · exact csSup_le hemp hupper
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]; positivity
  exact ⟨S, hS_comp, hvol_pos, hvol_lt, hprob, hsupp, hfr_lim, hnot_H1, hconst_le,
    div_lt_div_of_pos_right (by norm_num) hvol_real_pos⟩

end NonConvexUniformCounterexample

/-! ### 3. Literal Complement Rolling-Ball Counterexample -/

section LiteralInsideRollingCounterexample

variable {d : ℕ}

private lemma closure_compl_ball_union_outlier [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let p₀ : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1 ∪ {p₀}
    closure Sᶜ = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ∧
      frontier S = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∪ {p₀} := by
  intro e₀ p₀ S
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hp₀ : ‖p₀‖ = 3 := by simp [p₀, norm_smul, he₀]
  have hS_cl : IsClosed S :=
    Metric.isClosed_closedBall.union isClosed_singleton
  have hcl : closure Sᶜ = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
    refine Set.Subset.antisymm (closure_minimal (Set.compl_subset_compl.mpr
      (Metric.ball_subset_closedBall.trans Set.subset_union_left))
        Metric.isOpen_ball.isClosed_compl) fun y hy ↦ ?_
    by_cases hyS : y ∈ S
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
      rcases hyS with hyB | rfl
      · have hy_norm : ‖y‖ = 1 := le_antisymm
          (by simpa [Metric.mem_closedBall] using hyB)
          (by simpa [Metric.mem_ball] using hy)
        refine ⟨(1 + δ) • y, fun hm ↦ ?_, ?_⟩
        · have hw_norm : ‖(1 + δ) • y‖ = 1 + δ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hy_norm, mul_one]
          rcases hm with hmB | hmp
          · have hle : ‖(1 + δ) • y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hmB
            linarith
          · rw [Set.mem_singleton_iff] at hmp
            rw [hmp, hp₀] at hw_norm
            linarith
        · have hdiff : y - (1 + δ) • y = -(δ • y) := by
            simp only [add_smul, one_smul]; abel
          rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, hy_norm, mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · refine ⟨(3 + δ) • e₀, fun hm ↦ ?_, ?_⟩
        · have hw_norm : ‖(3 + δ) • e₀‖ = 3 + δ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
          rcases hm with hmB | hmp
          · have hle : ‖(3 + δ) • e₀‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hmB
            linarith
          · rw [Set.mem_singleton_iff] at hmp
            rw [hmp, hp₀] at hw_norm
            linarith
        · have hdiff : p₀ - (3 + δ) • e₀ = -(δ • e₀) := by
            dsimp [p₀]; simp only [add_smul]; abel
          rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, he₀, mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact subset_closure hyS
  refine ⟨hcl, ?_⟩
  rw [frontier_eq_closure_inter_closure, hS_cl.closure_eq, hcl]
  ext y
  simp only [S, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Metric.mem_closedBall,
    Metric.mem_ball, Metric.mem_sphere, Set.mem_singleton_iff, dist_zero_right]
  refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rcases hy₁ with hle | rfl
    · exact Or.inl (le_antisymm hle (not_lt.mp hy₂))
    · exact Or.inr rfl
  · rcases hy with hnorm | rfl
    · exact ⟨Or.inl hnorm.le, not_lt.mpr hnorm.ge⟩
    · exact ⟨Or.inr rfl, by rw [hp₀]; norm_num⟩

private lemma sphere_closedBall_tangent_unique
    {s y : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ = 1) (hy : ‖y‖ = 1)
    {c : ℝ} (hc_pos : 0 < c) (hdist : ‖y - c • s‖ ≤ |1 - c|) :
    y = s := by
  have hsq : ‖y - c • s‖ ^ 2 ≤ (1 - c) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg (y - c • s))]; exact hdist)
  have hexp : ‖y - c • s‖ ^ 2 = 1 - 2 * c * ⟪y, s⟫_ℝ + c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc_pos.le, hy, hs, mul_one,
      real_inner_smul_right]
    ring
  have hinner_ge : 1 ≤ ⟪y, s⟫_ℝ := by
    have hmul : 2 * c * 1 ≤ 2 * c * ⟪y, s⟫_ℝ := by linarith [hsq, hexp]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hys_sq : ‖y - s‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hy, hs]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hys_sq (sq_nonneg _))))

/-- Defining inside $r$-rolling literally via outside $r$-rolling of $\overline{S^c}$
(`IsInsideRolling`) fails to control lower-dimensional components of
$S \setminus \overline{\mathrm{int}(S)}$:
for every $d \ge 1$, $S = \overline{B}(0, 1) \cup \{3 e_0\}$ is compact with $0 < \mu(S) < \infty$
and satisfies both `IsInsideRolling S (1 / 2)` and `IsOutsideRolling S (1 / 2)`, yet for the
uniform probability measure $\nu = \mu|_S / \mu(S)$ we have $\neg\,\mathrm{IsStandardWith}(S, \nu)$
and $\Upsilon(S, \nu) = 0 < \frac{1}{2 \mu(S)}$. -/
theorem exists_isInsideRolling_uniform_standardnessConstant_lt [NeZero d] :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact S ∧
      0 < volume S ∧
      volume S < ⊤ ∧
      IsInsideRolling S (1 / 2) ∧
      IsOutsideRolling S (1 / 2) ∧
      let ν := (volume S)⁻¹ • volume.restrict S
      IsProbabilityMeasure ν ∧
      ¬ IsStandardWith S ν ∧
      standardnessConstant S ν = 0 ∧
      0 < 1 / (2 * volume.real S) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  let p₀ : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1 ∪ {p₀}
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hp₀ : ‖p₀‖ = 3 := by simp [p₀, norm_smul, he₀]
  have hS_comp : IsCompact S := (isCompact_closedBall 0 1).union isCompact_singleton
  obtain ⟨hcl_compl, hfr_S⟩ := closure_compl_ball_union_outlier (d := d)
  change closure Sᶜ = _ at hcl_compl
  change frontier S = _ at hfr_S
  have hvol_pos : 0 < volume S := by
    have h0 : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [volume_closedBall_euclidean 0 zero_le_one, one_pow, one_mul]
      exact ENNReal.ofReal_pos.mpr (unitBallVol_pos d)
    exact h0.trans_le (measure_mono Set.subset_union_left)
  have hvol_lt : volume S < ⊤ := hS_comp.measure_lt_top
  have hvol_real_pos : 0 < volume.real S := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hin : IsInsideRolling S (1 / 2) := by
    rw [isInsideRolling_iff, isOutsideRolling_iff]
    refine ⟨by norm_num, isClosed_closure, fun s hs ↦ ?_⟩
    rw [hcl_compl, frontier_compl, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero,
      Metric.mem_sphere, dist_zero_right] at hs
    refine ⟨(1 / 2 : ℝ) • s, ?_, ?_⟩
    · rw [hcl_compl, compl_compl, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), hs]
      norm_num
    · rw [hcl_compl, frontier_compl, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]
      ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_sphere,
        Set.mem_singleton_iff, dist_eq_norm, sub_zero]
      refine ⟨fun ⟨hyB, hyS⟩ ↦ sphere_closedBall_tangent_unique hs hyS (c := 1 / 2)
        (by norm_num) (by rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]; exact hyB), fun h ↦ ?_⟩
      subst h
      refine ⟨?_, hs⟩
      have heq : y - (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • y := by
        nth_rw 1 [← one_smul ℝ y]; rw [← sub_smul]; congr 1; norm_num
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), hs, mul_one]
  have hout : IsOutsideRolling S (1 / 2) := by
    rw [isOutsideRolling_iff]
    refine ⟨by norm_num, hS_comp.isClosed, fun s hs_fr ↦ ?_⟩
    rw [hfr_S] at hs_fr
    rcases hs_fr with hs_sph | rfl
    · rw [Metric.mem_sphere, dist_zero_right] at hs_sph
      refine ⟨(3 / 2 : ℝ) • s, fun hm ↦ ?_, ?_⟩
      · have hnorm : ‖(3 / 2 : ℝ) • s‖ = 3 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hs_sph, mul_one]
        rcases hm with hmB | hmp
        · have hle : ‖(3 / 2 : ℝ) • s‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hmB
          linarith
        · rw [Set.mem_singleton_iff] at hmp
          rw [hmp, hp₀] at hnorm; linarith
      · rw [hfr_S]
        ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_union,
          Metric.mem_sphere, Set.mem_singleton_iff, dist_eq_norm, sub_zero]
        refine ⟨fun ⟨hyB, hyF⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hyF with hy_sph | rfl
          · exact sphere_closedBall_tangent_unique hs_sph hy_sph (c := 3 / 2) (by norm_num)
              (by rw [show |(1 : ℝ) - 3 / 2| = 1 / 2 by norm_num]; exact hyB)
          · exfalso
            have htri : ‖p₀‖ ≤ ‖(3 / 2 : ℝ) • s‖ + ‖p₀ - (3 / 2 : ℝ) • s‖ :=
              norm_le_insert' p₀ ((3 / 2 : ℝ) • s)
            rw [hp₀, norm_smul, Real.norm_of_nonneg (by positivity), hs_sph, mul_one] at htri
            linarith
        · subst h
          refine ⟨?_, Or.inl hs_sph⟩
          have heq : y - (3 / 2 : ℝ) • y = -((1 / 2 : ℝ) • y) := by
            nth_rw 1 [← one_smul ℝ y]; rw [← sub_smul, ← neg_smul]; congr 1; norm_num
          rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hs_sph, mul_one]
    · refine ⟨(7 / 2 : ℝ) • e₀, fun hm ↦ ?_, ?_⟩
      · have hnorm : ‖(7 / 2 : ℝ) • e₀‖ = 7 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
        rcases hm with hmB | hmp
        · have hle : ‖(7 / 2 : ℝ) • e₀‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hmB
          linarith
        · rw [Set.mem_singleton_iff] at hmp
          rw [hmp, hp₀] at hnorm; linarith
      · rw [hfr_S]
        ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_union,
          Metric.mem_sphere, Set.mem_singleton_iff, dist_eq_norm, sub_zero]
        refine ⟨fun ⟨hyB, hyF⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hyF with hy_sph | rfl
          · exfalso
            have htri : ‖(7 / 2 : ℝ) • e₀‖ ≤ ‖y‖ + ‖(7 / 2 : ℝ) • e₀ - y‖ :=
              norm_le_insert' ((7 / 2 : ℝ) • e₀) y
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one,
              norm_sub_rev, hy_sph] at htri
            linarith
          · rfl
        · subst h
          refine ⟨?_, Or.inr rfl⟩
          have heq : p₀ - (7 / 2 : ℝ) • e₀ = -((1 / 2 : ℝ) • e₀) := by
            dsimp [p₀]; rw [← sub_smul, ← neg_smul]; congr 1; norm_num
          rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume S)⁻¹ • volume.restrict S
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [smul_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne]⟩
  have hnot_std : ¬ IsStandardWith S ν := by
    intro hstd
    obtain ⟨_, lam, hlam, δ, hδ, h⟩ := isStandardWith_iff.mp hstd
    set ε : ℝ := min lam 1
    have hε : 0 < ε := lt_min hlam zero_lt_one
    have h1 := h p₀ (Or.inr rfl) ε hε (min_le_left _ _)
    have hinter_sub : Metric.closedBall p₀ ε ∩ S ⊆ {p₀} := by
      rintro z ⟨hzB, hzB0 | rfl⟩
      · exfalso
        rw [Metric.mem_closedBall, dist_eq_norm] at hzB
        rw [Metric.mem_closedBall, dist_zero_right] at hzB0
        have htri : ‖p₀‖ ≤ ‖z‖ + ‖p₀ - z‖ := norm_le_insert' p₀ z
        rw [hp₀, norm_sub_rev] at htri
        linarith [min_le_right lam 1]
      · exact Set.mem_singleton p₀
    have hν_zero : ν (Metric.closedBall p₀ ε ∩ S) = 0 := by
      refine le_antisymm ((measure_mono hinter_sub).trans ?_) zero_le
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton p₀)]
      have h0 : volume ({p₀} ∩ S) = 0 :=
        le_antisymm ((measure_mono Set.inter_subset_left).trans_eq (measure_singleton p₀)) zero_le
      rw [h0, mul_zero]
    rw [hν_zero, volume_closedBall_euclidean p₀ hε.le] at h1
    have hpos : 0 < ENNReal.ofReal δ * ENNReal.ofReal (ε ^ d * unitBallVol d) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne'
        (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hε d) (unitBallVol_pos d))).ne'
    exact (not_le_of_gt hpos) h1
  exact ⟨S, hS_comp, hvol_pos, hvol_lt, hin, hout, hprob, hnot_std,
    standardnessConstant_eq_zero_of_not_isStandardWith hS_comp.isClosed.measurableSet hnot_std,
    by positivity⟩

end LiteralInsideRollingCounterexample

end Papers.arxiv_2306_16295
