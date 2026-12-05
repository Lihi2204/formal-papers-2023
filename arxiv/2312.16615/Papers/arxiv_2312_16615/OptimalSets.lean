module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Dipok Deb,
   Mrinal Kanti Roychowdhury, Beatriz Vela Villanueva, "Constrained quantization for a uniform
   distribution", arXiv:2312.16615, https://arxiv.org/abs/2312.16615. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16615.TwoSide

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Optimal Sets of $n$-Points and Constrained Quantization Errors for General $n$

This module formalizes under standard Lean axioms the general-$n$ classification of optimal sets
of $n$-points and $n$-th constrained quantization errors from Section 3 of Biteng, Caguiat, Deb,
Roychowdhury, and Villanueva, *Constrained quantization for a uniform distribution*
(`arXiv:2312.16615v1`).

## Main declarations

- `paperQuantError_even_eq_twoSideError`, `paperQuantError_even_all`, `isPaperOptimalSet_even_iff`,
  `isPaperOptimalSet_twoSideSet_diag`: complete classification of optimal $2k$-point sets and
  constrained quantization errors $V_{2k} = \frac{1}{48}(12 + \frac{1}{k^2})$ for all $k \ge 1$.
- `paperQuantError_odd_all`, `isPaperOptimalSet_odd_iff`, `isPaperOptimalSet_twoSideSet_succ_left`,
  `isPaperOptimalSet_twoSideSet_succ_right`: complete classification of optimal $(2k + 1)$-point
  sets and constrained quantization errors $V_{2k+1} = \mathrm{twoSideError}\,(k+1)\,k$ for all
  $k \ge 1$.
- `paperQuantError_succ_lt`, `paperQuantError_strict_anti`,
  `paperOptimal_ncard_and_voronoi_properties`, `ncard_twoSideSet_inter_sides`: global strict
  decrease $V_{n+1} < V_n$ for all $n \ge 1$, exact $n$-element cardinality, Voronoi-region
  positivity, Voronoi-boundary nullity, and per-side cardinalities.
- `optimalSet_intersects_both_sides`, `singleSide_distortion_ge_and_paperQuantError_lt_one`:
  two-side occupancy of every optimal $n$-point set for $n \ge 2$ and single-side contradiction
  bounds for $n \ge 3$.
- `crossBisector_grid_one_right`, `twoSideU_one_right`, `twoSideV_one_right_coord`,
  `twoSideError_one_right`, `twoSideError_one_right_gt_limit_and_gt_paperQuantError_four`,
  `optimalSet_two_per_side`: closed-form $(\ell, 1)$ parameters and error, asymptotic lower bound
  exceeding $V_4$, and at-least-two-per-side occupancy for $n \ge 4$.
- `twoSideU_two_right`, `twoSideV_two_right_coord`, `twoSideError_two_right`,
  `twoSideError_two_right_gt_limit_and_gt_paperQuantError_six`, `optimalSet_three_per_side`:
  closed-form $(\ell, 2)$ parameters and error, asymptotic lower bound exceeding $V_6$ and $V_7$,
  and at-least-three-per-side occupancy for $n \ge 6$.
- `crossBisector_grid_extremal`, `optimalSet_eq_twoSideSet_of_card_sides`,
  `optimalSet_eq_twoSideSet_of_three_le_sides`, `optimalSet_card_sides_even_odd`,
  `optimalSet_and_error_even_ge_six`: general $(\ell, m)$ structure theorem for $n \ge 6$, parity
  characterization of $(\ell, m)$, and even-index corollary.
- `twoSideU_three_three`, `twoSideV_three_three`, `paperQuantError_six`,
  `twoSideSet_three_three_eq`, `isPaperOptimalSet_six_iff`, `twoSideU_four_three`,
  `twoSideV_four_three`, `paperQuantError_seven`, `isPaperOptimalSet_seven_four_three`,
  `isPaperOptimalSet_seven_iff`, `twoSideU_four_four`, `twoSideV_four_four`,
  `paperQuantError_eight`, `twoSideSet_four_four_eq`, `isPaperOptimalSet_eight_four_four`,
  `isPaperOptimalSet_eight_iff`, `twoSideU_five_four`, `twoSideV_five_four`,
  `paperQuantError_nine`, `isPaperOptimalSet_nine_five_four`, `isPaperOptimalSet_nine_iff`:
  explicit optimal configurations and closed-form errors for $n = 6, 7, 8, 9$.

## Source correspondence

- Section 2 (`main.tex`, lines 281–284):
  - Proposition 2.2 (`\label{prop000}`) specialized unconditionally to the paper's problem:
    `paperOptimal_ncard_and_voronoi_properties`.
- Section 3 (`main.tex`, lines 418–790):
  - Lemma 3.5 (`\label{lemmaD1}`, lines 418–450): `optimalSet_intersects_both_sides`,
    `singleSide_distortion_ge_and_paperQuantError_lt_one`.
  - Lemma 3.6 (`\label{lemmaD2}`, lines 453–501): `crossBisector_grid_one_right`,
    `twoSideU_one_right`, `twoSideV_one_right_coord`, `twoSideError_one_right`,
    `twoSideError_one_right_gt_limit_and_gt_paperQuantError_four`, `optimalSet_two_per_side`.
  - Lemma 3.7 (`\label{lemmaD3}`, lines 504–555): `twoSideU_two_right`, `twoSideV_two_right_coord`,
    `twoSideError_two_right`, `twoSideError_two_right_gt_limit_and_gt_paperQuantError_six`,
    `optimalSet_three_per_side`.
  - Theorem 3.8 (`\label{theo1}`, lines 562–622): `crossBisector_grid_extremal`,
    `optimalSet_eq_twoSideSet_of_card_sides`, `optimalSet_eq_twoSideSet_of_three_le_sides`.
  - Remark 3.9 (`\label{remD11}`, lines 624–626): `optimalSet_card_sides_even_odd`,
    `isPaperOptimalSet_even_iff`, `isPaperOptimalSet_odd_iff`.
  - Corollary 3.10 (`\label{corD1}`, lines 629–632): `optimalSet_and_error_even_ge_six`,
    `paperQuantError_even_all`.
  - Example 3.11 (`\label{exam1}`, lines 634–644): `twoSideU_three_three`, `twoSideV_three_three`,
    `paperQuantError_six`, `twoSideSet_three_three_eq`, `isPaperOptimalSet_six_iff`.
  - Example 3.12 (`\label{exam2}`, lines 646–657): `twoSideU_four_three`, `twoSideV_four_three`,
    `paperQuantError_seven`, `isPaperOptimalSet_seven_four_three`, `isPaperOptimalSet_seven_iff`.
  - Figure 1 (`\label{Fig1}`, lines 659–790, $n = 8, 9$): `twoSideU_four_four`,
    `twoSideV_four_four`, `paperQuantError_eight`, `twoSideSet_four_four_eq`,
    `isPaperOptimalSet_eight_four_four`, `isPaperOptimalSet_eight_iff`, `twoSideU_five_four`,
    `twoSideV_five_four`, `paperQuantError_nine`, `isPaperOptimalSet_nine_five_four`,
    `isPaperOptimalSet_nine_iff`.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2312_16615

/-! ### 1. Clamping Reduction and Single-Point Quantization Error -/

private lemma clampConstraintPt_eq (p : Plane) :
    clampConstraintPt p =
      if p 0 ≤ 1 then sideS1Pt (min (max (p 0) 0) (1 / 2))
      else sideS2Pt (max (min (p 0) 2) (3 / 2)) := rfl

private lemma constraintSet_eq : constraintSet = sideS1 ∪ sideS2 := rfl

private lemma sideS1Pt_eq (a : ℝ) : sideS1Pt a = pt a (Real.sqrt 3 * a) := rfl

private lemma sideS2Pt_eq (b : ℝ) : sideS2Pt b = pt b (-Real.sqrt 3 * (b - 2)) := rfl

private lemma crossBisector_eq (a b : ℝ) :
    crossBisector a b = 2 * (a ^ 2 - b ^ 2 + 3 * b - 3) / (a - b) := rfl

private lemma clampConstraintPt_cases (p : Plane) :
    (p 0 ≤ 1 ∧ clampConstraintPt p ∈ sideS1 ∧ (clampConstraintPt p) 0 ≤ 1 / 2) ∨
      (1 < p 0 ∧ clampConstraintPt p ∈ sideS2 ∧ 3 / 2 ≤ (clampConstraintPt p) 0) := by
  rw [clampConstraintPt_eq]
  by_cases hp : p 0 ≤ 1
  · rw [ite_eq_left hp]
    refine Or.inl ⟨hp, mem_sideS1_iff.2 ?_, by rw [sideS1Pt_zero]; exact min_le_right _ _⟩
    rw [sideS1Pt_zero, sideS1Pt_one]
    exact ⟨le_min (le_max_right _ _) (by norm_num), (min_le_right _ _).trans (by norm_num), rfl⟩
  · rw [ite_eq_right hp]
    refine Or.inr ⟨lt_of_not_ge hp, mem_sideS2_iff.2 ?_,
      by rw [sideS2Pt_zero]; exact le_max_right _ _⟩
    rw [sideS2Pt_zero, sideS2Pt_one]
    exact ⟨(by norm_num : (1 : ℝ) ≤ 3 / 2).trans (le_max_right _ _),
      max_le (min_le_right _ _) (by norm_num), rfl⟩

private lemma clampConstraintPt_eq_self_of_strict {p : Plane} (hp : p ∈ constraintSet)
    (hstrict : (clampConstraintPt p) 0 < 1 / 2 ∨ 3 / 2 < (clampConstraintPt p) 0) :
    clampConstraintPt p = p := by
  rw [constraintSet_eq] at hp
  rcases hstrict with hlt | hgt
  · rcases clampConstraintPt_cases p with ⟨hp1, -, -⟩ | ⟨_, -, hge⟩
    · rw [clampConstraintPt_eq, ite_eq_left hp1] at hlt ⊢; rw [sideS1Pt_zero] at hlt
      have hmax_lt : max (p 0) 0 < 1 / 2 := by
        by_contra hge; push Not at hge; rw [min_eq_right hge] at hlt; exact lt_irrefl _ hlt
      have hp_lt : p 0 < 1 / 2 := (le_max_left (p 0) 0).trans_lt hmax_lt
      rcases hp with hs1 | hs2
      · obtain ⟨hp0, -, hpy⟩ := mem_sideS1_iff.1 hs1
        rw [max_eq_left hp0, min_eq_left hp_lt.le, sideS1Pt_eq, ← hpy, pt_eta]
      · linarith [(mem_sideS2_iff.1 hs2).1]
    · linarith
  · rcases clampConstraintPt_cases p with ⟨_, -, hle⟩ | ⟨hp1, -, -⟩
    · linarith
    · rw [clampConstraintPt_eq, ite_eq_right (not_le.2 hp1)] at hgt ⊢; rw [sideS2Pt_zero] at hgt
      have hmin_gt : 3 / 2 < min (p 0) 2 := by
        by_contra hle; push Not at hle; rw [max_eq_right hle] at hgt; exact lt_irrefl _ hgt
      have hp_gt : 3 / 2 < p 0 := hmin_gt.trans_le (min_le_left (p 0) 2)
      rcases hp with hs1 | hs2
      · linarith [(mem_sideS1_iff.1 hs1).2.1]
      · obtain ⟨-, hp2, hpy⟩ := mem_sideS2_iff.1 hs2
        rw [min_eq_left hp2, max_eq_left hp_gt.le, sideS2Pt_eq, ← hpy, pt_eta]

private lemma isPaperOptimalSet_iff_local {n : ℕ} {α : Set Plane} :
    IsPaperOptimalSet n α ↔
      α.Finite ∧ α ⊆ constraintSet ∧ 1 ≤ α.ncard ∧ α.ncard ≤ n ∧
        paperDistortion α = paperQuantError n :=
  isOptimalPointSet_iff

private lemma finset_eq_twoSideSet_of_clamp_eq {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m)
    {α : Finset Plane} (hsub : (α : Set Plane) ⊆ constraintSet)
    (himg : α.image clampConstraintPt = twoSideSet l m) :
    α = twoSideSet l m := by
  have himg_set : clampConstraintPt '' (α : Set Plane) = (twoSideSet l m : Set Plane) := by
    rw [← Finset.coe_image, himg]
  have hfix : ∀ p ∈ (α : Set Plane), clampConstraintPt p = p := fun p hp ↦ by
    have hmem : clampConstraintPt p ∈ twoSideSet l m := by
      rw [← Finset.mem_coe, ← himg_set]; exact ⟨p, hp, rfl⟩
    rw [twoSideSet_def, Finset.mem_union] at hmem
    exact clampConstraintPt_eq_self_of_strict (hsub hp) (hmem.imp
      (fun h1 ↦ (gridS1Set_twoSideU_coord_lt_half hl hm h1).2)
      (fun h2 ↦ (gridS2Set_twoSideV_coord_gt_three_halves hl hm h2).2))
  rw [← Finset.coe_inj, ← himg_set]
  ext q; simp only [Set.mem_image]
  exact ⟨fun hq ↦ ⟨q, hq, hfix q hq⟩, fun ⟨p, hp, hpq⟩ ↦ by rwa [← hpq, hfix p hp]⟩

private lemma clamp_split_properties {α : Finset Plane} (hne : α.Nonempty)
    (hsub : (α : Set Plane) ⊆ constraintSet) :
    let α' := α.image clampConstraintPt
    let A' := α'.filter (fun q : Plane ↦ q 0 ≤ 1)
    let B' := α'.filter (fun q : Plane ↦ ¬ q 0 ≤ 1)
    A' ∪ B' = α' ∧ A'.card + B'.card = α'.card ∧ α'.card ≤ α.card ∧ α'.Nonempty ∧
      (A' : Set Plane) ⊆ sideS1 ∧ (B' : Set Plane) ⊆ sideS2 ∧
      paperDistortion (α' : Set Plane) ≤ paperDistortion (α : Set Plane) := by
  intro α' A' B'
  have hunion : A' ∪ B' = α' := by
    ext q; simp only [A', B', Finset.mem_union, Finset.mem_filter]
    by_cases h : q 0 ≤ 1 <;> simp [h]
  have hdisj : Disjoint A' B' :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦ (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have hcards : A'.card + B'.card = α'.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA'S1 : (A' : Set Plane) ⊆ sideS1 := fun q hq ↦ by
    rcases Finset.mem_filter.1 hq with ⟨hqα', hq1⟩
    have hq_img : q ∈ clampConstraintPt '' (α : Set Plane) := by rwa [← Finset.coe_image]
    rcases hq_img with ⟨p, -, rfl⟩
    rcases clampConstraintPt_cases p with ⟨-, hs1, -⟩ | ⟨-, -, hge⟩ <;> [exact hs1; linarith]
  have hB'S2 : (B' : Set Plane) ⊆ sideS2 := fun q hq ↦ by
    rcases Finset.mem_filter.1 hq with ⟨hqα', hq1⟩
    have hq_img : q ∈ clampConstraintPt '' (α : Set Plane) := by rwa [← Finset.coe_image]
    rcases hq_img with ⟨p, -, rfl⟩
    rcases clampConstraintPt_cases p with ⟨-, -, hle⟩ | ⟨-, hs2, -⟩
    · exact absurd (hle.trans (by norm_num)) hq1
    · exact hs2
  have hdist : paperDistortion (α' : Set Plane) ≤ paperDistortion (α : Set Plane) := by
    rw [show (α' : Set Plane) = clampConstraintPt '' (α : Set Plane) from Finset.coe_image]
    exact paperDistortion_image_clampConstraintPt_le α.finite_toSet hne hsub
  exact ⟨hunion, hcards, Finset.card_image_le, hne.image _, hA'S1, hB'S2, hdist⟩

private lemma paperQuantError_one_eq : paperQuantError 1 = 13 / 12 := by
  have hval : (1 : ℝ) + 1 / (12 * ((1 : ℕ) : ℝ) ^ 2) = 13 / 12 := by norm_num
  refine le_antisymm ?_ ?_
  · let α₁ : Finset Plane := gridS1Set 1 (1 / 2)
    have hcard : α₁.card = 1 := card_gridS1Set (by norm_num)
    have hs1 : (α₁ : Set Plane) ⊆ sideS1 :=
      gridS1Set_subset_sideS1 (l := 1) (u := 1 / 2) (by norm_num) (by norm_num)
    have hsub : (α₁ : Set Plane) ⊆ constraintSet := by
      rw [constraintSet_eq]; exact hs1.trans Set.subset_union_left
    have hstep : (1 / 2 : ℝ) = 1 / (2 * ((1 : ℕ) : ℝ)) := by norm_num
    have hdist : paperDistortion (α₁ : Set Plane) = 13 / 12 :=
      ((paperDistortion_sideS1_ge_and_eq_iff (n := 1) le_rfl (gridS1Set_nonempty le_rfl (1 / 2))
        hs1 hcard.le).2.2 (congrArg (gridS1Set 1) hstep)).trans hval
    exact hdist ▸ constrainedQuantError_le_of_finset hsub (by omega) hcard.le
  · refine le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      le_rfl) ?_
    rintro _ ⟨α, hsub, h1, hle1, rfl⟩
    obtain ⟨hunion, hcards, hcard_le, hα'ne, hA'S1, hB'S2, hdist⟩ :=
      clamp_split_properties (Finset.card_pos.1 h1) hsub
    set α' := α.image clampConstraintPt
    set A' := α'.filter (fun q : Plane ↦ q 0 ≤ 1)
    set B' := α'.filter (fun q : Plane ↦ ¬ q 0 ≤ 1)
    have hα'card : α'.card ≤ 1 := hcard_le.trans hle1
    rcases A'.eq_empty_or_nonempty with hAe | hAne
    · have hB'eq : B' = α' := by rw [← hunion, hAe, Finset.empty_union]
      have hge := (paperDistortion_sideS2_ge_and_eq_iff (n := 1) le_rfl (hB'eq ▸ hα'ne) hB'S2
        (hB'eq ▸ hα'card)).1
      rw [hval, hB'eq] at hge; exact hge.trans hdist
    · have hBe : B' = ∅ := Finset.card_eq_zero.1 (by have := Finset.card_pos.2 hAne; omega)
      have hA'eq : A' = α' := by rw [← hunion, hBe, Finset.union_empty]
      have hge := (paperDistortion_sideS1_ge_and_eq_iff (n := 1) le_rfl (hA'eq ▸ hα'ne) hA'S1
        (hA'eq ▸ hα'card)).1
      rw [hval, hA'eq] at hge; exact hge.trans hdist

/-! ### 2. Master Classification of $V_n$ and Optimal $n$-Point Sets for All $n \ge 2$ -/

private lemma twoSideError_diag_lt_one {k : ℕ} (hk : 1 ≤ k) : twoSideError k k < 1 := by
  rw [twoSideError_diag hk]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
  linarith [div_le_one_of_le₀ (by nlinarith : (1 : ℝ) ≤ (k : ℝ) ^ 2) (by positivity)]

private lemma twoSideError_succ_lt_one {k : ℕ} (hk : 1 ≤ k) : twoSideError (k + 1) k < 1 :=
  (twoSideError_strict_anti_left hk (by omega) hk).trans (twoSideError_diag_lt_one hk)

private lemma single_side_clamp_gt_one {n : ℕ} (hn : 1 ≤ n) {C : Finset Plane}
    (hC : C.Nonempty) (hside : (C : Set Plane) ⊆ sideS1 ∨ (C : Set Plane) ⊆ sideS2)
    (hcard : C.card ≤ n) : 1 < paperDistortion (C : Set Plane) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos : 0 < 1 / (12 * (n : ℝ) ^ 2) := by positivity
  rcases hside with hs1 | hs2
  · linarith [(paperDistortion_sideS1_ge_and_eq_iff hn hC hs1 hcard).1]
  · linarith [(paperDistortion_sideS2_ge_and_eq_iff hn hC hs2 hcard).1]

private lemma finset_even_ge_and_eq_iff {k : ℕ} (hk : 1 ≤ k) {α : Finset Plane}
    (hne : α.Nonempty) (hsub : (α : Set Plane) ⊆ constraintSet) (hcard : α.card ≤ 2 * k) :
    twoSideError k k ≤ paperDistortion (α : Set Plane) ∧
      (paperDistortion (α : Set Plane) = twoSideError k k ↔ α = twoSideSet k k) := by
  obtain ⟨hunion, hcards, hcard_le, hα'ne, hA'S1, hB'S2, hdist⟩ := clamp_split_properties hne hsub
  set α' := α.image clampConstraintPt
  set A' := α'.filter (fun q : Plane ↦ q 0 ≤ 1)
  set B' := α'.filter (fun q : Plane ↦ ¬ q 0 ≤ 1)
  have hlt1 := twoSideError_diag_lt_one hk
  rcases A'.eq_empty_or_nonempty with hAe | hAne
  · have hB'eq : B' = α' := by rw [← hunion, hAe, Finset.empty_union]
    have hgt1 := (single_side_clamp_gt_one (by omega : 1 ≤ 2 * k) hα'ne (Or.inr (hB'eq ▸ hB'S2))
      (hcard_le.trans hcard)).trans_le hdist
    exact ⟨by linarith,
      ⟨fun _ ↦ by linarith, fun h ↦ by linarith [h ▸ paperDistortion_twoSideSet hk hk]⟩⟩
  · rcases B'.eq_empty_or_nonempty with hBe | hBne
    · have hA'eq : A' = α' := by rw [← hunion, hBe, Finset.union_empty]
      have hgt1 := (single_side_clamp_gt_one (by omega : 1 ≤ 2 * k) hα'ne (Or.inl (hA'eq ▸ hA'S1))
        (hcard_le.trans hcard)).trans_le hdist
      exact ⟨by linarith,
        ⟨fun _ ↦ by linarith, fun h ↦ by linarith [h ▸ paperDistortion_twoSideSet hk hk]⟩⟩
    · have hl' : 1 ≤ A'.card := Finset.card_pos.2 hAne
      have hm' : 1 ≤ B'.card := Finset.card_pos.2 hBne
      obtain ⟨htwo_ge, htwo_eq⟩ :=
        paperDistortion_twoSide_ge_and_eq_iff hl' hm' hAne hBne hA'S1 hB'S2 le_rfl le_rfl
      rw [hunion] at htwo_ge htwo_eq
      obtain ⟨hmin_ge, hmin_eq⟩ :=
        twoSideError_even_min_iff hk hl' hm' (hcards.trans_le (hcard_le.trans hcard))
      refine ⟨(hmin_ge.trans htwo_ge).trans hdist,
        ⟨fun heq ↦ ?_, fun hαeq ↦ hαeq ▸ paperDistortion_twoSideSet hk hk⟩⟩
      obtain ⟨hlk, hmk⟩ := hmin_eq.1 (by linarith)
      obtain ⟨hA'grid, hB'grid⟩ := htwo_eq.1 (by linarith)
      rw [hlk, hmk] at hA'grid hB'grid
      exact finset_eq_twoSideSet_of_clamp_eq hk hk hsub
        (by change α' = _; rw [← hunion, hA'grid, hB'grid, ← twoSideSet_def])

private lemma finset_odd_ge_and_eq_iff {k : ℕ} (hk : 1 ≤ k) {α : Finset Plane}
    (hne : α.Nonempty) (hsub : (α : Set Plane) ⊆ constraintSet) (hcard : α.card ≤ 2 * k + 1) :
    twoSideError (k + 1) k ≤ paperDistortion (α : Set Plane) ∧
      (paperDistortion (α : Set Plane) = twoSideError (k + 1) k ↔
        α = twoSideSet (k + 1) k ∨ α = twoSideSet k (k + 1)) := by
  obtain ⟨hunion, hcards, hcard_le, hα'ne, hA'S1, hB'S2, hdist⟩ := clamp_split_properties hne hsub
  set α' := α.image clampConstraintPt
  set A' := α'.filter (fun q : Plane ↦ q 0 ≤ 1)
  set B' := α'.filter (fun q : Plane ↦ ¬ q 0 ≤ 1)
  have hlt1 := twoSideError_succ_lt_one hk
  have hval_left := paperDistortion_twoSideSet (by omega : 1 ≤ k + 1) hk
  have hval_right := (paperDistortion_twoSideSet hk (by omega)).trans (twoSideError_symm k (k + 1))
  rcases A'.eq_empty_or_nonempty with hAe | hAne
  · have hB'eq : B' = α' := by rw [← hunion, hAe, Finset.empty_union]
    have hgt1 := (single_side_clamp_gt_one (by omega : 1 ≤ 2 * k + 1) hα'ne
      (Or.inr (hB'eq ▸ hB'S2)) (hcard_le.trans hcard)).trans_le hdist
    exact ⟨by linarith, ⟨fun _ ↦ by linarith, by rintro (rfl | rfl) <;> linarith⟩⟩
  · rcases B'.eq_empty_or_nonempty with hBe | hBne
    · have hA'eq : A' = α' := by rw [← hunion, hBe, Finset.union_empty]
      have hgt1 := (single_side_clamp_gt_one (by omega : 1 ≤ 2 * k + 1) hα'ne
        (Or.inl (hA'eq ▸ hA'S1)) (hcard_le.trans hcard)).trans_le hdist
      exact ⟨by linarith, ⟨fun _ ↦ by linarith, by rintro (rfl | rfl) <;> linarith⟩⟩
    · have hl' : 1 ≤ A'.card := Finset.card_pos.2 hAne
      have hm' : 1 ≤ B'.card := Finset.card_pos.2 hBne
      obtain ⟨htwo_ge, htwo_eq⟩ :=
        paperDistortion_twoSide_ge_and_eq_iff hl' hm' hAne hBne hA'S1 hB'S2 le_rfl le_rfl
      rw [hunion] at htwo_ge htwo_eq
      obtain ⟨hmin_ge, hmin_eq⟩ :=
        twoSideError_odd_min_iff hk hl' hm' (hcards.trans_le (hcard_le.trans hcard))
      refine ⟨(hmin_ge.trans htwo_ge).trans hdist, ⟨fun heq ↦ ?_, ?_⟩⟩
      · obtain ⟨hA'grid, hB'grid⟩ := htwo_eq.1 (by linarith)
        rcases hmin_eq.1 (by linarith) with ⟨hlk, hmk⟩ | ⟨hlk, hmk⟩
        · rw [hlk, hmk] at hA'grid hB'grid
          exact Or.inl (finset_eq_twoSideSet_of_clamp_eq (by omega) hk hsub
            (by change α' = _; rw [← hunion, hA'grid, hB'grid, ← twoSideSet_def]))
        · rw [hlk, hmk] at hA'grid hB'grid
          exact Or.inr (finset_eq_twoSideSet_of_clamp_eq hk (by omega) hsub
            (by change α' = _; rw [← hunion, hA'grid, hB'grid, ← twoSideSet_def]))
      · rintro (rfl | rfl) <;> [exact hval_left; exact hval_right]

/-- For every $k \ge 1$, the $2k$-th constrained quantization error equals `twoSideError k k`. -/
theorem paperQuantError_even_eq_twoSideError {k : ℕ} (hk : 1 ≤ k) :
    paperQuantError (2 * k) = twoSideError k k := by
  refine le_antisymm ?_ (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure
    constraintSet_nonempty (by omega)) ?_)
  · have hcard : (twoSideSet k k).card = 2 * k := by rw [card_twoSideSet hk hk]; omega
    exact (paperDistortion_twoSideSet hk hk) ▸
      constrainedQuantError_le_of_finset (twoSideSet_subset_constraintSet hk hk)
        (by omega) hcard.le
  · rintro _ ⟨α, hsub, h1, hle, rfl⟩
    exact (finset_even_ge_and_eq_iff hk (Finset.card_pos.1 h1) hsub hle).1

/-- For every $k \ge 1$, the $2k$-th constrained quantization error is
$\frac{1}{48}(12 + \frac{1}{k^2})$. -/
theorem paperQuantError_even_all {k : ℕ} (hk : 1 ≤ k) :
    paperQuantError (2 * k) = (1 / 48 : ℝ) * (12 + 1 / (k : ℝ) ^ 2) := by
  rw [paperQuantError_even_eq_twoSideError hk, twoSideError_diag hk]

/-- For every $k \ge 1$, `twoSideSet k k` is the unique optimal set of $2k$-points. -/
theorem isPaperOptimalSet_even_iff {k : ℕ} (hk : 1 ≤ k) {α : Set Plane} :
    IsPaperOptimalSet (2 * k) α ↔ α = (twoSideSet k k : Set Plane) := by
  rw [isPaperOptimalSet_iff_local]
  refine ⟨fun ⟨hfin, hsub, h1, hle, herr⟩ ↦ ?_, ?_⟩
  · let A := hfin.toFinset
    have hAne : A.Nonempty := Finset.card_pos.1 (by rwa [← Set.ncard_eq_toFinset_card α hfin])
    have hAeq : A = twoSideSet k k := (finset_even_ge_and_eq_iff hk hAne (by simpa [A] using hsub)
      (by rwa [← Set.ncard_eq_toFinset_card α hfin])).2.1
      (by simpa [A, paperQuantError_even_eq_twoSideError hk] using herr)
    simpa [A] using congrArg (fun s : Finset Plane ↦ (s : Set Plane)) hAeq
  · rintro rfl
    have hcard : (twoSideSet k k : Set Plane).ncard = 2 * k := by
      rw [Set.ncard_coe_finset, card_twoSideSet hk hk]; omega
    exact ⟨(twoSideSet k k).finite_toSet, twoSideSet_subset_constraintSet hk hk,
      by omega, by omega,
      (paperDistortion_twoSideSet hk hk).trans (paperQuantError_even_eq_twoSideError hk).symm⟩

/-- For every $k \ge 1$, `twoSideSet k k` is an optimal set of $2k$-points. -/
theorem isPaperOptimalSet_twoSideSet_diag {k : ℕ} (hk : 1 ≤ k) :
    IsPaperOptimalSet (2 * k) (twoSideSet k k : Set Plane) :=
  (isPaperOptimalSet_even_iff hk).2 rfl

/-- For every $k \ge 1$, the $(2k + 1)$-th constrained quantization error equals
`twoSideError (k + 1) k`. -/
theorem paperQuantError_odd_all {k : ℕ} (hk : 1 ≤ k) :
    paperQuantError (2 * k + 1) = twoSideError (k + 1) k := by
  refine le_antisymm ?_ (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure
    constraintSet_nonempty (by omega)) ?_)
  · have hk1 : 1 ≤ k + 1 := by omega
    have hcard : (twoSideSet (k + 1) k).card = 2 * k + 1 := by
      rw [card_twoSideSet hk1 hk]; omega
    exact (paperDistortion_twoSideSet hk1 hk) ▸
      constrainedQuantError_le_of_finset (twoSideSet_subset_constraintSet hk1 hk)
        (by omega) hcard.le
  · rintro _ ⟨α, hsub, h1, hle, rfl⟩
    exact (finset_odd_ge_and_eq_iff hk (Finset.card_pos.1 h1) hsub hle).1

/-- For every $k \ge 1$, a set $\alpha$ is an optimal set of $(2k + 1)$-points if and only if
$\alpha = \mathrm{twoSideSet}\,(k + 1)\,k$ or $\alpha = \mathrm{twoSideSet}\,k\,(k + 1)$. -/
theorem isPaperOptimalSet_odd_iff {k : ℕ} (hk : 1 ≤ k) {α : Set Plane} :
    IsPaperOptimalSet (2 * k + 1) α ↔
      α = (twoSideSet (k + 1) k : Set Plane) ∨ α = (twoSideSet k (k + 1) : Set Plane) := by
  rw [isPaperOptimalSet_iff_local]
  refine ⟨fun ⟨hfin, hsub, h1, hle, herr⟩ ↦ ?_, ?_⟩
  · let A := hfin.toFinset
    have hAne : A.Nonempty := Finset.card_pos.1 (by rwa [← Set.ncard_eq_toFinset_card α hfin])
    rcases (finset_odd_ge_and_eq_iff hk hAne (by simpa [A] using hsub)
      (by rwa [← Set.ncard_eq_toFinset_card α hfin])).2.1
      (by simpa [A, paperQuantError_odd_all hk] using herr) with hL | hR
    · exact Or.inl (by simpa [A] using congrArg (fun s : Finset Plane ↦ (s : Set Plane)) hL)
    · exact Or.inr (by simpa [A] using congrArg (fun s : Finset Plane ↦ (s : Set Plane)) hR)
  · have hk1 : 1 ≤ k + 1 := by omega
    rintro (rfl | rfl)
    · have hcard : (twoSideSet (k + 1) k : Set Plane).ncard = 2 * k + 1 := by
        rw [Set.ncard_coe_finset, card_twoSideSet hk1 hk]; omega
      exact ⟨(twoSideSet (k + 1) k).finite_toSet, twoSideSet_subset_constraintSet hk1 hk,
        by omega, by omega,
        (paperDistortion_twoSideSet hk1 hk).trans (paperQuantError_odd_all hk).symm⟩
    · have hcard : (twoSideSet k (k + 1) : Set Plane).ncard = 2 * k + 1 := by
        rw [Set.ncard_coe_finset, card_twoSideSet hk hk1]; omega
      exact ⟨(twoSideSet k (k + 1)).finite_toSet, twoSideSet_subset_constraintSet hk hk1,
        by omega, by omega,
        ((paperDistortion_twoSideSet hk hk1).trans (twoSideError_symm k (k + 1))).trans
          (paperQuantError_odd_all hk).symm⟩

/-- For every $k \ge 1$, `twoSideSet (k + 1) k` is an optimal set of $(2k + 1)$-points. -/
theorem isPaperOptimalSet_twoSideSet_succ_left {k : ℕ} (hk : 1 ≤ k) :
    IsPaperOptimalSet (2 * k + 1) (twoSideSet (k + 1) k : Set Plane) :=
  (isPaperOptimalSet_odd_iff hk).2 (Or.inl rfl)

/-- For every $k \ge 1$, `twoSideSet k (k + 1)` is an optimal set of $(2k + 1)$-points. -/
theorem isPaperOptimalSet_twoSideSet_succ_right {k : ℕ} (hk : 1 ≤ k) :
    IsPaperOptimalSet (2 * k + 1) (twoSideSet k (k + 1) : Set Plane) :=
  (isPaperOptimalSet_odd_iff hk).2 (Or.inr rfl)

/-! ### 3. Global Strict Decrease of $V_n$ and Unconditional Voronoi Properties -/

/-- Strict decrease $V_{n+1} < V_n$ of the constrained quantization error for every $n \ge 1$. -/
theorem paperQuantError_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    paperQuantError (n + 1) < paperQuantError n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [paperQuantError_one_eq, show (1 + 1 : ℕ) = 2 * 1 by rfl,
      paperQuantError_even_eq_twoSideError le_rfl, twoSideError_one_one]; norm_num
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      rw [paperQuantError_odd_all hk, paperQuantError_even_eq_twoSideError hk]
      exact twoSideError_strict_anti_left hk (by omega) hk
    · have hk : 1 ≤ k := by omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        paperQuantError_even_eq_twoSideError (by omega), paperQuantError_odd_all hk]
      exact twoSideError_strict_anti_right (by omega) hk (by omega)

/-- The sequence $n \mapsto V_{n+1}$ is strictly decreasing on $\mathbb{N}$. -/
theorem paperQuantError_strict_anti : StrictAnti (fun n : ℕ ↦ paperQuantError (n + 1)) :=
  strictAnti_nat_of_succ_lt fun n ↦ paperQuantError_succ_lt (by omega)

/-- For every $n \ge 1$, any optimal set $\alpha$ of $n$-points for `baseUniformMeasure` on
`constraintSet` has exact cardinality $n$, strictly positive Voronoi measure for every element,
and zero Voronoi-boundary measure for every element. -/
theorem paperOptimal_ncard_and_voronoi_properties {n : ℕ} (hn : 1 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) :
    α.ncard = n ∧
      (∀ a ∈ α, 0 < baseUniformMeasure (voronoiRegion α a)) ∧
      (∀ a ∈ α, baseUniformMeasure (frontier (voronoiRegion α a)) = 0) := by
  have hfr : ∀ a ∈ α, baseUniformMeasure (frontier (voronoiRegion α a)) = 0 := fun a ha ↦
    baseUniformMeasure_frontier_voronoiRegion_eq_zero hopt.1 hopt.2.1 ha
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨le_antisymm hopt.2.2.2.1 hopt.2.2.1, fun a ha ↦ ?_, hfr⟩
    rw [voronoi_measure_eq_one_of_isOptimalPointSet_one hopt ha]; exact zero_lt_one
  · have hstrict : paperQuantError n < paperQuantError (n - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        paperQuantError_succ_lt (n := n - 1) (by omega)
    obtain ⟨hcard, hpos⟩ := ncard_eq_and_voronoi_measure_pos_of_strict_decrease hn2 hstrict hopt
    exact ⟨hcard, hpos, hfr⟩

/-- Exact per-side cardinalities of `twoSideSet l m` on $S_1$ and $S_2$ for $\ell, m \ge 1$. -/
theorem ncard_twoSideSet_inter_sides {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ((twoSideSet l m : Set Plane) ∩ sideS1).ncard = l ∧
      ((twoSideSet l m : Set Plane) ∩ sideS2).ncard = m := by
  rw [twoSideSet_inter_sideS1 hl hm, twoSideSet_inter_sideS2 hl hm, Set.ncard_coe_finset,
    Set.ncard_coe_finset]
  exact ⟨card_gridS1Set (twoSideU_pos hl hm).ne', card_gridS2Set (twoSideV_pos hl hm).ne'⟩

/-! ### 4. Side-Occupancy Lower Bounds and $(\ell, 1)$ and $(\ell, 2)$ Closed Forms
(Lemmas 3.5–3.7) -/

private lemma optimalSet_side_ncard_ge {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) :
    m ≤ (α ∩ sideS1).ncard ∧ m ≤ (α ∩ sideS2).ncard := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : m ≤ k := by omega
    rw [(isPaperOptimalSet_even_iff (by omega)).1 hopt]
    obtain ⟨h1, h2⟩ := ncard_twoSideSet_inter_sides (l := k) (m := k) (by omega) (by omega); omega
  · have hk : m ≤ k := by omega
    rcases (isPaperOptimalSet_odd_iff (by omega)).1 hopt with rfl | rfl
    · obtain ⟨h1, h2⟩ := ncard_twoSideSet_inter_sides (l := k + 1) (m := k) (by omega) (by omega)
      omega
    · obtain ⟨h1, h2⟩ := ncard_twoSideSet_inter_sides (l := k) (m := k + 1) (by omega) (by omega)
      omega

/-- Every optimal set of $n$-points for $n \ge 2$ intersects both $S_1$ and $S_2$. -/
theorem optimalSet_intersects_both_sides {n : ℕ} (hn : 2 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) :
    (α ∩ sideS1).Nonempty ∧ (α ∩ sideS2).Nonempty := by
  obtain ⟨h1, h2⟩ := optimalSet_side_ncard_ge le_rfl hn hopt
  exact ⟨Set.nonempty_of_ncard_ne_zero (by omega), Set.nonempty_of_ncard_ne_zero (by omega)⟩

/-- For any $n \ge 3$ and any finite nonempty subset $\alpha$ of $S_1$ (or of $S_2$) of
cardinality at most $n$, `paperDistortion α` is at least $1 + \frac{1}{12 n^2} > 1$, whereas
$V_n \le V_3 < 1$. -/
theorem singleSide_distortion_ge_and_paperQuantError_lt_one {n : ℕ} (hn : 3 ≤ n)
    {α : Set Plane} (hfin : α.Finite) (hne : α.Nonempty)
    (hside : α ⊆ sideS1 ∨ α ⊆ sideS2) (hcard : α.ncard ≤ n) :
    1 + 1 / (12 * (n : ℝ) ^ 2) ≤ paperDistortion α ∧
      paperQuantError n ≤ paperQuantError 3 ∧ paperQuantError 3 < 1 := by
  let A := hfin.toFinset
  have hAne : A.Nonempty := hfin.toFinset_nonempty.2 hne
  have hAcard : A.card ≤ n := by rwa [← Set.ncard_eq_toFinset_card α hfin]
  have hge : 1 + 1 / (12 * (n : ℝ) ^ 2) ≤ paperDistortion α := by
    rcases hside with hs1 | hs2
    · simpa [A] using (paperDistortion_sideS1_ge_and_eq_iff (by omega) hAne
        (by simpa [A] using hs1) hAcard).1
    · simpa [A] using (paperDistortion_sideS2_ge_and_eq_iff (by omega) hAne
        (by simpa [A] using hs2) hAcard).1
  refine ⟨hge, constrainedQuantError_antitone baseUniformMeasure (by omega) hn
    constraintSet_nonempty, ?_⟩
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, paperQuantError_odd_all le_rfl]
  exact twoSideError_succ_lt_one le_rfl

/-- Cross-bisector coordinate between $a_\ell = \frac{(2 \ell - 1) u}{2}$ on $S_1$ and a single
point $(b_1, -(b_1 - 2)\sqrt{3})$ on $S_2$. -/
theorem crossBisector_grid_one_right (l : ℕ) (u b₁ : ℝ)
    (hne : (2 * (l : ℝ) - 1) * u / 2 ≠ b₁) :
    crossBisector ((2 * (l : ℝ) - 1) * u / 2) b₁ =
      (4 * b₁ ^ 2 - 12 * b₁ - (1 - 2 * (l : ℝ)) ^ 2 * u ^ 2 + 12) /
        (2 * b₁ - 2 * (l : ℝ) * u + u) := by
  rw [crossBisector_eq, div_eq_div_iff (sub_ne_zero.2 hne) (fun h0 ↦ hne (by linarith))]; ring

private lemma side_one_right_rad (l : ℕ) :
    (12 * (l : ℝ) ^ 2 + 1) * (12 * ((1 : ℕ) : ℝ) ^ 2 + 1) = 156 * (l : ℝ) ^ 2 + 13 := by
  norm_num; ring

/-- Closed-form identity for the optimal step parameter `twoSideU l 1` when $\ell \ge 2$. -/
theorem twoSideU_one_right {l : ℕ} (hl : 2 ≤ l) :
    twoSideU l 1 =
      -(Real.sqrt (156 * (l : ℝ) ^ 2 + 13) - 13 * (l : ℝ)) /
        (2 * ((l : ℝ) ^ 2 - 1)) := by
  have hL : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let L : ℝ := l
  let R : ℝ := Real.sqrt (156 * L ^ 2 + 13)
  have hLsq : 0 < L ^ 2 - 1 := by change 0 < (l : ℝ) ^ 2 - 1; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = 156 * L ^ 2 + 13 := Real.sq_sqrt (by positivity)
  rw [twoSideU_def, side_one_right_rad, Nat.cast_one, mul_one]
  change 1 / (2 * ((12 * L ^ 2 + 1) / R + L)) = -(R - 13 * L) / (2 * (L ^ 2 - 1))
  have hden_pos : 0 < 12 * L ^ 2 + 1 + L * R := by positivity
  have hsimp : 1 / (2 * ((12 * L ^ 2 + 1) / R + L)) = R / (2 * (12 * L ^ 2 + 1 + L * R)) := by
    field_simp [hR_pos.ne', hden_pos.ne']
  rw [hsimp, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * L * hR_sq

/-- Closed-form identity for the $S_2$ point coordinate $b_1 = 2 - \frac{v(\ell, 1)}{2}$ when
$\ell \ge 2$. -/
theorem twoSideV_one_right_coord {l : ℕ} (hl : 2 ≤ l) :
    2 - twoSideV l 1 / 2 =
      -(-20 * (l : ℝ) ^ 2 + Real.sqrt (156 * (l : ℝ) ^ 2 + 13) * (l : ℝ) + 7) /
        (4 * ((l : ℝ) ^ 2 - 1)) := by
  have hL : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let L : ℝ := l
  let R : ℝ := Real.sqrt (156 * L ^ 2 + 13)
  have hLsq : 0 < L ^ 2 - 1 := by change 0 < (l : ℝ) ^ 2 - 1; nlinarith
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = 156 * L ^ 2 + 13 := Real.sq_sqrt (by positivity)
  rw [twoSideV_def, side_one_right_rad, Nat.cast_one]
  change 2 - (1 / (2 * (L * (12 * 1 ^ 2 + 1) / R + 1))) / 2 =
    -(-20 * L ^ 2 + R * L + 7) / (4 * (L ^ 2 - 1))
  have hden_pos : 0 < 13 * L + R := by positivity
  have hinner : L * (12 * 1 ^ 2 + 1) / R + 1 = (13 * L + R) / R := by
    field_simp [hR_pos.ne']; ring
  have hsimp : 2 - (1 / (2 * (L * (12 * 1 ^ 2 + 1) / R + 1))) / 2 =
      (104 * L + 7 * R) / (4 * (13 * L + R)) := by
    rw [hinner]; field_simp [hR_pos.ne', hden_pos.ne']; ring
  rw [hsimp, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 4 * L * hR_sq

/-- Closed-form reciprocal expression for `twoSideError l 1` for every $\ell \in \mathbb{N}$. -/
theorem twoSideError_one_right (l : ℕ) :
    twoSideError l 1 =
      1 / (24 * (l : ℝ) / Real.sqrt (156 * (l : ℝ) ^ 2 + 13) +
        1 / (-12 * (l : ℝ) ^ 2 - 1) + 25 / 13) := by
  let L : ℝ := l
  let R : ℝ := Real.sqrt (156 * L ^ 2 + 13)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = 13 * (12 * L ^ 2 + 1) := by
    dsimp [R]; rw [Real.sq_sqrt (by positivity)]; ring
  have h12_pos : 0 < 12 * L ^ 2 + 1 := by positivity
  rw [twoSideError_def, side_one_right_rad, Nat.cast_one]
  change (156 * L ^ 2 + 13) / (12 * (24 * L ^ 2 * 1 ^ 2 + 2 * L * 1 * R + L ^ 2 + 1 ^ 2)) =
    1 / (24 * L / R + 1 / (-12 * L ^ 2 - 1) + 25 / 13)
  have ht1 : 24 * L / R = 24 * L * R / (13 * (12 * L ^ 2 + 1)) := by
    rw [← hR_sq]; field_simp [hR_pos.ne']
  have ht2 : 1 / (-12 * L ^ 2 - 1) = -13 / (13 * (12 * L ^ 2 + 1)) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]; ring
  have ht3 : (25 / 13 : ℝ) = 25 * (12 * L ^ 2 + 1) / (13 * (12 * L ^ 2 + 1)) := by
    field_simp [h12_pos.ne']
  have hsum : 24 * L / R + 1 / (-12 * L ^ 2 - 1) + 25 / 13 =
      12 * (25 * L ^ 2 + 2 * L * R + 1) / (13 * (12 * L ^ 2 + 1)) := by
    rw [ht1, ht2, ht3]; ring
  rw [hsum, one_div_div]; ring

/-- For every $\ell \ge 1$, `twoSideError l 1` strictly exceeds its asymptotic limit
$\frac{1}{4\sqrt{3/13} + 25/13}$, which in turn strictly exceeds $V_4 = \frac{49}{192}$. -/
theorem twoSideError_one_right_gt_limit_and_gt_paperQuantError_four {l : ℕ} (hl : 1 ≤ l) :
    1 / (4 * Real.sqrt (3 / 13) + 25 / 13) < twoSideError l 1 ∧
      paperQuantError 4 < 1 / (4 * Real.sqrt (3 / 13) + 25 / 13) := by
  let L : ℝ := l
  let R : ℝ := Real.sqrt (156 * L ^ 2 + 13)
  have hL0 : 0 < L := Nat.cast_pos.2 hl
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = 156 * L ^ 2 + 13 := Real.sq_sqrt (by positivity)
  have hterm_lt : 24 * L / R < 4 * Real.sqrt (3 / 13) := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, mul_pow, mul_pow, hR_sq,
      Real.sq_sqrt (by norm_num), div_lt_iff₀ (by positivity)]
    nlinarith
  have hneg : 1 / (-12 * L ^ 2 - 1) < 0 := div_neg_of_pos_of_neg zero_lt_one (by nlinarith)
  have hpos_err : 0 < twoSideError l 1 := by rw [twoSideError_def]; positivity
  rw [twoSideError_one_right l] at hpos_err ⊢
  refine ⟨one_div_lt_one_div_of_lt (one_div_pos.1 hpos_err) (by linarith), ?_⟩
  have hv4 : paperQuantError 4 = 49 / 192 :=
    (paperQuantError_even_all (k := 2) (by omega)).trans (by norm_num)
  rw [hv4, div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hlt_lin : 196 * Real.sqrt (3 / 13) < 1271 / 13 :=
    (sq_lt_sq₀ (by positivity) (by norm_num)).1
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Every optimal set of $n$-points for $n \ge 4$ contains at least two elements on $S_1$ and at
least two elements on $S_2$. -/
theorem optimalSet_two_per_side {n : ℕ} (hn : 4 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) :
    2 ≤ (α ∩ sideS1).ncard ∧ 2 ≤ (α ∩ sideS2).ncard :=
  optimalSet_side_ncard_ge (by omega) hn hopt

private lemma sqrt_side_two_right (l : ℕ) :
    Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) * (12 * ((2 : ℕ) : ℝ) ^ 2 + 1)) =
      7 * Real.sqrt (12 * (l : ℝ) ^ 2 + 1) := by
  rw [Real.sqrt_mul (by positivity),
    show 12 * ((2 : ℕ) : ℝ) ^ 2 + 1 = (7 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    mul_comm]

/-- Closed-form identity for the optimal step parameter `twoSideU l 2` for every
$\ell \in \mathbb{N}$. -/
theorem twoSideU_two_right (l : ℕ) :
    twoSideU l 2 =
      1 / ((4 / 7 : ℝ) * Real.sqrt (12 * (l : ℝ) ^ 2 + 1) + 2 * (l : ℝ)) := by
  let L : ℝ := l
  let S : ℝ := Real.sqrt (12 * L ^ 2 + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = 12 * L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [twoSideU_def, sqrt_side_two_right, Nat.cast_ofNat]
  change 1 / (2 * ((12 * L ^ 2 + 1) * 2 / (7 * S) + L)) = 1 / ((4 / 7 : ℝ) * S + 2 * L)
  congr 1; field_simp [hS_pos.ne']; linarith [hS_sq]

/-- Closed-form identity for the larger $S_2$ point coordinate $b_1 = 2 - \frac{v(\ell, 2)}{2}$
when $\ell \ge 3$. -/
theorem twoSideV_two_right_coord {l : ℕ} (hl : 3 ≤ l) :
    2 - twoSideV l 2 / 2 =
      (-32 * (l : ℝ) ^ 2 + 7 * Real.sqrt (12 * (l : ℝ) ^ 2 + 1) * (l : ℝ) + 30) /
        (16 - 4 * (l : ℝ) ^ 2) := by
  have hL : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  let L : ℝ := l
  let S : ℝ := Real.sqrt (12 * L ^ 2 + 1)
  have hden_ne : 16 - 4 * L ^ 2 ≠ 0 := by change 16 - 4 * (l : ℝ) ^ 2 ≠ 0; nlinarith
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = 12 * L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  rw [twoSideV_def, sqrt_side_two_right, Nat.cast_ofNat]
  change 2 - (1 / (2 * (L * (12 * 2 ^ 2 + 1) / (7 * S) + 2))) / 2 =
    (-32 * L ^ 2 + 7 * S * L + 30) / (16 - 4 * L ^ 2)
  have hden_pos : 0 < 7 * L + 2 * S := by positivity
  have hinner : L * (12 * 2 ^ 2 + 1) / (7 * S) + 2 = (7 * L + 2 * S) / S := by
    field_simp [hS_pos.ne']; ring
  have hsimp : 2 - (1 / (2 * (L * (12 * 2 ^ 2 + 1) / (7 * S) + 2))) / 2 =
      (56 * L + 15 * S) / (4 * (7 * L + 2 * S)) := by
    rw [hinner]; field_simp [hS_pos.ne', hden_pos.ne']; ring
  rw [hsimp, div_eq_div_iff (by positivity) hden_ne]
  linear_combination -56 * L * hS_sq

/-- Closed-form reciprocal expression for `twoSideError l 2` for every $\ell \in \mathbb{N}$. -/
theorem twoSideError_two_right (l : ℕ) :
    twoSideError l 2 =
      1 / (48 * (l : ℝ) / (7 * Real.sqrt (12 * (l : ℝ) ^ 2 + 1)) +
        1 / (-12 * (l : ℝ) ^ 2 - 1) + 97 / 49) := by
  let L : ℝ := l
  let S : ℝ := Real.sqrt (12 * L ^ 2 + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = 12 * L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have h12_pos : 0 < 12 * L ^ 2 + 1 := by positivity
  rw [twoSideError_def, sqrt_side_two_right, Nat.cast_ofNat]
  change (12 * L ^ 2 + 1) * (12 * 2 ^ 2 + 1) /
      (12 * (24 * L ^ 2 * 2 ^ 2 + 2 * L * 2 * (7 * S) + L ^ 2 + 2 ^ 2)) =
    1 / (48 * L / (7 * S) + 1 / (-12 * L ^ 2 - 1) + 97 / 49)
  have ht1 : 48 * L / (7 * S) = 336 * L * S / (49 * (12 * L ^ 2 + 1)) := by
    rw [← hS_sq]; field_simp [hS_pos.ne']; ring
  have ht2 : 1 / (-12 * L ^ 2 - 1) = -49 / (49 * (12 * L ^ 2 + 1)) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]; ring
  have ht3 : (97 / 49 : ℝ) = 97 * (12 * L ^ 2 + 1) / (49 * (12 * L ^ 2 + 1)) := by
    field_simp [h12_pos.ne']
  have hsum : 48 * L / (7 * S) + 1 / (-12 * L ^ 2 - 1) + 97 / 49 =
      12 * (97 * L ^ 2 + 28 * L * S + 4) / (49 * (12 * L ^ 2 + 1)) := by
    rw [ht1, ht2, ht3]; ring
  rw [hsum, one_div_div]; ring

/-- For every $\ell \ge 1$, `twoSideError l 2` strictly exceeds its asymptotic limit
$\frac{1}{8\sqrt{3}/7 + 97/49}$, which strictly exceeds $V_6 = \frac{109}{432}$ (and hence $V_n$
for all $n \ge 6$). -/
theorem twoSideError_two_right_gt_limit_and_gt_paperQuantError_six {l : ℕ} (hl : 1 ≤ l) :
    1 / (8 * Real.sqrt 3 / 7 + 97 / 49) < twoSideError l 2 ∧
      paperQuantError 6 < 1 / (8 * Real.sqrt 3 / 7 + 97 / 49) := by
  let L : ℝ := l
  let S : ℝ := Real.sqrt (12 * L ^ 2 + 1)
  have hL0 : 0 < L := Nat.cast_pos.2 hl
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = 12 * L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hterm_lt : 48 * L / (7 * S) < 8 * Real.sqrt 3 / 7 := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, div_pow, mul_pow, mul_pow, mul_pow,
      hS_sq, Real.sq_sqrt (by norm_num), div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hneg : 1 / (-12 * L ^ 2 - 1) < 0 := div_neg_of_pos_of_neg zero_lt_one (by nlinarith)
  have hpos_err : 0 < twoSideError l 2 := by rw [twoSideError_def]; positivity
  rw [twoSideError_two_right l] at hpos_err ⊢
  refine ⟨one_div_lt_one_div_of_lt (one_div_pos.1 hpos_err) (by linarith), ?_⟩
  have hv6 : paperQuantError 6 = 109 / 432 :=
    (paperQuantError_even_all (k := 3) (by omega)).trans (by norm_num)
  rw [hv6, div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hlt_lin : 6104 * Real.sqrt 3 / 49 < 10595 / 49 :=
    (sq_lt_sq₀ (by positivity) (by norm_num)).1
      (by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  linarith

/-- Every optimal set of $n$-points for $n \ge 6$ contains at least three elements on $S_1$ and at
least three elements on $S_2$. -/
theorem optimalSet_three_per_side {n : ℕ} (hn : 6 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) :
    3 ≤ (α ∩ sideS1).ncard ∧ 3 ≤ (α ∩ sideS2).ncard :=
  optimalSet_side_ncard_ge (by omega) hn hopt

/-! ### 5. Main Structure Theorem, Parity Splits, and Even-Index Corollary
(Theorem 3.8, Remark 3.9, Corollary 3.10) -/

/-- Explicit rational expression for the cross-bisector coordinate between
$a_\ell = \frac{(2 \ell - 1) u}{2}$ on $S_1$ and $b_m = 2 - \frac{(2 m - 1) v}{2}$ on $S_2$. -/
theorem crossBisector_grid_extremal (l m : ℕ) (u v : ℝ)
    (hne : (2 * (l : ℝ) - 1) * u / 2 ≠ 2 - (2 * (m : ℝ) - 1) * v / 2) :
    crossBisector ((2 * (l : ℝ) - 1) * u / 2) (2 - (2 * (m : ℝ) - 1) * v / 2) =
      (-4 * (l : ℝ) ^ 2 * u ^ 2 + 4 * (l : ℝ) * u ^ 2 + 4 * (m : ℝ) ^ 2 * v ^ 2 -
          4 * (m : ℝ) * v ^ 2 - 4 * (m : ℝ) * v - u ^ 2 + v ^ 2 + 2 * v + 4) /
        (-2 * (l : ℝ) * u - 2 * (m : ℝ) * v + u + v + 4) := by
  rw [crossBisector_eq, div_eq_div_iff (sub_ne_zero.2 hne) (fun h0 ↦ hne (by linarith))]; ring

/-- For any $n \ge 2$ and any optimal set $\alpha$ of $n$-points with
$\mathrm{card}(\alpha \cap S_1) = \ell$ and $\mathrm{card}(\alpha \cap S_2) = m$, one has
$\ell, m \ge 1$, $\ell + m = n$, $\alpha = \mathrm{twoSideSet}\,\ell\,m$, and
$V_n = \mathrm{twoSideError}\,\ell\,m$. -/
theorem optimalSet_eq_twoSideSet_of_card_sides_ge_two {n l m : ℕ} (hn : 2 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) (hl_card : (α ∩ sideS1).ncard = l)
    (hm_card : (α ∩ sideS2).ncard = m) :
    1 ≤ l ∧ 1 ≤ m ∧ l + m = n ∧
      α = (twoSideSet l m : Set Plane) ∧ paperQuantError n = twoSideError l m := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    have hαeq := (isPaperOptimalSet_even_iff hk).1 hopt
    rw [hαeq] at hl_card hm_card
    obtain ⟨hc1, hc2⟩ := ncard_twoSideSet_inter_sides hk hk
    rw [hl_card.symm.trans hc1, hm_card.symm.trans hc2]
    exact ⟨hk, hk, by omega, hαeq, paperQuantError_even_eq_twoSideError hk⟩
  · have hk : 1 ≤ k := by omega
    have hk1 : 1 ≤ k + 1 := by omega
    rcases (isPaperOptimalSet_odd_iff hk).1 hopt with hαeq | hαeq
    · rw [hαeq] at hl_card hm_card
      obtain ⟨hc1, hc2⟩ := ncard_twoSideSet_inter_sides hk1 hk
      rw [hl_card.symm.trans hc1, hm_card.symm.trans hc2]
      exact ⟨hk1, hk, by omega, hαeq, paperQuantError_odd_all hk⟩
    · rw [hαeq] at hl_card hm_card
      obtain ⟨hc1, hc2⟩ := ncard_twoSideSet_inter_sides hk hk1
      rw [hl_card.symm.trans hc1, hm_card.symm.trans hc2]
      exact ⟨hk, hk1, by omega, hαeq,
        (paperQuantError_odd_all hk).trans (twoSideError_symm (k + 1) k)⟩

/-- Structure of optimal $n$-point sets for $n \ge 6$: for any optimal set $\alpha$ of $n$-points
with $\mathrm{card}(\alpha \cap S_1) = \ell$ and $\mathrm{card}(\alpha \cap S_2) = m$, one has
$\ell, m \ge 3$, $\ell + m = n$, $\alpha = \mathrm{twoSideSet}\,\ell\,m$, and
$V_n = \mathrm{twoSideError}\,\ell\,m$. -/
theorem optimalSet_eq_twoSideSet_of_card_sides {n l m : ℕ} (hn : 6 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) (hl_card : (α ∩ sideS1).ncard = l)
    (hm_card : (α ∩ sideS2).ncard = m) :
    3 ≤ l ∧ 3 ≤ m ∧ l + m = n ∧
      α = (twoSideSet l m : Set Plane) ∧ paperQuantError n = twoSideError l m := by
  obtain ⟨hl3, hm3⟩ := optimalSet_three_per_side hn hopt
  obtain ⟨-, -, hsum, hαeq, herr⟩ :=
    optimalSet_eq_twoSideSet_of_card_sides_ge_two (by omega) hopt hl_card hm_card
  exact ⟨hl_card ▸ hl3, hm_card ▸ hm3, hsum, hαeq, herr⟩

/-- Structure of optimal $n$-point sets given per-side counts $\ell, m \ge 3$: one necessarily has
$n = \ell + m \ge 6$, $\alpha = \mathrm{twoSideSet}\,\ell\,m$, and
$V_n = \mathrm{twoSideError}\,\ell\,m$. -/
theorem optimalSet_eq_twoSideSet_of_three_le_sides {n l m : ℕ} {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) (hl_card : (α ∩ sideS1).ncard = l)
    (hm_card : (α ∩ sideS2).ncard = m) (hl : 3 ≤ l) (hm : 3 ≤ m) :
    6 ≤ n ∧ l + m = n ∧
      α = (twoSideSet l m : Set Plane) ∧ paperQuantError n = twoSideError l m := by
  have hn1 : 1 ≤ n := hopt.2.2.1.trans hopt.2.2.2.1
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn_eq : n = 1 := by omega
    subst hn_eq
    have hle1 : (α ∩ sideS1).ncard ≤ α.ncard := Set.ncard_le_ncard Set.inter_subset_left hopt.1
    have hαle : α.ncard ≤ 1 := hopt.2.2.2.1
    omega
  obtain ⟨-, -, hsum, hαeq, herr⟩ :=
    optimalSet_eq_twoSideSet_of_card_sides_ge_two hn2 hopt hl_card hm_card
  exact ⟨by omega, hsum, hαeq, herr⟩

/-- Parity characterization of the side counts $(\ell, m)$ of any optimal $n$-point set for
$n \ge 2$: if $n = 2k$, then $\ell = m = k$; if $n = 2k + 1$, then $(\ell, m) = (k + 1, k)$ or
$(\ell, m) = (k, k + 1)$. -/
theorem optimalSet_card_sides_even_odd {n : ℕ} (hn : 2 ≤ n) {α : Set Plane}
    (hopt : IsPaperOptimalSet n α) :
    (∀ k : ℕ, n = 2 * k → (α ∩ sideS1).ncard = k ∧ (α ∩ sideS2).ncard = k) ∧
      (∀ k : ℕ, n = 2 * k + 1 →
        ((α ∩ sideS1).ncard = k + 1 ∧ (α ∩ sideS2).ncard = k) ∨
          ((α ∩ sideS1).ncard = k ∧ (α ∩ sideS2).ncard = k + 1)) := by
  refine ⟨fun k hnk ↦ ?_, fun k hnk ↦ ?_⟩
  · subst hnk; have hk : 1 ≤ k := by omega
    rw [(isPaperOptimalSet_even_iff hk).1 hopt]; exact ncard_twoSideSet_inter_sides hk hk
  · subst hnk; have hk : 1 ≤ k := by omega
    rcases (isPaperOptimalSet_odd_iff hk).1 hopt with rfl | rfl
    · exact Or.inl (ncard_twoSideSet_inter_sides (by omega) hk)
    · exact Or.inr (ncard_twoSideSet_inter_sides hk (by omega))

/-- For every even integer $n = 2k \ge 6$ ($k \ge 3$), `twoSideSet k k` is the unique optimal set
of $2k$-points (with $k \ge 3$ points on each side) and $V_{2k} = \frac{1}{48}(12 + \frac{1}{k^2})$.
-/
theorem optimalSet_and_error_even_ge_six {k : ℕ} (hk : 3 ≤ k) :
    (∀ α : Set Plane, IsPaperOptimalSet (2 * k) α ↔ α = (twoSideSet k k : Set Plane)) ∧
      IsPaperOptimalSet (2 * k) (twoSideSet k k : Set Plane) ∧
      3 ≤ ((twoSideSet k k : Set Plane) ∩ sideS1).ncard ∧
      3 ≤ ((twoSideSet k k : Set Plane) ∩ sideS2).ncard ∧
      paperQuantError (2 * k) = (1 / 48 : ℝ) * (12 + 1 / (k : ℝ) ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hc1, hc2⟩ := ncard_twoSideSet_inter_sides hk1 hk1
  exact ⟨fun _ ↦ isPaperOptimalSet_even_iff hk1, isPaperOptimalSet_twoSideSet_diag hk1,
    by omega, by omega, paperQuantError_even_all hk1⟩

/-! ### 6. Explicit Optimal Configurations and Errors for $n = 6, 7, 8, 9$
(Examples 3.11–3.12 and Figure 1) -/

private lemma icc_one_three : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma icc_one_four : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma twoSideU_sqrt_div (l m : ℕ) :
    twoSideU l m =
      1 / (2 * ((m : ℝ) * Real.sqrt ((12 * (l : ℝ) ^ 2 + 1) / (12 * (m : ℝ) ^ 2 + 1)) +
        (l : ℝ))) := by
  have hP : 0 < 12 * (l : ℝ) ^ 2 + 1 := by positivity
  have hQ : 0 < 12 * (m : ℝ) ^ 2 + 1 := by positivity
  have hsP : Real.sqrt (12 * (l : ℝ) ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hsQ : Real.sqrt (12 * (m : ℝ) ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  rw [twoSideU_def, Real.sqrt_mul hP.le, Real.sqrt_div hP.le]
  congr 2; field_simp [hsP, hsQ]; linear_combination -(m : ℝ) * Real.sq_sqrt hP.le

private lemma twoSideV_sqrt_div (l m : ℕ) :
    twoSideV l m =
      1 / (2 * (l : ℝ) * Real.sqrt ((12 * (m : ℝ) ^ 2 + 1) / (12 * (l : ℝ) ^ 2 + 1)) +
        2 * (m : ℝ)) := by
  have hP : 0 < 12 * (l : ℝ) ^ 2 + 1 := by positivity
  have hQ : 0 < 12 * (m : ℝ) ^ 2 + 1 := by positivity
  have hsP : Real.sqrt (12 * (l : ℝ) ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hP).ne'
  have hsQ : Real.sqrt (12 * (m : ℝ) ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  rw [twoSideV_def, Real.sqrt_mul hP.le, Real.sqrt_div hQ.le]
  congr 1; field_simp [hsP, hsQ]; linear_combination -(l : ℝ) * Real.sq_sqrt hQ.le

/-- Optimal left step parameter $u(3, 3) = 1 / 12$ for $n = 6$. -/
theorem twoSideU_three_three : twoSideU 3 3 = 1 / 12 := by
  rw [twoSideU_diag (by omega)]; norm_num

/-- Optimal right step parameter $v(3, 3) = 1 / 12$ for $n = 6$. -/
theorem twoSideV_three_three : twoSideV 3 3 = 1 / 12 := by
  rw [twoSideV_diag (by omega)]; norm_num

/-- Sixth constrained quantization error $V_6 = 109 / 432$. -/
theorem paperQuantError_six : paperQuantError 6 = 109 / 432 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, paperQuantError_even_all (by omega)]; norm_num

/-- Explicit six-point coordinate description of `twoSideSet 3 3`. -/
theorem twoSideSet_three_three_eq :
    (twoSideSet 3 3 : Set Plane) =
      {pt (1 / 24) (1 / (8 * Real.sqrt 3)),
       pt (1 / 8) (Real.sqrt 3 / 8),
       pt (5 / 24) (5 / (8 * Real.sqrt 3)),
       pt (43 / 24) (5 / (8 * Real.sqrt 3)),
       pt (15 / 8) (Real.sqrt 3 / 8),
       pt (47 / 24) (1 / (8 * Real.sqrt 3))} := by
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [twoSideSet_def, twoSideU_three_three, twoSideV_three_three, Finset.coe_union,
    gridS1Set_def, gridS2Set_def, icc_one_three]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  have hp1 : sideS1Pt ((2 * ((1 : ℕ) : ℝ) - 1) * (1 / 12) / 2) =
      pt (1 / 24) (1 / (8 * Real.sqrt 3)) := by
    rw [sideS1Pt_eq, pt_inj]; refine ⟨by norm_num, ?_⟩
    field_simp [hs3]; push_cast; rw [hsq3]; norm_num
  have hp2 : sideS1Pt ((2 * ((2 : ℕ) : ℝ) - 1) * (1 / 12) / 2) =
      pt (1 / 8) (Real.sqrt 3 / 8) := by
    rw [sideS1Pt_eq, pt_inj]; refine ⟨by norm_num, ?_⟩; push_cast; ring
  have hp3 : sideS1Pt ((2 * ((3 : ℕ) : ℝ) - 1) * (1 / 12) / 2) =
      pt (5 / 24) (5 / (8 * Real.sqrt 3)) := by
    rw [sideS1Pt_eq, pt_inj]; refine ⟨by norm_num, ?_⟩
    field_simp [hs3]; push_cast; rw [hsq3]; norm_num
  have hq1 : sideS2Pt (2 - (2 * ((1 : ℕ) : ℝ) - 1) * (1 / 12) / 2) =
      pt (47 / 24) (1 / (8 * Real.sqrt 3)) := by
    rw [sideS2Pt_eq, pt_inj]; refine ⟨by norm_num, ?_⟩
    field_simp [hs3]; push_cast; rw [hsq3]; norm_num
  have hq2 : sideS2Pt (2 - (2 * ((2 : ℕ) : ℝ) - 1) * (1 / 12) / 2) =
      pt (15 / 8) (Real.sqrt 3 / 8) := by
    rw [sideS2Pt_eq, pt_inj]; refine ⟨by norm_num, ?_⟩; push_cast; ring
  have hq3 : sideS2Pt (2 - (2 * ((3 : ℕ) : ℝ) - 1) * (1 / 12) / 2) =
      pt (43 / 24) (5 / (8 * Real.sqrt 3)) := by
    rw [sideS2Pt_eq, pt_inj]; refine ⟨by norm_num, ?_⟩
    field_simp [hs3]; push_cast; rw [hsq3]; norm_num
  rw [hp1, hp2, hp3, hq1, hq2, hq3]
  ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- `twoSideSet 3 3` is the unique optimal set of six points. -/
theorem isPaperOptimalSet_six_iff {α : Set Plane} :
    IsPaperOptimalSet 6 α ↔ α = (twoSideSet 3 3 : Set Plane) := by
  simpa using isPaperOptimalSet_even_iff (k := 3) (by omega) (α := α)

/-- Optimal left step parameter $u(4, 3) = \frac{1}{2(3\sqrt{193/109} + 4)}$ for $n = 7$. -/
theorem twoSideU_four_three :
    twoSideU 4 3 = 1 / (2 * (3 * Real.sqrt (193 / 109) + 4)) := by
  rw [twoSideU_sqrt_div]; norm_num

/-- Optimal right step parameter $v(4, 3) = \frac{1}{8\sqrt{109/193} + 6}$ for $n = 7$. -/
theorem twoSideV_four_three :
    twoSideV 4 3 = 1 / (8 * Real.sqrt (109 / 193) + 6) := by
  rw [twoSideV_sqrt_div]; norm_num

/-- Seventh constrained quantization error
$V_7 = \frac{21037}{288 \sqrt{21037} + 41772}$. -/
theorem paperQuantError_seven :
    paperQuantError 7 = 21037 / (288 * Real.sqrt 21037 + 41772) := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, paperQuantError_odd_all (by omega), twoSideError_def]
  rw [show (12 * ((4 : ℕ) : ℝ) ^ 2 + 1) * (12 * ((3 : ℕ) : ℝ) ^ 2 + 1) = 21037 by norm_num]
  push_cast; ring_nf

/-- `twoSideSet 4 3` is an optimal set of seven points. -/
theorem isPaperOptimalSet_seven_four_three :
    IsPaperOptimalSet 7 (twoSideSet 4 3 : Set Plane) := by
  simpa using isPaperOptimalSet_twoSideSet_succ_left (k := 3) (by omega)

/-- Complete characterization of optimal sets of seven points. -/
theorem isPaperOptimalSet_seven_iff {α : Set Plane} :
    IsPaperOptimalSet 7 α ↔
      α = (twoSideSet 4 3 : Set Plane) ∨ α = (twoSideSet 3 4 : Set Plane) := by
  simpa using isPaperOptimalSet_odd_iff (k := 3) (by omega) (α := α)

/-- Optimal left step parameter $u(4, 4) = 1 / 16$ for $n = 8$. -/
theorem twoSideU_four_four : twoSideU 4 4 = 1 / 16 := by
  rw [twoSideU_diag (by omega)]; norm_num

/-- Optimal right step parameter $v(4, 4) = 1 / 16$ for $n = 8$. -/
theorem twoSideV_four_four : twoSideV 4 4 = 1 / 16 := by
  rw [twoSideV_diag (by omega)]; norm_num

/-- Eighth constrained quantization error $V_8 = 193 / 768$. -/
theorem paperQuantError_eight : paperQuantError 8 = 193 / 768 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, paperQuantError_even_all (by omega)]; norm_num

/-- Explicit eight-point configuration `twoSideSet 4 4` on $S_1$ and $S_2$. -/
theorem twoSideSet_four_four_eq :
    (twoSideSet 4 4 : Set Plane) =
      {sideS1Pt (1 / 32), sideS1Pt (3 / 32), sideS1Pt (5 / 32), sideS1Pt (7 / 32),
       sideS2Pt (57 / 32), sideS2Pt (59 / 32), sideS2Pt (61 / 32), sideS2Pt (63 / 32)} := by
  rw [twoSideSet_def, twoSideU_four_four, twoSideV_four_four, Finset.coe_union,
    gridS1Set_def, gridS2Set_def, icc_one_four]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  norm_num; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- `twoSideSet 4 4` is an optimal set of eight points. -/
theorem isPaperOptimalSet_eight_four_four :
    IsPaperOptimalSet 8 (twoSideSet 4 4 : Set Plane) := by
  simpa using isPaperOptimalSet_twoSideSet_diag (k := 4) (by omega)

/-- `twoSideSet 4 4` is the unique optimal set of eight points. -/
theorem isPaperOptimalSet_eight_iff {α : Set Plane} :
    IsPaperOptimalSet 8 α ↔ α = (twoSideSet 4 4 : Set Plane) := by
  simpa using isPaperOptimalSet_even_iff (k := 4) (by omega) (α := α)

/-- Optimal left step parameter $u(5, 4) = \frac{1}{2(4\sqrt{301/193} + 5)}$ for $n = 9$. -/
theorem twoSideU_five_four :
    twoSideU 5 4 = 1 / (2 * (4 * Real.sqrt (301 / 193) + 5)) := by
  rw [twoSideU_sqrt_div]; norm_num

/-- Optimal right step parameter $v(5, 4) = \frac{1}{10\sqrt{193/301} + 8}$ for $n = 9$. -/
theorem twoSideV_five_four :
    twoSideV 5 4 = 1 / (10 * Real.sqrt (193 / 301) + 8) := by
  rw [twoSideV_sqrt_div]; norm_num

/-- Ninth constrained quantization error
$V_9 = \mathrm{twoSideError}\,5\,4 = \frac{58093}{480\sqrt{58093} + 115692}$. -/
theorem paperQuantError_nine :
    paperQuantError 9 = twoSideError 5 4 ∧
      paperQuantError 9 = 58093 / (480 * Real.sqrt 58093 + 115692) := by
  have h9 : paperQuantError 9 = twoSideError 5 4 := by
    simpa using paperQuantError_odd_all (k := 4) (by omega)
  refine ⟨h9, ?_⟩
  rw [h9, twoSideError_def,
    show (12 * ((5 : ℕ) : ℝ) ^ 2 + 1) * (12 * ((4 : ℕ) : ℝ) ^ 2 + 1) = 58093 by norm_num]
  push_cast; ring_nf

/-- `twoSideSet 5 4` is an optimal set of nine points. -/
theorem isPaperOptimalSet_nine_five_four :
    IsPaperOptimalSet 9 (twoSideSet 5 4 : Set Plane) := by
  simpa using isPaperOptimalSet_twoSideSet_succ_left (k := 4) (by omega)

/-- Complete characterization of optimal sets of nine points. -/
theorem isPaperOptimalSet_nine_iff {α : Set Plane} :
    IsPaperOptimalSet 9 α ↔
      α = (twoSideSet 5 4 : Set Plane) ∨ α = (twoSideSet 4 5 : Set Plane) := by
  simpa using isPaperOptimalSet_odd_iff (k := 4) (by omega) (α := α)

end Papers.arxiv_2312_16615
