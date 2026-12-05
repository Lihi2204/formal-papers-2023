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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Constrained Quantizers for $1 \le n \le 5$

This module formalizes under standard Lean axioms the exact constrained quantization errors,
optimal $n$-point configurations, intermediate case-split distortion formulas, and complete
uniqueness/symmetry classifications for $1 \le n \le 5$ from Section 3 (and Figure 1) of Biteng,
Caguiat, Deb, Roychowdhury, and Villanueva, *Constrained quantization for a uniform distribution*
(`arXiv:2312.16615v1`).

## Main declarations

- `paperDistortion_singleton_sideS1Pt`, `paperDistortion_singleton_sideS2Pt`,
  `paperQuantError_one`, `isPaperOptimalSet_one_left`, `isPaperOptimalSet_one_right`,
  `isPaperOptimalSet_one_iff`: singleton distortion quadratics on $S_1$ and $S_2$, exact error
  $V_1 = 13/12$, and complete characterization of all optimal $1$-point sets.
- `paperDistortion_pair_sideS1Pt`, `paperDistortion_pair_sideS1Pt_min_iff`,
  `paperDistortion_sideS1_two_min_iff`, `paperDistortion_sideS2_two_min_iff`,
  `paperDistortion_pair_sideS1Pt_sideS2Pt`, `paperDistortion_pair_sideS1Pt_sideS2Pt_min_iff`,
  `paperQuantError_two`, `isPaperOptimalSet_two`, `isPaperOptimalSet_two_iff`: explicit two-point
  distortion formulas and minima for same-side and two-side configurations, exact error
  $V_2 = 13/48$, and unique optimal $2$-point set.
- `paperDistortion_triple_sideS1Pt`, `paperDistortion_triple_sideS1Pt_min_iff`,
  `opt3A1`, `opt3A2`, `opt3B1`, `optSet3Left`, `twoSideSet_two_one`, `twoSideError_two_one`,
  `paperQuantError_three`, `paperQuantError_three_lt_one`, `isPaperOptimalSet_three_left`,
  `isPaperOptimalSet_three_right`, `isPaperOptimalSet_three_iff`: three-point same-side cubic
  distortion formula, rationalized $(2, 1)$ coordinates and error, strict bound $V_3 < 1$, and
  complete classification of optimal $3$-point sets up to reflection across $x = 1$.
- `optSet4`, `twoSideSet_two_two`, `twoSideError_two_two`, `paperQuantError_four`,
  `isPaperOptimalSet_four`, `isPaperOptimalSet_four_iff`: unique optimal $4$-point configuration
  and exact error $V_4 = 49/192$.
- `opt5U`, `opt5V`, `optSet5Left`, `twoSideU_three_two`, `twoSideV_three_two`,
  `twoSideSet_three_two`, `twoSideError_three_two`, `paperQuantError_five`,
  `isPaperOptimalSet_five_left`, `isPaperOptimalSet_five_right`, `isPaperOptimalSet_five_iff`:
  rationalized $(3, 2)$ step sizes and error for $n = 5$, and complete classification of optimal
  $5$-point sets up to reflection across $x = 1$.

## Source correspondence

- Section 3 (`main.tex`, lines 295–416) and Figure 1 (lines
  659–720):
  - Proposition 3.1 (lines 299–319, $n = 1$): `paperDistortion_singleton_sideS1Pt`,
    `paperDistortion_singleton_sideS2Pt`, `paperQuantError_one`, `isPaperOptimalSet_one_left`,
    `isPaperOptimalSet_one_right`, `isPaperOptimalSet_one_iff`.
  - Proposition 3.2 (`\label{propD1}`, lines 321–359, $n = 2$):
    `paperDistortion_pair_sideS1Pt`, `paperDistortion_pair_sideS1Pt_min_iff`,
    `paperDistortion_sideS1_two_min_iff`, `paperDistortion_sideS2_two_min_iff`,
    `paperDistortion_pair_sideS1Pt_sideS2Pt`, `paperDistortion_pair_sideS1Pt_sideS2Pt_min_iff`,
    `paperQuantError_two`, `isPaperOptimalSet_two`, `isPaperOptimalSet_two_iff`.
  - Proposition 3.3 (`\label{propD2}`, lines 363–404, $n = 3$):
    `paperDistortion_triple_sideS1Pt`, `paperDistortion_triple_sideS1Pt_min_iff`, `opt3A1`,
    `opt3A2`, `opt3B1`, `optSet3Left`, `twoSideSet_two_one`, `twoSideError_two_one`,
    `paperQuantError_three`, `paperQuantError_three_lt_one`, `isPaperOptimalSet_three_left`,
    `isPaperOptimalSet_three_right`, `isPaperOptimalSet_three_iff`.
  - Remark 3.4 (`\label{remD1}`, lines 407–415, $n = 4, 5$): `optSet4`, `twoSideSet_two_two`,
    `twoSideError_two_two`, `paperQuantError_four`, `isPaperOptimalSet_four`,
    `isPaperOptimalSet_four_iff`, `opt5U`, `opt5V`, `optSet5Left`, `twoSideU_three_two`,
    `twoSideV_three_two`, `twoSideSet_three_two`, `twoSideError_three_two`,
    `paperQuantError_five`, `isPaperOptimalSet_five_left`, `isPaperOptimalSet_five_right`,
    `isPaperOptimalSet_five_iff`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_16615

/-! ### 1. Elementary Integral and Constraint-Partition Helpers -/

private lemma intervalIntegral_quad (L R c₂ c₁ c₀ : ℝ) :
    ∫ x in L..R, (c₂ * x ^ 2 + c₁ * x + c₀) =
      c₂ * (R ^ 3 - L ^ 3) / 3 + c₁ * (R ^ 2 - L ^ 2) / 2 + c₀ * (R - L) := by
  have hderiv : ∀ x ∈ Set.uIcc L R,
      HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 3 / 3 + c₁ * t ^ 2 / 2 + c₀ * t)
        (c₂ * x ^ 2 + c₁ * x + c₀) x := fun x _ ↦ by
    have h1 : c₂ * (↑(3 : ℕ) * x ^ (3 - 1)) / 3 + c₁ * (↑(2 : ℕ) * x ^ (2 - 1)) / 2 + c₀ * 1 =
        c₂ * x ^ 2 + c₁ * x + c₀ := by ring
    exact h1 ▸ (((((hasDerivAt_pow 3 x).const_mul c₂).div_const 3).add
      (((hasDerivAt_pow 2 x).const_mul c₁).div_const 2)).add ((hasDerivAt_id x).const_mul c₀))
  have hcont : Continuous (fun x : ℝ ↦ c₂ * x ^ 2 + c₁ * x + c₀) :=
    ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable L R)]
  ring

/-- Every finite subset of `constraintSet` either lies wholly in `sideS1`, lies wholly in `sideS2`,
or splits into disjoint nonempty `Finset`s on `sideS1` and `sideS2`. -/
private lemma partition_constraint_finset {A : Finset Plane}
    (hsub : (A : Set Plane) ⊆ constraintSet) :
    (A : Set Plane) ⊆ sideS1 ∨ (A : Set Plane) ⊆ sideS2 ∨
      ∃ A₁ A₂ : Finset Plane, A₁.Nonempty ∧ A₂.Nonempty ∧
        (A₁ : Set Plane) ⊆ sideS1 ∧ (A₂ : Set Plane) ⊆ sideS2 ∧
        Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧ A₁.card + A₂.card = A.card := by
  classical
  by_cases h1 : (A : Set Plane) ⊆ sideS1
  · exact Or.inl h1
  · by_cases h2 : (A : Set Plane) ⊆ sideS2
    · exact Or.inr (Or.inl h2)
    · right; right
      let A₁ : Finset Plane := A.filter (· ∈ sideS1)
      let A₂ : Finset Plane := A \ A₁
      have hA₁_ne : A₁.Nonempty := by
        obtain ⟨p, hpA, hpnot2⟩ := Set.not_subset.1 h2
        rcases hsub hpA with hp1 | hp2
        · exact ⟨p, Finset.mem_filter.2 ⟨hpA, hp1⟩⟩
        · exact absurd hp2 hpnot2
      have hA₂_ne : A₂.Nonempty := by
        obtain ⟨q, hqA, hqnot1⟩ := Set.not_subset.1 h1
        exact ⟨q, Finset.mem_sdiff.2 ⟨hqA, fun h ↦ hqnot1 (Finset.mem_filter.1 h).2⟩⟩
      have hA₁_sub : (A₁ : Set Plane) ⊆ sideS1 := fun p hp ↦ (Finset.mem_filter.1 hp).2
      have hA₂_sub : (A₂ : Set Plane) ⊆ sideS2 := fun q hq ↦ by
        obtain ⟨hqA, hqnot⟩ := Finset.mem_sdiff.1 hq
        exact (hsub hqA).resolve_left fun hq1 ↦ hqnot (Finset.mem_filter.2 ⟨hqA, hq1⟩)
      have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_self_right
      have hunion : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset (Finset.filter_subset _ A)
      exact ⟨A₁, A₂, hA₁_ne, hA₂_ne, hA₁_sub, hA₂_sub, hdisj, hunion,
        (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)⟩

private lemma exists_twoSide_split_of_lt_one {n : ℕ} (hn : 1 ≤ n) {A : Finset Plane}
    (hA : A.Nonempty) (hAsub : (A : Set Plane) ⊆ constraintSet) (hAcard : A.card ≤ n)
    (hlt1 : paperDistortion (A : Set Plane) < 1 + 1 / (12 * (n : ℝ) ^ 2)) :
    ∃ A₁ A₂ : Finset Plane, A₁.Nonempty ∧ A₂.Nonempty ∧
      (A₁ : Set Plane) ⊆ sideS1 ∧ (A₂ : Set Plane) ⊆ sideS2 ∧
      A₁ ∪ A₂ = A ∧ A₁.card + A₂.card ≤ n := by
  rcases partition_constraint_finset hAsub with h1 | h2 |
    ⟨A₁, A₂, hA₁, hA₂, hA₁S1, hA₂S2, _, hunion, hsum⟩
  · exact absurd hlt1 (not_lt.2 (paperDistortion_sideS1_ge_and_eq_iff hn hA h1 hAcard).1)
  · exact absurd hlt1 (not_lt.2 (paperDistortion_sideS2_ge_and_eq_iff hn hA h2 hAcard).1)
  · exact ⟨A₁, A₂, hA₁, hA₂, hA₁S1, hA₂S2, hunion, hsum.trans_le hAcard⟩

/-- General even-$2k$ optimal set reduction: whenever `twoSideError k k < 1` ($k \ge 1$), the
$2k$-th constrained quantization error is `twoSideError k k` and `twoSideSet k k` is the unique
optimal $2k$-point set. -/
private lemma quantError_and_optimal_even {k : ℕ} (hk : 1 ≤ k) (hlt1 : twoSideError k k < 1) :
    paperQuantError (2 * k) = twoSideError k k ∧
      ∀ α : Set Plane, IsPaperOptimalSet (2 * k) α ↔ α = (twoSideSet k k : Set Plane) := by
  have hpos_term : (0 : ℝ) < 1 / (12 * ((2 * k : ℕ) : ℝ) ^ 2) := by positivity
  have hfeas_sub := twoSideSet_subset_constraintSet hk hk
  have hfeas_card : (twoSideSet k k).card = 2 * k := by rw [card_twoSideSet hk hk]; omega
  have hfeas_dist := paperDistortion_twoSideSet hk hk
  have hlower : ∀ A : Finset Plane, A.Nonempty → (A : Set Plane) ⊆ constraintSet →
      A.card ≤ 2 * k → twoSideError k k ≤ paperDistortion (A : Set Plane) ∧
        (paperDistortion (A : Set Plane) = twoSideError k k → A = twoSideSet k k) := by
    intro A hA hAsub hAcard
    by_cases hbig : 1 + 1 / (12 * ((2 * k : ℕ) : ℝ) ^ 2) ≤ paperDistortion (A : Set Plane)
    · exact ⟨by linarith, fun heq ↦ absurd heq (by linarith)⟩
    · obtain ⟨A₁, A₂, hA₁, hA₂, hA₁S1, hA₂S2, hunion, hsum⟩ :=
        exists_twoSide_split_of_lt_one (by omega) hA hAsub hAcard (lt_of_not_ge hbig)
      have hl1 : 1 ≤ A₁.card := Finset.card_pos.2 hA₁
      have hm1 : 1 ≤ A₂.card := Finset.card_pos.2 hA₂
      have ⟨h2ge, h2eq⟩ := paperDistortion_twoSide_ge_and_eq_iff hl1 hm1 hA₁ hA₂ hA₁S1 hA₂S2
        le_rfl le_rfl
      have ⟨hbge, hbeq⟩ := twoSideError_even_min_iff hk hl1 hm1 hsum
      rw [hunion] at h2ge h2eq
      refine ⟨hbge.trans h2ge, fun heq ↦ ?_⟩
      obtain ⟨hlk, hmk⟩ := hbeq.1 (by linarith)
      obtain ⟨hA₁_eq, hA₂_eq⟩ := h2eq.1 (by linarith)
      rw [hlk, hmk] at hA₁_eq hA₂_eq
      rw [← hunion, hA₁_eq, hA₂_eq, ← twoSideSet_def]
  have hquant : paperQuantError (2 * k) = twoSideError k k := le_antisymm
    (hfeas_dist ▸ constrainedQuantError_le_of_finset hfeas_sub (by omega) hfeas_card.le)
    (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      (by omega)) fun _ ⟨A, hAsub, hA1, hAcard, hv⟩ ↦
        hv ▸ (hlower A (Finset.card_pos.1 hA1) hAsub hAcard).1)
  refine ⟨hquant, fun α ↦ ⟨fun hopt ↦ ?_, fun hα ↦ hα ▸ isOptimalPointSet_coe_finset_iff.2
      ⟨hfeas_sub, by omega, hfeas_card.le, hfeas_dist.trans hquant.symm⟩⟩⟩
  rcases isOptimalPointSet_iff.1 hopt with ⟨hfin, hsub, h1, hn, herr⟩
  let A : Finset Plane := hfin.toFinset
  have hAcoe : (A : Set Plane) = α := hfin.coe_toFinset
  have hA1 : 1 ≤ A.card := by simpa [A, Set.ncard_eq_toFinset_card α hfin] using h1
  have hAn : A.card ≤ 2 * k := by simpa [A, Set.ncard_eq_toFinset_card α hfin] using hn
  rw [← hAcoe, (hlower A (Finset.card_pos.1 hA1) (hAcoe.symm ▸ hsub) hAn).2
    (by rw [hAcoe]; exact herr.trans hquant)]

/-- General odd-$(2k+1)$ optimal set reduction: whenever `twoSideError (k + 1) k < 1` ($k \ge 1$),
the $(2k+1)$-st constrained quantization error is `twoSideError (k + 1) k` and the optimal
$(2k+1)$-point sets are precisely `twoSideSet (k + 1) k` and `twoSideSet k (k + 1)`. -/
private lemma quantError_and_optimal_odd {k : ℕ} (hk : 1 ≤ k)
    (hlt1 : twoSideError (k + 1) k < 1) :
    paperQuantError (2 * k + 1) = twoSideError (k + 1) k ∧
      ∀ α : Set Plane, IsPaperOptimalSet (2 * k + 1) α ↔
        α = (twoSideSet (k + 1) k : Set Plane) ∨ α = (twoSideSet k (k + 1) : Set Plane) := by
  have hpos_term : (0 : ℝ) < 1 / (12 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by positivity
  have hfeas_sub := twoSideSet_subset_constraintSet (by omega : 1 ≤ k + 1) hk
  have hfeas_card : (twoSideSet (k + 1) k).card = 2 * k + 1 := by
    rw [card_twoSideSet (by omega) hk]; omega
  have hfeas_dist := paperDistortion_twoSideSet (by omega : 1 ≤ k + 1) hk
  have hlower : ∀ A : Finset Plane, A.Nonempty → (A : Set Plane) ⊆ constraintSet →
      A.card ≤ 2 * k + 1 → twoSideError (k + 1) k ≤ paperDistortion (A : Set Plane) ∧
        (paperDistortion (A : Set Plane) = twoSideError (k + 1) k →
          A = twoSideSet (k + 1) k ∨ A = twoSideSet k (k + 1)) := by
    intro A hA hAsub hAcard
    by_cases hbig : 1 + 1 / (12 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ paperDistortion (A : Set Plane)
    · exact ⟨by linarith, fun heq ↦ absurd heq (by linarith)⟩
    · obtain ⟨A₁, A₂, hA₁, hA₂, hA₁S1, hA₂S2, hunion, hsum⟩ :=
        exists_twoSide_split_of_lt_one (by omega) hA hAsub hAcard (lt_of_not_ge hbig)
      have hl1 : 1 ≤ A₁.card := Finset.card_pos.2 hA₁
      have hm1 : 1 ≤ A₂.card := Finset.card_pos.2 hA₂
      have ⟨h2ge, h2eq⟩ := paperDistortion_twoSide_ge_and_eq_iff hl1 hm1 hA₁ hA₂ hA₁S1 hA₂S2
        le_rfl le_rfl
      have ⟨hbge, hbeq⟩ := twoSideError_odd_min_iff hk hl1 hm1 hsum
      rw [hunion] at h2ge h2eq
      refine ⟨hbge.trans h2ge, fun heq ↦ ?_⟩
      obtain ⟨hA₁_eq, hA₂_eq⟩ := h2eq.1 (by linarith)
      rcases hbeq.1 (by linarith) with ⟨hlk, hmk⟩ | ⟨hlk, hmk⟩
      · rw [hlk, hmk] at hA₁_eq hA₂_eq
        exact Or.inl (by rw [← hunion, hA₁_eq, hA₂_eq, ← twoSideSet_def])
      · rw [hlk, hmk] at hA₁_eq hA₂_eq
        exact Or.inr (by rw [← hunion, hA₁_eq, hA₂_eq, ← twoSideSet_def])
  have hquant : paperQuantError (2 * k + 1) = twoSideError (k + 1) k := le_antisymm
    (hfeas_dist ▸ constrainedQuantError_le_of_finset hfeas_sub (by omega) hfeas_card.le)
    (le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      (by omega)) fun _ ⟨A, hAsub, hA1, hAcard, hv⟩ ↦
        hv ▸ (hlower A (Finset.card_pos.1 hA1) hAsub hAcard).1)
  have hopt_left : IsPaperOptimalSet (2 * k + 1) (twoSideSet (k + 1) k : Set Plane) :=
    isOptimalPointSet_coe_finset_iff.2 ⟨hfeas_sub, by omega, hfeas_card.le,
      hfeas_dist.trans hquant.symm⟩
  refine ⟨hquant, fun α ↦ ⟨fun hopt ↦ ?_, fun hα ↦ ?_⟩⟩
  · rcases isOptimalPointSet_iff.1 hopt with ⟨hfin, hsub, h1, hn, herr⟩
    let A : Finset Plane := hfin.toFinset
    have hAcoe : (A : Set Plane) = α := hfin.coe_toFinset
    have hA1 : 1 ≤ A.card := by simpa [A, Set.ncard_eq_toFinset_card α hfin] using h1
    have hAn : A.card ≤ 2 * k + 1 := by simpa [A, Set.ncard_eq_toFinset_card α hfin] using hn
    rcases (hlower A (Finset.card_pos.1 hA1) (hAcoe.symm ▸ hsub) hAn).2
      (by rw [hAcoe]; exact herr.trans hquant) with hL | hR
    · exact Or.inl (by rw [← hAcoe, hL])
    · exact Or.inr (by rw [← hAcoe, hR])
  · rcases hα with rfl | rfl
    · exact hopt_left
    · rw [← set_image_reflectX1_twoSideSet (k + 1) k, isPaperOptimalSet_image_reflectX1_iff]
      exact hopt_left

/-! ### 2. Optimal Sets of One Point ($n = 1$) -/

/-- Distortion error of a single point $(a, a \sqrt{3})$ on the line carrying side $S_1$. -/
theorem paperDistortion_singleton_sideS1Pt (a : ℝ) :
    paperDistortion {sideS1Pt a} = 4 * a ^ 2 - 2 * a + 4 / 3 := by
  have hne : ({sideS1Pt a} : Finset Plane).Nonempty := Finset.singleton_nonempty _
  have hcoe : (({sideS1Pt a} : Finset Plane) : Set Plane) = {sideS1Pt a} :=
    Finset.coe_singleton _
  change distortionError baseUniformMeasure {sideS1Pt a} = _
  rw [← hcoe, distortionError_baseUniformMeasure_finset hne]
  have hcongr : ∀ x : ℝ,
      ({sideS1Pt a} : Finset Plane).inf' hne (fun p ↦ sqDistBase x p) =
        1 * x ^ 2 + (-2 * a) * x + 4 * a ^ 2 := fun x ↦ by
    rw [Finset.inf'_singleton, sqDistBase_sideS1Pt]; ring
  simp_rw [hcongr]
  rw [intervalIntegral_quad]; ring

/-- Distortion error of a single point $(a, -(a - 2)\sqrt{3})$ on the line carrying side $S_2$. -/
theorem paperDistortion_singleton_sideS2Pt (a : ℝ) :
    paperDistortion {sideS2Pt a} = 4 * a ^ 2 - 14 * a + 40 / 3 := by
  have himg : reflectX1 '' ({sideS1Pt (2 - a)} : Set Plane) = {sideS2Pt a} := by
    rw [Set.image_singleton, reflectX1_sideS1Pt, sub_sub_cancel]
  rw [← himg, paperDistortion_image_reflectX1, paperDistortion_singleton_sideS1Pt]
  ring

private lemma sideS1Pt_quarter : sideS1Pt (1 / 4) = pt (1 / 4) (Real.sqrt 3 / 4) := by
  ext i; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · simp
  · simp; ring

private lemma sideS2Pt_seven_quarters : sideS2Pt (7 / 4) = pt (7 / 4) (Real.sqrt 3 / 4) := by
  ext i; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · simp
  · simp; ring

/-- The first constrained quantization error equals $V_1 = 13 / 12$. -/
theorem paperQuantError_one : paperQuantError 1 = 13 / 12 := by
  refine le_antisymm ?_ ?_
  · have hsub : ({sideS1Pt (1 / 4)} : Set Plane) ⊆ constraintSet :=
      Set.singleton_subset_iff.2 (Or.inl (mem_sideS1_iff.2 ⟨by norm_num, by norm_num, rfl⟩))
    have hle := constrainedQuantError_le (P := baseUniformMeasure) (n := 1)
      (Set.finite_singleton _) hsub (by simp) (by simp)
    change paperQuantError 1 ≤ paperDistortion {sideS1Pt (1 / 4)} at hle
    rw [paperDistortion_singleton_sideS1Pt] at hle; linarith
  · refine le_csInf (nonempty_constrainedQuantErrorSet baseUniformMeasure constraintSet_nonempty
      le_rfl) ?_
    rintro _ ⟨A, hAsub, hA1, hAn, rfl⟩
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hAn hA1)
    have hp : p ∈ constraintSet := hAsub (Finset.mem_singleton_self p)
    rw [Finset.coe_singleton]
    change (13 / 12 : ℝ) ≤ paperDistortion {p}
    rcases hp with hp1 | hp2
    · rw [mem_sideS1_iff] at hp1
      have hp_eq : p = sideS1Pt (p 0) := by rw [← pt_eta p, hp1.2.2]; rfl
      rw [hp_eq, paperDistortion_singleton_sideS1Pt]; nlinarith [sq_nonneg (p 0 - 1 / 4)]
    · rw [mem_sideS2_iff] at hp2
      have hp_eq : p = sideS2Pt (p 0) := by rw [← pt_eta p, hp2.2.2]; rfl
      rw [hp_eq, paperDistortion_singleton_sideS2Pt]; nlinarith [sq_nonneg (p 0 - 7 / 4)]

/-- Complete characterization of all optimal sets of one point: $\alpha$ is optimal for $n = 1$ if
and only if $\alpha = \{(1/4, \sqrt{3}/4)\}$ or $\alpha = \{(7/4, \sqrt{3}/4)\}$. -/
theorem isPaperOptimalSet_one_iff {α : Set Plane} :
    IsPaperOptimalSet 1 α ↔
      α = {pt (1 / 4) (Real.sqrt 3 / 4)} ∨ α = {pt (7 / 4) (Real.sqrt 3 / 4)} := by
  constructor
  · intro hopt
    rcases isOptimalPointSet_iff.1 hopt with ⟨_, hsub, h1, hn, herr⟩
    obtain ⟨p, rfl⟩ := Set.ncard_eq_one.1 (le_antisymm hn h1)
    change paperDistortion {p} = paperQuantError 1 at herr
    rw [paperQuantError_one] at herr
    rcases hsub (Set.mem_singleton p) with hp1 | hp2
    · rw [mem_sideS1_iff] at hp1
      have hp_eq : p = sideS1Pt (p 0) := by rw [← pt_eta p, hp1.2.2]; rfl
      rw [hp_eq, paperDistortion_singleton_sideS1Pt] at herr
      have ha : p 0 = 1 / 4 := by
        linarith [sq_eq_zero_iff.1 (show (p 0 - 1 / 4) ^ 2 = 0 by linarith)]
      exact Or.inl (by rw [hp_eq, ha, sideS1Pt_quarter])
    · rw [mem_sideS2_iff] at hp2
      have hp_eq : p = sideS2Pt (p 0) := by rw [← pt_eta p, hp2.2.2]; rfl
      rw [hp_eq, paperDistortion_singleton_sideS2Pt] at herr
      have ha : p 0 = 7 / 4 := by
        linarith [sq_eq_zero_iff.1 (show (p 0 - 7 / 4) ^ 2 = 0 by linarith)]
      exact Or.inr (by rw [hp_eq, ha, sideS2Pt_seven_quarters])
  · rintro (rfl | rfl)
    · rw [← sideS1Pt_quarter]
      refine isOptimalPointSet_iff.2 ⟨Set.finite_singleton _, Set.singleton_subset_iff.2
        (Or.inl (mem_sideS1_iff.2 ⟨by norm_num, by norm_num, rfl⟩)), by simp, by simp, ?_⟩
      change paperDistortion {sideS1Pt (1 / 4)} = paperQuantError 1
      rw [paperDistortion_singleton_sideS1Pt, paperQuantError_one]; norm_num
    · rw [← sideS2Pt_seven_quarters]
      refine isOptimalPointSet_iff.2 ⟨Set.finite_singleton _, Set.singleton_subset_iff.2
        (Or.inr (mem_sideS2_iff.2 ⟨by norm_num, by norm_num, rfl⟩)), by simp, by simp, ?_⟩
      change paperDistortion {sideS2Pt (7 / 4)} = paperQuantError 1
      rw [paperDistortion_singleton_sideS2Pt, paperQuantError_one]; norm_num

/-- The singleton $\{(1/4, \sqrt{3}/4)\}$ on $S_1$ is an optimal set of one point. -/
theorem isPaperOptimalSet_one_left :
    IsPaperOptimalSet 1 {pt (1 / 4) (Real.sqrt 3 / 4)} :=
  isPaperOptimalSet_one_iff.2 (Or.inl rfl)

/-- The singleton $\{(7/4, \sqrt{3}/4)\}$ on $S_2$ is an optimal set of one point. -/
theorem isPaperOptimalSet_one_right :
    IsPaperOptimalSet 1 {pt (7 / 4) (Real.sqrt 3 / 4)} :=
  isPaperOptimalSet_one_iff.2 (Or.inr rfl)

/-! ### 3. Optimal Set of Two Points ($n = 2$) -/

private lemma inf_pair_eq_min (p q : Plane) (x : ℝ) :
    let A : Finset Plane := by classical exact {p, q}
    have hA : A.Nonempty := by classical exact Finset.insert_nonempty _ _
    A.inf' hA (fun r ↦ sqDistBase x r) = min (sqDistBase x p) (sqDistBase x q) := by
  classical
  change ({p, q} : Finset Plane).inf' _ (fun r ↦ sqDistBase x r) = _
  rw [Finset.inf'_insert (Finset.singleton_nonempty q), Finset.inf'_singleton]

/-- Explicit distortion error of a two-point configuration
$\{(a_1, a_1\sqrt{3}), (a_2, a_2\sqrt{3})\}$ on $S_1$ with $0 \le a_1 < a_2 \le 1/2$. -/
theorem paperDistortion_pair_sideS1Pt {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ ≤ 1 / 2) :
    paperDistortion {sideS1Pt a₁, sideS1Pt a₂} =
      2 * a₁ ^ 3 + 2 * a₂ * a₁ ^ 2 - 2 * a₂ ^ 2 * a₁ - 2 * (a₂ - 1) ^ 2 * a₂ + 4 / 3 := by
  classical
  let p₁ := sideS1Pt a₁; let p₂ := sideS1Pt a₂
  let A : Finset Plane := {p₁, p₂}
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hcoe : (A : Set Plane) = {p₁, p₂} := by simp [A]
  change distortionError baseUniformMeasure {p₁, p₂} = _
  rw [← hcoe, distortionError_baseUniformMeasure_finset hA]
  let c : ℝ := 2 * (a₁ + a₂)
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc2 : c ≤ 2 := by dsimp [c]; linarith
  have hcont : Continuous (fun x : ℝ ↦ A.inf' hA (fun r ↦ sqDistBase x r)) :=
    continuous_finset_inf'_real hA fun r _ ↦ continuous_sqDistBase_left r
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c 2)]
  have hleft : (∫ x in (0 : ℝ)..c, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in (0 : ℝ)..c, (1 * x ^ 2 + (-2 * a₁) * x + 4 * a₁ ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hc0] at hx
    rw [inf_pair_eq_min p₁ p₂ x, min_eq_left ((sideS1_bisector_le_iff ha₁₂).2 hx.2),
      sqDistBase_sideS1Pt]
    ring
  have hright : (∫ x in c..2, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in c..2, (1 * x ^ 2 + (-2 * a₂) * x + 4 * a₂ ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hc2] at hx
    have hle : sqDistBase x p₂ ≤ sqDistBase x p₁ := by
      rcases hx.1.eq_or_lt with rfl | hgt
      · exact ((sideS1_bisector_eq_iff ha₁₂).2 rfl).ge
      · exact le_of_not_ge fun h ↦ hgt.not_ge ((sideS1_bisector_le_iff ha₁₂).1 h)
    rw [inf_pair_eq_min p₁ p₂ x, min_eq_right hle, sqDistBase_sideS1Pt]; ring
  rw [hleft, hright, intervalIntegral_quad, intervalIntegral_quad]; dsimp [c]; ring

private lemma gridS1Set_two_quarter :
    (gridS1Set 2 (1 / 4) : Set Plane) = {sideS1Pt (1 / 8), sideS1Pt (3 / 8)} := by
  rw [gridS1Set_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  norm_num

private lemma gridS2Set_two_quarter :
    (gridS2Set 2 (1 / 4) : Set Plane) = {sideS2Pt (15 / 8), sideS2Pt (13 / 8)} := by
  rw [gridS2Set_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  norm_num

/-- Among all finite nonempty subsets of $S_1$ of cardinality at most $2$, the distortion error is
at least $49/48$, with equality if and only if
$\alpha = \{\mathrm{sideS1Pt}(1/8), \mathrm{sideS1Pt}(3/8)\}$. -/
theorem paperDistortion_sideS1_two_min_iff {α : Set Plane}
    (hfin : α.Finite) (hne : α.Nonempty) (hsub : α ⊆ sideS1) (hcard : α.ncard ≤ 2) :
    49 / 48 ≤ paperDistortion α ∧
      (paperDistortion α = 49 / 48 ↔
        α = {sideS1Pt (1 / 8), sideS1Pt (3 / 8)}) := by
  let A : Finset Plane := hfin.toFinset
  have hAcoe : (A : Set Plane) = α := hfin.coe_toFinset
  have hAne : A.Nonempty := Finset.coe_nonempty.1 (hAcoe.symm ▸ hne)
  have hAcard : A.card ≤ 2 := by simpa [A, Set.ncard_eq_toFinset_card α hfin] using hcard
  obtain ⟨hge, heq⟩ :=
    paperDistortion_sideS1_ge_and_eq_iff (by decide : 1 ≤ 2) hAne (hAcoe.symm ▸ hsub) hAcard
  rw [show (1 : ℝ) + 1 / (12 * ((2 : ℕ) : ℝ) ^ 2) = 49 / 48 by norm_num, hAcoe] at hge heq
  rw [show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num] at heq
  refine ⟨hge, heq.trans ?_⟩
  rw [← gridS1Set_two_quarter, ← hAcoe]
  exact ⟨congrArg (fun S : Finset Plane ↦ (S : Set Plane)), Finset.coe_inj.1⟩

/-- Among all pairs on $S_1$ with $0 \le a_1 < a_2 \le 1/2$, the distortion error is at least
$49/48$, with equality if and only if $a_1 = 1/8$ and $a_2 = 3/8$. -/
theorem paperDistortion_pair_sideS1Pt_min_iff {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ ≤ 1 / 2) :
    49 / 48 ≤ paperDistortion {sideS1Pt a₁, sideS1Pt a₂} ∧
      (paperDistortion {sideS1Pt a₁, sideS1Pt a₂} = 49 / 48 ↔
        a₁ = 1 / 8 ∧ a₂ = 3 / 8) := by
  have hfin : ({sideS1Pt a₁, sideS1Pt a₂} : Set Plane).Finite :=
    (Set.finite_singleton _).insert _
  have hsub : ({sideS1Pt a₁, sideS1Pt a₂} : Set Plane) ⊆ sideS1 := by
    rintro p (rfl | rfl) <;>
      (rw [mem_sideS1_iff, sideS1Pt_zero, sideS1Pt_one]; exact ⟨by linarith, by linarith, rfl⟩)
  obtain ⟨hge, heq⟩ := paperDistortion_sideS1_two_min_iff hfin ⟨_, Or.inl rfl⟩ hsub
    ((Set.ncard_insert_le _ _).trans (by simp))
  refine ⟨hge, heq.trans ⟨fun hset ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩⟩
  have h1mem : sideS1Pt a₁ ∈ ({sideS1Pt (1 / 8), sideS1Pt (3 / 8)} : Set Plane) :=
    hset ▸ Or.inl rfl
  have h2mem : sideS1Pt a₂ ∈ ({sideS1Pt (1 / 8), sideS1Pt (3 / 8)} : Set Plane) :=
    hset ▸ Or.inr rfl
  have h1 : a₁ = 1 / 8 ∨ a₁ = 3 / 8 := by
    rcases h1mem with h | h <;> [exact Or.inl (congrArg (· 0) h); exact Or.inr (congrArg (· 0) h)]
  have h2 : a₂ = 1 / 8 ∨ a₂ = 3 / 8 := by
    rcases h2mem with h | h <;> [exact Or.inl (congrArg (· 0) h); exact Or.inr (congrArg (· 0) h)]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | linarith

/-- Among all finite nonempty subsets of $S_2$ of cardinality at most $2$, the distortion error is
at least $49/48$, with equality if and only if $\alpha = \{\mathrm{sideS2Pt}(15/8),
\mathrm{sideS2Pt}(13/8)\}$. -/
theorem paperDistortion_sideS2_two_min_iff {α : Set Plane}
    (hfin : α.Finite) (hne : α.Nonempty) (hsub : α ⊆ sideS2) (hcard : α.ncard ≤ 2) :
    49 / 48 ≤ paperDistortion α ∧
      (paperDistortion α = 49 / 48 ↔
        α = {sideS2Pt (15 / 8), sideS2Pt (13 / 8)}) := by
  let B : Finset Plane := hfin.toFinset
  have hBcoe : (B : Set Plane) = α := hfin.coe_toFinset
  have hBne : B.Nonempty := Finset.coe_nonempty.1 (hBcoe.symm ▸ hne)
  have hBcard : B.card ≤ 2 := by simpa [B, Set.ncard_eq_toFinset_card α hfin] using hcard
  obtain ⟨hge, heq⟩ :=
    paperDistortion_sideS2_ge_and_eq_iff (by decide : 1 ≤ 2) hBne (hBcoe.symm ▸ hsub) hBcard
  rw [show (1 : ℝ) + 1 / (12 * ((2 : ℕ) : ℝ) ^ 2) = 49 / 48 by norm_num, hBcoe] at hge heq
  rw [show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num] at heq
  refine ⟨hge, heq.trans ?_⟩
  rw [← gridS2Set_two_quarter, ← hBcoe]
  exact ⟨congrArg (fun S : Finset Plane ↦ (S : Set Plane)), Finset.coe_inj.1⟩

/-- Explicit rational distortion error of a two-side pair
$\{(a_1, a_1\sqrt{3}), (b_1, -(b_1 - 2)\sqrt{3})\}$ with $0 \le a_1 \le 1/2$ and
$3/2 \le b_1 \le 2$. -/
theorem paperDistortion_pair_sideS1Pt_sideS2Pt {a₁ b₁ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ 1 / 2) (hb₁ : 3 / 2 ≤ b₁) (hb₁2 : b₁ ≤ 2) :
    paperDistortion {sideS1Pt a₁, sideS2Pt b₁} =
      2 * (-6 * a₁ ^ 2 * (b₁ ^ 2 - 3 * b₁ + 3) + a₁ * (6 * b₁ ^ 2 - 21 * b₁ + 20) +
        3 * a₁ ^ 4 + 3 * b₁ ^ 4 - 24 * b₁ ^ 3 + 66 * b₁ ^ 2 - 74 * b₁ + 27) /
        (3 * (a₁ - b₁)) := by
  classical
  have hab : a₁ < b₁ := by linarith
  have hba_pos : 0 < b₁ - a₁ := sub_pos.2 hab
  have hab_ne : a₁ - b₁ ≠ 0 := sub_ne_zero.2 hab.ne
  let d : ℝ := crossBisector a₁ b₁
  have hd_eq : d = 2 * (b₁ ^ 2 - 3 * b₁ + 3 - a₁ ^ 2) / (b₁ - a₁) := by
    change 2 * (a₁ ^ 2 - b₁ ^ 2 + 3 * b₁ - 3) / (a₁ - b₁) = _
    rw [div_eq_div_iff hab_ne hba_pos.ne']; ring
  have hd0 : 0 ≤ d :=
    hd_eq ▸ div_nonneg (by nlinarith [sq_nonneg (b₁ - 3 / 2), sq_nonneg a₁]) hba_pos.le
  have hd2 : d ≤ 2 := by
    rw [hd_eq, div_le_iff₀ hba_pos]; nlinarith [sq_nonneg (a₁ - 1 / 2), sq_nonneg (b₁ - 2)]
  let p₁ := sideS1Pt a₁; let q₁ := sideS2Pt b₁
  let A : Finset Plane := {p₁, q₁}
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hcoe : (A : Set Plane) = {p₁, q₁} := by simp [A]
  change distortionError baseUniformMeasure {p₁, q₁} = _
  rw [← hcoe, distortionError_baseUniformMeasure_finset hA]
  have hcont : Continuous (fun x : ℝ ↦ A.inf' hA (fun r ↦ sqDistBase x r)) :=
    continuous_finset_inf'_real hA fun r _ ↦ continuous_sqDistBase_left r
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 d) (hcont.intervalIntegrable d 2)]
  have hleft : (∫ x in (0 : ℝ)..d, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in (0 : ℝ)..d, (1 * x ^ 2 + (-2 * a₁) * x + 4 * a₁ ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hd0] at hx
    rw [inf_pair_eq_min p₁ q₁ x, min_eq_left ((crossBisector_le_iff hab).2 hx.2),
      sqDistBase_sideS1Pt]
    ring
  have hright : (∫ x in d..2, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in d..2, (1 * x ^ 2 + (-2 * b₁) * x + (4 * b₁ ^ 2 - 12 * b₁ + 12)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hd2] at hx
    have hle : sqDistBase x q₁ ≤ sqDistBase x p₁ := by
      rcases hx.1.eq_or_lt with rfl | hgt
      · exact ((crossBisector_eq_iff hab).2 rfl).ge
      · exact le_of_not_ge fun h ↦ hgt.not_ge ((crossBisector_le_iff hab).1 h)
    rw [inf_pair_eq_min p₁ q₁ x, min_eq_right hle, sqDistBase_sideS2Pt]; ring
  rw [hleft, hright, intervalIntegral_quad, intervalIntegral_quad]
  have hd_raw : d = 2 * (a₁ ^ 2 - b₁ ^ 2 + 3 * b₁ - 3) / (a₁ - b₁) := rfl
  rw [hd_raw]; field_simp [hab_ne]; ring

/-- Among all two-side pairs with $0 \le a_1 \le 1/2$ on $S_1$ and $3/2 \le b_1 \le 2$ on $S_2$,
the distortion error is at least $13/48$, with equality if and only if $a_1 = 1/8$ and
$b_1 = 15/8$. -/
theorem paperDistortion_pair_sideS1Pt_sideS2Pt_min_iff {a₁ b₁ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁ : a₁ ≤ 1 / 2) (hb₁ : 3 / 2 ≤ b₁) (hb₁2 : b₁ ≤ 2) :
    13 / 48 ≤ paperDistortion {sideS1Pt a₁, sideS2Pt b₁} ∧
      (paperDistortion {sideS1Pt a₁, sideS2Pt b₁} = 13 / 48 ↔
        a₁ = 1 / 8 ∧ b₁ = 15 / 8) := by
  classical
  let A : Finset Plane := {sideS1Pt a₁}; let B : Finset Plane := {sideS2Pt b₁}
  have hAS1 : (A : Set Plane) ⊆ sideS1 := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff, mem_sideS1_iff, sideS1Pt_zero,
      sideS1Pt_one]
    exact ⟨ha₁0, by linarith, rfl⟩
  have hBS2 : (B : Set Plane) ⊆ sideS2 := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff, mem_sideS2_iff, sideS2Pt_zero,
      sideS2Pt_one]
    exact ⟨by linarith, hb₁2, rfl⟩
  obtain ⟨hge, heq⟩ := paperDistortion_twoSide_ge_and_eq_iff le_rfl le_rfl
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) hAS1 hBS2 (by simp) (by simp)
  have hunion : ((A ∪ B : Finset Plane) : Set Plane) = {sideS1Pt a₁, sideS2Pt b₁} := by simp [A, B]
  rw [hunion, twoSideError_one_one] at hge heq
  rw [twoSideU_diag le_rfl, twoSideV_diag le_rfl,
    show (1 : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 1 / 4 by norm_num, gridS1Set_def, gridS2Set_def,
    Finset.Icc_self, Finset.image_singleton, Finset.image_singleton] at heq
  refine ⟨hge, heq.trans ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨ha', hb'⟩ ↦ ?_⟩⟩
  · have ha : a₁ = (2 * ((1 : ℕ) : ℝ) - 1) * (1 / 4) / 2 :=
      congrArg (· 0) (Finset.singleton_injective h1)
    have hb : b₁ = 2 - (2 * ((1 : ℕ) : ℝ) - 1) * (1 / 4) / 2 :=
      congrArg (· 0) (Finset.singleton_injective h2)
    exact ⟨by push_cast at ha; linarith, by push_cast at hb; linarith⟩
  · exact ⟨Finset.singleton_inj.2 (congrArg sideS1Pt (by rw [ha']; norm_num)),
      Finset.singleton_inj.2 (congrArg sideS2Pt (by rw [hb']; norm_num))⟩

private lemma twoSideSet_one_one :
    (twoSideSet 1 1 : Set Plane) =
      {pt (1 / 8) (1 / 8 * Real.sqrt 3), pt (15 / 8) (1 / 8 * Real.sqrt 3)} := by
  rw [twoSideSet_def, twoSideU_diag le_rfl, twoSideV_diag le_rfl,
    show (1 : ℝ) / (4 * ((1 : ℕ) : ℝ)) = 1 / 4 by norm_num, gridS1Set_def, gridS2Set_def,
    Finset.Icc_self]
  simp only [Finset.image_singleton, Finset.coe_union, Finset.coe_singleton, Set.singleton_union]
  have h1 : sideS1Pt ((2 * ((1 : ℕ) : ℝ) - 1) * (1 / 4) / 2) =
      pt (1 / 8) (1 / 8 * Real.sqrt 3) := by
    ext i; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · simp; norm_num
    · simp; ring
  have h2 : sideS2Pt (2 - (2 * ((1 : ℕ) : ℝ) - 1) * (1 / 4) / 2) =
      pt (15 / 8) (1 / 8 * Real.sqrt 3) := by
    ext i; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · simp; norm_num
    · simp; ring
  rw [h1, h2]

/-- The second constrained quantization error equals $V_2 = 13 / 48$. -/
theorem paperQuantError_two : paperQuantError 2 = 13 / 48 := by
  have h := (quantError_and_optimal_even le_rfl
    (by rw [twoSideError_one_one]; norm_num)).1
  simpa [twoSideError_one_one] using h

/-- Complete characterization of optimal $2$-point sets: the unique optimal set of two points is
$\{(1/8, \frac{1}{8}\sqrt{3}), (15/8, \frac{1}{8}\sqrt{3})\}$. -/
theorem isPaperOptimalSet_two_iff {α : Set Plane} :
    IsPaperOptimalSet 2 α ↔
      α = {pt (1 / 8) (1 / 8 * Real.sqrt 3), pt (15 / 8) (1 / 8 * Real.sqrt 3)} := by
  have h := (quantError_and_optimal_even le_rfl
    (by rw [twoSideError_one_one]; norm_num)).2 α
  simpa [twoSideSet_one_one] using h

/-- The pair $\{(1/8, \frac{1}{8}\sqrt{3}), (15/8, \frac{1}{8}\sqrt{3})\}$ is the optimal set of
two points. -/
theorem isPaperOptimalSet_two :
    IsPaperOptimalSet 2
      {pt (1 / 8) (1 / 8 * Real.sqrt 3), pt (15 / 8) (1 / 8 * Real.sqrt 3)} :=
  isPaperOptimalSet_two_iff.2 rfl

/-! ### 4. Optimal Sets of Three Points ($n = 3$) -/

private lemma inf_triple_eq_min (p q r : Plane) (x : ℝ) :
    let A : Finset Plane := by classical exact {p, q, r}
    have hA : A.Nonempty := by classical exact Finset.insert_nonempty _ _
    A.inf' hA (fun w ↦ sqDistBase x w) =
      min (sqDistBase x p) (min (sqDistBase x q) (sqDistBase x r)) := by
  classical
  change ({p, q, r} : Finset Plane).inf' _ (fun w ↦ sqDistBase x w) = _
  rw [Finset.inf'_insert (Finset.insert_nonempty q {r}),
    Finset.inf'_insert (Finset.singleton_nonempty r), Finset.inf'_singleton]

/-- Explicit cubic distortion error of a three-point configuration
$\{(a_1, a_1\sqrt{3}), (a_2, a_2\sqrt{3}), (a_3, a_3\sqrt{3})\}$ on $S_1$ with
$0 \le a_1 < a_2 < a_3 \le 1/2$. -/
theorem paperDistortion_triple_sideS1Pt {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) (ha₃ : a₃ ≤ 1 / 2) :
    paperDistortion {sideS1Pt a₁, sideS1Pt a₂, sideS1Pt a₃} =
      2 * a₁ ^ 3 + 2 * a₂ * a₁ ^ 2 - 2 * a₂ ^ 2 * a₁ - 2 * a₃ ^ 3 -
        2 * (a₂ - 2) * a₃ ^ 2 + 2 * (a₂ ^ 2 - 1) * a₃ + 4 / 3 := by
  classical
  have ha₁₃ : a₁ < a₃ := ha₁₂.trans ha₂₃
  let p₁ := sideS1Pt a₁; let p₂ := sideS1Pt a₂; let p₃ := sideS1Pt a₃
  let A : Finset Plane := {p₁, p₂, p₃}
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hcoe : (A : Set Plane) = {p₁, p₂, p₃} := by simp [A]
  change distortionError baseUniformMeasure {p₁, p₂, p₃} = _
  rw [← hcoe, distortionError_baseUniformMeasure_finset hA]
  let c₁ : ℝ := 2 * (a₁ + a₂); let c₂ : ℝ := 2 * (a₂ + a₃)
  have hc₁0 : 0 ≤ c₁ := by dsimp [c₁]; linarith
  have hc₁₂ : c₁ ≤ c₂ := by dsimp [c₁, c₂]; linarith
  have hc₂2 : c₂ ≤ 2 := by dsimp [c₂]; linarith
  have hcont : Continuous (fun x : ℝ ↦ A.inf' hA (fun r ↦ sqDistBase x r)) :=
    continuous_finset_inf'_real hA fun r _ ↦ continuous_sqDistBase_left r
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 c₁) (hcont.intervalIntegrable c₁ 2),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable c₁ c₂) (hcont.intervalIntegrable c₂ 2)]
  have hI₁ : (∫ x in (0 : ℝ)..c₁, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in (0 : ℝ)..c₁, (1 * x ^ 2 + (-2 * a₁) * x + 4 * a₁ ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hc₁0] at hx
    have h12 : sqDistBase x p₁ ≤ sqDistBase x p₂ := (sideS1_bisector_le_iff ha₁₂).2 hx.2
    have h13 : sqDistBase x p₁ ≤ sqDistBase x p₃ :=
      (sideS1_bisector_le_iff ha₁₃).2 (hx.2.trans (by dsimp [c₁]; linarith))
    rw [inf_triple_eq_min p₁ p₂ p₃ x, min_eq_left (le_min h12 h13), sqDistBase_sideS1Pt]; ring
  have hI₂ : (∫ x in c₁..c₂, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in c₁..c₂, (1 * x ^ 2 + (-2 * a₂) * x + 4 * a₂ ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hc₁₂] at hx
    have h21 : sqDistBase x p₂ ≤ sqDistBase x p₁ := by
      rcases hx.1.eq_or_lt with rfl | hgt
      · exact ((sideS1_bisector_eq_iff ha₁₂).2 rfl).ge
      · exact le_of_not_ge fun h ↦ hgt.not_ge ((sideS1_bisector_le_iff ha₁₂).1 h)
    have h23 : sqDistBase x p₂ ≤ sqDistBase x p₃ := (sideS1_bisector_le_iff ha₂₃).2 hx.2
    rw [inf_triple_eq_min p₁ p₂ p₃ x, min_eq_left h23, min_eq_right h21, sqDistBase_sideS1Pt]; ring
  have hI₃ : (∫ x in c₂..2, A.inf' hA (fun r ↦ sqDistBase x r)) =
      ∫ x in c₂..2, (1 * x ^ 2 + (-2 * a₃) * x + 4 * a₃ ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hc₂2] at hx
    have h32 : sqDistBase x p₃ ≤ sqDistBase x p₂ := by
      rcases hx.1.eq_or_lt with rfl | hgt
      · exact ((sideS1_bisector_eq_iff ha₂₃).2 rfl).ge
      · exact le_of_not_ge fun h ↦ hgt.not_ge ((sideS1_bisector_le_iff ha₂₃).1 h)
    have h31 : sqDistBase x p₃ ≤ sqDistBase x p₁ := by
      have hgt : 2 * (a₁ + a₃) < x := lt_of_lt_of_le (by dsimp [c₂]; linarith) hx.1
      exact le_of_not_ge fun h ↦ hgt.not_ge ((sideS1_bisector_le_iff ha₁₃).1 h)
    rw [inf_triple_eq_min p₁ p₂ p₃ x, min_eq_right h32, min_eq_right h31, sqDistBase_sideS1Pt]
    ring
  rw [hI₁, hI₂, hI₃, intervalIntegral_quad, intervalIntegral_quad, intervalIntegral_quad]
  dsimp [c₁, c₂]; ring

private lemma gridS1Set_three_sixth :
    (gridS1Set 3 (1 / 6) : Set Plane) =
      {sideS1Pt (1 / 12), sideS1Pt (1 / 4), sideS1Pt (5 / 12)} := by
  rw [gridS1Set_def, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  norm_num

/-- Among all triples on $S_1$ with $0 \le a_1 < a_2 < a_3 \le 1/2$, the distortion error is at
least $109/108$, with equality if and only if $(a_1, a_2, a_3) = (1/12, 1/4, 5/12)$. -/
theorem paperDistortion_triple_sideS1Pt_min_iff {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃) (ha₃ : a₃ ≤ 1 / 2) :
    109 / 108 ≤ paperDistortion {sideS1Pt a₁, sideS1Pt a₂, sideS1Pt a₃} ∧
      (paperDistortion {sideS1Pt a₁, sideS1Pt a₂, sideS1Pt a₃} = 109 / 108 ↔
        a₁ = 1 / 12 ∧ a₂ = 1 / 4 ∧ a₃ = 5 / 12) := by
  classical
  let A : Finset Plane := {sideS1Pt a₁, sideS1Pt a₂, sideS1Pt a₃}
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hcoe : (A : Set Plane) = {sideS1Pt a₁, sideS1Pt a₂, sideS1Pt a₃} := by simp [A]
  have hAS1 : (A : Set Plane) ⊆ sideS1 := by
    rw [hcoe]; rintro p (rfl | rfl | rfl) <;>
      (rw [mem_sideS1_iff, sideS1Pt_zero, sideS1Pt_one]; exact ⟨by linarith, by linarith, rfl⟩)
  have hcard : A.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  obtain ⟨hge, heq⟩ := paperDistortion_sideS1_ge_and_eq_iff (by decide : 1 ≤ 3) hA hAS1 hcard
  rw [show (1 : ℝ) + 1 / (12 * ((3 : ℕ) : ℝ) ^ 2) = 109 / 108 by norm_num, hcoe] at hge heq
  rw [show (1 : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 1 / 6 by norm_num] at heq
  refine ⟨hge, ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩⟩
  · have hAeq : (A : Set Plane) = (gridS1Set 3 (1 / 6) : Set Plane) :=
      congrArg (fun S : Finset Plane ↦ (S : Set Plane)) (heq.1 h)
    rw [hcoe, gridS1Set_three_sixth] at hAeq
    have hmem : ∀ x ∈ ({a₁, a₂, a₃} : Set ℝ), x = 1 / 12 ∨ x = 1 / 4 ∨ x = 5 / 12 := by
      intro x hx
      have hp : sideS1Pt x ∈
          ({sideS1Pt (1 / 12), sideS1Pt (1 / 4), sideS1Pt (5 / 12)} : Set Plane) := by
        rw [← hAeq]; rcases hx with rfl | rfl | rfl <;> simp
      rcases hp with h' | h' | h'
      · exact Or.inl (congrArg (· 0) h')
      · exact Or.inr (Or.inl (congrArg (· 0) h'))
      · exact Or.inr (Or.inr (congrArg (· 0) h'))
    rcases hmem a₁ (Or.inl rfl) with rfl | rfl | rfl <;>
      rcases hmem a₂ (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;>
      rcases hmem a₃ (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;>
      first | exact ⟨rfl, rfl, rfl⟩ | linarith
  · rw [paperDistortion_triple_sideS1Pt ha₁ ha₁₂ ha₂₃ ha₃, h1, h2, h3]; norm_num

/-- First optimal $x$-coordinate $a_1 = \frac{1}{12}(26 - 7\sqrt{13})$ on $S_1$ ($n = 3$). -/
def opt3A1 : ℝ := (1 / 12 : ℝ) * (26 - 7 * Real.sqrt 13)

/-- Second optimal $x$-coordinate $a_2 = \frac{1}{4}(26 - 7\sqrt{13})$ on $S_1$ ($n = 3$). -/
def opt3A2 : ℝ := (1 / 4 : ℝ) * (26 - 7 * Real.sqrt 13)

/-- Optimal $x$-coordinate $b_1 = \frac{73}{12} - \frac{7\sqrt{13}}{6}$ on $S_2$ ($n = 3$). -/
def opt3B1 : ℝ := 73 / 12 - 7 * Real.sqrt 13 / 6

/-- Optimal $3$-point configuration with two points on $S_1$ and one point on $S_2$. -/
def optSet3Left : Set Plane := {sideS1Pt opt3A1, sideS1Pt opt3A2, sideS2Pt opt3B1}

lemma opt3A1_def : opt3A1 = (1 / 12 : ℝ) * (26 - 7 * Real.sqrt 13) := rfl
lemma opt3A2_def : opt3A2 = (1 / 4 : ℝ) * (26 - 7 * Real.sqrt 13) := rfl
lemma opt3B1_def : opt3B1 = 73 / 12 - 7 * Real.sqrt 13 / 6 := rfl
lemma optSet3Left_def : optSet3Left = {sideS1Pt opt3A1, sideS1Pt opt3A2, sideS2Pt opt3B1} := rfl

private lemma sqrt_two_one :
    Real.sqrt ((12 * ((2 : ℕ) : ℝ) ^ 2 + 1) * (12 * ((1 : ℕ) : ℝ) ^ 2 + 1)) =
      7 * Real.sqrt 13 := by
  rw [show (12 * ((2 : ℕ) : ℝ) ^ 2 + 1) * (12 * ((1 : ℕ) : ℝ) ^ 2 + 1) = 7 ^ 2 * 13 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma twoSideU_two_one :
    twoSideU 2 1 = (1 / 6 : ℝ) * (26 - 7 * Real.sqrt 13) := by
  have hs : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rw [twoSideU_def, sqrt_two_one]
  have hden : 2 * ((12 * ((2 : ℕ) : ℝ) ^ 2 + 1) * ((1 : ℕ) : ℝ) / (7 * Real.sqrt 13) +
      ((2 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hs.ne', hden]; ring_nf; linarith [hsq13]

private lemma twoSideV_two_one :
    twoSideV 2 1 = (7 / 6 : ℝ) * (2 * Real.sqrt 13 - 7) := by
  have hs : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rw [twoSideV_def, sqrt_two_one]
  have hden : 2 * (((2 : ℕ) : ℝ) * (12 * ((1 : ℕ) : ℝ) ^ 2 + 1) / (7 * Real.sqrt 13) +
      ((1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hs.ne', hden]; ring_nf; linarith [hsq13]

/-- The $(2, 1)$ optimal two-side grid equals `optSet3Left`. -/
theorem twoSideSet_two_one : (twoSideSet 2 1 : Set Plane) = optSet3Left := by
  rw [twoSideSet_def, twoSideU_two_one, twoSideV_two_one, gridS1Set_def, gridS2Set_def,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.Icc_self]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_union, Finset.coe_insert,
    Finset.coe_singleton, Set.insert_union, Set.singleton_union, optSet3Left_def, opt3A1_def,
    opt3A2_def, opt3B1_def]
  rw [show (2 * ((1 : ℕ) : ℝ) - 1) * ((1 / 6 : ℝ) * (26 - 7 * Real.sqrt 13)) / 2 =
        (1 / 12 : ℝ) * (26 - 7 * Real.sqrt 13) by push_cast; ring,
      show (2 * ((2 : ℕ) : ℝ) - 1) * ((1 / 6 : ℝ) * (26 - 7 * Real.sqrt 13)) / 2 =
        (1 / 4 : ℝ) * (26 - 7 * Real.sqrt 13) by push_cast; ring,
      show 2 - (2 * ((1 : ℕ) : ℝ) - 1) * ((7 / 6 : ℝ) * (2 * Real.sqrt 13 - 7)) / 2 =
        73 / 12 - 7 * Real.sqrt 13 / 6 by push_cast; ring]

/-- Rationalized form of `twoSideError 2 1` matching $\frac{1}{108}(-637)(28\sqrt{13} - 101)$. -/
theorem twoSideError_two_one :
    twoSideError 2 1 = (1 / 108 : ℝ) * (-637) * (28 * Real.sqrt 13 - 101) := by
  have hs : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rw [twoSideError_def, sqrt_two_one]
  have hden : 12 * (24 * ((2 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 +
      2 * ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * (7 * Real.sqrt 13) +
      ((2 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hden]; ring_nf; linarith [hsq13]

private lemma twoSideError_two_one_lt_one : twoSideError 2 1 < 1 :=
  (twoSideError_strict_anti_left le_rfl (by decide) le_rfl).trans
    (twoSideError_one_one.trans_lt (by norm_num))

/-- The third constrained quantization error equals
$V_3 = \frac{1}{108}(-637)(28\sqrt{13} - 101)$. -/
theorem paperQuantError_three :
    paperQuantError 3 = (1 / 108 : ℝ) * (-637) * (28 * Real.sqrt 13 - 101) := by
  simpa [twoSideError_two_one] using
    (quantError_and_optimal_odd (k := 1) le_rfl twoSideError_two_one_lt_one).1

/-- Strict upper bound $V_3 < 1$ separating optimal three-point configurations from all single-side
quantizers. -/
theorem paperQuantError_three_lt_one : paperQuantError 3 < 1 := by
  rw [paperQuantError_three, ← twoSideError_two_one]; exact twoSideError_two_one_lt_one

/-- Complete characterization of all optimal sets of three points: $\alpha$ is optimal for $n = 3$
if and only if $\alpha = \mathrm{optSet3Left}$ or $\alpha$ is its reflection across $x = 1$. -/
theorem isPaperOptimalSet_three_iff {α : Set Plane} :
    IsPaperOptimalSet 3 α ↔ α = optSet3Left ∨ α = reflectX1 '' optSet3Left := by
  have hrefl : (twoSideSet 1 2 : Set Plane) = reflectX1 '' optSet3Left := by
    rw [← set_image_reflectX1_twoSideSet 2 1, twoSideSet_two_one]
  simpa [twoSideSet_two_one, hrefl] using
    (quantError_and_optimal_odd (k := 1) le_rfl twoSideError_two_one_lt_one).2 α

/-- `optSet3Left` is an optimal set of three points. -/
theorem isPaperOptimalSet_three_left : IsPaperOptimalSet 3 optSet3Left :=
  isPaperOptimalSet_three_iff.2 (Or.inl rfl)

/-- The reflection `reflectX1 '' optSet3Left` is an optimal set of three points. -/
theorem isPaperOptimalSet_three_right : IsPaperOptimalSet 3 (reflectX1 '' optSet3Left) :=
  isPaperOptimalSet_three_iff.2 (Or.inr rfl)

/-! ### 5. Optimal Sets of Four and Five Points ($n = 4, 5$) -/

/-- Optimal $4$-point configuration with two points on $S_1$ ($a_1 = 1/16$, $a_2 = 3/16$) and two
points on $S_2$ ($b_1 = 31/16$, $b_2 = 29/16$). -/
def optSet4 : Set Plane :=
  {sideS1Pt (1 / 16), sideS1Pt (3 / 16), sideS2Pt (31 / 16), sideS2Pt (29 / 16)}

lemma optSet4_def :
    optSet4 =
      {sideS1Pt (1 / 16), sideS1Pt (3 / 16), sideS2Pt (31 / 16), sideS2Pt (29 / 16)} := rfl

/-- The $(2, 2)$ optimal two-side grid equals `optSet4`. -/
theorem twoSideSet_two_two : (twoSideSet 2 2 : Set Plane) = optSet4 := by
  have h2 : 1 ≤ 2 := by decide
  rw [twoSideSet_def, twoSideU_diag h2, twoSideV_diag h2, gridS1Set_def, gridS2Set_def,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.coe_union, Finset.coe_insert,
    Finset.coe_singleton, Set.insert_union, Set.singleton_union, optSet4_def]
  norm_num

/-- Exact value `twoSideError 2 2 = 49 / 192`. -/
theorem twoSideError_two_two : twoSideError 2 2 = 49 / 192 := by
  rw [twoSideError_diag (by decide : 1 ≤ 2)]; norm_num

/-- The fourth constrained quantization error equals $V_4 = 49 / 192$. -/
theorem paperQuantError_four : paperQuantError 4 = 49 / 192 := by
  simpa [twoSideError_two_two] using (quantError_and_optimal_even (k := 2) (by decide)
    (by rw [twoSideError_two_two]; norm_num)).1

/-- Complete characterization of optimal $4$-point sets: `optSet4` is the unique optimal set of
four points. -/
theorem isPaperOptimalSet_four_iff {α : Set Plane} :
    IsPaperOptimalSet 4 α ↔ α = optSet4 := by
  simpa [twoSideSet_two_two] using (quantError_and_optimal_even (k := 2) (by decide)
    (by rw [twoSideError_two_two]; norm_num)).2 α

/-- `optSet4` is the optimal set of four points. -/
theorem isPaperOptimalSet_four : IsPaperOptimalSet 4 optSet4 := isPaperOptimalSet_four_iff.2 rfl

/-- Optimal $S_1$-step parameter $u = \frac{7}{10}(21 - 2\sqrt{109})$ ($n = 5$). -/
def opt5U : ℝ := (7 / 10 : ℝ) * (21 - 2 * Real.sqrt 109)

/-- Optimal $S_2$-step parameter $v = \frac{1}{10}(21\sqrt{109} - 218)$ ($n = 5$). -/
def opt5V : ℝ := (1 / 10 : ℝ) * (21 * Real.sqrt 109 - 218)

/-- Optimal $5$-point configuration with three points on $S_1$ and two points on $S_2$. -/
def optSet5Left : Set Plane := (gridS1Set 3 opt5U : Set Plane) ∪ (gridS2Set 2 opt5V : Set Plane)

lemma opt5U_def : opt5U = (7 / 10 : ℝ) * (21 - 2 * Real.sqrt 109) := rfl
lemma opt5V_def : opt5V = (1 / 10 : ℝ) * (21 * Real.sqrt 109 - 218) := rfl
lemma optSet5Left_def :
    optSet5Left = (gridS1Set 3 opt5U : Set Plane) ∪ (gridS2Set 2 opt5V : Set Plane) := rfl

private lemma sqrt_three_two :
    Real.sqrt ((12 * ((3 : ℕ) : ℝ) ^ 2 + 1) * (12 * ((2 : ℕ) : ℝ) ^ 2 + 1)) =
      7 * Real.sqrt 109 := by
  rw [show (12 * ((3 : ℕ) : ℝ) ^ 2 + 1) * (12 * ((2 : ℕ) : ℝ) ^ 2 + 1) = 109 * 7 ^ 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), mul_comm]

/-- Rationalized form of `twoSideU 3 2`. -/
theorem twoSideU_three_two : twoSideU 3 2 = opt5U := by
  have hs : 0 < Real.sqrt 109 := Real.sqrt_pos.2 (by norm_num)
  have hsq109 : Real.sqrt 109 ^ 2 = 109 := Real.sq_sqrt (by norm_num)
  rw [twoSideU_def, sqrt_three_two, opt5U_def]
  have hden : 2 * ((12 * ((3 : ℕ) : ℝ) ^ 2 + 1) * ((2 : ℕ) : ℝ) / (7 * Real.sqrt 109) +
      ((3 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hs.ne', hden]; ring_nf; linarith [hsq109]

/-- Rationalized form of `twoSideV 3 2`. -/
theorem twoSideV_three_two : twoSideV 3 2 = opt5V := by
  have hs : 0 < Real.sqrt 109 := Real.sqrt_pos.2 (by norm_num)
  have hsq109 : Real.sqrt 109 ^ 2 = 109 := Real.sq_sqrt (by norm_num)
  rw [twoSideV_def, sqrt_three_two, opt5V_def]
  have hden : 2 * (((3 : ℕ) : ℝ) * (12 * ((2 : ℕ) : ℝ) ^ 2 + 1) / (7 * Real.sqrt 109) +
      ((2 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hs.ne', hden]; ring_nf; linarith [hsq109]

/-- The $(3, 2)$ optimal two-side grid equals `optSet5Left`. -/
theorem twoSideSet_three_two : (twoSideSet 3 2 : Set Plane) = optSet5Left := by
  rw [twoSideSet_def, twoSideU_three_two, twoSideV_three_two, Finset.coe_union, optSet5Left_def]

/-- Rationalized form of `twoSideError 3 2` matching
$\frac{1}{300}(-5341)(84\sqrt{109} - 877)$. -/
theorem twoSideError_three_two :
    twoSideError 3 2 = (1 / 300 : ℝ) * (-5341) * (84 * Real.sqrt 109 - 877) := by
  have hs : 0 < Real.sqrt 109 := Real.sqrt_pos.2 (by norm_num)
  have hsq109 : Real.sqrt 109 ^ 2 = 109 := Real.sq_sqrt (by norm_num)
  rw [twoSideError_def, sqrt_three_two]
  have hden : 12 * (24 * ((3 : ℕ) : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 +
      2 * ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (7 * Real.sqrt 109) +
      ((3 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hden]; ring_nf; linarith [hsq109]

private lemma twoSideError_three_two_lt_one : twoSideError 3 2 < 1 :=
  (twoSideError_strict_anti_left (by decide) (by decide) (by decide)).trans
    (twoSideError_two_two.trans_lt (by norm_num))

/-- The fifth constrained quantization error equals
$V_5 = \frac{1}{300}(-5341)(84\sqrt{109} - 877)$. -/
theorem paperQuantError_five :
    paperQuantError 5 = (1 / 300 : ℝ) * (-5341) * (84 * Real.sqrt 109 - 877) := by
  simpa [twoSideError_three_two] using
    (quantError_and_optimal_odd (k := 2) (by decide) twoSideError_three_two_lt_one).1

/-- Complete characterization of all optimal sets of five points: $\alpha$ is optimal for $n = 5$
if and only if $\alpha = \mathrm{optSet5Left}$ or $\alpha$ is its reflection across $x = 1$. -/
theorem isPaperOptimalSet_five_iff {α : Set Plane} :
    IsPaperOptimalSet 5 α ↔ α = optSet5Left ∨ α = reflectX1 '' optSet5Left := by
  have hrefl : (twoSideSet 2 3 : Set Plane) = reflectX1 '' optSet5Left := by
    rw [← set_image_reflectX1_twoSideSet 3 2, twoSideSet_three_two]
  simpa [twoSideSet_three_two, hrefl] using
    (quantError_and_optimal_odd (k := 2) (by decide) twoSideError_three_two_lt_one).2 α

/-- `optSet5Left` is an optimal set of five points. -/
theorem isPaperOptimalSet_five_left : IsPaperOptimalSet 5 optSet5Left :=
  isPaperOptimalSet_five_iff.2 (Or.inl rfl)

/-- The reflection `reflectX1 '' optSet5Left` is an optimal set of five points. -/
theorem isPaperOptimalSet_five_right : IsPaperOptimalSet 5 (reflectX1 '' optSet5Left) :=
  isPaperOptimalSet_five_iff.2 (Or.inr rfl)

end Papers.arxiv_2312_16615
