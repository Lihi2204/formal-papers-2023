module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2310_01147.Visibility

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4: Counting Bad and Standard Bad Squares under Uniform Spacing

This module formalizes the bad-square structural lemmas and logarithmic counting bounds
from Section 4 (`sec:slabcase`, `main.tex:408-496`) of `arXiv:2310.01147`.

## Main results

- `isStandardBadSquare_of_adj_inFront` (Lemma `lem:ad_sq`, `main.tex:412-414`): if a square has
  both `y`-adjacent squares in front of it, then it is a standard bad square.
- `exists_adj_standardBad_of_nonStandardBad` (Lemma, `main.tex:428-430`): every non-standard bad
  square in a `1/k`-reasonable layout has a `y`-adjacent standard bad square.
- `card_badSquares_le_three_mul_standardBad` (Corollary `cor:standard_bad`, `main.tex:461-463`):
  in any vertical window `W = [lo, hi]`, the number of bad squares is at most `3` times the number
  of standard bad squares in `[lo - 1/k, hi + 1/k]`.
- `card_standardBadSquares_window_le` (Lemma `lem:few_type_2`, `main.tex:467-470`): every
  height-`1` window `[lo, lo + 1]` of a `1/k`-reasonable layout contains at most
  `2 * (log₂ k + 1)` standard bad squares.
- `card_badSquares_consecutive_le` (Corollary, `main.tex:490-492`): among any `m ≤ k - 1`
  consecutive squares in a `1/k`-reasonable layout, at most `6 * (log₂ k + 1)` are bad squares.
-/

public section

namespace Papers.arxiv_2310_01147

section BadSquareStructure

variable {n : ℕ} {inst : StripInstance n}

private theorem ncard_setOf_eq_filter_card {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] : {x : α | p x}.ncard = (Finset.univ.filter p).card := by
  have heq : {x : α | p x} = ((Finset.univ.filter p : Finset α) : Set α) := by
    ext x; simp
  rw [heq, Set.ncard_coe_finset]

/-- Helper: if `b` is behind both `s` and `r`, lies strictly between `s` and `r` in `y`,
and `|y r - y s| ≤ 1`, then in any reasonable layout `b` is a standard bad square. -/
private theorem isStandardBadSquare_of_between_inFront {hn : 0 < n} {L : Layout inst}
    (hreas : L.IsReasonable hn) {b s r : Fin n}
    (hbs : L.behind b s) (hbr : L.behind b r)
    (hy1 : inst.y s < inst.y b) (hy2 : inst.y b < inst.y r)
    (hspan : inst.y r - inst.y s ≤ 1) : L.IsStandardBadSquare b := by
  have hpos : 0 < L.gap hn := (L.isReasonable_iff hn).mp hreas
  have hgap := L.gap_le hn b
  rw [L.squareGap_eq_sub] at hgap
  rcases le_total (L.x s) (L.x b) with hsL | hsR
  · rcases le_total (L.x r) (L.x b) with hrL | hrR
    · exact L.isStandardBadSquare_of_leftSideCovered
        (L.leftSideCovered_of_pair hbs hbr hsL hrL hy1 hy2 hspan)
    · exfalso
      linarith [L.visPerim_le_two_of_bracketed_dl_ur hbs hbr hsL hrR hy1 hy2 hspan]
  · rcases le_total (L.x r) (L.x b) with hrL | hrR
    · exfalso
      linarith [L.visPerim_le_two_of_bracketed_ul_dr hbr hbs hrL hsR hy2 hy1 hspan]
    · exact L.isStandardBadSquare_of_rightSideCovered
        (L.rightSideCovered_of_pair hbs hbr hsR hrR hy1 hy2 hspan)

/-- Lemma 6 (`lem:ad_sq`, `main.tex:412-414`):
In a reasonable uniformly spaced layout with `k ≥ 2`, if square `s_i` has both adjacent squares
`s_{i-1}` and `s_{i+1}` in front of it, then `s_i` is a standard bad square. -/
theorem isStandardBadSquare_of_adj_inFront {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsReasonable hn)
    {i : Fin n} (hlo : 0 < i.1) (hhi : i.1 + 1 < n)
    (hprev : L.behind i ⟨i.1 - 1, by omega⟩) (hnext : L.behind i ⟨i.1 + 1, hhi⟩) :
    L.IsStandardBadSquare i := by
  let s : Fin n := ⟨i.1 - 1, by omega⟩
  let r : Fin n := ⟨i.1 + 1, hhi⟩
  have hys : inst.y s < inst.y i := inst.hy_strictMono (Fin.lt_def.mpr (by dsimp [s]; omega))
  have hyr : inst.y i < inst.y r := inst.hy_strictMono (Fin.lt_def.mpr (by dsimp [r]; omega))
  have hspan : inst.y r - inst.y s ≤ 1 := by
    have hdiff := hu.y_sub_eq s r
    have h2 : (r.1 : ℝ) - (s.1 : ℝ) = 2 := by
      simp only [r, s]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]
      ring
    rw [h2] at hdiff
    have hle : (2 : ℝ) / k ≤ 1 := (div_le_one (by linarith)).mpr hk
    linarith
  exact isStandardBadSquare_of_between_inFront hreas hprev hnext hys hyr hspan

/-- Lemma 7 (`main.tex:428-430`):
In a `1/k`-reasonable uniformly spaced layout (`k ≥ 2`), every non-standard bad square `s_i`
has an adjacent square `s_{i-1}` or `s_{i+1}` that is a standard bad square. -/
theorem exists_adj_standardBad_of_nonStandardBad {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k))
    {i : Fin n} (hbad : L.IsBadSquare i) (hnonstd : ¬ L.IsStandardBadSquare i) :
    ∃ j : Fin n, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ L.IsStandardBadSquare j := by
  have ⟨hεpos, hgap_gt⟩ := (L.isEpsReasonable_iff hn).mp hreas
  have hreas0 : L.IsReasonable hn := (L.isReasonable_iff hn).mpr (lt_trans hεpos hgap_gt)
  have upper_step : ∀ (hi : i.1 + 1 < n) (r : Fin n),
      L.behind i r → inst.y i < inst.y r → inst.y r ≤ inst.y i + 1 →
      L.behind ⟨i.1 + 1, hi⟩ i →
      L.IsStandardBadSquare ⟨i.1 + 1, hi⟩ := by
    intro hi r hbr hyr1 hyr2 hbi
    let b : Fin n := ⟨i.1 + 1, hi⟩
    have hbr' : L.behind b r := L.behind_trans hbi hbr
    have hne : b ≠ r := fun h ↦ L.behind_irrefl b (h ▸ hbr')
    have hir : i < r := inst.y_lt_iff.mp hyr1
    have hbr_lt : b < r := by
      have h1 : i.1 < r.1 := Fin.lt_def.mp hir
      have h2 : i.1 + 1 ≠ r.1 := fun h ↦ hne (Fin.ext h)
      exact Fin.lt_def.mpr (by dsimp [b]; omega)
    exact isStandardBadSquare_of_between_inFront hreas0 hbi hbr'
      (inst.hy_strictMono (Fin.lt_def.mpr (by dsimp [b]; omega)))
      (inst.hy_strictMono hbr_lt) (by linarith)
  have lower_step : ∀ (hlo : 0 < i.1) (q : Fin n),
      L.behind i q → inst.y q < inst.y i → inst.y i ≤ inst.y q + 1 →
      L.behind ⟨i.1 - 1, by omega⟩ i →
      L.IsStandardBadSquare ⟨i.1 - 1, by omega⟩ := by
    intro hlo q hbq hyq1 hyq2 hbi
    let b : Fin n := ⟨i.1 - 1, by omega⟩
    have hbq' : L.behind b q := L.behind_trans hbi hbq
    have hne : b ≠ q := fun h ↦ L.behind_irrefl b (h ▸ hbq')
    have hqi : q < i := inst.y_lt_iff.mp hyq1
    have hqb_lt : q < b := by
      have h1 : q.1 < i.1 := Fin.lt_def.mp hqi
      have h2 : i.1 - 1 ≠ q.1 := fun h ↦ hne (Fin.ext h)
      exact Fin.lt_def.mpr (by dsimp [b]; omega)
    exact isStandardBadSquare_of_between_inFront hreas0 hbq' hbi
      (inst.hy_strictMono hqb_lt)
      (inst.hy_strictMono (Fin.lt_def.mpr (by dsimp [b]; omega))) (by linarith)
  have case_upper_lower :
      (∃ r, L.behind i r ∧ inst.y i < inst.y r ∧ inst.y r ≤ inst.y i + 1) →
      (∃ q, L.behind i q ∧ inst.y q < inst.y i ∧ inst.y i ≤ inst.y q + 1) →
      ∃ j : Fin n, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ L.IsStandardBadSquare j := by
    rintro ⟨r, hbr, hyr1, hyr2⟩ ⟨q, hbq, hyq1, hyq2⟩
    have hir : i.1 < r.1 := Fin.lt_def.mp (inst.y_lt_iff.mp hyr1)
    have hqi : q.1 < i.1 := Fin.lt_def.mp (inst.y_lt_iff.mp hyq1)
    have hhi : i.1 + 1 < n := by omega
    have hlo : 0 < i.1 := by omega
    let prev : Fin n := ⟨i.1 - 1, by omega⟩
    let next : Fin n := ⟨i.1 + 1, hhi⟩
    have hnotboth : ¬ (L.behind i prev ∧ L.behind i next) := by
      rintro ⟨h1, h2⟩
      exact hnonstd (isStandardBadSquare_of_adj_inFront hu hk hn L hreas0 hlo hhi h1 h2)
    have hne_next : i ≠ next := fun h ↦ by have := congrArg Fin.val h; dsimp [next] at this; omega
    have hne_prev : i ≠ prev := fun h ↦ by have := congrArg Fin.val h; dsimp [prev] at this; omega
    rcases L.behind_or_behind_of_ne hne_next with hnext_f | hnext_b
    · rcases L.behind_or_behind_of_ne hne_prev with hprev_f | hprev_b
      · exact (hnotboth ⟨hprev_f, hnext_f⟩).elim
      · exact ⟨prev, Or.inl (by dsimp [prev]; omega), lower_step hlo q hbq hyq1 hyq2 hprev_b⟩
    · exact ⟨next, Or.inr rfl, upper_step hhi r hbr hyr1 hyr2 hnext_b⟩
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := (L.isBadSquare_iff).mp hbad
  have hupper_of_tl : L.cornerCovered i .topLeft →
      ∃ r, L.behind i r ∧ inst.y i < inst.y r ∧ inst.y r ≤ inst.y i + 1 := fun h ↦ by
    obtain ⟨r, hbr, _, hy1, hy2⟩ := (L.cornerCovered_topLeft_iff i).mp h
    exact ⟨r, hbr, hy1, hy2⟩
  have hupper_of_tr : L.cornerCovered i .topRight →
      ∃ r, L.behind i r ∧ inst.y i < inst.y r ∧ inst.y r ≤ inst.y i + 1 := fun h ↦ by
    obtain ⟨r, hbr, _, hy1, hy2⟩ := (L.cornerCovered_topRight_iff i).mp h
    exact ⟨r, hbr, hy1, hy2⟩
  have hlower_of_bl : L.cornerCovered i .bottomLeft →
      ∃ q, L.behind i q ∧ inst.y q < inst.y i ∧ inst.y i ≤ inst.y q + 1 := fun h ↦ by
    obtain ⟨q, hbq, _, hy1, hy2⟩ := (L.cornerCovered_bottomLeft_iff i).mp h
    exact ⟨q, hbq, hy1, hy2⟩
  have hlower_of_br : L.cornerCovered i .bottomRight →
      ∃ q, L.behind i q ∧ inst.y q < inst.y i ∧ inst.y i ≤ inst.y q + 1 := fun h ↦ by
    obtain ⟨q, hbq, _, hy1, hy2⟩ := (L.cornerCovered_bottomRight_iff i).mp h
    exact ⟨q, hbq, hy1, hy2⟩
  have case_both_upper : L.cornerCovered i .topLeft → L.cornerCovered i .topRight →
      ∃ j : Fin n, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ L.IsStandardBadSquare j := by
    intro htl htr
    obtain ⟨r₁, hbr₁, hxr₁, hyr₁, hyr₁'⟩ := (L.cornerCovered_topLeft_iff i).mp htl
    obtain ⟨r₂, hbr₂, hxr₂, hyr₂, hyr₂'⟩ := (L.cornerCovered_topRight_iff i).mp htr
    have hhi : i.1 + 1 < n := by
      have := Fin.lt_def.mp (inst.y_lt_iff.mp hyr₁); omega
    let b : Fin n := ⟨i.1 + 1, hhi⟩
    have hT0 : L.visibleTopLen i = 0 :=
      L.visibleTopLen_eq_zero_of_pair hbr₁ hbr₂ hxr₁ hxr₂ hyr₁ hyr₁' hyr₂ hyr₂'
    have hne_bi : b ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
    have hbi : L.behind b i := by
      rcases L.behind_or_behind_of_ne hne_bi with hbi | hib
      · exact hbi
      · exfalso
        have hstep : inst.y b - inst.y i = 1 / k := (inst.isUniformSpacing_iff.mp hu).2 i hhi
        have hgap := L.gap_le hn i
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap
        rcases le_total (L.x b) (L.x i) with hxb | hxb
        · have hL := L.visibleLeftLen_le_sub_of_above hib hxb (by linarith)
          linarith [L.visibleRightLen_le_one i, L.visibleBottomLen_le_one i]
        · have hR := L.visibleRightLen_le_sub_of_above hib hxb (by linarith)
          linarith [L.visibleLeftLen_le_one i, L.visibleBottomLen_le_one i]
    exact ⟨b, Or.inr rfl, upper_step hhi r₁ hbr₁ hyr₁ hyr₁' hbi⟩
  have case_both_lower : L.cornerCovered i .bottomLeft → L.cornerCovered i .bottomRight →
      ∃ j : Fin n, (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) ∧ L.IsStandardBadSquare j := by
    intro hbl hbr
    obtain ⟨q₁, hbq₁, hxq₁, hyq₁, hyq₁'⟩ := (L.cornerCovered_bottomLeft_iff i).mp hbl
    obtain ⟨q₂, hbq₂, hxq₂, hyq₂, hyq₂'⟩ := (L.cornerCovered_bottomRight_iff i).mp hbr
    have hlo : 0 < i.1 := by
      have := Fin.lt_def.mp (inst.y_lt_iff.mp hyq₁); omega
    let b : Fin n := ⟨i.1 - 1, by omega⟩
    have hB0 : L.visibleBottomLen i = 0 :=
      L.visibleBottomLen_eq_zero_of_pair hbq₁ hbq₂ hxq₁ hxq₂ hyq₁ hyq₁' hyq₂ hyq₂'
    have hne_bi : b ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega
    have hbi : L.behind b i := by
      rcases L.behind_or_behind_of_ne hne_bi with hbi | hib
      · exact hbi
      · exfalso
        have hstep : inst.y i - inst.y b = 1 / k := by
          have h := (inst.isUniformSpacing_iff.mp hu).2 b (by dsimp [b]; omega)
          have heq : (⟨b.1 + 1, by dsimp [b]; omega⟩ : Fin n) = i := Fin.ext (by dsimp [b]; omega)
          rwa [heq] at h
        have hgap := L.gap_le hn i
        rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap
        rcases le_total (L.x b) (L.x i) with hxb | hxb
        · have hL := L.visibleLeftLen_le_sub_of_below hib hxb (by linarith)
          linarith [L.visibleRightLen_le_one i, L.visibleTopLen_le_one i]
        · have hR := L.visibleRightLen_le_sub_of_below hib hxb (by linarith)
          linarith [L.visibleLeftLen_le_one i, L.visibleTopLen_le_one i]
    exact ⟨b, Or.inl (by dsimp [b]; omega), lower_step hlo q₁ hbq₁ hyq₁ hyq₁' hbi⟩
  cases c₁ <;> cases c₂
  · exact (hne rfl).elim
  · exact case_both_lower hc₁ hc₂
  · exact case_upper_lower (hupper_of_tl hc₂) (hlower_of_bl hc₁)
  · exact case_upper_lower (hupper_of_tr hc₂) (hlower_of_bl hc₁)
  · exact case_both_lower hc₂ hc₁
  · exact (hne rfl).elim
  · exact case_upper_lower (hupper_of_tl hc₂) (hlower_of_br hc₁)
  · exact case_upper_lower (hupper_of_tr hc₂) (hlower_of_br hc₁)
  · exact case_upper_lower (hupper_of_tl hc₁) (hlower_of_bl hc₂)
  · exact case_upper_lower (hupper_of_tl hc₁) (hlower_of_br hc₂)
  · exact (hne rfl).elim
  · exact case_both_upper hc₁ hc₂
  · exact case_upper_lower (hupper_of_tr hc₁) (hlower_of_bl hc₂)
  · exact case_upper_lower (hupper_of_tr hc₁) (hlower_of_br hc₂)
  · exact case_both_upper hc₂ hc₁
  · exact (hne rfl).elim

/-- Corollary 1 (`cor:standard_bad`, `main.tex:461-463`):
For every vertical window `W = [lo, hi]` of a `1/k`-reasonable uniformly spaced layout (`k ≥ 2`),
the number of bad squares with `y_i ∈ W` is at most three times the number of standard bad squares
with `y_i ∈ [lo - 1/k, hi + 1/k]`. -/
theorem card_badSquares_le_three_mul_standardBad {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k)) (lo hi : ℝ) :
    {i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard ≤
      3 * {i : Fin n |
        lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard := by
  classical
  rw [ncard_setOf_eq_filter_card, ncard_setOf_eq_filter_card]
  let badW := Finset.univ.filter fun i : Fin n ↦ lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i
  let stdW' := Finset.univ.filter fun i : Fin n ↦
    lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i
  have hcharge : ∀ i ∈ badW, ∃ j ∈ stdW', j = i ∨ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by
    intro i hi_mem
    have ⟨hlo, hhi, hbad⟩ := (Finset.mem_filter.mp hi_mem).2
    have hpos : 0 < 1 / k := div_pos one_pos (by linarith)
    by_cases hstd : L.IsStandardBadSquare i
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith, by linarith, hstd⟩,
        Or.inl rfl⟩
    · obtain ⟨j, hadj, hjstd⟩ :=
        exists_adj_standardBad_of_nonStandardBad hu hk hn L hreas hbad hstd
      have hyj : lo - 1 / k ≤ inst.y j ∧ inst.y j ≤ hi + 1 / k := by
        have hdiff := hu.y_sub_eq i j
        rcases hadj with h1 | h2
        · have : (j.1 : ℝ) - (i.1 : ℝ) = -1 := by
            have : (j.1 : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast h1
            linarith
          rw [this] at hdiff
          have : inst.y j = inst.y i - 1 / k := by linarith [neg_div k (1 : ℝ)]
          exact ⟨by linarith, by linarith⟩
        · have : (j.1 : ℝ) - (i.1 : ℝ) = 1 := by
            have : (i.1 : ℝ) + 1 = (j.1 : ℝ) := by exact_mod_cast h2
            linarith
          rw [this] at hdiff
          exact ⟨by linarith, by linarith⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj.1, hyj.2, hjstd⟩, Or.inr hadj⟩
  let f : Fin n → Fin n := fun i ↦
    if h : i ∈ badW then (hcharge i h).choose else i
  have hf_mem : ∀ i ∈ badW, f i ∈ stdW' := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
    exact (hcharge i hi).choose_spec.1
  have hf_adj : ∀ i ∈ badW, f i = i ∨ (f i).1 + 1 = i.1 ∨ i.1 + 1 = (f i).1 := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
    exact (hcharge i hi).choose_spec.2
  have hfiber : ∀ j ∈ stdW', (badW.filter fun i ↦ f i = j).card ≤ 3 := by
    intro j _
    let fiber := badW.filter fun i ↦ f i = j
    have hsub : fiber.image Fin.val ⊆ {j.1 - 1, j.1, j.1 + 1} := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have ⟨hi_bad, hfi⟩ := Finset.mem_filter.mp hi
      have hadj := hf_adj i hi_bad
      rw [hfi] at hadj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h1.symm)
      · exact Or.inl (by omega)
    have hcard_eq : (fiber.image Fin.val).card = fiber.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    have h3 : ({j.1 - 1, j.1, j.1 + 1} : Finset ℕ).card ≤ 3 := by
      calc ({j.1 - 1, j.1, j.1 + 1} : Finset ℕ).card
          ≤ ({j.1, j.1 + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({j.1 + 1} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    calc fiber.card = (fiber.image Fin.val).card := hcard_eq.symm
      _ ≤ ({j.1 - 1, j.1, j.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 3 := h3
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := badW) (t := stdW') hf_mem
  have hle : ∑ j ∈ stdW', (badW.filter fun i ↦ f i = j).card ≤ ∑ _j ∈ stdW', 3 :=
    Finset.sum_le_sum hfiber
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
  exact le_trans (le_of_eq hsum) hle

end BadSquareStructure

section StandardBadCounting

variable {n : ℕ} {inst : StripInstance n}

/-- Key exponential-growth bound for left-side-covered standard bad squares in a height-`1`
window `[lo, lo + 1]`: there are at most `log₂ k + 1` of them. -/
private theorem card_leftCovered_window_le {k : ℝ}
    (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k)) (lo : ℝ) :
    ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.leftSideCovered i}.ncard : ℝ) ≤
      Real.logb 2 k + 1 := by
  classical
  rw [ncard_setOf_eq_filter_card]
  let S := Finset.univ.filter fun i : Fin n ↦
    lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.leftSideCovered i
  have ⟨hεpos, hgap_gt⟩ := (L.isEpsReasonable_iff hn).mp hreas
  have hx_anti : ∀ i ∈ S, ∀ j ∈ S, L.behind j i → L.x i < L.x j := by
    intro i hi j hj hji
    by_contra hle
    push Not at hle
    have ⟨hloi, hhii, _⟩ := (Finset.mem_filter.mp hi).2
    have ⟨hloj, hhij, hcovj⟩ := (Finset.mem_filter.mp hj).2
    have ⟨hblj, htlj⟩ := L.leftSideCovered_corners hcovj
    have hL0 : L.visibleLeftLen j = 0 := L.visibleLeftLen_eq_zero_of_covered hcovj
    have hne : inst.y i ≠ inst.y j := inst.y_ne_of_ne fun h ↦ L.behind_irrefl j (h ▸ hji)
    have hgapj := L.gap_le hn j
    rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgapj
    rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
    · obtain ⟨a, hba, hxa, hya1, hya2⟩ := (L.cornerCovered_bottomLeft_iff j).mp hblj
      have hB0 : L.visibleBottomLen j = 0 :=
        L.visibleBottomLen_eq_zero_of_pair hba hji hxa hle hya1 hya2 hy_lt (by linarith)
      linarith [L.visibleRightLen_le_one j, L.visibleTopLen_le_one j]
    · obtain ⟨a, hba, hxa, hya1, hya2⟩ := (L.cornerCovered_topLeft_iff j).mp htlj
      have hT0 : L.visibleTopLen j = 0 :=
        L.visibleTopLen_eq_zero_of_pair hba hji hxa hle hya1 hya2 hy_gt (by linarith)
      linarith [L.visibleRightLen_le_one j, L.visibleBottomLen_le_one j]
  set ℓ := S.card
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · have hlog : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two (by linarith)
    change (ℓ : ℝ) ≤ Real.logb 2 k + 1
    rw [h0]; simp; linarith
  · let rankImg := S.image L.rank
    have hcard_img : rankImg.card = ℓ := Finset.card_image_of_injective S L.rank.injective
    let iso := rankImg.orderIsoOfFin hcard_img
    let e : Fin ℓ → Fin n := fun a ↦ L.rank.symm (iso a).1
    have he_mem : ∀ a : Fin ℓ, e a ∈ S := fun a ↦ by
      have hmem : (iso a).1 ∈ rankImg := (iso a).2
      obtain ⟨s, hs, hrank⟩ := Finset.mem_image.mp hmem
      have : e a = s := by simp only [e, ← hrank, Equiv.symm_apply_apply]
      rwa [this]
    have he_behind : ∀ {a b : Fin ℓ}, a < b → L.behind (e a) (e b) := fun {a b} hab ↦ by
      rw [L.behind_iff]
      simp only [e, Equiv.apply_symm_apply]
      exact iso.strictMono hab
    have he_x_anti : ∀ {a b : Fin ℓ}, a < b → L.x (e b) < L.x (e a) := fun {a b} hab ↦
      hx_anti (e b) (he_mem b) (e a) (he_mem a) (he_behind hab)
    let u : Fin ℓ → ℝ := fun a ↦ 3 / 2 - L.x (e a)
    have hu_nonneg : ∀ a, 0 ≤ u a := fun a ↦ by
      simp only [u]; linarith [L.hx_hi (e a), inst.hw_le]
    have hTB_le : ∀ a, L.visibleTopLen (e a) ≤ 1 - u a ∧ L.visibleBottomLen (e a) ≤ 1 - u a := by
      intro a
      have hcov := (Finset.mem_filter.mp (he_mem a)).2.2.2
      have ⟨hbl, htl⟩ := L.leftSideCovered_corners hcov
      obtain ⟨cT, hbcT, hxcT, hycT1, hycT2⟩ := (L.cornerCovered_topLeft_iff (e a)).mp htl
      obtain ⟨cB, hbcB, hxcB, hycB1, hycB2⟩ := (L.cornerCovered_bottomLeft_iff (e a)).mp hbl
      have hT := L.visibleTopLen_le_sub_of_left hbcT hxcT hycT1 hycT2
      have hB := L.visibleBottomLen_le_sub_of_left hbcB hxcB hycB1 hycB2
      exact ⟨by simp only [u]; linarith [L.hx_lo cT], by simp only [u]; linarith [L.hx_lo cB]⟩
    have hTB_sum : ∀ a, 1 + 1 / k < L.visibleTopLen (e a) + L.visibleBottomLen (e a) := by
      intro a
      have hcov := (Finset.mem_filter.mp (he_mem a)).2.2.2
      have hL0 := L.visibleLeftLen_eq_zero_of_covered hcov
      have hR1 := L.visibleRightLen_le_one (e a)
      have hgap := L.gap_le hn (e a)
      rw [L.squareGap_eq_sub, L.visiblePerimeter_eq_sum] at hgap
      linarith
    have hu_upper : ∀ a, u a < 1 / 2 - 1 / (2 * k) := by
      intro a
      have ⟨hT, hB⟩ := hTB_le a
      have hS := hTB_sum a
      have hdiv : 1 / (2 * k) = (1 / k) / 2 := by ring
      linarith
    have hu_step : ∀ (r : ℕ) (hr : r + 1 < ℓ),
        2 * u ⟨r, by omega⟩ + 1 / k < u ⟨r + 1, hr⟩ := by
      intro r hr
      let a : Fin ℓ := ⟨r, by omega⟩
      let b : Fin ℓ := ⟨r + 1, hr⟩
      have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
      have hba : L.behind (e a) (e b) := he_behind hab
      have hxb : L.x (e b) < L.x (e a) := he_x_anti hab
      have ⟨hloa, hhia, _⟩ := (Finset.mem_filter.mp (he_mem a)).2
      have ⟨hlob, hhib, _⟩ := (Finset.mem_filter.mp (he_mem b)).2
      have hne : inst.y (e b) ≠ inst.y (e a) :=
        inst.y_ne_of_ne fun h ↦ L.behind_irrefl (e a) (h ▸ hba)
      have ⟨hTa, hBa⟩ := hTB_le a
      have hSa := hTB_sum a
      have hmin_le : min (L.visibleTopLen (e a)) (L.visibleBottomLen (e a)) ≤
          L.x (e a) - L.x (e b) := by
        rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
        · exact le_trans (min_le_right _ _)
            (L.visibleBottomLen_le_sub_of_left hba (le_of_lt hxb) hy_lt (by linarith))
        · exact le_trans (min_le_left _ _)
            (L.visibleTopLen_le_sub_of_left hba (le_of_lt hxb) hy_gt (by linarith))
      have hmin_gt : u a + 1 / k < min (L.visibleTopLen (e a)) (L.visibleBottomLen (e a)) :=
        lt_min (by linarith) (by linarith)
      simp only [u] at hmin_gt ⊢
      linarith
    have hu_ind : ∀ (r : ℕ) (hr : r < ℓ), ((2 : ℝ) ^ r - 1) / k ≤ u ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr; simp only [pow_zero, sub_self, zero_div]; exact hu_nonneg ⟨0, hr⟩
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hu_step r hr
        have hpow : ((2 : ℝ) ^ (r + 1) - 1) / k = 2 * (((2 : ℝ) ^ r - 1) / k) + 1 / k := by
          rw [pow_succ]; ring
        linarith
    have hpow_le : (2 : ℝ) ^ (ℓ - 1) ≤ k := by
      have h1 := hu_ind (ℓ - 1) (by omega)
      have h2 := hu_upper ⟨ℓ - 1, by omega⟩
      have hk_pos : 0 < k := by linarith
      have h3 : ((2 : ℝ) ^ (ℓ - 1) - 1) / k < 1 / 2 - 1 / (2 * k) := lt_of_le_of_lt h1 h2
      have hmul := mul_lt_mul_of_pos_right h3 (by linarith : 0 < 2 * k)
      have hL : ((2 : ℝ) ^ (ℓ - 1) - 1) / k * (2 * k) = 2 * (2 : ℝ) ^ (ℓ - 1) - 2 := by
        field_simp
      have hR : (1 / 2 - 1 / (2 * k)) * (2 * k) = k - 1 := by
        field_simp
      rw [hL, hR] at hmul
      linarith
    have hlog_ge : ((ℓ - 1 : ℕ) : ℝ) ≤ Real.logb 2 k := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
      simpa [Real.rpow_natCast] using hpow_le
    change (ℓ : ℝ) ≤ Real.logb 2 k + 1
    rw [Nat.cast_sub hpos, Nat.cast_one] at hlog_ge
    linarith

/-- Lemma 8 (`lem:few_type_2`, `main.tex:467-470`):
For every vertical window `W = [lo, lo + 1]` of a `1/k`-reasonable uniformly spaced layout
(`k ≥ 2`), there are at most `2 * (log₂ k + 1)` standard bad squares with `y_i ∈ W`. -/
theorem card_standardBadSquares_window_le {k : ℝ}
    (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k)) (lo : ℝ) :
    ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.IsStandardBadSquare i}.ncard : ℝ) ≤
      2 * (Real.logb 2 k + 1) := by
  let S : Set (Fin n) := {i | lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.IsStandardBadSquare i}
  let SL : Set (Fin n) := {i | lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.leftSideCovered i}
  let SR : Set (Fin n) := {i | lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.rightSideCovered i}
  have hsub : S ⊆ SL ∪ SR := by
    rintro i ⟨hlo, hhi, hstd⟩
    rcases (L.isStandardBadSquare_iff.mp hstd).2 with hL | hR
    · exact Or.inl ⟨hlo, hhi, hL⟩
    · exact Or.inr ⟨hlo, hhi, hR⟩
  have hcard_le : (S.ncard : ℝ) ≤ (SL.ncard : ℝ) + (SR.ncard : ℝ) := by
    have hnat : S.ncard ≤ SL.ncard + SR.ncard :=
      le_trans (Set.ncard_le_ncard hsub) (Set.ncard_union_le SL SR)
    exact_mod_cast hnat
  have hL_bd : (SL.ncard : ℝ) ≤ Real.logb 2 k + 1 :=
    card_leftCovered_window_le hk hn L hreas lo
  have hR_eq : SR = {i : Fin n |
      lo ≤ inst.y i ∧ inst.y i ≤ lo + 1 ∧ L.reflectX.leftSideCovered i} := by
    ext i
    simp only [SR, Set.mem_ofPred_eq, L.reflectX_leftSideCovered_iff]
  have hreasX : L.reflectX.IsEpsReasonable hn (1 / k) := by
    rw [L.reflectX.isEpsReasonable_iff hn, L.reflectX_gap hn]
    exact (L.isEpsReasonable_iff hn).mp hreas
  have hR_bd : (SR.ncard : ℝ) ≤ Real.logb 2 k + 1 := by
    rw [hR_eq]
    exact card_leftCovered_window_le hk hn L.reflectX hreasX lo
  linarith

/-- Corollary 2 (`main.tex:490-492`):
In a `1/k`-reasonable uniformly spaced layout (`k ≥ 2`), at most `6 * (log₂ k + 1)` squares out
of any `m ≤ k - 1` consecutive squares are bad squares. -/
theorem card_badSquares_consecutive_le {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k))
    (a m : ℕ) (hm : (m : ℝ) ≤ k - 1) :
    ({i : Fin n | a ≤ i.1 ∧ i.1 < a + m ∧ L.IsBadSquare i}.ncard : ℝ) ≤
      6 * (Real.logb 2 k + 1) := by
  let T : Set (Fin n) := {i | a ≤ i.1 ∧ i.1 < a + m ∧ L.IsBadSquare i}
  by_cases hne : T.Nonempty
  · have ha_lt : a < n := by
      obtain ⟨i, h1, _, _⟩ := hne
      omega
    have hm_pos : 1 ≤ m := by
      obtain ⟨i, h1, h2, _⟩ := hne
      omega
    let lo : ℝ := inst.y ⟨a, ha_lt⟩
    let hi : ℝ := lo + 1 - 2 / k
    have hsub : T ⊆ {i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i} := by
      rintro i ⟨h1, h2, hbad⟩
      refine ⟨inst.hy_strictMono.monotone (Fin.le_def.mpr h1), ?_, hbad⟩
      have hdiff := hu.y_sub_eq ⟨a, ha_lt⟩ i
      have hi_le : (i.1 : ℝ) - (a : ℝ) ≤ k - 2 := by
        have hnat : i.1 ≤ a + (m - 1) := by omega
        have hcast : (i.1 : ℝ) ≤ (a : ℝ) + ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at hcast
        linarith
      have hdiv : ((i.1 : ℝ) - (a : ℝ)) / k ≤ (k - 2) / k :=
        div_le_div_of_nonneg_right hi_le (by linarith)
      have hring : (k - 2) / k = 1 - 2 / k := by
        have hk0 : k ≠ 0 := by linarith
        field_simp
      simp only [hi, lo]
      linarith
    have h1 : (T.ncard : ℝ) ≤
        ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub)
    have h2 : ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard : ℝ) ≤
        3 * ({i : Fin n |
          lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard : ℝ) := by
      exact_mod_cast card_badSquares_le_three_mul_standardBad hu hk hn L hreas lo hi
    have hwin_eq : hi + 1 / k = (lo - 1 / k) + 1 := by simp only [hi]; ring
    have h3 : ({i : Fin n |
          lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard : ℝ) ≤
        2 * (Real.logb 2 k + 1) := by
      rw [hwin_eq]
      exact card_standardBadSquares_window_le hk hn L hreas (lo - 1 / k)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change (T.ncard : ℝ) ≤ 6 * (Real.logb 2 k + 1)
    rw [hne, Set.ncard_empty, Nat.cast_zero]
    have hlog : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two (by linarith)
    linarith

/-- Convenient window corollary: any closed interval `[lo, hi]` of length `hi - lo ≤ 1` in a
`1/k`-reasonable uniformly spaced layout (`k ≥ 2`) contains at most `12 * (log₂ k + 1)` bad
squares. -/
theorem card_badSquares_unitWindow_le {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k)) {lo hi : ℝ} (hlen : hi - lo ≤ 1) :
    ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard : ℝ) ≤
      12 * (Real.logb 2 k + 1) := by
  have h1 : ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard : ℝ) ≤
      3 * ({i : Fin n |
        lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard : ℝ) := by
    exact_mod_cast card_badSquares_le_three_mul_standardBad hu hk hn L hreas lo hi
  let a := lo - 1 / k
  let W1 : Set (Fin n) := {i | a ≤ inst.y i ∧ inst.y i ≤ a + 1 ∧ L.IsStandardBadSquare i}
  let W2 : Set (Fin n) := {i | a + 1 ≤ inst.y i ∧ inst.y i ≤ (a + 1) + 1 ∧ L.IsStandardBadSquare i}
  have h2k : 1 / k + 1 / k ≤ 1 := by
    have h : 1 / k + 1 / k = 2 / k := by ring
    rw [h]
    exact (div_le_one (by linarith)).mpr hk
  have hcov : {i : Fin n |
      lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i} ⊆ W1 ∪ W2 := by
    rintro i ⟨hlo, hhi, hstd⟩
    by_cases hmid : inst.y i ≤ a + 1
    · exact Or.inl ⟨hlo, hmid, hstd⟩
    · exact Or.inr ⟨by linarith, by simp only [a]; linarith, hstd⟩
  have hcard : ({i : Fin n |
      lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard : ℝ) ≤
      (W1.ncard : ℝ) + (W2.ncard : ℝ) := by
    exact_mod_cast le_trans (Set.ncard_le_ncard hcov) (Set.ncard_union_le W1 W2)
  have hW1 : (W1.ncard : ℝ) ≤ 2 * (Real.logb 2 k + 1) :=
    card_standardBadSquares_window_le hk hn L hreas a
  have hW2 : (W2.ncard : ℝ) ≤ 2 * (Real.logb 2 k + 1) :=
    card_standardBadSquares_window_le hk hn L hreas (a + 1)
  linarith

/-- Convenient window corollary: any closed interval `[lo, hi]` of length `hi - lo ≤ 2` in a
`1/k`-reasonable uniformly spaced layout (`k ≥ 2`) contains at most `18 * (log₂ k + 1)` bad
squares. -/
theorem card_badSquares_twoWindow_le {k : ℝ}
    (hu : inst.IsUniformSpacing k) (hk : 2 ≤ k) (hn : 0 < n)
    (L : Layout inst) (hreas : L.IsEpsReasonable hn (1 / k)) {lo hi : ℝ} (hlen : hi - lo ≤ 2) :
    ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard : ℝ) ≤
      18 * (Real.logb 2 k + 1) := by
  have h1 : ({i : Fin n | lo ≤ inst.y i ∧ inst.y i ≤ hi ∧ L.IsBadSquare i}.ncard : ℝ) ≤
      3 * ({i : Fin n |
        lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard : ℝ) := by
    exact_mod_cast card_badSquares_le_three_mul_standardBad hu hk hn L hreas lo hi
  let a := lo - 1 / k
  let W1 : Set (Fin n) := {i | a ≤ inst.y i ∧ inst.y i ≤ a + 1 ∧ L.IsStandardBadSquare i}
  let W2 : Set (Fin n) := {i | a + 1 ≤ inst.y i ∧ inst.y i ≤ (a + 1) + 1 ∧ L.IsStandardBadSquare i}
  let W3 : Set (Fin n) := {i | a + 2 ≤ inst.y i ∧ inst.y i ≤ (a + 2) + 1 ∧ L.IsStandardBadSquare i}
  have h2k : 1 / k + 1 / k ≤ 1 := by
    have h : 1 / k + 1 / k = 2 / k := by ring
    rw [h]
    exact (div_le_one (by linarith)).mpr hk
  have hcov : {i : Fin n |
      lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i} ⊆
      W1 ∪ W2 ∪ W3 := by
    rintro i ⟨hlo, hhi, hstd⟩
    by_cases h1' : inst.y i ≤ a + 1
    · exact Or.inl (Or.inl ⟨hlo, h1', hstd⟩)
    · by_cases h2' : inst.y i ≤ a + 2
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, hstd⟩)
      · exact Or.inr ⟨by linarith, by simp only [a]; linarith, hstd⟩
  have hcard : ({i : Fin n |
      lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard : ℝ) ≤
      (W1.ncard : ℝ) + (W2.ncard : ℝ) + (W3.ncard : ℝ) := by
    have hnat : {i : Fin n |
        lo - 1 / k ≤ inst.y i ∧ inst.y i ≤ hi + 1 / k ∧ L.IsStandardBadSquare i}.ncard ≤
        W1.ncard + W2.ncard + W3.ncard := by
      calc _ ≤ (W1 ∪ W2 ∪ W3).ncard := Set.ncard_le_ncard hcov
        _ ≤ (W1 ∪ W2).ncard + W3.ncard := Set.ncard_union_le _ _
        _ ≤ W1.ncard + W2.ncard + W3.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    exact_mod_cast hnat
  have hW1 : (W1.ncard : ℝ) ≤ 2 * (Real.logb 2 k + 1) :=
    card_standardBadSquares_window_le hk hn L hreas a
  have hW2 : (W2.ncard : ℝ) ≤ 2 * (Real.logb 2 k + 1) :=
    card_standardBadSquares_window_le hk hn L hreas (a + 1)
  have hW3 : (W3.ncard : ℝ) ≤ 2 * (Real.logb 2 k + 1) :=
    card_standardBadSquares_window_le hk hn L hreas (a + 2)
  linarith

end StandardBadCounting

end Papers.arxiv_2310_01147
