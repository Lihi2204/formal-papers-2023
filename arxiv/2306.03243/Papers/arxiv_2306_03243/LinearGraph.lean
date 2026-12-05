module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v1),
   https://arxiv.org/abs/2306.03243v1, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03243.Sections

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Ordered Section Borders, Monotone Border Movement, and Linear-Graph Equilibration

This file formalizes the ordered left and right section borders $L_s(t)$ and $R_s(t)$ once the
number of sections stabilizes, proves one-way border movement (`lem_leftBordersOnlyMoveLeft`),
and proves finite-time equilibration of linear graphs
(`prop_equlibrationOfPathStructuredPopulations`) and admitted linear paths whose vertices have
degree at most two.

## Main declarations

- `leftBorders`, `rightBorders`, `leftBorder`, `rightBorder`: ordered enumeration of left and
  right section borders, section interval pairing, strategy constancy on sections, and reversal
  symmetries.
- `leftBorder_step_of_numSections_eq`: single-step border shifts and section-strategy preservation
  when `numSections` does not change.
- `lem_leftBordersOnlyMoveLeft_admits`, `lem_rightBordersOnlyMoveRight_admits`,
  `lem_leftBordersOnlyMoveLeft`, `lem_rightBordersOnlyMoveRight`: Lemma
  `lem_leftBordersOnlyMoveLeft` (`main.tex:306-392`).
- `admitsLinearGraph_eventually_const`, `prop_equlibrationOfPathStructuredPopulations`:
  Proposition `prop_equlibrationOfPathStructuredPopulations` (`main.tex:398-416`).

## Source correspondence

Formalizes Section 3.1 ordered section borders, Lemma `lem_leftBordersOnlyMoveLeft`
(`main.tex:288-392`), and Proposition `prop_equlibrationOfPathStructuredPopulations`
(`main.tex:394-416`) of `arXiv:2306.03243v1`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### Ordered left and right section borders -/

/-- The finite set of left-border agents of a linear strategy profile. -/
@[expose] def leftBorders {n : ℕ} (x : Fin n → Strategy) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i

theorem leftBorders_def {n : ℕ} (x : Fin n → Strategy) :
    leftBorders x = Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i :=
  rfl

@[simp] theorem mem_leftBorders {n : ℕ} {x : Fin n → Strategy} {i : Fin n} :
    i ∈ leftBorders x ↔ IsLeftBorder x i := by
  simp [leftBorders_def]

@[simp] theorem card_leftBorders {n : ℕ} (x : Fin n → Strategy) :
    (leftBorders x).card = numSections x :=
  rfl

/-- The finite set of right-border agents of a linear strategy profile. -/
@[expose] def rightBorders {n : ℕ} (x : Fin n → Strategy) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i

theorem rightBorders_def {n : ℕ} (x : Fin n → Strategy) :
    rightBorders x = Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i :=
  rfl

@[simp] theorem mem_rightBorders {n : ℕ} {x : Fin n → Strategy} {i : Fin n} :
    i ∈ rightBorders x ↔ IsRightBorder x i := by
  simp [rightBorders_def]

@[simp] theorem card_rightBorders {n : ℕ} (x : Fin n → Strategy) :
    (rightBorders x).card = numSections x :=
  (numSections_eq_card_rightBorder x).symm

/-- The $s$-th left-border $L_s(x)$ in ascending order. -/
def leftBorder {n : ℕ} (x : Fin n → Strategy) (s : Fin (numSections x)) : Fin n :=
  (leftBorders x).orderEmbOfFin (card_leftBorders x) s

/-- The $s$-th right-border $R_s(x)$ in ascending order. -/
def rightBorder {n : ℕ} (x : Fin n → Strategy) (s : Fin (numSections x)) : Fin n :=
  (rightBorders x).orderEmbOfFin (card_rightBorders x) s

@[simp] theorem isLeftBorder_leftBorder {n : ℕ} (x : Fin n → Strategy)
    (s : Fin (numSections x)) :
    IsLeftBorder x (leftBorder x s) :=
  mem_leftBorders.mp ((leftBorders x).orderEmbOfFin_mem (card_leftBorders x) s)

@[simp] theorem isRightBorder_rightBorder {n : ℕ} (x : Fin n → Strategy)
    (s : Fin (numSections x)) :
    IsRightBorder x (rightBorder x s) :=
  mem_rightBorders.mp ((rightBorders x).orderEmbOfFin_mem (card_rightBorders x) s)

theorem leftBorder_strictMono {n : ℕ} (x : Fin n → Strategy) : StrictMono (leftBorder x) :=
  ((leftBorders x).orderEmbOfFin (card_leftBorders x)).strictMono

theorem rightBorder_strictMono {n : ℕ} (x : Fin n → Strategy) : StrictMono (rightBorder x) :=
  ((rightBorders x).orderEmbOfFin (card_rightBorders x)).strictMono

theorem leftBorder_inj {n : ℕ} (x : Fin n → Strategy) {s₁ s₂ : Fin (numSections x)}
    (h : leftBorder x s₁ = leftBorder x s₂) : s₁ = s₂ :=
  (leftBorder_strictMono x).injective h

theorem rightBorder_inj {n : ℕ} (x : Fin n → Strategy) {s₁ s₂ : Fin (numSections x)}
    (h : rightBorder x s₁ = rightBorder x s₂) : s₁ = s₂ :=
  (rightBorder_strictMono x).injective h

theorem exists_leftBorder_eq {n : ℕ} {x : Fin n → Strategy} {i : Fin n}
    (hi : IsLeftBorder x i) :
    ∃ s : Fin (numSections x), leftBorder x s = i := by
  have hmem : i ∈ Set.range ((leftBorders x).orderEmbOfFin (card_leftBorders x)) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (mem_leftBorders.mpr hi)
  exact hmem

theorem exists_rightBorder_eq {n : ℕ} {x : Fin n → Strategy} {i : Fin n}
    (hi : IsRightBorder x i) :
    ∃ s : Fin (numSections x), rightBorder x s = i := by
  have hmem : i ∈ Set.range ((rightBorders x).orderEmbOfFin (card_rightBorders x)) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr (mem_rightBorders.mpr hi)
  exact hmem

theorem leftBorder_unique {n : ℕ} (x : Fin n → Strategy) {f : Fin (numSections x) → Fin n}
    (hmem : ∀ s, IsLeftBorder x (f s)) (hmono : StrictMono f) :
    f = leftBorder x :=
  Finset.orderEmbOfFin_unique (card_leftBorders x) (fun s ↦ mem_leftBorders.mpr (hmem s)) hmono

theorem rightBorder_unique {n : ℕ} (x : Fin n → Strategy) {f : Fin (numSections x) → Fin n}
    (hmem : ∀ s, IsRightBorder x (f s)) (hmono : StrictMono f) :
    f = rightBorder x :=
  Finset.orderEmbOfFin_unique (card_rightBorders x) (fun s ↦ mem_rightBorders.mpr (hmem s)) hmono

theorem pos_of_numSections_pos {n : ℕ} {x : Fin n → Strategy} (hs : 0 < numSections x) :
    0 < n := by
  by_contra h0
  have hn : n = 0 := by omega
  subst hn
  simp at hs

theorem leftBorder_zero {n : ℕ} (x : Fin n → Strategy) (hs : 0 < numSections x) :
    leftBorder x ⟨0, hs⟩ = ⟨0, pos_of_numSections_pos hs⟩ := by
  have hn := pos_of_numSections_pos hs
  unfold leftBorder
  rw [Finset.orderEmbOfFin_zero (card_leftBorders x) hs]
  apply le_antisymm
  · exact Finset.min'_le _ _ (mem_leftBorders.mpr (isLeftBorder_mk_zero x hn))
  · change (0 : ℕ) ≤ _
    omega

theorem rightBorder_last {n : ℕ} (x : Fin n → Strategy) (hs : 0 < numSections x) :
    rightBorder x ⟨numSections x - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ =
      ⟨n - 1, Nat.sub_lt (pos_of_numSections_pos hs) Nat.zero_lt_one⟩ := by
  have hn := pos_of_numSections_pos hs
  unfold rightBorder
  rw [Finset.orderEmbOfFin_last (card_rightBorders x) hs]
  apply le_antisymm
  · have hne_rb : (rightBorders x).Nonempty :=
      ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, mem_rightBorders.mpr (isRightBorder_mk_last x hn)⟩
    have hlt := ((rightBorders x).max' hne_rb).isLt
    change ((rightBorders x).max' hne_rb).val ≤ n - 1
    omega
  · exact (rightBorders x).le_max' _ (mem_rightBorders.mpr (isRightBorder_mk_last x hn))

/-! ### Section pairing between `leftBorder` and `rightBorder` -/

private noncomputable def sectionEnd {n : ℕ} (x : Fin n → Strategy)
    (s : Fin (numSections x)) : Fin n :=
  Classical.choose (exists_unique_rightBorder_of_isLeftBorder (isLeftBorder_leftBorder x s))

private theorem isSection_leftBorder_sectionEnd {n : ℕ} (x : Fin n → Strategy)
    (s : Fin (numSections x)) :
    IsSection x (leftBorder x s) (sectionEnd x s) :=
  (Classical.choose_spec
    (exists_unique_rightBorder_of_isLeftBorder (isLeftBorder_leftBorder x s))).1

private theorem sectionEnd_eq_rightBorder {n : ℕ} (x : Fin n → Strategy) :
    sectionEnd x = rightBorder x := by
  refine rightBorder_unique x
    (fun s ↦ (isSection_iff.mp (isSection_leftBorder_sectionEnd x s)).2.2.1) ?_
  intro s₁ s₂ hlt
  have hl_lt : leftBorder x s₁ < leftBorder x s₂ := leftBorder_strictMono x hlt
  have hsec1 := isSection_iff.mp (isSection_leftBorder_sectionEnd x s₁)
  have hsec2 := isSection_iff.mp (isSection_leftBorder_sectionEnd x s₂)
  by_contra hge
  push Not at hge
  have hl2_le : leftBorder x s₂ ≤ sectionEnd x s₁ := le_trans hsec2.1 hge
  have hpos : 0 < (leftBorder x s₂).val := by
    change (leftBorder x s₁).val < (leftBorder x s₂).val at hl_lt
    omega
  let l2Prev : Fin n := ⟨(leftBorder x s₂).val - 1, by omega⟩
  have hl1_le_prev : leftBorder x s₁ ≤ l2Prev := by
    change (leftBorder x s₁).val ≤ (leftBorder x s₂).val - 1
    change (leftBorder x s₁).val < (leftBorder x s₂).val at hl_lt
    omega
  have hprev_le_r1 : l2Prev ≤ sectionEnd x s₁ := by
    change (leftBorder x s₂).val - 1 ≤ (sectionEnd x s₁).val
    change (leftBorder x s₂).val ≤ (sectionEnd x s₁).val at hl2_le
    omega
  have h1 := hsec1.2.2.2 (leftBorder x s₂) (le_of_lt hl_lt) hl2_le
  have h2 := hsec1.2.2.2 l2Prev hl1_le_prev hprev_le_r1
  exact ((isLeftBorder_iff_of_pos hpos).mp (isLeftBorder_leftBorder x s₂)) (h2.trans h1.symm)

/-- For every section index $s$, `[leftBorder x s, rightBorder x s]` is a section of $x$. -/
theorem isSection_leftBorder_rightBorder {n : ℕ} (x : Fin n → Strategy)
    (s : Fin (numSections x)) :
    IsSection x (leftBorder x s) (rightBorder x s) := by
  rw [← sectionEnd_eq_rightBorder x]
  exact isSection_leftBorder_sectionEnd x s

theorem leftBorder_le_rightBorder {n : ℕ} (x : Fin n → Strategy) (s : Fin (numSections x)) :
    leftBorder x s ≤ rightBorder x s :=
  (isSection_iff.mp (isSection_leftBorder_rightBorder x s)).1

theorem eq_leftBorder_of_mem_section {n : ℕ} (x : Fin n → Strategy) (s : Fin (numSections x))
    {k : Fin n} (hk1 : leftBorder x s ≤ k) (hk2 : k ≤ rightBorder x s) :
    x k = x (leftBorder x s) :=
  (isSection_iff.mp (isSection_leftBorder_rightBorder x s)).2.2.2 k hk1 hk2

theorem rightBorder_add_one_eq_leftBorder {n : ℕ} (x : Fin n → Strategy) {s : ℕ}
    (hs : s + 1 < numSections x) :
    (rightBorder x ⟨s, by omega⟩).val + 1 = (leftBorder x ⟨s + 1, hs⟩).val := by
  let r := rightBorder x ⟨s, by omega⟩
  let l := leftBorder x ⟨s + 1, hs⟩
  have hsec := isSection_iff.mp (isSection_leftBorder_rightBorder x ⟨s, by omega⟩)
  have hr_lt_l : r < l := by
    by_contra hle
    push Not at hle
    have hl_ge : leftBorder x ⟨s, by omega⟩ < l :=
      leftBorder_strictMono x (by change s < s + 1; omega)
    have hpos : 0 < l.val := by
      change (leftBorder x ⟨s, by omega⟩).val < l.val at hl_ge
      omega
    let lPrev : Fin n := ⟨l.val - 1, by omega⟩
    have hl1 : leftBorder x ⟨s, by omega⟩ ≤ lPrev := by
      change (leftBorder x ⟨s, by omega⟩).val ≤ l.val - 1
      change (leftBorder x ⟨s, by omega⟩).val < l.val at hl_ge
      omega
    have h1 := hsec.2.2.2 l (le_of_lt hl_ge) hle
    have h2 := hsec.2.2.2 lPrev hl1 (by
      change l.val - 1 ≤ r.val
      change l.val ≤ r.val at hle
      omega)
    exact ((isLeftBorder_iff_of_pos hpos).mp (isLeftBorder_leftBorder x ⟨s + 1, hs⟩))
      (h2.trans h1.symm)
  by_contra hne
  have hlt2 : r.val + 1 < l.val := by
    change r.val < l.val at hr_lt_l
    omega
  have hl_lt : l.val < n := l.isLt
  let k : Fin n := ⟨r.val + 1, by omega⟩
  have hnot_lb : ¬ IsLeftBorder x k := by
    intro hlb
    obtain ⟨t, ht⟩ := exists_leftBorder_eq hlb
    have ht_gt : s < t.val := by
      by_contra hle
      push Not at hle
      have hle_l : leftBorder x t ≤ leftBorder x ⟨s, by omega⟩ :=
        (leftBorder_strictMono x).monotone (by change t.val ≤ s; omega)
      rw [ht] at hle_l
      have hle_r := le_trans hle_l (leftBorder_le_rightBorder x ⟨s, by omega⟩)
      change r.val + 1 ≤ r.val at hle_r
      omega
    have ht_lt : t.val < s + 1 := by
      by_contra hge
      push Not at hge
      have hle_l : l ≤ leftBorder x t :=
        (leftBorder_strictMono x).monotone (by change s + 1 ≤ t.val; omega)
      rw [ht] at hle_l
      change l.val ≤ r.val + 1 at hle_l
      omega
    omega
  have hpos_k : 0 < k.val := by dsimp [k]; omega
  rw [isLeftBorder_iff_of_pos hpos_k, not_not] at hnot_lb
  have hprev_eq : (⟨k.val - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [k])
  rw [hprev_eq] at hnot_lb
  exact ((isRightBorder_iff_of_lt (by omega : r.val + 1 < n)).mp
    (isRightBorder_rightBorder x ⟨s, by omega⟩)) hnot_lb.symm

theorem strategy_leftBorder_succ {n : ℕ} (x : Fin n → Strategy) {s : ℕ}
    (hs : s + 1 < numSections x) :
    x (leftBorder x ⟨s + 1, hs⟩) = (x (leftBorder x ⟨s, by omega⟩)).other := by
  let r := rightBorder x ⟨s, by omega⟩
  let l := leftBorder x ⟨s + 1, hs⟩
  have hstep := rightBorder_add_one_eq_leftBorder x hs
  have hl_lt : l.val < n := l.isLt
  have hidx : (⟨r.val + 1, by omega⟩ : Fin n) = l := Fin.ext hstep
  have hne : x l ≠ x r := by
    have hrb := (isRightBorder_iff_of_lt (by omega : r.val + 1 < n)).mp
      (isRightBorder_rightBorder x ⟨s, by omega⟩)
    simpa [hidx] using hrb
  have hr_eq : x r = x (leftBorder x ⟨s, by omega⟩) :=
    eq_leftBorder_of_mem_section x ⟨s, by omega⟩ (leftBorder_le_rightBorder x ⟨s, by omega⟩) le_rfl
  rw [hr_eq] at hne
  exact Strategy.ne_iff_eq_other.mp hne

theorem exists_section_mem {n : ℕ} (x : Fin n → Strategy) (k : Fin n) :
    ∃ s : Fin (numSections x), leftBorder x s ≤ k ∧ k ≤ rightBorder x s := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  let S : Finset (Fin (numSections x)) := Finset.univ.filter fun s ↦ leftBorder x s ≤ k
  have hs_pos : 0 < numSections x := numSections_pos hn x
  have h0 : ⟨0, hs_pos⟩ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [leftBorder_zero x hs_pos]
    change (0 : ℕ) ≤ _
    omega
  let s := S.max' ⟨⟨0, hs_pos⟩, h0⟩
  have hs_mem : s ∈ S := Finset.max'_mem S ⟨⟨0, hs_pos⟩, h0⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
  refine ⟨s, hs_mem, ?_⟩
  by_cases hlast : s.val + 1 < numSections x
  · by_contra hgt
    push Not at hgt
    have hstep := rightBorder_add_one_eq_leftBorder x hlast
    have hle_l : leftBorder x ⟨s.val + 1, hlast⟩ ≤ k := by
      change (rightBorder x s).val + 1 = (leftBorder x ⟨s.val + 1, hlast⟩).val at hstep
      change (leftBorder x ⟨s.val + 1, hlast⟩).val ≤ k.val
      change (rightBorder x s).val < k.val at hgt
      omega
    have hmem' : (⟨s.val + 1, hlast⟩ : Fin (numSections x)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_l⟩
    have hle_s := Finset.le_max' S ⟨s.val + 1, hlast⟩ hmem'
    change s.val + 1 ≤ s.val at hle_s
    omega
  · have hs_eq : s = ⟨numSections x - 1, Nat.sub_lt hs_pos Nat.zero_lt_one⟩ := by
      ext; dsimp only; have := s.isLt; omega
    rw [hs_eq, rightBorder_last x hs_pos]
    change k.val ≤ n - 1
    have := k.isLt
    omega

/-- Two linear strategy profiles with the same number of sections, the same left borders, and the
same strategies at those left borders are equal everywhere. -/
theorem eq_of_numSections_eq_of_leftBorder_eq {n : ℕ} {x y : Fin n → Strategy}
    (hnum : numSections x = numSections y)
    (hl : ∀ s : Fin (numSections x), leftBorder x s = leftBorder y (s.cast hnum))
    (hstrat : ∀ s : Fin (numSections x), x (leftBorder x s) = y (leftBorder y (s.cast hnum))) :
    x = y := by
  funext k
  obtain ⟨s, hk1, hk2⟩ := exists_section_mem x k
  have hx := eq_leftBorder_of_mem_section x s hk1 hk2
  have hk1' : leftBorder y (s.cast hnum) ≤ k := by simpa [hl s] using hk1
  have hk2' : k ≤ rightBorder y (s.cast hnum) := by
    by_cases hlast : s.val + 1 < numSections x
    · have hlast' : (s.cast hnum).val + 1 < numSections y := by
        change s.val + 1 < numSections y
        omega
      have h1 := rightBorder_add_one_eq_leftBorder x hlast
      have h2 := rightBorder_add_one_eq_leftBorder y hlast'
      have hl_eq : (leftBorder x ⟨s.val + 1, hlast⟩).val =
          (leftBorder y ⟨(s.cast hnum).val + 1, hlast'⟩).val := by
        have h := congrArg Fin.val (hl ⟨s.val + 1, hlast⟩)
        refine h.trans ?_
        congr 2
      change (rightBorder x s).val + 1 = (leftBorder x ⟨s.val + 1, hlast⟩).val at h1
      change (rightBorder y (s.cast hnum)).val + 1 =
        (leftBorder y ⟨(s.cast hnum).val + 1, hlast'⟩).val at h2
      change k.val ≤ (rightBorder y (s.cast hnum)).val
      change k.val ≤ (rightBorder x s).val at hk2
      omega
    · have hs_pos : 0 < numSections x := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
      have hs_pos' : 0 < numSections y := hnum ▸ hs_pos
      have hs_eq : s.cast hnum = ⟨numSections y - 1, Nat.sub_lt hs_pos' Nat.zero_lt_one⟩ := by
        ext; change s.val = numSections y - 1; have := s.isLt; omega
      rw [hs_eq, rightBorder_last y hs_pos']
      change k.val ≤ n - 1
      have := k.isLt
      omega
  have hy := eq_leftBorder_of_mem_section y (s.cast hnum) hk1' hk2'
  exact hx.trans ((hstrat s).trans hy.symm)

/-! ### Reversal symmetries of `leftBorder` and `rightBorder` -/

theorem leftBorder_rev {n : ℕ} (x : Fin n → Strategy) (s : Fin (numSections (x ∘ Fin.rev))) :
    leftBorder (x ∘ Fin.rev) s =
      (rightBorder x ⟨numSections x - 1 - s.val, by
        have hs_lt : s.val < numSections x := by simpa [numSections_rev] using s.isLt
        omega⟩).rev := by
  let f : Fin (numSections (x ∘ Fin.rev)) → Fin n := fun t ↦
    (rightBorder x ⟨numSections x - 1 - t.val, by
      have ht_lt : t.val < numSections x := by simpa [numSections_rev] using t.isLt
      omega⟩).rev
  have hf_eq : f = leftBorder (x ∘ Fin.rev) := by
    refine leftBorder_unique (x ∘ Fin.rev) (fun t ↦ ?_) (fun t₁ t₂ hlt ↦ ?_)
    · rw [isLeftBorder_rev, Fin.rev_rev]
      exact isRightBorder_rightBorder x _
    · refine Fin.rev_lt_rev.mpr (rightBorder_strictMono x ?_)
      change numSections x - 1 - t₂.val < numSections x - 1 - t₁.val
      have ht2 : t₂.val < numSections x := by simpa [numSections_rev] using t₂.isLt
      change t₁.val < t₂.val at hlt
      omega
  exact (congrFun hf_eq s).symm

theorem rightBorder_rev {n : ℕ} (x : Fin n → Strategy) (s : Fin (numSections (x ∘ Fin.rev))) :
    rightBorder (x ∘ Fin.rev) s =
      (leftBorder x ⟨numSections x - 1 - s.val, by
        have hs_lt : s.val < numSections x := by simpa [numSections_rev] using s.isLt
        omega⟩).rev := by
  let f : Fin (numSections (x ∘ Fin.rev)) → Fin n := fun t ↦
    (leftBorder x ⟨numSections x - 1 - t.val, by
      have ht_lt : t.val < numSections x := by simpa [numSections_rev] using t.isLt
      omega⟩).rev
  have hf_eq : f = rightBorder (x ∘ Fin.rev) := by
    refine rightBorder_unique (x ∘ Fin.rev) (fun t ↦ ?_) (fun t₁ t₂ hlt ↦ ?_)
    · rw [isRightBorder_rev, Fin.rev_rev]
      exact isLeftBorder_leftBorder x _
    · refine Fin.rev_lt_rev.mpr (leftBorder_strictMono x ?_)
      change numSections x - 1 - t₂.val < numSections x - 1 - t₁.val
      have ht2 : t₂.val < numSections x := by simpa [numSections_rev] using t₂.isLt
      change t₁.val < t₂.val at hlt
      omega
  exact (congrFun hf_eq s).symm

/-! ### Single-step border and strategy behavior when `numSections` is preserved -/

/-- When a single step preserves `numSections (x ∘ v)` on an admitted linear graph of length
$m \ge 2$ without switching a degree-$\ge 2$ endpoint, every section preserves its strategy and
every left border shifts by at most $1$ (with exact local configuration characterization whenever
it moves). -/
theorem leftBorder_step_of_numSections_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (u : V) (x : V → Strategy)
    (hend0 : u = v ⟨0, by omega⟩ → (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1)
    (hendLast : u = v ⟨m - 1, by omega⟩ → (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1)
    (hnum : numSections (step G π rule u x ∘ v) = numSections (x ∘ v)) :
    let x' := step G π rule u x
    ∀ s : Fin (numSections (x ∘ v)),
      (x' ∘ v) (leftBorder (x' ∘ v) (s.cast hnum.symm)) = (x ∘ v) (leftBorder (x ∘ v) s) ∧
      (leftBorder (x' ∘ v) (s.cast hnum.symm) = leftBorder (x ∘ v) s ∨
        (∃ (i : Fin m) (h1 : 0 < i.val) (h2 : i.val + 1 < m),
          u = v i ∧
          leftBorder (x ∘ v) s = ⟨i.val + 1, h2⟩ ∧
          leftBorder (x' ∘ v) (s.cast hnum.symm) = i ∧
          x (v ⟨i.val - 1, by omega⟩) = x (v i) ∧
          x (v ⟨i.val + 1, h2⟩) = (x (v i)).other ∧
          x' (v i) = (x (v i)).other) ∨
        (∃ (i : Fin m) (h1 : 0 < i.val) (h2 : i.val + 1 < m),
          u = v i ∧
          leftBorder (x ∘ v) s = i ∧
          leftBorder (x' ∘ v) (s.cast hnum.symm) = ⟨i.val + 1, h2⟩ ∧
          x (v ⟨i.val - 1, by omega⟩) = (x (v i)).other ∧
          x (v ⟨i.val + 1, h2⟩) = x (v i) ∧
          x' (v i) = (x (v i)).other)) := by
  dsimp only
  let x' := step G π rule u x
  let y := x ∘ v
  let y' := x' ∘ v
  rcases (step_admitsLinearGraph_cases G rule hπ hm hv u x hend0 hendLast).2 hnum with
    heq_v | ⟨i, h1, h2, rfl, hdiff, hupd⟩
  · intro s
    have hlb : leftBorder y' (s.cast hnum.symm) = leftBorder y s := by
      have hf : (fun t : Fin (numSections y) ↦ leftBorder y' (t.cast hnum.symm)) =
          leftBorder y := by
        refine leftBorder_unique y (fun t ↦ ?_) (fun t₁ t₂ hlt ↦ leftBorder_strictMono y' hlt)
        have hmem : IsLeftBorder (x' ∘ v) (leftBorder (x' ∘ v) (t.cast hnum.symm)) :=
          isLeftBorder_leftBorder (x' ∘ v) (t.cast hnum.symm)
        rw (occs := [1]) [show x' ∘ v = y from heq_v] at hmem
        exact hmem
      exact congrFun hf s
    refine ⟨?_, Or.inl hlb⟩
    change y' (leftBorder y' (s.cast hnum.symm)) = y (leftBorder y s)
    rw [hlb]
    exact congrFun heq_v (leftBorder y s)
  · let iPrev : Fin m := ⟨i.val - 1, by omega⟩
    let iNext : Fin m := ⟨i.val + 1, h2⟩
    have hsw_vi : x' (v i) = (x (v i)).other := by
      have h := congrFun hupd i
      change (x' ∘ v) i = Function.update (x ∘ v) i (x (v i)).other i at h
      simpa using h
    have hout_lb : ∀ k : Fin m, k ≠ i → k ≠ iNext → (IsLeftBorder y' k ↔ IsLeftBorder y k) := by
      intro k hki hkn
      by_cases hk0 : k.val = 0
      · exact iff_of_true ((isLeftBorder_iff).mpr (Or.inl hk0))
          ((isLeftBorder_iff).mpr (Or.inl hk0))
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        rw [isLeftBorder_iff_of_pos hk_pos, isLeftBorder_iff_of_pos hk_pos]
        have hprev_ne : (⟨k.val - 1, by omega⟩ : Fin m) ≠ i := by
          intro h; apply hkn; ext; have := congrArg Fin.val h; dsimp [iNext] at this ⊢; omega
        have hyk : y' k = y k := by
          change (x' ∘ v) k = (x ∘ v) k
          rw [hupd, Function.update_of_ne hki]
        have hyp : y' ⟨k.val - 1, by omega⟩ = y ⟨k.val - 1, by omega⟩ := by
          change (x' ∘ v) ⟨k.val - 1, by omega⟩ = (x ∘ v) ⟨k.val - 1, by omega⟩
          rw [hupd, Function.update_of_ne hprev_ne]
        rw [hyk, hyp]
    have hne_pi : iPrev ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp [iPrev] at this; omega
    have hne_ni : iNext ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp [iNext] at this; omega
    have hyi : y' i = (y i).other := by
      change (x' ∘ v) i = ((x ∘ v) i).other
      rw [hupd, Function.update_self]
      rfl
    have hyp : y' iPrev = y iPrev := by
      change (x' ∘ v) iPrev = (x ∘ v) iPrev
      rw [hupd, Function.update_of_ne hne_pi]
    have hyn : y' iNext = y iNext := by
      change (x' ∘ v) iNext = (x ∘ v) iNext
      rw [hupd, Function.update_of_ne hne_ni]
    have hlb_i_y' : IsLeftBorder y' i ↔ y iPrev ≠ (y i).other := by
      rw [isLeftBorder_iff_of_pos h1]
      have hidx : (⟨i.val - 1, by omega⟩ : Fin m) = iPrev := rfl
      rw [hidx, hyi, hyp]
    have hlb_n_y' : IsLeftBorder y' iNext ↔ (y i).other ≠ y iNext := by
      rw [isLeftBorder_iff_of_pos (by dsimp [iNext]; omega)]
      have hidx : (⟨iNext.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [iNext])
      rw [hidx, hyi, hyn]
    rcases Strategy.eq_or_eq_other (y i) (y iPrev) with hp_eq | hp_oth
    · have hn_oth : y iNext = (y i).other := by
        rcases Strategy.eq_or_eq_other (y i) (y iNext) with hn_eq | hn_oth
        · exact absurd (hp_eq.trans hn_eq.symm) hdiff
        · exact hn_oth
      have hnot_i_y : ¬ IsLeftBorder y i := by
        rw [isLeftBorder_iff_of_pos h1, not_not]
        exact hp_eq
      have hi_y' : IsLeftBorder y' i := by
        rw [hlb_i_y', hp_eq]
        exact Strategy.ne_other _
      let f : Fin (numSections y') → Fin m := fun t ↦
        if leftBorder y (t.cast hnum) = iNext then i else leftBorder y (t.cast hnum)
      have hf_eq : f = leftBorder y' := by
        refine leftBorder_unique y' (fun t ↦ ?_) (fun t₁ t₂ hlt ↦ ?_)
        · dsimp only [f]
          split_ifs with heq
          · exact hi_y'
          · have hlb_y := isLeftBorder_leftBorder y (t.cast hnum)
            have hne_i : leftBorder y (t.cast hnum) ≠ i := fun h ↦ hnot_i_y (h ▸ hlb_y)
            exact (hout_lb _ hne_i heq).mpr hlb_y
        · dsimp only [f]
          have hlt_y : leftBorder y (t₁.cast hnum) < leftBorder y (t₂.cast hnum) :=
            leftBorder_strictMono y hlt
          have hne1_i : leftBorder y (t₁.cast hnum) ≠ i :=
            fun h ↦ hnot_i_y (h ▸ isLeftBorder_leftBorder y _)
          have hne2_i : leftBorder y (t₂.cast hnum) ≠ i :=
            fun h ↦ hnot_i_y (h ▸ isLeftBorder_leftBorder y _)
          split_ifs with h_eq1 h_eq2 h_eq2
          · exact absurd (h_eq1.trans h_eq2.symm) (ne_of_lt hlt_y)
          · rw [h_eq1] at hlt_y
            exact lt_trans (by change i.val < i.val + 1; omega) hlt_y
          · rw [h_eq2] at hlt_y
            change (leftBorder y (t₁.cast hnum)).val < i.val
            change (leftBorder y (t₁.cast hnum)).val < i.val + 1 at hlt_y
            have hval_ne : (leftBorder y (t₁.cast hnum)).val ≠ i.val :=
              fun h ↦ hne1_i (Fin.ext h)
            omega
          · exact hlt_y
      intro s
      have hfs : leftBorder y' (s.cast hnum.symm) =
          if leftBorder y s = iNext then i else leftBorder y s :=
        (congrFun hf_eq (s.cast hnum.symm)).symm
      by_cases hs_eq : leftBorder y s = iNext
      · simp only [hs_eq, ↓reduceIte] at hfs
        refine ⟨?_, Or.inr (Or.inl ⟨i, h1, h2, rfl, hs_eq, hfs, hp_eq, hn_oth, hsw_vi⟩)⟩
        rw [hfs, hs_eq]
        exact hyi.trans hn_oth.symm
      · simp only [hs_eq, ↓reduceIte] at hfs
        have hne_i : leftBorder y s ≠ i := fun h ↦ hnot_i_y (h ▸ isLeftBorder_leftBorder y s)
        refine ⟨?_, Or.inl hfs⟩
        rw [hfs]
        change (x' ∘ v) (leftBorder y s) = (x ∘ v) (leftBorder y s)
        rw [hupd, Function.update_of_ne hne_i]
    · have hn_eq : y iNext = y i := by
        rcases Strategy.eq_or_eq_other (y i) (y iNext) with hn_eq | hn_oth
        · exact hn_eq
        · exact absurd (hp_oth.trans hn_oth.symm) hdiff
      have hnot_n_y : ¬ IsLeftBorder y iNext := by
        rw [isLeftBorder_iff_of_pos (by dsimp [iNext]; omega), not_not]
        have hidx : (⟨iNext.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp [iNext])
        rw [hidx]
        exact hn_eq.symm
      have hn_y' : IsLeftBorder y' iNext := by
        rw [hlb_n_y', hn_eq]
        exact Strategy.other_ne _
      let f : Fin (numSections y') → Fin m := fun t ↦
        if leftBorder y (t.cast hnum) = i then iNext else leftBorder y (t.cast hnum)
      have hf_eq : f = leftBorder y' := by
        refine leftBorder_unique y' (fun t ↦ ?_) (fun t₁ t₂ hlt ↦ ?_)
        · dsimp only [f]
          split_ifs with heq
          · exact hn_y'
          · have hlb_y := isLeftBorder_leftBorder y (t.cast hnum)
            have hne_n : leftBorder y (t.cast hnum) ≠ iNext := fun h ↦ hnot_n_y (h ▸ hlb_y)
            exact (hout_lb _ heq hne_n).mpr hlb_y
        · dsimp only [f]
          have hlt_y : leftBorder y (t₁.cast hnum) < leftBorder y (t₂.cast hnum) :=
            leftBorder_strictMono y hlt
          have hne1_n : leftBorder y (t₁.cast hnum) ≠ iNext :=
            fun h ↦ hnot_n_y (h ▸ isLeftBorder_leftBorder y _)
          have hne2_n : leftBorder y (t₂.cast hnum) ≠ iNext :=
            fun h ↦ hnot_n_y (h ▸ isLeftBorder_leftBorder y _)
          split_ifs with h_eq1 h_eq2 h_eq2
          · exact absurd (h_eq1.trans h_eq2.symm) (ne_of_lt hlt_y)
          · rw [h_eq1] at hlt_y
            change i.val + 1 < (leftBorder y (t₂.cast hnum)).val
            change i.val < (leftBorder y (t₂.cast hnum)).val at hlt_y
            have hval_ne : (leftBorder y (t₂.cast hnum)).val ≠ i.val + 1 :=
              fun h ↦ hne2_n (Fin.ext h)
            omega
          · rw [h_eq2] at hlt_y
            exact lt_trans hlt_y (by change i.val < i.val + 1; omega)
          · exact hlt_y
      intro s
      have hfs : leftBorder y' (s.cast hnum.symm) =
          if leftBorder y s = i then iNext else leftBorder y s :=
        (congrFun hf_eq (s.cast hnum.symm)).symm
      by_cases hs_eq : leftBorder y s = i
      · simp only [hs_eq, ↓reduceIte] at hfs
        refine ⟨?_, Or.inr (Or.inr ⟨i, h1, h2, rfl, hs_eq, hfs, hp_oth, hn_eq, hsw_vi⟩)⟩
        rw [hfs, hs_eq]
        exact hyn.trans hn_eq
      · simp only [hs_eq, ↓reduceIte] at hfs
        refine ⟨?_, Or.inl hfs⟩
        rw [hfs]
        change (x' ∘ v) (leftBorder y s) = (x ∘ v) (leftBorder y s)
        rw [hupd, Function.update_of_ne hs_eq]

private theorem trajectory_step_leftBorder {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (a : ℕ → V) (x₀ : V → Strategy) {T : ℕ}
    (hend0 : (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨0, by omega⟩) =
        trajectory G π rule a x₀ t (v ⟨0, by omega⟩))
    (hendLast : (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, by omega⟩) =
        trajectory G π rule a x₀ t (v ⟨m - 1, by omega⟩))
    (hconst : ∀ t ≥ T,
      numSections (trajectory G π rule a x₀ t ∘ v) =
        numSections (trajectory G π rule a x₀ T ∘ v))
    {t : ℕ} (ht : T ≤ t)
    (s : Fin (numSections (trajectory G π rule a x₀ t ∘ v))) :
    let hstep_num : numSections (trajectory G π rule a x₀ (t + 1) ∘ v) =
        numSections (trajectory G π rule a x₀ t ∘ v) :=
      (hconst (t + 1) (by omega)).trans (hconst t ht).symm
    let x := trajectory G π rule a x₀ t
    let x' := trajectory G π rule a x₀ (t + 1)
    (x' ∘ v) (leftBorder (x' ∘ v) (s.cast hstep_num.symm)) = (x ∘ v) (leftBorder (x ∘ v) s) ∧
    (leftBorder (x' ∘ v) (s.cast hstep_num.symm) = leftBorder (x ∘ v) s ∨
      (∃ (i : Fin m) (h1 : 0 < i.val) (h2 : i.val + 1 < m),
        a t = v i ∧
        leftBorder (x ∘ v) s = ⟨i.val + 1, h2⟩ ∧
        leftBorder (x' ∘ v) (s.cast hstep_num.symm) = i ∧
        x (v ⟨i.val - 1, by omega⟩) = x (v i) ∧
        x (v ⟨i.val + 1, h2⟩) = (x (v i)).other ∧
        x' (v i) = (x (v i)).other) ∨
      (∃ (i : Fin m) (h1 : 0 < i.val) (h2 : i.val + 1 < m),
        a t = v i ∧
        leftBorder (x ∘ v) s = i ∧
        leftBorder (x' ∘ v) (s.cast hstep_num.symm) = ⟨i.val + 1, h2⟩ ∧
        x (v ⟨i.val - 1, by omega⟩) = (x (v i)).other ∧
        x (v ⟨i.val + 1, h2⟩) = x (v i) ∧
        x' (v i) = (x (v i)).other)) := by
  dsimp only
  let x := trajectory G π rule a x₀ t
  have hstep_num : numSections (step G π rule (a t) x ∘ v) = numSections (x ∘ v) :=
    (hconst (t + 1) (by omega)).trans (hconst t ht).symm
  by_cases hfix : step G π rule (a t) x = x
  · have hfix_v : trajectory G π rule a x₀ (t + 1) ∘ v = x ∘ v := by
      rw [trajectory_succ]
      exact congrArg (· ∘ v) hfix
    have hlb : leftBorder (trajectory G π rule a x₀ (t + 1) ∘ v)
        (s.cast ((hconst (t + 1) (by omega)).trans (hconst t ht).symm).symm) =
        leftBorder (x ∘ v) s := by
      have hf : (fun r : Fin (numSections (x ∘ v)) ↦
          leftBorder (trajectory G π rule a x₀ (t + 1) ∘ v)
            (r.cast ((hconst (t + 1) (by omega)).trans (hconst t ht).symm).symm)) =
          leftBorder (x ∘ v) := by
        refine leftBorder_unique (x ∘ v) (fun r ↦ ?_)
          (fun r₁ r₂ hlt ↦ leftBorder_strictMono _ hlt)
        let hr' : Fin (numSections (trajectory G π rule a x₀ (t + 1) ∘ v)) :=
          r.cast ((hconst (t + 1) (by omega)).trans (hconst t ht).symm).symm
        have hmem : IsLeftBorder (trajectory G π rule a x₀ (t + 1) ∘ v)
            (leftBorder (trajectory G π rule a x₀ (t + 1) ∘ v) hr') :=
          isLeftBorder_leftBorder _ _
        rw (occs := [1]) [hfix_v] at hmem
        exact hmem
      exact congrFun hf s
    refine ⟨?_, Or.inl hlb⟩
    rw [hlb]
    exact congrFun hfix_v (leftBorder (x ∘ v) s)
  · have hsw : updateAgent G π rule (a t) x ≠ x (a t) := fun h ↦
      hfix ((step_eq_self_iff G π rule (a t) x).mpr h)
    have h0 : a t = v ⟨0, by omega⟩ → (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1 := by
      intro hat
      rcases hend0 with hdeg | hsame
      · exact hdeg
      · exfalso
        have hs' := hsame t ht
        rw [trajectory_succ] at hs'
        change step G π rule (a t) x (v ⟨0, by omega⟩) = x (v ⟨0, by omega⟩) at hs'
        rw [← hat, step_self] at hs'
        exact hsw hs'
    have hLast : a t = v ⟨m - 1, by omega⟩ →
        (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1 := by
      intro hat
      rcases hendLast with hdeg | hsame
      · exact hdeg
      · exfalso
        have hs' := hsame t ht
        rw [trajectory_succ] at hs'
        change step G π rule (a t) x (v ⟨m - 1, by omega⟩) = x (v ⟨m - 1, by omega⟩) at hs'
        rw [← hat, step_self] at hs'
        exact hsw hs'
    exact leftBorder_step_of_numSections_eq G rule hπ hm hv (a t) x h0 hLast hstep_num s

/-- Inductive invariance of section strategies on `[T, ∞)` whenever $m \ge 2$,
`numSections (traj t ∘ v)` is constant, and no degree-$\ge 2$ endpoint switches. -/
theorem strategy_leftBorder_eq_of_numSections_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (a : ℕ → V) (x₀ : V → Strategy) {T : ℕ}
    (hend0 : (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨0, by omega⟩) =
        trajectory G π rule a x₀ t (v ⟨0, by omega⟩))
    (hendLast : (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, by omega⟩) =
        trajectory G π rule a x₀ t (v ⟨m - 1, by omega⟩))
    (hconst : ∀ t ≥ T,
      numSections (trajectory G π rule a x₀ t ∘ v) =
        numSections (trajectory G π rule a x₀ T ∘ v))
    {t : ℕ} (ht : T ≤ t) (s : Fin (numSections (trajectory G π rule a x₀ T ∘ v))) :
    (trajectory G π rule a x₀ t ∘ v)
        (leftBorder (trajectory G π rule a x₀ t ∘ v) (s.cast (hconst t ht).symm)) =
      (trajectory G π rule a x₀ T ∘ v)
        (leftBorder (trajectory G π rule a x₀ T ∘ v) s) := by
  suffices hadd : ∀ k : ℕ,
      (trajectory G π rule a x₀ (T + k) ∘ v)
          (leftBorder (trajectory G π rule a x₀ (T + k) ∘ v)
            (s.cast (hconst (T + k) (by omega)).symm)) =
        (trajectory G π rule a x₀ T ∘ v)
          (leftBorder (trajectory G π rule a x₀ T ∘ v) s) by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hadd k
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_ge : T ≤ T + k := by omega
    have hstep := (trajectory_step_leftBorder G rule hπ hm hv a x₀ hend0 hendLast hconst hk_ge
      (s.cast (hconst (T + k) hk_ge).symm)).1
    have hstep' :
        (trajectory G π rule a x₀ (T + k + 1) ∘ v)
          (leftBorder (trajectory G π rule a x₀ (T + k + 1) ∘ v)
            (s.cast (hconst (T + k + 1) (by omega)).symm)) =
        (trajectory G π rule a x₀ (T + k) ∘ v)
          (leftBorder (trajectory G π rule a x₀ (T + k) ∘ v)
            (s.cast (hconst (T + k) hk_ge).symm)) := by
      convert hstep using 2
      ext
      rfl
    exact hstep'.trans ih

/-! ### Lemma `lem_leftBordersOnlyMoveLeft` (`main.tex:306-392`) -/

/-- Admitted-path left-border monotonicity (`lem_leftBordersOnlyMoveLeft`, first equation):
on an admitted linear graph whose vertices all have degree at most $2$, once `numSections` is
fixed on `[T, ∞)` and no degree-$\ge 2$ endpoint switches, if a left border $L_s$ moves left at
$t_1 + 1$, then $L_s(t + 1) \le L_s(t)$ for all $t \ge t_1$. -/
theorem lem_leftBordersOnlyMoveLeft_admits {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (hdeg : ∀ j : Fin m, (G.neighborSet (v j)).ncard ≤ 2)
    (a : ℕ → V) (x₀ : V → Strategy) {T : ℕ}
    (hend0 : ∀ hm : 0 < m, (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) =
        trajectory G π rule a x₀ t (v ⟨0, hm⟩))
    (hendLast : ∀ hm : 0 < m,
      (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
        trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
    (hconst : ∀ t ≥ T,
      numSections (trajectory G π rule a x₀ t ∘ v) =
        numSections (trajectory G π rule a x₀ T ∘ v))
    (s : Fin (numSections (trajectory G π rule a x₀ T ∘ v)))
    {t₁ : ℕ} (ht₁ : T ≤ t₁)
    (hmove : (leftBorder (trajectory G π rule a x₀ (t₁ + 1) ∘ v)
        (s.cast (hconst (t₁ + 1) (by omega)).symm)).val + 1 =
      (leftBorder (trajectory G π rule a x₀ t₁ ∘ v) (s.cast (hconst t₁ ht₁).symm)).val)
    {t : ℕ} (ht : t₁ ≤ t) :
    leftBorder (trajectory G π rule a x₀ (t + 1) ∘ v)
        (s.cast (hconst (t + 1) (by omega)).symm) ≤
      leftBorder (trajectory G π rule a x₀ t ∘ v)
        (s.cast (hconst t (le_trans ht₁ ht)).symm) := by
  have hm2 : 2 ≤ m := by
    have hlt := (leftBorder (trajectory G π rule a x₀ t₁ ∘ v) (s.cast (hconst t₁ ht₁).symm)).isLt
    omega
  let L : ℕ → Fin m := fun r ↦
    if hr : T ≤ r then
      leftBorder (trajectory G π rule a x₀ r ∘ v) (s.cast (hconst r hr).symm)
    else
      ⟨0, by omega⟩
  have hL_eq : ∀ r (hr : T ≤ r),
      L r = leftBorder (trajectory G π rule a x₀ r ∘ v) (s.cast (hconst r hr).symm) := by
    intro r hr; simp [L, hr]
  have hend0' := hend0 (by omega)
  have hendLast' := hendLast (by omega)
  have hstepL : ∀ r (hr : T ≤ r),
      L (r + 1) = L r ∨
        (∃ (p : Fin m) (hp1 : 0 < p.val) (hp2 : p.val + 1 < m),
          a r = v p ∧ L r = ⟨p.val + 1, hp2⟩ ∧ L (r + 1) = p ∧
          trajectory G π rule a x₀ r (v ⟨p.val - 1, by omega⟩) =
            trajectory G π rule a x₀ r (v p) ∧
          trajectory G π rule a x₀ r (v ⟨p.val + 1, hp2⟩) =
            (trajectory G π rule a x₀ r (v p)).other ∧
          trajectory G π rule a x₀ (r + 1) (v p) =
            (trajectory G π rule a x₀ r (v p)).other) ∨
        (∃ (p : Fin m) (hp1 : 0 < p.val) (hp2 : p.val + 1 < m),
          a r = v p ∧ L r = p ∧ L (r + 1) = ⟨p.val + 1, hp2⟩ ∧
          trajectory G π rule a x₀ r (v ⟨p.val - 1, by omega⟩) =
            (trajectory G π rule a x₀ r (v p)).other ∧
          trajectory G π rule a x₀ r (v ⟨p.val + 1, hp2⟩) =
            trajectory G π rule a x₀ r (v p) ∧
          trajectory G π rule a x₀ (r + 1) (v p) =
            (trajectory G π rule a x₀ r (v p)).other) := by
    intro r hr
    have hst := (trajectory_step_leftBorder G rule hπ hm2 hv a x₀ hend0' hendLast' hconst hr
      (s.cast (hconst r hr).symm)).2
    have hc : (s.cast (hconst r hr).symm).cast
        ((hconst (r + 1) (by omega)).trans (hconst r hr).symm).symm =
        s.cast (hconst (r + 1) (by omega)).symm := by ext; rfl
    rw [hL_eq r hr, hL_eq (r + 1) (by omega), ← hc]
    exact hst
  suffices hall : ∀ d : ℕ, L (t₁ + d + 1) ≤ L (t₁ + d) by
    have hd := hall (t - t₁)
    have hsum1 : t₁ + (t - t₁) = t := by omega
    have hsum2 : t₁ + (t - t₁) + 1 = t + 1 := by omega
    rw [hsum2, hsum1, hL_eq t (le_trans ht₁ ht), hL_eq (t + 1) (by omega)] at hd
    exact hd
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.add_zero]
      rw [hL_eq (t₁ + 1) (by omega), hL_eq t₁ ht₁]
      change (leftBorder _ _).val ≤ (leftBorder _ _).val
      omega
    · by_contra hgt
      push Not at hgt
      let t₃ := t₁ + d
      have ht₃_ge : T ≤ t₃ := by omega
      rcases hstepL t₃ ht₃_ge with heq3 | ⟨p, _, hp2, _, hL3, hL3', _, _, _⟩ |
        ⟨p₃, hp₃1, hp₃2, hat₃, hL3, hL3', hx3_prev, hx3_next, hx3_sw⟩
      · rw [heq3] at hgt; exact lt_irrefl _ hgt
      · rw [hL3, hL3'] at hgt
        change p.val + 1 < p.val at hgt; omega
      · let DecSet : Finset ℕ := (Finset.range d).filter fun k ↦ L (t₁ + k + 1) < L (t₁ + k)
        have h0_mem : 0 ∈ DecSet := by
          simp only [DecSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          simp only [Nat.add_zero]
          rw [hL_eq (t₁ + 1) (by omega), hL_eq t₁ ht₁]
          change (leftBorder _ _).val < (leftBorder _ _).val
          omega
        let k₂ := DecSet.max' ⟨0, h0_mem⟩
        have hk₂_mem : k₂ ∈ DecSet := Finset.max'_mem DecSet ⟨0, h0_mem⟩
        rw [Finset.mem_filter, Finset.mem_range] at hk₂_mem
        let t₂ := t₁ + k₂
        have ht₂_ge : T ≤ t₂ := by omega
        have hconst_L : ∀ r, t₂ + 1 ≤ r → r ≤ t₃ → L r = L (t₂ + 1) := by
          intro r hr1 hr2
          obtain ⟨m_step, rfl⟩ := Nat.exists_eq_add_of_le hr1
          induction m_step with
          | zero => simp
          | succ m_step ihm =>
            have hidx_lt : k₂ + 1 + m_step < d := by omega
            have hle_ih : L (t₁ + (k₂ + 1 + m_step) + 1) ≤ L (t₁ + (k₂ + 1 + m_step)) :=
              ih (k₂ + 1 + m_step) hidx_lt
            have hnot_lt : ¬ L (t₁ + (k₂ + 1 + m_step) + 1) < L (t₁ + (k₂ + 1 + m_step)) := by
              intro hlt_step
              have hm_in : k₂ + 1 + m_step ∈ DecSet :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt, hlt_step⟩
              have := Finset.le_max' DecSet _ hm_in
              omega
            have heq_step : L (t₂ + 1 + (m_step + 1)) = L (t₂ + 1 + m_step) := by
              have h1' : t₂ + 1 + (m_step + 1) = t₁ + (k₂ + 1 + m_step) + 1 := by omega
              have h2' : t₂ + 1 + m_step = t₁ + (k₂ + 1 + m_step) := by omega
              rw [h1', h2']
              exact le_antisymm hle_ih (not_lt.mp hnot_lt)
            exact heq_step.trans (ihm (by omega) (by omega))
        have hL_t21_eq_t3 : L (t₂ + 1) = L t₃ := (hconst_L t₃ (by omega) le_rfl).symm
        rcases hstepL t₂ ht₂_ge with heq2 |
          ⟨p₂, hp₂1, hp₂2, hat₂, hL2, hL2', hx2_prev, hx2_next, hx2_sw⟩ |
          ⟨p₂, _, hp₂2, _, hL2, hL2', _, _, _⟩
        · exact absurd heq2 (ne_of_lt hk₂_mem.2)
        · have hp_eq : p₂ = p₃ := hL2'.symm.trans (hL_t21_eq_t3.trans hL3)
          subst hp_eq
          let iNode : Fin m := ⟨p₂.val + 1, hp₂2⟩
          let pPrev : Fin m := ⟨p₂.val - 1, by omega⟩
          let C := (trajectory G π rule a x₀ T ∘ v)
            (leftBorder (trajectory G π rule a x₀ T ∘ v) s)
          have hstrat_t2 : trajectory G π rule a x₀ t₂ (v iNode) = C := by
            have hst := strategy_leftBorder_eq_of_numSections_const G rule hπ hm2 hv a x₀
              hend0' hendLast' hconst ht₂_ge s
            rw [← hL_eq t₂ ht₂_ge, hL2] at hst
            exact hst
          have hstrat_t3 : trajectory G π rule a x₀ t₃ (v p₂) = C := by
            have hst := strategy_leftBorder_eq_of_numSections_const G rule hπ hm2 hv a x₀
              hend0' hendLast' hconst ht₃_ge s
            rw [← hL_eq t₃ ht₃_ge, hL3] at hst
            exact hst
          have hx2_p : trajectory G π rule a x₀ t₂ (v p₂) = C.other := by
            have := congrArg Strategy.other hx2_next
            change (trajectory G π rule a x₀ t₂ (v iNode)).other =
              (trajectory G π rule a x₀ t₂ (v p₂)).other.other at this
            rw [Strategy.other_other, hstrat_t2] at this
            exact this.symm
          have hx2_pr : trajectory G π rule a x₀ t₂ (v pPrev) = C.other :=
            hx2_prev.trans hx2_p
          have hx3_pr : trajectory G π rule a x₀ t₃ (v pPrev) = C.other :=
            hx3_prev.trans (congrArg Strategy.other hstrat_t3)
          have hx3_in : trajectory G π rule a x₀ t₃ (v iNode) = C :=
            hx3_next.trans hstrat_t3
          have hu_le : utility G π (v iNode) (trajectory G π rule a x₀ t₂) ≤
              utility G π (v iNode) (trajectory G π rule a x₀ t₃) :=
            utility_le_of_deg_le_two G (hπ (v iNode)) (hdeg iNode)
              (hv.adj_succ hp₂2).symm hstrat_t2 hx3_in hx2_p hstrat_t3
          have hsw2 : updateAgent G π rule (v p₂) (trajectory G π rule a x₀ t₂) ≠
              trajectory G π rule a x₀ t₂ (v p₂) := by
            rw [← hat₂, ← trajectory_succ_self, hat₂, hx2_sw]
            exact Strategy.other_ne _
          have hsw3 : updateAgent G π rule (v p₂) (trajectory G π rule a x₀ t₃) ≠
              trajectory G π rule a x₀ t₃ (v p₂) := by
            rw [← hat₃, ← trajectory_succ_self, hat₃, hx3_sw]
            exact Strategy.other_ne _
          have hne_pn : v pPrev ≠ v iNode := fun h ↦ by
            have := congrArg Fin.val (hv.injective h)
            dsimp [pPrev, iNode] at this; omega
          have himp := not_tendToSwitch_of_tendToSwitch_deg_le_two G hπ
            (hdeg pPrev) (hv.ncard_interior hp₂1 hp₂2)
            (hv.adj_pred hp₂1).symm (hv.adj_succ hp₂2) hne_pn
            hx2_pr hx2_p (by rw [Strategy.other_other]; exact hstrat_t2)
            hx3_pr (by rw [Strategy.other_other]; exact hstrat_t3)
            (by rw [Strategy.other_other]; exact hx3_in)
            hu_le hsw2
          exact hsw3 himp
        · rw [hL2, hL2'] at hk₂_mem
          have hlt2 := hk₂_mem.2
          change p₂.val + 1 < p₂.val at hlt2
          omega

/-- Admitted-path right-border monotonicity (`lem_leftBordersOnlyMoveLeft`, second equation),
deduced by reversal symmetry from `lem_leftBordersOnlyMoveLeft_admits`. -/
theorem lem_rightBordersOnlyMoveRight_admits {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (hdeg : ∀ j : Fin m, (G.neighborSet (v j)).ncard ≤ 2)
    (a : ℕ → V) (x₀ : V → Strategy) {T : ℕ}
    (hend0 : ∀ hm : 0 < m, (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) =
        trajectory G π rule a x₀ t (v ⟨0, hm⟩))
    (hendLast : ∀ hm : 0 < m,
      (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
      ∀ t ≥ T, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
        trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩))
    (hconst : ∀ t ≥ T,
      numSections (trajectory G π rule a x₀ t ∘ v) =
        numSections (trajectory G π rule a x₀ T ∘ v))
    (s : Fin (numSections (trajectory G π rule a x₀ T ∘ v)))
    {t₁ : ℕ} (ht₁ : T ≤ t₁)
    (hmove : (rightBorder (trajectory G π rule a x₀ (t₁ + 1) ∘ v)
        (s.cast (hconst (t₁ + 1) (by omega)).symm)).val =
      (rightBorder (trajectory G π rule a x₀ t₁ ∘ v) (s.cast (hconst t₁ ht₁).symm)).val + 1)
    {t : ℕ} (ht : t₁ ≤ t) :
    rightBorder (trajectory G π rule a x₀ t ∘ v)
        (s.cast (hconst t (le_trans ht₁ ht)).symm) ≤
      rightBorder (trajectory G π rule a x₀ (t + 1) ∘ v)
        (s.cast (hconst (t + 1) (by omega)).symm) := by
  let vRev := v ∘ Fin.rev
  have hvRev : AdmitsLinearGraph G vRev := hv.rev
  have hdegRev : ∀ j : Fin m, (G.neighborSet (vRev j)).ncard ≤ 2 := fun j ↦ hdeg j.rev
  have hend0Rev : ∀ hm : 0 < m, (G.neighborSet (vRev ⟨0, hm⟩)).ncard ≤ 1 ∨
      ∀ r ≥ T, trajectory G π rule a x₀ (r + 1) (vRev ⟨0, hm⟩) =
        trajectory G π rule a x₀ r (vRev ⟨0, hm⟩) := by
    intro hm
    have hr : (⟨0, hm⟩ : Fin m).rev = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
      ext; simp [Fin.val_rev]
    simpa [vRev, Function.comp_apply, hr] using hendLast hm
  have hendLastRev : ∀ hm : 0 < m,
      (G.neighborSet (vRev ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
      ∀ r ≥ T, trajectory G π rule a x₀ (r + 1) (vRev ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
        trajectory G π rule a x₀ r (vRev ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
    intro hm
    have hr : (⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ : Fin m).rev = ⟨0, hm⟩ := by
      ext; simp [Fin.val_rev]; omega
    simpa [vRev, Function.comp_apply, hr] using hend0 hm
  have hconstRev : ∀ r ≥ T,
      numSections (trajectory G π rule a x₀ r ∘ vRev) =
        numSections (trajectory G π rule a x₀ T ∘ vRev) := by
    intro r hr
    change numSections ((trajectory G π rule a x₀ r ∘ v) ∘ Fin.rev) =
      numSections ((trajectory G π rule a x₀ T ∘ v) ∘ Fin.rev)
    rw [numSections_rev, numSections_rev]
    exact hconst r hr
  let S := numSections (trajectory G π rule a x₀ T ∘ v)
  let sRev : Fin (numSections (trajectory G π rule a x₀ T ∘ vRev)) :=
    ⟨S - 1 - s.val, by
      change S - 1 - s.val < numSections ((trajectory G π rule a x₀ T ∘ v) ∘ Fin.rev)
      rw [numSections_rev]
      have := s.isLt; omega⟩
  have hrel : ∀ r (hr : T ≤ r),
      leftBorder (trajectory G π rule a x₀ r ∘ vRev) (sRev.cast (hconstRev r hr).symm) =
        (rightBorder (trajectory G π rule a x₀ r ∘ v) (s.cast (hconst r hr).symm)).rev := by
    intro r hr
    change leftBorder
        ((trajectory G π rule a x₀ r ∘ v) ∘ Fin.rev) (sRev.cast (hconstRev r hr).symm) =
      (rightBorder (trajectory G π rule a x₀ r ∘ v) (s.cast (hconst r hr).symm)).rev
    rw [leftBorder_rev]
    congr 2
    ext
    dsimp only [sRev, Fin.cast]
    have hcr : numSections (trajectory G π rule a x₀ r ∘ v) = S := hconst r hr
    have hs_lt : s.val < S := s.isLt
    omega
  have hmoveRev :
      (leftBorder (trajectory G π rule a x₀ (t₁ + 1) ∘ vRev)
          (sRev.cast (hconstRev (t₁ + 1) (by omega)).symm)).val + 1 =
        (leftBorder (trajectory G π rule a x₀ t₁ ∘ vRev)
          (sRev.cast (hconstRev t₁ ht₁).symm)).val := by
    rw [hrel (t₁ + 1) (by omega), hrel t₁ ht₁, Fin.val_rev, Fin.val_rev]
    have hlt := (rightBorder (trajectory G π rule a x₀ (t₁ + 1) ∘ v)
      (s.cast (hconst (t₁ + 1) (by omega)).symm)).isLt
    omega
  have hleRev := lem_leftBordersOnlyMoveLeft_admits G rule hπ hvRev hdegRev a x₀
    hend0Rev hendLastRev hconstRev sRev ht₁ hmoveRev ht
  rw [hrel (t + 1) (by omega), hrel t (le_trans ht₁ ht), Fin.rev_le_rev] at hleRev
  exact hleRev

/-- Lemma `lem_leftBordersOnlyMoveLeft` (`main.tex:306-320`, first equation) on
`SimpleGraph.pathGraph n`: once the number of sections is fixed on `[T, ∞)`, if the left border
$L_s$ moves left at $t_1 + 1$, then $L_s(t + 1) \le L_s(t)$ for all $t \ge t_1$. -/
theorem lem_leftBordersOnlyMoveLeft {n : ℕ}
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i))
    (a : ℕ → Fin n) (x₀ : Fin n → Strategy) {T : ℕ}
    (hconst : ∀ t ≥ T,
      numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t) =
        numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ T))
    (s : Fin (numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ T)))
    {t₁ : ℕ} (ht₁ : T ≤ t₁)
    (hmove : (leftBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ (t₁ + 1))
        (s.cast (hconst (t₁ + 1) (by omega)).symm)).val + 1 =
      (leftBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t₁)
        (s.cast (hconst t₁ ht₁).symm)).val)
    {t : ℕ} (ht : t₁ ≤ t) :
    leftBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ (t + 1))
        (s.cast (hconst (t + 1) (by omega)).symm) ≤
      leftBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t)
        (s.cast (hconst t (le_trans ht₁ ht)).symm) :=
  lem_leftBordersOnlyMoveLeft_admits (SimpleGraph.pathGraph n) rule hπ
    (admitsLinearGraph_pathGraph n) pathGraph_ncard_le_two a x₀
    (fun hn ↦ Or.inl (pathGraph_ncard_zero_le_one hn))
    (fun hn ↦ Or.inl (pathGraph_ncard_last_le_one hn))
    hconst s ht₁ hmove ht

/-- Lemma `lem_leftBordersOnlyMoveLeft` (`main.tex:306-320`, second equation) on
`SimpleGraph.pathGraph n`: once the number of sections is fixed on `[T, ∞)`, if the right border
$R_s$ moves right at $t_1 + 1$, then $R_s(t) \le R_s(t + 1)$ for all $t \ge t_1$. -/
theorem lem_rightBordersOnlyMoveRight {n : ℕ}
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i))
    (a : ℕ → Fin n) (x₀ : Fin n → Strategy) {T : ℕ}
    (hconst : ∀ t ≥ T,
      numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t) =
        numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ T))
    (s : Fin (numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ T)))
    {t₁ : ℕ} (ht₁ : T ≤ t₁)
    (hmove : (rightBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ (t₁ + 1))
        (s.cast (hconst (t₁ + 1) (by omega)).symm)).val =
      (rightBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t₁)
        (s.cast (hconst t₁ ht₁).symm)).val + 1)
    {t : ℕ} (ht : t₁ ≤ t) :
    rightBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t)
        (s.cast (hconst t (le_trans ht₁ ht)).symm) ≤
      rightBorder (trajectory (SimpleGraph.pathGraph n) π rule a x₀ (t + 1))
        (s.cast (hconst (t + 1) (by omega)).symm) :=
  lem_rightBordersOnlyMoveRight_admits (SimpleGraph.pathGraph n) rule hπ
    (admitsLinearGraph_pathGraph n) pathGraph_ncard_le_two a x₀
    (fun hn ↦ Or.inl (pathGraph_ncard_zero_le_one hn))
    (fun hn ↦ Or.inl (pathGraph_ncard_last_le_one hn))
    hconst s ht₁ hmove ht

/-! ### Finite-time stabilization and Proposition `prop_equlibrationOfPathStructuredPopulations` -/

private theorem antitone_of_step_le {f : ℕ → ℕ} (hanti : ∀ t, f (t + 1) ≤ f t) (t : ℕ) :
    f t ≤ f 0 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (hanti t).trans ih

private theorem eventually_const_of_step_antitone :
    ∀ B : ℕ, ∀ f : ℕ → ℕ, f 0 ≤ B → (∀ t, f (t + 1) ≤ f t) →
      ∃ T : ℕ, ∀ t ≥ T, f t = f T
  | 0, f, h0, hanti => by
    refine ⟨0, fun t _ ↦ ?_⟩
    have ht := antitone_of_step_le hanti t
    omega
  | B + 1, f, h0, hanti => by
    by_cases hex : ∃ t₁, f t₁ < f 0
    · obtain ⟨t₁, ht₁⟩ := hex
      have h0' : f (t₁ + 0) ≤ B := by
        rw [Nat.add_zero]
        omega
      obtain ⟨T', hT'⟩ := eventually_const_of_step_antitone B (fun k ↦ f (t₁ + k)) h0'
        (fun k ↦ by simpa [Nat.add_assoc] using hanti (t₁ + k))
      refine ⟨t₁ + T', fun t ht ↦ ?_⟩
      have h := hT' (t - t₁) (by omega)
      simpa [show t₁ + (t - t₁) = t by omega] using h
    · push Not at hex
      refine ⟨0, fun t _ ↦ ?_⟩
      have ht := antitone_of_step_le hanti t
      exact le_antisymm ht (hex t)

private theorem eventually_const_of_step_monotone_bdd {M : ℕ} (f : ℕ → ℕ)
    (hbdd : ∀ t, f t ≤ M) (hmono : ∀ t, f t ≤ f (t + 1)) :
    ∃ T : ℕ, ∀ t ≥ T, f t = f T := by
  obtain ⟨T, hT⟩ := eventually_const_of_step_antitone M (fun t ↦ M - f t) (by omega)
    (fun t ↦ by have := hmono t; omega)
  refine ⟨T, fun t ht ↦ ?_⟩
  have h1 := hT t ht
  have h2 := hbdd t
  have h3 := hbdd T
  omega

/-- Every admitted linear graph whose vertices have degree at most $2$ and whose degree-$2$
endpoints eventually stop changing strategy reaches a fixed strategy profile on the admitted path
in finite time. -/
theorem admitsLinearGraph_eventually_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (hdeg : ∀ j : Fin m, (G.neighborSet (v j)).ncard ≤ 2)
    (a : ℕ → V) (x₀ : V → Strategy) {T₀ : ℕ}
    (hend0 : ∀ hm : 0 < m,
      (if m = 1 then (G.neighborSet (v ⟨0, hm⟩)).ncard = 0
       else (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1) ∨
      ∀ t ≥ T₀, trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) =
        trajectory G π rule a x₀ t (v ⟨0, hm⟩))
    (hendLast : ∀ hm : 0 < m,
      (if m = 1 then (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard = 0
       else (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1) ∨
      ∀ t ≥ T₀, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
        trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) :
    ∃ T ≥ T₀, ∀ t ≥ T,
      trajectory G π rule a x₀ t ∘ v = trajectory G π rule a x₀ T ∘ v := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨T₀, le_rfl, fun t _ ↦ ?_⟩
    funext i
    exact i.elim0
  · by_cases hm1 : m = 1
    · subst hm1
      have hstep0 : ∀ t ≥ T₀, trajectory G π rule a x₀ (t + 1) (v ⟨0, Nat.zero_lt_one⟩) =
          trajectory G π rule a x₀ t (v ⟨0, Nat.zero_lt_one⟩) := by
        rcases hend0 Nat.zero_lt_one with hdeg0 | hsame0
        · simp only [↓reduceIte] at hdeg0
          intro t _
          by_cases hat : a t = v ⟨0, Nat.zero_lt_one⟩
          · rw [trajectory_succ, hat, step_self]
            refine updateAgent_eq_self_of_forall_adj_eq G (hπ (v ⟨0, Nat.zero_lt_one⟩)) ?_
            intro j hadj
            exfalso
            have hfin : (G.neighborSet (v ⟨0, Nat.zero_lt_one⟩)).Finite := Set.toFinite _
            have hpos := (Set.ncard_pos hfin).mpr ⟨j, hadj⟩
            omega
          · exact trajectory_succ_of_ne G π rule a x₀ t (Ne.symm hat)
        · exact hsame0
      refine ⟨T₀, le_rfl, fun t ht ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      funext i
      rw [Fin.eq_zero i]
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc]
        exact (hstep0 (T₀ + k) (by omega)).trans (ih (by omega))
    · have hm2 : 2 ≤ m := by omega
      have hend0_raw : ∀ hm : 0 < m, (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1 ∨
          ∀ t ≥ T₀, trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) =
            trajectory G π rule a x₀ t (v ⟨0, hm⟩) := by
        intro hm
        simpa [hm1] using hend0 hm
      have hendLast_raw : ∀ hm : 0 < m,
          (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
          ∀ t ≥ T₀, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
            trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
        intro hm
        simpa [hm1] using hendLast hm
      obtain ⟨k₁, hk₁⟩ := eventually_const_of_step_antitone
        (numSections (trajectory G π rule a x₀ T₀ ∘ v))
        (fun k ↦ numSections (trajectory G π rule a x₀ (T₀ + k) ∘ v))
        le_rfl
        (fun k ↦ by
          rw [← Nat.add_assoc]
          exact numSections_trajectory_succ_le_of_admitsLinearGraph G rule hπ hv a x₀ (T₀ + k)
            (fun hm ↦ (hend0_raw hm).imp_right fun h ↦ h (T₀ + k) (by omega))
            (fun hm ↦ (hendLast_raw hm).imp_right fun h ↦ h (T₀ + k) (by omega)))
      let T₁ := T₀ + k₁
      have hT₁_ge : T₀ ≤ T₁ := by omega
      have hconst : ∀ t ≥ T₁,
          numSections (trajectory G π rule a x₀ t ∘ v) =
            numSections (trajectory G π rule a x₀ T₁ ∘ v) := by
        intro t ht
        have h := hk₁ (t - T₀) (by omega)
        simpa [T₁, show T₀ + (t - T₀) = t by omega] using h
      have hend0_T₁ : ∀ hm : 0 < m, (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1 ∨
          ∀ t ≥ T₁, trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) =
            trajectory G π rule a x₀ t (v ⟨0, hm⟩) :=
        fun hm ↦ (hend0_raw hm).imp_right fun h t ht ↦ h t (by dsimp only [T₁] at ht; omega)
      have hendLast_T₁ : ∀ hm : 0 < m,
          (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
          ∀ t ≥ T₁, trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
            trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) :=
        fun hm ↦ (hendLast_raw hm).imp_right fun h t ht ↦ h t (by dsimp only [T₁] at ht; omega)
      let S := numSections (trajectory G π rule a x₀ T₁ ∘ v)
      have hS_each : ∀ s : Fin S, ∃ Ts, ∃ (hTs : T₁ ≤ Ts), ∀ t, ∀ (ht : Ts ≤ t),
          leftBorder (trajectory G π rule a x₀ t ∘ v)
              (s.cast (hconst t (le_trans hTs ht)).symm) =
            leftBorder (trajectory G π rule a x₀ Ts ∘ v)
              (s.cast (hconst Ts hTs).symm) := by
        intro s
        let Ls : ℕ → ℕ := fun k ↦
          (leftBorder (trajectory G π rule a x₀ (T₁ + k) ∘ v)
            (s.cast (hconst (T₁ + k) (by omega)).symm)).val
        have hLs_eq_at : ∀ r (hr : T₁ ≤ r) (k : ℕ), r = T₁ + k →
            (leftBorder (trajectory G π rule a x₀ r ∘ v) (s.cast (hconst r hr).symm)).val =
              Ls k := by
          rintro r hr k rfl
          rfl
        have hstep_Ls : ∀ k, Ls (k + 1) = Ls k ∨ Ls (k + 1) + 1 = Ls k ∨ Ls (k + 1) = Ls k + 1 := by
          intro k
          have hst := (trajectory_step_leftBorder G rule hπ hm2 hv a x₀
            (hend0_T₁ (by omega)) (hendLast_T₁ (by omega)) hconst (t := T₁ + k) (by omega)
            (s.cast (hconst (T₁ + k) (by omega)).symm)).2
          have hc : (s.cast (hconst (T₁ + k) (by omega)).symm).cast
              ((hconst (T₁ + k + 1) (by omega)).trans
                (hconst (T₁ + k) (by omega)).symm).symm =
              s.cast (hconst (T₁ + k + 1) (by omega)).symm := by ext; rfl
          rcases hst with heq | ⟨p, _, hp2, _, hL, hL', _, _, _⟩ |
            ⟨p, _, hp2, _, hL, hL', _, _, _⟩
          · left
            rw [← hLs_eq_at (T₁ + k + 1) (by omega) (k + 1) (by omega),
              ← hLs_eq_at (T₁ + k) (by omega) k rfl, ← hc]
            exact congrArg Fin.val heq
          · right; left
            rw [← hLs_eq_at (T₁ + k + 1) (by omega) (k + 1) (by omega),
              ← hLs_eq_at (T₁ + k) (by omega) k rfl, ← hc, hL, hL']
          · right; right
            rw [← hLs_eq_at (T₁ + k + 1) (by omega) (k + 1) (by omega),
              ← hLs_eq_at (T₁ + k) (by omega) k rfl, ← hc, hL, hL']
        by_cases hex_left : ∃ k₁, Ls (k₁ + 1) + 1 = Ls k₁
        · obtain ⟨k₁, hk₁_move⟩ := hex_left
          have hk₁_move' :
              (leftBorder (trajectory G π rule a x₀ (T₁ + k₁ + 1) ∘ v)
                (s.cast (hconst (T₁ + k₁ + 1) (by omega)).symm)).val + 1 =
              (leftBorder (trajectory G π rule a x₀ (T₁ + k₁) ∘ v)
                (s.cast (hconst (T₁ + k₁) (by omega)).symm)).val := by
            rw [hLs_eq_at (T₁ + k₁ + 1) (by omega) (k₁ + 1) (by omega),
              hLs_eq_at (T₁ + k₁) (by omega) k₁ rfl]
            exact hk₁_move
          have hanti_after : ∀ d, Ls (k₁ + (d + 1)) ≤ Ls (k₁ + d) := by
            intro d
            have hle := lem_leftBordersOnlyMoveLeft_admits G rule hπ hv hdeg a x₀
              hend0_T₁ hendLast_T₁ hconst s (t₁ := T₁ + k₁) (by omega) hk₁_move'
              (t := T₁ + k₁ + d) (by omega)
            rw [← hLs_eq_at (T₁ + k₁ + d + 1) (by omega) (k₁ + (d + 1)) (by omega),
              ← hLs_eq_at (T₁ + k₁ + d) (by omega) (k₁ + d) (by omega)]
            exact hle
          obtain ⟨k₂, hk₂⟩ := eventually_const_of_step_antitone (Ls k₁) (fun d ↦ Ls (k₁ + d))
            le_rfl hanti_after
          refine ⟨T₁ + k₁ + k₂, by omega, fun t ht ↦ ?_⟩
          ext
          have ht_ge : T₁ ≤ t := le_trans (by omega) ht
          have hTs_ge : T₁ ≤ T₁ + k₁ + k₂ := by omega
          rw [hLs_eq_at t ht_ge (k₁ + (t - (T₁ + k₁))) (by dsimp only [T₁] at ht ⊢; omega),
            hLs_eq_at (T₁ + k₁ + k₂) hTs_ge (k₁ + k₂) (by omega)]
          exact hk₂ (t - (T₁ + k₁)) (by omega)
        · push Not at hex_left
          have hmono : ∀ k, Ls k ≤ Ls (k + 1) := by
            intro k
            rcases hstep_Ls k with heq | hdec | hinc
            · omega
            · exact absurd hdec (hex_left k)
            · omega
          have hbdd : ∀ k, Ls k ≤ m := fun k ↦
            le_of_lt (leftBorder (trajectory G π rule a x₀ (T₁ + k) ∘ v) _).isLt
          obtain ⟨k₂, hk₂⟩ := eventually_const_of_step_monotone_bdd Ls hbdd hmono
          refine ⟨T₁ + k₂, by omega, fun t ht ↦ ?_⟩
          ext
          have ht_ge : T₁ ≤ t := le_trans (by omega) ht
          have hTs_ge : T₁ ≤ T₁ + k₂ := by omega
          rw [hLs_eq_at t ht_ge (t - T₁) (by dsimp only [T₁] at ht ⊢; omega),
            hLs_eq_at (T₁ + k₂) hTs_ge k₂ (by omega)]
          exact hk₂ (t - T₁) (by omega)
      choose fTs hfTs_ge hfTs_eq using hS_each
      let T₂ := T₁ + Finset.univ.sup fTs
      have hT₂_ge : T₁ ≤ T₂ := by omega
      refine ⟨T₂, le_trans hT₁_ge hT₂_ge, fun t ht ↦ ?_⟩
      have hnum_eq : numSections (trajectory G π rule a x₀ t ∘ v) =
          numSections (trajectory G π rule a x₀ T₂ ∘ v) :=
        (hconst t (le_trans hT₂_ge ht)).trans (hconst T₂ hT₂_ge).symm
      refine eq_of_numSections_eq_of_leftBorder_eq hnum_eq (fun s ↦ ?_) (fun s ↦ ?_)
      · let s₀ : Fin S := s.cast (hconst t (le_trans hT₂_ge ht))
        have hfs_le : fTs s₀ ≤ T₂ := by
          have := Finset.le_sup (f := fTs) (Finset.mem_univ s₀)
          dsimp only [T₂]
          omega
        have h1 := hfTs_eq s₀ t (le_trans hfs_le ht)
        have h2 := hfTs_eq s₀ T₂ hfs_le
        have h1' : leftBorder (trajectory G π rule a x₀ t ∘ v) s =
            leftBorder (trajectory G π rule a x₀ (fTs s₀) ∘ v)
              (Fin.cast (hconst (fTs s₀) (hfTs_ge s₀)).symm s₀) := by
          convert h1 using 2
          ext
          rfl
        have h2' : leftBorder (trajectory G π rule a x₀ T₂ ∘ v) (Fin.cast hnum_eq s) =
            leftBorder (trajectory G π rule a x₀ (fTs s₀) ∘ v)
              (Fin.cast (hconst (fTs s₀) (hfTs_ge s₀)).symm s₀) := by
          convert h2 using 2
          ext
          rfl
        exact h1'.trans h2'.symm
      · let s₀ : Fin S := s.cast (hconst t (le_trans hT₂_ge ht))
        have h1 := strategy_leftBorder_eq_of_numSections_const G rule hπ hm2 hv a x₀
          (hend0_T₁ (by omega)) (hendLast_T₁ (by omega)) hconst (le_trans hT₂_ge ht) s₀
        have h2 := strategy_leftBorder_eq_of_numSections_const G rule hπ hm2 hv a x₀
          (hend0_T₁ (by omega)) (hendLast_T₁ (by omega)) hconst hT₂_ge s₀
        have h1' :
            (trajectory G π rule a x₀ t ∘ v) (leftBorder (trajectory G π rule a x₀ t ∘ v) s) =
            (trajectory G π rule a x₀ T₁ ∘ v)
              (leftBorder (trajectory G π rule a x₀ T₁ ∘ v) s₀) := by
          convert h1 using 3
          ext
          rfl
        have h2' : (trajectory G π rule a x₀ T₂ ∘ v)
            (leftBorder (trajectory G π rule a x₀ T₂ ∘ v) (Fin.cast hnum_eq s)) =
            (trajectory G π rule a x₀ T₁ ∘ v)
              (leftBorder (trajectory G π rule a x₀ T₁ ∘ v) s₀) := by
          convert h2 using 3
          ext
          rfl
        exact h1'.trans h2'.symm

/-- Proposition `prop_equlibrationOfPathStructuredPopulations` (`main.tex:398-400`): a linear graph
`SimpleGraph.pathGraph n` equilibrates under the coordinating best-response and imitation
dynamics with an arbitrary persistent activation sequence. -/
theorem prop_equlibrationOfPathStructuredPopulations (n : ℕ)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) :
    Equilibrates (SimpleGraph.pathGraph n) π rule := by
  rw [equilibrates_def]
  intro x₀ a ha
  rw [exists_isEquilibrium_iff_eventually_const (SimpleGraph.pathGraph n) π rule ha x₀]
  obtain ⟨T, _, hT⟩ := admitsLinearGraph_eventually_const (SimpleGraph.pathGraph n) rule hπ
    (admitsLinearGraph_pathGraph n) pathGraph_ncard_le_two a x₀ (T₀ := 0)
    (fun hn ↦ Or.inl (by
      split_ifs with hn1
      · subst hn1
        classical
        rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, Finset.card_eq_zero]
        ext j
        fin_cases j
        simp
      · exact pathGraph_ncard_zero_le_one hn))
    (fun hn ↦ Or.inl (by
      split_ifs with hn1
      · subst hn1
        classical
        rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, Finset.card_eq_zero]
        ext j
        fin_cases j
        simp
      · exact pathGraph_ncard_last_le_one hn))
  refine ⟨T, fun t ht ↦ ?_⟩
  simpa using hT t ht

end Papers.arxiv_2306_03243
