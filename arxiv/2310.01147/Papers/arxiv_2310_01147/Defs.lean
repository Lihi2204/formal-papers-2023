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

public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Symbol Visibility through Displacement

This module formalizes the geometric definitions from Section 2 (`sec:prelims`,
`main.tex:136-205`) and Section 4 (`sec:slabcase`, `main.tex:377, 408-410`) of
Gärtner, Kalani, Reddy, Meulemans, Speckmann, and Stojaković,
*"Optimizing Symbol Visibility through Displacement"* (`arXiv:2310.01147`).

## Main definitions

- `StripInstance`: a strip `[0, w] × [0, h]` (`1 < w ≤ 2`, `1 < h`) together with strictly
  increasing centroid `y`-coordinates in `[1/2, h - 1/2]`.
- `Layout`: horizontal centroid placements `x i ∈ [1/2, w - 1/2]` and a total stacking order
  `rank : Equiv.Perm (Fin n)` (`i ≺ j ↔ rank i < rank j`).
- `unitSquare`, `Layout.visibleLeftSet`, `Layout.visibleRightSet`, `Layout.visibleBottomSet`,
  `Layout.visibleTopSet`: closed unit squares and the visible subsets of their four boundary sides.
- `Layout.visiblePerimeter`, `Layout.squareGap`, `Layout.gap`, `StripInstance.supGap`: 1D
  Lebesgue visible perimeter, per-square and layout gaps, and the supremum gap over all layouts.
- `Layout.boundingBox`, `Layout.containedInBoundingBox`, `Layout.IsStaircase`,
  `Layout.IsProperStaircase`, `Layout.IsGeneralizedStaircase`, `Layout.IsReasonable`,
  `Layout.IsEpsReasonable`: structural predicates from Section 2.
- `Corner`, `Layout.cornerCovered`, `Layout.IsBadSquare`, `Layout.IsStandardBadSquare`,
  `StripInstance.IsUniformSpacing`: definitions from Section 4.
-/

public section

namespace Papers.arxiv_2310_01147

/-- An input instance `(w, h, y)` consisting of a categorical strip `[0, w] × [0, h]` with
width `1 < w ≤ 2`, height `h > 1`, and `n` strictly increasing centroid `y`-coordinates
`1/2 ≤ y 0 < y 1 < ⋯ < y (n - 1) ≤ h - 1/2`. -/
@[ext]
structure StripInstance (n : ℕ) where
  /-- Strip width `w`, satisfying `1 < w ≤ 2`. -/
  w : ℝ
  /-- Strip height `h`, satisfying `1 < h`. -/
  h : ℝ
  /-- Strictly increasing centroid `y`-coordinates of the `n` unit squares. -/
  y : Fin n → ℝ
  /-- The strip has width strictly greater than `1`. -/
  hw_gt : 1 < w
  /-- The strip has width at most `2` (all squares are stabbed by a vertical line). -/
  hw_le : w ≤ 2
  /-- The strip has height strictly greater than `1`. -/
  hh_gt : 1 < h
  /-- The `y`-coordinates are strictly increasing. -/
  hy_strictMono : StrictMono y
  /-- Every square fits above the bottom edge `y = 0` of the strip. -/
  hy_lo : ∀ i, (1 : ℝ) / 2 ≤ y i
  /-- Every square fits below the top edge `y = h` of the strip. -/
  hy_hi : ∀ i, y i ≤ h - 1 / 2

/-- A layout `(x, ≺)` for a `StripInstance n`, assigning each square a horizontal centroid
`x i ∈ [1/2, w - 1/2]` and a stacking rank `rank : Equiv.Perm (Fin n)` where square `i` is
behind square `j` iff `rank i < rank j`. -/
@[ext]
structure Layout {n : ℕ} (inst : StripInstance n) where
  /-- Horizontal centroid `x`-coordinates of the `n` unit squares. -/
  x : Fin n → ℝ
  /-- Bijection giving the total stacking order (`i ≺ j ↔ rank i < rank j`). -/
  rank : Equiv.Perm (Fin n)
  /-- Every square fits to the right of the left edge `x = 0` of the strip. -/
  hx_lo : ∀ i, (1 : ℝ) / 2 ≤ x i
  /-- Every square fits to the left of the right edge `x = w` of the strip. -/
  hx_hi : ∀ i, x i ≤ inst.w - 1 / 2

/-- The closed axis-aligned unit square centered at `(cx, cy)`. -/
def unitSquare (cx cy : ℝ) : Set (ℝ × ℝ) :=
  { p | cx - 1 / 2 ≤ p.1 ∧ p.1 ≤ cx + 1 / 2 ∧ cy - 1 / 2 ≤ p.2 ∧ p.2 ≤ cy + 1 / 2 }

/-- The four corners of an axis-aligned unit square. -/
inductive Corner : Type where
  /-- Lower-left corner `(x - 1/2, y - 1/2)`. -/
  | bottomLeft
  /-- Lower-right corner `(x + 1/2, y - 1/2)`. -/
  | bottomRight
  /-- Upper-left corner `(x - 1/2, y + 1/2)`. -/
  | topLeft
  /-- Upper-right corner `(x + 1/2, y + 1/2)`. -/
  | topRight
  deriving DecidableEq

namespace Layout

variable {n : ℕ} {inst : StripInstance n}

/-- Square `i` is behind square `j` (`i ≺ j`) in the stacking order. -/
def behind (L : Layout inst) (i j : Fin n) : Prop :=
  L.rank i < L.rank j

/-- The closed unit square `s_i` placed by layout `L`. -/
def square (L : Layout inst) (i : Fin n) : Set (ℝ × ℝ) :=
  unitSquare (L.x i) (inst.y i)

/-- The bottom (first) square in the stacking order. -/
def bottom (L : Layout inst) (hn : 0 < n) : Fin n :=
  L.rank.symm ⟨0, hn⟩

/-- The top (last) square in the stacking order. -/
def top (L : Layout inst) (hn : 0 < n) : Fin n :=
  L.rank.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- The `y`-coordinates along the left side `{x i - 1/2} × [y i - 1/2, y i + 1/2]` of `s_i`
that are not contained in any square in front of `s_i`. -/
def visibleLeftSet (L : Layout inst) (i : Fin n) : Set ℝ :=
  { t | inst.y i - 1 / 2 ≤ t ∧ t ≤ inst.y i + 1 / 2 ∧
    ∀ j, L.behind i j → (L.x i - 1 / 2, t) ∉ L.square j }

/-- The `y`-coordinates along the right side `{x i + 1/2} × [y i - 1/2, y i + 1/2]` of `s_i`
that are not contained in any square in front of `s_i`. -/
def visibleRightSet (L : Layout inst) (i : Fin n) : Set ℝ :=
  { t | inst.y i - 1 / 2 ≤ t ∧ t ≤ inst.y i + 1 / 2 ∧
    ∀ j, L.behind i j → (L.x i + 1 / 2, t) ∉ L.square j }

/-- The `x`-coordinates along the lower side `[x i - 1/2, x i + 1/2] × {y i - 1/2}` of `s_i`
that are not contained in any square in front of `s_i`. -/
def visibleBottomSet (L : Layout inst) (i : Fin n) : Set ℝ :=
  { t | L.x i - 1 / 2 ≤ t ∧ t ≤ L.x i + 1 / 2 ∧
    ∀ j, L.behind i j → (t, inst.y i - 1 / 2) ∉ L.square j }

/-- The `x`-coordinates along the upper side `[x i - 1/2, x i + 1/2] × {y i + 1/2}` of `s_i`
that are not contained in any square in front of `s_i`. -/
def visibleTopSet (L : Layout inst) (i : Fin n) : Set ℝ :=
  { t | L.x i - 1 / 2 ≤ t ∧ t ≤ L.x i + 1 / 2 ∧
    ∀ j, L.behind i j → (t, inst.y i + 1 / 2) ∉ L.square j }

/-- Visible length of the left side of square `s_i`, measured by 1D Lebesgue measure. -/
noncomputable def visibleLeftLen (L : Layout inst) (i : Fin n) : ℝ :=
  MeasureTheory.volume.real (L.visibleLeftSet i)

/-- Visible length of the right side of square `s_i`, measured by 1D Lebesgue measure. -/
noncomputable def visibleRightLen (L : Layout inst) (i : Fin n) : ℝ :=
  MeasureTheory.volume.real (L.visibleRightSet i)

/-- Visible length of the lower side of square `s_i`, measured by 1D Lebesgue measure. -/
noncomputable def visibleBottomLen (L : Layout inst) (i : Fin n) : ℝ :=
  MeasureTheory.volume.real (L.visibleBottomSet i)

/-- Visible length of the upper side of square `s_i`, measured by 1D Lebesgue measure. -/
noncomputable def visibleTopLen (L : Layout inst) (i : Fin n) : ℝ :=
  MeasureTheory.volume.real (L.visibleTopSet i)

/-- The visible perimeter of square `s_i`, defined as the sum of the visible lengths of its
four sides. -/
noncomputable def visiblePerimeter (L : Layout inst) (i : Fin n) : ℝ :=
  L.visibleLeftLen i + L.visibleRightLen i + L.visibleBottomLen i + L.visibleTopLen i

/-- The gap of square `s_i`: its visible perimeter minus `2`. -/
noncomputable def squareGap (L : Layout inst) (i : Fin n) : ℝ :=
  L.visiblePerimeter i - 2

/-- The gap of layout `L`: the minimum of the gaps of all squares. -/
noncomputable def gap (L : Layout inst) (hn : 0 < n) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L.squareGap

/-- A layout is *reasonable* if its gap is strictly positive (`main.tex:189-191`). -/
def IsReasonable (L : Layout inst) (hn : 0 < n) : Prop :=
  0 < L.gap hn

/-- A layout is `ε`-*reasonable* if `ε > 0` and its gap is strictly larger than `ε`
(`main.tex:189-191`). -/
def IsEpsReasonable (L : Layout inst) (hn : 0 < n) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < L.gap hn

/-- The inclusion-minimal axis-aligned bounding box of a nonempty collection `S` of squares
(`main.tex:170`). -/
def boundingBox (L : Layout inst) (S : Finset (Fin n)) (hS : S.Nonempty) : Set (ℝ × ℝ) :=
  { p | S.inf' hS L.x - 1 / 2 ≤ p.1 ∧ p.1 ≤ S.sup' hS L.x + 1 / 2 ∧
    S.inf' hS inst.y - 1 / 2 ≤ p.2 ∧ p.2 ≤ S.sup' hS inst.y + 1 / 2 }

/-- Square `s_i` is contained in the bounding box of `S`. -/
def containedInBoundingBox (L : Layout inst) (i : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) : Prop :=
  L.square i ⊆ L.boundingBox S hS

/-- A layout is a *staircase* if both `x` and the stacking order `rank` are monotone
(`main.tex:172-176`). -/
def IsStaircase (L : Layout inst) : Prop :=
  (Monotone L.x ∨ Antitone L.x) ∧ (Monotone L.rank ∨ Antitone L.rank)

/-- A staircase is *proper* if all `x`-coordinates are strictly monotone (`main.tex:270`). -/
def IsProperStaircase (L : Layout inst) : Prop :=
  (StrictMono L.x ∨ StrictAnti L.x) ∧ (Monotone L.rank ∨ Antitone L.rank)

/-- A proper staircase facing up and right (`x` strictly increasing, `rank = id`). -/
def IsProperStaircaseUpRight (L : Layout inst) : Prop :=
  StrictMono L.x ∧ ∀ i, L.rank i = i

/-- The nonempty finset consisting of square `i` and all squares in front of `i`. -/
def inFrontOrEq (L : Layout inst) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ L.rank i ≤ L.rank j

/-- `i` belongs to `L.inFrontOrEq i`. -/
theorem mem_inFrontOrEq_self (L : Layout inst) (i : Fin n) : i ∈ L.inFrontOrEq i := by
  simp [inFrontOrEq]

/-- `L.inFrontOrEq i` is always nonempty. -/
theorem inFrontOrEq_nonempty (L : Layout inst) (i : Fin n) : (L.inFrontOrEq i).Nonempty :=
  ⟨i, L.mem_inFrontOrEq_self i⟩

/-- A layout is a *generalized staircase* if every square `s_i` lies in one of the four corners
of the bounding box of `s_i` and all squares in front of it (`main.tex:180`). -/
def IsGeneralizedStaircase (L : Layout inst) : Prop :=
  ∀ i : Fin n,
    let S := L.inFrontOrEq i
    let hS := L.inFrontOrEq_nonempty i
    (L.x i = S.inf' hS L.x ∨ L.x i = S.sup' hS L.x) ∧
      (inst.y i = S.inf' hS inst.y ∨ inst.y i = S.sup' hS inst.y)

/-- Coordinates of the specified corner of square `s_i`. -/
noncomputable def cornerPoint (L : Layout inst) (i : Fin n) : Corner → ℝ × ℝ
  | .bottomLeft  => (L.x i - 1 / 2, inst.y i - 1 / 2)
  | .bottomRight => (L.x i + 1 / 2, inst.y i - 1 / 2)
  | .topLeft     => (L.x i - 1 / 2, inst.y i + 1 / 2)
  | .topRight    => (L.x i + 1 / 2, inst.y i + 1 / 2)

/-- Corner `c` of square `s_i` is covered by some square in front of `s_i`. -/
def cornerCovered (L : Layout inst) (i : Fin n) (c : Corner) : Prop :=
  ∃ j, L.behind i j ∧ L.cornerPoint i c ∈ L.square j

/-- Square `s_i` is a *bad square* if at least two of its four corners are covered
(`main.tex:408-410`). -/
def IsBadSquare (L : Layout inst) (i : Fin n) : Prop :=
  ∃ c₁ c₂ : Corner, c₁ ≠ c₂ ∧ L.cornerCovered i c₁ ∧ L.cornerCovered i c₂

/-- The entire left side of square `s_i` is covered by squares in front of `s_i`. -/
def leftSideCovered (L : Layout inst) (i : Fin n) : Prop :=
  L.visibleLeftSet i = ∅

/-- The entire right side of square `s_i` is covered by squares in front of `s_i`. -/
def rightSideCovered (L : Layout inst) (i : Fin n) : Prop :=
  L.visibleRightSet i = ∅

/-- Square `s_i` is a *standard bad square* if it is a bad square with one vertical side
completely covered (`main.tex:408-410`). -/
def IsStandardBadSquare (L : Layout inst) (i : Fin n) : Prop :=
  L.IsBadSquare i ∧ (L.leftSideCovered i ∨ L.rightSideCovered i)

/-- Every proper up-right staircase is a proper staircase. -/
theorem IsProperStaircaseUpRight.isProperStaircase {L : Layout inst}
    (h : L.IsProperStaircaseUpRight) : L.IsProperStaircase :=
  ⟨Or.inl h.1, Or.inl fun _ _ hab ↦ by simpa [h.2] using hab⟩

/-- Every proper staircase is a staircase. -/
theorem IsProperStaircase.isStaircase {L : Layout inst} (h : L.IsProperStaircase) :
    L.IsStaircase :=
  ⟨h.1.imp StrictMono.monotone StrictAnti.antitone, h.2⟩

/-- Membership characterization for `unitSquare`. -/
theorem mem_unitSquare_iff {cx cy : ℝ} {p : ℝ × ℝ} :
    p ∈ unitSquare cx cy ↔
      cx - 1 / 2 ≤ p.1 ∧ p.1 ≤ cx + 1 / 2 ∧ cy - 1 / 2 ≤ p.2 ∧ p.2 ≤ cy + 1 / 2 :=
  Iff.rfl

/-- Characterization of `Layout.behind`. -/
theorem behind_iff (L : Layout inst) {i j : Fin n} : L.behind i j ↔ L.rank i < L.rank j :=
  Iff.rfl

/-- Membership characterization for `L.square i`. -/
theorem mem_square_iff (L : Layout inst) {i : Fin n} {p : ℝ × ℝ} :
    p ∈ L.square i ↔
      L.x i - 1 / 2 ≤ p.1 ∧ p.1 ≤ L.x i + 1 / 2 ∧
      inst.y i - 1 / 2 ≤ p.2 ∧ p.2 ≤ inst.y i + 1 / 2 :=
  Iff.rfl

/-- Rank of `L.bottom hn` is `0`. -/
theorem rank_bottom (L : Layout inst) (hn : 0 < n) : L.rank (L.bottom hn) = ⟨0, hn⟩ :=
  L.rank.apply_symm_apply _

/-- Rank of `L.top hn` is `n - 1`. -/
theorem rank_top (L : Layout inst) (hn : 0 < n) :
    L.rank (L.top hn) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  L.rank.apply_symm_apply _

/-- Characterization of `L.bottom hn`. -/
theorem eq_bottom_iff (L : Layout inst) (hn : 0 < n) {i : Fin n} :
    i = L.bottom hn ↔ L.rank i = ⟨0, hn⟩ := by
  constructor
  · rintro rfl; exact L.rank_bottom hn
  · intro h; exact L.rank.injective (h.trans (L.rank_bottom hn).symm)

/-- Characterization of `L.top hn`. -/
theorem eq_top_iff (L : Layout inst) (hn : 0 < n) {i : Fin n} :
    i = L.top hn ↔ L.rank i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  constructor
  · rintro rfl; exact L.rank_top hn
  · intro h; exact L.rank.injective (h.trans (L.rank_top hn).symm)

/-- Membership in `visibleLeftSet`. -/
theorem mem_visibleLeftSet_iff (L : Layout inst) {i : Fin n} {t : ℝ} :
    t ∈ L.visibleLeftSet i ↔
      inst.y i - 1 / 2 ≤ t ∧ t ≤ inst.y i + 1 / 2 ∧
      ∀ j, L.behind i j → (L.x i - 1 / 2, t) ∉ L.square j :=
  Iff.rfl

/-- Membership in `visibleRightSet`. -/
theorem mem_visibleRightSet_iff (L : Layout inst) {i : Fin n} {t : ℝ} :
    t ∈ L.visibleRightSet i ↔
      inst.y i - 1 / 2 ≤ t ∧ t ≤ inst.y i + 1 / 2 ∧
      ∀ j, L.behind i j → (L.x i + 1 / 2, t) ∉ L.square j :=
  Iff.rfl

/-- Membership in `visibleBottomSet`. -/
theorem mem_visibleBottomSet_iff (L : Layout inst) {i : Fin n} {t : ℝ} :
    t ∈ L.visibleBottomSet i ↔
      L.x i - 1 / 2 ≤ t ∧ t ≤ L.x i + 1 / 2 ∧
      ∀ j, L.behind i j → (t, inst.y i - 1 / 2) ∉ L.square j :=
  Iff.rfl

/-- Membership in `visibleTopSet`. -/
theorem mem_visibleTopSet_iff (L : Layout inst) {i : Fin n} {t : ℝ} :
    t ∈ L.visibleTopSet i ↔
      L.x i - 1 / 2 ≤ t ∧ t ≤ L.x i + 1 / 2 ∧
      ∀ j, L.behind i j → (t, inst.y i + 1 / 2) ∉ L.square j :=
  Iff.rfl

/-- `visibleLeftLen` equals the real Lebesgue measure of `visibleLeftSet`. -/
theorem visibleLeftLen_eq_volume (L : Layout inst) (i : Fin n) :
    L.visibleLeftLen i = MeasureTheory.volume.real (L.visibleLeftSet i) := by
  rfl

/-- `visibleRightLen` equals the real Lebesgue measure of `visibleRightSet`. -/
theorem visibleRightLen_eq_volume (L : Layout inst) (i : Fin n) :
    L.visibleRightLen i = MeasureTheory.volume.real (L.visibleRightSet i) := by
  rfl

/-- `visibleBottomLen` equals the real Lebesgue measure of `visibleBottomSet`. -/
theorem visibleBottomLen_eq_volume (L : Layout inst) (i : Fin n) :
    L.visibleBottomLen i = MeasureTheory.volume.real (L.visibleBottomSet i) := by
  rfl

/-- `visibleTopLen` equals the real Lebesgue measure of `visibleTopSet`. -/
theorem visibleTopLen_eq_volume (L : Layout inst) (i : Fin n) :
    L.visibleTopLen i = MeasureTheory.volume.real (L.visibleTopSet i) := by
  rfl

/-- `visiblePerimeter` is the sum of the four visible side lengths. -/
theorem visiblePerimeter_eq_sum (L : Layout inst) (i : Fin n) :
    L.visiblePerimeter i =
      L.visibleLeftLen i + L.visibleRightLen i + L.visibleBottomLen i + L.visibleTopLen i := by
  rfl

/-- `squareGap` is `visiblePerimeter - 2`. -/
theorem squareGap_eq_sub (L : Layout inst) (i : Fin n) :
    L.squareGap i = L.visiblePerimeter i - 2 := by
  rfl

/-- The layout gap is at most the gap of any individual square. -/
theorem gap_le (L : Layout inst) (hn : 0 < n) (i : Fin n) : L.gap hn ≤ L.squareGap i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower bound characterization for `L.gap`. -/
theorem le_gap_iff (L : Layout inst) (hn : 0 < n) {c : ℝ} :
    c ≤ L.gap hn ↔ ∀ i, c ≤ L.squareGap i := by
  unfold gap
  simp [Finset.le_inf'_iff]

/-- Some square attains the layout gap. -/
theorem exists_squareGap_eq_gap (L : Layout inst) (hn : 0 < n) :
    ∃ i : Fin n, L.squareGap i = L.gap hn := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L.squareGap
  exact ⟨i, hi.symm⟩

/-- Characterization of `IsReasonable`. -/
theorem isReasonable_iff (L : Layout inst) (hn : 0 < n) : L.IsReasonable hn ↔ 0 < L.gap hn :=
  Iff.rfl

/-- Characterization of `IsEpsReasonable`. -/
theorem isEpsReasonable_iff (L : Layout inst) (hn : 0 < n) {ε : ℝ} :
    L.IsEpsReasonable hn ε ↔ 0 < ε ∧ ε < L.gap hn :=
  Iff.rfl

/-- Algebraic characterization of `containedInBoundingBox`. -/
theorem containedInBoundingBox_iff (L : Layout inst) (i : Fin n)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    L.containedInBoundingBox i S hS ↔
      S.inf' hS L.x ≤ L.x i ∧ L.x i ≤ S.sup' hS L.x ∧
      S.inf' hS inst.y ≤ inst.y i ∧ inst.y i ≤ S.sup' hS inst.y := by
  constructor
  · intro h
    have hbl := h (show (L.x i - 1 / 2, inst.y i - 1 / 2) ∈ L.square i by
      refine ⟨le_rfl, ?_, le_rfl, ?_⟩ <;> linarith)
    have htr := h (show (L.x i + 1 / 2, inst.y i + 1 / 2) ∈ L.square i by
      refine ⟨?_, le_rfl, ?_, le_rfl⟩ <;> linarith)
    exact ⟨by linarith [hbl.1], by linarith [htr.2.1],
      by linarith [hbl.2.2.1], by linarith [htr.2.2.2]⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩ p hp
    exact ⟨by linarith [hp.1], by linarith [hp.2.1],
      by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- Characterization of `IsProperStaircaseUpRight`. -/
theorem isProperStaircaseUpRight_iff (L : Layout inst) :
    L.IsProperStaircaseUpRight ↔ StrictMono L.x ∧ ∀ i, L.rank i = i :=
  Iff.rfl

/-- Membership in `inFrontOrEq`. -/
theorem mem_inFrontOrEq_iff (L : Layout inst) {i j : Fin n} :
    j ∈ L.inFrontOrEq i ↔ L.rank i ≤ L.rank j := by
  simp [inFrontOrEq]

/-- Corner coordinates for `bottomLeft`. -/
theorem cornerPoint_bottomLeft (L : Layout inst) (i : Fin n) :
    L.cornerPoint i .bottomLeft = (L.x i - 1 / 2, inst.y i - 1 / 2) := by rfl

/-- Corner coordinates for `bottomRight`. -/
theorem cornerPoint_bottomRight (L : Layout inst) (i : Fin n) :
    L.cornerPoint i .bottomRight = (L.x i + 1 / 2, inst.y i - 1 / 2) := by rfl

/-- Corner coordinates for `topLeft`. -/
theorem cornerPoint_topLeft (L : Layout inst) (i : Fin n) :
    L.cornerPoint i .topLeft = (L.x i - 1 / 2, inst.y i + 1 / 2) := by rfl

/-- Corner coordinates for `topRight`. -/
theorem cornerPoint_topRight (L : Layout inst) (i : Fin n) :
    L.cornerPoint i .topRight = (L.x i + 1 / 2, inst.y i + 1 / 2) := by rfl

/-- Characterization of `cornerCovered`. -/
theorem cornerCovered_iff (L : Layout inst) {i : Fin n} {c : Corner} :
    L.cornerCovered i c ↔ ∃ j, L.behind i j ∧ L.cornerPoint i c ∈ L.square j :=
  Iff.rfl

/-- Characterization of `IsBadSquare`. -/
theorem isBadSquare_iff (L : Layout inst) {i : Fin n} :
    L.IsBadSquare i ↔ ∃ c₁ c₂ : Corner, c₁ ≠ c₂ ∧ L.cornerCovered i c₁ ∧ L.cornerCovered i c₂ :=
  Iff.rfl

/-- Characterization of `leftSideCovered`. -/
theorem leftSideCovered_iff (L : Layout inst) {i : Fin n} :
    L.leftSideCovered i ↔ L.visibleLeftSet i = ∅ :=
  Iff.rfl

/-- Characterization of `rightSideCovered`. -/
theorem rightSideCovered_iff (L : Layout inst) {i : Fin n} :
    L.rightSideCovered i ↔ L.visibleRightSet i = ∅ :=
  Iff.rfl

/-- Characterization of `IsStandardBadSquare`. -/
theorem isStandardBadSquare_iff (L : Layout inst) {i : Fin n} :
    L.IsStandardBadSquare i ↔ L.IsBadSquare i ∧ (L.leftSideCovered i ∨ L.rightSideCovered i) :=
  Iff.rfl

end Layout

/-- The supremum gap `γ⋆` over all layouts of `inst` (`main.tex:161`). -/
noncomputable def StripInstance.supGap {n : ℕ} (inst : StripInstance n) (hn : 0 < n) : ℝ :=
  sSup (Set.range fun L : Layout inst ↦ L.gap hn)

/-- Characterization of `StripInstance.supGap`. -/
theorem StripInstance.supGap_eq {n : ℕ} (inst : StripInstance n) (hn : 0 < n) :
    inst.supGap hn = sSup (Set.range fun L : Layout inst ↦ L.gap hn) := by
  rfl

/-- An instance has *uniform spacing* with step `1 / k` (`main.tex:377`) if `k > 0` and
`y (i + 1) - y i = 1 / k` for every `0 ≤ i < n - 1`. -/
def StripInstance.IsUniformSpacing {n : ℕ} (inst : StripInstance n) (k : ℝ) : Prop :=
  0 < k ∧ ∀ (i : Fin n) (hi : i.1 + 1 < n), inst.y ⟨i.1 + 1, hi⟩ - inst.y i = 1 / k

/-- Characterization of `StripInstance.IsUniformSpacing`. -/
theorem StripInstance.isUniformSpacing_iff {n : ℕ} (inst : StripInstance n) {k : ℝ} :
    inst.IsUniformSpacing k ↔
      0 < k ∧ ∀ (i : Fin n) (hi : i.1 + 1 < n), inst.y ⟨i.1 + 1, hi⟩ - inst.y i = 1 / k :=
  Iff.rfl

end Papers.arxiv_2310_01147
