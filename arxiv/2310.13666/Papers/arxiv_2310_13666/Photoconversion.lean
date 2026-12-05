module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One-Dimensional Microtubule Population and Photoconversion Turnover Observable

This module formalizes the one-dimensional microtubule segment representation and the
photoconversion fluorescence turnover observable from Sections 2 and 2.1 of Anna C Nelson,
Melissa M Rolls, Maria-Veronica Ciocanel, and Scott A McKinley,
*"Minimal Mechanisms of Microtubule Length Regulation in Living Cells"* (`arXiv:2310.13666v3`).

## Main declarations

- `Papers.arxiv_2310_13666.MicrotubuleSegment`,
  `Papers.arxiv_2310_13666.MicrotubuleSegment.length`,
  `Papers.arxiv_2310_13666.MicrotubuleSegment.IsWellFormed`:
  one-dimensional microtubule segment `[x_-, x_+]` along a uniform-polarity neurite domain, its
  polymerized length `x_+ - x_-`, and well-formedness `x_- ≤ x_+`.
- `Papers.arxiv_2310_13666.MicrotubuleSegment.windowOverlap`,
  `Papers.arxiv_2310_13666.MicrotubuleSegment.volume_inter_Icc_eq_ofReal_windowOverlap`,
  `Papers.arxiv_2310_13666.MicrotubuleSegment.toReal_volume_inter_Icc_eq_windowOverlap`,
  `Papers.arxiv_2310_13666.MicrotubuleSegment.IsSurvivingTagged`:
  overlap length between `[x_-, x_+]` and a spatial observation window `[a, a + w]`, exact
  identity with Lebesgue measure on `ℝ`, and surviving tagged subsegment nesting across times.
- `Papers.arxiv_2310_13666.photoconversionContent`,
  `Papers.arxiv_2310_13666.exists_max_photoconversionContent`,
  `Papers.arxiv_2310_13666.relativeFluorescence`,
  `Papers.arxiv_2310_13666.relativeFluorescence_self`,
  `Papers.arxiv_2310_13666.relativeFluorescence_mem_Icc`,
  `Papers.arxiv_2310_13666.antitoneOn_relativeFluorescence`:
  population photoconversion content in `[a, a + w]`, existence of a content-maximizing window
  placement `aStar`, normalized relative fluorescence `1` at photoconversion time, unit-interval
  bounds `[0, 1]`, and monotone decay along surviving tagged segment trajectories.

## Source correspondence

- Section 2 (`\label{sec:stochastic}`, `arXiv:2310.13666v3`): `MicrotubuleSegment`,
  `MicrotubuleSegment.IsWellFormed`.
- Section 2.1 (`\label{sec:model_obs}`, Figure 4 `\label{fig:turnover}`, `arXiv:2310.13666v3`):
  `MicrotubuleSegment.windowOverlap`, `MicrotubuleSegment.IsSurvivingTagged`,
  `photoconversionContent`, `exists_max_photoconversionContent`, `relativeFluorescence`,
  `relativeFluorescence_self`, `antitoneOn_relativeFluorescence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_13666

open MeasureTheory Set
open scoped ENNReal

/-! ### One-dimensional microtubule population and photoconversion turnover observable -/

section Photoconversion

/-- Spatial extent `[xMinus, xPlus]` of a single microtubule along a one-dimensional neurite
domain of uniform polarity. -/
@[ext]
structure MicrotubuleSegment where
  /-- Coordinate `x_-` of the microtubule minus end. -/
  xMinus : ℝ
  /-- Coordinate `x_+` of the microtubule plus end. -/
  xPlus : ℝ

/-- Polymerized length `x_+ - x_-` of a one-dimensional microtubule segment. -/
def MicrotubuleSegment.length (s : MicrotubuleSegment) : ℝ := s.xPlus - s.xMinus

/-- Definitional unfolding of `MicrotubuleSegment.length`. -/
theorem MicrotubuleSegment.length_def (s : MicrotubuleSegment) : s.length = s.xPlus - s.xMinus := by
  rfl

/-- Constructor evaluation for `MicrotubuleSegment.length`. -/
@[simp, grind =]
theorem MicrotubuleSegment.length_mk (xMinus xPlus : ℝ) :
    (MicrotubuleSegment.mk xMinus xPlus).length = xPlus - xMinus := by
  rfl

/-- Well-formedness condition `x_- ≤ x_+` for a one-dimensional microtubule segment. -/
def MicrotubuleSegment.IsWellFormed (s : MicrotubuleSegment) : Prop := s.xMinus ≤ s.xPlus

/-- Definitional unfolding of `MicrotubuleSegment.IsWellFormed`. -/
theorem MicrotubuleSegment.isWellFormed_def (s : MicrotubuleSegment) :
    s.IsWellFormed = (s.xMinus ≤ s.xPlus) := by
  rfl

/-- Characterization of `MicrotubuleSegment.IsWellFormed`. -/
@[simp, grind =]
theorem MicrotubuleSegment.isWellFormed_iff {s : MicrotubuleSegment} :
    s.IsWellFormed ↔ s.xMinus ≤ s.xPlus := Iff.rfl

/-- A well-formed microtubule segment has nonnegative length. -/
theorem MicrotubuleSegment.IsWellFormed.length_nonneg {s : MicrotubuleSegment}
    (hs : s.IsWellFormed) : 0 ≤ s.length :=
  sub_nonneg.mpr hs

/-- A well-formed microtubule segment has nonnegative length. -/
theorem MicrotubuleSegment.length_nonneg {s : MicrotubuleSegment} (hs : s.IsWellFormed) :
    0 ≤ s.length :=
  hs.length_nonneg

/-- Overlap length between a microtubule segment `[x_-, x_+]` and a spatial observation window
`[a, a + w]` of left endpoint `a` and width `w`. -/
def MicrotubuleSegment.windowOverlap (s : MicrotubuleSegment) (a w : ℝ) : ℝ :=
  max 0 (min s.xPlus (a + w) - max s.xMinus a)

/-- Definitional unfolding of `MicrotubuleSegment.windowOverlap`. -/
theorem MicrotubuleSegment.windowOverlap_def (s : MicrotubuleSegment) (a w : ℝ) :
    s.windowOverlap a w = max 0 (min s.xPlus (a + w) - max s.xMinus a) := by
  rfl

/-- Window overlap is always nonnegative. -/
theorem MicrotubuleSegment.windowOverlap_nonneg (s : MicrotubuleSegment) (a w : ℝ) :
    0 ≤ s.windowOverlap a w :=
  le_max_left 0 _

/-- The Lebesgue measure on `ℝ` of the intersection `[x_-, x_+] ∩ [a, a + w]` equals
`ENNReal.ofReal (s.windowOverlap a w)`. -/
theorem MicrotubuleSegment.volume_inter_Icc_eq_ofReal_windowOverlap (s : MicrotubuleSegment)
    (a w : ℝ) :
    volume (Icc s.xMinus s.xPlus ∩ Icc a (a + w)) = ENNReal.ofReal (s.windowOverlap a w) := by
  rw [Icc_inter_Icc, Real.volume_Icc, MicrotubuleSegment.windowOverlap_def]
  rcases le_total 0 (min s.xPlus (a + w) - max s.xMinus a) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]

/-- The real-valued Lebesgue measure `(volume ([x_-, x_+] ∩ [a, a + w])).toReal` coincides with
`s.windowOverlap a w`. -/
theorem MicrotubuleSegment.toReal_volume_inter_Icc_eq_windowOverlap (s : MicrotubuleSegment)
    (a w : ℝ) :
    (volume (Icc s.xMinus s.xPlus ∩ Icc a (a + w))).toReal = s.windowOverlap a w := by
  rw [s.volume_inter_Icc_eq_ofReal_windowOverlap a w,
    ENNReal.toReal_ofReal (s.windowOverlap_nonneg a w)]

/-- The overlap of a well-formed microtubule segment with any window never exceeds the segment's
length. -/
theorem MicrotubuleSegment.windowOverlap_le_length {s : MicrotubuleSegment} (hs : s.IsWellFormed)
    (a w : ℝ) : s.windowOverlap a w ≤ s.length := by
  rw [MicrotubuleSegment.windowOverlap_def, MicrotubuleSegment.length_def]
  exact max_le (sub_nonneg.mpr hs) (sub_le_sub (min_le_left _ _) (le_max_left _ _))

/-- The overlap of a microtubule segment with a window of nonnegative width `w ≥ 0` never exceeds
`w`. -/
theorem MicrotubuleSegment.windowOverlap_le_width (s : MicrotubuleSegment) (a : ℝ) {w : ℝ}
    (hw : 0 ≤ w) : s.windowOverlap a w ≤ w := by
  rw [MicrotubuleSegment.windowOverlap_def]
  refine max_le hw ?_
  have hle : min s.xPlus (a + w) - max s.xMinus a ≤ (a + w) - a :=
    sub_le_sub (min_le_right _ _) (le_max_right _ _)
  linarith

/-- For fixed width `w`, the window overlap `a ↦ s.windowOverlap a w` depends continuously on the
window placement `a`. -/
theorem MicrotubuleSegment.continuous_windowOverlap_left (s : MicrotubuleSegment) (w : ℝ) :
    Continuous (fun a ↦ s.windowOverlap a w) := by
  simp only [MicrotubuleSegment.windowOverlap_def]
  exact continuous_const.max
    ((continuous_const.min (continuous_id.add continuous_const)).sub
      (continuous_const.max continuous_id))

/-- Subsegment shrinkage (`s.xMinus ≤ t.xMinus` and `t.xPlus ≤ s.xPlus`) can only decrease window
overlap. -/
theorem MicrotubuleSegment.windowOverlap_mono {t s : MicrotubuleSegment}
    (hMinus : s.xMinus ≤ t.xMinus) (hPlus : t.xPlus ≤ s.xPlus) (a w : ℝ) :
    t.windowOverlap a w ≤ s.windowOverlap a w := by
  simp only [MicrotubuleSegment.windowOverlap_def]
  exact max_le_max le_rfl
    (sub_le_sub (min_le_min_right (a + w) hPlus) (max_le_max_right a hMinus))

/-- A degenerate segment (`xPlus = xMinus`) has zero overlap with every window. -/
@[simp, grind =]
theorem MicrotubuleSegment.windowOverlap_eq_zero_of_xPlus_eq_xMinus {s : MicrotubuleSegment}
    (h : s.xPlus = s.xMinus) (a w : ℝ) : s.windowOverlap a w = 0 := by
  rw [MicrotubuleSegment.windowOverlap_def, h]
  have h1 : min s.xMinus (a + w) ≤ s.xMinus := min_le_left _ _
  have h2 : s.xMinus ≤ max s.xMinus a := le_max_left _ _
  exact max_eq_left (by linarith)

/-- Relation `t.IsSurvivingTagged s` stating that `t` represents the surviving tagged portion of an
earlier segment `s`: either `t` is a well-formed subsegment contained in `s`, or `t` has completely
depolymerized (`t.xPlus = t.xMinus`). -/
def MicrotubuleSegment.IsSurvivingTagged (t s : MicrotubuleSegment) : Prop :=
  (t.IsWellFormed ∧ s.xMinus ≤ t.xMinus ∧ t.xPlus ≤ s.xPlus) ∨ t.xPlus = t.xMinus

/-- Definitional unfolding of `MicrotubuleSegment.IsSurvivingTagged`. -/
theorem MicrotubuleSegment.isSurvivingTagged_def (t s : MicrotubuleSegment) :
    t.IsSurvivingTagged s =
      ((t.IsWellFormed ∧ s.xMinus ≤ t.xMinus ∧ t.xPlus ≤ s.xPlus) ∨ t.xPlus = t.xMinus) := by
  rfl

/-- Characterization of `MicrotubuleSegment.IsSurvivingTagged`. -/
@[simp, grind =]
theorem MicrotubuleSegment.isSurvivingTagged_iff {t s : MicrotubuleSegment} :
    t.IsSurvivingTagged s ↔
      (t.IsWellFormed ∧ s.xMinus ≤ t.xMinus ∧ t.xPlus ≤ s.xPlus) ∨ t.xPlus = t.xMinus := Iff.rfl

/-- Every well-formed segment is a surviving tagged subsegment of itself. -/
theorem MicrotubuleSegment.IsSurvivingTagged.refl {s : MicrotubuleSegment} (hs : s.IsWellFormed) :
    s.IsSurvivingTagged s :=
  Or.inl ⟨hs, le_rfl, le_rfl⟩

/-- Nesting of surviving tagged subsegments is transitive across successive observation times. -/
theorem MicrotubuleSegment.IsSurvivingTagged.trans {u t s : MicrotubuleSegment}
    (hut : u.IsSurvivingTagged t) (hts : t.IsSurvivingTagged s) :
    u.IsSurvivingTagged s := by
  rcases hut with ⟨hu_wf, htu_minus, hut_plus⟩ | hu_empty
  · rcases hts with ⟨_, hst_minus, hts_plus⟩ | ht_empty
    · exact Or.inl ⟨hu_wf, hst_minus.trans htu_minus, hut_plus.trans hts_plus⟩
    · exact Or.inr (le_antisymm (hut_plus.trans (ht_empty ▸ htu_minus)) hu_wf)
  · exact Or.inr hu_empty

/-- A surviving tagged subsegment has window overlap bounded above by that of its parent segment. -/
theorem MicrotubuleSegment.IsSurvivingTagged.windowOverlap_le {t s : MicrotubuleSegment}
    (h : t.IsSurvivingTagged s) (a w : ℝ) :
    t.windowOverlap a w ≤ s.windowOverlap a w := by
  rcases h with ⟨_, hMinus, hPlus⟩ | hEmpty
  · exact MicrotubuleSegment.windowOverlap_mono hMinus hPlus a w
  · rw [MicrotubuleSegment.windowOverlap_eq_zero_of_xPlus_eq_xMinus hEmpty]
    exact s.windowOverlap_nonneg a w

/-- Total polymerized tubulin content of an `N`-microtubule population `pop` inside the
photoconversion window `[a, a + w]`. -/
def photoconversionContent {N : ℕ} (pop : Fin N → MicrotubuleSegment) (a w : ℝ) : ℝ :=
  ∑ j, (pop j).windowOverlap a w

/-- Definitional unfolding of `photoconversionContent`. -/
theorem photoconversionContent_def {N : ℕ} (pop : Fin N → MicrotubuleSegment) (a w : ℝ) :
    photoconversionContent pop a w = ∑ j, (pop j).windowOverlap a w := by
  rfl

/-- Population photoconversion content is always nonnegative. -/
theorem photoconversionContent_nonneg {N : ℕ} (pop : Fin N → MicrotubuleSegment) (a w : ℝ) :
    0 ≤ photoconversionContent pop a w :=
  Finset.sum_nonneg fun j _ ↦ (pop j).windowOverlap_nonneg a w

/-- Population photoconversion content `a ↦ photoconversionContent pop a w` is continuous in the
window placement `a`. -/
theorem continuous_photoconversionContent {N : ℕ} (pop : Fin N → MicrotubuleSegment) (w : ℝ) :
    Continuous (fun a ↦ photoconversionContent pop a w) := by
  simp only [photoconversionContent_def]
  have hsum :
      ∀ s : Finset (Fin N), Continuous (fun a ↦ ∑ j ∈ s, (pop j).windowOverlap a w) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((pop j).continuous_windowOverlap_left w).add ih
  exact hsum Finset.univ

/-- For well-formed segments, the photoconversion content in any window is at most the total
polymerized microtubule mass `∑ j, (pop j).length`. -/
theorem photoconversionContent_le_sum_length {N : ℕ} {pop : Fin N → MicrotubuleSegment}
    (hpop : ∀ j, (pop j).IsWellFormed) (a w : ℝ) :
    photoconversionContent pop a w ≤ ∑ j, (pop j).length := by
  rw [photoconversionContent_def]
  exact Finset.sum_le_sum fun j _ ↦ (pop j).windowOverlap_le_length (hpop j) a w

/-- For nonnegative window width `w ≥ 0`, the photoconversion content of `N` microtubules is at
most `N * w`. -/
theorem photoconversionContent_le_mul_width {N : ℕ} (pop : Fin N → MicrotubuleSegment) (a : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    photoconversionContent pop a w ≤ N * w := by
  rw [photoconversionContent_def]
  calc
    ∑ j, (pop j).windowOverlap a w ≤ ∑ _j : Fin N, w :=
      Finset.sum_le_sum fun j _ ↦ (pop j).windowOverlap_le_width a hw
    _ = N * w := by simp

/-- Optimal photoconversion window placement: for any finite population of `N` microtubules and any
nonnegative window width `w ≥ 0`, there exists a window position `aStar` maximizing
`photoconversionContent pop · w` over all `ℝ`. -/
theorem exists_max_photoconversionContent {N : ℕ} (pop : Fin N → MicrotubuleSegment) {w : ℝ}
    (hw : 0 ≤ w) :
    ∃ aStar : ℝ,
      ∀ a : ℝ, photoconversionContent pop a w ≤ photoconversionContent pop aStar w := by
  cases N with
  | zero => exact ⟨0, fun a ↦ by simp [photoconversionContent_def]⟩
  | succ n =>
    let xMinAll : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ (pop j).xMinus
    let xMaxAll : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ (pop j).xPlus
    let A : ℝ := xMinAll - w
    let B : ℝ := max xMaxAll xMinAll
    have hAB : (Icc A B).Nonempty :=
      nonempty_Icc.mpr ((sub_le_self xMinAll hw).trans (le_max_right xMaxAll xMinAll))
    obtain ⟨aStar, _, haStar⟩ :=
      isCompact_Icc.exists_isMaxOn hAB (continuous_photoconversionContent pop w).continuousOn
    refine ⟨aStar, fun a ↦ ?_⟩
    by_cases haA : a < A
    · have hzero : photoconversionContent pop a w = 0 := by
        rw [photoconversionContent_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [MicrotubuleSegment.windowOverlap_def]
        have hj : xMinAll ≤ (pop j).xMinus := Finset.inf'_le _ (Finset.mem_univ j)
        have h1 : min (pop j).xPlus (a + w) ≤ a + w := min_le_right _ _
        have haw : a + w < xMinAll := by linarith [haA]
        have h2 : a + w ≤ max (pop j).xMinus a := (haw.le.trans hj).trans (le_max_left _ _)
        exact max_eq_left (by linarith)
      rw [hzero]
      exact photoconversionContent_nonneg pop aStar w
    · by_cases haB : B < a
      · have hzero : photoconversionContent pop a w = 0 := by
          rw [photoconversionContent_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [MicrotubuleSegment.windowOverlap_def]
          have hj : (pop j).xPlus ≤ xMaxAll :=
            Finset.le_sup' (fun i ↦ (pop i).xPlus) (Finset.mem_univ j)
          have h1 : min (pop j).xPlus (a + w) ≤ xMaxAll := (min_le_left _ _).trans hj
          have h2 : xMaxAll ≤ max (pop j).xMinus a :=
            ((le_max_left xMaxAll xMinAll).trans haB.le).trans (le_max_right _ _)
          exact max_eq_left (by linarith)
        rw [hzero]
        exact photoconversionContent_nonneg pop aStar w
      · exact isMaxOn_iff.mp haStar a ⟨not_lt.mp haA, not_lt.mp haB⟩

/-- Normalized relative fluorescence intensity remaining in `[aStar, aStar + w]` for surviving
tagged microtubule segments `taggedNow` relative to initially tagged segments `taggedInit`. -/
noncomputable def relativeFluorescence {N : ℕ} (taggedInit taggedNow : Fin N → MicrotubuleSegment)
    (aStar w : ℝ) : ℝ :=
  photoconversionContent taggedNow aStar w / photoconversionContent taggedInit aStar w

/-- Definitional unfolding of `relativeFluorescence`. -/
theorem relativeFluorescence_def {N : ℕ} (taggedInit taggedNow : Fin N → MicrotubuleSegment)
    (aStar w : ℝ) :
    relativeFluorescence taggedInit taggedNow aStar w =
      photoconversionContent taggedNow aStar w / photoconversionContent taggedInit aStar w := by
  rfl

/-- At the photoconversion time (`taggedNow = taggedInit`), normalized relative fluorescence equals
`1` whenever initial window content is strictly positive. -/
theorem relativeFluorescence_self {N : ℕ} {taggedInit : Fin N → MicrotubuleSegment} {aStar w : ℝ}
    (hpos : 0 < photoconversionContent taggedInit aStar w) :
    relativeFluorescence taggedInit taggedInit aStar w = 1 := by
  rw [relativeFluorescence_def, div_self hpos.ne']

/-- Relative fluorescence is always nonnegative. -/
theorem relativeFluorescence_nonneg {N : ℕ} (taggedInit taggedNow : Fin N → MicrotubuleSegment)
    (aStar w : ℝ) :
    0 ≤ relativeFluorescence taggedInit taggedNow aStar w := by
  rw [relativeFluorescence_def]
  exact div_nonneg (photoconversionContent_nonneg taggedNow aStar w)
    (photoconversionContent_nonneg taggedInit aStar w)

/-- When initial photoconversion content is positive and each `taggedNow j` is a surviving tagged
subsegment of `taggedInit j`, normalized relative fluorescence lies in `[0, 1]`. -/
theorem relativeFluorescence_mem_Icc {N : ℕ} {taggedInit taggedNow : Fin N → MicrotubuleSegment}
    {aStar w : ℝ} (hpos : 0 < photoconversionContent taggedInit aStar w)
    (hsurv : ∀ j, (taggedNow j).IsSurvivingTagged (taggedInit j)) :
    relativeFluorescence taggedInit taggedNow aStar w ∈ Icc 0 1 := by
  refine ⟨relativeFluorescence_nonneg taggedInit taggedNow aStar w, ?_⟩
  rw [relativeFluorescence_def, div_le_one hpos, photoconversionContent_def,
    photoconversionContent_def]
  exact Finset.sum_le_sum fun j _ ↦ (hsurv j).windowOverlap_le aStar w

/-- Relative fluorescence decreases monotonically as surviving tagged subsegments shrink or
completely depolymerize. -/
theorem relativeFluorescence_antitone_of_surviving {N : ℕ}
    {taggedInit tagged₁ tagged₂ : Fin N → MicrotubuleSegment} {aStar w : ℝ}
    (hpos : 0 < photoconversionContent taggedInit aStar w)
    (hnest : ∀ j, (tagged₂ j).IsSurvivingTagged (tagged₁ j)) :
    relativeFluorescence taggedInit tagged₂ aStar w ≤
      relativeFluorescence taggedInit tagged₁ aStar w := by
  rw [relativeFluorescence_def, relativeFluorescence_def, div_le_div_iff_of_pos_right hpos,
    photoconversionContent_def, photoconversionContent_def]
  exact Finset.sum_le_sum fun j _ ↦ (hnest j).windowOverlap_le aStar w

/-- Along any time-indexed family `tagged : ℝ → Fin N → MicrotubuleSegment` whose surviving tagged
segments nest forward from `t₀`, normalized relative fluorescence is antitone on `[t₀, ∞)`. -/
theorem antitoneOn_relativeFluorescence {N : ℕ} {tagged : ℝ → Fin N → MicrotubuleSegment}
    {t₀ aStar w : ℝ} (hpos : 0 < photoconversionContent (tagged t₀) aStar w)
    (hnest : ∀ ⦃t₁ t₂ : ℝ⦄, t₀ ≤ t₁ → t₁ ≤ t₂ →
      ∀ j, (tagged t₂ j).IsSurvivingTagged (tagged t₁ j)) :
    AntitoneOn (fun t ↦ relativeFluorescence (tagged t₀) (tagged t) aStar w) (Ici t₀) :=
  fun _t₁ ht₁ _t₂ _ht₂ h12 ↦ relativeFluorescence_antitone_of_surviving hpos (hnest ht₁ h12)

end Photoconversion

end Papers.arxiv_2310_13666
