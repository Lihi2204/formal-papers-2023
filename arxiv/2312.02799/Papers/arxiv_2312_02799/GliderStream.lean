/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.TwoDimensional
import PaperLib.Dynamics.CellularAutomaton.Bitboard

/-!
# Infinite Glider-Stream Oscillators (`p ≥ 14`)

Formalizes the infinite evenly-spaced diagonal glider-stream construction for every period
`p ≥ 14` in Section 2 of `omniperiodicity.tex`
(`arXiv:2312.02799v1`, lines 161–166), proving `Dynamics.IsOscillator Dynamics.conwayLife`
for all `p ≥ 14`.

## Main declarations

* `Papers.arxiv_2312_02799.gliderPhaseFinset`: the four translation-reduced phases of the
  standard glider.
* `Papers.arxiv_2312_02799.singleGlider`: integer-time-indexed glider along the diagonal
  `(1, 1)` trajectory, satisfying `conwayLife (singleGlider s) = singleGlider (s + 1)`.
* `Papers.arxiv_2312_02799.singleGlider_zero_eq_gliderConfig`: equality of `singleGlider 0`
  with `Dynamics.gliderConfig`.
* `Papers.arxiv_2312_02799.isSpaceship_singleGlider`: `singleGlider 0` is a period-`4`
  spaceship of displacement `(1, 1)` under `Dynamics.conwayLife`.
* `Papers.arxiv_2312_02799.gliderStreamAt`: infinite glider stream at integer phase offset `t`
  with period spacing `p`.
* `Papers.arxiv_2312_02799.gliderStream`: infinite glider stream of period `p` at phase `0`.
* `Papers.arxiv_2312_02799.isOscillator_gliderStream`: for every `p ≥ 14`, `gliderStream p`
  is an oscillator of `Dynamics.conwayLife` of exact minimal period `p`.
* `Papers.arxiv_2312_02799.not_isFinitePattern_gliderStream`: for every `p ≥ 14`,
  `gliderStream p` has infinitely many live cells.

## Source correspondence

* Section 2 (lines 161–166): infinite evenly-spaced glider stream giving oscillators for all
  `p ≥ 14`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02799

/-- The four phases of `Dynamics.gliderConfig` up to diagonal translation `(1, 1)`. -/
def gliderPhaseFinset : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 2), (1, 0), (1, 2), (2, 1), (2, 2)}
  | 1 => {(0, 1), (1, 2), (1, 3), (2, 1), (2, 2)}
  | 2 => {(0, 2), (1, 3), (2, 1), (2, 2), (2, 3)}
  | _ => {(1, 1), (1, 3), (2, 2), (2, 3), (3, 2)}

/-- Definitional expansion of `gliderPhaseFinset` at `0`. -/
@[simp] theorem gliderPhaseFinset_zero :
    gliderPhaseFinset 0 = {(0, 2), (1, 0), (1, 2), (2, 1), (2, 2)} := rfl

/-- Definitional expansion of `gliderPhaseFinset` at `1`. -/
@[simp] theorem gliderPhaseFinset_one :
    gliderPhaseFinset 1 = {(0, 1), (1, 2), (1, 3), (2, 1), (2, 2)} := rfl

/-- Definitional expansion of `gliderPhaseFinset` at `2`. -/
@[simp] theorem gliderPhaseFinset_two :
    gliderPhaseFinset 2 = {(0, 2), (1, 3), (2, 1), (2, 2), (2, 3)} := rfl

/-- Definitional expansion of `gliderPhaseFinset` at `3`. -/
@[simp] theorem gliderPhaseFinset_three :
    gliderPhaseFinset 3 = {(1, 1), (1, 3), (2, 2), (2, 3), (3, 2)} := rfl

private lemma step_gliderPhaseFinset_zero :
    Dynamics.stepFinset {3} {2, 3} (gliderPhaseFinset 0) = gliderPhaseFinset 1 := by decide

private lemma step_gliderPhaseFinset_one :
    Dynamics.stepFinset {3} {2, 3} (gliderPhaseFinset 1) = gliderPhaseFinset 2 := by decide

private lemma step_gliderPhaseFinset_two :
    Dynamics.stepFinset {3} {2, 3} (gliderPhaseFinset 2) = gliderPhaseFinset 3 := by decide

private lemma step_gliderPhaseFinset_three :
    Dynamics.stepFinset {3} {2, 3} (gliderPhaseFinset 3) =
      (gliderPhaseFinset 0).image (fun p ↦ p - (-1, -1)) := by decide

private lemma mem_gliderPhaseFinset_bounds {r : ℕ} {c : ℤ × ℤ}
    (hc : c ∈ gliderPhaseFinset (r % 4)) :
    0 ≤ c.1 ∧ c.1 ≤ 3 ∧ 0 ≤ c.2 ∧ c.2 ≤ 3 := by
  have hr : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · rw [h] at hc
    exact (by decide : ∀ x ∈ gliderPhaseFinset 0, 0 ≤ x.1 ∧ x.1 ≤ 3 ∧ 0 ≤ x.2 ∧ x.2 ≤ 3) c hc
  · rw [h] at hc
    exact (by decide : ∀ x ∈ gliderPhaseFinset 1, 0 ≤ x.1 ∧ x.1 ≤ 3 ∧ 0 ≤ x.2 ∧ x.2 ≤ 3) c hc
  · rw [h] at hc
    exact (by decide : ∀ x ∈ gliderPhaseFinset 2, 0 ≤ x.1 ∧ x.1 ≤ 3 ∧ 0 ≤ x.2 ∧ x.2 ≤ 3) c hc
  · rw [h] at hc
    exact (by decide : ∀ x ∈ gliderPhaseFinset 3, 0 ≤ x.1 ∧ x.1 ≤ 3 ∧ 0 ≤ x.2 ∧ x.2 ≤ 3) c hc

/-- Integer-time-indexed glider `singleGlider s` moving diagonally by `(1, 1)` every `4` steps. -/
def singleGlider (s : ℤ) : ℤ × ℤ → Bool :=
  SymbolicDynamics.FullShift.shift (-(s / 4), -(s / 4))
    (Dynamics.patternOfFinset (gliderPhaseFinset (s % 4).toNat))

/-- Definitional expansion of `singleGlider`. -/
theorem singleGlider_def (s : ℤ) :
    singleGlider s =
      SymbolicDynamics.FullShift.shift (-(s / 4), -(s / 4))
        (Dynamics.patternOfFinset (gliderPhaseFinset (s % 4).toNat)) := rfl

/-- Evaluation of `singleGlider s` at a cell `c`. -/
@[simp] theorem singleGlider_apply (s : ℤ) (c : ℤ × ℤ) :
    singleGlider s c =
      decide ((c.1 - s / 4, c.2 - s / 4) ∈ gliderPhaseFinset (s % 4).toNat) := by
  rw [singleGlider_def, SymbolicDynamics.FullShift.shift_apply, Dynamics.patternOfFinset_apply]
  refine decide_eq_decide.mpr (Iff.of_eq (congrArg (· ∈ gliderPhaseFinset (s % 4).toNat) ?_))
  exact Prod.ext (by change -(s / 4) + c.1 = c.1 - s / 4; omega)
    (by change -(s / 4) + c.2 = c.2 - s / 4; omega)

/-- `singleGlider 0` coincides with Section 1's standard glider `Dynamics.gliderConfig`. -/
theorem singleGlider_zero_eq_gliderConfig : singleGlider 0 = Dynamics.gliderConfig := by
  have hfin : gliderPhaseFinset 0 = {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)} := by decide
  funext ⟨x, y⟩
  rw [singleGlider_apply, Dynamics.gliderConfig_def, Dynamics.patternOfFinset_apply]
  change decide ((x - 0, y - 0) ∈ gliderPhaseFinset 0) =
    decide ((x, y) ∈ ({(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)} : Finset (ℤ × ℤ)))
  rw [sub_zero, sub_zero, hfin]

/-- `singleGlider 0` is a spaceship of period `4` and displacement `(1, 1)` in Conway's Game of
Life. -/
theorem isSpaceship_singleGlider :
    Dynamics.IsSpaceship Dynamics.conwayLife (singleGlider 0) 4 (1, 1) :=
  singleGlider_zero_eq_gliderConfig ▸ Dynamics.isSpaceship_gliderConfig

private lemma ediv_emod_succ (s : ℤ) :
    (s % 4 = 0 ∧ (s + 1) / 4 = s / 4 ∧ (s + 1) % 4 = 1) ∨
    (s % 4 = 1 ∧ (s + 1) / 4 = s / 4 ∧ (s + 1) % 4 = 2) ∨
    (s % 4 = 2 ∧ (s + 1) / 4 = s / 4 ∧ (s + 1) % 4 = 3) ∨
    (s % 4 = 3 ∧ (s + 1) / 4 = s / 4 + 1 ∧ (s + 1) % 4 = 0) := by
  have h1 : 4 * (s / 4) + s % 4 = s := Int.mul_ediv_add_emod s 4
  have h2 : 0 ≤ s % 4 := Int.emod_nonneg s (by decide)
  have h3 : s % 4 < 4 := Int.emod_lt_of_pos s (by decide)
  have h4 : 4 * ((s + 1) / 4) + (s + 1) % 4 = s + 1 := Int.mul_ediv_add_emod (s + 1) 4
  have h5 : 0 ≤ (s + 1) % 4 := Int.emod_nonneg (s + 1) (by decide)
  have h6 : (s + 1) % 4 < 4 := Int.emod_lt_of_pos (s + 1) (by decide)
  omega

/-- Advancing `singleGlider s` by one Conway's Game of Life step yields `singleGlider (s + 1)`. -/
theorem conwayLife_singleGlider (s : ℤ) :
    Dynamics.conwayLife (singleGlider s) = singleGlider (s + 1) := by
  rw [singleGlider_def, Dynamics.conwayLife_def, Dynamics.outerTotalisticCA_shift,
    Dynamics.outerTotalisticCA_patternOfFinset (by decide)]
  rcases ediv_emod_succ s with ⟨hr, hq', hr'⟩ | ⟨hr, hq', hr'⟩ | ⟨hr, hq', hr'⟩ | ⟨hr, hq', hr'⟩
  · rw [hr, show (0 : ℤ).toNat = 0 by rfl, step_gliderPhaseFinset_zero]
    rw [singleGlider_def, hq', hr', show (1 : ℤ).toNat = 1 by rfl]
  · rw [hr, show (1 : ℤ).toNat = 1 by rfl, step_gliderPhaseFinset_one]
    rw [singleGlider_def, hq', hr', show (2 : ℤ).toNat = 2 by rfl]
  · rw [hr, show (2 : ℤ).toNat = 2 by rfl, step_gliderPhaseFinset_two]
    rw [singleGlider_def, hq', hr', show (3 : ℤ).toNat = 3 by rfl]
  · rw [hr, show (3 : ℤ).toNat = 3 by rfl, step_gliderPhaseFinset_three,
      ← Dynamics.shift_patternOfFinset]
    funext c
    simp only [SymbolicDynamics.FullShift.shift_apply, singleGlider_def, hq', hr',
      show (0 : ℤ).toNat = 0 by rfl]
    refine congrArg (Dynamics.patternOfFinset (gliderPhaseFinset 0)) ?_
    exact Prod.ext (by change -1 + (-(s / 4) + c.1) = -(s / 4 + 1) + c.1; omega)
      (by change -1 + (-(s / 4) + c.2) = -(s / 4 + 1) + c.2; omega)

private lemma singleGlider_mem_bounds {s : ℤ} {c : ℤ × ℤ} (hc : singleGlider s c = true) :
    s / 4 ≤ c.1 ∧ c.1 ≤ s / 4 + 3 ∧ s / 4 ≤ c.2 ∧ c.2 ≤ s / 4 + 3 := by
  rw [singleGlider_apply, decide_eq_true_eq] at hc
  have hmod : (s % 4).toNat = (s % 4).toNat % 4 := by
    have := Int.emod_nonneg s (by decide : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos s (by decide : (0 : ℤ) < 4)
    omega
  rw [hmod] at hc
  obtain ⟨hx0, hx3, hy0, hy3⟩ := mem_gliderPhaseFinset_bounds hc
  omega

private def gliderPhaseList : ℕ → List (ℤ × ℤ)
  | 0 => [(0, 2), (1, 0), (1, 2), (2, 1), (2, 2)]
  | 1 => [(0, 1), (1, 2), (1, 3), (2, 1), (2, 2)]
  | 2 => [(0, 2), (1, 3), (2, 1), (2, 2), (2, 3)]
  | _ => [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2)]

private lemma mem_gliderPhaseList_iff (r : ℕ) (c : ℤ × ℤ) :
    c ∈ gliderPhaseList r ↔ c ∈ gliderPhaseFinset r := by
  rcases r with _ | _ | _ | k <;> simp [gliderPhaseList, gliderPhaseFinset]

private def checkGliderSepAll : Bool :=
  (List.range 6).all fun dq ↦
    (List.range 4).all fun r₁ ↦
      (List.range 4).all fun r₂ ↦
        if 16 + r₁ ≤ 4 * dq + r₂ then
          (gliderPhaseList r₁).all fun a ↦
            (gliderPhaseList r₂).all fun b ↦
              decide (3 ≤ max (a.1 - (b.1 + (dq : ℤ))).natAbs
                (a.2 - (b.2 + (dq : ℤ))).natAbs)
        else true

private lemma checkGliderSepAll_eq_true : checkGliderSepAll = true := by decide

private lemma isSeparated_gliderPhase_step (dq r₁ r₂ : ℕ)
    (hr₁ : r₁ < 4) (hr₂ : r₂ < 4) (hgap : 16 + r₁ ≤ 4 * dq + r₂) (hdq : dq ≤ 5) :
    Dynamics.IsSeparated
      {c | c ∈ gliderPhaseFinset r₁}
      {c | (c.1 - dq, c.2 - dq) ∈ gliderPhaseFinset r₂} 3 := by
  have h1 := List.all_eq_true.mp checkGliderSepAll_eq_true dq
    (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 r₁ (List.mem_range.mpr hr₁)
  have h3 := List.all_eq_true.mp h2 r₂ (List.mem_range.mpr hr₂)
  simp only [hgap, ↓reduceIte] at h3
  intro a ha b hb
  have ha' : a ∈ gliderPhaseList r₁ := (mem_gliderPhaseList_iff r₁ a).mpr ha
  have hb' : (b.1 - dq, b.2 - dq) ∈ gliderPhaseList r₂ :=
    (mem_gliderPhaseList_iff r₂ _).mpr hb
  have h4 := List.all_eq_true.mp h3 a ha'
  have h5 := List.all_eq_true.mp h4 (b.1 - dq, b.2 - dq) hb'
  simpa [sub_add_cancel] using decide_eq_true_eq.mp h5

private lemma isSeparated_singleGlider_of_le {s₁ s₂ : ℤ} (h : s₁ + 16 ≤ s₂) :
    Dynamics.IsSeparated {c | singleGlider s₁ c = true} {c | singleGlider s₂ c = true} 3 := by
  set q₁ := s₁ / 4
  set q₂ := s₂ / 4
  have hdecomp₁ : 4 * q₁ + s₁ % 4 = s₁ := Int.mul_ediv_add_emod s₁ 4
  have hdecomp₂ : 4 * q₂ + s₂ % 4 = s₂ := Int.mul_ediv_add_emod s₂ 4
  have hr₁_nn : 0 ≤ s₁ % 4 := Int.emod_nonneg s₁ (by decide)
  have hr₁_lt : s₁ % 4 < 4 := Int.emod_lt_of_pos s₁ (by decide)
  have hr₂_nn : 0 ≤ s₂ % 4 := Int.emod_nonneg s₂ (by decide)
  have hr₂_lt : s₂ % 4 < 4 := Int.emod_lt_of_pos s₂ (by decide)
  have hq_ge : 4 ≤ q₂ - q₁ := by omega
  by_cases hbig : 6 ≤ q₂ - q₁
  · intro a ha b hb
    obtain ⟨_, hax, _, _⟩ := singleGlider_mem_bounds ha
    obtain ⟨hbx, _, _, _⟩ := singleGlider_mem_bounds hb
    have hdx : 3 ≤ (a.1 - b.1).natAbs := by omega
    exact le_trans hdx (le_max_left _ _)
  · have hq_le : q₂ - q₁ ≤ 5 := by omega
    set dq : ℕ := (q₂ - q₁).toNat
    have hdq_eq : (dq : ℤ) = q₂ - q₁ := by omega
    have hsep := isSeparated_gliderPhase_step dq (s₁ % 4).toNat (s₂ % 4).toNat
      (by omega) (by omega) (by omega) (by omega)
    intro a ha b hb
    rw [Set.mem_ofPred_eq, singleGlider_apply, decide_eq_true_eq] at ha hb
    have ha' : (a.1 - q₁, a.2 - q₁) ∈ gliderPhaseFinset (s₁ % 4).toNat := ha
    have h1 : b.1 - q₁ - (dq : ℤ) = b.1 - q₂ := by omega
    have h2 : b.2 - q₁ - (dq : ℤ) = b.2 - q₂ := by omega
    have hb' : ((b.1 - q₁) - dq, (b.2 - q₁) - dq) ∈ gliderPhaseFinset (s₂ % 4).toNat := by
      rwa [h1, h2]
    have hres := hsep (a.1 - q₁, a.2 - q₁) ha' (b.1 - q₁, b.2 - q₁) hb'
    have hx : ((a.1 - q₁) - (b.1 - q₁)) = a.1 - b.1 := by omega
    have hy : ((a.2 - q₁) - (b.2 - q₁)) = a.2 - b.2 := by omega
    dsimp only at hres
    rwa [hx, hy] at hres

private def gliderPairBBInit (dp r : ℕ) : ℕ :=
  match dp, r with
  | 0, 0 => 0x18050100000380801000
  | 0, 1 => 0x180c0080040300a00000
  | 0, 2 => 0x380801000c0280800000
  | 0, _ => 0x40300a00000c0600400000
  | _, 0 => 0x180c0080000380801000
  | _, 1 => 0x38080100040300a00000
  | _, 2 => 0x40300a00000c0280800000
  | _, _ => 0xc0280800000c0600400000

private def gliderPairBBNext (dp r : ℕ) : ℕ :=
  match dp, r with
  | 0, 0 => 0x180c0080040300a00000
  | 0, 1 => 0x380801000c0280800000
  | 0, 2 => 0x40300a00000c0600400000
  | 0, _ => 0xc0280800001c0400800000
  | _, 0 => 0x38080100040300a00000
  | _, 1 => 0x40300a00000c0280800000
  | _, 2 => 0xc0280800000c0600400000
  | _, _ => 0xc0600400001c0400800000

private def gliderPairAt (s : ℕ) (x y : ℕ) : Bool :=
  (gliderPhaseList (s % 4)).any fun c ↦
    decide (c.1 = (x : ℤ) - ((s / 4 : ℕ) : ℤ) ∧ c.2 = (y : ℤ) - ((s / 4 : ℕ) : ℤ))

private lemma gliderPairAt_eq_singleGlider (s : ℕ) (x y : ℕ) :
    gliderPairAt s x y = singleGlider (s : ℤ) (x, y) := by
  rw [singleGlider_apply, gliderPairAt]
  have hq : (s : ℤ) / 4 = ((s / 4 : ℕ) : ℤ) := (Int.natCast_ediv s 4).symm
  have hr : ((s : ℤ) % 4).toNat = s % 4 := by
    change ((s : ℤ) % ((4 : ℕ) : ℤ)).toNat = s % 4
    rw [← Int.natCast_emod, Int.toNat_natCast]
  rw [hq, hr, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hce⟩
    obtain ⟨h1, h2⟩ := of_decide_eq_true hce
    have hc' := (mem_gliderPhaseList_iff (s % 4) c).mp hc
    rwa [← h1, ← h2]
  · intro hmem
    refine ⟨((x : ℤ) - ((s / 4 : ℕ) : ℤ), (y : ℤ) - ((s / 4 : ℕ) : ℤ)),
      (mem_gliderPhaseList_iff (s % 4) _).mpr hmem, decide_eq_true ⟨rfl, rfl⟩⟩

private def checkGliderPairStep : Bool :=
  (List.range 2).all fun dp ↦
    (List.range 4).all fun r ↦
      let b0 := gliderPairBBInit dp r
      let b1 := gliderPairBBNext dp r
      let p := 14 + dp
      ((b0 &&& Dynamics.interiorMask 10 10 == b0) &&
       (b1 &&& Dynamics.interiorMask 10 10 == b1) &&
       (Dynamics.bitboardStep 1024 b0 == b1)) &&
      (List.range 8).all fun x ↦
        (List.range 8).all fun y ↦
          (b0.testBit ((y + 1) * 10 + (x + 1)) ==
            (gliderPairAt r x y || gliderPairAt (r + p) x y)) &&
          (b1.testBit ((y + 1) * 10 + (x + 1)) ==
            (gliderPairAt (r + 1) x y || gliderPairAt (r + p + 1) x y))

private lemma checkGliderPairStep_eq_true : checkGliderPairStep = true := rfl

private lemma decodeBitboard10_eq_pair {g s₁ s₂ : ℕ}
    (hg : g &&& Dynamics.interiorMask 10 10 = g)
    (hs₁ : s₁ ≤ 19) (hs₂ : s₂ ≤ 19)
    (hxy : ∀ x < 8, ∀ y < 8,
      g.testBit ((y + 1) * 10 + (x + 1)) =
        (singleGlider (s₁ : ℤ) (x, y) || singleGlider (s₂ : ℤ) (x, y))) :
    SymbolicDynamics.FullShift.shift (1, 1) (Dynamics.decodeBitboard 10 10 g) =
      Dynamics.configUnion (singleGlider (s₁ : ℤ)) (singleGlider (s₂ : ℤ)) := by
  funext ⟨cx, cy⟩
  rw [SymbolicDynamics.FullShift.shift_apply, Dynamics.configUnion_apply]
  by_cases hbox : 0 ≤ cx ∧ cx < 8 ∧ 0 ≤ cy ∧ cy < 8
  · have hmem : 0 ≤ (1, 1).1 + cx ∧ (1, 1).1 + cx < 10 ∧
        0 ≤ (1, 1).2 + cy ∧ (1, 1).2 + cy < 10 := by dsimp; omega
    rw [Dynamics.decodeBitboard_apply_of_mem hmem]
    have hnat : ((1, 1) + (cx, cy)).2.toNat * 10 + ((1, 1) + (cx, cy)).1.toNat =
        (cy.toNat + 1) * 10 + (cx.toNat + 1) := by
      change (1 + cy).toNat * 10 + (1 + cx).toNat = (cy.toNat + 1) * 10 + (cx.toNat + 1)
      omega
    rw [hnat, hxy cx.toNat (by omega) cy.toNat (by omega)]
    have hcx : ((cx.toNat : ℕ) : ℤ) = cx := Int.toNat_of_nonneg hbox.1
    have hcy : ((cy.toNat : ℕ) : ℤ) = cy := Int.toNat_of_nonneg hbox.2.2.1
    rw [hcx, hcy]
  · have hlhs : Dynamics.decodeBitboard 10 10 g ((1, 1) + (cx, cy)) = false := by
      cases hval : Dynamics.decodeBitboard 10 10 g ((1, 1) + (cx, cy))
      · rfl
      · by_cases hmem : 0 ≤ (1, 1).1 + cx ∧ (1, 1).1 + cx < 10 ∧
            0 ≤ (1, 1).2 + cy ∧ (1, 1).2 + cy < 10
        · rw [Dynamics.decodeBitboard_apply_of_mem hmem] at hval
          have hint := (Dynamics.and_interiorMask_eq_self_iff (W := 10) (H := 10)
            (by decide) (by decide)).mp hg _ hval
          have hx : ((1, 1) + (cx, cy)).1.toNat < 10 := by dsimp; omega
          rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt hx,
            Nat.add_zero] at hint
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx] at hint
          exfalso; apply hbox; dsimp at hint; omega
        · rw [Dynamics.decodeBitboard_apply_of_not_mem hmem] at hval
          exact absurd hval Bool.false_ne_true
    have hs1f : singleGlider (s₁ : ℤ) (cx, cy) = false := by
      cases hv : singleGlider (s₁ : ℤ) (cx, cy)
      · rfl
      · obtain ⟨h1, h2, h3, h4⟩ := singleGlider_mem_bounds hv
        exfalso; apply hbox; omega
    have hs2f : singleGlider (s₂ : ℤ) (cx, cy) = false := by
      cases hv : singleGlider (s₂ : ℤ) (cx, cy)
      · rfl
      · obtain ⟨h1, h2, h3, h4⟩ := singleGlider_mem_bounds hv
        exfalso; apply hbox; omega
    rw [hlhs, hs1f, hs2f]; rfl

private lemma conwayLife_gliderPair_14_15 {p : ℕ} (hp : p = 14 ∨ p = 15) (s : ℤ) :
    Dynamics.conwayLife (Dynamics.configUnion (singleGlider s) (singleGlider (s + p))) =
      Dynamics.configUnion (singleGlider (s + 1)) (singleGlider (s + p + 1)) := by
  set q0 := s / 4
  set r0 := s % 4
  have hs : 4 * q0 + r0 = s := Int.mul_ediv_add_emod s 4
  have hr0_nn : 0 ≤ r0 := Int.emod_nonneg s (by decide)
  have hr0_lt : r0 < 4 := Int.emod_lt_of_pos s (by decide)
  set dp : ℕ := if p = 14 then 0 else 1
  have hdp_lt : dp < 2 := by rcases hp with rfl | rfl <;> simp [dp]
  have hdp_eq : 14 + dp = p := by rcases hp with rfl | rfl <;> simp [dp]
  have hrn_lt : r0.toNat < 4 := by omega
  have hchk1 := List.all_eq_true.mp checkGliderPairStep_eq_true dp (List.mem_range.mpr hdp_lt)
  have hchk2 := List.all_eq_true.mp hchk1 r0.toNat (List.mem_range.mpr hrn_lt)
  dsimp only at hchk2
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    at hchk2
  rcases hchk2 with ⟨⟨⟨hm0, hm1⟩, hstep⟩, hcells⟩
  have hstep_base :
      Dynamics.conwayLife (Dynamics.configUnion (singleGlider r0.toNat)
        (singleGlider ((r0.toNat + p : ℕ) : ℤ))) =
        Dynamics.configUnion (singleGlider ((r0.toNat + 1 : ℕ) : ℤ))
          (singleGlider ((r0.toNat + p + 1 : ℕ) : ℤ)) := by
    have hinit :
        SymbolicDynamics.FullShift.shift (1, 1)
          (Dynamics.decodeBitboard 10 10 (gliderPairBBInit dp r0.toNat)) =
          Dynamics.configUnion (singleGlider r0.toNat)
            (singleGlider ((r0.toNat + p : ℕ) : ℤ)) := by
      refine decodeBitboard10_eq_pair hm0 (by omega) (by omega) fun x hx y hy ↦ ?_
      have hx' := List.all_eq_true.mp hcells x (List.mem_range.mpr hx)
      have hy' := List.all_eq_true.mp hx' y (List.mem_range.mpr hy)
      rw [Bool.and_eq_true, beq_iff_eq] at hy'
      simpa [hdp_eq, gliderPairAt_eq_singleGlider] using hy'.1
    have hnext :
        SymbolicDynamics.FullShift.shift (1, 1)
          (Dynamics.decodeBitboard 10 10 (gliderPairBBNext dp r0.toNat)) =
          Dynamics.configUnion (singleGlider ((r0.toNat + 1 : ℕ) : ℤ))
            (singleGlider ((r0.toNat + p + 1 : ℕ) : ℤ)) := by
      refine decodeBitboard10_eq_pair hm1 (by omega) (by omega) fun x hx y hy ↦ ?_
      have hx' := List.all_eq_true.mp hcells x (List.mem_range.mpr hx)
      have hy' := List.all_eq_true.mp hx' y (List.mem_range.mpr hy)
      rw [Bool.and_eq_true, beq_iff_eq] at hy'
      simpa [hdp_eq, gliderPairAt_eq_singleGlider] using hy'.2
    rw [← hinit, ← hnext, Dynamics.conwayLife_shift,
      Dynamics.conwayLife_decodeBitboard (by decide) (by decide) hm0,
      show (2 ^ 10 : ℕ) = 1024 by rfl, hstep]
  have htrans (t : ℤ) :
      singleGlider (4 * q0 + t) =
        SymbolicDynamics.FullShift.shift (-q0, -q0) (singleGlider t) := by
    have h1 := Int.mul_ediv_add_emod t 4
    have h2 := Int.mul_ediv_add_emod (4 * q0 + t) 4
    have hm1 := Int.emod_nonneg t (by decide : (4 : ℤ) ≠ 0)
    have hm2 := Int.emod_lt_of_pos t (by decide : (0 : ℤ) < 4)
    have hm3 := Int.emod_nonneg (4 * q0 + t) (by decide : (4 : ℤ) ≠ 0)
    have hm4 := Int.emod_lt_of_pos (4 * q0 + t) (by decide : (0 : ℤ) < 4)
    have hq_eq : (4 * q0 + t) / 4 = q0 + t / 4 := by clear hs; omega
    have hr_eq : (4 * q0 + t) % 4 = t % 4 := by clear hs; omega
    funext c
    simp only [singleGlider_apply, SymbolicDynamics.FullShift.shift_apply, hq_eq, hr_eq]
    refine decide_eq_decide.mpr (Iff.of_eq (congrArg (· ∈ gliderPhaseFinset (t % 4).toNat) ?_))
    exact Prod.ext (by change c.1 - (q0 + t / 4) = (-q0 + c.1) - t / 4; omega)
      (by change c.2 - (q0 + t / 4) = (-q0 + c.2) - t / 4; omega)
  have hshift_cu (x y : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
      Dynamics.configUnion (SymbolicDynamics.FullShift.shift v x)
        (SymbolicDynamics.FullShift.shift v y) =
        SymbolicDynamics.FullShift.shift v (Dynamics.configUnion x y) := by
    funext c; simp [Dynamics.configUnion_apply, SymbolicDynamics.FullShift.shift_apply]
  have hs0 : singleGlider s =
      SymbolicDynamics.FullShift.shift (-q0, -q0) (singleGlider r0.toNat) := by
    rw [show s = 4 * q0 + (r0.toNat : ℤ) by omega, htrans]
  have hsp : singleGlider (s + p) =
      SymbolicDynamics.FullShift.shift (-q0, -q0) (singleGlider ((r0.toNat + p : ℕ) : ℤ)) := by
    rw [show s + (p : ℤ) = 4 * q0 + ((r0.toNat + p : ℕ) : ℤ) by omega, htrans]
  have hs1 : singleGlider (s + 1) =
      SymbolicDynamics.FullShift.shift (-q0, -q0) (singleGlider ((r0.toNat + 1 : ℕ) : ℤ)) := by
    rw [show s + 1 = 4 * q0 + ((r0.toNat + 1 : ℕ) : ℤ) by omega, htrans]
  have hsp1 : singleGlider (s + p + 1) =
      SymbolicDynamics.FullShift.shift (-q0, -q0)
        (singleGlider ((r0.toNat + p + 1 : ℕ) : ℤ)) := by
    rw [show s + (p : ℤ) + 1 = 4 * q0 + ((r0.toNat + p + 1 : ℕ) : ℤ) by omega, htrans]
  rw [hs0, hsp, hs1, hsp1, hshift_cu, hshift_cu, Dynamics.conwayLife_shift, hstep_base]

/-- Infinite diagonal stream of gliders spaced by `p` generations at integer time offset `t`. -/
noncomputable def gliderStreamAt (p t : ℤ) : ℤ × ℤ → Bool :=
  fun c ↦ by classical exact decide (∃ k : ℤ, singleGlider (k * p + t) c = true)

/-- Definitional expansion of `gliderStreamAt`. -/
theorem gliderStreamAt_def (p t : ℤ) :
    gliderStreamAt p t =
      fun c ↦ by classical exact decide (∃ k : ℤ, singleGlider (k * p + t) c = true) := rfl

/-- Characterization of live cells in `gliderStreamAt`. -/
@[simp] theorem gliderStreamAt_eq_true_iff (p t : ℤ) (c : ℤ × ℤ) :
    gliderStreamAt p t c = true ↔ ∃ k : ℤ, singleGlider (k * p + t) c = true := by
  classical simp [gliderStreamAt_def]

/-- Infinite evenly-spaced glider stream of period `p` at phase `0`. -/
noncomputable def gliderStream (p : ℕ) : ℤ × ℤ → Bool := gliderStreamAt p 0

/-- Definitional expansion of `gliderStream`. -/
theorem gliderStream_def (p : ℕ) : gliderStream p = gliderStreamAt p 0 := rfl

private lemma gliderStreamAt_add_period (p : ℕ) (t : ℤ) :
    gliderStreamAt p (t + p) = gliderStreamAt p t := by
  funext c
  rw [Bool.eq_iff_iff, gliderStreamAt_eq_true_iff, gliderStreamAt_eq_true_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, ?_⟩⟩
  · rwa [show (k + 1) * (p : ℤ) + t = k * p + (t + p) by ring]
  · rwa [show (k - 1) * (p : ℤ) + (t + p) = k * p + t by ring]

private lemma exists_window_bound {p : ℕ} (hp : 14 ≤ p) (t : ℤ) (c : ℤ × ℤ) :
    (∀ k : ℤ, ∀ d ∈ Dynamics.mooreWindow, singleGlider (k * p + t) (c + d) = false) ∨
      ∃ k₀ : ℤ, ∀ k : ℤ, ∀ d ∈ Dynamics.mooreWindow,
        singleGlider (k * p + t) (c + d) = true → k = k₀ ∨ k = k₀ + 1 := by
  by_cases hne : ∃ k : ℤ, ∃ d ∈ Dynamics.mooreWindow, singleGlider (k * p + t) (c + d) = true
  · right
    have hgap : ∀ k₁ k₂ : ℤ,
        (∃ d₁ ∈ Dynamics.mooreWindow, singleGlider (k₁ * p + t) (c + d₁) = true) →
        (∃ d₂ ∈ Dynamics.mooreWindow, singleGlider (k₂ * p + t) (c + d₂) = true) →
        k₁ ≤ k₂ → k₂ ≤ k₁ + 1 := by
      rintro k₁ k₂ ⟨d₁, hd₁, h1⟩ ⟨d₂, hd₂, h2⟩ hk
      rw [Dynamics.mem_mooreWindow_iff] at hd₁ hd₂
      obtain ⟨hq1l, hq1u, _, _⟩ := singleGlider_mem_bounds h1
      obtain ⟨hq2l, hq2u, _, _⟩ := singleGlider_mem_bounds h2
      have hd₁' : 4 * ((k₁ * p + t) / 4) + (k₁ * p + t) % 4 = k₁ * p + t :=
        Int.mul_ediv_add_emod _ 4
      have hd₂' : 4 * ((k₂ * p + t) / 4) + (k₂ * p + t) % 4 = k₂ * p + t :=
        Int.mul_ediv_add_emod _ 4
      have hm1 := Int.emod_nonneg (k₁ * p + t) (by decide : (4 : ℤ) ≠ 0)
      have hm2 := Int.emod_lt_of_pos (k₂ * p + t) (by decide : (0 : ℤ) < 4)
      have hq_diff : (k₂ * p + t) / 4 - (k₁ * p + t) / 4 ≤ 5 := by
        simp only [Prod.fst_add] at hq1l hq1u hq2l hq2u
        omega
      have hdiff_le : (k₂ - k₁) * (p : ℤ) ≤ 23 := by
        have hsub : (k₂ - k₁) * (p : ℤ) = (k₂ * p + t) - (k₁ * p + t) := by ring
        linarith
      by_contra hgt
      have h2_le : (2 : ℤ) ≤ k₂ - k₁ := by omega
      have hpz : (14 : ℤ) ≤ p := Int.ofNat_le.mpr hp
      have h28_le : (28 : ℤ) ≤ (k₂ - k₁) * (p : ℤ) := by nlinarith
      omega
    rcases hne with ⟨k₁, d₁, hd₁, h1⟩
    by_cases hprev : ∃ d₀ ∈ Dynamics.mooreWindow, singleGlider ((k₁ - 1) * p + t) (c + d₀) = true
    · refine ⟨k₁ - 1, fun k d hd hk ↦ ?_⟩
      by_cases hk_le : k ≤ k₁
      · have := hgap k k₁ ⟨d, hd, hk⟩ ⟨d₁, hd₁, h1⟩ hk_le
        omega
      · have := hgap (k₁ - 1) k hprev ⟨d, hd, hk⟩ (by omega)
        omega
    · refine ⟨k₁, fun k d hd hk ↦ ?_⟩
      by_cases hk_lt : k < k₁
      · have := hgap k k₁ ⟨d, hd, hk⟩ ⟨d₁, hd₁, h1⟩ (by omega)
        have hkeq : k = k₁ - 1 := by omega
        subst hkeq; exact absurd ⟨d, hd, hk⟩ hprev
      · have := hgap k₁ k ⟨d₁, hd₁, h1⟩ ⟨d, hd, hk⟩ (by omega)
        omega
  · left
    push Not at hne
    exact fun k d hd ↦ Bool.eq_false_iff.mpr (hne k d hd)

/-- One Conway's Game of Life step advances `gliderStreamAt p t` to `gliderStreamAt p (t + 1)`
for every `p ≥ 14`. -/
theorem conwayLife_gliderStreamAt {p : ℕ} (hp : 14 ≤ p) (t : ℤ) :
    Dynamics.conwayLife (gliderStreamAt p t) = gliderStreamAt p (t + 1) := by
  funext c
  have hfalse_of_window : ∀ s : ℤ,
      (∀ d ∈ Dynamics.mooreWindow, singleGlider s (c + d) = false) →
      singleGlider (s + 1) c = false := by
    intro s hs
    rw [← conwayLife_singleGlider, Dynamics.conwayLife_def,
      Dynamics.outerTotalisticCA_apply_congr {3} {2, 3}
        (x₂ := fun _ ↦ false) (fun d hd ↦ hs d hd),
      Dynamics.outerTotalisticCA_false_of_zero_notMem (by decide)]
  rcases exists_window_bound hp t c with hnone | ⟨k₀, hk₀⟩
  · have hlhs : Dynamics.conwayLife (gliderStreamAt p t) c = false := by
      rw [Dynamics.conwayLife_def,
        Dynamics.outerTotalisticCA_apply_congr {3} {2, 3}
          (x₂ := fun _ ↦ false) fun d hd ↦ Bool.eq_false_iff.mpr fun ht ↦ ?_,
        Dynamics.outerTotalisticCA_false_of_zero_notMem (by decide)]
      rw [gliderStreamAt_eq_true_iff] at ht
      rcases ht with ⟨k, hk⟩
      exact Bool.false_ne_true ((hnone k d hd).symm.trans hk)
    rw [hlhs]
    symm
    refine Bool.eq_false_iff.mpr fun ht ↦ ?_
    rw [gliderStreamAt_eq_true_iff] at ht
    rcases ht with ⟨k, hk⟩
    have hf := hfalse_of_window (k * p + t) (hnone k)
    rw [show k * p + (t + 1) = k * p + t + 1 by ring] at hk
    exact Bool.false_ne_true (hf.symm.trans hk)
  · set x₀ := Dynamics.configUnion (singleGlider (k₀ * p + t)) (singleGlider ((k₀ + 1) * p + t))
    have hcongr : ∀ d ∈ Dynamics.mooreWindow, gliderStreamAt p t (c + d) = x₀ (c + d) := by
      intro d hd
      dsimp only [x₀]
      rw [Bool.eq_iff_iff, gliderStreamAt_eq_true_iff, Dynamics.configUnion_apply, Bool.or_eq_true]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hk₀ k d hd hk with rfl | rfl <;> [exact Or.inl hk; exact Or.inr hk]
      · rcases h with h | h <;> [exact ⟨k₀, h⟩; exact ⟨k₀ + 1, h⟩]
    have hstep_pair :
        Dynamics.conwayLife x₀ =
          Dynamics.configUnion (singleGlider (k₀ * p + t + 1))
            (singleGlider ((k₀ + 1) * p + t + 1)) := by
      by_cases hp16 : 16 ≤ p
      · have hpz : (16 : ℤ) ≤ p := Int.ofNat_le.mpr hp16
        have hsep := isSeparated_singleGlider_of_le
          (s₁ := k₀ * p + t) (s₂ := (k₀ + 1) * p + t) (by nlinarith)
        rw [Dynamics.conwayLife_def,
          Dynamics.outerTotalisticCA_configUnion_of_isSeparated (by decide) hsep,
          ← Dynamics.conwayLife_def, conwayLife_singleGlider, conwayLife_singleGlider]
      · have hp1415 : p = 14 ∨ p = 15 := by omega
        have h := conwayLife_gliderPair_14_15 hp1415 (k₀ * p + t)
        simpa only [x₀, add_mul, one_mul, add_right_comm] using h
    rw [Dynamics.conwayLife_def, Dynamics.outerTotalisticCA_apply_congr {3} {2, 3} hcongr,
      ← Dynamics.conwayLife_def, hstep_pair, Bool.eq_iff_iff, Dynamics.configUnion_apply,
      Bool.or_eq_true, gliderStreamAt_eq_true_iff]
    have hother : ∀ k : ℤ, k ≠ k₀ → k ≠ k₀ + 1 → singleGlider (k * p + (t + 1)) c = false := by
      intro k hk1 hk2
      rw [show k * p + (t + 1) = k * p + t + 1 by ring]
      refine hfalse_of_window (k * p + t) fun d hd ↦ ?_
      by_contra htrue
      rcases hk₀ k d hd (Bool.eq_true_of_not_eq_false htrue) with h | h <;> contradiction
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rcases h with h | h
      · exact ⟨k₀, by rwa [show k₀ * p + (t + 1) = k₀ * p + t + 1 by ring]⟩
      · exact ⟨k₀ + 1, by rwa [show (k₀ + 1) * p + (t + 1) = (k₀ + 1) * p + t + 1 by ring]⟩
    · by_cases h1 : k = k₀
      · subst h1; exact Or.inl (by rwa [show k * p + t + 1 = k * p + (t + 1) by ring])
      · by_cases h2 : k = k₀ + 1
        · subst h2
          exact Or.inr (by rwa [show (k₀ + 1) * p + t + 1 = (k₀ + 1) * p + (t + 1) by ring])
        · exact absurd (Bool.false_ne_true ((hother k h1 h2).symm.trans hk)) False.elim

private lemma conwayLife_iterate_gliderStream {p : ℕ} (hp : 14 ≤ p) (r : ℕ) :
    Dynamics.conwayLife^[r] (gliderStream p) = gliderStreamAt p r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, conwayLife_gliderStreamAt hp r, Nat.cast_succ]

private lemma singleGlider_1_0_imp {s : ℤ} (h : singleGlider s (1, 0) = true) :
    s = 0 ∨ (-5 ≤ s ∧ s ≤ -2) := by
  obtain ⟨hq1, hq2, hq3, hq4⟩ := singleGlider_mem_bounds h
  have hd : 4 * (s / 4) + s % 4 = s := Int.mul_ediv_add_emod s 4
  have hm1 : 0 ≤ s % 4 := Int.emod_nonneg s (by decide)
  have hm2 : s % 4 < 4 := Int.emod_lt_of_pos s (by decide)
  have hs_range : -8 ≤ s ∧ s ≤ 7 := by omega
  have hfin : ∀ s : Fin 16,
      (decide ((1 - ((s.1 : ℤ) - 8) / 4, 0 - ((s.1 : ℤ) - 8) / 4) ∈
        gliderPhaseFinset (((s.1 : ℤ) - 8) % 4).toNat)) = true →
      ((s.1 : ℤ) - 8) = 0 ∨ (-5 ≤ ((s.1 : ℤ) - 8) ∧ ((s.1 : ℤ) - 8) ≤ -2) := by
    decide
  rw [singleGlider_apply] at h
  have hs_nat : (((⟨(s + 8).toNat, by omega⟩ : Fin 16) : ℕ) : ℤ) - 8 = s := by
    simp; omega
  have hs' := hfin ⟨(s + 8).toNat, by omega⟩ (by rwa [hs_nat])
  rwa [hs_nat] at hs'

private lemma singleGlider_2_2_imp {s : ℤ} (h : singleGlider s (2, 2) = true) :
    s = 0 ∨ (1 ≤ s ∧ s ≤ 7) := by
  obtain ⟨hq1, hq2, hq3, hq4⟩ := singleGlider_mem_bounds h
  have hd : 4 * (s / 4) + s % 4 = s := Int.mul_ediv_add_emod s 4
  have hm1 : 0 ≤ s % 4 := Int.emod_nonneg s (by decide)
  have hm2 : s % 4 < 4 := Int.emod_lt_of_pos s (by decide)
  have hs_range : -4 ≤ s ∧ s ≤ 11 := by omega
  have hfin : ∀ s : Fin 16,
      (decide ((2 - ((s.1 : ℤ) - 4) / 4, 2 - ((s.1 : ℤ) - 4) / 4) ∈
        gliderPhaseFinset (((s.1 : ℤ) - 4) % 4).toNat)) = true →
      ((s.1 : ℤ) - 4) = 0 ∨ (1 ≤ ((s.1 : ℤ) - 4) ∧ ((s.1 : ℤ) - 4) ≤ 7) := by
    decide
  rw [singleGlider_apply] at h
  have hs_nat : (((⟨(s + 4).toNat, by omega⟩ : Fin 16) : ℕ) : ℤ) - 4 = s := by
    simp; omega
  have hs' := hfin ⟨(s + 4).toNat, by omega⟩ (by rwa [hs_nat])
  rwa [hs_nat] at hs'

private lemma ne_zero_of_mul_add_lt {p : ℕ} {r : ℕ} (hr0 : 0 < r) (hrp : r < p) (k : ℤ) :
    k * (p : ℤ) + (r : ℤ) ≠ 0 := by
  intro heq
  have hkp : k * (p : ℤ) = -(r : ℤ) := by omega
  by_cases hk : 0 ≤ k
  · have : 0 ≤ k * (p : ℤ) := mul_nonneg hk (Int.natCast_nonneg p)
    omega
  · have hk1 : k ≤ -1 := by omega
    have hpz : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    have : k * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
    omega

/-- For every `p ≥ 14`, `gliderStream p` is an oscillator of `Dynamics.conwayLife` of exact
minimal period `p`. -/
theorem isOscillator_gliderStream {p : ℕ} (hp : 14 ≤ p) :
    Dynamics.IsOscillator Dynamics.conwayLife (gliderStream p) p := by
  have h10_0 : gliderStream p (1, 0) = true := by
    rw [gliderStream_def, gliderStreamAt_eq_true_iff]
    exact ⟨0, by simp [singleGlider_apply]⟩
  have h22_0 : gliderStream p (2, 2) = true := by
    rw [gliderStream_def, gliderStreamAt_eq_true_iff]
    exact ⟨0, by simp [singleGlider_apply]⟩
  refine Dynamics.isOscillator_of_prime_dvd_ne ⟨(1, 0), h10_0⟩ (by omega) ?_ ?_
  · rw [conwayLife_iterate_gliderStream hp p, gliderStream_def]
    simpa only [zero_add] using gliderStreamAt_add_period p 0
  · intro q hq hdvd hfix
    have hdiv_pos : 1 ≤ p / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq.pos
    have hdiv_lt : p / q < p := Nat.div_lt_self (by omega) hq.one_lt
    have h10 : gliderStreamAt p (p / q : ℕ) (1, 0) = true := by
      have := congrFun hfix (1, 0)
      rw [conwayLife_iterate_gliderStream hp (p / q)] at this
      exact this ▸ h10_0
    have h22 : gliderStreamAt p (p / q : ℕ) (2, 2) = true := by
      have := congrFun hfix (2, 2)
      rw [conwayLife_iterate_gliderStream hp (p / q)] at this
      exact this ▸ h22_0
    rw [gliderStreamAt_eq_true_iff] at h10 h22
    rcases h10 with ⟨k₁, hk₁⟩
    rcases h22 with ⟨k₂, hk₂⟩
    have hne1 := ne_zero_of_mul_add_lt hdiv_pos hdiv_lt k₁
    have hne2 := ne_zero_of_mul_add_lt hdiv_pos hdiv_lt k₂
    obtain h01 | ⟨hs1_lo, hs1_hi⟩ := singleGlider_1_0_imp hk₁
    · exact absurd h01 hne1
    · obtain h02 | ⟨hs2_lo, hs2_hi⟩ := singleGlider_2_2_imp hk₂
      · exact absurd h02 hne2
      · have hdiff : (k₂ - k₁) * (p : ℤ) =
            (k₂ * p + (p / q : ℕ)) - (k₁ * p + (p / q : ℕ)) := by ring
        have hdiff_range : 0 < (k₂ - k₁) * (p : ℤ) ∧ (k₂ - k₁) * (p : ℤ) ≤ 12 := by omega
        have hk_pos : 1 ≤ k₂ - k₁ := by nlinarith
        have hpz : (14 : ℤ) ≤ p := Int.ofNat_le.mpr hp
        have h14_le : (14 : ℤ) ≤ (k₂ - k₁) * (p : ℤ) := by nlinarith
        omega

/-- Every period `p ≥ 14` is realized by an (infinite) oscillator of `Dynamics.conwayLife` via
an evenly-spaced diagonal glider stream. -/
theorem exists_isOscillator_conwayLife_of_ge {p : ℕ} (hp : 14 ≤ p) :
    ∃ x, Dynamics.IsOscillator Dynamics.conwayLife x p :=
  ⟨gliderStream p, isOscillator_gliderStream hp⟩

/-- For every `p ≥ 14`, `gliderStream p` has infinitely many live cells and is therefore not a
finite pattern. -/
theorem not_isFinitePattern_gliderStream {p : ℕ} (hp : 14 ≤ p) :
    ¬ Dynamics.IsFinitePattern (gliderStream p) := by
  rw [Dynamics.isFinitePattern_def]
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (1 + (m : ℤ) * p, (m : ℤ) * p))
    (fun m₁ m₂ h ↦ ?_) fun m ↦ ?_
  · have h1 : (1 + (m₁ : ℤ) * p) = 1 + (m₂ : ℤ) * p := congrArg Prod.fst h
    have hmul : (m₁ : ℤ) * p = (m₂ : ℤ) * p := add_left_cancel h1
    have hp0 : (p : ℤ) ≠ 0 := by omega
    exact Int.ofNat.inj (mul_right_cancel₀ hp0 hmul)
  · rw [Set.mem_ofPred_eq, gliderStream_def, gliderStreamAt_eq_true_iff]
    refine ⟨4 * (m : ℤ), ?_⟩
    have h4 : (4 * (m : ℤ) * p + 0) / 4 = (m : ℤ) * p := by
      rw [add_zero, mul_assoc]
      exact Int.mul_ediv_cancel_left _ (by decide)
    have hr : (4 * (m : ℤ) * p + 0) % 4 = 0 := by
      rw [add_zero, mul_assoc]
      exact Int.mul_emod_right _ _
    simp only [singleGlider_apply, h4, hr]
    rw [show (1 + (m : ℤ) * p - (m : ℤ) * p, (m : ℤ) * p - (m : ℤ) * p) = (1, 0) from
      Prod.ext (by omega) (by omega)]
    decide

end Papers.arxiv_2312_02799
