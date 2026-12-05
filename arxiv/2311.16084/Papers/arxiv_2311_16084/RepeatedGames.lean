module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Kuklinski, Nick Vogel, "Blind Number
   Sequencing", arXiv:2311.16084, https://arxiv.org/abs/2311.16084. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16084/README.md.
-/

public import Papers.arxiv_2311_16084.BlindGame
public import Papers.arxiv_2311_16084.EqualSpacing
public import Papers.arxiv_2311_16084.RiskTolerant
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Blind Number Sequencing: Repeated Games and Expected Draws Until Win

Formalizes strategy comparisons, turn-by-turn sequential game execution (`playStep`, `playPrefix`,
`eliminationTurn`, `singleGameDraws`), equivalence between winning and surviving all `n` turns,
measurability of elimination turns, the conditional elimination-turn law, the geometric law of the
first win in i.i.d. repeated play, exact expected total draws until win, and the counterexample to
the Section 5 sign error in Kuklinski and Vogel, *Blind Number Sequencing* (`arXiv:2311.16084`).

## Main declarations

`esWinProb_two_eq_optimalWinProb`, `esWinProb_three_lt_optimalWinProb_three`,
`esWinProb_lt_optimalWinProb`, `winProb_lt_one_of_two_le`, `playStep`, `playPrefix`,
`eliminationTurn`, `singleGameDraws`, `glueState`, `blindSequenceWin_iff_eliminationTurn_eq_none`,
`measurable_eliminationTurn`, `measurable_singleGameDraws`, `elimTurnMeasure`, `elimTurnProb`,
`elimTurnExpectation`, `isProbabilityMeasure_elimTurnMeasure`, `repeatedGamesMeasure`,
`firstWinGame`, `ae_exists_win`, `hasLaw_firstWinGame`, `totalDrawsUntilWin`,
`expected_totalDrawsUntilWin`, `elimTurnExpectation_two`, `section5_formula_counterexample`.

## Source correspondence & errata

`main.tex` (Section 4, lines 82–105; Section 5, lines 196–207).
See `section5_formula_counterexample` and `README.md#formalization-notes` for the Section 5
expected-draws sign error (`+ 1` instead of `- 1`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2311_16084

/-! ### Strategy Comparison and Sub-Unity -/

/-- Equal spacing matches the optimal win probability at `n = 2`. -/
theorem esWinProb_two_eq_optimalWinProb : esWinProb 2 = optimalWinProb 2 := by
  rw [esWinProb_two, optimalWinProb_two]

/-- Equal spacing is strictly suboptimal at `n = 3`. -/
theorem esWinProb_three_lt_optimalWinProb_three : esWinProb 3 < optimalWinProb 3 := by
  rw [esWinProb_three, optimalWinProb_three]; norm_num

/-- Equal spacing is strictly suboptimal for every `n ≥ 3`. -/
theorem esWinProb_lt_optimalWinProb {n : ℕ} (hn : 3 ≤ n) :
    esWinProb n < optimalWinProb n := by
  rw [esWinProb_def, equalSpacingStrategy_def]
  exact winProb_lt_optimalWinProb_of_three equalSpacingCutoffStrategy
    (by simpa only [← equalSpacingStrategy_def, ← esWinProb_def] using
      esWinProb_three_lt_optimalWinProb_three) hn

/-- Every measurable strategy has win probability strictly less than `1` for `n ≥ 2`. -/
theorem winProb_lt_one_of_two_le {n : ℕ} (hn : 2 ≤ n) (σ : BlindStrategy) :
    winProb n σ < 1 :=
  ((winProb_le_optimalWinProb n σ).trans (optimalWinProb_antitone hn)).trans_lt
    (by rw [optimalWinProb_two]; norm_num)

/-! ### Turn-by-Turn Sequential Game Execution -/

private lemma placedCount_eq_card_placedSet {n : ℕ} (v : PartialState n) :
    placedCount v = (placedSet v).card := by
  have him : Finset.univ.image (placedPos v) = placedSet v := Finset.coe_injective <| by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_placedPos]
  rw [← him, Finset.card_image_of_injective _ (placedPos v).injective, Finset.card_univ,
    Fintype.card_fin]
private lemma placedCount_insertSlot {n : ℕ} (v : PartialState n) {k : Fin n} {x : ℝ}
    (hkx : CanInsert v k x) : placedCount (insertSlot v k x hkx) = placedCount v + 1 := by
  have hset : placedSet (insertSlot v k x hkx) = insert k (placedSet v) := by
    ext j; simp only [mem_placedSet_iff, insertSlot_entries, Finset.mem_insert]
    by_cases hjk : j = k <;> simp [hjk]
  have hk_not : k ∉ placedSet v := by
    rw [mem_placedSet_iff, ((canInsert_iff v k x).1 hkx).1]; simp
  rw [placedCount_eq_card_placedSet, hset, Finset.card_insert_of_notMem hk_not,
    ← placedCount_eq_card_placedSet]
private def stepU {n : ℕ} (v : PartialState n) (i : Fin (placedCount v + 1)) (x : ℝ) : ℝ :=
  (x - binBoundaries v i.castSucc) / (binBoundaries v i.succ - binBoundaries v i.castSucc)
private def stepSlot (σ : BlindStrategy) {n : ℕ} (v : PartialState n)
    (i : Fin (placedCount v + 1)) (hbin : 0 < binSizes v i) (x : ℝ) : Fin n :=
  ⟨binLoIdx v i + (σ.slot (binSizes v i - 1) (stepU v i x) : ℕ), by
    have := (σ.slot (binSizes v i - 1) (stepU v i x)).isLt
    have := binHiIdx_le_n v i; have := binSizes_def v i; omega⟩
private lemma stepSlot_congr (σ : BlindStrategy) {n : ℕ} (v : PartialState n)
    {i j : Fin (placedCount v + 1)} (hij : i = j) (hi : 0 < binSizes v i)
    (hj : 0 < binSizes v j) (x : ℝ) : stepSlot σ v i hi x = stepSlot σ v j hj x := by
  subst hij; rfl
private lemma stepSlot_inBin (σ : BlindStrategy) {n : ℕ} (v : PartialState n)
    (i : Fin (placedCount v + 1)) (hbin : 0 < binSizes v i) (x : ℝ) :
    InBin v i (stepSlot σ v i hbin x) := by
  rw [inBin_iff]; dsimp only [stepSlot]
  have := (σ.slot (binSizes v i - 1) (stepU v i x)).isLt
  have := binSizes_def v i; omega

/-- Single sequential turn step of the blind sequencing game: inserts `x` into the unique active
open bin containing it using `σ`, or returns `none`. -/
def playStep (σ : BlindStrategy) {n : ℕ} (v : PartialState n) (x : ℝ) :
    Option (PartialState n) :=
  let _ := Classical.propDecidable
  if h : ∃ i : Fin (placedCount v + 1),
      x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧ 0 < binSizes v i then
    let i := Classical.choose h
    let hi := Classical.choose_spec h
    some (insertSlot v (stepSlot σ v i hi.2 x) x
      ((canInsert_iff_inBin v (stepSlot_inBin σ v i hi.2 x) x).2 hi.1))
  else none
private lemma playStep_eq_none_iff (σ : BlindStrategy) {n : ℕ} (v : PartialState n) (x : ℝ) :
    playStep σ v x = none ↔ ¬ ∃ i : Fin (placedCount v + 1),
      x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧ 0 < binSizes v i := by
  classical
  dsimp only [playStep]; split_ifs with h
  · exact iff_of_false not_false (not_not.2 h)
  · exact iff_of_true rfl h

theorem playStep_eq_some_of_mem {σ : BlindStrategy} {n : ℕ} {v : PartialState n} {x : ℝ}
    {i : Fin (placedCount v + 1)} (hbin : 0 < binSizes v i)
    (hx : x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ)) :
    let m := binSizes v i - 1
    let u := (x - binBoundaries v i.castSucc) /
      (binBoundaries v i.succ - binBoundaries v i.castSucc)
    let k : Fin n := ⟨binLoIdx v i + (σ.slot m u : ℕ), by
      have hlt := (σ.slot m u).isLt; have hhi := binHiIdx_le_n v i
      have hsz := binSizes_def v i; omega⟩
    ∃ hkx : CanInsert v k x, playStep σ v x = some (insertSlot v k x hkx) := by
  classical
  have hex : ∃ j : Fin (placedCount v + 1),
      x ∈ Ioo (binBoundaries v j.castSucc) (binBoundaries v j.succ) ∧ 0 < binSizes v j :=
    ⟨i, hx, hbin⟩
  have hj_eq : Classical.choose hex = i := by_contra fun hne ↦ Set.disjoint_left.1
    (Order.pairwiseDisjoint_Ioo_castSucc_succ
      (isStrictIntervalSubdivision_binBoundaries v).isIntervalSubdivision.monotone
      trivial trivial hne) (Classical.choose_spec hex).1 hx
  intro m u k; have hk_eq : stepSlot σ v i hbin x = k := rfl
  refine ⟨(canInsert_iff_inBin v (hk_eq ▸ stepSlot_inBin σ v i hbin x) x).2 hx, ?_⟩
  dsimp only [playStep]; rw [dite_eq_left hex]; congr 1; apply PartialState.ext; funext a
  simp only [insertSlot_entries, stepSlot_congr σ v hj_eq _ hbin, hk_eq]

theorem playStep_eq_some_iff (σ : BlindStrategy) {n : ℕ} (v : PartialState n) (x : ℝ)
    (v' : PartialState n) :
    playStep σ v x = some v' ↔
      ∃ (i : Fin (placedCount v + 1)) (hbin : 0 < binSizes v i),
        x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧
        let m := binSizes v i - 1
        let u := (x - binBoundaries v i.castSucc) /
          (binBoundaries v i.succ - binBoundaries v i.castSucc)
        let k : Fin n := ⟨binLoIdx v i + (σ.slot m u : ℕ), by
          have := (σ.slot m u).isLt; have := binHiIdx_le_n v i
          have := binSizes_def v i; omega⟩
        ∃ hkx : CanInsert v k x, v' = insertSlot v k x hkx := by
  refine ⟨fun hstep ↦ by_contra fun hno ↦ ?_, fun ⟨i, hbin, hx, hkx, hv'⟩ ↦ ?_⟩
  · have hex : ∃ i : Fin (placedCount v + 1),
        x ∈ Ioo (binBoundaries v i.castSucc) (binBoundaries v i.succ) ∧ 0 < binSizes v i :=
      by_contra fun hnone ↦ by rw [(playStep_eq_none_iff σ v x).2 hnone] at hstep; cases hstep
    obtain ⟨i, hx, hbin⟩ := hex; obtain ⟨hkx, hs⟩ := playStep_eq_some_of_mem (σ := σ) hbin hx
    rw [hs] at hstep; exact hno ⟨i, hbin, hx, hkx, (Option.some.inj hstep).symm⟩
  · rw [hv']; exact (playStep_eq_some_of_mem (σ := σ) hbin hx).2

/-- Result of folding `playStep` across the first `t` turns of an `n`-element input `x`. -/
def playPrefix (σ : BlindStrategy) {n : ℕ} (x : Fin n → ℝ) : ℕ → Option (PartialState n)
  | 0 => some (emptyPartialState n)
  | t + 1 =>
    if ht : t < n then (playPrefix σ x t).bind (fun v ↦ playStep σ v (x ⟨t, ht⟩))
    else none
@[simp] theorem playPrefix_zero (σ : BlindStrategy) {n : ℕ} (x : Fin n → ℝ) :
    playPrefix σ x 0 = some (emptyPartialState n) := by rfl
theorem playPrefix_succ (σ : BlindStrategy) {n : ℕ} (x : Fin n → ℝ) {t : ℕ} (ht : t < n) :
    playPrefix σ x (t + 1) = (playPrefix σ x t).bind (fun v ↦ playStep σ v (x ⟨t, ht⟩)) := by
  rw [playPrefix]; simp [ht]
private lemma playPrefix_eq_none_of_le {σ : BlindStrategy} {n : ℕ} {x : Fin n → ℝ}
    {s t : ℕ} (hst : s ≤ t) (hs : playPrefix σ x s = none) : playPrefix σ x t = none := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ t _ ih => rw [playPrefix]; split_ifs <;> [simp [ih]; rfl]

/-- The first 0-based turn `t : Fin n` at which `playPrefix σ x (t + 1) = none`, or `none` if
all `n` turns succeed. -/
def eliminationTurn {n : ℕ} (σ : BlindStrategy) (x : Fin n → ℝ) : Option (Fin n) :=
  let _ := Classical.propDecidable
  if h : ∃ t : Fin n, playPrefix σ x ((t : ℕ) + 1) = none then
    some (Fin.find (fun t : Fin n ↦ playPrefix σ x ((t : ℕ) + 1) = none) h)
  else none

theorem eliminationTurn_eq_none_iff {n : ℕ} (σ : BlindStrategy) (x : Fin n → ℝ) :
    eliminationTurn σ x = none ↔ ∀ t : Fin n, playPrefix σ x ((t : ℕ) + 1) ≠ none := by
  classical
  dsimp only [eliminationTurn]; split_ifs with h
  · exact iff_of_false not_false fun h' ↦ h.elim fun t ht ↦ h' t ht
  · exact iff_of_true rfl fun t ht ↦ h ⟨t, ht⟩

theorem eliminationTurn_eq_none_iff_isSome {n : ℕ} (σ : BlindStrategy) (x : Fin n → ℝ) :
    eliminationTurn σ x = none ↔ (playPrefix σ x n).isSome := by
  rw [eliminationTurn_eq_none_iff]; rcases n with _ | m
  · simp [playPrefix_zero]
  · exact ⟨fun h ↦ by simpa [Option.isSome_iff_ne_none] using h (Fin.last m), fun h t ht ↦ by
      rw [playPrefix_eq_none_of_le (Nat.succ_le_of_lt t.isLt) ht] at h; simp at h⟩

theorem eliminationTurn_eq_some_iff {n : ℕ} (σ : BlindStrategy) (x : Fin n → ℝ) (t : Fin n) :
    eliminationTurn σ x = some t ↔
      playPrefix σ x ((t : ℕ) + 1) = none ∧
        ∀ s : Fin n, s < t → playPrefix σ x ((s : ℕ) + 1) ≠ none := by
  let _ := Classical.propDecidable
  dsimp only [eliminationTurn]; split_ifs with h
  · rw [Option.some.injEq, Fin.find_eq_iff]
  · exact iff_of_false (fun h' ↦ nomatch h') fun ⟨ht, _⟩ ↦ h ⟨t, ht⟩

/-- Total number of random elements drawn in a single game (`n` if won, else `t + 1` where
`t` is the 0-based elimination turn). -/
def singleGameDraws {n : ℕ} (σ : BlindStrategy) (x : Fin n → ℝ) : ℕ :=
  match eliminationTurn σ x with
  | none => n
  | some t => (t : ℕ) + 1
@[simp] theorem singleGameDraws_of_none {n : ℕ} {σ : BlindStrategy} {x : Fin n → ℝ}
    (h : eliminationTurn σ x = none) : singleGameDraws σ x = n := by simp [singleGameDraws, h]
@[simp] theorem singleGameDraws_of_some {n : ℕ} {σ : BlindStrategy} {x : Fin n → ℝ} {t : Fin n}
    (h : eliminationTurn σ x = some t) : singleGameDraws σ x = (t : ℕ) + 1 := by
  simp [singleGameDraws, h]
theorem singleGameDraws_le (n : ℕ) (σ : BlindStrategy) (x : Fin n → ℝ) :
    singleGameDraws σ x ≤ n := by cases h : eliminationTurn σ x <;> simp [h]

/-! ### Recursive Decomposition via `glueState` and Equivalence Theorem -/

private def PartialState.cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : PartialState n₁) :
    PartialState n₂ where
  entries i := v.entries (i.cast h.symm)
  entries_mem_Ioo hi := v.entries_mem_Ioo hi
  entries_strictMono hij ha hb := v.entries_strictMono (Fin.lt_def.2 (Fin.lt_def.1 hij)) ha hb
private lemma PartialState.cast_rfl {n : ℕ} (v : PartialState n) : v.cast rfl = v := by
  apply PartialState.ext; funext i; rfl
private lemma playStep_cast (σ : BlindStrategy) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (v : PartialState n₁) (y : ℝ) :
    playStep σ (v.cast h) y = (playStep σ v y).map (PartialState.cast h) := by
  subst h; cases hstep : playStep σ v y <;> simp [PartialState.cast_rfl, hstep]

/-- Glues `vL : PartialState n₁` (rescaled to `(0, x₀)`), pivot `x₀ ∈ (0, 1)` at slot `n₁`, and
`vR : PartialState n₂` (rescaled to `(x₀, 1)`) into `PartialState (n₁ + 1 + n₂)`. -/
def glueState {n₁ n₂ : ℕ} (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (vL : PartialState n₁) (vR : PartialState n₂) : PartialState (n₁ + 1 + n₂) where
  entries a :=
    if h1 : (a : ℕ) < n₁ then (vL.entries ⟨a, h1⟩).map (fun z ↦ x₀ * z)
    else if h2 : (a : ℕ) = n₁ then some x₀
    else (vR.entries ⟨(a : ℕ) - (n₁ + 1), by omega⟩).map (fun z ↦ x₀ + (1 - x₀) * z)
  entries_mem_Ioo {a z} ha := by
    have h1x : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
    split_ifs at ha with h1 h2
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ha; have hm := vL.entries_mem_Ioo hu
      exact ⟨mul_pos hx₀.1 hm.1, (mul_lt_mul_of_pos_left hm.2 hx₀.1).trans (by linarith [hx₀.2])⟩
    · exact Option.some.inj ha ▸ hx₀
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ha; have hm := vR.entries_mem_Ioo hu
      exact ⟨by nlinarith [hx₀.1, hm.1], by nlinarith [hm.2, h1x]⟩
  entries_strictMono {a b x y} hab hx hy := by
    have h1x : 0 < 1 - x₀ := sub_pos.mpr hx₀.2; have hlt := Fin.lt_def.1 hab
    split_ifs at hx with ha1 ha2 <;> split_ifs at hy with hb1 hb2 <;> try (exfalso; omega)
    all_goals simp only [Option.map_eq_some_iff, Option.some.injEq] at hx hy
    · obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨w, hw, rfl⟩ := hy
      exact mul_lt_mul_of_pos_left (vL.entries_strictMono hab hu hw) hx₀.1
    · obtain ⟨u, hu, rfl⟩ := hx; nlinarith [hy, hx₀.1, (vL.entries_mem_Ioo hu).2]
    · obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨w, hw, rfl⟩ := hy
      nlinarith [hx₀.1, (vL.entries_mem_Ioo hu).2, (vR.entries_mem_Ioo hw).1]
    · obtain ⟨w, hw, rfl⟩ := hy; nlinarith [hx, (vR.entries_mem_Ioo hw).1, h1x]
    · obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨w, hw, rfl⟩ := hy
      have := vR.entries_strictMono (Fin.lt_def.2 (by dsimp; omega) :
        (⟨(a : ℕ) - (n₁ + 1), by omega⟩ : Fin n₂) < ⟨(b : ℕ) - (n₁ + 1), by omega⟩) hu hw
      nlinarith [h1x]
@[simp] theorem glueState_entries_left {n₁ n₂ : ℕ} (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (vL : PartialState n₁) (vR : PartialState n₂) {a : Fin (n₁ + 1 + n₂)} (ha : (a : ℕ) < n₁) :
    (glueState x₀ hx₀ vL vR).entries a = (vL.entries ⟨a, ha⟩).map (fun z ↦ x₀ * z) :=
  dite_eq_left ha
@[simp] theorem glueState_entries_mid {n₁ n₂ : ℕ} (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (vL : PartialState n₁) (vR : PartialState n₂) :
    (glueState x₀ hx₀ vL vR).entries ⟨n₁, by omega⟩ = some x₀ := by
  dsimp only [glueState]; rw [dite_eq_right (lt_irrefl n₁), dite_eq_left rfl]
@[simp] theorem glueState_entries_right {n₁ n₂ : ℕ} (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (vL : PartialState n₁) (vR : PartialState n₂) {a : Fin (n₁ + 1 + n₂)} (ha : n₁ < (a : ℕ)) :
    (glueState x₀ hx₀ vL vR).entries a =
      (vR.entries ⟨(a : ℕ) - (n₁ + 1), by omega⟩).map (fun z ↦ x₀ + (1 - x₀) * z) := by
  dsimp only [glueState]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
private lemma placedPos_eq_of_image_strictMono {n k : ℕ} {v : PartialState n} {f : Fin k → Fin n}
    (hf : StrictMono f) (him : Finset.univ.image f = placedSet v) :
    ∃ hc : placedCount v = k, ∀ u : Fin k, placedPos v ⟨u.1, by omega⟩ = f u := by
  have hc : placedCount v = k := by
    rw [placedCount_eq_card_placedSet, ← him, Finset.card_image_of_injective _ hf.injective,
      Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.orderEmbOfFin_unique (placedCount_eq_card_placedSet v).symm
    (placedPos_mem v) (placedPos v).strictMono
  have h2 := Finset.orderEmbOfFin_unique ((placedCount_eq_card_placedSet v).symm.trans hc)
    (fun j ↦ him ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)) hf
  exact ⟨hc, fun u ↦ by
    rw [congrFun h1 ⟨u.1, by omega⟩, congrFun h2 u]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl⟩
private def gluePos {n₁ n₂ : ℕ} (vL : PartialState n₁) (vR : PartialState n₂)
    (u : Fin (placedCount vL + 1 + placedCount vR)) : Fin (n₁ + 1 + n₂) :=
  if h1 : (u : ℕ) < placedCount vL then
    ⟨(placedPos vL ⟨u, h1⟩ : ℕ), by have := (placedPos vL ⟨u, h1⟩).isLt; omega⟩
  else if h2 : (u : ℕ) = placedCount vL then ⟨n₁, by omega⟩
  else ⟨n₁ + 1 + (placedPos vR ⟨(u : ℕ) - (placedCount vL + 1), by omega⟩ : ℕ), by
    have := (placedPos vR ⟨(u : ℕ) - (placedCount vL + 1), by omega⟩).isLt; omega⟩

private lemma gluePos_left {n₁ n₂ : ℕ} (vL : PartialState n₁) (vR : PartialState n₂)
    (t : Fin (placedCount vL)) : gluePos vL vR ⟨(t : ℕ), by omega⟩ =
      ⟨(placedPos vL t : ℕ), by have := (placedPos vL t).isLt; omega⟩ := dite_eq_left t.isLt
private lemma gluePos_mid {n₁ n₂ : ℕ} (vL : PartialState n₁) (vR : PartialState n₂) :
    gluePos vL vR ⟨placedCount vL, by omega⟩ = ⟨n₁, by omega⟩ := by
  dsimp only [gluePos]; rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
private lemma gluePos_right {n₁ n₂ : ℕ} (vL : PartialState n₁) (vR : PartialState n₂)
    (s : Fin (placedCount vR)) :
    gluePos vL vR ⟨placedCount vL + 1 + (s : ℕ), by have := s.isLt; omega⟩ =
      ⟨n₁ + 1 + (placedPos vR s : ℕ), by have := (placedPos vR s).isLt; omega⟩ := by
  dsimp only [gluePos]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact Fin.ext (congrArg (fun k : Fin (placedCount vR) ↦ n₁ + 1 + (placedPos vR k : ℕ))
    (Fin.ext (by simp)))
private def gL {k c₁ c₂ c : ℕ} (_ : c = c₁ + 1 + c₂) (i : Fin (c₁ + k)) : Fin (c + k) :=
  ⟨i.1, by omega⟩
private def gR {k c₁ c₂ c : ℕ} (_ : c = c₁ + 1 + c₂) (j : Fin (c₂ + k)) : Fin (c + k) :=
  ⟨c₁ + 1 + j.1, by omega⟩
private lemma gL_castSucc {c₁ c₂ c : ℕ} (h : c = c₁ + 1 + c₂) (i : Fin (c₁ + 1)) :
    (gL h i).castSucc = gL (k := 2) h i.castSucc := rfl
private lemma gL_succ {c₁ c₂ c : ℕ} (h : c = c₁ + 1 + c₂) (i : Fin (c₁ + 1)) :
    (gL h i).succ = gL (k := 2) h i.succ := rfl
private lemma gR_castSucc {c₁ c₂ c : ℕ} (h : c = c₁ + 1 + c₂) (j : Fin (c₂ + 1)) :
    (gR h j).castSucc = gR (k := 2) h j.castSucc := rfl
private lemma gR_succ {c₁ c₂ c : ℕ} (h : c = c₁ + 1 + c₂) (j : Fin (c₂ + 1)) :
    (gR h j).succ = gR (k := 2) h j.succ := Fin.ext (by dsimp [gR]; omega)
private lemma glueState_structure {n₁ n₂ : ℕ} (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (vL : PartialState n₁) (vR : PartialState n₂) :
    let v := glueState x₀ hx₀ vL vR; let c₁ := placedCount vL; let c₂ := placedCount vR
    ∃ hcard : placedCount v = c₁ + 1 + c₂,
      (∀ j : Fin (c₁ + 2), binBoundaries v (gL hcard j) = x₀ * binBoundaries vL j) ∧
      (∀ j : Fin (c₂ + 2), binBoundaries v (gR hcard j) = x₀ + (1 - x₀) * binBoundaries vR j) ∧
      (∀ i : Fin (c₁ + 1), binLoIdx v (gL hcard i) = binLoIdx vL i ∧
        binHiIdx v (gL hcard i) = binHiIdx vL i ∧ binSizes v (gL hcard i) = binSizes vL i) ∧
      (∀ j : Fin (c₂ + 1), binLoIdx v (gR hcard j) = n₁ + 1 + binLoIdx vR j ∧
        binHiIdx v (gR hcard j) = n₁ + 1 + binHiIdx vR j ∧
        binSizes v (gR hcard j) = binSizes vR j) := by
  intro v c₁ c₂
  have hg_mono : StrictMono (gluePos vL vR) := by
    intro u w huw; rw [Fin.lt_def] at huw ⊢; dsimp only [gluePos]
    split_ifs <;> dsimp <;> try omega
    · exact (placedPos vL).strictMono (Fin.lt_def.2 huw)
    · exact Nat.add_lt_add_left ((placedPos vR).strictMono (Fin.lt_def.2 (by dsimp; omega))) _
  have hg_im : Finset.univ.image (gluePos vL vR) = placedSet v := by
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_placedSet_iff]
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro ⟨u, rfl⟩; dsimp only [gluePos]; split_ifs with hu1 hu2
      · rw [glueState_entries_left x₀ hx₀ vL vR (by exact (placedPos vL ⟨u, hu1⟩).isLt)]
        simp [entries_placedPos]
      · rw [glueState_entries_mid]; rfl
      · rw [glueState_entries_right x₀ hx₀ vL vR (by dsimp; omega)]
        simp only [Nat.add_sub_cancel_left, Fin.eta, entries_placedPos]; rfl
    · rcases lt_trichotomy (a : ℕ) n₁ with ha1 | ha2 | ha3
      · rw [glueState_entries_left x₀ hx₀ vL vR ha1, Option.isSome_map,
          ← mem_placedSet_iff, ← Finset.mem_coe, ← range_placedPos] at ha
        obtain ⟨u, hu⟩ := ha
        exact ⟨⟨u.1, by omega⟩, by rw [gluePos_left]; exact Fin.ext (by simp [hu])⟩
      · exact ⟨⟨c₁, by omega⟩, by rw [gluePos_mid]; exact Fin.ext ha2.symm⟩
      · rw [glueState_entries_right x₀ hx₀ vL vR ha3, Option.isSome_map,
          ← mem_placedSet_iff, ← Finset.mem_coe, ← range_placedPos] at ha
        obtain ⟨w, hw⟩ := ha; exact ⟨⟨c₁ + 1 + w.1, by have := w.isLt; omega⟩, by
          rw [gluePos_right]; exact Fin.ext (by dsimp; rw [hw]; dsimp; omega)⟩
  obtain ⟨hcard, hpos'⟩ := placedPos_eq_of_image_strictMono hg_mono hg_im
  let iL (t : Fin c₁) : Fin (placedCount v) := ⟨t.1, by omega⟩
  let iM : Fin (placedCount v) := ⟨c₁, by omega⟩
  let iR (s : Fin c₂) : Fin (placedCount v) := ⟨c₁ + 1 + s.1, by have := s.isLt; omega⟩
  have hposL (t : Fin c₁) : placedPos v (iL t) =
      ⟨(placedPos vL t : ℕ), by have := (placedPos vL t).isLt; omega⟩ :=
    (hpos' ⟨t.1, by omega⟩).trans (gluePos_left vL vR t)
  have hposM : placedPos v iM = ⟨n₁, by omega⟩ := (hpos' ⟨c₁, by omega⟩).trans (gluePos_mid vL vR)
  have hposR (s : Fin c₂) : placedPos v (iR s) =
      ⟨n₁ + 1 + (placedPos vR s : ℕ), by have := (placedPos vR s).isLt; omega⟩ :=
    (hpos' ⟨c₁ + 1 + s.1, by have := s.isLt; omega⟩).trans (gluePos_right vL vR s)
  have hval_left (t : Fin c₁) : placedVal v (iL t) = x₀ * placedVal vL t := by
    have h := (entries_placedPos v (iL t)).symm
    rw [hposL t, glueState_entries_left x₀ hx₀ vL vR (by exact (placedPos vL t).isLt),
      entries_placedPos vL t, Option.map_some, Option.some.injEq] at h; exact h
  have hval_mid : placedVal v iM = x₀ := by
    have h := (entries_placedPos v iM).symm
    rw [hposM, glueState_entries_mid, Option.some.injEq] at h; exact h
  have hval_right (s : Fin c₂) : placedVal v (iR s) = x₀ + (1 - x₀) * placedVal vR s := by
    have h := (entries_placedPos v (iR s)).symm
    rw [hposR s, glueState_entries_right x₀ hx₀ vL vR
      (by omega : n₁ < n₁ + 1 + (placedPos vR s : ℕ))] at h
    simp only [Nat.add_sub_cancel_left, Fin.eta, entries_placedPos,
      Option.map_some, Option.some.injEq] at h; exact h
  refine ⟨hcard, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · cases j using Fin.cases with
    | zero => change binBoundaries v 0 = _; simp
    | succ a =>
      rcases Fin.eq_castSucc_or_eq_last a with ⟨t, rfl⟩ | rfl
      · change binBoundaries v (iL t).castSucc.succ = _; simp [hval_left t]
      · change binBoundaries v iM.castSucc.succ = _; simp [c₁, hval_mid]
  · cases j using Fin.cases with
    | zero => change binBoundaries v iM.castSucc.succ = _; simp [hval_mid]
    | succ a =>
      rcases Fin.eq_castSucc_or_eq_last a with ⟨s, rfl⟩ | rfl
      · change binBoundaries v (iR s).castSucc.succ = _; simp [hval_right s]
      · rw [show gR (k := 2) hcard (Fin.last c₂).succ = Fin.last (placedCount v + 1) from
          Fin.ext (by dsimp [gR]; omega)]; simp [c₂]
  · have hlo : binLoIdx v (gL hcard i) = binLoIdx vL i := by
      cases i using Fin.cases with
      | zero => change binLoIdx v 0 = _; simp
      | succ t => change binLoIdx v (iL t).succ = _; simp [hposL t]
    have hhi : binHiIdx v (gL hcard i) = binHiIdx vL i := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨t, rfl⟩ | rfl
      · change binHiIdx v (iL t).castSucc = _; simp [hposL t]
      · change binHiIdx v iM.castSucc = _; simp [c₁, hposM]
    exact ⟨hlo, hhi, by rw [binSizes_def, binSizes_def, hlo, hhi]⟩
  · have hlo : binLoIdx v (gR hcard j) = n₁ + 1 + binLoIdx vR j := by
      cases j using Fin.cases with
      | zero => change binLoIdx v iM.succ = _; simp [hposM]
      | succ s => change binLoIdx v (iR s).succ = _; simp [hposR s]; omega
    have hhi : binHiIdx v (gR hcard j) = n₁ + 1 + binHiIdx vR j := by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨s, rfl⟩ | rfl
      · change binHiIdx v (iR s).castSucc = _; simp [hposR s]
      · rw [show gR hcard (Fin.last c₂) = Fin.last (placedCount v) from
          Fin.ext (by dsimp [gR]; omega)]; simp [c₂]
    exact ⟨hlo, hhi, by rw [binSizes_def, binSizes_def, hlo, hhi]; omega⟩
private lemma playStep_glueState_of_lt (σ : BlindStrategy) {n₁ n₂ : ℕ}
    (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (vL : PartialState n₁) (vR : PartialState n₂)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) x₀) :
    playStep σ (glueState x₀ hx₀ vL vR) y =
      (playStep σ vL (y / x₀)).map (fun vL' ↦ glueState x₀ hx₀ vL' vR) := by
  set v := glueState x₀ hx₀ vL vR
  obtain ⟨hcard, hbdL, hbdR, hL, _⟩ := glueState_structure x₀ hx₀ vL vR
  have hy_div (i : Fin (placedCount vL + 1)) :
      y ∈ Ioo (binBoundaries v (gL hcard i).castSucc) (binBoundaries v (gL hcard i).succ) ↔
        y / x₀ ∈ Ioo (binBoundaries vL i.castSucc) (binBoundaries vL i.succ) := by
    rw [gL_castSucc, gL_succ, hbdL, hbdL, mem_Ioo, mem_Ioo, lt_div_iff₀' hx₀.1,
      div_lt_iff₀' hx₀.1]
  by_cases hL_step : ∃ i : Fin (placedCount vL + 1),
      y / x₀ ∈ Ioo (binBoundaries vL i.castSucc) (binBoundaries vL i.succ) ∧ 0 < binSizes vL i
  · obtain ⟨i, hyi, hbini⟩ := hL_step
    have hbin_v : 0 < binSizes v (gL hcard i) := (hL i).2.2.symm ▸ hbini
    obtain ⟨hkL, hsL⟩ := playStep_eq_some_of_mem (σ := σ) hbini hyi
    obtain ⟨hkV, hsV⟩ := playStep_eq_some_of_mem (σ := σ) hbin_v ((hy_div i).2 hyi)
    rw [hsL, hsV, Option.map_some]; congr 1; apply PartialState.ext; funext a
    have hu_eq : (y - binBoundaries v (gL hcard i).castSucc) /
        (binBoundaries v (gL hcard i).succ - binBoundaries v (gL hcard i).castSucc) =
        (y / x₀ - binBoundaries vL i.castSucc) /
        (binBoundaries vL i.succ - binBoundaries vL i.castSucc) := by
      have hne := hx₀.1.ne'
      rw [gL_castSucc, gL_succ, hbdL, hbdL,
        show y - x₀ * binBoundaries vL i.castSucc =
          x₀ * (y / x₀ - binBoundaries vL i.castSucc) by field_simp [hne],
        ← mul_sub, mul_div_mul_left _ _ hne]
    set kL : Fin n₁ := stepSlot σ vL i hbini (y / x₀)
    set kV : Fin (n₁ + 1 + n₂) := stepSlot σ v (gL hcard i) hbin_v y
    have hkV_eq : kV = ⟨(kL : ℕ), by have := kL.isLt; omega⟩ := Fin.ext (by
      dsimp only [kV, kL, stepSlot, stepU]; rw [(hL i).1, (hL i).2.2, hu_eq])
    rw [insertSlot_entries]; change (if a = kV then some y else v.entries a) = _; rw [hkV_eq]
    rcases lt_trichotomy (a : ℕ) n₁ with ha1 | ha2 | ha3
    · simp only [v, insertSlot_entries, glueState_entries_left _ _ _ _ ha1]
      change _ = (if (⟨(a : ℕ), ha1⟩ : Fin n₁) = kL then some (y / x₀) else
        vL.entries ⟨a, ha1⟩).map (fun z ↦ x₀ * z)
      by_cases h1 : (a : ℕ) = (kL : ℕ)
      · simp [Fin.ext_iff, h1, mul_div_cancel₀ _ hx₀.1.ne']
      · simp [Fin.ext_iff, h1]
    · rw [show a = ⟨n₁, by omega⟩ from Fin.ext ha2]
      simp [v, Fin.ext_iff, kL.isLt.ne']
    · have hne : a ≠ ⟨(kL : ℕ), by have := kL.isLt; omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [v, ha3, hne]
  · rw [(playStep_eq_none_iff σ vL (y / x₀)).2 hL_step, Option.map_none, playStep_eq_none_iff]
    rintro ⟨a, hya, _⟩; by_cases ha1 : (a : ℕ) < placedCount vL + 1
    · exact hL_step ⟨⟨a, ha1⟩, (hy_div ⟨a, ha1⟩).1 hya, by rwa [← (hL ⟨a, ha1⟩).2.2]⟩
    · let j : Fin (placedCount vR + 1) :=
        ⟨(a : ℕ) - (placedCount vL + 1),
          by have := a.isLt.trans_eq (congrArg (· + 1) hcard); omega⟩
      rw [show a.castSucc = gR (k := 2) hcard j.castSucc from Fin.ext (by dsimp [gR, j]; omega),
        hbdR j.castSucc] at hya
      have h0 := ((isStrictIntervalSubdivision_binBoundaries vR).isIntervalSubdivision.mem_Icc
        j.castSucc).1
      have h1x : 0 < 1 - x₀ := sub_pos.mpr hx₀.2; nlinarith [hy.2, hya.1]
private lemma playStep_glueState_of_gt (σ : BlindStrategy) {n₁ n₂ : ℕ}
    (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (vL : PartialState n₁) (vR : PartialState n₂)
    {y : ℝ} (hy : y ∈ Ioo x₀ 1) :
    playStep σ (glueState x₀ hx₀ vL vR) y =
      (playStep σ vR ((y - x₀) / (1 - x₀))).map (fun vR' ↦ glueState x₀ hx₀ vL vR') := by
  set v := glueState x₀ hx₀ vL vR
  obtain ⟨hcard, hbdL, hbdR, _, hR⟩ := glueState_structure x₀ hx₀ vL vR
  have h1x : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
  have hy_div (j : Fin (placedCount vR + 1)) :
      y ∈ Ioo (binBoundaries v (gR hcard j).castSucc) (binBoundaries v (gR hcard j).succ) ↔
        (y - x₀) / (1 - x₀) ∈ Ioo (binBoundaries vR j.castSucc) (binBoundaries vR j.succ) := by
    rw [gR_castSucc, gR_succ, hbdR, hbdR, mem_Ioo, mem_Ioo, lt_div_iff₀' h1x, div_lt_iff₀' h1x,
      lt_sub_iff_add_lt', sub_lt_iff_lt_add']
  by_cases hR_step : ∃ j : Fin (placedCount vR + 1),
      (y - x₀) / (1 - x₀) ∈ Ioo (binBoundaries vR j.castSucc) (binBoundaries vR j.succ) ∧
      0 < binSizes vR j
  · obtain ⟨j, hyj, hbinj⟩ := hR_step
    have hbin_v : 0 < binSizes v (gR hcard j) := (hR j).2.2.symm ▸ hbinj
    obtain ⟨hkR, hsR⟩ := playStep_eq_some_of_mem (σ := σ) hbinj hyj
    obtain ⟨hkV, hsV⟩ := playStep_eq_some_of_mem (σ := σ) hbin_v ((hy_div j).2 hyj)
    rw [hsR, hsV, Option.map_some]; congr 1; apply PartialState.ext; funext a
    have hu_eq : (y - binBoundaries v (gR hcard j).castSucc) /
        (binBoundaries v (gR hcard j).succ - binBoundaries v (gR hcard j).castSucc) =
        ((y - x₀) / (1 - x₀) - binBoundaries vR j.castSucc) /
        (binBoundaries vR j.succ - binBoundaries vR j.castSucc) := by
      have hne := h1x.ne'
      rw [gR_castSucc, gR_succ, hbdR, hbdR,
        show y - (x₀ + (1 - x₀) * binBoundaries vR j.castSucc) =
          (1 - x₀) * ((y - x₀) / (1 - x₀) - binBoundaries vR j.castSucc) by
          field_simp [hne]; ring,
        show x₀ + (1 - x₀) * binBoundaries vR j.succ -
          (x₀ + (1 - x₀) * binBoundaries vR j.castSucc) =
          (1 - x₀) * (binBoundaries vR j.succ - binBoundaries vR j.castSucc) by ring,
        mul_div_mul_left _ _ hne]
    set kR : Fin n₂ := stepSlot σ vR j hbinj ((y - x₀) / (1 - x₀))
    set kV : Fin (n₁ + 1 + n₂) := stepSlot σ v (gR hcard j) hbin_v y
    have hkV_eq : kV = ⟨n₁ + 1 + (kR : ℕ), by have := kR.isLt; omega⟩ := Fin.ext (by
      dsimp only [kV, kR, stepSlot, stepU]; rw [(hR j).1, (hR j).2.2, hu_eq]; omega)
    rw [insertSlot_entries]; change (if a = kV then some y else v.entries a) = _; rw [hkV_eq]
    rcases lt_trichotomy (a : ℕ) n₁ with ha1 | ha2 | ha3
    · have hne : a ≠ ⟨n₁ + 1 + (kR : ℕ), by have := kR.isLt; omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp [v, ha1, hne]
    · rw [show a = ⟨n₁, by omega⟩ from Fin.ext ha2]
      rw [ite_eq_right_iff.2 fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
      simp [v]
    · simp only [v, insertSlot_entries, glueState_entries_right _ _ _ _ ha3]
      change _ = (if (⟨(a : ℕ) - (n₁ + 1), by omega⟩ : Fin n₂) = kR then
        some ((y - x₀) / (1 - x₀)) else
        vR.entries ⟨(a : ℕ) - (n₁ + 1), by omega⟩).map (fun z ↦ x₀ + (1 - x₀) * z)
      by_cases h1 : (a : ℕ) = n₁ + 1 + (kR : ℕ)
      · simp [Fin.ext_iff, h1, mul_div_cancel₀ _ h1x.ne']
      · have hne' : (a : ℕ) - (n₁ + 1) ≠ (kR : ℕ) := by omega
        simp [Fin.ext_iff, h1, hne']
  · rw [(playStep_eq_none_iff σ vR ((y - x₀) / (1 - x₀))).2 hR_step, Option.map_none,
      playStep_eq_none_iff]
    rintro ⟨a, hya, _⟩; by_cases ha1 : (a : ℕ) < placedCount vL + 1
    · let i : Fin (placedCount vL + 1) := ⟨a, ha1⟩
      rw [show a.succ = gL (k := 2) hcard i.succ from Fin.ext rfl, hbdL i.succ] at hya
      have h1 := ((isStrictIntervalSubdivision_binBoundaries vL).isIntervalSubdivision.mem_Icc
        i.succ).2
      nlinarith [hy.1, hya.2, hx₀.1]
    · let j : Fin (placedCount vR + 1) :=
        ⟨(a : ℕ) - (placedCount vL + 1),
          by have := a.isLt.trans_eq (congrArg (· + 1) hcard); omega⟩
      have hrj : gR hcard j = a := Fin.ext (by dsimp [gR, j]; omega)
      exact hR_step ⟨j, (hy_div j).1 (hrj ▸ hya), by rwa [← (hR j).2.2, hrj]⟩
private lemma playStep_glueState_none (σ : BlindStrategy) {n₁ n₂ : ℕ}
    (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (vL : PartialState n₁) (vR : PartialState n₂)
    {y : ℝ} (hy : ¬ (y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x₀)) :
    playStep σ (glueState x₀ hx₀ vL vR) y = none := by
  set v := glueState x₀ hx₀ vL vR
  obtain ⟨hcard, hbdL, hbdR, _, _⟩ := glueState_structure x₀ hx₀ vL vR
  rw [playStep_eq_none_iff]; rintro ⟨a, hya, _⟩; by_cases ha1 : (a : ℕ) < placedCount vL + 1
  · let i : Fin (placedCount vL + 1) := ⟨a, ha1⟩
    have hsub := (isStrictIntervalSubdivision_binBoundaries vL).isIntervalSubdivision
    rw [show a.castSucc = gL (k := 2) hcard i.castSucc from Fin.ext rfl,
      show a.succ = gL (k := 2) hcard i.succ from Fin.ext rfl, hbdL, hbdL] at hya
    have hlo := mul_nonneg hx₀.1.le (hsub.mem_Icc i.castSucc).1
    have hhi := mul_le_of_le_one_right hx₀.1.le (hsub.mem_Icc i.succ).2
    exact hy ⟨⟨hlo.trans_lt hya.1, (hya.2.trans_le hhi).trans hx₀.2⟩, (hya.2.trans_le hhi).ne⟩
  · let j : Fin (placedCount vR + 1) :=
      ⟨(a : ℕ) - (placedCount vL + 1),
        by have := a.isLt.trans_eq (congrArg (· + 1) hcard); omega⟩
    have hsub := (isStrictIntervalSubdivision_binBoundaries vR).isIntervalSubdivision
    have h1x : 0 ≤ 1 - x₀ := sub_nonneg.mpr hx₀.2.le
    rw [show a.castSucc = gR (k := 2) hcard j.castSucc from Fin.ext (by dsimp [gR, j]; omega),
      show a.succ = gR (k := 2) hcard j.succ from Fin.ext (by dsimp [gR, j]; omega),
      hbdR, hbdR] at hya
    have h0 := (hsub.mem_Icc j.castSucc).1; have h1 := (hsub.mem_Icc j.succ).2
    exact hy ⟨⟨by nlinarith [hx₀.1, hya.1], by nlinarith [hx₀.2, hya.2]⟩,
      by nlinarith [hx₀.1, hya.1]⟩
private def playList (σ : BlindStrategy) {n : ℕ} :
    PartialState n → List ℝ → Option (PartialState n)
  | v, [] => some v
  | v, x :: xs => (playStep σ v x).bind (fun v' ↦ playList σ v' xs)
private lemma playList_cast (σ : BlindStrategy) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (v : PartialState n₁) (ys : List ℝ) :
    playList σ (v.cast h) ys = (playList σ v ys).map (PartialState.cast h) := by
  subst h; rw [PartialState.cast_rfl]; cases playList σ v ys <;> simp [PartialState.cast_rfl]
private lemma playList_append (σ : BlindStrategy) {n : ℕ} (v : PartialState n)
    (xs ys : List ℝ) :
    playList σ v (xs ++ ys) = (playList σ v xs).bind (fun v' ↦ playList σ v' ys) := by
  induction xs generalizing v with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, playList]
    cases playStep σ v a with | none => rfl | some v' => exact ih v'
private lemma playPrefix_eq_playList (σ : BlindStrategy) {n : ℕ} (x : Fin n → ℝ)
    {t : ℕ} (ht : t ≤ n) :
    playPrefix σ x t = playList σ (emptyPartialState n) ((List.ofFn x).take t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [playPrefix_succ σ x ht, ih (Nat.le_of_lt ht), List.take_succ_eq_append_getElem
      (by simpa [List.length_ofFn] using ht), playList_append]
    simp only [List.getElem_ofFn, playList]
    cases playList σ (emptyPartialState n) ((List.ofFn x).take t) with
    | none => rfl
    | some v => simp only [Option.bind_some]; cases playStep σ v (x ⟨t, ht⟩) <;> rfl
private lemma playList_glueState (σ : BlindStrategy) {n₁ n₂ : ℕ}
    (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (vL : PartialState n₁) (vR : PartialState n₂)
    (ys : List ℝ) (hys : ∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x₀) :
    let ysL := ys.filterMap fun y ↦ if y < x₀ then some (y / x₀) else none
    let ysR := ys.filterMap fun y ↦ if x₀ < y then some ((y - x₀) / (1 - x₀)) else none
    playList σ (glueState x₀ hx₀ vL vR) ys = match playList σ vL ysL, playList σ vR ysR with
      | some vL', some vR' => some (glueState x₀ hx₀ vL' vR') | _, _ => none := by
  induction ys generalizing vL vR with
  | nil => simp [playList]
  | cons a ys ih =>
    have ha := hys a (by simp)
    have hys' : ∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x₀ := fun y hy ↦ hys y (by simp [hy])
    simp only [playList, List.filterMap_cons]
    rcases lt_or_gt_of_ne ha.2 with hlt | hgt
    · rw [playStep_glueState_of_lt σ x₀ hx₀ vL vR ⟨ha.1.1, hlt⟩]
      simp only [hlt, not_lt.2 hlt.le, ↓reduceIte, playList]
      cases playStep σ vL (a / x₀)
      · rfl
      · simp only [Option.map_some, Option.bind_some]; exact ih _ vR hys'
    · rw [playStep_glueState_of_gt σ x₀ hx₀ vL vR ⟨hgt, ha.1.2⟩]
      simp only [hgt, not_lt.2 hgt.le, ↓reduceIte, playList]
      cases playStep σ vR ((a - x₀) / (1 - x₀))
      · simp only [Option.map_none, Option.bind_none]; cases playList σ vL _ <;> rfl
      · simp only [Option.map_some, Option.bind_some]; exact ih vL _ hys'
private lemma playList_glueState_isSome (σ : BlindStrategy) {n₁ n₂ : ℕ}
    (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (vL : PartialState n₁) (vR : PartialState n₂)
    (ys : List ℝ) (h : (playList σ (glueState x₀ hx₀ vL vR) ys).isSome) :
    ∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1 ∧ y ≠ x₀ := by
  induction ys generalizing vL vR with
  | nil => simp
  | cons a ys ih =>
    simp only [playList] at h; by_cases ha : a ∈ Ioo (0 : ℝ) 1 ∧ a ≠ x₀
    · rintro y hy; rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · rcases lt_or_gt_of_ne ha.2 with hlt | hgt
        · rw [playStep_glueState_of_lt σ x₀ hx₀ vL vR ⟨ha.1.1, hlt⟩] at h
          cases hs : playStep σ vL (a / x₀) with
          | none => simp [hs] at h
          | some _ => rw [hs, Option.map_some, Option.bind_some] at h; exact ih _ vR h y hy
        · rw [playStep_glueState_of_gt σ x₀ hx₀ vL vR ⟨hgt, ha.1.2⟩] at h
          cases hs : playStep σ vR ((a - x₀) / (1 - x₀)) with
          | none => simp [hs] at h
          | some _ => rw [hs, Option.map_some, Option.bind_some] at h; exact ih vL _ h y hy
    · rw [playStep_glueState_none σ x₀ hx₀ vL vR ha] at h; simp at h
private lemma list_finRange_filter_eq_ofFn {m k : ℕ} (S : Finset (Fin m)) (hS : S.card = k) :
    (List.finRange m).filter (· ∈ S) = List.ofFn (S.orderEmbOfFin hS) := by
  let l := (List.finRange m).filter (· ∈ S)
  have hnd : l.Nodup := (List.nodup_finRange m).filter _
  have hcard : l.length = k := by
    rw [← hS, ← List.toFinset_card_of_nodup hnd]; congr 1; ext i; simp [l]
  let f : Fin k → Fin m := fun j ↦ l[j.1]'(by omega)
  have huniq := Finset.orderEmbOfFin_unique hS (fun j ↦ by simpa [f, l] using
      (List.mem_filter.1 (List.getElem_mem (by omega) : f j ∈ l)).2) fun a b hab ↦
    (List.pairwise_iff_getElem.1 ((List.pairwise_lt_finRange m).filter _)) a.1 b.1 _ _ hab
  refine List.ext_getElem (by simpa [l] using hcard) fun i hi1 hi2 ↦ ?_
  simpa [f, l] using congrFun huniq ⟨i, by simpa [l, hcard] using hi1⟩
private lemma filterMap_ofFn_eq {m k : ℕ} (rest : Fin m → ℝ) (q : ℝ → Prop) [DecidablePred q]
    (g : ℝ → ℝ) (S : Finset (Fin m)) (hS : S.card = k) (hq : ∀ i, q (rest i) ↔ i ∈ S) :
    ((List.ofFn rest).filterMap fun y ↦ if q y then some (g y) else none) =
      List.ofFn (fun j : Fin k ↦ g (rest (S.orderEmbOfFin hS j))) := by
  have hfm (l : List (Fin m)) :
      l.filterMap ((fun y ↦ if q y then some (g y) else none) ∘ rest) =
      (l.filter fun i ↦ decide (i ∈ S)).map (fun i ↦ g (rest i)) := by
    induction l with | nil => rfl | cons a l ih =>
      rw [List.filterMap_cons, List.filter_cons, Function.comp_apply, ih]
      by_cases ha : q (rest a) <;> simp [ha, (hq a).not.1, fun h ↦ (hq a).1 h]
  rw [List.ofFn_eq_map, List.filterMap_map, hfm, list_finRange_filter_eq_ofFn S hS, List.map_ofFn]
  rfl
private lemma glueState_empty_eq_insertEmpty {m : ℕ} (k : Fin (m + 1)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    (glueState x₀ hx₀ (emptyPartialState (k : ℕ)) (emptyPartialState (m - (k : ℕ)))).cast
      (by have := k.isLt; omega : (k : ℕ) + 1 + (m - (k : ℕ)) = m + 1) =
        insertEmpty m k x₀ hx₀ := by
  apply PartialState.ext; funext j; simp only [PartialState.cast, insertEmpty_entries]
  rcases lt_trichotomy (j : ℕ) (k : ℕ) with hj1 | hj2 | hj3
  · simp [Fin.ne_of_lt (Fin.lt_def.2 hj1), hj1]
  · have hmid : j.cast (by have := k.isLt; omega : (k : ℕ) + 1 + (m - (k : ℕ)) = m + 1).symm =
        ⟨(k : ℕ), by omega⟩ := Fin.ext hj2
    rw [ite_eq_left_iff.2 (fun h ↦ absurd (Fin.ext hj2) h), hmid, glueState_entries_mid]
  · simp [(Fin.ne_of_lt (Fin.lt_def.2 hj3)).symm, hj3]
private lemma playStep_empty_eq {m : ℕ} (σ : BlindStrategy) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    playStep σ (emptyPartialState (m + 1)) x₀ = some (insertEmpty m (σ.slot m x₀) x₀ hx₀) := by
  set v₀ := emptyPartialState (m + 1); have hpc : placedCount v₀ = 0 := placedCount_empty (m + 1)
  let i0 : Fin (placedCount v₀ + 1) := 0; have hlo : binLoIdx v₀ i0 = 0 := binLoIdx_zero v₀
  have hsz : binSizes v₀ i0 = m + 1 := by
    rw [binSizes_def, hlo, show i0 = Fin.last _ from Fin.ext (by simp [i0, hpc]),
      binHiIdx_last, Nat.sub_zero]
  have hbd0 : binBoundaries v₀ i0.castSucc = 0 := binBoundaries_zero v₀
  have hbd1 : binBoundaries v₀ i0.succ = 1 := by
    rw [show i0.succ = Fin.last _ from Fin.ext (by simp [i0, hpc]), binBoundaries_last]
  obtain ⟨hkx, hs⟩ := playStep_eq_some_of_mem (σ := σ) (by omega : 0 < binSizes v₀ i0)
    (by rw [hbd0, hbd1]; exact hx₀)
  rw [hs]; congr 1; apply PartialState.ext; funext j
  simp only [insertSlot_entries, insertEmpty_entries, v₀, emptyPartialState_entries]
  rw [show (⟨binLoIdx v₀ i0 + (σ.slot (binSizes v₀ i0 - 1) ((x₀ - binBoundaries v₀ i0.castSucc) /
      (binBoundaries v₀ i0.succ - binBoundaries v₀ i0.castSucc)) : ℕ), _⟩ : Fin (m + 1)) =
      σ.slot m x₀ from Fin.ext (by
        dsimp; rw [hlo, hbd0, hbd1, hsz, zero_add, sub_zero, sub_zero, div_one,
          Nat.add_sub_cancel])]
private lemma playList_placedCount_add {n : ℕ} (σ : BlindStrategy) (v v' : PartialState n)
    (xs : List ℝ) (hxs : playList σ v xs = some v') :
    placedCount v + xs.length = placedCount v' := by
  induction xs generalizing v with
  | nil => simp only [playList, Option.some.injEq] at hxs; subst hxs; simp
  | cons a xs ih =>
    simp only [playList] at hxs; cases hs : playStep σ v a with
    | none => simp [hs] at hxs
    | some v₁ =>
      simp only [hs, Option.bind_some] at hxs
      obtain ⟨_, _, _, hkx, rfl⟩ := (playStep_eq_some_iff σ v a v₁).1 hs
      have hpc := placedCount_insertSlot v hkx; have := ih _ hxs
      simp only [List.length_cons] at *; omega

/-- **Equivalence Theorem**: a length-`n` sequence `x` wins the blind sequencing game under `σ`
if and only if every turn `0, ..., n - 1` succeeds (`eliminationTurn σ x = none`). -/
theorem blindSequenceWin_iff_eliminationTurn_eq_none (n : ℕ) (σ : BlindStrategy) (x : Fin n → ℝ) :
    blindSequenceWin n σ x ↔ eliminationTurn σ x = none := by
  rw [eliminationTurn_eq_none_iff_isSome]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [playPrefix_zero]
    · set x₀ := x 0; set rest := Fin.tail x; set k := σ.slot m x₀
      set n₁ := (k : ℕ); set n₂ := m - n₁
      have hdim : n₁ + 1 + n₂ = m + 1 := by have := k.isLt; omega
      by_cases hx₀ : x₀ ∈ Ioo (0 : ℝ) 1
      · let v₀ := emptyPartialState n₁; let w₀ := emptyPartialState n₂
        have hlist : playPrefix σ x (m + 1) = (playList σ (glueState x₀ hx₀ v₀ w₀)
            (List.ofFn rest)).map (PartialState.cast hdim) := by
          rw [playPrefix_eq_playList σ x le_rfl, List.take_of_length_le (by simp),
            List.ofFn_succ, playList, playStep_empty_eq σ hx₀, Option.bind_some,
            ← glueState_empty_eq_insertEmpty k hx₀, playList_cast]; rfl
        let L := Finset.univ.filter fun i : Fin m ↦ rest i < x₀
        let R := Finset.univ.filter fun i : Fin m ↦ x₀ < rest i
        constructor
        · intro hwin; rw [blindSequenceWin_succ_iff] at hwin
          obtain ⟨_, hrest, hL, hR, hwL, hwR⟩ := hwin
          have hpreL := (ih n₁ k.isLt _).1 hwL
          have hpreR := (ih n₂ (Nat.lt_succ_of_le (Nat.sub_le m _)) _).1 hwR
          rw [playPrefix_eq_playList _ _ le_rfl, List.take_of_length_le (by simp)] at hpreL hpreR
          obtain ⟨vL, hvL⟩ := Option.isSome_iff_exists.1 hpreL
          obtain ⟨vR, hvR⟩ := Option.isSome_iff_exists.1 hpreR
          rw [hlist, playList_glueState σ x₀ hx₀ v₀ w₀ _ fun y hy ↦ by
              obtain ⟨i, _, rfl⟩ := List.mem_ofFn.1 hy; exact hrest i,
            filterMap_ofFn_eq rest (· < x₀) (· / x₀) L hL (by simp [L]),
            filterMap_ofFn_eq rest (x₀ < ·) (fun y ↦ (y - x₀) / (1 - x₀)) R hR (by simp [R]),
            hvL, hvR]; rfl
        · intro hsome; rw [hlist, Option.isSome_map] at hsome
          have hys := playList_glueState_isSome σ x₀ hx₀ v₀ w₀ _ hsome
          have hrest (i : Fin m) : rest i ∈ Ioo (0 : ℝ) 1 ∧ rest i ≠ x₀ :=
            hys (rest i) (List.mem_ofFn.2 ⟨i, rfl⟩)
          rw [playList_glueState σ x₀ hx₀ v₀ w₀ _ hys] at hsome
          cases hplL : playList σ v₀
              ((List.ofFn rest).filterMap fun y ↦ if y < x₀ then some (y / x₀) else none) with
          | none => simp [hplL] at hsome
          | some vL =>
            cases hplR : playList σ w₀ ((List.ofFn rest).filterMap
                fun y ↦ if x₀ < y then some ((y - x₀) / (1 - x₀)) else none) with
            | none => simp [hplL, hplR] at hsome
            | some vR =>
              have hlenL : L.card ≤ n₁ := by
                have h1 := playList_placedCount_add σ v₀ vL _ hplL
                rw [placedCount_empty, zero_add, filterMap_ofFn_eq _ _ _ L rfl (by simp [L]),
                  List.length_ofFn] at h1; linarith [placedCount_le vL]
              have hlenR : R.card ≤ n₂ := by
                have h1 := playList_placedCount_add σ w₀ vR _ hplR
                rw [placedCount_empty, zero_add, filterMap_ofFn_eq _ _ _ R rfl (by simp [R]),
                  List.length_ofFn] at h1; linarith [placedCount_le vR]
              have hdisj : Disjoint L R := Finset.disjoint_left.2 fun i hiL hiR ↦ by
                simp [L, R] at hiL hiR; linarith
              have hun : L ∪ R = Finset.univ := Finset.eq_univ_iff_forall.2 fun i ↦ by
                simp [L, R, lt_or_gt_of_ne (hrest i).2]
              have hsum : L.card + R.card = m := by
                rw [← Finset.card_union_of_disjoint hdisj, hun]; simp
              have hL : L.card = n₁ := by omega
              have hR : R.card = n₂ := by omega
              have hwL := (ih n₁ k.isLt (fun j ↦ rest (L.orderEmbOfFin hL j) / x₀)).2 (by
                rw [playPrefix_eq_playList _ _ le_rfl, List.take_of_length_le (by simp),
                  ← filterMap_ofFn_eq rest (· < x₀) (· / x₀) L hL (by simp [L]), hplL]; rfl)
              have hwR := (ih n₂ (Nat.lt_succ_of_le (Nat.sub_le m _))
                (fun j ↦ (rest (R.orderEmbOfFin hR j) - x₀) / (1 - x₀))).2 (by
                rw [playPrefix_eq_playList _ _ le_rfl, List.take_of_length_le (by simp),
                  ← filterMap_ofFn_eq rest (x₀ < ·) (fun y ↦ (y - x₀) / (1 - x₀)) R hR
                    (by simp [R]), hplR]; rfl)
              rw [blindSequenceWin_succ_iff]; exact ⟨hx₀, hrest, hL, hR, hwL, hwR⟩
      · have hp1 : playPrefix σ x 1 = none := by
          rw [playPrefix_succ σ x (Nat.zero_lt_succ m), playPrefix_zero, Option.bind_some,
            playStep_eq_none_iff]
          rintro ⟨i, hx, _⟩; have hpc := placedCount_empty (m + 1)
          have h0 : (i : ℕ) = 0 := by omega
          rw [show i.castSucc = 0 from Fin.ext (by simp [h0]), show i.succ = Fin.last _ from
            Fin.ext (by simp [hpc, h0]), binBoundaries_zero, binBoundaries_last] at hx
          exact hx₀ hx
        rw [playPrefix_eq_none_of_le (Nat.succ_le_of_lt (Nat.zero_lt_succ m)) hp1,
          blindSequenceWin_succ_iff]; exact ⟨fun h ↦ absurd h.1 hx₀, fun h ↦ by simp at h⟩

/-! ### Measurability of `eliminationTurn` and `singleGameDraws` -/

private def setOfE {n : ℕ} (e : Fin n → Option ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (e j).isSome
private def rawPos {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
private def rawBd {n : ℕ} (S : Finset (Fin n)) (e : Fin n → Option ℝ) : Fin (S.card + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc (fun t ↦ (e (rawPos S t)).getD 0) 1)
private def rawLo {n : ℕ} (S : Finset (Fin n)) : Fin (S.card + 1) → ℕ :=
  Fin.cons 0 fun t ↦ (rawPos S t : ℕ) + 1
private def rawHi {n : ℕ} (S : Finset (Fin n)) : Fin (S.card + 1) → ℕ :=
  Fin.snoc (fun t ↦ (rawPos S t : ℕ)) n
private lemma rawHi_le_n {n : ℕ} (S : Finset (Fin n)) (i : Fin (S.card + 1)) :
    rawHi S i ≤ n := by
  cases i using Fin.lastCases with
  | last => simp [rawHi] | cast t => simp [rawHi, (rawPos S t).isLt.le]
private def updateSlot {n : ℕ} (e : Fin n → Option ℝ) (k : Fin n) (y : ℝ) : Fin n → Option ℝ :=
  Function.update e k (some y)
private lemma rawLo_add_slot_lt {n : ℕ} (S : Finset (Fin n)) (i : Fin (S.card + 1))
    (hsz : 0 < rawHi S i - rawLo S i) (m : Fin (rawHi S i - rawLo S i - 1 + 1)) :
    rawLo S i + (m : ℕ) < n := by have := m.isLt; have := rawHi_le_n S i; omega
private def stepBin (σ : BlindStrategy) {n : ℕ} (S : Finset (Fin n))
    (i : Fin (S.card + 1)) (e : Fin n → Option ℝ) (y : ℝ) : Option (Fin n → Option ℝ) :=
  if hsz : 0 < rawHi S i - rawLo S i then
    if y ∈ Ioo (rawBd S e i.castSucc) (rawBd S e i.succ) then
      let u := (y - rawBd S e i.castSucc) / (rawBd S e i.succ - rawBd S e i.castSucc)
      some (updateSlot e ⟨rawLo S i + (σ.slot (rawHi S i - rawLo S i - 1) u : ℕ),
        rawLo_add_slot_lt S i hsz _⟩ y)
    else none
  else none
private def rawStepOn (σ : BlindStrategy) {n : ℕ} (S : Finset (Fin n))
    (e : Fin n → Option ℝ) (y : ℝ) : Option (Fin n → Option ℝ) :=
  (List.finRange (S.card + 1)).foldr (fun i acc ↦ (stepBin σ S i e y).or acc) none
private def rawStepBranch (σ : BlindStrategy) {n : ℕ} (S : Finset (Fin n))
    (e : Fin n → Option ℝ) (y : ℝ) : Option (Fin n → Option ℝ) :=
  if setOfE e = S then rawStepOn σ S e y else none
private def rawStep (σ : BlindStrategy) {n : ℕ} (e : Fin n → Option ℝ) (y : ℝ) :
    Option (Fin n → Option ℝ) :=
  Finset.univ.toList.foldr (fun S acc ↦ (rawStepBranch σ S e y).or acc) none
private lemma measurable_apply_fin {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    {n : ℕ} {k : X → Fin n} (hk : Measurable k) {g : Fin n → X → β}
    (hg : ∀ i, Measurable (g i)) : Measurable fun x ↦ g (k x) x := fun S hS ↦ by
  rw [show (fun x ↦ g (k x) x) ⁻¹' S = ⋃ i : Fin n, (k ⁻¹' {i} ∩ (g i) ⁻¹' S) by ext x; simp]
  exact MeasurableSet.iUnion fun i ↦ (hk (measurableSet_singleton i)).inter (hg i hS)
private lemma measurable_rawBd {n : ℕ} (S : Finset (Fin n)) (j : Fin (S.card + 2)) :
    Measurable fun e : Fin n → Option ℝ ↦ rawBd S e j := by
  cases j using Fin.cases with
  | zero => simp [rawBd, measurable_const]
  | succ a => cases a using Fin.lastCases with
    | last => simp [rawBd, measurable_const]
    | cast t =>
      rw [show (fun e : Fin n → Option ℝ ↦ rawBd S e t.castSucc.succ) =
          (fun o : Option ℝ ↦ o.elim (0 : ℝ) id) ∘ (fun e ↦ e (rawPos S t)) from
        funext fun e ↦ by cases h : e (rawPos S t) <;> simp [rawBd, h]]
      exact (Option.measurable_elim 0 measurable_id).comp (measurable_pi_apply _)
private lemma measurable_stepBin {n : ℕ} (σ : BlindStrategy) (S : Finset (Fin n))
    (i : Fin (S.card + 1)) :
    Measurable fun p : (Fin n → Option ℝ) × ℝ ↦ stepBin σ S i p.1 p.2 := by
  dsimp only [stepBin]; by_cases hsz : 0 < rawHi S i - rawLo S i
  · simp only [hsz, ↓reduceDIte]
    have hmL : Measurable fun p : (Fin n → Option ℝ) × ℝ ↦ rawBd S p.1 i.castSucc :=
      (measurable_rawBd S i.castSucc).comp measurable_fst
    have hmR : Measurable fun p : (Fin n → Option ℝ) × ℝ ↦ rawBd S p.1 i.succ :=
      (measurable_rawBd S i.succ).comp measurable_fst
    have hkfn : Measurable fun p : (Fin n → Option ℝ) × ℝ ↦ (⟨rawLo S i + (σ.slot (rawHi S i -
        rawLo S i - 1) ((p.2 - rawBd S p.1 i.castSucc) / (rawBd S p.1 i.succ -
        rawBd S p.1 i.castSucc)) : ℕ), rawLo_add_slot_lt S i hsz _⟩ : Fin n) :=
      (measurable_from_top : Measurable (fun s : Fin (rawHi S i - rawLo S i - 1 + 1) ↦
        (⟨rawLo S i + (s : ℕ), rawLo_add_slot_lt S i hsz s⟩ : Fin n))).comp
        ((σ.measurable_slot _).comp ((measurable_snd.sub hmL).div (hmR.sub hmL)))
    refine Measurable.ite ((measurableSet_lt hmL measurable_snd).inter
        (measurableSet_lt measurable_snd hmR))
      (Option.measurable_some.comp (measurable_apply_fin
        (g := fun k₀ (p : (Fin n → Option ℝ) × ℝ) ↦ updateSlot p.1 k₀ p.2) hkfn fun k₀ ↦
        measurable_pi_iff.2 fun j ↦ by
          by_cases hj : j = k₀ <;> simp only [updateSlot, Function.update_apply, hj, ↓reduceIte]
          · exact Option.measurable_some.comp measurable_snd
          · exact (measurable_pi_apply j).comp measurable_fst)) measurable_const
  · simp [hsz, measurable_const]
private lemma measurable_option_or_foldr {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    {ι : Type*} (l : List ι) (f : ι → X → Option β) (hf : ∀ i, Measurable (f i)) :
    Measurable fun x ↦ l.foldr (fun i acc ↦ (f i x).or acc) none := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [List.foldr_cons]
    simp_rw [show ∀ x, (f i x).or (l.foldr (fun j acc ↦ (f j x).or acc) none) =
      if f i x = none then l.foldr (fun j acc ↦ (f j x).or acc) none else f i x from
      fun x ↦ by cases f i x <;> rfl]
    exact Measurable.ite ((hf i) Option.measurableSet_none) ih (hf i)
private lemma measurable_rawStepBranch {n : ℕ} (σ : BlindStrategy) (S : Finset (Fin n)) :
    Measurable fun p : (Fin n → Option ℝ) × ℝ ↦ rawStepBranch σ S p.1 p.2 := by
  have hdom : MeasurableSet {e : Fin n → Option ℝ | setOfE e = S} := by
    rw [show {e : Fin n → Option ℝ | setOfE e = S} =
        ⋂ j : Fin n, {e | (e j).isSome = true ↔ j ∈ S} by ext e; simp [setOfE, Finset.ext_iff]]
    refine MeasurableSet.iInter fun j ↦ ?_; by_cases hj : j ∈ S
    · simpa [hj, Option.isSome_iff_ne_none, Set.preimage, Set.compl_def] using
        Option.measurableSet_none.compl.preimage (measurable_pi_apply j)
    · simpa [hj, Option.isSome_iff_ne_none, Set.preimage] using
        Option.measurableSet_none.preimage (measurable_pi_apply j)
  exact Measurable.ite (hdom.preimage measurable_fst)
    (measurable_option_or_foldr _ _ (measurable_stepBin σ S)) measurable_const
private lemma measurable_rawStep {n : ℕ} (σ : BlindStrategy) :
    Measurable fun p : (Fin n → Option ℝ) × ℝ ↦ rawStep σ p.1 p.2 :=
  measurable_option_or_foldr _ _ (measurable_rawStepBranch σ)
private lemma foldr_option_or_eq_some {α β : Type*} (l : List α) (f : α → Option β)
    {a : α} {z : β} (ha : a ∈ l) (hfa : f a = some z)
    (hother : ∀ b ∈ l, b ≠ a → f b = none) :
    l.foldr (fun i acc ↦ (f i).or acc) none = some z := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]; rcases List.mem_cons.1 ha with rfl | hxs
    · rw [hfa]; rfl
    · by_cases hxa : x = a
      · subst hxa; rw [hfa]; rfl
      · rw [hother x (by simp) hxa, Option.none_or]
        exact ih hxs fun b hb ↦ hother b (by simp [hb])
private lemma foldr_option_or_eq_none {α β : Type*} (l : List α) (f : α → Option β)
    (hnone : ∀ a ∈ l, f a = none) : l.foldr (fun i acc ↦ (f i).or acc) none = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, hnone x (by simp), Option.none_or]
    exact ih fun a ha ↦ hnone a (by simp [ha])
private lemma rawStep_eq_playStep (σ : BlindStrategy) {n : ℕ} (v : PartialState n) (y : ℝ) :
    rawStep σ v.entries y = (playStep σ v y).map PartialState.entries := by
  set S := placedSet v; have hc : placedCount v = S.card := placedCount_eq_card_placedSet v
  have hpos_eq (u : Fin S.card) : placedPos v ⟨u.1, by omega⟩ = rawPos S u := by
    have h1 := Finset.orderEmbOfFin_unique hc.symm (placedPos_mem v) (placedPos v).strictMono
    rw [congrFun h1 _, rawPos]; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
  have hbd (j : Fin (S.card + 2)) : rawBd S v.entries j = binBoundaries v ⟨j.1, by omega⟩ := by
    cases j using Fin.cases with
    | zero => simp [rawBd]
    | succ a => cases a using Fin.lastCases with
      | last =>
        rw [show (⟨(Fin.last S.card).succ.1, by omega⟩ : Fin (placedCount v + 2)) =
          Fin.last _ from Fin.ext (by simp [hc])]; simp [rawBd]
      | cast u =>
        rw [show (⟨u.castSucc.succ.1, by omega⟩ : Fin (placedCount v + 2)) =
            (⟨u.1, by omega⟩ : Fin (placedCount v)).castSucc.succ from Fin.ext rfl,
          binBoundaries_castSucc_succ, rawBd, Fin.cons_succ, Fin.snoc_castSucc, ← hpos_eq u,
          entries_placedPos]; rfl
  have hlo (i : Fin (S.card + 1)) : rawLo S i = binLoIdx v ⟨i.1, by omega⟩ := by
    cases i using Fin.cases with
    | zero => simp [rawLo]
    | succ u =>
      rw [show (⟨u.succ.1, by omega⟩ : Fin (placedCount v + 1)) =
          (⟨u.1, by omega⟩ : Fin (placedCount v)).succ from Fin.ext rfl,
        binLoIdx_succ, hpos_eq u, rawLo, Fin.cons_succ]
  have hhi (i : Fin (S.card + 1)) : rawHi S i = binHiIdx v ⟨i.1, by omega⟩ := by
    cases i using Fin.lastCases with
    | last =>
      rw [show (⟨(Fin.last S.card).1, by omega⟩ : Fin (placedCount v + 1)) =
        Fin.last _ from Fin.ext (by simp [hc]), binHiIdx_last, rawHi, Fin.snoc_last]
    | cast u =>
      rw [show (⟨u.castSucc.1, by omega⟩ : Fin (placedCount v + 1)) =
          (⟨u.1, by omega⟩ : Fin (placedCount v)).castSucc from Fin.ext rfl,
        binHiIdx_castSucc, hpos_eq u, rawHi, Fin.snoc_castSucc]
  have hon : rawStepOn σ S v.entries y = (playStep σ v y).map PartialState.entries := by
    dsimp only [rawStepOn]; cases hstep : playStep σ v y with
    | none =>
      rw [playStep_eq_none_iff] at hstep; rw [Option.map_none]
      refine foldr_option_or_eq_none _ _ fun i _ ↦ ?_
      dsimp only [stepBin]; split_ifs with hsz hy <;> try rfl
      exact absurd ⟨⟨i.1, by omega⟩, ⟨(hbd i.castSucc).symm ▸ hy.1, (hbd i.succ).symm ▸ hy.2⟩,
        by rw [binSizes_def, ← hlo i, ← hhi i]; exact hsz⟩ hstep
    | some v' =>
      obtain ⟨i', hbin, hx, hkx, rfl⟩ := (playStep_eq_some_iff σ v y v').1 hstep
      let i : Fin (S.card + 1) := ⟨i'.1, by omega⟩
      have hbdL := hbd i.castSucc; have hbdR := hbd i.succ
      have hsz : 0 < rawHi S i - rawLo S i := by rw [hhi i, hlo i, ← binSizes_def]; exact hbin
      rw [Option.map_some]
      refine foldr_option_or_eq_some _ _ (List.mem_finRange i) ?_ fun j _ hji ↦ ?_
      · dsimp only [stepBin]
        rw [dite_eq_left hsz, ite_eq_left_iff.2 (fun h ↦ absurd (by rw [hbdL, hbdR]; exact hx) h)]
        have hi' : (⟨i.1, by omega⟩ : Fin (placedCount v + 1)) = i' := Fin.ext rfl
        have hiL : (⟨i.castSucc.1, by omega⟩ : Fin _) = i'.castSucc := Fin.ext rfl
        have hiR : (⟨i.succ.1, by omega⟩ : Fin (placedCount v + 2)) = i'.succ := Fin.ext rfl
        congr 1; funext a; simp only [updateSlot, Function.update_apply, insertSlot_entries]
        exact congr_arg (fun k ↦ if a = k then some y else v.entries a)
          (Fin.ext (by dsimp; rw [hlo i, hhi i, ← binSizes_def, hbdL, hbdR, hi', hiL, hiR]))
      · dsimp only [stepBin]; split_ifs with hszj hyj <;> try rfl
        let j' : Fin (placedCount v + 1) := ⟨j.1, by omega⟩
        rw [hbd j.castSucc, hbd j.succ,
          show (⟨j.castSucc.1, by omega⟩ : Fin _) = j'.castSucc from Fin.ext rfl,
          show (⟨j.succ.1, by omega⟩ : Fin _) = j'.succ from Fin.ext rfl] at hyj
        exact absurd hyj (Set.disjoint_left.1 (Order.pairwiseDisjoint_Ioo_castSucc_succ
          (isStrictIntervalSubdivision_binBoundaries v).isIntervalSubdivision.monotone trivial
          trivial (fun h : j' = i' ↦ hji (Fin.ext (by
            have h' := congrArg Fin.val h; exact h')))).symm hx)
  have hset : setOfE v.entries = S := by ext j; simp [setOfE, S, mem_placedSet_iff]
  dsimp only [rawStep, rawStepBranch]
  cases hres : (playStep σ v y).map PartialState.entries with
  | none =>
    exact foldr_option_or_eq_none _ _ fun T _ ↦ by
      split_ifs with hT <;> [subst hT; rfl]; rw [hset, hon, hres]
  | some e' =>
    exact foldr_option_or_eq_some _ _ (Finset.mem_toList.2 (Finset.mem_univ S))
      (by rw [ite_eq_left_iff.2 (fun h ↦ absurd hset h), hon, hres]) fun T _ hTS ↦
      ite_eq_right_iff.2 fun h ↦ absurd (hset.symm.trans h).symm hTS
private lemma measurable_playPrefix_entries (n : ℕ) (σ : BlindStrategy) (t : ℕ) :
    Measurable fun x : Fin n → ℝ ↦ (playPrefix σ x t).map PartialState.entries := by
  induction t with
  | zero => simp [playPrefix_zero, measurable_const]
  | succ t ih =>
    by_cases ht : t < n
    · rw [show (fun x : Fin n → ℝ ↦ (playPrefix σ x (t + 1)).map PartialState.entries) = fun x ↦
          if (playPrefix σ x t).map PartialState.entries = none then none else rawStep σ
            (((playPrefix σ x t).map PartialState.entries).elim (fun _ ↦ none) id) (x ⟨t, ht⟩) by
        funext x; rw [playPrefix_succ σ x ht]
        cases hp : playPrefix σ x t with | none => rfl | some v => simp [rawStep_eq_playStep]]
      exact Measurable.ite (ih Option.measurableSet_none) measurable_const
        ((measurable_rawStep σ).comp (((Option.measurable_elim _ measurable_id).comp ih).prodMk
          (measurable_pi_apply _)))
    · rw [show (fun x : Fin n → ℝ ↦ (playPrefix σ x (t + 1)).map PartialState.entries) =
          fun _ ↦ none from funext fun x ↦ by simp [playPrefix, ht]]
      exact measurable_const
private lemma measurableSet_playPrefix_isSome {n : ℕ} (σ : BlindStrategy) {t : ℕ} :
    MeasurableSet {x : Fin n → ℝ | (playPrefix σ x t).isSome} :=
  (Option.measurableSet_none.compl.preimage (measurable_playPrefix_entries n σ t)).congr
    (by ext x; cases h : playPrefix σ x t <;> simp [h])

/-- The elimination-turn function `eliminationTurn σ` is Borel measurable for every
`BlindStrategy` `σ`. -/
theorem measurable_eliminationTurn (n : ℕ) (σ : BlindStrategy) :
    Measurable (eliminationTurn (n := n) σ) := by
  have hsingle (a : Option (Fin n)) : MeasurableSet (eliminationTurn (n := n) σ ⁻¹' {a}) := by
    cases a with
    | none =>
      exact (MeasurableSet.iInter fun t : Fin n ↦
        measurableSet_playPrefix_isSome σ (t := (t : ℕ) + 1)).congr
        (by ext x; simp [eliminationTurn_eq_none_iff, Option.isSome_iff_ne_none])
    | some t =>
      exact ((measurableSet_playPrefix_isSome σ (t := (t : ℕ) + 1)).compl.inter
        (MeasurableSet.iInter fun s : {s : Fin n // s < t} ↦
          measurableSet_playPrefix_isSome σ (t := (s.1 : ℕ) + 1))).congr
        (by ext x; simp [eliminationTurn_eq_some_iff, Option.isSome_iff_ne_none])
  intro S _; rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable S) fun a _ ↦ hsingle a

/-- The number of draws `singleGameDraws σ` is Borel measurable for every `BlindStrategy` `σ`. -/
theorem measurable_singleGameDraws (n : ℕ) (σ : BlindStrategy) :
    Measurable (singleGameDraws (n := n) σ) := by
  rw [show singleGameDraws (n := n) σ =
      (fun o : Option (Fin n) ↦ o.elim n fun t ↦ (t : ℕ) + 1) ∘ eliminationTurn (n := n) σ from
    funext fun x ↦ by cases h : eliminationTurn σ x <;> simp [singleGameDraws, h]]
  exact (Option.measurable_elim n (measurable_of_countable _)).comp
    (measurable_eliminationTurn n σ)

/-! ### Conditional Elimination-Turn Distribution and Repeated Games -/

/-- Conditional distribution of `singleGameDraws σ` given elimination (`¬ blindSequenceWin`). -/
def elimTurnMeasure (n : ℕ) (σ : BlindStrategy) : Measure ℕ :=
  ((uniformPiMeasure n)[| {x : Fin n → ℝ | ¬ blindSequenceWin n σ x}]).map (singleGameDraws σ)

theorem elimTurnMeasure_def (n : ℕ) (σ : BlindStrategy) :
    elimTurnMeasure n σ = ((uniformPiMeasure n)[| {x : Fin n → ℝ |
      ¬ blindSequenceWin n σ x}]).map (singleGameDraws σ) := by rfl

/-- Conditional probability `f_n^σ(k)` of elimination at draw `k` given failure. -/
def elimTurnProb (n : ℕ) (σ : BlindStrategy) (k : ℕ) : ℝ := (elimTurnMeasure n σ).real {k}
theorem elimTurnProb_def (n : ℕ) (σ : BlindStrategy) (k : ℕ) :
    elimTurnProb n σ k = (elimTurnMeasure n σ).real {k} := by rfl

/-- Conditional expectation `E[f_n^σ]` of the elimination draw given failure. -/
def elimTurnExpectation (n : ℕ) (σ : BlindStrategy) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂(elimTurnMeasure n σ)
theorem elimTurnExpectation_def (n : ℕ) (σ : BlindStrategy) :
    elimTurnExpectation n σ = ∫ k : ℕ, (k : ℝ) ∂(elimTurnMeasure n σ) := by rfl
private lemma uniformPiMeasure_fail_eq {n : ℕ} (σ : BlindStrategy) :
    uniformPiMeasure n {x : Fin n → ℝ | ¬ blindSequenceWin n σ x} =
      ENNReal.ofReal (1 - winProb n σ) := by
  have hW : uniformPiMeasure n {x : Fin n → ℝ | blindSequenceWin n σ x} =
      ENNReal.ofReal (winProb n σ) := by
    rw [winProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [show {x : Fin n → ℝ | ¬ blindSequenceWin n σ x} = {x | blindSequenceWin n σ x}ᶜ from rfl,
    measure_compl (measurableSet_blindSequenceWin n σ) (measure_ne_top _ _),
    uniformPiMeasure_univ, hW, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (winProb_nonneg n σ)]

/-- For `n ≥ 2`, the conditional elimination-turn law `elimTurnMeasure n σ` is a probability
measure. -/
theorem isProbabilityMeasure_elimTurnMeasure {n : ℕ} (hn : 2 ≤ n) (σ : BlindStrategy) :
    IsProbabilityMeasure (elimTurnMeasure n σ) := by
  have : IsProbabilityMeasure
      ((uniformPiMeasure n)[| {x : Fin n → ℝ | ¬ blindSequenceWin n σ x}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (by rw [uniformPiMeasure_fail_eq]; exact
      (ENNReal.ofReal_pos.2 (sub_pos.2 (winProb_lt_one_of_two_le hn σ))).ne')
  rw [elimTurnMeasure_def]; exact (Measure.isProbabilityMeasure_map_iff
    (measurable_singleGameDraws n σ).aemeasurable).2 this

/-- Infinite product measure modeling independent repeated `n`-number games. -/
def repeatedGamesMeasure (n : ℕ) : Measure (ℕ → Fin n → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformPiMeasure n
theorem repeatedGamesMeasure_def (n : ℕ) :
    repeatedGamesMeasure n = Measure.infinitePi fun _ : ℕ ↦ uniformPiMeasure n := by rfl
instance instIsProbabilityMeasure_repeatedGamesMeasure (n : ℕ) :
    IsProbabilityMeasure (repeatedGamesMeasure n) := by
  rw [repeatedGamesMeasure_def]; infer_instance

/-- Index (0-based number of failed games before the first win) of the first winning game in a
sequence of independent games `ω : ℕ → Fin n → ℝ`. -/
def firstWinGame (n : ℕ) (σ : BlindStrategy) (ω : ℕ → Fin n → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ m : ℕ, blindSequenceWin n σ (ω m) then Nat.find h else 0

/-- Almost every sequence of independent `n`-number games eventually contains a winning game. -/
theorem ae_exists_win (n : ℕ) (σ : BlindStrategy) :
    ∀ᵐ ω ∂(repeatedGamesMeasure n), ∃ m : ℕ, blindSequenceWin n σ (ω m) := by
  rw [ae_iff]; set F : Set (Fin n → ℝ) := {x | ¬ blindSequenceWin n σ x}
  have hFm : MeasurableSet F := (measurableSet_blindSequenceWin n σ).compl
  have hlt1 : ENNReal.ofReal (1 - winProb n σ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith [winProb_pos n σ])
  exact nonpos_iff_eq_zero.1 <| le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) fun m ↦ (measure_mono
      (show {ω : ℕ → Fin n → ℝ | ¬ ∃ k, blindSequenceWin n σ (ω k)} ⊆
          (Finset.range m : Set ℕ).pi fun _ ↦ F from
        fun ω hω i _ hi ↦ hω ⟨i, hi⟩)).trans_eq
      (by rw [repeatedGamesMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ hFm),
        Finset.prod_const, Finset.card_range, uniformPiMeasure_fail_eq])
private lemma measurable_firstWinGame (n : ℕ) (σ : BlindStrategy) :
    Measurable (firstWinGame n σ) := by
  have hcoord (m : ℕ) : MeasurableSet {ω : ℕ → Fin n → ℝ | blindSequenceWin n σ (ω m)} :=
    (measurableSet_blindSequenceWin n σ).preimage (measurable_pi_apply m)
  have hsingle (m : ℕ) : MeasurableSet (firstWinGame n σ ⁻¹' {m}) := by
    classical
    rcases m with _ | m
    · refine ((hcoord 0).union (MeasurableSet.iUnion hcoord).compl).congr (Set.ext fun ω ↦ ?_)
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_singleton_iff, firstWinGame, not_exists]
      split_ifs with h
      · rw [Nat.find_eq_zero]; exact ⟨Or.rec id fun hn ↦ absurd h (not_exists.2 hn), Or.inl⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr fun k hk ↦ h ⟨k, hk⟩⟩
    · refine ((hcoord (m + 1)).inter
          (MeasurableSet.iInter fun j : Fin (m + 1) ↦ (hcoord j).compl)).congr
        (Set.ext fun ω ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, firstWinGame]
      split_ifs with h
      · rw [Nat.find_eq_iff]; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, fun j hj ↦ b ⟨j, hj⟩⟩,
          fun ⟨a, b⟩ ↦ ⟨a, fun j ↦ b _ j.isLt⟩⟩
      · exact ⟨fun ⟨hm, _⟩ ↦ absurd ⟨m + 1, hm⟩ h, False.elim⟩
  intro S _; rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable S) fun m _ ↦ hsingle m
private lemma mem_pi_firstWin {α : Type*} (W : Set α) (m : ℕ) (ω : ℕ → α) :
    ((∀ j < m, ω j ∉ W) ∧ ω m ∈ W) ↔
      ω ∈ (Finset.range (m + 1) : Set ℕ).pi fun j ↦ if j = m then W else Wᶜ := by
  simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  refine ⟨fun ⟨hlt, hm⟩ j hj ↦ ?_,
    fun h ↦ ⟨fun j hj ↦ ?_, by simpa using h m (Nat.lt_succ_self m)⟩⟩
  · split_ifs with hjm <;> [exact hjm ▸ hm; exact hlt j (by omega)]
  · have h' := h j (hj.trans (Nat.lt_succ_self m))
    rwa [ite_eq_right_iff.2 (fun h'' ↦ absurd h'' hj.ne)] at h'
private lemma prod_fail_win_eq {n : ℕ} (σ : BlindStrategy) {α : Type*} [Fintype α]
    (a₀ : α) (T : α → Set (Fin n → ℝ)) (ha₀ : T a₀ = {x | blindSequenceWin n σ x})
    (hrest : ∀ a ≠ a₀, T a = {x | ¬ blindSequenceWin n σ x}) :
    ∏ a : α, uniformPiMeasure n (T a) =
      ENNReal.ofReal ((1 - winProb n σ) ^ (Fintype.card α - 1) * winProb n σ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), ha₀,
    show uniformPiMeasure n {x | blindSequenceWin n σ x} = ENNReal.ofReal (winProb n σ) by
      rw [winProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)],
    Finset.prod_congr rfl fun a ha ↦ by rw [hrest a (Finset.mem_erase.1 ha).1,
      uniformPiMeasure_fail_eq σ], Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← ENNReal.ofReal_pow (sub_nonneg.2 (winProb_le_one n σ)), mul_comm,
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 (winProb_le_one n σ)) _)]

/-- The number of failed games `firstWinGame n σ` before the first win follows a geometric
distribution with success probability `winProb n σ`. -/
theorem hasLaw_firstWinGame (n : ℕ) (σ : BlindStrategy) :
    HasLaw (firstWinGame n σ)
      (ProbabilityTheory.geometricMeasure ⟨winProb n σ, winProb_nonneg n σ, winProb_le_one n σ⟩)
      (repeatedGamesMeasure n) := by
  let p : unitInterval := ⟨winProb n σ, winProb_nonneg n σ, winProb_le_one n σ⟩
  have hp_ne0 : p ≠ 0 := fun h ↦ (winProb_pos n σ).ne' (congrArg Subtype.val h)
  refine ⟨(measurable_firstWinGame n σ).aemeasurable, Measure.ext_iff_singleton.2 fun m ↦ ?_⟩
  rw [Measure.map_apply (measurable_firstWinGame n σ) (measurableSet_singleton m),
    ProbabilityTheory.geometricMeasure_singleton hp_ne0 m]
  set W : Set (Fin n → ℝ) := {x | blindSequenceWin n σ x}
  have hWm := measurableSet_blindSequenceWin n σ
  let A : Set (ℕ → Fin n → ℝ) := (Finset.range (m + 1) : Set ℕ).pi fun j ↦ if j = m then W else Wᶜ
  have hae_eq : firstWinGame n σ ⁻¹' {m} =ᵐ[repeatedGamesMeasure n] A := by
    filter_upwards [ae_exists_win n σ] with ω ⟨k, hk⟩
    classical
    simp only [Set.mem_preimage, Set.mem_singleton_iff, firstWinGame,
      dite_eq_left (⟨k, hk⟩ : ∃ m, blindSequenceWin n σ (ω m)),
      Nat.find_eq_iff, A, ← mem_pi_firstWin]; exact and_comm
  rw [measure_congr hae_eq, repeatedGamesMeasure_def, Measure.infinitePi_pi _ (fun j _ ↦ by
      split_ifs <;> [exact hWm; exact hWm.compl]), ← Fin.prod_univ_eq_prod_range,
    prod_fail_win_eq σ (Fin.last m) _ (by simp [W]) (fun a ha ↦ by
      ext x; simp [W, show (a : ℕ) ≠ m from fun h ↦ ha (Fin.ext (by simpa using h))]),
    Fintype.card_fin, Nat.add_sub_cancel]

/-- Total number of random elements drawn across repeated independent games until the first win
(returns `0` on the null event where no game ever wins). -/
def totalDrawsUntilWin (n : ℕ) (σ : BlindStrategy) (ω : ℕ → Fin n → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if ∃ m : ℕ, blindSequenceWin n σ (ω m) then
    (∑ j ∈ Finset.range (firstWinGame n σ ω), singleGameDraws σ (ω j)) + n
  else 0
private lemma measurable_totalDrawsUntilWin (n : ℕ) (σ : BlindStrategy) :
    Measurable (totalDrawsUntilWin n σ) := by
  classical
  have hex : MeasurableSet {ω : ℕ → Fin n → ℝ | ∃ m : ℕ, blindSequenceWin n σ (ω m)} :=
    (MeasurableSet.iUnion fun m ↦ (measurableSet_blindSequenceWin n σ).preimage
      (measurable_pi_apply m)).congr (by ext; simp)
  let f (m : ℕ) (ω : ℕ → Fin n → ℝ) : ℕ := (∑ j ∈ Finset.range m, singleGameDraws σ (ω j)) + n
  have hf (m : ℕ) : Measurable (f m) := (Finset.measurable_sum _ fun j _ ↦
    (measurable_singleGameDraws n σ).comp (measurable_pi_apply j)).add measurable_const
  refine Measurable.ite hex (fun S _ ↦ ?_) measurable_const
  rw [show (fun ω ↦ f (firstWinGame n σ ω) ω) ⁻¹' S =
      ⋃ m : ℕ, (firstWinGame n σ ⁻¹' {m} ∩ f m ⁻¹' S) by ext ω; simp]
  exact MeasurableSet.iUnion fun m ↦
    ((measurable_firstWinGame n σ) (measurableSet_singleton m)).inter ((hf m) trivial)
private lemma single_game_fail_lintegral {n : ℕ} (hn : 2 ≤ n) (σ : BlindStrategy) :
    ∫⁻ x in {x : Fin n → ℝ | ¬ blindSequenceWin n σ x},
        (singleGameDraws σ x : ℝ≥0∞) ∂(uniformPiMeasure n) =
      ENNReal.ofReal ((1 - winProb n σ) * elimTurnExpectation n σ) := by
  set F : Set (Fin n → ℝ) := {x | ¬ blindSequenceWin n σ x}
  have hFpos : 0 < 1 - winProb n σ := sub_pos.2 (winProb_lt_one_of_two_le hn σ)
  have hFne0 : uniformPiMeasure n F ≠ 0 := by
    rw [uniformPiMeasure_fail_eq]; exact (ENNReal.ofReal_pos.2 hFpos).ne'
  have : IsProbabilityMeasure ((uniformPiMeasure n)[| F]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hFne0
  have : IsProbabilityMeasure (elimTurnMeasure n σ) := isProbabilityMeasure_elimTurnMeasure hn σ
  have hm_draws := measurable_singleGameDraws n σ
  have hint_elim : Integrable (fun k : ℕ ↦ (k : ℝ)) (elimTurnMeasure n σ) :=
    Integrable.of_mem_Icc 0 (n : ℝ)
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable (by
        rw [elimTurnMeasure_def, ae_iff, show {k : ℕ | ¬ (k : ℝ) ∈ Icc (0 : ℝ) (n : ℝ)} =
            {k : ℕ | n < k} by ext k; simp, Measure.map_apply hm_draws trivial,
          show singleGameDraws (n := n) σ ⁻¹' {k : ℕ | n < k} = ∅ by
            ext x; simp [singleGameDraws_le n σ x], measure_empty])
  have hlint_E : ENNReal.ofReal (elimTurnExpectation n σ) =
      ∫⁻ x, (singleGameDraws σ x : ℝ≥0∞) ∂((uniformPiMeasure n)[| F]) := by
    rw [elimTurnExpectation_def, ofReal_integral_eq_lintegral_ofReal hint_elim
      (Filter.Eventually.of_forall fun k ↦ Nat.cast_nonneg k)]
    simp_rw [ENNReal.ofReal_natCast]; exact lintegral_map measurable_from_top hm_draws
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul] at hlint_E
  rw [← one_mul (∫⁻ x in F, (singleGameDraws σ x : ℝ≥0∞) ∂(uniformPiMeasure n)),
    ← ENNReal.mul_inv_cancel hFne0 (measure_ne_top _ _), mul_assoc, ← hlint_E,
    uniformPiMeasure_fail_eq, ← ENNReal.ofReal_mul hFpos.le]
private lemma failWin_block_lintegral {n : ℕ} (hn : 2 ≤ n) (σ : BlindStrategy) (m : ℕ)
    (hAm : MeasurableSet {ω : ℕ → Fin n → ℝ |
      (∀ j < m, ¬ blindSequenceWin n σ (ω j)) ∧ blindSequenceWin n σ (ω m)}) :
    ∫⁻ ω in {ω : ℕ → Fin n → ℝ |
        (∀ j < m, ¬ blindSequenceWin n σ (ω j)) ∧ blindSequenceWin n σ (ω m)},
        ((∑ j ∈ Finset.range m, (singleGameDraws σ (ω j) : ℝ≥0∞)) + (n : ℝ≥0∞))
        ∂(repeatedGamesMeasure n) =
      ENNReal.ofReal ((1 - winProb n σ) ^ m * winProb n σ *
        ((n : ℝ) + (m : ℝ) * elimTurnExpectation n σ)) := by
  set μ₀ := uniformPiMeasure n; set p := winProb n σ; set E := elimTurnExpectation n σ
  set W : Set (Fin n → ℝ) := {x | blindSequenceWin n σ x}
  set F : Set (Fin n → ℝ) := {x | ¬ blindSequenceWin n σ x}
  set Am : Set (ℕ → Fin n → ℝ) :=
    {ω | (∀ j < m, ¬ blindSequenceWin n σ (ω j)) ∧ blindSequenceWin n σ (ω m)}
  have hWm := measurableSet_blindSequenceWin n σ; have hFm : MeasurableSet F := hWm.compl
  have hp_pos : 0 < p := winProb_pos n σ
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.2 (winProb_le_one n σ)
  have hE_nn : 0 ≤ E := integral_nonneg fun k ↦ Nat.cast_nonneg k
  let s := Finset.range (m + 1)
  let e_s : s ≃ Fin (m + 1) := ⟨fun i ↦ ⟨i.1, Finset.mem_range.1 i.2⟩,
    fun j ↦ ⟨j.1, Finset.mem_range.2 j.isLt⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let T : Fin (m + 1) → Set (Fin n → ℝ) := fun k ↦ if (k : ℕ) = m then W else F
  have hT_meas (k : Fin (m + 1)) : MeasurableSet (T k) := by dsimp [T]; split_ifs <;> assumption
  let Ind : Set (Fin (m + 1) → Fin n → ℝ) := Set.univ.pi T
  let val : (Fin (m + 1) → Fin n → ℝ) → ℝ≥0∞ := fun y ↦
    (n : ℝ≥0∞) + ∑ j : Fin m, (singleGameDraws σ (y j.castSucc) : ℝ≥0∞)
  have hInd_meas : MeasurableSet Ind := MeasurableSet.univ_pi hT_meas
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := measurable_from_top
  have hval_meas : Measurable val := measurable_const.add (Finset.measurable_sum _ fun j _ ↦
    hm_cast.comp ((measurable_singleGameDraws n σ).comp (measurable_pi_apply _)))
  let ψ := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Fin n → ℝ) e_s
  have hev_ψ (ω : ℕ → Fin n → ℝ) (k : Fin (m + 1)) : ψ (s.restrict ω) k = ω (k : ℕ) := by
    simpa [ψ, e_s] using MeasurableEquiv.piCongrLeft_apply_apply e_s
      (β := fun _ : Fin (m + 1) ↦ Fin n → ℝ) (s.restrict ω) (e_s.symm k)
  have hmem (ω : ℕ → Fin n → ℝ) : ω ∈ Am ↔ ψ (s.restrict ω) ∈ Ind := by
    simp only [Am, Ind, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, hev_ψ, T]
    refine ⟨fun ⟨hlt, hm⟩ k ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, by simpa [W] using h (Fin.last m)⟩⟩
    · split_ifs with hkm <;> [simpa [W, hkm] using hm; exact hlt k (by omega)]
    · simpa [hj.ne, F] using h ⟨j, Nat.lt_succ_of_lt hj⟩
  rw [← lintegral_indicator hAm, show (fun ω ↦ Am.indicator (fun ω ↦ (∑ j ∈ Finset.range m,
      (singleGameDraws σ (ω j) : ℝ≥0∞)) + (n : ℝ≥0∞)) ω) = fun ω ↦ (Ind.indicator val ∘ ψ)
      (s.restrict ω) from funext fun ω ↦ by
        by_cases hω : ω ∈ Am
        · simp only [Function.comp_apply, Set.indicator_of_mem hω,
            Set.indicator_of_mem ((hmem ω).1 hω), val, hev_ψ, Fin.val_castSucc, add_comm]
          congr 1; rw [Fin.sum_univ_eq_sum_range (fun k ↦ (singleGameDraws σ (ω k) : ℝ≥0∞)) m]
        · simp [hω, mt (hmem ω).2],
    repeatedGamesMeasure_def, lintegral_restrict_infinitePi _ ((hval_meas.indicator
      hInd_meas).comp ψ.measurable)]; simp_rw [Function.comp_apply]
  rw [(measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ μ₀) e_s).lintegral_comp
    (hval_meas.indicator hInd_meas)]
  let μ_fin := Measure.pi fun _ : Fin (m + 1) ↦ μ₀
  have hsplit : ∫⁻ y, Ind.indicator val y ∂μ_fin = (∫⁻ _ in Ind, (n : ℝ≥0∞) ∂μ_fin) +
      ∑ j : Fin m, ∫⁻ y in Ind, (singleGameDraws σ (y j.castSucc) : ℝ≥0∞) ∂μ_fin := by
    rw [lintegral_indicator hInd_meas, lintegral_add_left measurable_const,
      lintegral_finsetSum (f := fun (j : Fin m) (y : Fin (m + 1) → Fin n → ℝ) ↦
        (singleGameDraws σ (y j.castSucc) : ℝ≥0∞)) _ fun j _ ↦ hm_cast.comp
        ((measurable_singleGameDraws n σ).comp (measurable_pi_apply j.castSucc))]
  have hconst_term : ∫⁻ _ in Ind, (n : ℝ≥0∞) ∂μ_fin =
      ENNReal.ofReal ((1 - p) ^ m * p * (n : ℝ)) := by
    rw [setLIntegral_const, Measure.pi_pi, prod_fail_win_eq σ (Fin.last m) T (by simp [T, W])
        (fun a ha ↦ by simp [T, F, show (a : ℕ) ≠ m from fun h ↦ ha (Fin.ext (by simp [h]))]),
      Fintype.card_fin, Nat.add_sub_cancel, ← ENNReal.ofReal_natCast, mul_comm (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg h1p_nn m) hp_pos.le)]
  have hcoord_term (j : Fin m) : ∫⁻ y in Ind, (singleGameDraws σ (y j.castSucc) : ℝ≥0∞) ∂μ_fin =
      ENNReal.ofReal ((1 - p) ^ m * p * E) := by
    let i₀ : Fin (m + 1) := j.castSucc
    let Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin n → ℝ) i₀
    let Ind' : Set ((Fin n → ℝ) × (Fin m → Fin n → ℝ)) :=
      (T i₀) ×ˢ (Set.univ.pi fun r : Fin m ↦ T (i₀.succAbove r))
    have hInd_pre : Ind = Φ ⁻¹' Ind' := Set.ext fun y ↦ by
      simp only [Ind, Ind', Set.mem_pi, Set.mem_univ, true_implies, Set.mem_preimage,
        Set.mem_prod, Φ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
      exact ⟨fun hy ↦ ⟨hy i₀, fun r ↦ hy _⟩, fun ⟨h0, hr⟩ k ↦ (eq_or_ne k i₀).elim
        (fun hk ↦ hk ▸ h0) fun hne ↦ (Fin.exists_succAbove_eq hne).elim fun r hr' ↦ hr' ▸ hr r⟩
    have hInd'_meas : MeasurableSet Ind' :=
      (hT_meas i₀).prod (MeasurableSet.univ_pi fun r ↦ hT_meas _)
    let qf : (Fin n → ℝ) × (Fin m → Fin n → ℝ) → ℝ≥0∞ :=
      fun q ↦ (singleGameDraws σ q.1 : ℝ≥0∞)
    have hq_meas : Measurable qf :=
      hm_cast.comp ((measurable_singleGameDraws n σ).comp measurable_fst)
    rw [← lintegral_indicator hInd_meas, hInd_pre]
    change ∫⁻ y, Ind'.indicator qf (Φ y) ∂(Measure.pi fun _ ↦ μ₀) = _
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₀) i₀).lintegral_comp
        (hq_meas.indicator hInd'_meas), lintegral_indicator hInd'_meas,
      setLIntegral_prod _ hq_meas.aemeasurable, show T i₀ = F by simp [T, i₀, j.isLt.ne]]
    have hother : (Measure.pi fun _ : Fin m ↦ μ₀) (Set.univ.pi fun r : Fin m ↦
        T (i₀.succAbove r)) = ENNReal.ofReal ((1 - p) ^ (m - 1) * p) := by
      obtain ⟨r_last, hr_last⟩ :=
        Fin.exists_succAbove_eq (show Fin.last m ≠ i₀ from (Fin.castSucc_lt_last j).ne.symm)
      rw [Measure.pi_pi, prod_fail_win_eq σ r_last _ (by simp [hr_last, T, W]) fun r hr ↦ by
        have hne : ((i₀.succAbove r : Fin (m + 1)) : ℕ) ≠ m := fun h ↦
          hr (Fin.succAbove_right_injective ((Fin.ext h).trans hr_last.symm))
        simp [T, F, hne], Fintype.card_fin]
    dsimp only [μ₀, qf]; simp_rw [setLIntegral_const]
    rw [hother, lintegral_mul_const _ (show Measurable fun x ↦ (singleGameDraws σ x : ℝ≥0∞) from
        hm_cast.comp (measurable_singleGameDraws n σ)),
      single_game_fail_lintegral hn σ, ← ENNReal.ofReal_mul (mul_nonneg h1p_nn hE_nn)]
    congr 1; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := j.isLt; omega : m ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]; ring
  rw [hsplit, hconst_term, Finset.sum_congr rfl fun j _ ↦ hcoord_term j, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- **Main Expectation Theorem**: for `n ≥ 2` and any measurable strategy `σ`, the total number
of draws until first win is integrable with exact expectation
`n + (1 / winProb n σ - 1) * elimTurnExpectation n σ`. -/
theorem expected_totalDrawsUntilWin {n : ℕ} (hn : 2 ≤ n) (σ : BlindStrategy) :
    Integrable (fun ω ↦ (totalDrawsUntilWin n σ ω : ℝ)) (repeatedGamesMeasure n) ∧
      ∫ ω, (totalDrawsUntilWin n σ ω : ℝ) ∂(repeatedGamesMeasure n) =
        (n : ℝ) + (1 / winProb n σ - 1) * elimTurnExpectation n σ := by
  set p := winProb n σ; set E := elimTurnExpectation n σ
  set W : Set (Fin n → ℝ) := {x | blindSequenceWin n σ x}
  have hWm := measurableSet_blindSequenceWin n σ
  have hp_pos : 0 < p := winProb_pos n σ; have hp_le1 : p ≤ 1 := winProb_le_one n σ
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.2 hp_le1
  have hE_nn : 0 ≤ E := integral_nonneg fun k ↦ Nat.cast_nonneg k
  let A : ℕ → Set (ℕ → Fin n → ℝ) := fun m ↦
    {ω | (∀ j < m, ¬ blindSequenceWin n σ (ω j)) ∧ blindSequenceWin n σ (ω m)}
  let g : ℕ → (ℕ → Fin n → ℝ) → ℝ≥0∞ := fun m ω ↦
    (∑ j ∈ Finset.range m, (singleGameDraws σ (ω j) : ℝ≥0∞)) + (n : ℝ≥0∞)
  have hA_meas (m : ℕ) : MeasurableSet (A m) := (MeasurableSet.pi (Finset.countable_toSet _)
    fun j _ ↦ by split_ifs <;> [exact hWm; exact hWm.compl]).congr
      (Set.ext fun ω ↦ (mem_pi_firstWin W m ω).symm)
  have hA_disj : Pairwise fun m₁ m₂ ↦ Disjoint (A m₁) (A m₂) := fun m₁ m₂ hne ↦
    Set.disjoint_left.2 fun ω h₁ h₂ ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ h₂.1 m₁ h h₁.2) (fun h ↦ h₁.1 m₂ h h₂.2)
  have hterm_eq (ω : ℕ → Fin n → ℝ) :
      (totalDrawsUntilWin n σ ω : ℝ≥0∞) = ∑' m : ℕ, (A m).indicator (g m) ω := by
    classical
    by_cases hwin : ∃ m : ℕ, blindSequenceWin n σ (ω m)
    · set m₀ := firstWinGame n σ ω
      have hm₀ : ω ∈ A m₀ := by
        rw [show m₀ = Nat.find hwin by simp [m₀, firstWinGame, hwin]]
        exact ⟨fun j hj ↦ Nat.find_min hwin hj, Nat.find_spec hwin⟩
      rw [tsum_eq_single m₀ fun m hm ↦ Set.indicator_of_notMem
          (fun hmem ↦ Set.disjoint_left.1 (hA_disj hm) hmem hm₀) _, Set.indicator_of_mem hm₀]
      simp [totalDrawsUntilWin, hwin, m₀, g]
    · rw [tsum_congr fun m ↦ Set.indicator_of_notMem (f := g m)
          (fun (hm : ω ∈ A m) ↦ hwin ⟨m, hm.2⟩), tsum_zero]
      simp [totalDrawsUntilWin, hwin]
  have hf_meas (m : ℕ) : Measurable fun ω : ℕ → Fin n → ℝ ↦ (A m).indicator (g m) ω :=
    Measurable.indicator ((Finset.measurable_sum _ fun j _ ↦ measurable_from_top.comp
      ((measurable_singleGameDraws n σ).comp (measurable_pi_apply j))).add measurable_const)
      (hA_meas m)
  have hsum_tot : HasSum (fun m : ℕ ↦ (1 - p) ^ m * p * ((n : ℝ) + (m : ℝ) * E))
      ((n : ℝ) + (1 / p - 1) * E) := by
    have h1 := (ProbabilityTheory.hasSum_one_geometricMeasure
      (fun h ↦ hp_pos.ne' (congrArg Subtype.val h) :
        (⟨p, hp_pos.le, hp_le1⟩ : unitInterval) ≠ 0)).mul_right (n : ℝ)
    rw [one_mul] at h1
    have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg h1p_nn]; linarith : ‖1 - p‖ < 1)).mul_right (p * E)
    rw [show (1 - p) / (1 - (1 - p)) ^ 2 * (p * E) = (1 / p - 1) * E by
      field_simp [hp_pos.ne']; ring] at h2
    convert h1.add h2 using 1; funext m; dsimp only; ring
  have hlint_eq : ∫⁻ ω, (totalDrawsUntilWin n σ ω : ℝ≥0∞) ∂(repeatedGamesMeasure n) =
      ENNReal.ofReal ((n : ℝ) + (1 / p - 1) * E) := by
    rw [show (fun ω ↦ (totalDrawsUntilWin n σ ω : ℝ≥0∞)) = fun ω ↦
        ∑' m : ℕ, (A m).indicator (g m) ω from funext hterm_eq,
      lintegral_tsum (fun m ↦ (hf_meas m).aemeasurable),
      tsum_congr fun m ↦ (lintegral_indicator (hA_meas m) _).trans
        (failWin_block_lintegral hn σ m (hA_meas m)),
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_tot.summable, hsum_tot.tsum_eq]
  have hm_draws : Measurable fun ω : ℕ → Fin n → ℝ ↦ (totalDrawsUntilWin n σ ω : ℝ) :=
    measurable_from_top.comp (measurable_totalDrawsUntilWin n σ)
  refine ⟨⟨hm_draws.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_natCast]; rw [hlint_eq]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
        hm_draws.aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
    rw [hlint_eq, ENNReal.toReal_ofReal (add_nonneg (Nat.cast_nonneg n)
      (mul_nonneg (sub_nonneg.2 (one_le_one_div hp_pos hp_le1)) hE_nn))]

/-! ### Expected-Draws Formula Counterexample -/

/-- For `n = 2`, on the failure event `{x | ¬ blindSequenceWin 2 σ x}` a.s. the first draw lies
in `(0, 1)`, so turn `0` succeeds and elimination occurs on turn `1` (`singleGameDraws = 2`),
giving `elimTurnExpectation 2 σ = 2`. -/
theorem elimTurnExpectation_two (σ : BlindStrategy) : elimTurnExpectation 2 σ = 2 := by
  set F : Set (Fin 2 → ℝ) := {x | ¬ blindSequenceWin 2 σ x}
  have hFm : MeasurableSet F := (measurableSet_blindSequenceWin 2 σ).compl
  have : IsProbabilityMeasure ((uniformPiMeasure 2)[| F]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (by rw [uniformPiMeasure_fail_eq]; exact
      (ENNReal.ofReal_pos.2 (sub_pos.2 (winProb_lt_one_of_two_le le_rfl σ))).ne')
  have hae_x0 : ∀ᵐ x ∂(uniformPiMeasure 2), x 0 ∈ Ioo (0 : ℝ) 1 := by
    have h01 : TauCeti.Probability.uniformMeasure 0 1 (Ioo (0 : ℝ) 1) = 1 := by
      rw [TauCeti.Probability.uniformMeasure_apply, inter_eq_left.2 Ioo_subset_Ioc_self,
        Real.volume_Ioo]; norm_num
    rw [ae_iff, show {x : Fin 2 → ℝ | ¬ x 0 ∈ Ioo (0 : ℝ) 1} = Set.univ.pi (fun i : Fin 2 ↦
        if i = 0 then (Ioo (0 : ℝ) 1)ᶜ else Set.univ) by ext x; simp,
      uniformPiMeasure_pi, Fin.prod_univ_two]
    simp [measure_compl measurableSet_Ioo (measure_ne_top _ _), h01]
  have hae_draws : ∀ᵐ x ∂((uniformPiMeasure 2)[| F]), (singleGameDraws σ x : ℝ) = 2 := by
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le hae_x0,
      ProbabilityTheory.ae_cond_mem hFm] with x hx0 hfail
    have hp1 : (playPrefix σ x 1).isSome := by
      rw [playPrefix_succ σ x zero_lt_two, playPrefix_zero, Option.bind_some]
      change (playStep σ (emptyPartialState 2) (x 0)).isSome; rw [playStep_empty_eq σ hx0]; rfl
    cases h : eliminationTurn σ x with
    | none => exact absurd h ((blindSequenceWin_iff_eliminationTurn_eq_none 2 σ x).not.1 hfail)
    | some t =>
      by_cases ht0 : t = 0
      · subst ht0; have h0 := ((eliminationTurn_eq_some_iff σ x 0).1 h).1
        rw [Fin.val_zero, zero_add] at h0; rw [h0] at hp1; simp at hp1
      · simp [h, show t = 1 from Fin.ext (by omega)]
  rw [elimTurnExpectation_def, elimTurnMeasure_def, integral_map
      (measurable_singleGameDraws 2 σ).aemeasurable
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
    integral_congr_ae hae_draws, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Explicit counterexample showing the sign error in the expected-draws formula: for `n = 2`
under the equal-spacing strategy (`p_2 = 3 / 4`, `E[f_2^{ES}] = 2`), the actual expected total
draws until first win is `8 / 3`, whereas the formula with `+ 1` evaluates to `20 / 3`. -/
theorem section5_formula_counterexample :
    elimTurnExpectation 2 equalSpacingStrategy = 2 ∧
      ∫ ω, (totalDrawsUntilWin 2 equalSpacingStrategy ω : ℝ) ∂(repeatedGamesMeasure 2) = 8 / 3 ∧
      (2 : ℝ) + (1 / winProb 2 equalSpacingStrategy + 1) *
        elimTurnExpectation 2 equalSpacingStrategy = 20 / 3 ∧
      ∫ ω, (totalDrawsUntilWin 2 equalSpacingStrategy ω : ℝ) ∂(repeatedGamesMeasure 2) ≠
        (2 : ℝ) + (1 / winProb 2 equalSpacingStrategy + 1) *
          elimTurnExpectation 2 equalSpacingStrategy := by
  have hE := elimTurnExpectation_two equalSpacingStrategy
  have hwin : winProb 2 equalSpacingStrategy = 3 / 4 := by rw [← esWinProb_def, esWinProb_two]
  have hexp := (expected_totalDrawsUntilWin (le_rfl : 2 ≤ 2) equalSpacingStrategy).2
  rw [hE, hwin] at hexp
  exact ⟨hE, by rw [hexp]; norm_num, by rw [hE, hwin]; norm_num, by rw [hexp, hE, hwin]; norm_num⟩

end Papers.arxiv_2311_16084
