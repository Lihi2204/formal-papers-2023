module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16700.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Relation

/-!
# Frozen-Tape Walks, Transition Tables, and `ForgettingLA` Decomposition

This module defines word-independent walks on `▷ Z^∞` (`ZStep`, `ZWalk`), transition tables
`transTable M m` (`τ_m` from Section 3 of `arXiv:2307.16700`), frozen-tape excursions
`ZExcursion`, and the exact operational bridge connecting `ForgettingLA` computations to
`transTable` via `FirstReaches`, `cellAdvance`, and `acceptsFromRend`.

## Main definitions

- `flipDir`, `flipForgot`: left/right reflection of `Z`-transitions.
- `ZStep`, `ZWalk`: word-independent transitions and bounded walks on `▷ Z^∞`.
- `ZExcursion`, `transTable`: frozen-tape excursions and transition tables `τ_m`.
- `FirstReaches`, `cellAdvance`, `acceptsFromRend`: one-cell first-reach advance and right
  end-marker acceptance determined purely by `τ_m`.

## Main results

- `transTable_zero`: `τ_0(p, q)` holds iff `(q, .right) ∈ M.δ p .lend`.
- `firstReaches_zero`, `firstReaches_prefix`, `firstReaches_append_singleton`,
  `mem_accepts_iff_firstReaches`: exact inductive simulation interface for `ToOneWay`.
- `firstReaches_deterministic`, `cellAdvance_deterministic`: uniqueness for `D-F-1-LA`s.
-/

public section

namespace Papers.arxiv_2307_16700

variable {α : Type*} {Q : Type*}

/-! ### 1. Word-independent frozen-tape walks -/

/-- Reverse a head movement direction. -/
def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

@[simp]
theorem flipDir_flipDir (d : Dir) : flipDir (flipDir d) = d := by
  cases d <;> rfl

/-- Single step of `M` on `▷ Z^∞` (`0` reads `▷`, positions `≥ 1` read `Z`). -/
def ZStep (M : ForgettingLA α Q) (c₁ c₂ : Q × ℕ) : Prop :=
  if c₁.2 = 0 then
    (c₂.1, .right) ∈ M.δ c₁.1 .lend ∧ c₂.2 = 1
  else
    ((c₂.1, .right) ∈ M.δ c₁.1 .forgot ∧ c₂.2 = c₁.2 + 1) ∨
    ((c₂.1, .left) ∈ M.δ c₁.1 .forgot ∧ c₂.2 = c₁.2 - 1)

theorem zStep_zero_iff {M : ForgettingLA α Q} {p q : Q} {j : ℕ} :
    ZStep M (p, 0) (q, j) ↔ (q, .right) ∈ M.δ p .lend ∧ j = 1 := by
  simp [ZStep]

theorem zStep_pos_iff {M : ForgettingLA α Q} {p q : Q} {i j : ℕ} (hi : i ≠ 0) :
    ZStep M (p, i) (q, j) ↔
      ((q, .right) ∈ M.δ p .forgot ∧ j = i + 1) ∨
      ((q, .left) ∈ M.δ p .forgot ∧ j = i - 1) := by
  simp [ZStep, hi]

/-- A walk of length `T` on `▷ Z^∞` whose positions strictly before step `T` lie in `[lo, hi]`. -/
structure ZWalk (M : ForgettingLA α Q) (lo hi T : ℕ) where
  /-- Sequence of `(state, position)` pairs. -/
  cfg : Fin (T + 1) → Q × ℕ
  /-- Each consecutive pair is a valid `ZStep`. -/
  step_valid : ∀ t : Fin T, ZStep M (cfg t.castSucc) (cfg t.succ)
  /-- All positions strictly before time `T` lie in `[lo, hi]`. -/
  in_bounds : ∀ t : Fin T, lo ≤ (cfg t.castSucc).2 ∧ (cfg t.castSucc).2 ≤ hi

/-- Mirror automaton obtained from `M` by flipping `.left ↔ .right` on the frozen symbol `Z`. -/
def flipForgot (M : ForgettingLA α Q) : ForgettingLA α Q where
  δ q s := match s with
    | .forgot => { p | (p.1, flipDir p.2) ∈ M.δ q .forgot }
    | other => M.δ q other
  start := M.start
  accept := M.accept

theorem flipForgot_flipForgot (M : ForgettingLA α Q) : flipForgot (flipForgot M) = M := by
  cases M
  simp only [flipForgot]
  congr 1
  funext q s
  cases s <;> simp

theorem flipForgot_isDeterministic {M : ForgettingLA α Q} (hdet : M.IsDeterministic) :
    (flipForgot M).IsDeterministic := by
  rw [ForgettingLA.isDeterministic_iff] at hdet ⊢
  intro q s p₁ h1 p₂ h2
  cases s with
  | forgot =>
    have h1' : (p₁.1, flipDir p₁.2) ∈ M.δ q .forgot := h1
    have h2' : (p₂.1, flipDir p₂.2) ∈ M.δ q .forgot := h2
    have heq := hdet q .forgot h1' h2'
    exact Prod.ext (Prod.mk.inj heq).1
      (by have hd := (Prod.mk.inj heq).2; rw [← flipDir_flipDir p₁.2, hd, flipDir_flipDir])
  | lend => exact hdet q .lend h1 h2
  | rend => exact hdet q .rend h1 h2
  | input a => exact hdet q (.input a) h1 h2

theorem zStep_pos_diff {M : ForgettingLA α Q} {c₁ c₂ : Q × ℕ} (h : ZStep M c₁ c₂) :
    (c₁.2 = 0 ∧ c₂.2 = 1) ∨ (1 ≤ c₁.2 ∧ (c₂.2 = c₁.2 + 1 ∨ c₂.2 = c₁.2 - 1)) := by
  unfold ZStep at h
  by_cases h0 : c₁.2 = 0
  · rw [ite_eq_left h0] at h
    exact Or.inl ⟨h0, h.2⟩
  · rw [ite_eq_right h0] at h
    rcases h with ⟨-, hr⟩ | ⟨-, hl⟩
    · exact Or.inr ⟨by omega, Or.inl hr⟩
    · exact Or.inr ⟨by omega, Or.inr hl⟩

theorem zStep_shift_right {M : ForgettingLA α Q} {c₁ c₂ : Q × ℕ} (h : ZStep M c₁ c₂)
    (h1 : 1 ≤ c₁.2) (Δ : ℕ) :
    ZStep M (c₁.1, c₁.2 + Δ) (c₂.1, c₂.2 + Δ) := by
  unfold ZStep at h ⊢
  have h0 : c₁.2 ≠ 0 := by omega
  have h0' : c₁.2 + Δ ≠ 0 := by omega
  rw [ite_eq_right h0] at h
  rw [ite_eq_right h0']
  rcases h with ⟨hr, hp⟩ | ⟨hl, hp⟩
  · exact Or.inl ⟨hr, by omega⟩
  · exact Or.inr ⟨hl, by omega⟩

theorem zStep_shift_left {M : ForgettingLA α Q} {c₁ c₂ : Q × ℕ} (h : ZStep M c₁ c₂)
    {Δ : ℕ} (h1 : Δ < c₁.2) :
    ZStep M (c₁.1, c₁.2 - Δ) (c₂.1, c₂.2 - Δ) := by
  unfold ZStep at h ⊢
  have h0 : c₁.2 ≠ 0 := by omega
  have h0' : c₁.2 - Δ ≠ 0 := by omega
  rw [ite_eq_right h0] at h
  rw [ite_eq_right h0']
  rcases h with ⟨hr, hp⟩ | ⟨hl, hp⟩
  · exact Or.inl ⟨hr, by omega⟩
  · exact Or.inr ⟨hl, by omega⟩

theorem zStep_flip {M : ForgettingLA α Q} {c₁ c₂ : Q × ℕ} (h : ZStep M c₁ c₂)
    {H : ℕ} (h1 : 1 ≤ c₁.2) (hH : c₁.2 < H) :
    ZStep (flipForgot M) (c₁.1, H - c₁.2) (c₂.1, H - c₂.2) := by
  unfold ZStep at h ⊢
  have h0 : c₁.2 ≠ 0 := by omega
  have h0' : H - c₁.2 ≠ 0 := by omega
  rw [ite_eq_right h0] at h
  rw [ite_eq_right h0']
  rcases h with ⟨hr, hp⟩ | ⟨hl, hp⟩
  · exact Or.inr ⟨by simpa [flipForgot, flipDir] using hr, by omega⟩
  · exact Or.inl ⟨by simpa [flipForgot, flipDir] using hl, by omega⟩

theorem zStep_deterministic {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {c c₁ c₂ : Q × ℕ} (h1 : ZStep M c c₁) (h2 : ZStep M c c₂) : c₁ = c₂ := by
  rw [ForgettingLA.isDeterministic_iff] at hdet
  unfold ZStep at h1 h2
  by_cases h0 : c.2 = 0
  · rw [ite_eq_left h0] at h1 h2
    have heq := hdet c.1 .lend h1.1 h2.1
    exact Prod.ext (Prod.mk.inj heq).1 (h1.2.trans h2.2.symm)
  · rw [ite_eq_right h0] at h1 h2
    rcases h1 with ⟨hr1, hp1⟩ | ⟨hl1, hp1⟩ <;> rcases h2 with ⟨hr2, hp2⟩ | ⟨hl2, hp2⟩
    · exact Prod.ext (Prod.mk.inj (hdet c.1 .forgot hr1 hr2)).1 (hp1.trans hp2.symm)
    · cases (Prod.mk.inj (hdet c.1 .forgot hr1 hl2)).2
    · cases (Prod.mk.inj (hdet c.1 .forgot hl1 hr2)).2
    · exact Prod.ext (Prod.mk.inj (hdet c.1 .forgot hl1 hl2)).1 (hp1.trans hp2.symm)

/-- Extract the contiguous subwalk `[a, b]` of a `ZWalk`. -/
def ZWalk.subwalk {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T) : ZWalk M lo hi (b - a) where
  cfg i := w.cfg ⟨a + i.val, by omega⟩
  step_valid t := by
    have hstep := w.step_valid ⟨a + t.val, by omega⟩
    have h1 : (⟨a + t.val, by omega⟩ : Fin T).castSucc = ⟨a + t.castSucc.val, by omega⟩ := rfl
    have h2 : (⟨a + t.val, by omega⟩ : Fin T).succ = ⟨a + t.succ.val, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h1, h2] at hstep
    exact hstep
  in_bounds t := w.in_bounds ⟨a + t.val, by omega⟩

theorem ZWalk.subwalk_cfg {M : ForgettingLA α Q} {lo hi T a b : ℕ} (w : ZWalk M lo hi T)
    (hab : a ≤ b) (hb : b ≤ T) (i : Fin (b - a + 1)) :
    (w.subwalk hab hb).cfg i = w.cfg ⟨a + i.val, by omega⟩ := by
  unfold ZWalk.subwalk; rfl

theorem ZWalk.subwalk_zero {M : ForgettingLA α Q} {lo hi T a b : ℕ} (w : ZWalk M lo hi T)
    (hab : a ≤ b) (hb : b ≤ T) :
    (w.subwalk hab hb).cfg 0 = w.cfg ⟨a, by omega⟩ := by
  unfold ZWalk.subwalk; rfl

theorem ZWalk.subwalk_last {M : ForgettingLA α Q} {lo hi T a b : ℕ} (w : ZWalk M lo hi T)
    (hab : a ≤ b) (hb : b ≤ T) :
    (w.subwalk hab hb).cfg (Fin.last (b - a)) = w.cfg ⟨b, by omega⟩ := by
  change w.cfg ⟨a + (Fin.last (b - a)).val, by omega⟩ = w.cfg ⟨b, by omega⟩
  congr 1; exact Fin.ext (by simp [Fin.last]; omega)

/-- Widen the position bounds of a `ZWalk` without changing its configurations. -/
def ZWalk.widen {M : ForgettingLA α Q} {lo hi lo' hi' T : ℕ} (w : ZWalk M lo hi T)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : ZWalk M lo' hi' T where
  cfg := w.cfg
  step_valid := w.step_valid
  in_bounds t := ⟨le_trans hlo (w.in_bounds t).1, le_trans (w.in_bounds t).2 hhi⟩

/-- Transport a `ZWalk` across an automaton equality without altering `.cfg`. -/
def ZWalk.castAutomaton {M₁ M₂ : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M₁ lo hi T)
    (hM : M₁ = M₂) : ZWalk M₂ lo hi T where
  cfg := w.cfg
  step_valid t := hM ▸ w.step_valid t
  in_bounds := w.in_bounds

theorem ZWalk.widen_cfg {M : ForgettingLA α Q} {lo hi lo' hi' T : ℕ} (w : ZWalk M lo hi T)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (i : Fin (T + 1)) :
    (w.widen hlo hhi).cfg i = w.cfg i := by unfold ZWalk.widen; rfl

theorem ZWalk.castAutomaton_cfg {M₁ M₂ : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M₁ lo hi T)
    (hM : M₁ = M₂) (i : Fin (T + 1)) :
    (w.castAutomaton hM).cfg i = w.cfg i := by unfold ZWalk.castAutomaton; rfl

/-- Concatenate two `ZWalk`s sharing a common endpoint. -/
def ZWalk.append {M : ForgettingLA α Q} {lo hi T₁ T₂ : ℕ}
    (w₁ : ZWalk M lo hi T₁) (w₂ : ZWalk M lo hi T₂)
    (hjoin : w₁.cfg (Fin.last T₁) = w₂.cfg 0) : ZWalk M lo hi (T₁ + T₂) where
  cfg i :=
    if h : i.val ≤ T₁ then w₁.cfg ⟨i.val, Nat.lt_succ_of_le h⟩
    else w₂.cfg ⟨i.val - T₁, by omega⟩
  step_valid t := by
    by_cases hlt : t.val < T₁
    · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
      have h2 : t.succ.val ≤ T₁ := by simp; omega
      simp only [h1, h2, ↓reduceDIte]
      exact w₁.step_valid ⟨t.val, hlt⟩
    · by_cases heq : t.val = T₁
      · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
        have h2 : ¬ t.succ.val ≤ T₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hc1 : w₁.cfg ⟨t.castSucc.val, Nat.lt_succ_of_le h1⟩ = w₂.cfg 0 := by
          rw [← hjoin]; congr 1; exact Fin.ext (by simp [Fin.last, heq])
        have hc2 : (⟨t.succ.val - T₁, by omega⟩ : Fin (T₂ + 1)) =
            (⟨0, by omega⟩ : Fin T₂).succ := Fin.ext (by simp [heq])
        rw [hc1, hc2]
        exact w₂.step_valid ⟨0, by omega⟩
      · have h1 : ¬ t.castSucc.val ≤ T₁ := by simp; omega
        have h2 : ¬ t.succ.val ≤ T₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hstep := w₂.step_valid ⟨t.val - T₁, by omega⟩
        have hc1 : (⟨t.val - T₁, by omega⟩ : Fin T₂).castSucc =
            ⟨t.castSucc.val - T₁, by omega⟩ := Fin.ext (by simp)
        have hc2 : (⟨t.val - T₁, by omega⟩ : Fin T₂).succ =
            ⟨t.succ.val - T₁, by omega⟩ := Fin.ext (by simp; omega)
        rw [hc1, hc2] at hstep
        exact hstep
  in_bounds t := by
    by_cases hlt : t.val < T₁
    · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
      simp only [h1, ↓reduceDIte]
      exact w₁.in_bounds ⟨t.val, hlt⟩
    · by_cases heq : t.val = T₁
      · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
        simp only [h1, ↓reduceDIte]
        have hc1 : w₁.cfg ⟨t.castSucc.val, Nat.lt_succ_of_le h1⟩ = w₂.cfg 0 := by
          rw [← hjoin]; congr 1; exact Fin.ext (by simp [Fin.last, heq])
        rw [hc1]
        exact w₂.in_bounds ⟨0, by omega⟩
      · have h1 : ¬ t.castSucc.val ≤ T₁ := by simp; omega
        simp only [h1, ↓reduceDIte]
        exact w₂.in_bounds ⟨t.val - T₁, by omega⟩

theorem ZWalk.append_cfg_left {M : ForgettingLA α Q} {lo hi T₁ T₂ : ℕ}
    (w₁ : ZWalk M lo hi T₁) (w₂ : ZWalk M lo hi T₂)
    (hjoin : w₁.cfg (Fin.last T₁) = w₂.cfg 0) {i : Fin (T₁ + T₂ + 1)} (hi : i.val ≤ T₁) :
    (w₁.append w₂ hjoin).cfg i = w₁.cfg ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  unfold ZWalk.append; exact dite_eq_left hi

theorem ZWalk.append_cfg_right {M : ForgettingLA α Q} {lo hi T₁ T₂ : ℕ}
    (w₁ : ZWalk M lo hi T₁) (w₂ : ZWalk M lo hi T₂)
    (hjoin : w₁.cfg (Fin.last T₁) = w₂.cfg 0) {i : Fin (T₁ + T₂ + 1)} (hi : ¬ i.val ≤ T₁) :
    (w₁.append w₂ hjoin).cfg i = w₂.cfg ⟨i.val - T₁, by omega⟩ := by
  unfold ZWalk.append; exact dite_eq_right hi

theorem ZWalk.append_zero {M : ForgettingLA α Q} {lo hi T₁ T₂ : ℕ}
    (w₁ : ZWalk M lo hi T₁) (w₂ : ZWalk M lo hi T₂)
    (hjoin : w₁.cfg (Fin.last T₁) = w₂.cfg 0) :
    (w₁.append w₂ hjoin).cfg 0 = w₁.cfg 0 := by
  simp [ZWalk.append]

theorem ZWalk.append_last {M : ForgettingLA α Q} {lo hi T₁ T₂ : ℕ}
    (w₁ : ZWalk M lo hi T₁) (w₂ : ZWalk M lo hi T₂)
    (hjoin : w₁.cfg (Fin.last T₁) = w₂.cfg 0) :
    (w₁.append w₂ hjoin).cfg (Fin.last (T₁ + T₂)) = w₂.cfg (Fin.last T₂) := by
  by_cases hT2 : T₂ = 0
  · subst hT2
    have hle : (Fin.last (T₁ + 0)).val ≤ T₁ := by simp [Fin.last]
    simp only [ZWalk.append, hle, ↓reduceDIte]
    have hi : (⟨(Fin.last (T₁ + 0)).val, Nat.lt_succ_of_le hle⟩ : Fin (T₁ + 1)) = Fin.last T₁ :=
      Fin.ext (by simp [Fin.last])
    rw [hi, hjoin]
    rfl
  · have hnot : ¬ (Fin.last (T₁ + T₂)).val ≤ T₁ := by simp [Fin.last]; omega
    simp only [ZWalk.append, hnot, ↓reduceDIte]
    have hi : (⟨(Fin.last (T₁ + T₂)).val - T₁, by omega⟩ : Fin (T₂ + 1)) = Fin.last T₂ :=
      Fin.ext (by simp [Fin.last])
    rw [hi]

/-- Shift all positions of a positive-lower-bound `ZWalk` right by `Δ`. -/
def ZWalk.shiftRight {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    (hlo : 1 ≤ lo) (Δ : ℕ) : ZWalk M (lo + Δ) (hi + Δ) T where
  cfg i := ((w.cfg i).1, (w.cfg i).2 + Δ)
  step_valid t := zStep_shift_right (w.step_valid t) (le_trans hlo (w.in_bounds t).1) Δ
  in_bounds t := ⟨by have := (w.in_bounds t).1; omega, by have := (w.in_bounds t).2; omega⟩

theorem ZWalk.shiftRight_cfg {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    (hlo : 1 ≤ lo) (Δ : ℕ) (i : Fin (T + 1)) :
    (w.shiftRight hlo Δ).cfg i = ((w.cfg i).1, (w.cfg i).2 + Δ) := by
  unfold ZWalk.shiftRight; rfl

/-- Shift all positions of a `ZWalk` left by `Δ < lo`. -/
def ZWalk.shiftLeft {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    {Δ : ℕ} (hlo : Δ < lo) : ZWalk M (lo - Δ) (hi - Δ) T where
  cfg i := ((w.cfg i).1, (w.cfg i).2 - Δ)
  step_valid t := zStep_shift_left (w.step_valid t) (lt_of_lt_of_le hlo (w.in_bounds t).1)
  in_bounds t := ⟨by have := (w.in_bounds t).1; omega, by have := (w.in_bounds t).2; omega⟩

theorem ZWalk.shiftLeft_cfg {M : ForgettingLA α Q} {lo hi T Δ : ℕ} (w : ZWalk M lo hi T)
    (hlo : Δ < lo) (i : Fin (T + 1)) :
    (w.shiftLeft hlo).cfg i = ((w.cfg i).1, (w.cfg i).2 - Δ) := by
  unfold ZWalk.shiftLeft; rfl

/-- Reflect a pure-`Z` walk in `[1, hi]` via `i ↦ (hi + 1) - i` into a walk of `flipForgot M`. -/
def ZWalk.flip {M : ForgettingLA α Q} {hi T : ℕ} (w : ZWalk M 1 hi T) :
    ZWalk (flipForgot M) 1 hi T where
  cfg i := ((w.cfg i).1, (hi + 1) - (w.cfg i).2)
  step_valid t :=
    zStep_flip (w.step_valid t) (w.in_bounds t).1 (by have := (w.in_bounds t).2; omega)
  in_bounds t := by have := w.in_bounds t; exact ⟨by omega, by omega⟩

theorem ZWalk.flip_cfg {M : ForgettingLA α Q} {hi T : ℕ} (w : ZWalk M 1 hi T) (i : Fin (T + 1)) :
    w.flip.cfg i = ((w.cfg i).1, (hi + 1) - (w.cfg i).2) := by
  unfold ZWalk.flip; rfl

/-- Discrete IVT: first time in `[t₀, t₁]` reaching position `≥ target`. -/
theorem ZWalk.exists_first_ge {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    {t₀ t₁ target : ℕ} (h01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hstart : (w.cfg ⟨t₀, by omega⟩).2 ≤ target) (hend : target ≤ (w.cfg ⟨t₁, by omega⟩).2) :
    ∃ t : ℕ, ∃ ht : t₀ ≤ t ∧ t ≤ t₁,
      (w.cfg ⟨t, by omega⟩).2 = target ∧
      ∀ s : ℕ, t₀ ≤ s → (hst : s < t) → (w.cfg ⟨s, by omega⟩).2 < target := by
  classical
  have hex : ∃ d : ℕ, ∃ hd : t₀ + d ≤ t₁, target ≤ (w.cfg ⟨t₀ + d, by omega⟩).2 :=
    ⟨t₁ - t₀, by omega, by
      have : (⟨t₀ + (t₁ - t₀), by omega⟩ : Fin (T + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hend⟩
  let d := Nat.find hex
  obtain ⟨hd_le, hd_ge⟩ := Nat.find_spec hex
  change t₀ + d ≤ t₁ at hd_le
  change target ≤ (w.cfg ⟨t₀ + d, by omega⟩).2 at hd_ge
  refine ⟨t₀ + d, ⟨by omega, hd_le⟩, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · have : (⟨t₀ + d, by omega⟩ : Fin (T + 1)) = ⟨t₀, by omega⟩ := Fin.ext (by simp [hd0])
      rw [this] at hd_ge ⊢; omega
    · have hprev := Nat.find_min hex (by omega : d - 1 < d)
      push Not at hprev
      have hlt : (w.cfg ⟨t₀ + (d - 1), by omega⟩).2 < target := hprev (by omega)
      have hstep := zStep_pos_diff (w.step_valid ⟨t₀ + (d - 1), by omega⟩)
      have h1 : (⟨t₀ + (d - 1), by omega⟩ : Fin T).castSucc = ⟨t₀ + (d - 1), by omega⟩ := rfl
      have h2 : (⟨t₀ + (d - 1), by omega⟩ : Fin T).succ = ⟨t₀ + d, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h2] at hstep
      omega
  · intro s hs0 hst
    have hprev := Nat.find_min hex (by omega : s - t₀ < d)
    push Not at hprev
    have hlt := hprev (by omega)
    have heq : (⟨t₀ + (s - t₀), by omega⟩ : Fin (T + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [heq] at hlt
    exact hlt

/-- Discrete IVT: last time in `[t₀, t₁]` at position `≥ target`. -/
theorem ZWalk.exists_last_ge {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    {t₀ t₁ target : ℕ} (h01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hstart : target ≤ (w.cfg ⟨t₀, by omega⟩).2) (hend : (w.cfg ⟨t₁, by omega⟩).2 ≤ target) :
    ∃ t : ℕ, ∃ ht : t₀ ≤ t ∧ t ≤ t₁,
      (w.cfg ⟨t, by omega⟩).2 = target ∧
      ∀ s : ℕ, t < s → (hs1 : s ≤ t₁) → (w.cfg ⟨s, by omega⟩).2 < target := by
  classical
  have hex : ∃ d : ℕ, ∃ hd : d ≤ t₁ - t₀, target ≤ (w.cfg ⟨t₁ - d, by omega⟩).2 :=
    ⟨t₁ - t₀, le_rfl, by
      have : (⟨t₁ - (t₁ - t₀), by omega⟩ : Fin (T + 1)) = ⟨t₀, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this]; exact hstart⟩
  let d := Nat.find hex
  obtain ⟨hd_le, hd_ge⟩ := Nat.find_spec hex
  change d ≤ t₁ - t₀ at hd_le
  change target ≤ (w.cfg ⟨t₁ - d, by omega⟩).2 at hd_ge
  refine ⟨t₁ - d, ⟨by omega, by omega⟩, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · have : (⟨t₁ - d, by omega⟩ : Fin (T + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by simp [hd0])
      rw [this] at hd_ge ⊢; omega
    · have hprev := Nat.find_min hex (by omega : d - 1 < d)
      push Not at hprev
      have hlt : (w.cfg ⟨t₁ - (d - 1), by omega⟩).2 < target := hprev (by omega)
      have hstep := zStep_pos_diff (w.step_valid ⟨t₁ - d, by omega⟩)
      have h1 : (⟨t₁ - d, by omega⟩ : Fin T).castSucc = ⟨t₁ - d, by omega⟩ := rfl
      have h2 : (⟨t₁ - d, by omega⟩ : Fin T).succ = ⟨t₁ - (d - 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h2] at hstep
      omega
  · intro s hst hs1
    have hprev := Nat.find_min hex (by omega : t₁ - s < d)
    push Not at hprev
    have hlt := hprev (by omega)
    have heq : (⟨t₁ - (t₁ - s), by omega⟩ : Fin (T + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [heq] at hlt
    exact hlt

/-- Discrete IVT: first time in `[t₀, t₁]` reaching position `≤ target`. -/
theorem ZWalk.exists_first_le {M : ForgettingLA α Q} {lo hi T : ℕ} (w : ZWalk M lo hi T)
    {t₀ t₁ target : ℕ} (h01 : t₀ ≤ t₁) (ht1 : t₁ ≤ T)
    (hstart : target ≤ (w.cfg ⟨t₀, by omega⟩).2) (hend : (w.cfg ⟨t₁, by omega⟩).2 ≤ target) :
    ∃ t : ℕ, ∃ ht : t₀ ≤ t ∧ t ≤ t₁,
      (w.cfg ⟨t, by omega⟩).2 = target ∧
      ∀ s : ℕ, t₀ ≤ s → (hst : s < t) → target < (w.cfg ⟨s, by omega⟩).2 := by
  classical
  have hex : ∃ d : ℕ, ∃ hd : t₀ + d ≤ t₁, (w.cfg ⟨t₀ + d, by omega⟩).2 ≤ target :=
    ⟨t₁ - t₀, by omega, by
      have : (⟨t₀ + (t₁ - t₀), by omega⟩ : Fin (T + 1)) = ⟨t₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hend⟩
  let d := Nat.find hex
  obtain ⟨hd_le, hd_le_tgt⟩ := Nat.find_spec hex
  change t₀ + d ≤ t₁ at hd_le
  change (w.cfg ⟨t₀ + d, by omega⟩).2 ≤ target at hd_le_tgt
  refine ⟨t₀ + d, ⟨by omega, hd_le⟩, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · have : (⟨t₀ + d, by omega⟩ : Fin (T + 1)) = ⟨t₀, by omega⟩ := Fin.ext (by simp [hd0])
      rw [this] at hd_le_tgt ⊢; omega
    · have hprev := Nat.find_min hex (by omega : d - 1 < d)
      push Not at hprev
      have hgt : target < (w.cfg ⟨t₀ + (d - 1), by omega⟩).2 := hprev (by omega)
      have hstep := zStep_pos_diff (w.step_valid ⟨t₀ + (d - 1), by omega⟩)
      have h1 : (⟨t₀ + (d - 1), by omega⟩ : Fin T).castSucc = ⟨t₀ + (d - 1), by omega⟩ := rfl
      have h2 : (⟨t₀ + (d - 1), by omega⟩ : Fin T).succ = ⟨t₀ + d, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [h1, h2] at hstep
      omega
  · intro s hs0 hst
    have hprev := Nat.find_min hex (by omega : s - t₀ < d)
    push Not at hprev
    have hgt := hprev (by omega)
    have heq : (⟨t₀ + (s - t₀), by omega⟩ : Fin (T + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [heq] at hgt
    exact hgt

/-! ### 2. Transition tables and `ForgettingLA` operational bridge -/

/-- Frozen-tape excursion on `▷ Z^m`: starts at `(p, m - δ)`, stays `≤ m` until the last step,
and exits to `(q, m + 1)`. For `δ = 0`, this is the transition table `τ_m(p, q)`. -/
def ZExcursion (M : ForgettingLA α Q) (m δ : ℕ) (p q : Q) : Prop :=
  ∃ (T : ℕ) (w : ZWalk M 0 m T), w.cfg 0 = (p, m - δ) ∧ w.cfg (Fin.last T) = (q, m + 1)

theorem zExcursion_iff {M : ForgettingLA α Q} {m δ : ℕ} {p q : Q} :
    ZExcursion M m δ p q ↔
      ∃ (T : ℕ) (w : ZWalk M 0 m T), w.cfg 0 = (p, m - δ) ∧ w.cfg (Fin.last T) = (q, m + 1) := by
  unfold ZExcursion; rfl

/-- Transition table `τ_m : Q → Q → Prop` of `M` on a frozen segment `▷ Z^m`
(Section 3, lines 460–473 of `arXiv:2307.16700`). -/
def transTable (M : ForgettingLA α Q) (m : ℕ) (p q : Q) : Prop :=
  ZExcursion M m 0 p q

theorem transTable_eq_zExcursion {M : ForgettingLA α Q} {m : ℕ} {p q : Q} :
    transTable M m p q ↔ ZExcursion M m 0 p q := by
  unfold transTable; rfl

theorem transTable_iff {M : ForgettingLA α Q} {m : ℕ} {p q : Q} :
    transTable M m p q ↔
      ∃ (T : ℕ) (w : ZWalk M 0 m T), w.cfg 0 = (p, m) ∧ w.cfg (Fin.last T) = (q, m + 1) := by
  simp [transTable, ZExcursion]

theorem transTable_zero {M : ForgettingLA α Q} {p q : Q} :
    transTable M 0 p q ↔ (q, .right) ∈ M.δ p .lend := by
  rw [transTable_iff]
  constructor
  · rintro ⟨T, w, h0, hlast⟩
    cases T with
    | zero =>
      have := h0.symm.trans hlast
      simp at this
    | succ T' =>
      have hstep := w.step_valid 0
      have h0' : w.cfg (0 : Fin (T' + 1)).castSucc = (p, 0) := h0
      rw [h0'] at hstep
      unfold ZStep at hstep
      simp only [↓reduceIte] at hstep
      cases T' with
      | zero =>
        have hlast' : w.cfg (0 : Fin 1).succ = (q, 1) := hlast
        rw [hlast'] at hstep
        exact hstep.1
      | succ T'' =>
        have hbd := (w.in_bounds 1).2
        have hpos1 : (w.cfg (1 : Fin (T'' + 2)).castSucc).2 = 1 := hstep.2
        omega
  · intro hδ
    refine ⟨1, ⟨fun i => if i = 0 then (p, 0) else (q, 1), ?_, ?_⟩, rfl, rfl⟩
    · intro t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      simp [ZStep, hδ]
    · intro t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      simp

/-- First-visit reachability at cell `m + 1` on `w`: there is a run from `M.initCfg w` to
`⟨q, m + 1, frozenTape w m⟩` staying at positions `≤ m` at every prior step. -/
def FirstReaches (M : ForgettingLA α Q) (w : List α) (m : ℕ) (q : Q) : Prop :=
  ∃ (T : ℕ) (r : M.Run w T),
    r.cfg 0 = M.initCfg w ∧
    r.cfg (Fin.last T) = ⟨q, m + 1, frozenTape w m⟩ ∧
    ∀ t : Fin T, (r.cfg t.castSucc).pos ≤ m

/-- One-cell state advance from cell `m + 1` (reading input symbol `a`) to first reaching cell
`m + 2`, determined purely by the transition table `τ = transTable M m` and `a`. -/
def cellAdvance (M : ForgettingLA α Q) (τ : Q → Q → Prop) (a : α) (p q : Q) : Prop :=
  (q, .right) ∈ M.δ p (.input a) ∨
  ∃ r s₁ s₂,
    (r, .left) ∈ M.δ p (.input a) ∧
    τ r s₁ ∧
    Relation.ReflTransGen (fun u v => ∃ r', (r', .left) ∈ M.δ u .forgot ∧ τ r' v) s₁ s₂ ∧
    (q, .right) ∈ M.δ s₂ .forgot

/-- Acceptance starting from the right end-marker `◁` in state `q`, determined purely by the
transition table `τ = transTable M |w|`. -/
def acceptsFromRend (M : ForgettingLA α Q) (τ : Q → Q → Prop) (q : Q) : Prop :=
  ∃ s qf,
    Relation.ReflTransGen (fun u v => ∃ r, (r, .left) ∈ M.δ u .rend ∧ τ r v) q s ∧
    (qf, .right) ∈ M.δ s .rend ∧ qf ∈ M.accept

/-- Unfolding lemma for `FirstReaches`. -/
theorem firstReaches_iff {M : ForgettingLA α Q} {w : List α} {m : ℕ} {q : Q} :
    FirstReaches M w m q ↔
      ∃ (T : ℕ) (r : M.Run w T),
        r.cfg 0 = M.initCfg w ∧
        r.cfg (Fin.last T) = ⟨q, m + 1, frozenTape w m⟩ ∧
        ∀ t : Fin T, (r.cfg t.castSucc).pos ≤ m := Iff.rfl

/-- Unfolding lemma for `cellAdvance`. -/
theorem cellAdvance_iff {M : ForgettingLA α Q} {τ : Q → Q → Prop} {a : α} {p q : Q} :
    cellAdvance M τ a p q ↔
      (q, .right) ∈ M.δ p (.input a) ∨
      ∃ r s₁ s₂,
        (r, .left) ∈ M.δ p (.input a) ∧
        τ r s₁ ∧
        Relation.ReflTransGen (fun u v => ∃ r', (r', .left) ∈ M.δ u .forgot ∧ τ r' v) s₁ s₂ ∧
        (q, .right) ∈ M.δ s₂ .forgot := Iff.rfl

/-- Unfolding lemma for `acceptsFromRend`. -/
theorem acceptsFromRend_iff {M : ForgettingLA α Q} {τ : Q → Q → Prop} {q : Q} :
    acceptsFromRend M τ q ↔
      ∃ s qf,
        Relation.ReflTransGen (fun u v => ∃ r, (r, .left) ∈ M.δ u .rend ∧ τ r v) q s ∧
        (qf, .right) ∈ M.δ s .rend ∧ qf ∈ M.accept := Iff.rfl

/-! ### Helper combinators on `ForgettingLA.Run` -/

private def runSingle {M : ForgettingLA α Q} {w : List α} {c₁ c₂ : FConfig α Q}
    (hstep : M.Step w c₁ c₂) : M.Run w 1 where
  cfg i := if i = 0 then c₁ else c₂
  step_valid t := by
    have ht : t = 0 := Subsingleton.elim t 0
    subst ht
    simpa using hstep

private lemma runSingle_zero {M : ForgettingLA α Q} {w : List α} {c₁ c₂ : FConfig α Q}
    (hstep : M.Step w c₁ c₂) : (runSingle hstep).cfg 0 = c₁ := by
  simp [runSingle]

private lemma runSingle_last {M : ForgettingLA α Q} {w : List α} {c₁ c₂ : FConfig α Q}
    (hstep : M.Step w c₁ c₂) : (runSingle hstep).cfg (Fin.last 1) = c₂ := by
  simp [runSingle]

private def runAppend {M : ForgettingLA α Q} {w : List α} {T₁ T₂ : ℕ}
    (r₁ : M.Run w T₁) (r₂ : M.Run w T₂) (hjoin : r₁.cfg (Fin.last T₁) = r₂.cfg 0) :
    M.Run w (T₁ + T₂) where
  cfg i :=
    if h : i.val ≤ T₁ then r₁.cfg ⟨i.val, Nat.lt_succ_of_le h⟩
    else r₂.cfg ⟨i.val - T₁, by omega⟩
  step_valid t := by
    by_cases hlt : t.val < T₁
    · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
      have h2 : t.succ.val ≤ T₁ := by simp; omega
      simp only [h1, h2, ↓reduceDIte]
      exact r₁.step_valid ⟨t.val, hlt⟩
    · by_cases heq : t.val = T₁
      · have h1 : t.castSucc.val ≤ T₁ := by simp; omega
        have h2 : ¬ t.succ.val ≤ T₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hc1 : r₁.cfg ⟨t.castSucc.val, Nat.lt_succ_of_le h1⟩ = r₂.cfg 0 := by
          rw [← hjoin]; congr 1; exact Fin.ext (by simp [Fin.last, heq])
        have hc2 : (⟨t.succ.val - T₁, by omega⟩ : Fin (T₂ + 1)) =
            (⟨0, by omega⟩ : Fin T₂).succ := Fin.ext (by simp [heq])
        rw [hc1, hc2]
        exact r₂.step_valid ⟨0, by omega⟩
      · have h1 : ¬ t.castSucc.val ≤ T₁ := by simp; omega
        have h2 : ¬ t.succ.val ≤ T₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hs := r₂.step_valid ⟨t.val - T₁, by omega⟩
        have hc1 : (⟨t.val - T₁, by omega⟩ : Fin T₂).castSucc =
            ⟨t.castSucc.val - T₁, by omega⟩ := Fin.ext (by simp)
        have hc2 : (⟨t.val - T₁, by omega⟩ : Fin T₂).succ =
            ⟨t.succ.val - T₁, by omega⟩ := Fin.ext (by simp; omega)
        rw [hc1, hc2] at hs
        exact hs

private lemma runAppend_zero {M : ForgettingLA α Q} {w : List α} {T₁ T₂ : ℕ}
    (r₁ : M.Run w T₁) (r₂ : M.Run w T₂) (hjoin : r₁.cfg (Fin.last T₁) = r₂.cfg 0) :
    (runAppend r₁ r₂ hjoin).cfg 0 = r₁.cfg 0 := by
  simp [runAppend]

private lemma runAppend_last {M : ForgettingLA α Q} {w : List α} {T₁ T₂ : ℕ}
    (r₁ : M.Run w T₁) (r₂ : M.Run w T₂) (hjoin : r₁.cfg (Fin.last T₁) = r₂.cfg 0) :
    (runAppend r₁ r₂ hjoin).cfg (Fin.last (T₁ + T₂)) = r₂.cfg (Fin.last T₂) := by
  by_cases hT2 : T₂ = 0
  · subst hT2
    have hle : (Fin.last (T₁ + 0)).val ≤ T₁ := by simp [Fin.last]
    simp only [runAppend, hle, ↓reduceDIte]
    have hi : (⟨(Fin.last (T₁ + 0)).val, Nat.lt_succ_of_le hle⟩ : Fin (T₁ + 1)) = Fin.last T₁ :=
      Fin.ext (by simp [Fin.last])
    rw [hi, hjoin]
    rfl
  · have hnot : ¬ (Fin.last (T₁ + T₂)).val ≤ T₁ := by simp [Fin.last]; omega
    simp only [runAppend, hnot, ↓reduceDIte]
    have hi : (⟨(Fin.last (T₁ + T₂)).val - T₁, by omega⟩ : Fin (T₂ + 1)) = Fin.last T₂ :=
      Fin.ext (by simp [Fin.last])
    rw [hi]

private lemma runAppend_stay {M : ForgettingLA α Q} {w : List α} {T₁ T₂ bound : ℕ}
    (r₁ : M.Run w T₁) (r₂ : M.Run w T₂) (hjoin : r₁.cfg (Fin.last T₁) = r₂.cfg 0)
    (h1 : ∀ t : Fin T₁, (r₁.cfg t.castSucc).pos ≤ bound)
    (h2 : ∀ t : Fin T₂, (r₂.cfg t.castSucc).pos ≤ bound) :
    ∀ t : Fin (T₁ + T₂), ((runAppend r₁ r₂ hjoin).cfg t.castSucc).pos ≤ bound := by
  intro t
  by_cases hlt : t.val < T₁
  · have a1 : t.castSucc.val ≤ T₁ := by simp; omega
    simp only [runAppend, a1, ↓reduceDIte]
    exact h1 ⟨t.val, hlt⟩
  · by_cases heq : t.val = T₁
    · have a1 : t.castSucc.val ≤ T₁ := by simp; omega
      simp only [runAppend, a1, ↓reduceDIte]
      have hc1 : r₁.cfg ⟨t.castSucc.val, Nat.lt_succ_of_le a1⟩ = r₂.cfg 0 := by
        rw [← hjoin]; congr 1; exact Fin.ext (by simp [Fin.last, heq])
      rw [hc1]
      exact h2 ⟨0, by omega⟩
    · have a1 : ¬ t.castSucc.val ≤ T₁ := by simp; omega
      simp only [runAppend, a1, ↓reduceDIte]
      exact h2 ⟨t.val - T₁, by omega⟩

/-- Bridge: any `ZWalk M 0 m T` lifts to a `ForgettingLA.Run` on `frozenTape w k` whenever
`m ≤ k ≤ w.length`. -/
theorem zWalk_to_run {M : ForgettingLA α Q} {w : List α} {m k T : ℕ}
    (hmk : m ≤ k) (hkw : k ≤ w.length) (z : ZWalk M 0 m T) :
    ∃ r : M.Run w T,
      ∀ i : Fin (T + 1), r.cfg i = ⟨(z.cfg i).1, (z.cfg i).2, frozenTape w k⟩ := by
  refine ⟨⟨fun i => ⟨(z.cfg i).1, (z.cfg i).2, frozenTape w k⟩, ?_⟩, fun _ => rfl⟩
  intro t
  have hstep := z.step_valid t
  have hbd := (z.in_bounds t).2
  unfold ZStep at hstep
  rw [ForgettingLA.step_iff]
  by_cases h0 : (z.cfg t.castSucc).2 = 0
  · rw [ite_eq_left h0] at hstep
    refine ⟨.right, ?_⟩
    rw [ForgettingLA.stepDir_iff]
    dsimp only
    refine ⟨by omega, ?_, by omega, ?_⟩
    · simpa [h0] using hstep.1
    · simp [h0]
  · rw [ite_eq_right h0] at hstep
    have h1 : 1 ≤ (z.cfg t.castSucc).2 := by omega
    have hle_w : (z.cfg t.castSucc).2 ≤ w.length := by omega
    have hle_k : (z.cfg t.castSucc).2 ≤ k := by omega
    have hsym : frozenTape w k (z.cfg t.castSucc).2 = .forgot :=
      frozenTape_of_le w h1 hle_w hle_k
    have hupd :
        (if 1 ≤ (z.cfg t.castSucc).2 ∧ (z.cfg t.castSucc).2 ≤ w.length then
          Function.update (frozenTape w k) (z.cfg t.castSucc).2 .forgot
        else frozenTape w k) = frozenTape w k := by
      rw [ite_eq_left ⟨h1, hle_w⟩]
      exact frozenTape_update_of_le w h1 hle_w hle_k
    rcases hstep with ⟨hr, hp⟩ | ⟨hl, hp⟩
    · refine ⟨.right, ?_⟩
      rw [ForgettingLA.stepDir_iff]
      dsimp only
      exact ⟨by omega, by simpa [hsym] using hr, hp, hupd.symm⟩
    · refine ⟨.left, ?_⟩
      rw [ForgettingLA.stepDir_iff]
      dsimp only
      exact ⟨by omega, by simpa [hsym] using hl, ⟨by omega, hp⟩, hupd.symm⟩

/-- Bridge converse: any `ForgettingLA.Run` starting on `frozenTape w k` staying at `pos ≤ m`
(with `m ≤ k ≤ w.length`) projects to a `ZWalk M 0 m T` and keeps tape `frozenTape w k`. -/
theorem run_to_zWalk {M : ForgettingLA α Q} {w : List α} {m k T : ℕ}
    (hmk : m ≤ k) (hkw : k ≤ w.length) (r : M.Run w T)
    (htp0 : (r.cfg 0).tape = frozenTape w k)
    (hstay : ∀ t : Fin T, (r.cfg t.castSucc).pos ≤ m) :
    (∀ i : Fin (T + 1), (r.cfg i).tape = frozenTape w k) ∧
    ∃ z : ZWalk M 0 m T, ∀ i : Fin (T + 1), z.cfg i = ((r.cfg i).state, (r.cfg i).pos) := by
  have htp_all : ∀ i : Fin (T + 1), (r.cfg i).tape = frozenTape w k := by
    intro i
    induction i using Fin.induction with
    | zero => exact htp0
    | succ t ih =>
      have hstep := r.step_valid t
      rw [ForgettingLA.step_iff] at hstep
      obtain ⟨d, hdir⟩ := hstep
      rw [ForgettingLA.stepDir_iff] at hdir
      obtain ⟨-, -, -, htp⟩ := hdir
      have hpos := hstay t
      rw [htp, ih]
      by_cases h1 : 1 ≤ (r.cfg t.castSucc).pos
      · rw [ite_eq_left ⟨h1, by omega⟩]
        exact frozenTape_update_of_le w h1 (by omega) (by omega)
      · rw [ite_eq_right (fun h => h1 h.1)]
  refine ⟨htp_all, ⟨fun i => ((r.cfg i).state, (r.cfg i).pos), ?_, ?_⟩, fun _ => rfl⟩
  · intro t
    have hstep := r.step_valid t
    rw [ForgettingLA.step_iff] at hstep
    obtain ⟨d, hdir⟩ := hstep
    rw [ForgettingLA.stepDir_iff] at hdir
    obtain ⟨-, hδ, hmv, -⟩ := hdir
    have hpos := hstay t
    rw [htp_all t.castSucc] at hδ
    unfold ZStep
    by_cases h0 : (r.cfg t.castSucc).pos = 0
    · rw [ite_eq_left h0]
      cases d with
      | left => exact absurd hmv.1 (by omega)
      | right => exact ⟨by simpa [h0] using hδ, by omega⟩
    · rw [ite_eq_right h0]
      have hsym : frozenTape w k (r.cfg t.castSucc).pos = .forgot :=
        frozenTape_of_le w (by omega) (by omega) (by omega)
      rw [hsym] at hδ
      cases d with
      | right => exact Or.inl ⟨hδ, hmv⟩
      | left => exact Or.inr ⟨hδ, hmv.2⟩
  · intro t
    exact ⟨Nat.zero_le _, hstay t⟩

theorem firstReaches_zero {M : ForgettingLA α Q} {w : List α} {q : Q} :
    FirstReaches M w 0 q ↔ q = M.start := by
  constructor
  · rintro ⟨T, r, h0, hlast, hstay⟩
    cases T with
    | zero =>
      have heq : M.initCfg w = ⟨q, 1, frozenTape w 0⟩ := h0.symm.trans hlast
      simpa using (congrArg FConfig.state heq).symm
    | succ T' =>
      have h1 := hstay 0
      have h0' : (r.cfg (0 : Fin (T' + 1)).castSucc).pos = 1 := by
        change (r.cfg 0).pos = 1
        rw [h0]; simp
      omega
  · rintro rfl
    refine ⟨0, ⟨fun _ => M.initCfg w, fun t => Fin.elim0 t⟩, rfl, ?_, fun t => Fin.elim0 t⟩
    ext <;> simp [initTape_eq_frozenTape_zero]

theorem firstReaches_prefix {M : ForgettingLA α Q} {u v : List α} {q : Q} :
    FirstReaches M (u ++ v) u.length q ↔ FirstReaches M u u.length q := by
  constructor
  · rintro ⟨T, r, h0, hlast, hstay⟩
    obtain ⟨r', hr'0, hr'eq⟩ := r.transport_prefix (v₂ := []) h0 hstay
    have hr'_last_pos : (r'.cfg (Fin.last T)).pos = u.length + 1 := by
      rw [(hr'eq (Fin.last T)).2, hlast]
    have hr'_first : ∀ s : Fin (T + 1), s < Fin.last T → (r'.cfg s).pos ≤ u.length := by
      intro s hs
      rw [(hr'eq s).2]
      exact hstay ⟨s.val, hs⟩
    have hr'_tape : (r'.cfg (Fin.last T)).tape = frozenTape (u ++ []) u.length :=
      r'.tape_eq_frozenTape_at_first_reach hr'0 (by simp) (Fin.last T) hr'_last_pos hr'_first
    have hr'_state : (r'.cfg (Fin.last T)).state = q := by
      rw [(hr'eq (Fin.last T)).1, hlast]
    have hfr : FirstReaches M (u ++ []) u.length q :=
      ⟨T, r', hr'0, FConfig.ext hr'_state hr'_last_pos hr'_tape,
        fun t => hr'_first t.castSucc (Fin.castSucc_lt_last t)⟩
    simpa using hfr
  · intro h
    have h' : FirstReaches M (u ++ []) u.length q := by simpa using h
    obtain ⟨T, r, h0, hlast, hstay⟩ := h'
    obtain ⟨r', hr'0, hr'eq⟩ := r.transport_prefix (v₂ := v) h0 hstay
    have hr'_last_pos : (r'.cfg (Fin.last T)).pos = u.length + 1 := by
      rw [(hr'eq (Fin.last T)).2, hlast]
    have hr'_first : ∀ s : Fin (T + 1), s < Fin.last T → (r'.cfg s).pos ≤ u.length := by
      intro s hs
      rw [(hr'eq s).2]
      exact hstay ⟨s.val, hs⟩
    have hr'_tape : (r'.cfg (Fin.last T)).tape = frozenTape (u ++ v) u.length :=
      r'.tape_eq_frozenTape_at_first_reach hr'0 (by simp) (Fin.last T) hr'_last_pos hr'_first
    have hr'_state : (r'.cfg (Fin.last T)).state = q := by
      rw [(hr'eq (Fin.last T)).1, hlast]
    exact ⟨T, r', hr'0, FConfig.ext hr'_state hr'_last_pos hr'_tape,
      fun t => hr'_first t.castSucc (Fin.castSucc_lt_last t)⟩

/-- Helper: decomposing a frozen-tape loop at cell `m + 1` (reading symbol `sym`) staying `≤ m + 1`
until exiting right to `m + 2`. -/
private lemma frozen_boundary_loop_iff {M : ForgettingLA α Q} {w : List α} {m k : ℕ}
    (hmk : m ≤ k) (hkw : k ≤ w.length) (hmw : m ≤ w.length)
    (sym : WorkSym α) (hsym : frozenTape w k (m + 1) = sym)
    (hupd : (if 1 ≤ m + 1 ∧ m + 1 ≤ w.length then
      Function.update (frozenTape w k) (m + 1) .forgot else frozenTape w k) = frozenTape w k)
    {s q : Q} :
    (∃ (T : ℕ) (r : M.Run w T),
      r.cfg 0 = ⟨s, m + 1, frozenTape w k⟩ ∧
      r.cfg (Fin.last T) = ⟨q, m + 2, frozenTape w k⟩ ∧
      ∀ t : Fin T, (r.cfg t.castSucc).pos ≤ m + 1) ↔
    ∃ s₂,
      Relation.ReflTransGen (fun u v => ∃ r', (r', .left) ∈ M.δ u sym ∧ transTable M m r' v) s s₂ ∧
      (q, .right) ∈ M.δ s₂ sym := by
  constructor
  · rintro ⟨T, r, h0, hlast, hstay⟩
    induction T using Nat.strong_induction_on generalizing s with
    | ind T ih =>
      cases T with
      | zero =>
        have := congrArg FConfig.pos (h0.symm.trans hlast)
        simp at this
      | succ T' =>
        have hstep0 := r.step_valid 0
        rw [ForgettingLA.step_iff] at hstep0
        obtain ⟨d, hdir0⟩ := hstep0
        rw [ForgettingLA.stepDir_iff, Fin.castSucc_zero, Fin.succ_zero_eq_one, h0] at hdir0
        dsimp only at hdir0
        obtain ⟨-, hδ0, hmv0, htp1⟩ := hdir0
        rw [hsym] at hδ0
        rw [hupd] at htp1
        cases d with
        | right =>
          have hpos1 : (r.cfg 1).pos = m + 2 := hmv0
          cases T' with
          | zero =>
            have hst1 : (r.cfg 1).state = q := congrArg FConfig.state hlast
            rw [hst1] at hδ0
            exact ⟨s, .refl, hδ0⟩
          | succ T'' =>
            have h1le := hstay 1
            have : (r.cfg (1 : Fin (T'' + 2)).castSucc).pos = m + 2 := hpos1
            omega
        | left =>
          have hpos1 : (r.cfg 1).pos = m := by dsimp only at hmv0; omega
          let r_rest : M.Run w T' :=
            ⟨fun i => r.cfg i.succ, fun t => r.step_valid t.succ⟩
          have hr_start : (r_rest.cfg 0).pos ≤ m + 1 := by change (r.cfg 1).pos ≤ m + 1; omega
          have hr_end : m + 1 ≤ (r_rest.cfg (Fin.last T')).pos := by
            change m + 1 ≤ (r.cfg (Fin.last (T' + 1))).pos
            rw [hlast]; dsimp only; omega
          obtain ⟨t, ht_pos, ht_first⟩ := r_rest.exists_first_reach hr_start hr_end
          have ht_lt : t.val < T' := by
            by_contra hge
            have heq : t = Fin.last T' := Fin.ext (by simp [Fin.last]; omega)
            rw [heq] at ht_pos
            have : (r_rest.cfg (Fin.last T')).pos = m + 2 := by
              change (r.cfg (Fin.last (T' + 1))).pos = m + 2; rw [hlast]
            omega
          let r_ex : M.Run w t.val :=
            ⟨fun i => r_rest.cfg ⟨i.val, by omega⟩, fun i => r_rest.step_valid ⟨i.val, by omega⟩⟩
          obtain ⟨htp_ex, z_ex, hz_ex⟩ := run_to_zWalk hmk hkw r_ex htp1
            (fun i => ht_first ⟨i.val, by omega⟩ i.isLt)
          have htau : transTable M m (r.cfg 1).state (r_rest.cfg t).state := by
            rw [transTable_iff]
            refine ⟨t.val, z_ex, ?_, ?_⟩
            · rw [hz_ex 0]; exact Prod.ext rfl hpos1
            · rw [hz_ex (Fin.last t.val)]; exact Prod.ext rfl ht_pos
          let r_tail : M.Run w (T' - t.val) :=
            ⟨fun i => r_rest.cfg ⟨t.val + i.val, by omega⟩, fun i => by
              have hs := r_rest.step_valid ⟨t.val + i.val, by omega⟩
              have h1 : (⟨t.val + i.val, by omega⟩ : Fin T').castSucc =
                  ⟨t.val + i.castSucc.val, by omega⟩ := rfl
              have h2 : (⟨t.val + i.val, by omega⟩ : Fin T').succ =
                  ⟨t.val + i.succ.val, by omega⟩ := Fin.ext (by simp; omega)
              rw [h1, h2] at hs; exact hs⟩
          have hr_tail0 : r_tail.cfg 0 = ⟨(r_rest.cfg t).state, m + 1, frozenTape w k⟩ :=
            FConfig.ext rfl ht_pos (htp_ex (Fin.last t.val))
          have hr_taillast : r_tail.cfg (Fin.last (T' - t.val)) = ⟨q, m + 2, frozenTape w k⟩ := by
            have hidx : (⟨t.val + (Fin.last (T' - t.val)).val, by omega⟩ : Fin (T' + 1)) =
                Fin.last T' := Fin.ext (by simp [Fin.last]; omega)
            change r_rest.cfg ⟨t.val + (Fin.last (T' - t.val)).val, by omega⟩ = _
            rw [hidx]; exact hlast
          obtain ⟨s₂, hchain, hlastδ⟩ := ih (T' - t.val) (by omega) r_tail hr_tail0 hr_taillast
            (fun i => hstay ⟨t.val + i.val + 1, by omega⟩)
          exact ⟨s₂, .head ⟨(r.cfg 1).state, hδ0, htau⟩ hchain, hlastδ⟩
  · rintro ⟨s₂, hchain, hlastδ⟩
    induction hchain using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hst : M.Step w ⟨s₂, m + 1, frozenTape w k⟩ ⟨q, m + 2, frozenTape w k⟩ := by
        rw [ForgettingLA.step_iff]; refine ⟨.right, ?_⟩
        rw [ForgettingLA.stepDir_iff]; dsimp only
        exact ⟨by omega, by simpa [hsym] using hlastδ, rfl, hupd.symm⟩
      exact ⟨1, runSingle hst, rfl, rfl, fun t => by
        have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [runSingle]⟩
    | @head a b hstep _ ih =>
      obtain ⟨r', hδa, htau⟩ := hstep
      rw [transTable_iff] at htau
      obtain ⟨Tz, z, hz0, hzlast⟩ := htau
      obtain ⟨rz, hrz⟩ := zWalk_to_run hmk hkw z
      obtain ⟨Tt, rt, hrt0, hrtlast, hrtstay⟩ := ih
      have hst : M.Step w ⟨a, m + 1, frozenTape w k⟩ ⟨r', m, frozenTape w k⟩ := by
        rw [ForgettingLA.step_iff]; refine ⟨.left, ?_⟩
        rw [ForgettingLA.stepDir_iff]; dsimp only
        exact ⟨by omega, by simpa [hsym] using hδa, ⟨by omega, by simp⟩, hupd.symm⟩
      let r1 := runAppend (runSingle hst) rz (by simp [runSingle, hrz 0, hz0])
      have hr1_last : r1.cfg (Fin.last (1 + Tz)) = rt.cfg 0 := by
        rw [runAppend_last, hrz (Fin.last Tz), hzlast, hrt0]
      refine ⟨(1 + Tz) + Tt, runAppend r1 rt hr1_last,
        by rw [runAppend_zero, runAppend_zero]; rfl,
        by rw [runAppend_last, hrtlast], ?_⟩
      apply runAppend_stay _ _ _ ?_ hrtstay
      apply runAppend_stay
      · intro t; have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [runSingle]
      · intro t; rw [hrz t.castSucc]; have := (z.in_bounds t).2; dsimp only; omega

theorem firstReaches_append_singleton {M : ForgettingLA α Q} {u : List α} {a : α} {q : Q} :
    FirstReaches M (u ++ [a]) (u.length + 1) q ↔
      ∃ p, FirstReaches M u u.length p ∧ cellAdvance M (transTable M u.length) a p q := by
  have hwlen : (u ++ [a]).length = u.length + 1 := by simp
  have hsym_a : frozenTape (u ++ [a]) u.length (u.length + 1) = .input a := by
    rw [frozenTape_of_gt (u ++ [a]) (by omega) (by omega)]; simp
  have hsym_z : frozenTape (u ++ [a]) (u.length + 1) (u.length + 1) = .forgot :=
    frozenTape_of_le (u ++ [a]) (by omega) (by omega) le_rfl
  have hupd_z : (if 1 ≤ u.length + 1 ∧ u.length + 1 ≤ (u ++ [a]).length then
      Function.update (frozenTape (u ++ [a]) (u.length + 1)) (u.length + 1) .forgot
    else frozenTape (u ++ [a]) (u.length + 1)) = frozenTape (u ++ [a]) (u.length + 1) := by
    rw [ite_eq_left ⟨by omega, by omega⟩]
    exact frozenTape_update_of_le (u ++ [a]) (by omega) (by omega) le_rfl
  constructor
  · rintro ⟨T, r, h0, hlast, hstay⟩
    have hstart : (r.cfg 0).pos ≤ u.length + 1 := by rw [h0]; simp
    have hend : u.length + 1 ≤ (r.cfg (Fin.last T)).pos := by rw [hlast]; dsimp only; omega
    obtain ⟨t, ht_pos, ht_first⟩ := r.exists_first_reach hstart hend
    have ht_lt : t.val < T := by
      by_contra hge
      have heq : t = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
      rw [heq, hlast] at ht_pos; dsimp only at ht_pos; omega
    have ht_tape : (r.cfg t).tape = frozenTape (u ++ [a]) u.length :=
      r.tape_eq_frozenTape_at_first_reach h0 (by omega) t ht_pos ht_first
    let p := (r.cfg t).state
    have hp_first : FirstReaches M u u.length p := by
      rw [← firstReaches_prefix (v := [a])]
      refine ⟨t.val, ⟨fun i => r.cfg ⟨i.val, by omega⟩, fun i => r.step_valid ⟨i.val, by omega⟩⟩,
        h0, FConfig.ext rfl ht_pos ht_tape, fun i => ht_first ⟨i.val, by omega⟩ i.isLt⟩
    refine ⟨p, hp_first, ?_⟩
    have hstep_t := r.step_valid ⟨t.val, ht_lt⟩
    rw [ForgettingLA.step_iff] at hstep_t
    obtain ⟨d, hdir_t⟩ := hstep_t
    rw [ForgettingLA.stepDir_iff] at hdir_t
    have hc_t : r.cfg (⟨t.val, ht_lt⟩ : Fin T).castSucc =
        ⟨p, u.length + 1, frozenTape (u ++ [a]) u.length⟩ :=
      FConfig.ext rfl ht_pos ht_tape
    rw [hc_t] at hdir_t
    dsimp only at hdir_t
    obtain ⟨-, hδt, hmvt, htpt⟩ := hdir_t
    rw [hsym_a] at hδt
    rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ (u ++ [a]) (by omega)] at htpt
    cases d with
    | right =>
      have hpos_next : (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos = u.length + 2 := hmvt
      have hsucc_last : (⟨t.val, ht_lt⟩ : Fin T).succ = Fin.last T := by
        by_contra hne
        have hlt2 : t.val + 1 < T := by
          have : t.val + 1 ≠ T := fun h => hne (Fin.ext (by simp [Fin.last, h]))
          omega
        have := hstay ⟨t.val + 1, hlt2⟩
        change (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos ≤ u.length + 1 at this
        omega
      rw [hsucc_last, hlast] at hδt
      exact Or.inl hδt
    | left =>
      have hpos_next : (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos = u.length := by omega
      let r_after : M.Run (u ++ [a]) (T - (t.val + 1)) :=
        ⟨fun i => r.cfg ⟨t.val + 1 + i.val, by omega⟩, fun i => by
          have hs := r.step_valid ⟨t.val + 1 + i.val, by omega⟩
          have h1 : (⟨t.val + 1 + i.val, by omega⟩ : Fin T).castSucc =
              ⟨t.val + 1 + i.castSucc.val, by omega⟩ := rfl
          have h2 : (⟨t.val + 1 + i.val, by omega⟩ : Fin T).succ =
              ⟨t.val + 1 + i.succ.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, h2] at hs; exact hs⟩
      have ha_start : (r_after.cfg 0).pos ≤ u.length + 1 := by
        change (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).pos ≤ u.length + 1; omega
      have ha_end : u.length + 1 ≤ (r_after.cfg (Fin.last (T - (t.val + 1)))).pos := by
        have hidx : (⟨t.val + 1 + (Fin.last (T - (t.val + 1))).val, by omega⟩ : Fin (T + 1)) =
            Fin.last T := Fin.ext (by simp [Fin.last]; omega)
        change u.length + 1 ≤ (r.cfg ⟨t.val + 1 + (Fin.last (T - (t.val + 1))).val, by omega⟩).pos
        rw [hidx, hlast]; dsimp only; omega
      obtain ⟨t', ht'_pos, ht'_first⟩ := r_after.exists_first_reach ha_start ha_end
      let r_ex : M.Run (u ++ [a]) t'.val :=
        ⟨fun i => r_after.cfg ⟨i.val, by omega⟩, fun i => r_after.step_valid ⟨i.val, by omega⟩⟩
      obtain ⟨htp_ex, z_ex, hz_ex⟩ := run_to_zWalk (m := u.length) (k := u.length + 1)
        (by omega) (by omega) r_ex htpt (fun i => ht'_first ⟨i.val, by omega⟩ i.isLt)
      have htau : transTable M u.length (r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).state
          (r_after.cfg t').state := by
        rw [transTable_iff]
        refine ⟨t'.val, z_ex, ?_, ?_⟩
        · rw [hz_ex 0]; exact Prod.ext rfl hpos_next
        · rw [hz_ex (Fin.last t'.val)]; exact Prod.ext rfl ht'_pos
      let r_tail : M.Run (u ++ [a]) (T - (t.val + 1) - t'.val) :=
        ⟨fun i => r_after.cfg ⟨t'.val + i.val, by omega⟩, fun i => by
          have hs := r_after.step_valid ⟨t'.val + i.val, by omega⟩
          have h1 : (⟨t'.val + i.val, by omega⟩ : Fin (T - (t.val + 1))).castSucc =
              ⟨t'.val + i.castSucc.val, by omega⟩ := rfl
          have h2 : (⟨t'.val + i.val, by omega⟩ : Fin (T - (t.val + 1))).succ =
              ⟨t'.val + i.succ.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, h2] at hs; exact hs⟩
      have hrt0 : r_tail.cfg 0 = ⟨(r_after.cfg t').state, u.length + 1,
          frozenTape (u ++ [a]) (u.length + 1)⟩ :=
        FConfig.ext rfl ht'_pos (htp_ex (Fin.last t'.val))
      have hrtlast : r_tail.cfg (Fin.last _) =
          ⟨q, u.length + 2, frozenTape (u ++ [a]) (u.length + 1)⟩ := by
        have hidx : (⟨t.val + 1 + (t'.val + (Fin.last (T - (t.val + 1) - t'.val)).val),
            by omega⟩ : Fin (T + 1)) = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
        change r.cfg ⟨t.val + 1 + (t'.val + (Fin.last (T - (t.val + 1) - t'.val)).val),
          by omega⟩ = _
        rw [hidx]; exact hlast
      have hloop := (frozen_boundary_loop_iff (m := u.length) (k := u.length + 1) (by omega)
        (by omega) (by omega) .forgot hsym_z hupd_z).mp
        ⟨T - (t.val + 1) - t'.val, r_tail, hrt0, hrtlast,
          fun i => hstay ⟨t.val + 1 + (t'.val + i.val), by omega⟩⟩
      obtain ⟨s₂, hchain, hlastδ⟩ := hloop
      exact Or.inr ⟨(r.cfg (⟨t.val, ht_lt⟩ : Fin T).succ).state, (r_after.cfg t').state,
        s₂, hδt, htau, hchain, hlastδ⟩
  · rintro ⟨p, hp_first, hadv⟩
    rw [← firstReaches_prefix (v := [a])] at hp_first
    obtain ⟨T₁, r₁, hr1_0, hr1_last, hr1_stay⟩ := hp_first
    rcases hadv with hδ_right | ⟨r', s₁, s₂, hδ_left, htau, hchain, hlastδ⟩
    · have hst : M.Step (u ++ [a]) ⟨p, u.length + 1, frozenTape (u ++ [a]) u.length⟩
          ⟨q, u.length + 2, frozenTape (u ++ [a]) (u.length + 1)⟩ := by
        rw [ForgettingLA.step_iff]; refine ⟨.right, ?_⟩
        rw [ForgettingLA.stepDir_iff]; dsimp only
        refine ⟨by omega, by simpa [hsym_a] using hδ_right, rfl, ?_⟩
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ (u ++ [a]) (by omega)]
      refine ⟨T₁ + 1, runAppend r₁ (runSingle hst) (hr1_last.trans (runSingle_zero hst).symm),
        by rw [runAppend_zero, hr1_0],
        by rw [runAppend_last, runSingle_last], ?_⟩
      apply runAppend_stay
      · intro t; exact le_trans (hr1_stay t) (Nat.le_succ _)
      · intro t; have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [runSingle]
    · rw [transTable_iff] at htau
      obtain ⟨Tz, z, hz0, hzlast⟩ := htau
      obtain ⟨rz, hrz⟩ := zWalk_to_run (w := u ++ [a]) (m := u.length) (k := u.length + 1)
        (by omega) (by omega) z
      obtain ⟨Tt, rt, hrt0, hrtlast, hrtstay⟩ :=
        (frozen_boundary_loop_iff (m := u.length) (k := u.length + 1) (by omega) (by omega)
          (by omega) .forgot hsym_z hupd_z).mpr ⟨s₂, hchain, hlastδ⟩
      have hst : M.Step (u ++ [a]) ⟨p, u.length + 1, frozenTape (u ++ [a]) u.length⟩
          ⟨r', u.length, frozenTape (u ++ [a]) (u.length + 1)⟩ := by
        rw [ForgettingLA.step_iff]; refine ⟨.left, ?_⟩
        rw [ForgettingLA.stepDir_iff]; dsimp only
        refine ⟨by omega, by simpa [hsym_a] using hδ_left, ⟨by omega, by simp⟩, ?_⟩
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ (u ++ [a]) (by omega)]
      let r12 := runAppend r₁ (runSingle hst) (hr1_last.trans (runSingle_zero hst).symm)
      have hjoin2 : r12.cfg (Fin.last (T₁ + 1)) = rz.cfg 0 := by
        dsimp only [r12]; rw [runAppend_last, runSingle_last, hrz 0, hz0]
      let r123 := runAppend r12 rz hjoin2
      have hjoin3 : r123.cfg (Fin.last _) = rt.cfg 0 := by
        dsimp only [r123]; rw [runAppend_last, hrz (Fin.last Tz), hzlast, hrt0]
      refine ⟨(T₁ + 1 + Tz) + Tt, runAppend r123 rt hjoin3,
        by rw [runAppend_zero]; dsimp only [r123]; rw [runAppend_zero];
           dsimp only [r12]; rw [runAppend_zero, hr1_0],
        by rw [runAppend_last, hrtlast], ?_⟩
      apply runAppend_stay _ _ _ ?_ hrtstay
      apply runAppend_stay
      · apply runAppend_stay
        · intro t; exact le_trans (hr1_stay t) (Nat.le_succ _)
        · intro t; have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [runSingle]
      · intro t; rw [hrz t.castSucc]; have := (z.in_bounds t).2; dsimp only; omega

theorem mem_accepts_iff_firstReaches {M : ForgettingLA α Q} {w : List α} :
    w ∈ M.accepts ↔
      ∃ q, FirstReaches M w w.length q ∧ acceptsFromRend M (transTable M w.length) q := by
  have hsym_rend : frozenTape w w.length (w.length + 1) = .rend :=
    frozenTape_rend w w.length (by omega)
  have hupd_rend : (if 1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length then
      Function.update (frozenTape w w.length) (w.length + 1) .forgot
    else frozenTape w w.length) = frozenTape w w.length := by
    rw [ite_eq_right (fun h => by omega)]
  constructor
  · intro hw
    rw [ForgettingLA.mem_accepts] at hw
    obtain ⟨c_acc, hreach, hc_acc⟩ := hw
    rw [ForgettingLA.isAccepting_iff] at hc_acc
    rw [ForgettingLA.reaches_iff_exists_run] at hreach
    obtain ⟨T, r, h0, hlast⟩ := hreach
    have hstart : (r.cfg 0).pos ≤ w.length + 1 := by rw [h0]; simp
    have hend : w.length + 1 ≤ (r.cfg (Fin.last T)).pos := by rw [hlast, hc_acc.1]; omega
    obtain ⟨t, ht_pos, ht_first⟩ := r.exists_first_reach hstart hend
    have ht_tape : (r.cfg t).tape = frozenTape w w.length :=
      r.tape_eq_frozenTape_at_first_reach h0 le_rfl t ht_pos ht_first
    have hstay_end : ∀ s : Fin T, (r.cfg s.castSucc).pos ≤ w.length + 1 := by
      intro s
      have hs := r.step_valid s
      rw [ForgettingLA.step_iff] at hs
      obtain ⟨d, hdir⟩ := hs
      rw [ForgettingLA.stepDir_iff] at hdir
      exact hdir.1
    refine ⟨(r.cfg t).state,
      ⟨t.val, ⟨fun i => r.cfg ⟨i.val, by omega⟩, fun i => r.step_valid ⟨i.val, by omega⟩⟩,
        h0, FConfig.ext rfl ht_pos ht_tape, fun i => ht_first ⟨i.val, by omega⟩ i.isLt⟩, ?_⟩
    have htp_end : (r.cfg (Fin.last T)).tape = frozenTape w w.length := by
      have hhf := r.hasFrontier h0 (Fin.last T)
      rw [ForgettingLA.hasFrontier_iff] at hhf
      rcases hhf with ⟨k', hk', htp', hpk'⟩ | ⟨-, htp'⟩
      · rw [hlast, hc_acc.1] at hpk'; omega
      · exact htp'
    let r_suf : M.Run w (T - t.val) :=
      ⟨fun i => r.cfg ⟨t.val + i.val, by omega⟩, fun i => by
        have hs := r.step_valid ⟨t.val + i.val, by omega⟩
        have h1 : (⟨t.val + i.val, by omega⟩ : Fin T).castSucc =
            ⟨t.val + i.castSucc.val, by omega⟩ := rfl
        have h2 : (⟨t.val + i.val, by omega⟩ : Fin T).succ =
            ⟨t.val + i.succ.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, h2] at hs; exact hs⟩
    have hrs0 : r_suf.cfg 0 = ⟨(r.cfg t).state, w.length + 1, frozenTape w w.length⟩ :=
      FConfig.ext rfl ht_pos ht_tape
    have hrslast : r_suf.cfg (Fin.last (T - t.val)) =
        ⟨c_acc.state, w.length + 2, frozenTape w w.length⟩ := by
      have hidx : (⟨t.val + (Fin.last (T - t.val)).val, by omega⟩ : Fin (T + 1)) = Fin.last T :=
        Fin.ext (by simp [Fin.last]; omega)
      change r.cfg ⟨t.val + (Fin.last (T - t.val)).val, by omega⟩ = _
      rw [hidx]
      exact FConfig.ext (by rw [hlast]) (by rw [hlast]; exact hc_acc.1) htp_end
    have hloop := (frozen_boundary_loop_iff (m := w.length) (k := w.length) le_rfl le_rfl le_rfl
      .rend hsym_rend hupd_rend).mp
      ⟨T - t.val, r_suf, hrs0, hrslast, fun i => hstay_end ⟨t.val + i.val, by omega⟩⟩
    obtain ⟨s₂, hchain, hδ⟩ := hloop
    exact ⟨s₂, c_acc.state, hchain, hδ, hc_acc.2⟩
  · rintro ⟨q, ⟨T₁, r₁, hr1_0, hr1_last, -⟩, s₂, qf, hchain, hδ, hqf⟩
    obtain ⟨T₂, r₂, hr2_0, hr2_last, -⟩ :=
      (frozen_boundary_loop_iff (m := w.length) (k := w.length) le_rfl le_rfl le_rfl
        .rend hsym_rend hupd_rend).mpr ⟨s₂, hchain, hδ⟩
    rw [ForgettingLA.mem_accepts]
    have hreach1 : M.Reaches w (M.initCfg w) ⟨q, w.length + 1, frozenTape w w.length⟩ :=
      ForgettingLA.reaches_iff_exists_run.mpr ⟨T₁, r₁, hr1_0, hr1_last⟩
    have hreach2 : M.Reaches w ⟨q, w.length + 1, frozenTape w w.length⟩
        ⟨qf, w.length + 2, frozenTape w w.length⟩ :=
      ForgettingLA.reaches_iff_exists_run.mpr ⟨T₂, r₂, hr2_0, hr2_last⟩
    refine ⟨⟨qf, w.length + 2, frozenTape w w.length⟩, Relation.ReflTransGen.trans hreach1 hreach2,
      ?_⟩
    rw [ForgettingLA.isAccepting_iff]
    exact ⟨rfl, hqf⟩

private lemma deterministic_first_exit_eq {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {w : List α} {c₀ : FConfig α Q} {T₁ T₂ bound : ℕ}
    (r₁ : M.Run w T₁) (r₂ : M.Run w T₂)
    (h01 : r₁.cfg 0 = c₀) (h02 : r₂.cfg 0 = c₀)
    (he1 : bound < (r₁.cfg (Fin.last T₁)).pos) (he2 : bound < (r₂.cfg (Fin.last T₂)).pos)
    (hs1 : ∀ t : Fin T₁, (r₁.cfg t.castSucc).pos ≤ bound)
    (hs2 : ∀ t : Fin T₂, (r₂.cfg t.castSucc).pos ≤ bound) :
    (r₁.cfg (Fin.last T₁)).state = (r₂.cfg (Fin.last T₂)).state := by
  have hagree : ∀ t (h1t : t ≤ T₁) (h2t : t ≤ T₂),
      r₁.cfg ⟨t, Nat.lt_succ_of_le h1t⟩ = r₂.cfg ⟨t, Nat.lt_succ_of_le h2t⟩ := by
    intro t
    induction t with
    | zero => intro _ _; exact h01.trans h02.symm
    | succ t ih =>
      intro h1t h2t
      have hprev := ih (by omega) (by omega)
      have hs1' : M.Step w (r₁.cfg ⟨t, by omega⟩) (r₁.cfg ⟨t + 1, by omega⟩) :=
        r₁.step_valid ⟨t, h1t⟩
      have hs2' : M.Step w (r₂.cfg ⟨t, by omega⟩) (r₂.cfg ⟨t + 1, by omega⟩) :=
        r₂.step_valid ⟨t, h2t⟩
      rw [hprev] at hs1'
      exact ForgettingLA.step_deterministic hdet hs1' hs2'
  have hTeq : T₁ = T₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq := hagree T₁ le_rfl (Nat.le_of_lt hlt)
      have hp2 : (r₂.cfg ⟨T₁, by omega⟩).pos ≤ bound := hs2 ⟨T₁, hlt⟩
      change (r₁.cfg (Fin.last T₁)) = _ at heq
      rw [heq] at he1; omega
    · have heq := hagree T₂ (Nat.le_of_lt hgt) le_rfl
      have hp1 : (r₁.cfg ⟨T₂, by omega⟩).pos ≤ bound := hs1 ⟨T₂, hgt⟩
      change _ = r₂.cfg (Fin.last T₂) at heq
      rw [← heq] at he2; omega
  subst hTeq
  have heq := hagree T₁ le_rfl le_rfl
  exact congrArg FConfig.state heq

/-- Determinism of `FirstReaches`: a deterministic `ForgettingLA` enters cell `m + 1` for the first
time in at most one state. -/
theorem firstReaches_deterministic {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {w : List α} {m : ℕ} {q₁ q₂ : Q}
    (h1 : FirstReaches M w m q₁) (h2 : FirstReaches M w m q₂) : q₁ = q₂ := by
  obtain ⟨T₁, r₁, h01, hl1, hs1⟩ := h1
  obtain ⟨T₂, r₂, h02, hl2, hs2⟩ := h2
  have h := deterministic_first_exit_eq hdet r₁ r₂ h01 h02 (by rw [hl1]; dsimp only; omega)
    (by rw [hl2]; dsimp only; omega) hs1 hs2
  rw [hl1, hl2] at h
  exact h

/-- Determinism of `cellAdvance` on `transTable M m`. -/
theorem cellAdvance_deterministic {M : ForgettingLA α Q} (hdet : M.IsDeterministic)
    {m : ℕ} {a : α} {p q₁ q₂ : Q}
    (h1 : cellAdvance M (transTable M m) a p q₁)
    (h2 : cellAdvance M (transTable M m) a p q₂) : q₁ = q₂ := by
  let w : List α := List.replicate (m + 1) a
  have hwlen : w.length = m + 1 := List.length_replicate
  have hsym_a : frozenTape w m (m + 1) = .input a := by
    rw [frozenTape_of_gt w (by omega) (by omega)]; simp [w]
  have hsym_z : frozenTape w (m + 1) (m + 1) = .forgot :=
    frozenTape_of_le w (by omega) (by omega) le_rfl
  have hupd_z : (if 1 ≤ m + 1 ∧ m + 1 ≤ w.length then
      Function.update (frozenTape w (m + 1)) (m + 1) .forgot
    else frozenTape w (m + 1)) = frozenTape w (m + 1) := by
    rw [ite_eq_left ⟨by omega, by omega⟩]
    exact frozenTape_update_of_le w (by omega) (by omega) le_rfl
  have hbuild : ∀ q, cellAdvance M (transTable M m) a p q →
      ∃ (T : ℕ) (r : M.Run w T),
        r.cfg 0 = ⟨p, m + 1, frozenTape w m⟩ ∧
        r.cfg (Fin.last T) = ⟨q, m + 2, frozenTape w (m + 1)⟩ ∧
        ∀ t : Fin T, (r.cfg t.castSucc).pos ≤ m + 1 := by
    intro q hq
    rcases hq with hδ | ⟨r', s₁, s₂, hδ, htau, hchain, hlastδ⟩
    · have hst : M.Step w ⟨p, m + 1, frozenTape w m⟩ ⟨q, m + 2, frozenTape w (m + 1)⟩ := by
        rw [ForgettingLA.step_iff]; refine ⟨.right, ?_⟩
        rw [ForgettingLA.stepDir_iff]; dsimp only
        refine ⟨by omega, by simpa [hsym_a] using hδ, rfl, ?_⟩
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ w (by omega)]
      exact ⟨1, runSingle hst, rfl, rfl, fun t => by
        have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [runSingle]⟩
    · rw [transTable_iff] at htau
      obtain ⟨Tz, z, hz0, hzlast⟩ := htau
      obtain ⟨rz, hrz⟩ := zWalk_to_run (w := w) (m := m) (k := m + 1) (by omega) (by omega) z
      obtain ⟨Tt, rt, hrt0, hrtlast, hrtstay⟩ :=
        (frozen_boundary_loop_iff (m := m) (k := m + 1) (by omega) (by omega) (by omega)
          .forgot hsym_z hupd_z).mpr ⟨s₂, hchain, hlastδ⟩
      have hst : M.Step w ⟨p, m + 1, frozenTape w m⟩ ⟨r', m, frozenTape w (m + 1)⟩ := by
        rw [ForgettingLA.step_iff]; refine ⟨.left, ?_⟩
        rw [ForgettingLA.stepDir_iff]; dsimp only
        refine ⟨by omega, by simpa [hsym_a] using hδ, ⟨by omega, by simp⟩, ?_⟩
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ w (by omega)]
      let r1 := runAppend (runSingle hst) rz (by simp [runSingle, hrz 0, hz0])
      have hjoin : r1.cfg (Fin.last _) = rt.cfg 0 := by
        rw [runAppend_last, hrz (Fin.last Tz), hzlast, hrt0]
      refine ⟨(1 + Tz) + Tt, runAppend r1 rt hjoin,
        by rw [runAppend_zero, runAppend_zero]; rfl,
        by rw [runAppend_last, hrtlast], ?_⟩
      apply runAppend_stay _ _ _ ?_ hrtstay
      apply runAppend_stay
      · intro t; have ht : t = 0 := Subsingleton.elim t 0; subst ht; simp [runSingle]
      · intro t; rw [hrz t.castSucc]; have := (z.in_bounds t).2; dsimp only; omega
  obtain ⟨T₁, r₁, h01, hl1, hs1⟩ := hbuild q₁ h1
  obtain ⟨T₂, r₂, h02, hl2, hs2⟩ := hbuild q₂ h2
  have h := deterministic_first_exit_eq hdet r₁ r₂ h01 h02 (by rw [hl1]; dsimp only; omega)
    (by rw [hl2]; dsimp only; omega) hs1 hs2
  rw [hl1, hl2] at h
  exact h

end Papers.arxiv_2307_16700
