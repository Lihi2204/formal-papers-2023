module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.TwoWayDFT
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.TakeDrop

/-!
# Shepherdson Crossing DFAs for Two-Way Transducers

This module constructs the canonical prefix crossing DFA (`TwoWayDFT.leftDFA`) and suffix reverse
crossing DFA (`TwoWayDFT.rightDFA`) associated with any finite-state `TwoWayDFT`, and characterizes
their transition tables via bounded right-exit and left-exit semantics (`exitRight`, `exitLeft`).

## Main definitions

* `Papers.arxiv_2301_09234.TwoWayDFT.leftDFA`: prefix DFA tracking `(firstEnter, leftReturn)`.
* `Papers.arxiv_2301_09234.TwoWayDFT.rightDFA`: suffix reverse-DFA tracking `rightReturn`.

## Main results

* `Papers.arxiv_2301_09234.TwoWayDFT.leftDFA_run_spec`: exact correspondence between `leftDFA`
  and `exitRight`.
* `Papers.arxiv_2301_09234.TwoWayDFT.rightDFA_run_spec`: exact correspondence between `rightDFA`
  and `exitLeft`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Bounded local iteration on a finite state space -/

/-- Iterate a local step function `f : α → Sum (Option α) α` for at most `k` steps:
`Sum.inl none` halts without exiting, `Sum.inl (some b)` exits with `b`, and `Sum.inr a'`
continues iterating from `a'`. -/
@[expose] def iterOpt {α : Type*} (f : α → Sum (Option α) α) : ℕ → α → Option α
  | 0, _ => none
  | k + 1, a =>
    match f a with
    | .inl res => res
    | .inr a' => iterOpt f k a'

theorem iterOpt_mono {α : Type*} (f : α → Sum (Option α) α) {k m : ℕ} (hkm : k ≤ m)
    {a b : α} (h : iterOpt f k a = some b) : iterOpt f m a = some b := by
  induction k generalizing m a with
  | zero => simp [iterOpt] at h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [iterOpt] at h ⊢
      cases hf : f a with
      | inl res => rw [hf] at h; exact h
      | inr a' => rw [hf] at h; exact ih (by omega) h

theorem iterOpt_unique {α : Type*} (f : α → Sum (Option α) α) {k m : ℕ}
    {a b₁ b₂ : α} (h₁ : iterOpt f k a = some b₁) (h₂ : iterOpt f m a = some b₂) : b₁ = b₂ := by
  rcases le_total k m with h | h
  · rw [iterOpt_mono f h h₁] at h₂; exact Option.some.inj h₂
  · rw [iterOpt_mono f h h₂] at h₁; exact (Option.some.inj h₁).symm

private def iterTrace {α : Type*} (f : α → Sum (Option α) α) : ℕ → α → List α
  | 0, _ => []
  | k + 1, a =>
    match f a with
    | .inl _ => [a]
    | .inr a' => a :: iterTrace f k a'

private theorem iterTrace_nodup_of_minimal {α : Type*} (f : α → Sum (Option α) α)
    {k : ℕ} {a b : α} (hk : iterOpt f k a = some b)
    (hmin : ∀ j < k, iterOpt f j a = none) :
    (iterTrace f k a).Nodup ∧ (iterTrace f k a).length = k := by
  induction k generalizing a with
  | zero => simp [iterOpt] at hk
  | succ k ih =>
    simp only [iterOpt] at hk
    cases hf : f a with
    | inl res =>
      rw [hf] at hk
      have hk0 : k = 0 := by
        by_contra hne
        have h1 := hmin 1 (by omega)
        simp [iterOpt, hf, hk] at h1
      subst hk0
      simp [iterTrace, hf]
    | inr a' =>
      rw [hf] at hk
      have hmin' : ∀ j < k, iterOpt f j a' = none := by
        intro j hj
        have h1 := hmin (j + 1) (by omega)
        simp only [iterOpt, hf] at h1
        exact h1
      obtain ⟨hnd, hlen⟩ := ih hk hmin'
      refine ⟨?_, by simp [iterTrace, hf, hlen]⟩
      simp only [iterTrace, hf, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      have hreach : ∀ {m : ℕ} {x : α}, iterOpt f m x = some b → a ∈ iterTrace f m x →
          iterOpt f m a = some b := by
        intro m
        induction m with
        | zero => intro x _ hm; simp [iterTrace] at hm
        | succ m ihm =>
          intro x hx hm
          simp only [iterTrace] at hm
          simp only [iterOpt] at hx
          cases hfx : f x with
          | inl r =>
            rw [hfx] at hm hx
            simp only [List.mem_singleton] at hm
            subst hm
            simp [iterOpt, hfx, hx]
          | inr x' =>
            rw [hfx] at hm hx
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hm'
            · simp [iterOpt, hfx, hx]
            · exact iterOpt_mono f (Nat.le_succ m) (ihm hx hm')
      have := hreach hk hmem
      rw [hmin k (Nat.lt_succ_self k)] at this
      cases this

/-- If `iterOpt f` reaches `some b` in some number of steps on a finite type `α`, then it already
reaches `some b` in `Fintype.card α` steps. -/
theorem iterOpt_card_of_exists {α : Type*} [Fintype α] (f : α → Sum (Option α) α)
    {a b : α} (h : ∃ k, iterOpt f k a = some b) :
    iterOpt f (Fintype.card α) a = some b := by
  classical
  have hex : ∃ k, (iterOpt f k a).isSome := by
    rcases h with ⟨k, hk⟩; exact ⟨k, by simp [hk]⟩
  let k := Nat.find hex
  have hk_some : (iterOpt f k a).isSome := Nat.find_spec hex
  rcases Option.isSome_iff_exists.1 hk_some with ⟨b', hb'⟩
  have hbb' : b' = b := by
    rcases h with ⟨k0, hk0⟩; exact iterOpt_unique f hb' hk0
  subst hbb'
  have hmin : ∀ j < k, iterOpt f j a = none := by
    intro j hj
    have hns := Nat.find_min hex hj
    cases hr : iterOpt f j a with
    | none => rfl
    | some _ => simp [hr] at hns
  obtain ⟨hnd, hlen⟩ := iterTrace_nodup_of_minimal f hb' hmin
  have hkle : k ≤ Fintype.card α := by
    rw [← hlen]
    exact hnd.length_le_card
  exact iterOpt_mono f hkle hb'

theorem iterOpt_card_eq_some_iff {α : Type*} [Fintype α] (f : α → Sum (Option α) α)
    {a b : α} :
    iterOpt f (Fintype.card α) a = some b ↔ ∃ k, iterOpt f k a = some b :=
  ⟨fun h => ⟨Fintype.card α, h⟩, iterOpt_card_of_exists f⟩

/-! ## Prefix and suffix crossing DFAs of a `TwoWayDFT` -/

namespace TwoWayDFT

variable {Q Γ Δ : Type*}

/-- State of the prefix crossing DFA: `(firstEnter, leftReturn)` for a prefix `u`. -/
abbrev LeftBehavior (Q : Type*) := Option Q × (Q → Option Q)

/-- State of the suffix reverse crossing DFA: `rightReturn` for a suffix `v`. -/
abbrev RightBehavior (Q : Type*) := Q → Option Q

theorem nextCfg_left (T : TwoWayDFT Q Γ Δ) (w : List Γ) (q : Q) :
    T.nextCfg w (q, 0) =
      match T.deltaLeft q with
      | .halt => none
      | .step q' m => (movePos (0 : Fin (w.length + 2)) m).map (q', ·) := by
  simp only [nextCfg_eq, T.stepCfg_left]
  cases T.deltaLeft q with
  | halt => rfl
  | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl

theorem nextCfg_sym (T : TwoWayDFT Q Γ Δ) (w : List Γ) (q : Q) (i : Fin w.length) :
    T.nextCfg w (q, ⟨i.1 + 1, by omega⟩) =
      match T.deltaSym q w[i] with
      | .halt => none
      | .step q' m _ => (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m).map (q', ·) := by
  simp only [nextCfg_eq, T.stepCfg_sym]
  cases T.deltaSym q w[i] with
  | halt => rfl
  | step q' m out =>
    dsimp only; cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m <;> rfl

theorem nextCfg_right (T : TwoWayDFT Q Γ Δ) (w : List Γ) (q : Q) :
    T.nextCfg w (q, Fin.last (w.length + 1)) =
      match T.deltaRight q with
      | .halt => none
      | .step q' m => (movePos (Fin.last (w.length + 1)) m).map (q', ·) := by
  simp only [nextCfg_eq, T.stepCfg_right]
  cases T.deltaRight q with
  | halt => rfl
  | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl

/-- Each `movePos` changes the tape coordinate by at most `1`. -/
theorem movePos_adj {n : ℕ} {p p' : Fin (n + 2)} {m : Move}
    (h : movePos p m = some p') : p'.1 ≤ p.1 + 1 ∧ p.1 ≤ p'.1 + 1 := by
  cases m with
  | stay => simp only [movePos_eq, Option.some.injEq] at h; subst h; omega
  | left =>
    by_cases hp : 0 < p.1
    · simp only [movePos_eq, hp, ↓reduceDIte, Option.some.injEq] at h; subst h; simp; omega
    · simp [movePos_eq, hp] at h
  | right =>
    by_cases hp : p.1 + 1 < n + 2
    · simp only [movePos_eq, hp, ↓reduceDIte, Option.some.injEq] at h; subst h; simp; omega
    · simp [movePos_eq, hp] at h

/-- Each `nextCfg` step changes the tape coordinate by at most `1`. -/
theorem nextCfg_pos_adj (T : TwoWayDFT Q Γ Δ) (w : List Γ) {c c' : Q × Fin (w.length + 2)}
    (hn : T.nextCfg w c = some c') : c'.2.1 ≤ c.2.1 + 1 ∧ c.2.1 ≤ c'.2.1 + 1 := by
  rcases c with ⟨q, p⟩
  rcases c' with ⟨q', p'⟩
  by_cases h0 : p.1 = 0
  · have hp0 : p = 0 := Fin.ext h0; subst hp0
    rw [T.nextCfg_left] at hn
    cases hd : T.deltaLeft q with
    | halt => rw [hd] at hn; cases hn
    | step _ m =>
      rw [hd] at hn
      rcases Option.map_eq_some_iff.1 hn with ⟨p₁, hp₁, hpair⟩
      cases hpair; exact movePos_adj hp₁
  · by_cases h1 : p.1 ≤ w.length
    · obtain ⟨j, hp_eq⟩ : ∃ j : Fin w.length,
          p = ⟨j.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ :=
        ⟨⟨p.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hp_eq
      rw [T.nextCfg_sym] at hn
      cases hd : T.deltaSym q w[j] with
      | halt => rw [hd] at hn; cases hn
      | step _ m _ =>
        rw [hd] at hn
        rcases Option.map_eq_some_iff.1 hn with ⟨p₁, hp₁, hpair⟩
        cases hpair; exact movePos_adj hp₁
    · have hp_last : p = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
      subst hp_last
      rw [T.nextCfg_right] at hn
      cases hd : T.deltaRight q with
      | halt => rw [hd] at hn; cases hn
      | step _ m =>
        rw [hd] at hn
        rcases Option.map_eq_some_iff.1 hn with ⟨p₁, hp₁, hpair⟩
        cases hpair; exact movePos_adj hp₁

/-- Local step on the left endmarker `⊢`: exits right on `.right`, loops on `.stay`, halts else. -/
@[expose] def leftEndStep (T : TwoWayDFT Q Γ Δ) (q : Q) : Sum (Option Q) Q :=
  match T.deltaLeft q with
  | .halt => .inl none
  | .step _ .left => .inl none
  | .step q' .stay => .inr q'
  | .step q' .right => .inl (some q')

/-- Local step on an interior letter `c` given the left-return table `retL` of the prefix before
`c`. -/
@[expose] def leftSymStep (T : TwoWayDFT Q Γ Δ) (retL : Q → Option Q) (c : Γ) (q : Q) :
    Sum (Option Q) Q :=
  match T.deltaSym q c with
  | .halt => .inl none
  | .step q' .right _ => .inl (some q')
  | .step q' .stay _ => .inr q'
  | .step q' .left _ =>
    match retL q' with
    | none => .inl none
    | some q'' => .inr q''

/-- Local step on the right endmarker `⊣`: exits left on `.left`, loops on `.stay`, halts else. -/
@[expose] def rightEndStep (T : TwoWayDFT Q Γ Δ) (q : Q) : Sum (Option Q) Q :=
  match T.deltaRight q with
  | .halt => .inl none
  | .step _ .right => .inl none
  | .step q' .stay => .inr q'
  | .step q' .left => .inl (some q')

/-- Local step on an interior letter `c` given the right-return table `retR` of the suffix after
`c`. -/
@[expose] def rightSymStep (T : TwoWayDFT Q Γ Δ) (retR : Q → Option Q) (c : Γ) (q : Q) :
    Sum (Option Q) Q :=
  match T.deltaSym q c with
  | .halt => .inl none
  | .step q' .left _ => .inl (some q')
  | .step q' .stay _ => .inr q'
  | .step q' .right _ =>
    match retR q' with
    | none => .inl none
    | some q'' => .inr q''

/-- Prefix crossing DFA of `T`: after reading prefix `u`, `(T.leftDFA.run u).1` is the first state
in which `T` exits `⊢ u` to the right (starting from `(T.start, 0)`), and `(T.leftDFA.run u).2 q`
is the state in which `T` next exits `⊢ u` to the right after entering its rightmost cell in `q`. -/
@[expose] def leftDFA [Fintype Q] (T : TwoWayDFT Q Γ Δ) : SimpleDFA (LeftBehavior Q) Γ where
  start :=
    let ret0 : Q → Option Q := fun q => iterOpt T.leftEndStep (Fintype.card Q) q
    (ret0 T.start, ret0)
  step := fun ⟨entL, retL⟩ c =>
    let ret' : Q → Option Q := fun q => iterOpt (T.leftSymStep retL c) (Fintype.card Q) q
    (entL.bind ret', ret')

/-- Suffix reverse crossing DFA of `T`: after reading `v.reverse`, `T.rightDFA.run v.reverse q` is
the state in which `T` next exits `v ⊣` to the left after entering its leftmost cell in `q`. -/
@[expose] def rightDFA [Fintype Q] (T : TwoWayDFT Q Γ Δ) : SimpleDFA (RightBehavior Q) Γ where
  start := fun q => iterOpt T.rightEndStep (Fintype.card Q) q
  step := fun retR c => fun q => iterOpt (T.rightSymStep retR c) (Fintype.card Q) q

/-! ### Bounded exit-right and exit-left semantics -/

/-- Run `T` on `w` for at most `k` steps staying within `{p | p.1 ≤ bound}`, returning `some q'`
the first time `T` steps to position `bound + 1` (if `bound ≤ w.length`). -/
@[expose] def exitRight (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) :
    ℕ → Q × Fin (w.length + 2) → Option Q
  | 0, _ => none
  | k + 1, c =>
    match T.nextCfg w c with
    | none => none
    | some (q', p') =>
      if p'.1 = bound + 1 then some q'
      else T.exitRight w bound k (q', p')

theorem exitRight_zero (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ)
    (c : Q × Fin (w.length + 2)) : T.exitRight w bound 0 c = none := rfl

theorem exitRight_succ (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound k : ℕ)
    (c : Q × Fin (w.length + 2)) :
    T.exitRight w bound (k + 1) c =
      match T.nextCfg w c with
      | none => none
      | some (q', p') =>
        if p'.1 = bound + 1 then some q' else T.exitRight w bound k (q', p') := rfl

/-- Run `T` on `w` for at most `k` steps staying within `{p | bound ≤ p.1}`, returning `some q'`
the first time `T` steps to position `bound - 1` (for `1 ≤ bound ≤ w.length + 1`). -/
@[expose] def exitLeft (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) :
    ℕ → Q × Fin (w.length + 2) → Option Q
  | 0, _ => none
  | k + 1, c =>
    match T.nextCfg w c with
    | none => none
    | some (q', p') =>
      if p'.1 + 1 = bound then some q'
      else T.exitLeft w bound k (q', p')

theorem exitLeft_zero (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ)
    (c : Q × Fin (w.length + 2)) : T.exitLeft w bound 0 c = none := rfl

theorem exitLeft_succ (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound k : ℕ)
    (c : Q × Fin (w.length + 2)) :
    T.exitLeft w bound (k + 1) c =
      match T.nextCfg w c with
      | none => none
      | some (q', p') =>
        if p'.1 + 1 = bound then some q' else T.exitLeft w bound k (q', p') := rfl

theorem exitRight_mono (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) {k m : ℕ} (hkm : k ≤ m)
    {c : Q × Fin (w.length + 2)} {q' : Q} (h : T.exitRight w bound k c = some q') :
    T.exitRight w bound m c = some q' := by
  induction k generalizing m c with
  | zero => simp [exitRight] at h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [exitRight] at h ⊢
      cases hn : T.nextCfg w c with
      | none => rw [hn] at h; cases h
      | some c' =>
        rcases c' with ⟨q₁, p₁⟩
        rw [hn] at h
        dsimp only at h ⊢
        split_ifs at h ⊢
        · exact h
        · exact ih (by omega) h

theorem exitRight_unique (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) {k m : ℕ}
    {c : Q × Fin (w.length + 2)} {q₁ q₂ : Q}
    (h₁ : T.exitRight w bound k c = some q₁) (h₂ : T.exitRight w bound m c = some q₂) :
    q₁ = q₂ := by
  rcases le_total k m with h | h
  · rw [T.exitRight_mono w bound h h₁] at h₂; exact Option.some.inj h₂
  · rw [T.exitRight_mono w bound h h₂] at h₁; exact (Option.some.inj h₁).symm

theorem exitLeft_mono (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) {k m : ℕ} (hkm : k ≤ m)
    {c : Q × Fin (w.length + 2)} {q' : Q} (h : T.exitLeft w bound k c = some q') :
    T.exitLeft w bound m c = some q' := by
  induction k generalizing m c with
  | zero => simp [exitLeft] at h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [exitLeft] at h ⊢
      cases hn : T.nextCfg w c with
      | none => rw [hn] at h; cases h
      | some c' =>
        rcases c' with ⟨q₁, p₁⟩
        rw [hn] at h
        dsimp only at h ⊢
        split_ifs at h ⊢
        · exact h
        · exact ih (by omega) h

theorem exitLeft_unique (T : TwoWayDFT Q Γ Δ) (w : List Γ) (bound : ℕ) {k m : ℕ}
    {c : Q × Fin (w.length + 2)} {q₁ q₂ : Q}
    (h₁ : T.exitLeft w bound k c = some q₁) (h₂ : T.exitLeft w bound m c = some q₂) :
    q₁ = q₂ := by
  rcases le_total k m with h | h
  · rw [T.exitLeft_mono w bound h h₁] at h₂; exact Option.some.inj h₂
  · rw [T.exitLeft_mono w bound h h₂] at h₁; exact (Option.some.inj h₁).symm

/-- Decomposition of `exitRight` across a sub-boundary `i < i + 1`: any run starting at
`c.2.1 ≤ i` that exits `i + 1` in `k` steps must first exit `i` at `i + 1` and then exit `i + 1`
in strictly fewer steps (`k₂ < k`). -/
theorem exitRight_succ_split (T : TwoWayDFT Q Γ Δ) (w : List Γ) {i : ℕ} (hi : i < w.length)
    {k : ℕ} {c : Q × Fin (w.length + 2)} (hc : c.2.1 ≤ i) {q' : Q}
    (hk : T.exitRight w (i + 1) k c = some q') :
    ∃ q₁, (∃ k₁, T.exitRight w i k₁ c = some q₁) ∧
      ∃ k₂ < k, T.exitRight w (i + 1) k₂ (q₁, ⟨i + 1, by omega⟩) = some q' := by
  induction k generalizing c with
  | zero => simp [exitRight] at hk
  | succ k ih =>
    simp only [exitRight] at hk
    cases hn : T.nextCfg w c with
    | none => rw [hn] at hk; cases hk
    | some c' =>
      rcases c' with ⟨q₁, p₁⟩
      rw [hn] at hk
      dsimp only at hk
      have hadj := T.nextCfg_pos_adj w hn
      dsimp only at hadj
      have hne2 : p₁.1 ≠ i + 1 + 1 := by omega
      simp only [hne2, ↓reduceIte] at hk
      by_cases hhit : p₁.1 = i + 1
      · have hp1_eq : p₁ = ⟨i + 1, by omega⟩ := Fin.ext hhit
        rw [hp1_eq] at hk
        exact ⟨q₁, ⟨1, by simp [exitRight, hn, hhit]⟩, ⟨k, Nat.lt_succ_self k, hk⟩⟩
      · obtain ⟨q₂, ⟨k₁, hk₁⟩, ⟨k₂, hk₂lt, hk₂⟩⟩ := ih (c := (q₁, p₁)) (by dsimp; omega) hk
        exact ⟨q₂, ⟨k₁ + 1, by simp [exitRight, hn, hhit, hk₁]⟩, ⟨k₂, by omega, hk₂⟩⟩

theorem exitRight_succ_join (T : TwoWayDFT Q Γ Δ) (w : List Γ) {i : ℕ} (hi : i < w.length)
    {q₁ q' : Q} {k₂ : ℕ} (hk₂ : T.exitRight w (i + 1) k₂ (q₁, ⟨i + 1, by omega⟩) = some q')
    {k₁ : ℕ} {c : Q × Fin (w.length + 2)} (hc : c.2.1 ≤ i)
    (hk₁ : T.exitRight w i k₁ c = some q₁) :
    ∃ k, T.exitRight w (i + 1) k c = some q' := by
  induction k₁ generalizing c with
  | zero => simp [exitRight] at hk₁
  | succ k₁ ih =>
    simp only [exitRight] at hk₁
    cases hn : T.nextCfg w c with
    | none => rw [hn] at hk₁; cases hk₁
    | some c' =>
      rcases c' with ⟨q₂, p₂⟩
      rw [hn] at hk₁
      dsimp only at hk₁
      have hadj := T.nextCfg_pos_adj w hn
      dsimp only at hadj
      by_cases hhit : p₂.1 = i + 1
      · simp only [hhit, ↓reduceIte, Option.some.injEq] at hk₁
        subst hk₁
        have hp2_eq : p₂ = ⟨i + 1, by omega⟩ := Fin.ext hhit
        refine ⟨k₂ + 1, ?_⟩
        rw [exitRight, hn]; dsimp only
        simp only [show p₂.1 ≠ i + 1 + 1 by omega, ↓reduceIte]
        rw [hp2_eq]; exact hk₂
      · simp only [hhit, ↓reduceIte] at hk₁
        obtain ⟨k, hk⟩ := ih (c := (q₂, p₂)) (by dsimp; omega) hk₁
        exact ⟨k + 1, by simp [exitRight, hn, show p₂.1 ≠ i + 1 + 1 by omega, hk]⟩

theorem exitLeft_pred_split (T : TwoWayDFT Q Γ Δ) (w : List Γ) {j : ℕ} (hj : j < w.length)
    {k : ℕ} {c : Q × Fin (w.length + 2)} (hc : j + 2 ≤ c.2.1) {q' : Q}
    (hk : T.exitLeft w (j + 1) k c = some q') :
    ∃ q₁, (∃ k₁, T.exitLeft w (j + 2) k₁ c = some q₁) ∧
      ∃ k₂ < k, T.exitLeft w (j + 1) k₂ (q₁, ⟨j + 1, by omega⟩) = some q' := by
  induction k generalizing c with
  | zero => simp [exitLeft] at hk
  | succ k ih =>
    simp only [exitLeft] at hk
    cases hn : T.nextCfg w c with
    | none => rw [hn] at hk; cases hk
    | some c' =>
      rcases c' with ⟨q₁, p₁⟩
      rw [hn] at hk
      dsimp only at hk
      have hadj := T.nextCfg_pos_adj w hn
      dsimp only at hadj
      have hne : p₁.1 + 1 ≠ j + 1 := by omega
      simp only [hne, ↓reduceIte] at hk
      by_cases hhit : p₁.1 + 1 = j + 2
      · have hp1_eq : p₁ = ⟨j + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hp1_eq] at hk
        exact ⟨q₁, ⟨1, by simp [exitLeft, hn, hhit]⟩, ⟨k, Nat.lt_succ_self k, hk⟩⟩
      · obtain ⟨q₂, ⟨k₁, hk₁⟩, ⟨k₂, hk₂lt, hk₂⟩⟩ := ih (c := (q₁, p₁)) (by dsimp; omega) hk
        refine ⟨q₂, ⟨k₁ + 1, ?_⟩, ⟨k₂, by omega, hk₂⟩⟩
        rw [exitLeft, hn]; dsimp only
        simp only [hhit, ↓reduceIte]; exact hk₁

theorem exitLeft_pred_join (T : TwoWayDFT Q Γ Δ) (w : List Γ) {j : ℕ} (hj : j < w.length)
    {q₁ q' : Q} {k₂ : ℕ} (hk₂ : T.exitLeft w (j + 1) k₂ (q₁, ⟨j + 1, by omega⟩) = some q')
    {k₁ : ℕ} {c : Q × Fin (w.length + 2)} (hc : j + 2 ≤ c.2.1)
    (hk₁ : T.exitLeft w (j + 2) k₁ c = some q₁) :
    ∃ k, T.exitLeft w (j + 1) k c = some q' := by
  induction k₁ generalizing c with
  | zero => simp [exitLeft] at hk₁
  | succ k₁ ih =>
    simp only [exitLeft] at hk₁
    cases hn : T.nextCfg w c with
    | none => rw [hn] at hk₁; cases hk₁
    | some c' =>
      rcases c' with ⟨q₂, p₂⟩
      rw [hn] at hk₁
      dsimp only at hk₁
      have hadj := T.nextCfg_pos_adj w hn
      dsimp only at hadj
      by_cases hhit : p₂.1 + 1 = j + 2
      · simp only [hhit, ↓reduceIte, Option.some.injEq] at hk₁
        subst hk₁
        have hp2_eq : p₂ = ⟨j + 1, by omega⟩ := Fin.ext (by simp; omega)
        refine ⟨k₂ + 1, ?_⟩
        rw [exitLeft, hn]; dsimp only
        simp only [show p₂.1 + 1 ≠ j + 1 by omega, ↓reduceIte]
        rw [hp2_eq]; exact hk₂
      · simp only [hhit, ↓reduceIte] at hk₁
        obtain ⟨k, hk⟩ := ih (c := (q₂, p₂)) (by dsimp; omega) hk₁
        refine ⟨k + 1, ?_⟩
        rw [exitLeft, hn]; dsimp only
        simp only [show p₂.1 + 1 ≠ j + 1 by omega, ↓reduceIte]; exact hk

/-- Exact characterization of `leftDFA`: after reading `w.take i`, its return table matches
`exitRight` from position `i` and its entry state matches `exitRight` from `(T.start, 0)`. -/
theorem leftDFA_run_spec [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {i : ℕ} (hi : i ≤ w.length) :
    (∀ q q', (T.leftDFA.run (w.take i)).2 q = some q' ↔
        ∃ k, T.exitRight w i k (q, ⟨i, by omega⟩) = some q') ∧
    (∀ q', (T.leftDFA.run (w.take i)).1 = some q' ↔
        ∃ k, T.exitRight w i k (T.start, 0) = some q') := by
  induction i with
  | zero =>
    have hret0 : ∀ q q', iterOpt T.leftEndStep (Fintype.card Q) q = some q' ↔
        ∃ k, T.exitRight w 0 k (q, 0) = some q' := by
      intro q q'
      rw [iterOpt_card_eq_some_iff]
      constructor <;> rintro ⟨k, hk⟩
      · refine ⟨k, ?_⟩
        induction k generalizing q with
        | zero => simp [iterOpt] at hk
        | succ k ih =>
          simp only [iterOpt, leftEndStep] at hk
          simp only [exitRight, T.nextCfg_left]
          cases hd : T.deltaLeft q with
          | halt => rw [hd] at hk; cases hk
          | step q₁ m =>
            rw [hd] at hk; dsimp only at hk ⊢
            cases m with
            | left => cases hk
            | stay => rw [movePos_stay]; simpa using ih q₁ hk
            | right =>
              cases hk
              rw [movePos_right_of_lt (p := (0 : Fin (w.length + 2))) (by simp)]
              simp
      · refine ⟨k, ?_⟩
        induction k generalizing q with
        | zero => simp [exitRight] at hk
        | succ k ih =>
          simp only [exitRight, T.nextCfg_left] at hk
          simp only [iterOpt, leftEndStep]
          cases hd : T.deltaLeft q with
          | halt => rw [hd] at hk; cases hk
          | step q₁ m =>
            rw [hd] at hk; dsimp only at hk ⊢
            cases m with
            | left => rw [movePos_left_zero] at hk; cases hk
            | stay => rw [movePos_stay] at hk; exact ih q₁ (by simpa using hk)
            | right =>
              rw [movePos_right_of_lt (p := (0 : Fin (w.length + 2))) (by simp)] at hk
              simpa using hk
    exact ⟨fun q q' => by simpa [leftDFA] using hret0 q q',
      fun q' => by simpa [leftDFA] using hret0 T.start q'⟩
  | succ i ih =>
    have hilt : i < w.length := by omega
    obtain ⟨ihRet, ihEnt⟩ := ih (by omega)
    let j : Fin w.length := ⟨i, hilt⟩
    have htake : w.take (i + 1) = w.take i ++ [w[j]] := list_take_succ_eq w hilt
    have hstep_run : T.leftDFA.run (w.take (i + 1)) =
        T.leftDFA.step (T.leftDFA.run (w.take i)) w[j] := by
      rw [htake, SimpleDFA.run_append_singleton]
    have hret_succ : ∀ q q', (T.leftDFA.run (w.take (i + 1))).2 q = some q' ↔
        ∃ k, T.exitRight w (i + 1) k (q, ⟨i + 1, by omega⟩) = some q' := by
      intro q q'
      rw [hstep_run]
      change iterOpt (T.leftSymStep (T.leftDFA.run (w.take i)).2 w[j]) (Fintype.card Q) q =
          some q' ↔ _
      rw [iterOpt_card_eq_some_iff]
      constructor
      · rintro ⟨k, hk⟩
        induction k generalizing q with
        | zero => simp [iterOpt] at hk
        | succ k ihk =>
          simp only [iterOpt, leftSymStep] at hk
          cases hd : T.deltaSym q w[j] with
          | halt => rw [hd] at hk; cases hk
          | step q₁ m out =>
            rw [hd] at hk
            cases m with
            | right =>
              cases hk
              refine ⟨1, ?_⟩
              have hn : T.nextCfg w (q, ⟨j.1 + 1, by omega⟩) = some (q', ⟨j.1 + 2, by omega⟩) := by
                rw [T.nextCfg_sym, hd]; dsimp only
                rw [movePos_right_of_lt (show j.1 + 1 + 1 < w.length + 2 by omega)]; rfl
              change T.exitRight w (i + 1) 1 (q, ⟨j.1 + 1, by omega⟩) = some q'
              simp [exitRight, hn, j]
            | stay =>
              obtain ⟨k', hk'⟩ := ihk q₁ hk
              refine ⟨k' + 1, ?_⟩
              have hn : T.nextCfg w (q, ⟨j.1 + 1, by omega⟩) = some (q₁, ⟨j.1 + 1, by omega⟩) := by
                rw [T.nextCfg_sym, hd]; dsimp only; rw [movePos_stay]; rfl
              change T.exitRight w (i + 1) (k' + 1) (q, ⟨j.1 + 1, by omega⟩) = some q'
              simp [exitRight, hn, j, hk']
            | left =>
              dsimp only at hk
              cases hretL : (T.leftDFA.run (w.take i)).2 q₁ with
              | none => rw [hretL] at hk; cases hk
              | some q₂ =>
                rw [hretL] at hk; dsimp only at hk
                obtain ⟨k₂, hk₂⟩ := ihk q₂ hk
                obtain ⟨k₁, hk₁⟩ := (ihRet q₁ q₂).1 hretL
                obtain ⟨k', hk'⟩ := T.exitRight_succ_join w hilt hk₂ (le_refl i) hk₁
                refine ⟨k' + 1, ?_⟩
                have hn : T.nextCfg w (q, ⟨j.1 + 1, by omega⟩) = some (q₁, ⟨j.1, by omega⟩) := by
                  rw [T.nextCfg_sym, hd]; dsimp only
                  rw [movePos_left_of_pos (show 0 < j.1 + 1 by omega)]; simp
                change T.exitRight w (i + 1) (k' + 1) (q, ⟨j.1 + 1, by omega⟩) = some q'
                simp [exitRight, hn, j, show i ≠ i + 1 + 1 by omega, hk']
      · rintro ⟨k, hk⟩
        induction k using Nat.strongRecOn generalizing q with
        | ind k ihk =>
          cases k with
          | zero => simp [exitRight] at hk
          | succ k =>
            simp only [exitRight] at hk
            have hn := T.nextCfg_sym w q j
            change (match T.nextCfg w (q, ⟨j.1 + 1, by omega⟩) with | _ => _) = some q' at hk
            rw [hn] at hk
            cases hd : T.deltaSym q w[j] with
            | halt => rw [hd] at hk; cases hk
            | step q₁ m out =>
              rw [hd] at hk; dsimp only at hk
              cases m with
              | right =>
                rw [movePos_right_of_lt (show j.1 + 1 + 1 < w.length + 2 by omega)] at hk
                simp only [Option.map_some, j, ↓reduceIte, Option.some.injEq] at hk
                subst hk
                refine ⟨1, ?_⟩
                dsimp only [iterOpt, leftSymStep]; rw [hd]
              | stay =>
                rw [movePos_stay] at hk
                simp only [Option.map_some, j, show i + 1 ≠ i + 1 + 1 by omega, ↓reduceIte] at hk
                obtain ⟨k', hk'⟩ := ihk k (Nat.lt_succ_self k) q₁ hk
                refine ⟨k' + 1, ?_⟩
                dsimp only [iterOpt, leftSymStep]; rw [hd]; exact hk'
              | left =>
                rw [movePos_left_of_pos (show 0 < j.1 + 1 by omega)] at hk
                simp only [Option.map_some, j, Nat.add_sub_cancel,
                  show i ≠ i + 1 + 1 by omega, ↓reduceIte] at hk
                obtain ⟨q₂, ⟨k₁, hk₁⟩, ⟨k₂, hk₂lt, hk₂⟩⟩ :=
                  T.exitRight_succ_split w hilt (le_refl i) hk
                have hretL : (T.leftDFA.run (w.take i)).2 q₁ = some q₂ :=
                  (ihRet q₁ q₂).2 ⟨k₁, hk₁⟩
                obtain ⟨k', hk'⟩ := ihk k₂ (by omega) q₂ hk₂
                refine ⟨k' + 1, ?_⟩
                dsimp only [iterOpt, leftSymStep]; rw [hd]; dsimp only; rw [hretL]; exact hk'
    refine ⟨hret_succ, fun q' => ?_⟩
    have hbind : (T.leftDFA.run (w.take (i + 1))).1 =
        (T.leftDFA.run (w.take i)).1.bind (T.leftDFA.run (w.take (i + 1))).2 := by
      rw [hstep_run]; rfl
    rw [hbind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨q₁, h1, h2⟩
      obtain ⟨k₁, hk₁⟩ := (ihEnt q₁).1 h1
      obtain ⟨k₂, hk₂⟩ := (hret_succ q₁ q').1 h2
      exact T.exitRight_succ_join w hilt hk₂ (Nat.zero_le i) hk₁
    · rintro ⟨k, hk⟩
      obtain ⟨q₁, hk₁, ⟨k₂, _, hk₂⟩⟩ := T.exitRight_succ_split w hilt (Nat.zero_le i) hk
      exact ⟨q₁, (ihEnt q₁).2 hk₁, (hret_succ q₁ q').2 ⟨k₂, hk₂⟩⟩

/-- Exact characterization of `rightDFA`: after reading `(w.drop j).reverse`, its return table
matches `exitLeft` from position `j + 1`. -/
theorem rightDFA_run_spec [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {j : ℕ} (hj : j ≤ w.length) (q q' : Q) :
    T.rightDFA.run (w.drop j).reverse q = some q' ↔
      ∃ k, T.exitLeft w (j + 1) k (q, ⟨j + 1, by omega⟩) = some q' := by
  suffices hmain : ∀ (d j : ℕ) (hj : j ≤ w.length), w.length - j = d → ∀ q q',
      T.rightDFA.run (w.drop j).reverse q = some q' ↔
        ∃ k, T.exitLeft w (j + 1) k (q, ⟨j + 1, by omega⟩) = some q' by
    exact hmain (w.length - j) j hj rfl q q'
  intro d
  induction d with
  | zero =>
    intro j hj hd q q'
    have hjw : j = w.length := by omega
    subst hjw
    rw [List.drop_length, List.reverse_nil, SimpleDFA.run_nil]
    change iterOpt T.rightEndStep (Fintype.card Q) q = some q' ↔ _
    rw [iterOpt_card_eq_some_iff]
    have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) :=
      Fin.ext rfl
    rw [hlast]
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨k, ?_⟩
      induction k generalizing q with
      | zero => simp [iterOpt] at hk
      | succ k ih =>
        simp only [iterOpt, rightEndStep] at hk
        simp only [exitLeft, T.nextCfg_right]
        cases hdr : T.deltaRight q with
        | halt => rw [hdr] at hk; cases hk
        | step q₁ m =>
          rw [hdr] at hk; dsimp only at hk ⊢
          cases m with
          | right => cases hk
          | stay => rw [movePos_stay]; simpa using ih q₁ hk
          | left =>
            cases hk
            rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
            simp
    · refine ⟨k, ?_⟩
      induction k generalizing q with
      | zero => simp [exitLeft] at hk
      | succ k ih =>
        simp only [exitLeft, T.nextCfg_right] at hk
        simp only [iterOpt, rightEndStep]
        cases hdr : T.deltaRight q with
        | halt => rw [hdr] at hk; cases hk
        | step q₁ m =>
          rw [hdr] at hk; dsimp only at hk ⊢
          cases m with
          | right => rw [movePos_right_last] at hk; cases hk
          | stay => rw [movePos_stay] at hk; exact ih q₁ (by simpa using hk)
          | left =>
            rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)] at hk
            simpa using hk
  | succ d ih =>
    intro j hj hd q q'
    have hjlt : j < w.length := by omega
    let jj : Fin w.length := ⟨j, hjlt⟩
    have hdrop : (w.drop j).reverse = (w.drop (j + 1)).reverse ++ [w[jj]] := by
      rw [← List.cons_getElem_drop_succ (h := hjlt), List.reverse_cons]; rfl
    rw [hdrop, SimpleDFA.run_append_singleton]
    change iterOpt (T.rightSymStep (T.rightDFA.run (w.drop (j + 1)).reverse) w[jj])
        (Fintype.card Q) q = some q' ↔ _
    rw [iterOpt_card_eq_some_iff]
    constructor
    · rintro ⟨k, hk⟩
      induction k generalizing q with
      | zero => simp [iterOpt] at hk
      | succ k ihk =>
        simp only [iterOpt, rightSymStep] at hk
        cases hds : T.deltaSym q w[jj] with
        | halt => rw [hds] at hk; cases hk
        | step q₁ m out =>
          rw [hds] at hk
          cases m with
          | left =>
            cases hk
            refine ⟨1, ?_⟩
            have hn : T.nextCfg w (q, ⟨jj.1 + 1, by omega⟩) = some (q', ⟨jj.1, by omega⟩) := by
              rw [T.nextCfg_sym, hds]; dsimp only
              rw [movePos_left_of_pos (show 0 < jj.1 + 1 by omega)]; simp
            change T.exitLeft w (j + 1) 1 (q, ⟨jj.1 + 1, by omega⟩) = some q'
            simp [exitLeft, hn, jj]
          | stay =>
            obtain ⟨k', hk'⟩ := ihk q₁ hk
            refine ⟨k' + 1, ?_⟩
            have hn : T.nextCfg w (q, ⟨jj.1 + 1, by omega⟩) = some (q₁, ⟨jj.1 + 1, by omega⟩) := by
              rw [T.nextCfg_sym, hds]; dsimp only; rw [movePos_stay]; rfl
            change T.exitLeft w (j + 1) (k' + 1) (q, ⟨jj.1 + 1, by omega⟩) = some q'
            simp [exitLeft, hn, jj, hk']
          | right =>
            dsimp only at hk
            cases hretR : T.rightDFA.run (w.drop (j + 1)).reverse q₁ with
            | none => rw [hretR] at hk; cases hk
            | some q₂ =>
              rw [hretR] at hk; dsimp only at hk
              obtain ⟨k₂, hk₂⟩ := ihk q₂ hk
              obtain ⟨k₁, hk₁⟩ := (ih (j + 1) (by omega) (by omega) q₁ q₂).1 hretR
              obtain ⟨k', hk'⟩ := T.exitLeft_pred_join w hjlt hk₂ (le_refl (j + 2)) hk₁
              refine ⟨k' + 1, ?_⟩
              have hn : T.nextCfg w (q, ⟨jj.1 + 1, by omega⟩) =
                  some (q₁, ⟨jj.1 + 2, by omega⟩) := by
                rw [T.nextCfg_sym, hds]; dsimp only
                rw [movePos_right_of_lt (show jj.1 + 1 + 1 < w.length + 2 by omega)]; rfl
              change T.exitLeft w (j + 1) (k' + 1) (q, ⟨jj.1 + 1, by omega⟩) = some q'
              simp [exitLeft, hn, jj, hk']
    · rintro ⟨k, hk⟩
      induction k using Nat.strongRecOn generalizing q with
      | ind k ihk =>
        cases k with
        | zero => simp [exitLeft] at hk
        | succ k =>
          simp only [exitLeft] at hk
          have hn := T.nextCfg_sym w q jj
          change (match T.nextCfg w (q, ⟨jj.1 + 1, by omega⟩) with | _ => _) = some q' at hk
          rw [hn] at hk
          cases hds : T.deltaSym q w[jj] with
          | halt => rw [hds] at hk; cases hk
          | step q₁ m out =>
            rw [hds] at hk; dsimp only at hk
            cases m with
            | left =>
              rw [movePos_left_of_pos (show 0 < jj.1 + 1 by omega)] at hk
              simp only [Option.map_some, jj, Nat.add_sub_cancel, ↓reduceIte,
                Option.some.injEq] at hk
              subst hk
              refine ⟨1, ?_⟩
              dsimp only [iterOpt, rightSymStep]; rw [hds]
            | stay =>
              rw [movePos_stay] at hk
              simp only [Option.map_some, jj, show j + 1 + 1 ≠ j + 1 by omega, ↓reduceIte] at hk
              obtain ⟨k', hk'⟩ := ihk k (Nat.lt_succ_self k) q₁ hk
              refine ⟨k' + 1, ?_⟩
              dsimp only [iterOpt, rightSymStep]; rw [hds]; exact hk'
            | right =>
              rw [movePos_right_of_lt (show jj.1 + 1 + 1 < w.length + 2 by omega)] at hk
              simp only [Option.map_some, jj, show j + 1 + 1 + 1 ≠ j + 1 by omega, ↓reduceIte] at hk
              obtain ⟨q₂, ⟨k₁, hk₁⟩, ⟨k₂, hk₂lt, hk₂⟩⟩ :=
                T.exitLeft_pred_split w hjlt (le_refl (j + 2)) hk
              have hretR : T.rightDFA.run (w.drop (j + 1)).reverse q₁ = some q₂ :=
                (ih (j + 1) (by omega) (by omega) q₁ q₂).2 ⟨k₁, hk₁⟩
              obtain ⟨k', hk'⟩ := ihk k₂ (by omega) q₂ hk₂
              refine ⟨k' + 1, ?_⟩
              dsimp only [iterOpt, rightSymStep]; rw [hds]; dsimp only; rw [hretR]; exact hk'

end TwoWayDFT

end Papers.arxiv_2301_09234
