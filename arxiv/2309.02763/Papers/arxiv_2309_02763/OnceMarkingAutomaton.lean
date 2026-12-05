module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sweeping Once-Marking `1`-Limited Automaton for `K_n`

This module defines the `(10 * n + 1)`-state sweeping once-marking `1`-limited automaton
`omAutomatonK n hn` accepting `langK n` (`main.tex:692-731`) and establishes its structural
invariants: state count, sweeping head movement, once-marking, unique cell marking on acceptance,
clean marking (`NoFrozenMarkBeforeMark`), and determinism after the first visit and after the first
sweep. Language equivalence `(omAutomatonK n hn).language = langK n` and Theorems 1, 3, and 4 are
proved in `Papers.arxiv_2309_02763.OnceMarkingWitness`.

## Main definitions and results

- `mem_langK_iff_blocks`: block-index characterization of `langK n`.
- `OMStateK`, `card_omStateK`, `omAutomatonK`: `(10 * n + 1)`-state sweeping `OM-1-LA` for `K_n`.
- `omAutomatonK_isSweeping`, `omAutomatonK_isOnceMarking`, `omAutomatonK_marksUniqueCellOnAccept`,
  `omAutomatonK_noFrozenMarkBeforeMark`, `omAutomatonK_isDetAfterFirstVisit`,
  `omAutomatonK_isDetAfterFirstSweep`: structural properties of `omAutomatonK n hn`.
-/

public section

namespace Papers.arxiv_2309_02763

section BlockChar

/-- Index-based characterization of `langK n`: a word of length `B * n` with `B ≥ 2`
whose last block matches some earlier block `j < B - 1`. -/
lemma mem_langK_iff_blocks (n : ℕ) (w : List Bool) :
    w ∈ langK n ↔
      ∃ (B j : ℕ) (_ : 2 ≤ B) (hlen : w.length = B * n) (_ : j < B - 1),
        ∀ r : ℕ, (hr : r < n) →
          w[j * n + r]'(by
            rw [hlen]
            have hle : (j + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at hle; omega) =
          w[(B - 1) * n + r]'(by
            rw [hlen]
            have hle : (B - 1 + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at hle; omega) := by
  rw [mem_langK_iff]
  constructor
  · rintro ⟨xs, x, hpos, hslen, hxlen, hmem, rfl⟩
    have hflat_len : xs.flatten.length = xs.length * n := by
      clear hpos hmem
      induction xs with
      | nil => simp
      | cons y ys ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          hslen y (by simp), ih (fun z hz => hslen z (by simp [hz]))]
        ring
    have hflat_get : ∀ (k : ℕ) (hk : k < xs.length) (r : ℕ) (hr : r < n),
        xs.flatten[k * n + r]'(by rw [hflat_len]; nlinarith) =
          xs[k][r]'(by rw [hslen _ (List.getElem_mem hk)]; exact hr) := by
      clear hpos hmem
      induction xs with
      | nil => intro k hk; simp at hk
      | cons y ys ih =>
        intro k hk r hr
        have hy : y.length = n := hslen y (by simp)
        have hys_len : ys.flatten.length = ys.length * n := by
          simp only [List.flatten_cons, List.length_append, List.length_cons, hy] at hflat_len
          nlinarith
        cases k with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
          rw [List.getElem_append_left (by omega)]
        | succ k =>
          simp only [List.flatten_cons, List.getElem_cons_succ]
          have hge : y.length ≤ (k + 1) * n + r := by rw [hy]; nlinarith
          rw [List.getElem_append_right hge]
          have hidx : (k + 1) * n + r - y.length = k * n + r := by
            rw [hy, Nat.succ_mul]; omega
          simpa [hidx] using ih (fun z hz => hslen z (by simp [hz])) hys_len
            k (by simpa using hk) r hr
    rcases List.getElem_of_mem hmem with ⟨j, hj, hjx⟩
    refine ⟨xs.length + 1, j, by omega, ?_, by omega, ?_⟩
    · simp only [List.length_append, hflat_len, hxlen]; ring
    · intro r hr
      have h1 : j * n + r < xs.flatten.length := by rw [hflat_len]; nlinarith
      rw [List.getElem_append_left h1, hflat_get j hj r hr]
      have h2 : xs.flatten.length ≤ (xs.length + 1 - 1) * n + r := by
        rw [hflat_len]; simp
      rw [List.getElem_append_right h2]
      have hidx : (xs.length + 1 - 1) * n + r - xs.flatten.length = r := by
        rw [hflat_len]; simp
      simp only [hidx, hjx]
  · rintro ⟨B, j, hB, hlen, hj, hmatch⟩
    let blk : Fin B → List Bool := fun t =>
      List.ofFn (fun r : Fin n => w[t.val * n + r.val]'(by
        have ht : t.val + 1 ≤ B := t.isLt
        nlinarith [r.isLt]))
    let xs : List (List Bool) := List.ofFn (fun t : Fin (B - 1) => blk ⟨t.val, by omega⟩)
    let x : List Bool := blk ⟨B - 1, by omega⟩
    have hblk_len : ∀ t : Fin B, (blk t).length = n := fun t => List.length_ofFn
    have htake_eq : ∀ (m : ℕ) (hm : m ≤ B),
        (List.ofFn (fun t : Fin m => blk ⟨t.val, by omega⟩)).flatten = w.take (m * n) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hof :
            List.ofFn (fun t : Fin (m + 1) => blk ⟨t.val, by omega⟩) =
            List.ofFn (fun t : Fin m => blk ⟨t.val, by omega⟩) ++ [blk ⟨m, by omega⟩] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.length_ofFn] at h1
            by_cases hlt : idx < m
            · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
            · have heq : idx = m := by omega
              subst heq
              rw [List.getElem_ofFn]
              simp [List.getElem_append_right]
        rw [hof, List.flatten_append, List.flatten_singleton, ih (by omega)]
        apply List.ext_getElem
        · simp only [List.length_append, List.length_take, hblk_len, hlen]
          have hle1 : m * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
          have hle2 : (m + 1) * n ≤ B * n := Nat.mul_le_mul_right n hm
          rw [Nat.min_eq_left hle1, Nat.min_eq_left hle2]
          ring
        · intro idx h1 h2
          simp only [List.length_take, hlen] at h2
          have hle1 : m * n ≤ w.length := by rw [hlen]; exact Nat.mul_le_mul_right n (by omega)
          have hlen_take : (w.take (m * n)).length = m * n := by
            rw [List.length_take, Nat.min_eq_left hle1]
          by_cases hlt : idx < m * n
          · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by omega), List.getElem_take]
            simp only [hlen_take, blk, List.getElem_ofFn]
            congr 1
            omega
    refine ⟨xs, x, by simp [xs]; omega, ?_, hblk_len _, ?_, ?_⟩
    · intro y hy
      rcases List.mem_ofFn.mp hy with ⟨t, rfl⟩
      exact hblk_len _
    · apply List.mem_ofFn.mpr
      refine ⟨⟨j, hj⟩, ?_⟩
      apply List.ext_getElem
      · simp [x, blk]
      · intro r hr1 _
        simp only [blk, List.length_ofFn] at hr1
        simp only [x, blk, List.getElem_ofFn]
        simpa using hmatch r hr1
    · have hfull : (List.ofFn (fun t : Fin B => blk t)).flatten = w := by
        have h := htake_eq B le_rfl
        rw [← hlen, List.take_length] at h
        exact h
      have hsplit : List.ofFn (fun t : Fin B => blk t) = xs ++ [x] := by
        apply List.ext_getElem
        · simp [xs]; omega
        · intro idx h1 h2
          simp only [List.length_ofFn] at h1
          by_cases hlt : idx < B - 1
          · rw [List.getElem_ofFn, List.getElem_append_left (by simp [xs, hlt])]
            simp [xs]
          · have heq : idx = B - 1 := by omega
            subst heq
            rw [List.getElem_ofFn]
            simp [xs, x, List.getElem_append_right]
      rw [hsplit, List.flatten_append, List.flatten_singleton] at hfull
      exact hfull.symm

end BlockChar

/-! ### State Space and Definition of `omAutomatonK` -/

section SweepingOM

/-- Control states of the `(10 * n + 1)`-state sweeping `OM-1-LA` accepting `langK n`
(`main.tex:692-731`). -/
inductive OMStateK (n : ℕ) : Type
  /-- First left-to-right sweep before marking a cell, tracking position mod `n`. -/
  | sweep1Before (c : Fin n)
  /-- First left-to-right sweep after marking the end of a block; `hasNext` records whether at
  least one input cell has been traversed after the marked cell. -/
  | sweep1After (hasNext : Bool) (c : Fin n)
  /-- Right-to-left scan inside the last block counting down to the `(n - i)`-th cell. -/
  | readLastBlock (c : Fin n)
  /-- Right-to-left scan carrying the symbol read in the last block while seeking the mark. -/
  | seekMarked (sym : Bool) (c : Fin n)
  /-- Right-to-left scan inside the marked block counting down to its `(n - i)`-th cell. -/
  | seekTarget (sym : Bool) (c : Fin n)
  /-- Right-to-left scan after verifying the match in round `i`, preserving the mod-`n` counter
  so `c = i` upon reaching `⊳`. -/
  | matched (c : Fin n)
  /-- Left-to-right sweep returning from `⊳` to `⊲` while remembering round `c = i`. -/
  | returnRight (c : Fin n)
  /-- Accepting halting state entered when moving past `⊲` after round `n - 1`. -/
  | accept
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype.card (OMStateK n) = 10 * n + 1`. -/
def omStateKEquiv (n : ℕ) :
    OMStateK n ≃
      Fin n ⊕ (Bool × Fin n) ⊕ Fin n ⊕ (Bool × Fin n) ⊕ (Bool × Fin n) ⊕
      Fin n ⊕ Fin n ⊕ Unit where
  toFun
    | .sweep1Before c => .inl c
    | .sweep1After b c => .inr (.inl (b, c))
    | .readLastBlock c => .inr (.inr (.inl c))
    | .seekMarked b c => .inr (.inr (.inr (.inl (b, c))))
    | .seekTarget b c => .inr (.inr (.inr (.inr (.inl (b, c)))))
    | .matched c => .inr (.inr (.inr (.inr (.inr (.inl c)))))
    | .returnRight c => .inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))
    | .accept => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  invFun
    | .inl c => .sweep1Before c
    | .inr (.inl (b, c)) => .sweep1After b c
    | .inr (.inr (.inl c)) => .readLastBlock c
    | .inr (.inr (.inr (.inl (b, c)))) => .seekMarked b c
    | .inr (.inr (.inr (.inr (.inl (b, c))))) => .seekTarget b c
    | .inr (.inr (.inr (.inr (.inr (.inl c))))) => .matched c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))) => .returnRight c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .accept
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with c | (⟨b, c⟩ | (c | (⟨b, c⟩ | (⟨b, c⟩ | (c | (c | ⟨⟩)))))) <;> rfl

/-- `Fintype` instance on `OMStateK n`. -/
instance instFintypeOMStateK (n : ℕ) : Fintype (OMStateK n) :=
  Fintype.ofEquiv _ (omStateKEquiv n).symm

/-- Exact state count of `OMStateK n`: `10 * n + 1`. -/
lemma card_omStateK (n : ℕ) : Fintype.card (OMStateK n) = 10 * n + 1 := by
  rw [Fintype.card_congr (omStateKEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unit]
  ring

/-- Increment a residue in `Fin n` modulo `n`. -/
def incMod {n : ℕ} (hn : 0 < n) (c : Fin n) : Fin n :=
  ⟨(c.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Decrement a residue in `Fin n` modulo `n`. -/
def decMod {n : ℕ} (hn : 0 < n) (c : Fin n) : Fin n :=
  ⟨(c.val + n - 1) % n, Nat.mod_lt _ hn⟩

/-- Value of `incMod`. -/
@[simp]
lemma incMod_val {n : ℕ} (hn : 0 < n) (c : Fin n) :
    (incMod hn c).val = (c.val + 1) % n := by
  rfl

/-- Value of `decMod`. -/
@[simp]
lemma decMod_val {n : ℕ} (hn : 0 < n) (c : Fin n) :
    (decMod hn c).val = (c.val + n - 1) % n := by
  rfl

/-- Decrementing `(i + p) % n` modulo `n` yields `(i + (p - 1)) % n` for `p ≥ 1`. -/
lemma decMod_of_mod {n : ℕ} (hn : 0 < n) {i p : ℕ} (hp : 1 ≤ p) :
    decMod hn ⟨(i + p) % n, Nat.mod_lt _ hn⟩ = ⟨(i + (p - 1)) % n, Nat.mod_lt _ hn⟩ := by
  ext
  simp only [decMod_val]
  have h1 : (i + p) % n + n - 1 = (i + p) % n + (n - 1) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : i + p + (n - 1) = i + (p - 1) + n := by omega
  rw [h2, Nat.add_mod_right]

/-- The `(10 * n + 1)`-state sweeping `OM-1-LA` accepting `langK n` (`main.tex:692-731`). -/
def omAutomatonK (n : ℕ) (hn : 0 < n) : OneLimitedAutomaton (OMStateK n) Bool (MarkedSym Bool) where
  ofInput := MarkedSym.ofInput
  step q s :=
    match q, s with
    | .sweep1Before c, .sym (.unmarked a) =>
      if c.val + 1 = n then
        {(.sweep1Before ⟨0, hn⟩, .unmarked a, Dir.right),
         (.sweep1After false ⟨0, hn⟩, .marked a, Dir.right)}
      else
        {(.sweep1Before (incMod hn c), .unmarked a, Dir.right)}
    | .sweep1After _ c, .sym (.unmarked a) =>
      {(.sweep1After true (incMod hn c), .unmarked a, Dir.right)}
    | .sweep1After true c, .rend =>
      if c.val = 0 then {(.readLastBlock ⟨0, hn⟩, .unmarked false, Dir.left)} else ∅
    | .readLastBlock c, .sym (.unmarked a) =>
      if c.val = 0 then
        {(.seekMarked a (decMod hn c), .unmarked a, Dir.left)}
      else
        {(.readLastBlock (decMod hn c), .unmarked a, Dir.left)}
    | .seekMarked sym c, .sym (.unmarked a) =>
      {(.seekMarked sym (decMod hn c), .unmarked a, Dir.left)}
    | .seekMarked sym c, .sym (.marked a) =>
      if c.val = 0 then
        if a = sym then {(.matched (decMod hn c), .marked a, Dir.left)} else ∅
      else
        {(.seekTarget sym (decMod hn c), .marked a, Dir.left)}
    | .seekTarget sym c, .sym (.unmarked a) =>
      if c.val = 0 then
        if a = sym then {(.matched (decMod hn c), .unmarked a, Dir.left)} else ∅
      else
        {(.seekTarget sym (decMod hn c), .unmarked a, Dir.left)}
    | .matched c, .sym (.unmarked a) =>
      {(.matched (decMod hn c), .unmarked a, Dir.left)}
    | .matched c, .lend =>
      {(.returnRight c, .unmarked false, Dir.right)}
    | .returnRight c, .sym m =>
      {(.returnRight c, m, Dir.right)}
    | .returnRight c, .rend =>
      if c.val + 1 = n then
        {(.accept, .unmarked false, Dir.right)}
      else
        {(.readLastBlock (incMod hn c), .unmarked false, Dir.left)}
    | _, _ => ∅
  start := .sweep1Before ⟨0, hn⟩
  accept := {.accept}

/-- Input embedding of `omAutomatonK`. -/
@[simp]
lemma omAutomatonK_ofInput (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).ofInput = MarkedSym.ofInput := by
  rfl

/-- Start state of `omAutomatonK`. -/
@[simp]
lemma omAutomatonK_start (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).start = .sweep1Before ⟨0, hn⟩ := by
  rfl

/-- Accepting state set of `omAutomatonK`. -/
@[simp]
lemma omAutomatonK_accept (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).accept = {.accept} := by
  rfl

/-- Transitions of `omAutomatonK` from `sweep1Before` on an unmarked symbol. -/
@[simp]
lemma omAutomatonK_step_sweep1Before_unmarked (n : ℕ) (hn : 0 < n) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.sweep1Before c) (.sym (.unmarked a)) =
      if c.val + 1 = n then
        {(.sweep1Before ⟨0, hn⟩, .unmarked a, Dir.right),
         (.sweep1After false ⟨0, hn⟩, .marked a, Dir.right)}
      else
        {(.sweep1Before (incMod hn c), .unmarked a, Dir.right)} := by
  rfl

/-- Transitions of `omAutomatonK` from `sweep1Before` on `⊲`. -/
@[simp]
lemma omAutomatonK_step_sweep1Before_rend (n : ℕ) (hn : 0 < n) (c : Fin n) :
    (omAutomatonK n hn).step (.sweep1Before c) .rend = ∅ := by
  rfl

/-- Transitions of `omAutomatonK` from `sweep1After` on an unmarked symbol. -/
@[simp]
lemma omAutomatonK_step_sweep1After_unmarked (n : ℕ) (hn : 0 < n)
    (b : Bool) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.sweep1After b c) (.sym (.unmarked a)) =
      {(.sweep1After true (incMod hn c), .unmarked a, Dir.right)} := by
  rfl

/-- Transitions of `omAutomatonK` from `sweep1After` on `⊲`. -/
@[simp]
lemma omAutomatonK_step_sweep1After_rend (n : ℕ) (hn : 0 < n) (b : Bool) (c : Fin n) :
    (omAutomatonK n hn).step (.sweep1After b c) .rend =
      if b = true ∧ c.val = 0 then
        {(.readLastBlock ⟨0, hn⟩, .unmarked false, Dir.left)}
      else ∅ := by
  cases b <;> simp [omAutomatonK]

/-- Transitions of `omAutomatonK` from `readLastBlock` on an unmarked symbol. -/
@[simp]
lemma omAutomatonK_step_readLastBlock_unmarked (n : ℕ) (hn : 0 < n) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.readLastBlock c) (.sym (.unmarked a)) =
      if c.val = 0 then {(.seekMarked a (decMod hn c), .unmarked a, Dir.left)}
      else {(.readLastBlock (decMod hn c), .unmarked a, Dir.left)} := by
  rfl

/-- Transitions of `omAutomatonK` from `seekMarked` on an unmarked symbol. -/
@[simp]
lemma omAutomatonK_step_seekMarked_unmarked (n : ℕ) (hn : 0 < n)
    (sym : Bool) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.seekMarked sym c) (.sym (.unmarked a)) =
      {(.seekMarked sym (decMod hn c), .unmarked a, Dir.left)} := by
  rfl

/-- Transitions of `omAutomatonK` from `seekMarked` on a marked symbol. -/
@[simp]
lemma omAutomatonK_step_seekMarked_marked (n : ℕ) (hn : 0 < n)
    (sym : Bool) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.seekMarked sym c) (.sym (.marked a)) =
      if c.val = 0 then
        if a = sym then {(.matched (decMod hn c), .marked a, Dir.left)} else ∅
      else
        {(.seekTarget sym (decMod hn c), .marked a, Dir.left)} := by
  rfl

/-- Transitions of `omAutomatonK` from `seekTarget` on an unmarked symbol. -/
@[simp]
lemma omAutomatonK_step_seekTarget_unmarked (n : ℕ) (hn : 0 < n)
    (sym : Bool) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.seekTarget sym c) (.sym (.unmarked a)) =
      if c.val = 0 then
        if a = sym then {(.matched (decMod hn c), .unmarked a, Dir.left)} else ∅
      else
        {(.seekTarget sym (decMod hn c), .unmarked a, Dir.left)} := by
  rfl

/-- Transitions of `omAutomatonK` from `matched` on an unmarked symbol. -/
@[simp]
lemma omAutomatonK_step_matched_unmarked (n : ℕ) (hn : 0 < n) (c : Fin n) (a : Bool) :
    (omAutomatonK n hn).step (.matched c) (.sym (.unmarked a)) =
      {(.matched (decMod hn c), .unmarked a, Dir.left)} := by
  rfl

/-- Transitions of `omAutomatonK` from `matched` on `⊳`. -/
@[simp]
lemma omAutomatonK_step_matched_lend (n : ℕ) (hn : 0 < n) (c : Fin n) :
    (omAutomatonK n hn).step (.matched c) .lend =
      {(.returnRight c, .unmarked false, Dir.right)} := by
  rfl

/-- Transitions of `omAutomatonK` from `returnRight` on any tape symbol. -/
@[simp]
lemma omAutomatonK_step_returnRight_sym (n : ℕ) (hn : 0 < n)
    (c : Fin n) (m : MarkedSym Bool) :
    (omAutomatonK n hn).step (.returnRight c) (.sym m) =
      {(.returnRight c, m, Dir.right)} := by
  rfl

/-- Transitions of `omAutomatonK` from `returnRight` on `⊲`. -/
@[simp]
lemma omAutomatonK_step_returnRight_rend (n : ℕ) (hn : 0 < n) (c : Fin n) :
    (omAutomatonK n hn).step (.returnRight c) .rend =
      if c.val + 1 = n then {(.accept, .unmarked false, Dir.right)}
      else {(.readLastBlock (incMod hn c), .unmarked false, Dir.left)} := by
  rfl

/-- Whether an `OMStateK n` moves right on interior cells (Phase 1 or return sweep). -/
private def isRightState {n : ℕ} : OMStateK n → Bool
  | .sweep1Before _ => true
  | .sweep1After _ _ => true
  | .returnRight _ => true
  | _ => false

/-- Whether an `OMStateK n` belongs to Phase 1 (first sweep). -/
def isPhase1 {n : ℕ} : OMStateK n → Bool
  | .sweep1Before _ => true
  | .sweep1After _ _ => true
  | _ => false

/-- Tape with a unique marked cell at index `m` and all other cells unmarked. -/
def tapeMarked (w : List Bool) (m : Fin w.length) : Fin w.length → MarkedSym Bool :=
  fun i => if i = m then .marked w[i] else .unmarked w[i]

/-- Value of `tapeMarked` at index `i`. -/
@[simp]
lemma tapeMarked_apply (w : List Bool) (m i : Fin w.length) :
    tapeMarked w m i = if i = m then .marked w[i] else .unmarked w[i] := by
  rfl

/-- All input cells marked as visited (frozen). -/
def visAll (w : List Bool) : Fin w.length → Bool := fun _ => true

/-- Value of `visAll` at index `i`. -/
@[simp]
lemma visAll_apply (w : List Bool) (i : Fin w.length) : visAll w i = true := by
  rfl

/-- Every transition from a non-Phase-1 state stays outside Phase 1. -/
private lemma step_not_phase1_closed {n : ℕ} (hn : 0 < n) {q q' : OMStateK n}
    {s : TapeSym (MarkedSym Bool)} {γ : MarkedSym Bool} {d : Dir}
    (hq : isPhase1 q = false) (htr : (q', γ, d) ∈ (omAutomatonK n hn).step q s) :
    isPhase1 q' = false := by
  cases q with
  | sweep1Before _ => simp [isPhase1] at hq
  | sweep1After _ _ => simp [isPhase1] at hq
  | readLastBlock c =>
    cases s with
    | lend => simp [omAutomatonK] at htr
    | rend => simp [omAutomatonK] at htr
    | sym m =>
      cases m with
      | unmarked a =>
        rw [omAutomatonK_step_readLastBlock_unmarked] at htr
        split_ifs at htr
        · rcases htr with ⟨rfl, -, -⟩; rfl
        · rcases htr with ⟨rfl, -, -⟩; rfl
      | marked a => simp [omAutomatonK] at htr
  | seekMarked sym c =>
    cases s with
    | lend => simp [omAutomatonK] at htr
    | rend => simp [omAutomatonK] at htr
    | sym m =>
      cases m with
      | unmarked a =>
        rw [omAutomatonK_step_seekMarked_unmarked] at htr
        rcases htr with ⟨rfl, -, -⟩; rfl
      | marked a =>
        rw [omAutomatonK_step_seekMarked_marked] at htr
        split_ifs at htr
        · rcases htr with ⟨rfl, -, -⟩; rfl
        · simp at htr
        · rcases htr with ⟨rfl, -, -⟩; rfl
  | seekTarget sym c =>
    cases s with
    | lend => simp [omAutomatonK] at htr
    | rend => simp [omAutomatonK] at htr
    | sym m =>
      cases m with
      | unmarked a =>
        rw [omAutomatonK_step_seekTarget_unmarked] at htr
        split_ifs at htr
        · rcases htr with ⟨rfl, -, -⟩; rfl
        · simp at htr
        · rcases htr with ⟨rfl, -, -⟩; rfl
      | marked a => simp [omAutomatonK] at htr
  | matched c =>
    cases s with
    | lend =>
      rw [omAutomatonK_step_matched_lend] at htr
      rcases htr with ⟨rfl, -, -⟩; rfl
    | rend => simp [omAutomatonK] at htr
    | sym m =>
      cases m with
      | unmarked a =>
        rw [omAutomatonK_step_matched_unmarked] at htr
        rcases htr with ⟨rfl, -, -⟩; rfl
      | marked a => simp [omAutomatonK] at htr
  | returnRight c =>
    cases s with
    | lend => simp [omAutomatonK] at htr
    | rend =>
      rw [omAutomatonK_step_returnRight_rend] at htr
      split_ifs at htr
      · rcases htr with ⟨rfl, -, -⟩; rfl
      · rcases htr with ⟨rfl, -, -⟩; rfl
    | sym m =>
      rw [omAutomatonK_step_returnRight_sym] at htr
      rcases htr with ⟨rfl, -, -⟩; rfl
  | accept => simp [omAutomatonK] at htr

private lemma cfg_step_not_phase1_closed {n : ℕ} (hn : 0 < n) {w : List Bool}
    {u v : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w}
    (hu : isPhase1 u.state = false) (huv : (omAutomatonK n hn).Step w u v) :
    isPhase1 v.state = false := by
  by_cases h0 : u.pos.val = 0
  · rw [OneLimitedAutomaton.step_lend_iff _ h0] at huv
    rcases huv with ⟨_, htr, -, -, -⟩
    exact step_not_phase1_closed hn hu htr
  · by_cases h1 : u.pos.val ≤ w.length
    · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at huv
      rcases huv with ⟨_, _, htr, -, -, -⟩
      exact step_not_phase1_closed hn hu htr
    · by_cases h2 : u.pos.val = w.length + 1
      · rw [OneLimitedAutomaton.step_rend_iff _ h2] at huv
        rcases huv with ⟨_, _, htr, -, -, -⟩
        exact step_not_phase1_closed hn hu htr
      · exact False.elim (OneLimitedAutomaton.not_step_halted _ (by omega) huv)

private lemma step_dir_of_state {n : ℕ} (hn : 0 < n) {q q' : OMStateK n} {m γ : MarkedSym Bool}
    {d : Dir} (h : (q', γ, d) ∈ (omAutomatonK n hn).step q (.sym m)) :
    (d = Dir.right ↔ isRightState q = true) ∧
    (d = Dir.right → isRightState q' = true) ∧
    (d = Dir.left → isRightState q' = false) := by
  cases q with
  | sweep1Before c =>
    cases m with
    | unmarked a =>
      rw [omAutomatonK_step_sweep1Before_unmarked] at h
      split_ifs at h
      · rcases h with h1 | h2
        · cases h1; simp [isRightState]
        · cases h2; simp [isRightState]
      · cases h; simp [isRightState]
    | marked a => simp [omAutomatonK] at h
  | sweep1After b c =>
    cases m with
    | unmarked a =>
      rw [omAutomatonK_step_sweep1After_unmarked] at h
      rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
    | marked a => simp [omAutomatonK] at h
  | readLastBlock c =>
    cases m with
    | unmarked a =>
      rw [omAutomatonK_step_readLastBlock_unmarked] at h
      split_ifs at h
      · rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
      · rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
    | marked a => simp [omAutomatonK] at h
  | seekMarked sym c =>
    cases m with
    | unmarked a =>
      rw [omAutomatonK_step_seekMarked_unmarked] at h
      rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
    | marked a =>
      rw [omAutomatonK_step_seekMarked_marked] at h
      split_ifs at h
      · rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
      · simp at h
      · rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
  | seekTarget sym c =>
    cases m with
    | unmarked a =>
      rw [omAutomatonK_step_seekTarget_unmarked] at h
      split_ifs at h
      · rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
      · simp at h
      · rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
    | marked a => simp [omAutomatonK] at h
  | matched c =>
    cases m with
    | unmarked a =>
      rw [omAutomatonK_step_matched_unmarked] at h
      rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
    | marked a => simp [omAutomatonK] at h
  | returnRight c =>
    rw [omAutomatonK_step_returnRight_sym] at h
    rcases h with ⟨rfl, -, rfl⟩; simp [isRightState]
  | accept => simp [omAutomatonK] at h

/-- `omAutomatonK n hn` is sweeping: head direction reverses only at `⊳` and `⊲`. -/
lemma omAutomatonK_isSweeping (n : ℕ) (hn : 0 < n) : (omAutomatonK n hn).IsSweeping := by
  rw [OneLimitedAutomaton.isSweeping_iff]
  intro w c₀ c₁ c₂ _ h01 h12 h1 hle
  rw [OneLimitedAutomaton.step_cell_iff _ h1 hle] at h12
  rcases h12 with ⟨γ₂, d₂, htr₂, hp₂, -, -⟩
  have hd₂ := (step_dir_of_state hn htr₂).1
  have h12_iff : c₁.pos.val < c₂.pos.val ↔ isRightState c₁.state = true := by
    rw [← hd₂, hp₂]
    cases d₂ <;> simp
  have h01_iff : c₀.pos.val < c₁.pos.val ↔ isRightState c₁.state = true := by
    by_cases h0 : c₀.pos.val = 0
    · rw [OneLimitedAutomaton.step_lend_iff _ h0] at h01
      rcases h01 with ⟨γ₁, htr₁, hp₁, -, -⟩
      cases hq : c₀.state <;> rw [hq] at htr₁ <;>
        simp only [omAutomatonK, Set.mem_empty_iff_false, Set.mem_singleton_iff,
          Prod.mk.injEq] at htr₁
      rcases htr₁ with ⟨hst, -⟩
      rw [hst]; simp [isRightState, h0, hp₁]
    · by_cases h0le : c₀.pos.val ≤ w.length
      · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h0le] at h01
        rcases h01 with ⟨γ₁, d₁, htr₁, hp₁, -, -⟩
        have hsd := step_dir_of_state hn htr₁
        cases d₁
        · simp only [Dir.stepPos_left] at hp₁
          have hf := hsd.2.2 rfl
          simp [hf]; omega
        · simp only [Dir.stepPos_right] at hp₁
          have ht := hsd.2.1 rfl
          simp [ht]; omega
      · by_cases h0r : c₀.pos.val = w.length + 1
        · rw [OneLimitedAutomaton.step_rend_iff _ h0r] at h01
          rcases h01 with ⟨γ₁, d₁, htr₁, hp₁, -, -⟩
          cases hq : c₀.state with
          | sweep1After b c =>
            rw [hq, omAutomatonK_step_sweep1After_rend] at htr₁
            split_ifs at htr₁
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr₁
              rcases htr₁ with ⟨hst, -, hd₁⟩
              rw [hd₁, h0r] at hp₁
              rw [hst]
              simp [isRightState] at hp₁ ⊢; omega
            · simp at htr₁
          | returnRight c =>
            rw [hq, omAutomatonK_step_returnRight_rend] at htr₁
            split_ifs at htr₁
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr₁
              rcases htr₁ with ⟨-, -, hd₁⟩
              rw [hd₁, h0r] at hp₁; simp at hp₁; omega
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr₁
              rcases htr₁ with ⟨hst, -, hd₁⟩
              rw [hd₁, h0r] at hp₁
              rw [hst]
              simp [isRightState] at hp₁ ⊢; omega
          | sweep1Before _ | readLastBlock _ | seekMarked _ _ | seekTarget _ _
          | matched _ | accept =>
            rw [hq] at htr₁; simp [omAutomatonK] at htr₁
        · exact False.elim (OneLimitedAutomaton.not_step_halted _ (by omega) h01)
  rw [h12_iff, h01_iff]

/-- Every state of `omAutomatonK n hn` other than `sweep1Before` is deterministic on every tape
symbol, and `sweep1Before` is deterministic on `.lend` and `.rend`. -/
private lemma omAutomatonK_step_subsingleton_of_not_sweep1Before {n : ℕ} (hn : 0 < n)
    (q : OMStateK n) (s : TapeSym (MarkedSym Bool))
    (hq : (∀ c, q ≠ .sweep1Before c) ∨ s = .lend ∨ s = .rend) :
    ((omAutomatonK n hn).step q s).Subsingleton := by
  cases q with
  | sweep1Before c =>
    rcases hq with hne | rfl | rfl
    · exact False.elim (hne c rfl)
    · simp [omAutomatonK]
    · simp [omAutomatonK]
  | sweep1After b c =>
    cases s with
    | lend => simp [omAutomatonK]
    | rend => rw [omAutomatonK_step_sweep1After_rend]; split_ifs <;> simp
    | sym m => cases m <;> simp [omAutomatonK]
  | readLastBlock c =>
    cases s with
    | lend => simp [omAutomatonK]
    | rend => simp [omAutomatonK]
    | sym m =>
      cases m with
      | unmarked a => rw [omAutomatonK_step_readLastBlock_unmarked]; split_ifs <;> simp
      | marked a => simp [omAutomatonK]
  | seekMarked sym c =>
    cases s with
    | lend => simp [omAutomatonK]
    | rend => simp [omAutomatonK]
    | sym m =>
      cases m with
      | unmarked a => simp [omAutomatonK]
      | marked a => rw [omAutomatonK_step_seekMarked_marked]; split_ifs <;> simp
  | seekTarget sym c =>
    cases s with
    | lend => simp [omAutomatonK]
    | rend => simp [omAutomatonK]
    | sym m =>
      cases m with
      | unmarked a => rw [omAutomatonK_step_seekTarget_unmarked]; split_ifs <;> simp
      | marked a => simp [omAutomatonK]
  | matched c =>
    cases s with
    | lend => simp [omAutomatonK]
    | rend => simp [omAutomatonK]
    | sym m => cases m <;> simp [omAutomatonK]
  | returnRight c =>
    cases s with
    | lend => simp [omAutomatonK]
    | rend => rw [omAutomatonK_step_returnRight_rend]; split_ifs <;> simp
    | sym m => simp [omAutomatonK]
  | accept => simp [omAutomatonK]

/-- Determinism of a single configuration step whenever `c.state` is not `sweep1Before _`. -/
lemma omAutomatonK_step_unique_of_not_sweep1Before {n : ℕ} (hn : 0 < n) {w : List Bool}
    {c c₁ c₂ : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w}
    (hq : ∀ k, c.state ≠ .sweep1Before k)
    (h₁ : (omAutomatonK n hn).Step w c c₁) (h₂ : (omAutomatonK n hn).Step w c c₂) :
    c₁ = c₂ := by
  by_cases h0 : c.pos.val = 0
  · rw [OneLimitedAutomaton.step_lend_iff _ h0] at h₁ h₂
    rcases h₁ with ⟨γ₁, htr₁, hp₁, ht₁, hv₁⟩
    rcases h₂ with ⟨γ₂, htr₂, hp₂, ht₂, hv₂⟩
    have heq := omAutomatonK_step_subsingleton_of_not_sweep1Before hn c.state .lend (Or.inl hq)
      htr₁ htr₂
    ext
    · exact congrArg Prod.fst heq
    · exact hp₁.trans hp₂.symm
    · exact congrFun (ht₁.trans ht₂.symm) _
    · exact congrFun (hv₁.trans hv₂.symm) _
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at h₁ h₂
      rcases h₁ with ⟨γ₁, d₁, htr₁, hp₁, ht₁, hv₁⟩
      rcases h₂ with ⟨γ₂, d₂, htr₂, hp₂, ht₂, hv₂⟩
      have heq := omAutomatonK_step_subsingleton_of_not_sweep1Before hn c.state
        (.sym (c.tape ⟨c.pos.val - 1, by omega⟩)) (Or.inl hq) htr₁ htr₂
      have hst : c₁.state = c₂.state := congrArg Prod.fst heq
      have hγ : γ₁ = γ₂ := congrArg (fun x => x.2.1) heq
      have hd : d₁ = d₂ := congrArg (fun x => x.2.2) heq
      ext
      · exact hst
      · rw [hp₁, hp₂, hd]
      · rw [ht₁, ht₂]; subst hγ; rfl
      · rw [hv₁, hv₂]
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [OneLimitedAutomaton.step_rend_iff _ h2] at h₁ h₂
        rcases h₁ with ⟨γ₁, d₁, htr₁, hp₁, ht₁, hv₁⟩
        rcases h₂ with ⟨γ₂, d₂, htr₂, hp₂, ht₂, hv₂⟩
        have heq := omAutomatonK_step_subsingleton_of_not_sweep1Before hn c.state .rend
          (Or.inl hq) htr₁ htr₂
        have hd : d₁ = d₂ := congrArg (fun x => x.2.2) heq
        ext
        · exact congrArg Prod.fst heq
        · rw [hp₁, hp₂, hd]
        · exact congrFun (ht₁.trans ht₂.symm) _
        · exact congrFun (hv₁.trans hv₂.symm) _
      · exact False.elim (OneLimitedAutomaton.not_step_halted _ (by omega) h₁)

/-- Phase-1 and tape-marking reachability invariant of `omAutomatonK n hn`. -/
def ReachInv {n : ℕ} (w : List Bool)
    (c : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w) : Prop :=
  match c.state with
  | .sweep1Before k =>
    1 ≤ c.pos.val ∧ c.pos.val ≤ w.length + 1 ∧
    k.val = (c.pos.val - 1) % n ∧
    (∀ i : Fin w.length, c.tape i = .unmarked w[i]) ∧
    (∀ i : Fin w.length, c.visited i = decide (i.val + 1 < c.pos.val))
  | .sweep1After hasNext k =>
    1 ≤ c.pos.val ∧ c.pos.val ≤ w.length + 1 ∧
    k.val = (c.pos.val - 1) % n ∧
    (∀ i : Fin w.length, c.visited i = decide (i.val + 1 < c.pos.val)) ∧
    ∃ m : Fin w.length, (m.val + 1) % n = 0 ∧ m.val + 1 < c.pos.val ∧
      (hasNext = true ↔ m.val + 2 < c.pos.val) ∧
      c.tape = tapeMarked w m
  | _ =>
    w.length % n = 0 ∧
    c.visited = visAll w ∧
    ∃ m : Fin w.length, (m.val + 1) % n = 0 ∧ m.val + 1 < w.length ∧
      c.tape = tapeMarked w m

/-- Characterization of `ReachInv` in state `sweep1Before`. -/
lemma reachInv_sweep1Before_iff {n : ℕ} {w : List Bool}
    {c : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w} {k : Fin n}
    (hq : c.state = .sweep1Before k) :
    ReachInv w c ↔
      1 ≤ c.pos.val ∧ c.pos.val ≤ w.length + 1 ∧
      k.val = (c.pos.val - 1) % n ∧
      (∀ i : Fin w.length, c.tape i = .unmarked w[i]) ∧
      (∀ i : Fin w.length, c.visited i = decide (i.val + 1 < c.pos.val)) := by
  simp [ReachInv, hq]

/-- Characterization of `ReachInv` in state `sweep1After`. -/
lemma reachInv_sweep1After_iff {n : ℕ} {w : List Bool}
    {c : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w} {b : Bool} {k : Fin n}
    (hq : c.state = .sweep1After b k) :
    ReachInv w c ↔
      1 ≤ c.pos.val ∧ c.pos.val ≤ w.length + 1 ∧
      k.val = (c.pos.val - 1) % n ∧
      (∀ i : Fin w.length, c.visited i = decide (i.val + 1 < c.pos.val)) ∧
      ∃ m : Fin w.length, (m.val + 1) % n = 0 ∧ m.val + 1 < c.pos.val ∧
        (b = true ↔ m.val + 2 < c.pos.val) ∧
        c.tape = tapeMarked w m := by
  simp [ReachInv, hq]

/-- Characterization of `ReachInv` outside Phase 1. -/
lemma reachInv_phase2_iff {n : ℕ} {w : List Bool}
    {c : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w}
    (hq : isPhase1 c.state = false) :
    ReachInv w c ↔
      w.length % n = 0 ∧ c.visited = visAll w ∧
      ∃ m : Fin w.length, (m.val + 1) % n = 0 ∧ m.val + 1 < w.length ∧
        c.tape = tapeMarked w m := by
  cases h : c.state <;> simp [isPhase1, h] at hq <;> simp [ReachInv, h]

/-- Every reachable configuration of `omAutomatonK n hn` satisfies `ReachInv`. -/
lemma reachInv_of_reachable {n : ℕ} (hn : 0 < n) {w : List Bool}
    {c : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w}
    (hr : (omAutomatonK n hn).Reachable w c) : ReachInv w c := by
  rw [OneLimitedAutomaton.reachable_iff] at hr
  induction hr with
  | refl =>
    rw [reachInv_sweep1Before_iff (k := ⟨0, hn⟩) (by simp)]
    refine ⟨by simp, by simp, by simp, fun _ => by simp, fun _ => by simp⟩
  | @tail c₁ c₂ _ hstep ih =>
    cases hq1 : c₁.state with
    | sweep1Before k =>
      rw [reachInv_sweep1Before_iff hq1] at ih
      rcases ih with ⟨hp1, hple, hkval, htape, hvis⟩
      by_cases hle : c₁.pos.val ≤ w.length
      · rw [OneLimitedAutomaton.step_cell_iff _ hp1 hle] at hstep
        rcases hstep with ⟨γ', d, htr, hp2, ht2, hv2⟩
        set idx : Fin w.length := ⟨c₁.pos.val - 1, by omega⟩
        have hidx_val : idx.val = c₁.pos.val - 1 := rfl
        rw [hq1, htape idx, omAutomatonK_step_sweep1Before_unmarked] at htr
        have hvis_idx : c₁.visited idx = false := by
          rw [hvis idx, hidx_val]; simp; omega
        rw [hvis_idx] at ht2
        simp only [Bool.false_eq_true, ite_false] at ht2
        have hvis2 : ∀ i : Fin w.length, c₂.visited i = decide (i.val + 1 < c₁.pos.val + 1) := by
          intro i
          rw [hv2]
          by_cases hi : i = idx
          · rw [hi, Function.update_self, hidx_val, show c₁.pos.val - 1 + 1 = c₁.pos.val by omega]
            simp
          · rw [Function.update_of_ne hi, hvis i]
            have hne : i.val ≠ c₁.pos.val - 1 := fun h => hi (Fin.ext h)
            by_cases hlt : i.val + 1 < c₁.pos.val
            · simp [hlt, show i.val + 1 < c₁.pos.val + 1 by omega]
            · simp [hlt, show ¬ i.val + 1 < c₁.pos.val + 1 by omega]
        split_ifs at htr with hk
        · have hdiv : c₁.pos.val % n = 0 := by
            have hpos_eq : c₁.pos.val = (c₁.pos.val - 1) + 1 := by omega
            rw [hpos_eq, ← Nat.mod_add_mod, ← hkval, hk, Nat.mod_self]
          rcases htr with h1 | h2
          · simp only [Prod.mk.injEq] at h1
            rcases h1 with ⟨hq2, rfl, rfl⟩
            simp only [Dir.stepPos_right] at hp2
            rw [reachInv_sweep1Before_iff hq2]
            refine ⟨by omega, by omega, by simpa [hp2] using hdiv.symm, ?_, ?_⟩
            · intro i
              rw [ht2]
              by_cases hi : i = idx
              · rw [hi, Function.update_self]
              · rw [Function.update_of_ne hi, htape i]
            · intro i; rw [hp2]; exact hvis2 i
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
            rcases h2 with ⟨hq2, rfl, rfl⟩
            simp only [Dir.stepPos_right] at hp2
            rw [reachInv_sweep1After_iff hq2]
            refine ⟨by omega, by omega, by simpa [hp2] using hdiv.symm,
              fun i => by rw [hp2]; exact hvis2 i, idx, ?_, by rw [hidx_val, hp2]; omega,
              by rw [hidx_val, hp2]; simp; omega, ?_⟩
            · rw [hidx_val, show c₁.pos.val - 1 + 1 = c₁.pos.val by omega, hdiv]
            · funext i
              rw [ht2]
              by_cases hi : i = idx
              · rw [hi, Function.update_self]; simp
              · rw [Function.update_of_ne hi, htape i]; simp [hi]
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr
          rcases htr with ⟨hq2, rfl, rfl⟩
          simp only [Dir.stepPos_right] at hp2
          rw [reachInv_sweep1Before_iff hq2]
          refine ⟨by omega, by omega, ?_, ?_, fun i => by rw [hp2]; exact hvis2 i⟩
          · simp only [incMod_val, hkval, hp2, Nat.add_sub_cancel]
            have hpos_eq : c₁.pos.val = (c₁.pos.val - 1) + 1 := by omega
            conv_rhs => rw [hpos_eq]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          · intro i
            rw [ht2]
            by_cases hi : i = idx
            · rw [hi, Function.update_self]
            · rw [Function.update_of_ne hi, htape i]
      · have hr1 : c₁.pos.val = w.length + 1 := by omega
        rw [OneLimitedAutomaton.step_rend_iff _ hr1] at hstep
        rcases hstep with ⟨_, _, htr, -, -, -⟩
        rw [hq1, omAutomatonK_step_sweep1Before_rend] at htr
        exact False.elim htr
    | sweep1After b k =>
      rw [reachInv_sweep1After_iff hq1] at ih
      rcases ih with ⟨hp1, hple, hkval, hvis, m, hm_mod, hm_lt, hhas, htape⟩
      by_cases hle : c₁.pos.val ≤ w.length
      · rw [OneLimitedAutomaton.step_cell_iff _ hp1 hle] at hstep
        rcases hstep with ⟨γ', d, htr, hp2, ht2, hv2⟩
        set idx : Fin w.length := ⟨c₁.pos.val - 1, by omega⟩
        have hidx_val : idx.val = c₁.pos.val - 1 := rfl
        have hidx_ne_m : idx ≠ m := fun heq => by
          have := congrArg Fin.val heq; rw [hidx_val] at this; omega
        have htm : c₁.tape idx = .unmarked w[idx] := by
          rw [htape]; simp [hidx_ne_m]
        rw [hq1, htm, omAutomatonK_step_sweep1After_unmarked] at htr
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr
        rcases htr with ⟨hq2, rfl, rfl⟩
        simp only [Dir.stepPos_right] at hp2
        have hvis_idx : c₁.visited idx = false := by
          rw [hvis idx, hidx_val]; simp; omega
        rw [hvis_idx] at ht2
        simp only [Bool.false_eq_true, ite_false] at ht2
        rw [reachInv_sweep1After_iff hq2]
        refine ⟨by omega, by omega, ?_, ?_, m, hm_mod, by omega, by simp; omega, ?_⟩
        · simp only [incMod_val, hkval, hp2, Nat.add_sub_cancel]
          have hpos_eq : c₁.pos.val = (c₁.pos.val - 1) + 1 := by omega
          conv_rhs => rw [hpos_eq]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        · intro i
          rw [hv2, hp2]
          by_cases hi : i = idx
          · rw [hi, Function.update_self, hidx_val, show c₁.pos.val - 1 + 1 = c₁.pos.val by omega]
            simp
          · rw [Function.update_of_ne hi, hvis i]
            have hne : i.val ≠ c₁.pos.val - 1 := fun h => hi (Fin.ext h)
            by_cases hlt : i.val + 1 < c₁.pos.val
            · simp [hlt, show i.val + 1 < c₁.pos.val + 1 by omega]
            · simp [hlt, show ¬ i.val + 1 < c₁.pos.val + 1 by omega]
        · funext i
          rw [ht2]
          by_cases hi : i = idx
          · rw [hi, Function.update_self]; simp [hidx_ne_m]
          · rw [Function.update_of_ne hi, htape]
      · have hr1 : c₁.pos.val = w.length + 1 := by omega
        rw [OneLimitedAutomaton.step_rend_iff _ hr1] at hstep
        rcases hstep with ⟨γ', d, htr, hp2, ht2, hv2⟩
        rw [hq1, omAutomatonK_step_sweep1After_rend] at htr
        split_ifs at htr with hbk
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr
          rcases htr with ⟨hq2, -, -⟩
          have hnot_p1 : isPhase1 c₂.state = false := by rw [hq2]; rfl
          rw [reachInv_phase2_iff hnot_p1]
          have hm_strict : m.val + 2 < c₁.pos.val := hhas.mp hbk.1
          refine ⟨?_, ?_, m, hm_mod, by omega, by rw [ht2, htape]⟩
          · rw [hr1, Nat.add_sub_cancel] at hkval; omega
          · funext i; rw [hv2, hvis i, hr1]; simp
        · exact False.elim htr
    | readLastBlock _ | seekMarked _ _ | seekTarget _ _ | matched _ | returnRight _ | accept =>
      have hu_not_p1 : isPhase1 c₁.state = false := by rw [hq1]; rfl
      rw [reachInv_phase2_iff hu_not_p1] at ih
      rcases ih with ⟨hwmod, hvis, m, hm_mod, hm_lt, htape⟩
      have hpres : c₂.tape = c₁.tape ∧ c₂.visited = c₁.visited := by
        by_cases h0 : c₁.pos.val = 0
        · rw [OneLimitedAutomaton.step_lend_iff _ h0] at hstep
          rcases hstep with ⟨_, _, _, ht, hv⟩; exact ⟨ht, hv⟩
        · by_cases h1 : c₁.pos.val ≤ w.length
          · rw [OneLimitedAutomaton.step_cell_iff _ (by omega) h1] at hstep
            rcases hstep with ⟨_, _, _, _, ht, hv⟩
            have hvi : c₁.visited ⟨c₁.pos.val - 1, by omega⟩ = true := by rw [hvis]; simp
            rw [hvi] at ht
            simp only [ite_true] at ht
            refine ⟨ht, ?_⟩
            funext i; rw [hv, hvis]
            by_cases hi : i = ⟨c₁.pos.val - 1, by omega⟩
            · rw [hi, Function.update_self]; simp
            · rw [Function.update_of_ne hi]
          · by_cases h2 : c₁.pos.val = w.length + 1
            · rw [OneLimitedAutomaton.step_rend_iff _ h2] at hstep
              rcases hstep with ⟨_, _, _, _, ht, hv⟩; exact ⟨ht, hv⟩
            · exact False.elim (OneLimitedAutomaton.not_step_halted _ (by omega) hstep)
      have hv_not_p1 := cfg_step_not_phase1_closed hn hu_not_p1 hstep
      rw [reachInv_phase2_iff hv_not_p1]
      exact ⟨hwmod, hpres.2.trans hvis, m, hm_mod, hm_lt, hpres.1.trans htape⟩

/-- `omAutomatonK n hn` is once-marking (`IsOnceMarking`). -/
lemma omAutomatonK_isOnceMarking (n : ℕ) (hn : 0 < n) : (omAutomatonK n hn).IsOnceMarking := by
  rw [OneLimitedAutomaton.isOnceMarking_iff]
  refine ⟨rfl, ?_⟩
  intro w c hr
  have hinv := reachInv_of_reachable hn hr
  cases hq : c.state with
  | sweep1Before k =>
    rw [reachInv_sweep1Before_iff hq] at hinv
    rcases hinv with ⟨-, -, -, htape, -⟩
    refine ⟨fun i => Or.inl (htape i), ?_⟩
    intro i hi _ _
    simp only [Set.mem_ofPred_eq, htape i] at hi
    cases hi
  | sweep1After b k =>
    rw [reachInv_sweep1After_iff hq] at hinv
    rcases hinv with ⟨-, -, -, -, m, -, -, -, htape⟩
    refine ⟨fun i => by rw [htape]; simp only [tapeMarked_apply]; split_ifs <;> simp, ?_⟩
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, htape, tapeMarked_apply] at hi hj
    split_ifs at hi with him
    · split_ifs at hj with hjm
      exact him.trans hjm.symm
  | readLastBlock _ | seekMarked _ _ | seekTarget _ _ | matched _ | returnRight _ | accept =>
    rw [reachInv_phase2_iff (by rw [hq]; rfl)] at hinv
    rcases hinv with ⟨-, -, m, -, -, htape⟩
    refine ⟨fun i => by rw [htape]; simp only [tapeMarked_apply]; split_ifs <;> simp, ?_⟩
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, htape, tapeMarked_apply] at hi hj
    split_ifs at hi with him
    · split_ifs at hj with hjm
      exact him.trans hjm.symm

/-- In every accepting computation, `omAutomatonK n hn` marks a unique tape cell. -/
lemma omAutomatonK_marksUniqueCellOnAccept (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).MarksUniqueCellOnAccept := by
  rw [OneLimitedAutomaton.marksUniqueCellOnAccept_iff]
  intro w c hr hacc
  rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc
  have hq : c.state = .accept := by simpa using hacc.2
  have hinv := reachInv_of_reachable hn hr
  rw [reachInv_phase2_iff (by rw [hq]; rfl)] at hinv
  rcases hinv with ⟨-, -, m, -, -, htape⟩
  refine ⟨⟨m, by simp [htape], fun i hi => ?_⟩,
    fun i => by rw [htape]; simp only [tapeMarked_apply]; split_ifs <;> simp⟩
  rw [htape, tapeMarked_apply] at hi
  split_ifs at hi with him
  exact him

/-- `omAutomatonK n hn` satisfies `NoFrozenMarkBeforeMark`. -/
lemma omAutomatonK_noFrozenMarkBeforeMark (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).NoFrozenMarkBeforeMark := by
  rw [OneLimitedAutomaton.noFrozenMarkBeforeMark_iff]
  intro w c hr hall h1 hle _ _ _
  have hinv := reachInv_of_reachable hn hr
  cases hq : c.state with
  | sweep1Before k =>
    rw [reachInv_sweep1Before_iff hq] at hinv
    rcases hinv with ⟨-, -, -, -, hvis⟩
    rw [hvis ⟨c.pos.val - 1, by omega⟩]; simp; omega
  | sweep1After b k =>
    rw [reachInv_sweep1After_iff hq] at hinv
    rcases hinv with ⟨-, -, -, -, m, -, -, -, htape⟩
    have hm := hall m
    rw [htape] at hm; simp at hm
  | readLastBlock _ | seekMarked _ _ | seekTarget _ _ | matched _ | returnRight _ | accept =>
    rw [reachInv_phase2_iff (by rw [hq]; rfl)] at hinv
    rcases hinv with ⟨-, -, m, -, -, htape⟩
    have hm := hall m
    rw [htape] at hm; simp at hm

/-- `omAutomatonK n hn` uses nondeterminism only on first visits to tape cells. -/
lemma omAutomatonK_isDetAfterFirstVisit (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).IsDetAfterFirstVisit := by
  rw [OneLimitedAutomaton.isDetAfterFirstVisit_iff]
  intro w c hr
  refine ⟨fun _ => omAutomatonK_step_subsingleton_of_not_sweep1Before hn c.state .lend
      (Or.inr (Or.inl rfl)),
    ?_,
    fun _ => omAutomatonK_step_subsingleton_of_not_sweep1Before hn c.state .rend
      (Or.inr (Or.inr rfl))⟩
  intro h1 hle hvis
  apply omAutomatonK_step_subsingleton_of_not_sweep1Before hn c.state _
  left
  intro k hq
  have hinv := reachInv_of_reachable hn hr
  rw [reachInv_sweep1Before_iff hq] at hinv
  have hv := hinv.2.2.2.2 ⟨c.pos.val - 1, by omega⟩
  rw [hvis] at hv
  simp at hv; omega

/-- `omAutomatonK n hn` uses nondeterminism only during its first left-to-right sweep. -/
lemma omAutomatonK_isDetAfterFirstSweep (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).IsDetAfterFirstSweep := by
  rw [OneLimitedAutomaton.isDetAfterFirstSweep_iff]
  intro w c₁ c₂ hr₁ hpos₁ hrt c₃ c₄ h3 h4
  by_cases hsb : ∀ k, c₂.state ≠ .sweep1Before k
  · exact omAutomatonK_step_unique_of_not_sweep1Before hn hsb h3 h4
  · push Not at hsb
    rcases hsb with ⟨k, hq2⟩
    rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c', hc₁c', hrest⟩
    · rw [OneLimitedAutomaton.step_rend_iff _ hpos₁] at h3
      rcases h3 with ⟨_, _, htr, -, -, -⟩
      rw [hq2, omAutomatonK_step_sweep1Before_rend] at htr
      exact False.elim htr
    · have hc'_not_p1 : isPhase1 c'.state = false := by
        rw [OneLimitedAutomaton.step_rend_iff _ hpos₁] at hc₁c'
        rcases hc₁c' with ⟨_, _, htr, -, -, -⟩
        cases hq1 : c₁.state with
        | sweep1Before _ =>
          rw [hq1, omAutomatonK_step_sweep1Before_rend] at htr; exact False.elim htr
        | sweep1After b c =>
          rw [hq1, omAutomatonK_step_sweep1After_rend] at htr
          split_ifs at htr
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr; rw [htr.1]; rfl
          · exact False.elim htr
        | returnRight c =>
          rw [hq1, omAutomatonK_step_returnRight_rend] at htr
          split_ifs at htr
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr; rw [htr.1]; rfl
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr; rw [htr.1]; rfl
        | readLastBlock _ | seekMarked _ _ | seekTarget _ _ | matched _ | accept =>
          rw [hq1] at htr; simp [omAutomatonK] at htr
      have hprop : ∀ a b,
          Relation.ReflTransGen ((omAutomatonK n hn).Step w) a b →
          isPhase1 a.state = false → isPhase1 b.state = false := by
        intro a b hab ha
        induction hab with
        | refl => exact ha
        | tail _ hst ih => exact cfg_step_not_phase1_closed hn ih hst
      have hc2_not_p1 : isPhase1 c₂.state = false := hprop c' c₂ hrest hc'_not_p1
      rw [hq2] at hc2_not_p1
      simp [isPhase1] at hc2_not_p1

end SweepingOM

end Papers.arxiv_2309_02763
