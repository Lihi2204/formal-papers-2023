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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_02763.LowerBounds
import Papers.arxiv_2309_02763.TransitionTables

/-!
# Linear-State `D-AM-1-LA` for `J_n`, Theorem 7 (`th:DAM->2DFA`), and `K_n` `AM-1-LA` Bound

This module constructs an explicit `(10 * n + 3)`-state deterministic always-marking `1`-limited
automaton (`D-AM-1-LA`) accepting the binary witness language `J_n` (`langJ n`) for every `n > 0`,
and proves Theorem 7 (`th:DAM->2DFA`, `main.tex:1081-1120`) of Giovanni Pighizzini and Luca
Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`), together
with the exponential `AM-1-LA` lower bound for `K_n` discussed in the Conclusion
(`main.tex:1213-1224`).

## Main definitions and results

- `DAMStateJ`, `card_damStateJ`: control state space of cardinality `10 * n + 3`.
- `damAutomatonJ`: deterministic always-marking `1-LA` accepting `langJ n`.
- `damAutomatonJ_isDeterministic`, `damAutomatonJ_isAlwaysMarking`, `damAutomatonJ_language`.
- `langJ_damLA_vs_twoWayNFA`: **Theorem 7 (`th:DAM->2DFA`)** — `J_n` is accepted by a
  `(10 * n + 3)`-state `D-AM-1-LA`, while every `2NFA` accepting `J_n` needs at least
  `2^((n - 1) / 2)` states.
- `langK_amLA_lower_bound`: every `k`-state `AM-1-LA` accepting `K_n` satisfies `2^n ≤ k + k^2`
  (exponential state blowup relative to the `O(n)`-state `OM-1-LA` of Theorem 3).
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Block Characterization of `J_n` -/

section BlockCharJ

/-- Index-based characterization of `langJ n`: a word of length `B * n` with `B ≥ 2`
whose first block (`0..n-1`) matches some later block `1 ≤ j < B`. -/
lemma mem_langJ_iff_blocks (n : ℕ) (w : List Bool) :
    w ∈ langJ n ↔
      ∃ (B j : ℕ) (_ : 2 ≤ B) (hlen : w.length = B * n) (_ : 1 ≤ j) (_ : j < B),
        ∀ r : ℕ, (hr : r < n) →
          w[r]'(by rw [hlen]; have : 1 * n ≤ B * n := Nat.mul_le_mul_right n (by omega); omega) =
          w[j * n + r]'(by
            rw [hlen]
            have hle : (j + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at hle; omega) := by
  rw [mem_langJ_iff]
  constructor
  · rintro ⟨x, xs, hpos, hxlen, hslen, hmem, rfl⟩
    have hflat_len : xs.flatten.length = xs.length * n := by
      clear hpos hmem
      induction xs with
      | nil => simp
      | cons y ys ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          hslen y (by simp), ih (fun z hz => hslen z (by simp [hz]))]
        ring
    have hflat_get : ∀ (k : ℕ) (hk : k < xs.length) (r : ℕ) (hr : r < n),
        xs.flatten[k * n + r]'(by
          rw [hflat_len]
          have hle : (k + 1) * n ≤ xs.length * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.succ_mul] at hle; omega) =
          xs[k][r]'(by rw [hslen _ (List.getElem_mem hk)]; exact hr) := by
      clear hpos hmem
      induction xs with
      | nil => intro k hk; simp at hk
      | cons y ys ih =>
        intro k hk r hr
        have hy : y.length = n := hslen y (by simp)
        have hys_len : ys.flatten.length = ys.length * n := by
          simp only [List.flatten_cons, List.length_append, List.length_cons, hy,
            Nat.succ_mul] at hflat_len
          omega
        cases k with
        | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
          rw [List.getElem_append_left (by omega)]
        | succ k =>
          simp only [List.flatten_cons, List.getElem_cons_succ]
          have hge : y.length ≤ (k + 1) * n + r := by
            rw [hy, Nat.succ_mul]; omega
          rw [List.getElem_append_right hge]
          have hidx : (k + 1) * n + r - y.length = k * n + r := by
            rw [hy, Nat.succ_mul]; omega
          simpa [hidx] using ih (fun z hz => hslen z (by simp [hz])) hys_len
            k (by simpa using hk) r hr
    rcases List.getElem_of_mem hmem with ⟨j, hj, hjx⟩
    refine ⟨xs.length + 1, j + 1, by omega, ?_, by omega, by omega, ?_⟩
    · simp only [List.length_append, hxlen, hflat_len]; ring
    · intro r hr
      rw [List.getElem_append_left (by omega)]
      have hge : x.length ≤ (j + 1) * n + r := by rw [hxlen, Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hidx : (j + 1) * n + r - x.length = j * n + r := by rw [hxlen, Nat.succ_mul]; omega
      simp only [hidx]
      rw [hflat_get j hj r hr]
      simp [hjx]
  · rintro ⟨B, j, hB, hlen, hj1, hjB, hmatch⟩
    let blk : Fin B → List Bool := fun t =>
      List.ofFn (fun r : Fin n => w[t.val * n + r.val]'(by
        have ht : t.val + 1 ≤ B := t.isLt
        have hle : (t.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n ht
        rw [Nat.succ_mul] at hle; omega))
    let x : List Bool := blk ⟨0, by omega⟩
    let xs : List (List Bool) := List.ofFn (fun t : Fin (B - 1) => blk ⟨t.val + 1, by omega⟩)
    have hblk_len : ∀ t : Fin B, (blk t).length = n := fun t => List.length_ofFn
    have hflat_drop : ∀ (m : ℕ) (hm : m ≤ B - 1),
        (List.ofFn (fun t : Fin m => blk ⟨t.val + 1, by omega⟩)).flatten =
          (w.drop n).take (m * n) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        have hih : (List.ofFn fun i : Fin m => blk ⟨i.castSucc.val + 1, by omega⟩).flatten =
            (w.drop n).take (m * n) := by
          simpa [Fin.val_castSucc] using ih (by omega)
        rw [hih]
        apply List.ext_getElem
        · simp only [List.length_append, List.length_take, List.length_drop, hblk_len]
          have h1 : m * n ≤ w.length - n := by
            rw [hlen]
            have hle : (m + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at hle; omega
          have h2 : (m + 1) * n ≤ w.length - n := by
            rw [hlen, Nat.succ_mul]
            have hle : (m + 2) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul, Nat.succ_mul] at hle; omega
          rw [min_eq_left h1, min_eq_left h2, Nat.succ_mul]
        · intro i hi1 hi2
          simp only [List.length_take, List.length_drop] at hi1 hi2
          have h1 : m * n ≤ w.length - n := by
            rw [hlen]
            have hle : (m + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at hle; omega
          by_cases hlt : i < m * n
          · rw [List.getElem_append_left
              (by simp only [List.length_take, List.length_drop, min_eq_left h1]; exact hlt)]
            simp [List.getElem_take, List.getElem_drop]
          · rw [List.getElem_append_right
              (by simp only [List.length_take, List.length_drop, min_eq_left h1]; omega)]
            simp only [List.length_take, List.length_drop, min_eq_left h1, List.getElem_take,
              List.getElem_drop, blk, List.getElem_ofFn, Fin.val_last]
            congr 1
            rw [Nat.succ_mul]; omega
    have hw_eq : x ++ xs.flatten = w := by
      have hxs : xs.flatten = w.drop n := by
        have h := hflat_drop (B - 1) le_rfl
        have hlen_drop : (w.drop n).length = (B - 1) * n := by
          simp only [List.length_drop, hlen]
          have h1 : B = (B - 1) + 1 := by omega
          have h2 : B * n = (B - 1) * n + n := by
            conv_lhs => rw [h1, Nat.succ_mul]
          omega
        rw [← hlen_drop, List.take_length] at h
        exact h
      have hx : x = w.take n := by
        apply List.ext_getElem
        · simp only [x, hblk_len, List.length_take]
          have hle : 1 * n ≤ w.length := by rw [hlen]; exact Nat.mul_le_mul_right n (by omega)
          omega
        · intro i hi1 hi2
          simp [x, blk, List.getElem_take]
      rw [hx, hxs, List.take_append_drop]
    refine ⟨x, xs, by simp [xs]; omega, hblk_len _, ?_, ?_, hw_eq.symm⟩
    · intro y hy
      simp only [xs, List.mem_ofFn] at hy
      rcases hy with ⟨t, rfl⟩
      exact hblk_len _
    · simp only [xs, List.mem_ofFn]
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      apply List.ext_getElem
      · simp [x, hblk_len]
      · intro r hr1 hr2
        simp only [hblk_len] at hr1
        simp only [x, blk, List.getElem_ofFn, Nat.zero_mul, Nat.zero_add]
        have hj' : j - 1 + 1 = j := by omega
        simpa [hj'] using (hmatch r hr1).symm

end BlockCharJ

/-! ### `(10 * n + 3)`-State Deterministic Always-Marking `1-LA` for `J_n` -/

section AutomatonJ

/-- Modular increment on `Fin n` (for `n > 0`). -/
private def incModJ {n : ℕ} (hn : 0 < n) (c : Fin n) : Fin n :=
  if h : c.val + 1 < n then ⟨c.val + 1, h⟩ else ⟨0, hn⟩

private lemma incModJ_val {n : ℕ} (hn : 0 < n) (c : Fin n) :
    (incModJ hn c).val = (c.val + 1) % n := by
  unfold incModJ
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have hEq : c.val + 1 = n := by omega
    simp [hEq]

/-- Control states of the `(10 * n + 3)`-state deterministic always-marking `1-LA` accepting
`J_n` (`main.tex:1081-1120`). -/
inductive DAMStateJ (n : ℕ) : Type
  /-- Mark the first `n` cells (`pos = 1..n`). -/
  | markFirst (c : Fin n)
  /-- Scan right across marked cells (`c = (pos - 1) % n`) to the first unmarked cell. -/
  | scanNext (c : Fin n)
  /-- Carry newly marked symbol `a` and block offset `c` left to `⊳`. -/
  | goLeft (a : Bool) (c : Fin n)
  /-- Walk right from `pos = 1` across block `0` counting `k` down to `0` to compare with `a`. -/
  | checkFirst (a : Bool) (isLast : Bool) (k : Fin n)
  /-- Return left to `⊳` and resume `scanNext 0`. -/
  | matchGoLeft
  /-- Return left to `⊳` and enter `skipScan 0` to finish skipping a mismatched block. -/
  | skipGoLeft
  /-- Sweep right from `pos = 1`, marking the remaining cells of the current mismatched block. -/
  | skipScan (c : Fin n)
  /-- Sweep right from `pos = n + 1`, marking all remaining cells and checking `n ∣ |w|`. -/
  | verifyLen (c : Fin n)
  /-- Accepting state entered past `⊲` once a matching block and `n ∣ |w|` are verified. -/
  | accept
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype.card (DAMStateJ n) = 10 * n + 3`. -/
def damStateJEquiv (n : ℕ) :
    DAMStateJ n ≃
      Fin n ⊕ Fin n ⊕ (Bool × Fin n) ⊕ (Bool × Bool × Fin n) ⊕
      Unit ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ Unit where
  toFun
    | .markFirst c => .inl c
    | .scanNext c => .inr (.inl c)
    | .goLeft a c => .inr (.inr (.inl (a, c)))
    | .checkFirst a b k => .inr (.inr (.inr (.inl (a, b, k))))
    | .matchGoLeft => .inr (.inr (.inr (.inr (.inl ()))))
    | .skipGoLeft => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .skipScan c => .inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))
    | .verifyLen c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))
    | .accept => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  invFun
    | .inl c => .markFirst c
    | .inr (.inl c) => .scanNext c
    | .inr (.inr (.inl (a, c))) => .goLeft a c
    | .inr (.inr (.inr (.inl (a, b, k)))) => .checkFirst a b k
    | .inr (.inr (.inr (.inr (.inl ())))) => .matchGoLeft
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .skipGoLeft
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))) => .skipScan c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))) => .verifyLen c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))) => .accept
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with c | (c | (⟨a, c⟩ | (⟨a, b, k⟩ | (⟨⟩ | (⟨⟩ | (c | (c | ⟨⟩))))))) <;> rfl

/-- `Fintype` instance for `DAMStateJ n`. -/
instance instFintypeDAMStateJ (n : ℕ) : Fintype (DAMStateJ n) :=
  Fintype.ofEquiv _ (damStateJEquiv n).symm

/-- Exact cardinality `Fintype.card (DAMStateJ n) = 10 * n + 3`. -/
lemma card_damStateJ (n : ℕ) : Fintype.card (DAMStateJ n) = 10 * n + 3 := by
  have h := Fintype.card_congr (damStateJEquiv n)
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  omega

/-- Deterministic partial transition function of `damAutomatonJ`. -/
private def damStepFun {n : ℕ} (hn : 0 < n) (q : DAMStateJ n)
    (s : TapeSym (MarkedSym Bool)) : Option (DAMStateJ n × MarkedSym Bool × Dir) :=
  match q, s with
  | .markFirst c, .sym (.unmarked a) =>
    if h : c.val + 1 < n then
      some (.markFirst ⟨c.val + 1, h⟩, .marked a, .right)
    else
      some (.scanNext ⟨0, hn⟩, .marked a, .right)
  | .scanNext c, .sym (.marked a) =>
    some (.scanNext (incModJ hn c), .marked a, .right)
  | .scanNext c, .sym (.unmarked a) =>
    some (.goLeft a c, .marked a, .left)
  | .goLeft a c, .sym (.marked b) =>
    some (.goLeft a c, .marked b, .left)
  | .goLeft a c, .lend =>
    some (.checkFirst a (decide (c.val + 1 = n)) c, .unmarked false, .right)
  | .checkFirst a isLast k, .sym (.marked b) =>
    if hk : 0 < k.val then
      some (.checkFirst a isLast ⟨k.val - 1, by omega⟩, .marked b, .right)
    else if b = a then
      if isLast then
        some (.verifyLen ⟨0, hn⟩, .marked b, .right)
      else
        some (.matchGoLeft, .marked b, .left)
    else if isLast then
      some (.matchGoLeft, .marked b, .left)
    else
      some (.skipGoLeft, .marked b, .left)
  | .matchGoLeft, .sym (.marked b) =>
    some (.matchGoLeft, .marked b, .left)
  | .matchGoLeft, .lend =>
    some (.scanNext ⟨0, hn⟩, .unmarked false, .right)
  | .skipGoLeft, .sym (.marked b) =>
    some (.skipGoLeft, .marked b, .left)
  | .skipGoLeft, .lend =>
    some (.skipScan ⟨0, hn⟩, .unmarked false, .right)
  | .skipScan c, .sym (.marked b) =>
    some (.skipScan (incModJ hn c), .marked b, .right)
  | .skipScan c, .sym (.unmarked b) =>
    if h : c.val + 1 < n then
      some (.skipScan ⟨c.val + 1, h⟩, .marked b, .right)
    else
      some (.scanNext ⟨0, hn⟩, .marked b, .right)
  | .verifyLen c, .sym (.marked b) =>
    some (.verifyLen (incModJ hn c), .marked b, .right)
  | .verifyLen c, .sym (.unmarked b) =>
    some (.verifyLen (incModJ hn c), .marked b, .right)
  | .verifyLen c, .rend =>
    if c.val = 0 then some (.accept, .unmarked false, .right) else none
  | _, _ => none

/-- The `(10 * n + 3)`-state deterministic always-marking `1-LA` accepting `langJ n`. -/
def damAutomatonJ (n : ℕ) (hn : 0 < n) :
    OneLimitedAutomaton (DAMStateJ n) Bool (MarkedSym Bool) where
  step q s := { t | damStepFun hn q s = some t }
  start := .markFirst ⟨0, hn⟩
  accept := {.accept}
  ofInput := MarkedSym.ofInput

/-- `damAutomatonJ n hn` is deterministic. -/
lemma damAutomatonJ_isDeterministic (n : ℕ) (hn : 0 < n) :
    (damAutomatonJ n hn).IsDeterministic := by
  rw [OneLimitedAutomaton.isDeterministic_iff]
  intro q s t₁ ht₁ t₂ ht₂
  simp only [damAutomatonJ, Set.mem_ofPred_eq] at ht₁ ht₂
  rw [ht₁] at ht₂
  exact Option.some.inj ht₂

/-- `damAutomatonJ n hn` is always-marking (Definition 2). -/
lemma damAutomatonJ_isAlwaysMarking (n : ℕ) (hn : 0 < n) :
    (damAutomatonJ n hn).IsAlwaysMarking := by
  rw [OneLimitedAutomaton.isAlwaysMarking_iff]
  refine ⟨rfl, fun q a q' γ d htr => ?_⟩
  simp only [damAutomatonJ, Set.mem_ofPred_eq] at htr
  cases q with
  | markFirst c =>
    unfold damStepFun at htr; dsimp only at htr
    split_ifs at htr <;> (cases htr; rfl)
  | scanNext c => cases htr; rfl
  | goLeft _ _ => cases htr
  | checkFirst _ _ _ => cases htr
  | matchGoLeft => cases htr
  | skipGoLeft => cases htr
  | skipScan c =>
    unfold damStepFun at htr; dsimp only at htr
    split_ifs at htr <;> (cases htr; rfl)
  | verifyLen c => cases htr; rfl
  | accept => cases htr

/-! ### Deterministic Macro-Steps and Language Equivalence `L(damAutomatonJ n) = J_n` -/

/-- Canonical configuration with exactly the prefix `0 .. M - 1` visited and marked. -/
private def prefCfg {n : ℕ} (w : List Bool) (M : ℕ) (q : DAMStateJ n) (p : Fin (w.length + 3)) :
    OneLimitedAutomaton.Cfg (DAMStateJ n) (MarkedSym Bool) w where
  state := q
  pos := p
  tape i := if i.val < M then .marked w[i] else .unmarked w[i]
  visited i := decide (i.val < M)

@[simp] private lemma prefCfg_state {n : ℕ} (w : List Bool) (M : ℕ) (q : DAMStateJ n)
    (p : Fin (w.length + 3)) : (prefCfg w M q p).state = q := rfl

@[simp] private lemma prefCfg_pos {n : ℕ} (w : List Bool) (M : ℕ) (q : DAMStateJ n)
    (p : Fin (w.length + 3)) : (prefCfg w M q p).pos = p := rfl

private lemma prefCfg_zero_eq_init {n : ℕ} (hn : 0 < n) (w : List Bool) :
    prefCfg w 0 (.markFirst ⟨0, hn⟩) ⟨1, by omega⟩ = (damAutomatonJ n hn).initCfg w := by
  ext
  · simp [damAutomatonJ]
  · simp
  · simp [prefCfg, damAutomatonJ, MarkedSym.ofInput_apply]
  · simp [prefCfg]

private lemma prefCfg_tape_mark_next {w : List Bool} {M : ℕ} (hM : M < w.length) :
    Function.update
      (fun i : Fin w.length =>
        if i.val < M then MarkedSym.marked w[i] else MarkedSym.unmarked w[i])
      ⟨M, hM⟩ (MarkedSym.marked w[M]) =
    (fun i : Fin w.length =>
      if i.val < M + 1 then MarkedSym.marked w[i] else MarkedSym.unmarked w[i]) := by
  funext i
  by_cases hi : i = ⟨M, hM⟩
  · subst hi; simp
  · have hne : i.val ≠ M := fun h => hi (Fin.ext h)
    rw [Function.update_of_ne hi]
    by_cases hlt : i.val < M
    · have hlt' : i.val < M + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ i.val < M + 1 := by omega
      simp [hlt, hlt']

private lemma prefCfg_vis_mark_next {w : List Bool} {M : ℕ} (hM : M < w.length) :
    Function.update (fun i : Fin w.length => decide (i.val < M)) ⟨M, hM⟩ true =
    (fun i : Fin w.length => decide (i.val < M + 1)) := by
  funext i
  by_cases hi : i = ⟨M, hM⟩
  · subst hi; simp
  · have hne : i.val ≠ M := fun h => hi (Fin.ext h)
    rw [Function.update_of_ne hi]
    by_cases hlt : i.val < M
    · have hlt' : i.val < M + 1 := by omega
      simp [hlt, hlt']
    · have hlt' : ¬ i.val < M + 1 := by omega
      simp [hlt, hlt']

/-- Deterministic non-halted run of `damAutomatonJ`. -/
private inductive DAMRun {n : ℕ} (hn : 0 < n) (w : List Bool) :
    OneLimitedAutomaton.Cfg (DAMStateJ n) (MarkedSym Bool) w →
    OneLimitedAutomaton.Cfg (DAMStateJ n) (MarkedSym Bool) w → Prop
  | refl (c) : DAMRun hn w c c
  | head {a b c} :
      a.pos.val ≤ w.length + 1 →
      (damAutomatonJ n hn).Step w a b →
      DAMRun hn w b c →
      DAMRun hn w a c

private lemma damRun_trans {n : ℕ} {hn : 0 < n} {w : List Bool} {a b c}
    (h1 : DAMRun hn w a b) (h2 : DAMRun hn w b c) : DAMRun hn w a c := by
  induction h1 with
  | refl => exact h2
  | head hp hs _ ih => exact DAMRun.head hp hs (ih h2)

private lemma damRun_to_rtg {n : ℕ} {hn : 0 < n} {w : List Bool} {a b} (h : DAMRun hn w a b) :
    Relation.ReflTransGen ((damAutomatonJ n hn).Step w) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | head _ hs _ ih => exact Relation.ReflTransGen.head hs ih

/-- Determinism of `damAutomatonJ` transports acceptance along any `DAMRun`. -/
private lemma damRun_accept_iff {n : ℕ} {hn : 0 < n} {w : List Bool} {a b}
    (hrun : DAMRun hn w a b) :
    (∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w) a c_acc ∧
      (damAutomatonJ n hn).IsAcceptingCfg c_acc) ↔
    (∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w) b c_acc ∧
      (damAutomatonJ n hn).IsAcceptingCfg c_acc) := by
  constructor
  · rintro ⟨c_acc, hreach, hacc⟩
    refine ⟨c_acc, ?_, hacc⟩
    induction hrun with
    | refl => exact hreach
    | head hp hs _ ih =>
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨mid, hsm, hrest⟩
      · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc; omega
      · have hmeq := (damAutomatonJ_isDeterministic n hn).step_unique hsm hs
        subst hmeq
        exact ih hrest
  · rintro ⟨c_acc, hreach, hacc⟩
    exact ⟨c_acc, (damRun_to_rtg hrun).trans hreach, hacc⟩

/-- A stuck non-halted configuration cannot reach any accepting configuration. -/
private lemma not_accept_of_stuck {n : ℕ} {hn : 0 < n} {w : List Bool}
    {c : OneLimitedAutomaton.Cfg (DAMStateJ n) (MarkedSym Bool) w}
    (hp : c.pos.val ≤ w.length + 1) (hstuck : ∀ c', ¬ (damAutomatonJ n hn).Step w c c') :
    ¬ ∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w) c c_acc ∧
      (damAutomatonJ n hn).IsAcceptingCfg c_acc := by
  rintro ⟨c_acc, hreach, hacc⟩
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨mid, hsm, _⟩
  · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc; omega
  · exact hstuck mid hsm

/-- Macro-step for a single cell move in `prefCfg` on an already-marked cell (`p ≤ M`). -/
private lemma step_pref_marked {n : ℕ} (hn : 0 < n) (w : List Bool)
    {M p : ℕ} (hp1 : 1 ≤ p) (hpM : p ≤ M) (hMw : M ≤ w.length)
    (q q' : DAMStateJ n) (d : Dir)
    (htr : damStepFun hn q (.sym (.marked (w[p - 1]'(by omega)))) =
      some (q', .marked (w[p - 1]'(by omega)), d)) :
    (damAutomatonJ n hn).Step w
      (prefCfg w M q ⟨p, by omega⟩)
      (prefCfg w M q' ⟨d.stepPos p, by
        cases d <;> simp only [Dir.stepPos_left, Dir.stepPos_right] <;> omega⟩) := by
  rw [OneLimitedAutomaton.step_cell_iff _ (by simp; omega) (by simp; omega)]
  have hlt : p - 1 < M := by omega
  refine ⟨.marked (w[p - 1]'(by omega)), d, ?_, rfl, ?_, ?_⟩
  · simp [damAutomatonJ, prefCfg, hlt, htr]
  · simp [prefCfg, hlt]
  · funext i
    by_cases hi : i = ⟨p - 1, by omega⟩
    · subst hi; simp [prefCfg, hlt]
    · simp [prefCfg, Function.update_of_ne hi]

/-- Macro-step for a single cell move in `prefCfg` on the first unmarked cell (`p = M + 1`). -/
private lemma step_pref_unmarked {n : ℕ} (hn : 0 < n) (w : List Bool)
    {M : ℕ} (hM : M < w.length)
    (q q' : DAMStateJ n) (d : Dir)
    (htr : damStepFun hn q (.sym (.unmarked w[M])) = some (q', .marked w[M], d)) :
    (damAutomatonJ n hn).Step w
      (prefCfg w M q ⟨M + 1, by omega⟩)
      (prefCfg w (M + 1) q' ⟨d.stepPos (M + 1), by
        cases d <;> simp only [Dir.stepPos_left, Dir.stepPos_right] <;> omega⟩) := by
  rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp; omega)]
  refine ⟨.marked w[M], d, ?_, rfl, ?_, ?_⟩
  · simp [damAutomatonJ, prefCfg, htr]
  · simp only [prefCfg, Nat.add_sub_cancel, lt_self_iff_false, decide_false, Bool.false_eq_true,
      ite_false]
    exact (prefCfg_tape_mark_next hM).symm
  · simp only [prefCfg, Nat.add_sub_cancel]
    exact (prefCfg_vis_mark_next hM).symm

/-- Macro-step for `markFirst`: marks cells `0..n-1` if `n ≤ w.length`, else halts rejecting. -/
private lemma run_markFirst {n : ℕ} (hn : 0 < n) (w : List Bool) :
    (∀ hlen : n ≤ w.length,
      DAMRun hn w (prefCfg w 0 (.markFirst ⟨0, hn⟩) ⟨1, by omega⟩)
        (prefCfg w n (.scanNext ⟨0, hn⟩) ⟨n + 1, by omega⟩)) ∧
    (w.length < n →
      ∃ c_st, c_st.pos.val ≤ w.length + 1 ∧
        DAMRun hn w (prefCfg w 0 (.markFirst ⟨0, hn⟩) ⟨1, by omega⟩) c_st ∧
        ∀ c', ¬ (damAutomatonJ n hn).Step w c_st c') := by
  have haux : ∀ k (hk : k ≤ n) (hkw : k ≤ w.length),
      (∀ (hlen : n ≤ w.length) (hkn : k < n),
        DAMRun hn w (prefCfg w k (.markFirst ⟨k, hkn⟩) ⟨k + 1, by omega⟩)
          (prefCfg w n (.scanNext ⟨0, hn⟩) ⟨n + 1, by omega⟩)) ∧
      (∀ (hlen : w.length < n) (hkw' : k ≤ w.length),
        DAMRun hn w (prefCfg w k (.markFirst ⟨k, by omega⟩) ⟨k + 1, by omega⟩)
          (prefCfg w w.length (.markFirst ⟨w.length, hlen⟩) ⟨w.length + 1, by omega⟩)) := by
    intro k
    induction hrem : n - k generalizing k with
    | zero =>
      intro hk _
      exact ⟨fun _ hkn => by omega, fun hlen hkw' => by omega⟩
    | succ rem ih =>
      intro hk hkw
      refine ⟨fun hlen hkn => ?_, fun hlen hkw' => ?_⟩
      · have hstep := step_pref_unmarked hn w (by omega : k < w.length) (.markFirst ⟨k, hkn⟩)
          (if h : k + 1 < n then .markFirst ⟨k + 1, h⟩ else .scanNext ⟨0, hn⟩) .right
          (by unfold damStepFun; dsimp only; split_ifs <;> rfl)
        split_ifs at hstep with hlt
        · exact DAMRun.head (by simp; omega) (by simpa using hstep)
            ((ih (k + 1) (by omega) (by omega) (by omega)).1 hlen hlt)
        · have hk1 : k + 1 = n := by omega
          exact DAMRun.head (by simp; omega) (by simpa [hk1] using hstep) (DAMRun.refl _)
      · by_cases hltw : k < w.length
        · have hlt : k + 1 < n := by omega
          have hstep := step_pref_unmarked hn w hltw (.markFirst ⟨k, by omega⟩)
            (.markFirst ⟨k + 1, hlt⟩) .right
            (by unfold damStepFun; dsimp only; simp [hlt])
          exact DAMRun.head (by simp; omega) (by simpa using hstep)
            ((ih (k + 1) (by omega) (by omega) (by omega)).2 hlen (by omega))
        · have heq : k = w.length := by omega
          subst heq
          exact DAMRun.refl _
  refine ⟨fun hlen => (haux 0 (by omega) (by omega)).1 hlen hn, fun hlt => ?_⟩
  refine ⟨prefCfg w w.length (.markFirst ⟨w.length, hlt⟩) ⟨w.length + 1, by omega⟩,
    by simp, (haux 0 (by omega) (by omega)).2 hlt (Nat.zero_le _), ?_⟩
  intro c' hstep
  rw [OneLimitedAutomaton.step_rend_iff _ (by simp)] at hstep
  rcases hstep with ⟨_, _, htr, -⟩
  simp [damAutomatonJ, damStepFun] at htr

/-- Generic left sweep across marked cells `1 .. p` (`p ≤ M ≤ w.length`) to `⊳` (`pos = 0`). -/
private lemma run_left_sweep {n : ℕ} (hn : 0 < n) (w : List Bool) {M : ℕ} (hMw : M ≤ w.length)
    (q : DAMStateJ n)
    (hleft : ∀ b, damStepFun hn q (.sym (.marked b)) = some (q, .marked b, .left)) :
    ∀ (p : ℕ) (hpM : p ≤ M),
      DAMRun hn w (prefCfg w M q ⟨p, by omega⟩) (prefCfg w M q ⟨0, by omega⟩) := by
  intro p
  induction p with
  | zero => intro _; exact DAMRun.refl _
  | succ p ih =>
    intro hpM
    have hstep := step_pref_marked hn w (by omega) hpM hMw q q .left (hleft _)
    exact DAMRun.head (by simp; omega) (by simpa using hstep) (ih (by omega))

/-- Macro-step for `scanNext`: sweeps right from `pos = p` (`1 ≤ p ≤ M + 1`) with counter
`(p - 1) % n` to `pos = M + 1` with counter `M % n`. -/
private lemma run_scanNext {n : ℕ} (hn : 0 < n) (w : List Bool) {M : ℕ} (hMw : M ≤ w.length) :
    ∀ (p : ℕ), 1 ≤ p → ∀ (hpM : p ≤ M + 1),
      DAMRun hn w
        (prefCfg w M (.scanNext ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) ⟨p, by omega⟩)
        (prefCfg w M (.scanNext ⟨M % n, Nat.mod_lt _ hn⟩) ⟨M + 1, by omega⟩) := by
  intro p hp1 hpM
  induction hrem : M + 1 - p generalizing p with
  | zero =>
    have heq : p = M + 1 := by omega
    subst heq
    exact DAMRun.refl _
  | succ rem ih =>
    have hpM' : p ≤ M := by omega
    have hstep := step_pref_marked hn w hp1 hpM' hMw
      (.scanNext ⟨(p - 1) % n, Nat.mod_lt _ hn⟩)
      (.scanNext (incModJ hn ⟨(p - 1) % n, Nat.mod_lt _ hn⟩)) .right rfl
    have hmod : incModJ hn ⟨(p - 1) % n, Nat.mod_lt _ hn⟩ = ⟨p % n, Nat.mod_lt _ hn⟩ := by
      ext
      have hp_eq : (p - 1) + 1 = p := by omega
      rw [incModJ_val, Nat.mod_add_mod, hp_eq]
    have hstep' : (damAutomatonJ n hn).Step w
        (prefCfg w M (.scanNext ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) ⟨p, by omega⟩)
        (prefCfg w M (.scanNext ⟨p % n, Nat.mod_lt _ hn⟩) ⟨p + 1, by omega⟩) := by
      simpa [hmod] using hstep
    exact DAMRun.head (by simp; omega) hstep' (ih (p + 1) (by omega) (by omega) (by omega))

/-- Macro-step for `checkFirst`: walks right `k` steps from `pos = p` (`1 ≤ p`, `p + k ≤ M`)
landing at `pos = p + k` with counter `0`. -/
private lemma run_checkFirst {n : ℕ} (hn : 0 < n) (w : List Bool) {M : ℕ} (hMw : M ≤ w.length)
    (a isLast : Bool) :
    ∀ (k : ℕ) (hk : k < n) (p : ℕ), 1 ≤ p → ∀ (hpk : p + k ≤ M),
      DAMRun hn w
        (prefCfg w M (.checkFirst a isLast ⟨k, hk⟩) ⟨p, by omega⟩)
        (prefCfg w M (.checkFirst a isLast ⟨0, hn⟩) ⟨p + k, by omega⟩) := by
  intro k
  induction k with
  | zero => intro _ p _ _; simpa using DAMRun.refl _
  | succ k ih =>
    intro hk p hp1 hpk
    have hstep := step_pref_marked hn w hp1 (by omega : p ≤ M) hMw
      (.checkFirst a isLast ⟨k + 1, hk⟩)
      (.checkFirst a isLast ⟨k, by omega⟩) .right
      (by unfold damStepFun; dsimp only; simp)
    have htail := ih (by omega) (p + 1) (by omega) (by omega)
    have hadd : p + 1 + k = p + (k + 1) := by omega
    have htail' : DAMRun hn w
        (prefCfg w M (.checkFirst a isLast ⟨k, by omega⟩) ⟨p + 1, by omega⟩)
        (prefCfg w M (.checkFirst a isLast ⟨0, hn⟩) ⟨p + (k + 1), by omega⟩) := by
      simpa [hadd] using htail
    exact DAMRun.head (by simp; omega) (by simpa using hstep) htail'

/-- Macro-step for `skipScan` over already-marked cells `1 .. M + 1`. -/
private lemma run_skipScan_marked {n : ℕ} (hn : 0 < n) (w : List Bool)
    {M : ℕ} (hMw : M ≤ w.length) :
    ∀ (p : ℕ), 1 ≤ p → ∀ (hpM : p ≤ M + 1),
      DAMRun hn w
        (prefCfg w M (.skipScan ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) ⟨p, by omega⟩)
        (prefCfg w M (.skipScan ⟨M % n, Nat.mod_lt _ hn⟩) ⟨M + 1, by omega⟩) := by
  intro p hp1 hpM
  induction hrem : M + 1 - p generalizing p with
  | zero =>
    have heq : p = M + 1 := by omega
    subst heq
    exact DAMRun.refl _
  | succ rem ih =>
    have hpM' : p ≤ M := by omega
    have hstep := step_pref_marked hn w hp1 hpM' hMw
      (.skipScan ⟨(p - 1) % n, Nat.mod_lt _ hn⟩)
      (.skipScan (incModJ hn ⟨(p - 1) % n, Nat.mod_lt _ hn⟩)) .right rfl
    have hmod : incModJ hn ⟨(p - 1) % n, Nat.mod_lt _ hn⟩ = ⟨p % n, Nat.mod_lt _ hn⟩ := by
      ext
      have hp_eq : (p - 1) + 1 = p := by omega
      rw [incModJ_val, Nat.mod_add_mod, hp_eq]
    have hstep' : (damAutomatonJ n hn).Step w
        (prefCfg w M (.skipScan ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) ⟨p, by omega⟩)
        (prefCfg w M (.skipScan ⟨p % n, Nat.mod_lt _ hn⟩) ⟨p + 1, by omega⟩) := by
      simpa [hmod] using hstep
    exact DAMRun.head (by simp; omega) hstep' (ih (p + 1) (by omega) (by omega) (by omega))

/-- Macro-step for `skipScan` marking the remaining unmarked cells `j * n + r .. (j + 1) * n - 1`
of block `j`. -/
private lemma run_skipScan_tail {n : ℕ} (hn : 0 < n) (w : List Bool) (j : ℕ) :
    ∀ (r : ℕ) (hr : r < n) (hle : j * n + r ≤ w.length),
      (∀ hlen : (j + 1) * n ≤ w.length,
        DAMRun hn w
          (prefCfg w (j * n + r) (.skipScan ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩)
          (prefCfg w ((j + 1) * n) (.scanNext ⟨0, hn⟩) ⟨(j + 1) * n + 1, by omega⟩)) ∧
      (w.length < (j + 1) * n →
        ∃ c_st, c_st.pos.val ≤ w.length + 1 ∧
          DAMRun hn w
            (prefCfg w (j * n + r) (.skipScan ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩) c_st ∧
          ∀ c', ¬ (damAutomatonJ n hn).Step w c_st c') := by
  intro r hr hle
  induction hrem : n - r generalizing r with
  | zero => omega
  | succ rem ih =>
    refine ⟨fun hlen => ?_, fun hlt => ?_⟩
    · have hM : j * n + r < w.length := by rw [Nat.succ_mul] at hlen; omega
      have hstep := step_pref_unmarked hn w hM (.skipScan ⟨r, hr⟩)
        (if h : r + 1 < n then .skipScan ⟨r + 1, h⟩ else .scanNext ⟨0, hn⟩) .right
        (by unfold damStepFun; dsimp only; split_ifs <;> rfl)
      split_ifs at hstep with hr1
      · have htail := (ih (r + 1) hr1 (by omega) (by omega)).1 hlen
        have ha : j * n + r + 1 = j * n + (r + 1) := by omega
        exact DAMRun.head (by simp; omega) (by simpa [ha] using hstep) htail
      · have hEq : j * n + r + 1 = (j + 1) * n := by rw [Nat.succ_mul]; omega
        exact DAMRun.head (by simp; omega) (by simpa [hEq] using hstep) (DAMRun.refl _)
    · by_cases hM : j * n + r < w.length
      · have hr1 : r + 1 < n := by rw [Nat.succ_mul] at hlt; omega
        have hstep := step_pref_unmarked hn w hM (.skipScan ⟨r, hr⟩)
          (.skipScan ⟨r + 1, hr1⟩) .right (by unfold damStepFun; dsimp only; simp [hr1])
        rcases (ih (r + 1) hr1 (by omega) (by omega)).2 hlt with ⟨c_st, hp_st, hrun_st, hstuck⟩
        have ha : j * n + r + 1 = j * n + (r + 1) := by omega
        exact ⟨c_st, hp_st, DAMRun.head (by simp; omega) (by simpa [ha] using hstep) hrun_st,
          hstuck⟩
      · have heq : j * n + r = w.length := by omega
        refine ⟨prefCfg w (j * n + r) (.skipScan ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩,
          by simp; omega, DAMRun.refl _, ?_⟩
        intro c' hstep
        rw [OneLimitedAutomaton.step_rend_iff _ (by simp; omega)] at hstep
        rcases hstep with ⟨_, _, htr, -⟩
        simp [damAutomatonJ, damStepFun] at htr

/-- Macro-step for `verifyLen`: sweeping right from `pos = n + 1` with counter `0`,
accepts iff `n ∣ w.length`. -/
private lemma run_verifyLen_accept_iff {n : ℕ} (hn : 0 < n) (w : List Bool)
    {M : ℕ} (hnM : n ≤ M) (hMw : M ≤ w.length) :
    (∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w)
        (prefCfg w M (.verifyLen ⟨0, hn⟩) ⟨n + 1, by omega⟩) c_acc ∧
      (damAutomatonJ n hn).IsAcceptingCfg c_acc) ↔
      n ∣ w.length := by
  have hmarked : ∀ (p : ℕ), n + 1 ≤ p → ∀ (hpM : p ≤ M + 1),
      DAMRun hn w
        (prefCfg w M (.verifyLen ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) ⟨p, by omega⟩)
        (prefCfg w M (.verifyLen ⟨M % n, Nat.mod_lt _ hn⟩) ⟨M + 1, by omega⟩) := by
    intro p hp1 hpM
    induction hrem : M + 1 - p generalizing p with
    | zero =>
      have heq : p = M + 1 := by omega
      subst heq; exact DAMRun.refl _
    | succ rem ih =>
      have hstep := step_pref_marked hn w (p := p) (by omega) (by omega) hMw
        (.verifyLen ⟨(p - 1) % n, Nat.mod_lt _ hn⟩)
        (.verifyLen (incModJ hn ⟨(p - 1) % n, Nat.mod_lt _ hn⟩)) .right rfl
      have hmod : incModJ hn ⟨(p - 1) % n, Nat.mod_lt _ hn⟩ = ⟨p % n, Nat.mod_lt _ hn⟩ := by
        ext
        have hp_eq : (p - 1) + 1 = p := by omega
        rw [incModJ_val, Nat.mod_add_mod, hp_eq]
      have hstep' : (damAutomatonJ n hn).Step w
          (prefCfg w M (.verifyLen ⟨(p - 1) % n, Nat.mod_lt _ hn⟩) ⟨p, by omega⟩)
          (prefCfg w M (.verifyLen ⟨p % n, Nat.mod_lt _ hn⟩) ⟨p + 1, by omega⟩) := by
        simpa [hmod] using hstep
      exact DAMRun.head (by simp; omega) hstep' (ih (p + 1) (by omega) (by omega) (by omega))
  have hunm : ∀ (m : ℕ) (hm : m ≤ w.length),
      DAMRun hn w
        (prefCfg w m (.verifyLen ⟨m % n, Nat.mod_lt _ hn⟩) ⟨m + 1, by omega⟩)
        (prefCfg w w.length (.verifyLen ⟨w.length % n, Nat.mod_lt _ hn⟩)
          ⟨w.length + 1, by omega⟩) := by
    intro m hm
    induction hrem : w.length - m generalizing m with
    | zero =>
      have heq : m = w.length := by omega
      subst heq; exact DAMRun.refl _
    | succ rem ih =>
      have hstep := step_pref_unmarked hn w (by omega : m < w.length)
        (.verifyLen ⟨m % n, Nat.mod_lt _ hn⟩)
        (.verifyLen (incModJ hn ⟨m % n, Nat.mod_lt _ hn⟩)) .right rfl
      have hmod : incModJ hn ⟨m % n, Nat.mod_lt _ hn⟩ = ⟨(m + 1) % n, Nat.mod_lt _ hn⟩ := by
        ext; rw [incModJ_val, Nat.mod_add_mod]
      have hstep' : (damAutomatonJ n hn).Step w
          (prefCfg w m (.verifyLen ⟨m % n, Nat.mod_lt _ hn⟩) ⟨m + 1, by omega⟩)
          (prefCfg w (m + 1) (.verifyLen ⟨(m + 1) % n, Nat.mod_lt _ hn⟩) ⟨m + 2, by omega⟩) := by
        simpa [hmod] using hstep
      exact DAMRun.head (by simp; omega) hstep' (ih (m + 1) (by omega) (by omega))
  have hrun_end : DAMRun hn w
      (prefCfg w M (.verifyLen ⟨0, hn⟩) ⟨n + 1, by omega⟩)
      (prefCfg w w.length (.verifyLen ⟨w.length % n, Nat.mod_lt _ hn⟩)
        ⟨w.length + 1, by omega⟩) := by
    have h0 : (⟨0, hn⟩ : Fin n) = ⟨(n + 1 - 1) % n, Nat.mod_lt _ hn⟩ := by ext; simp
    rw [h0]
    exact damRun_trans (hmarked (n + 1) le_rfl (by omega)) (hunm M hMw)
  rw [damRun_accept_iff hrun_end]
  by_cases hdvd : w.length % n = 0
  · have hdvd' : n ∣ w.length := Nat.dvd_of_mod_eq_zero hdvd
    constructor
    · intro _; exact hdvd'
    · intro _
      refine ⟨prefCfg w w.length .accept ⟨w.length + 2, by omega⟩, ?_,
        (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr ⟨rfl, rfl⟩⟩
      apply Relation.ReflTransGen.single
      rw [OneLimitedAutomaton.step_rend_iff _ (by simp)]
      exact ⟨.unmarked false, .right, by simp [damAutomatonJ, damStepFun, hdvd], rfl, rfl, rfl⟩
  · have hndvd : ¬ n ∣ w.length := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
    constructor
    · intro hacc
      exfalso
      refine not_accept_of_stuck (by simp) (fun c' hstep => ?_) hacc
      rw [OneLimitedAutomaton.step_rend_iff _ (by simp)] at hstep
      rcases hstep with ⟨_, _, htr, -⟩
      simp [damAutomatonJ, damStepFun, hdvd] at htr
    · intro h; exact False.elim (hndvd h)

/-- Single-cell comparison inside block `j ≥ 1` at offset `r < n`, starting from
`prefCfg w (j * n + r) (.scanNext ⟨r, hr⟩) ⟨j * n + r + 1, _⟩`. -/
private lemma run_compare_cell {n : ℕ} (hn : 0 < n) (w : List Bool) {j r : ℕ}
    (hj1 : 1 ≤ j) (hr : r < n) (hjr : j * n + r < w.length) :
    (w[r]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) = w[j * n + r] ∧
        r + 1 = n →
      DAMRun hn w
        (prefCfg w (j * n + r) (.scanNext ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩)
        (prefCfg w (j * n + r + 1) (.verifyLen ⟨0, hn⟩)
          ⟨n + 1, by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega⟩)) ∧
    (∀ (h : w[r]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) = w[j * n + r] ∧
        r + 1 < n),
      DAMRun hn w
        (prefCfg w (j * n + r) (.scanNext ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩)
        (prefCfg w (j * n + r + 1) (.scanNext ⟨r + 1, h.2⟩) ⟨j * n + r + 2, by omega⟩)) ∧
    (w[r]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) ≠ w[j * n + r] ∧
        r + 1 = n →
      DAMRun hn w
        (prefCfg w (j * n + r) (.scanNext ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩)
        (prefCfg w (j * n + r + 1) (.scanNext ⟨0, hn⟩) ⟨j * n + r + 2, by omega⟩)) ∧
    (∀ (h : w[r]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) ≠ w[j * n + r] ∧
        r + 1 < n),
      DAMRun hn w
        (prefCfg w (j * n + r) (.scanNext ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩)
        (prefCfg w (j * n + r + 1) (.skipScan ⟨r + 1, h.2⟩) ⟨j * n + r + 2, by omega⟩)) := by
  set M := j * n + r
  have hnM : n ≤ M + 1 := by
    have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega
  set a := w[M]
  set b := w[r]'(by omega)
  let isLast := decide (r + 1 = n)
  have h1 : (damAutomatonJ n hn).Step w
      (prefCfg w M (.scanNext ⟨r, hr⟩) ⟨M + 1, by omega⟩)
      (prefCfg w (M + 1) (.goLeft a ⟨r, hr⟩) ⟨M, by omega⟩) := by
    simpa [a] using step_pref_unmarked hn w hjr (.scanNext ⟨r, hr⟩) (.goLeft a ⟨r, hr⟩) .left rfl
  have h2 : DAMRun hn w
      (prefCfg w (M + 1) (.goLeft a ⟨r, hr⟩) ⟨M, by omega⟩)
      (prefCfg w (M + 1) (.goLeft a ⟨r, hr⟩) ⟨0, by omega⟩) :=
    run_left_sweep hn w (by omega) (.goLeft a ⟨r, hr⟩) (fun _ => rfl) M (by omega)
  have h3 : (damAutomatonJ n hn).Step w
      (prefCfg w (M + 1) (.goLeft a ⟨r, hr⟩) ⟨0, by omega⟩)
      (prefCfg w (M + 1) (.checkFirst a isLast ⟨r, hr⟩) ⟨1, by omega⟩) := by
    rw [OneLimitedAutomaton.step_lend_iff _ (by simp)]
    exact ⟨.unmarked false, by simp [damAutomatonJ, damStepFun, isLast], rfl, rfl, rfl⟩
  have hrM : 1 + r ≤ M + 1 := by omega
  have h4 : DAMRun hn w
      (prefCfg w (M + 1) (.checkFirst a isLast ⟨r, hr⟩) ⟨1, by omega⟩)
      (prefCfg w (M + 1) (.checkFirst a isLast ⟨0, hn⟩) ⟨r + 1, by omega⟩) := by
    simpa [Nat.add_comm] using
      run_checkFirst hn w (by omega : M + 1 ≤ w.length) a isLast r hr 1 le_rfl hrM
  have hto_cmp : DAMRun hn w
      (prefCfg w M (.scanNext ⟨r, hr⟩) ⟨M + 1, by omega⟩)
      (prefCfg w (M + 1) (.checkFirst a isLast ⟨0, hn⟩) ⟨r + 1, by omega⟩) :=
    DAMRun.head (by simp; omega) h1 (damRun_trans h2 (DAMRun.head (by simp) h3 h4))
  have hmodM1 : (M + 1) % n = (r + 1) % n := by
    have hM1 : M + 1 = j * n + (r + 1) := by omega
    rw [hM1, Nat.mul_add_mod']
  have hb_eq : w[r + 1 - 1]'(by omega) = b := by simp [b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hba, hlast⟩
    have hisL : isLast = true := decide_eq_true hlast
    have hstep := step_pref_marked hn w (p := r + 1) (by omega) (by omega)
      (by omega : M + 1 ≤ w.length)
      (.checkFirst a isLast ⟨0, hn⟩) (.verifyLen ⟨0, hn⟩) .right
      (by unfold damStepFun; dsimp only; rw [hb_eq]; simp [hba, hisL])
    have hrn : r + 1 + 1 = n + 1 := by omega
    exact damRun_trans hto_cmp (DAMRun.head (by simp; omega) (by simpa [hrn] using hstep)
      (DAMRun.refl _))
  · rintro ⟨hba, hlt⟩
    have hisL : isLast = false := decide_eq_false (by omega)
    have hstep := step_pref_marked hn w (p := r + 1) (by omega) (by omega)
      (by omega : M + 1 ≤ w.length)
      (.checkFirst a isLast ⟨0, hn⟩) .matchGoLeft .left
      (by unfold damStepFun; dsimp only; rw [hb_eq]; simp [hba, hisL])
    have hback := run_left_sweep hn w (by omega : M + 1 ≤ w.length) .matchGoLeft
      (fun _ => rfl) r (by omega)
    have hlb : (damAutomatonJ n hn).Step w
        (prefCfg w (M + 1) .matchGoLeft ⟨0, by omega⟩)
        (prefCfg w (M + 1) (.scanNext ⟨0, hn⟩) ⟨1, by omega⟩) := by
      rw [OneLimitedAutomaton.step_lend_iff _ (by simp)]
      exact ⟨.unmarked false, by simp [damAutomatonJ, damStepFun], rfl, rfl, rfl⟩
    have hfwd := run_scanNext hn w (by omega : M + 1 ≤ w.length) 1 le_rfl (by omega)
    have hfin : (⟨(M + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨r + 1, hlt⟩ := by
      apply Fin.ext; dsimp only; rw [hmodM1, Nat.mod_eq_of_lt hlt]
    have hfwd' : DAMRun hn w
        (prefCfg w (M + 1) (.scanNext ⟨0, hn⟩) ⟨1, by omega⟩)
        (prefCfg w (M + 1) (.scanNext ⟨r + 1, hlt⟩) ⟨M + 2, by omega⟩) := by
      simpa [hfin] using hfwd
    exact damRun_trans hto_cmp (DAMRun.head (by simp; omega) (by simpa using hstep)
      (damRun_trans hback (DAMRun.head (by simp) hlb hfwd')))
  · rintro ⟨hba, hlast⟩
    have hisL : isLast = true := decide_eq_true hlast
    have hstep := step_pref_marked hn w (p := r + 1) (by omega) (by omega)
      (by omega : M + 1 ≤ w.length)
      (.checkFirst a isLast ⟨0, hn⟩) .matchGoLeft .left
      (by unfold damStepFun; dsimp only; rw [hb_eq]; simp [hba, hisL])
    have hback := run_left_sweep hn w (by omega : M + 1 ≤ w.length) .matchGoLeft
      (fun _ => rfl) r (by omega)
    have hlb : (damAutomatonJ n hn).Step w
        (prefCfg w (M + 1) .matchGoLeft ⟨0, by omega⟩)
        (prefCfg w (M + 1) (.scanNext ⟨0, hn⟩) ⟨1, by omega⟩) := by
      rw [OneLimitedAutomaton.step_lend_iff _ (by simp)]
      exact ⟨.unmarked false, by simp [damAutomatonJ, damStepFun], rfl, rfl, rfl⟩
    have hfwd := run_scanNext hn w (by omega : M + 1 ≤ w.length) 1 le_rfl (by omega)
    have hfin : (⟨(M + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
      apply Fin.ext; dsimp only; rw [hmodM1, hlast, Nat.mod_self]
    have hfwd' : DAMRun hn w
        (prefCfg w (M + 1) (.scanNext ⟨0, hn⟩) ⟨1, by omega⟩)
        (prefCfg w (M + 1) (.scanNext ⟨0, hn⟩) ⟨M + 2, by omega⟩) := by
      simpa [hfin] using hfwd
    exact damRun_trans hto_cmp (DAMRun.head (by simp; omega) (by simpa using hstep)
      (damRun_trans hback (DAMRun.head (by simp) hlb hfwd')))
  · rintro ⟨hba, hlt⟩
    have hisL : isLast = false := decide_eq_false (by omega)
    have hstep := step_pref_marked hn w (p := r + 1) (by omega) (by omega)
      (by omega : M + 1 ≤ w.length)
      (.checkFirst a isLast ⟨0, hn⟩) .skipGoLeft .left
      (by unfold damStepFun; dsimp only; rw [hb_eq]; simp [hba, hisL])
    have hback := run_left_sweep hn w (by omega : M + 1 ≤ w.length) .skipGoLeft
      (fun _ => rfl) r (by omega)
    have hlb : (damAutomatonJ n hn).Step w
        (prefCfg w (M + 1) .skipGoLeft ⟨0, by omega⟩)
        (prefCfg w (M + 1) (.skipScan ⟨0, hn⟩) ⟨1, by omega⟩) := by
      rw [OneLimitedAutomaton.step_lend_iff _ (by simp)]
      exact ⟨.unmarked false, by simp [damAutomatonJ, damStepFun], rfl, rfl, rfl⟩
    have hfwd := run_skipScan_marked hn w (by omega : M + 1 ≤ w.length) 1 le_rfl (by omega)
    have hfin : (⟨(M + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨r + 1, hlt⟩ := by
      apply Fin.ext; dsimp only; rw [hmodM1, Nat.mod_eq_of_lt hlt]
    have hfwd' : DAMRun hn w
        (prefCfg w (M + 1) (.skipScan ⟨0, hn⟩) ⟨1, by omega⟩)
        (prefCfg w (M + 1) (.skipScan ⟨r + 1, hlt⟩) ⟨M + 2, by omega⟩) := by
      simpa [hfin] using hfwd
    exact damRun_trans hto_cmp (DAMRun.head (by simp; omega) (by simpa using hstep)
      (damRun_trans hback (DAMRun.head (by simp) hlb hfwd')))

/-- Block-level macro-step: scanning block `j ≥ 1` from `prefCfg w (j * n) (scanNext 0) (j * n + 1)`
either accepts iff `n ∣ |w|` (when block `j` matches block `0`), advances cleanly to block `j + 1`
(when block `j` exists and mismatches block `0`), or halts rejecting (when `|w| < (j + 1) * n`). -/
private lemma run_block_accept_iff {n : ℕ} (hn : 0 < n) (w : List Bool) (j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j * n ≤ w.length) :
    (∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w)
        (prefCfg w (j * n) (.scanNext ⟨0, hn⟩) ⟨j * n + 1, by omega⟩) c_acc ∧
      (damAutomatonJ n hn).IsAcceptingCfg c_acc) ↔
    (n ∣ w.length ∧
      ∃ j' ≥ j, ∃ hj' : (j' + 1) * n ≤ w.length,
        ∀ r : ℕ, (hr : r < n) →
          w[r]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) =
          w[j' * n + r]'(by rw [Nat.succ_mul] at hj'; omega)) := by
  suffices hstrong : ∀ (m j : ℕ) (hj1 : 1 ≤ j) (hjn : j * n ≤ w.length),
      w.length - j * n ≤ m →
      ((∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w)
          (prefCfg w (j * n) (.scanNext ⟨0, hn⟩) ⟨j * n + 1, by omega⟩) c_acc ∧
        (damAutomatonJ n hn).IsAcceptingCfg c_acc) ↔
      (n ∣ w.length ∧
        ∃ j' ≥ j, ∃ hj' : (j' + 1) * n ≤ w.length,
          ∀ r : ℕ, (hr : r < n) →
            w[r]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) =
            w[j' * n + r]'(by rw [Nat.succ_mul] at hj'; omega))) from
    hstrong (w.length - j * n) j hj1 hjn le_rfl
  intro m
  induction m with
  | zero =>
    intro j hj1 hjn hrem
    have heq : j * n = w.length := by omega
    constructor
    · intro hacc
      exfalso
      refine not_accept_of_stuck (by simp; omega) (fun c' hstep => ?_) hacc
      rw [OneLimitedAutomaton.step_rend_iff _ (by simp; omega)] at hstep
      rcases hstep with ⟨_, _, htr, -⟩
      simp [damAutomatonJ, damStepFun] at htr
    · rintro ⟨_, j', hj', hle, _⟩
      have h1 : (j + 1) * n ≤ (j' + 1) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1; omega
  | succ rem ih =>
    intro j hj1 hjn hrem
    -- Compare cells `r = 0, 1, ..., n - 1` of block `j` with block `0`.
    have hcell_loop : ∀ r (hr : r < n) (hjr : j * n + r ≤ w.length),
        (∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w)
            (prefCfg w (j * n + r) (.scanNext ⟨r, hr⟩) ⟨j * n + r + 1, by omega⟩) c_acc ∧
          (damAutomatonJ n hn).IsAcceptingCfg c_acc) ↔
        ((∀ t : ℕ, (ht : t < n) → r ≤ t →
            ∃ hjt : j * n + t < w.length,
              w[t]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) = w[j * n + t]) ∧
          n ∣ w.length) ∨
        ((∃ t : ℕ, ∃ (ht : t < n), r ≤ t ∧
            ∃ hjt : j * n + t < w.length,
              w[t]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) ≠ w[j * n + t]) ∧
          (∃ hlen : (j + 1) * n ≤ w.length,
            ∃ c_acc, Relation.ReflTransGen ((damAutomatonJ n hn).Step w)
              (prefCfg w ((j + 1) * n) (.scanNext ⟨0, hn⟩) ⟨(j + 1) * n + 1, by omega⟩) c_acc ∧
              (damAutomatonJ n hn).IsAcceptingCfg c_acc)) := by
      intro r hr hjr
      induction hcr : n - r generalizing r with
      | zero => omega
      | succ cr ihc =>
        by_cases hlt : j * n + r < w.length
        · have hcmp := run_compare_cell hn w hj1 hr hlt
          have hr_lt_w : r < w.length := by
            have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega
          by_cases hba : w[r] = w[j * n + r]
          · by_cases hlast : r + 1 = n
            · rw [damRun_accept_iff (hcmp.1 ⟨hba, hlast⟩)]
              have hnM : n ≤ j * n + r + 1 := by
                have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega
              rw [run_verifyLen_accept_iff hn w hnM (by omega)]
              constructor
              · intro hdvd
                refine Or.inl ⟨fun t ht hrt => ?_, hdvd⟩
                have htr : t = r := by omega
                subst htr; exact ⟨hlt, hba⟩
              · rintro (⟨_, hdvd⟩ | ⟨⟨t, ht, hrt, _, hne⟩, _⟩)
                · exact hdvd
                · have htr : t = r := by omega
                  subst htr; exact False.elim (hne hba)
            · have hr1 : r + 1 < n := by omega
              have hrun := hcmp.2.1 ⟨hba, hr1⟩
              have ha : j * n + r + 1 = j * n + (r + 1) := by omega
              rw [damRun_accept_iff hrun]
              have hstep_ih := ihc (r + 1) hr1 (by omega) (by omega)
              have hcfg_eq : prefCfg w (j * n + r + 1) (.scanNext ⟨r + 1, hr1⟩)
                  ⟨j * n + r + 2, by omega⟩ =
                prefCfg w (j * n + (r + 1)) (.scanNext ⟨r + 1, hr1⟩)
                  ⟨j * n + (r + 1) + 1, by omega⟩ := by
                ext <;> simp [prefCfg, ha]
              rw [hcfg_eq, hstep_ih]
              constructor
              · rintro (⟨hall, hdvd⟩ | ⟨⟨t, ht, hrt, hjt, hne⟩, hrest⟩)
                · refine Or.inl ⟨fun t ht hrt => ?_, hdvd⟩
                  by_cases htr : t = r
                  · subst htr; exact ⟨hlt, hba⟩
                  · exact hall t ht (by omega)
                · exact Or.inr ⟨⟨t, ht, by omega, hjt, hne⟩, hrest⟩
              · rintro (⟨hall, hdvd⟩ | ⟨⟨t, ht, hrt, hjt, hne⟩, hrest⟩)
                · exact Or.inl ⟨fun t ht hrt => hall t ht (by omega), hdvd⟩
                · have hne_r : t ≠ r := fun h => by subst h; exact hne hba
                  exact Or.inr ⟨⟨t, ht, by omega, hjt, hne⟩, hrest⟩
          · -- Mismatch at offset `r`!
            by_cases hlast : r + 1 = n
            · have hrun := hcmp.2.2.1 ⟨hba, hlast⟩
              have hEq : j * n + r + 1 = (j + 1) * n := by rw [Nat.succ_mul]; omega
              have hcfg_eq : prefCfg w (j * n + r + 1) (.scanNext ⟨0, hn⟩)
                  ⟨j * n + r + 2, by omega⟩ =
                prefCfg w ((j + 1) * n) (.scanNext ⟨0, hn⟩) ⟨(j + 1) * n + 1, by omega⟩ := by
                ext <;> simp [prefCfg, hEq]
              rw [damRun_accept_iff hrun, hcfg_eq]
              constructor
              · intro hacc
                exact Or.inr ⟨⟨r, hr, le_rfl, hlt, hba⟩, by omega, hacc⟩
              · rintro (⟨hall, _⟩ | ⟨_, _, hacc⟩)
                · exact False.elim (hba (hall r hr le_rfl).2)
                · exact hacc
            · have hr1 : r + 1 < n := by omega
              have hrun := hcmp.2.2.2 ⟨hba, hr1⟩
              have ha : j * n + r + 1 = j * n + (r + 1) := by omega
              have hcfg_eq : prefCfg w (j * n + r + 1) (.skipScan ⟨r + 1, hr1⟩)
                  ⟨j * n + r + 2, by omega⟩ =
                prefCfg w (j * n + (r + 1)) (.skipScan ⟨r + 1, hr1⟩)
                  ⟨j * n + (r + 1) + 1, by omega⟩ := by
                ext <;> simp [prefCfg, ha]
              rw [damRun_accept_iff hrun, hcfg_eq]
              have hsk := run_skipScan_tail hn w j (r + 1) hr1 (by omega)
              by_cases hlen : (j + 1) * n ≤ w.length
              · rw [damRun_accept_iff (hsk.1 hlen)]
                constructor
                · intro hacc; exact Or.inr ⟨⟨r, hr, le_rfl, hlt, hba⟩, hlen, hacc⟩
                · rintro (⟨hall, _⟩ | ⟨_, _, hacc⟩)
                  · exact False.elim (hba (hall r hr le_rfl).2)
                  · exact hacc
              · rcases hsk.2 (by omega) with ⟨c_st, hp_st, hrun_st, hstuck⟩
                rw [damRun_accept_iff hrun_st]
                constructor
                · intro hacc; exact False.elim (not_accept_of_stuck hp_st hstuck hacc)
                · rintro (⟨hall, _⟩ | ⟨_, hlen', _⟩)
                  · exact False.elim (hba (hall r hr le_rfl).2)
                  · exact False.elim (hlen hlen')
        · -- Ran out of tape at offset `r` (`j * n + r = w.length`): stuck at `.rend`!
          have heq : j * n + r = w.length := by omega
          constructor
          · intro hacc
            exfalso
            refine not_accept_of_stuck (by simp; omega) (fun c' hstep => ?_) hacc
            rw [OneLimitedAutomaton.step_rend_iff _ (by simp; omega)] at hstep
            rcases hstep with ⟨_, _, htr, -⟩
            simp [damAutomatonJ, damStepFun] at htr
          · rintro (⟨hall, _⟩ | ⟨_, hlen', _⟩)
            · rcases hall r hr le_rfl with ⟨hbad, _⟩; omega
            · rw [Nat.succ_mul] at hlen'; omega
    have h0 := hcell_loop 0 hn (by simpa using hjn)
    simp only [Nat.add_zero] at h0
    rw [h0]
    constructor
    · rintro (⟨hall, hdvd⟩ | ⟨_, hlen', hacc'⟩)
      · have hlen_j : (j + 1) * n ≤ w.length := by
          rcases hall (n - 1) (by omega) (Nat.zero_le _) with ⟨hlt, _⟩
          rw [Nat.succ_mul]; omega
        exact ⟨hdvd, j, le_rfl, hlen_j, fun r hr => (hall r hr (Nat.zero_le _)).2⟩
      · have hrec := (ih (j + 1) (by omega) hlen' (by rw [Nat.succ_mul]; omega)).mp hacc'
        rcases hrec with ⟨hdvd, j', hj', hlen_j', hm⟩
        exact ⟨hdvd, j', by omega, hlen_j', hm⟩
    · rintro ⟨hdvd, j', hj', hlen_j', hm⟩
      have hlen_j : (j + 1) * n ≤ w.length := by
        have h1 : (j + 1) * n ≤ (j' + 1) * n := Nat.mul_le_mul_right n (by omega)
        omega
      by_cases hmatch_j : ∀ t : ℕ, (ht : t < n) →
          w[t]'(by have : 1 * n ≤ j * n := Nat.mul_le_mul_right n hj1; omega) =
          w[j * n + t]'(by rw [Nat.succ_mul] at hlen_j; omega)
      · refine Or.inl ⟨fun t ht _ => ⟨by rw [Nat.succ_mul] at hlen_j; omega, hmatch_j t ht⟩, hdvd⟩
      · push Not at hmatch_j
        rcases hmatch_j with ⟨t, ht, hne⟩
        have hj'_gt : j + 1 ≤ j' := by
          by_contra hle
          have heq : j' = j := by omega
          subst heq; exact hne (hm t ht)
        refine Or.inr ⟨⟨t, ht, Nat.zero_le _, by rw [Nat.succ_mul] at hlen_j; omega, hne⟩,
          hlen_j, ?_⟩
        exact (ih (j + 1) (by omega) hlen_j (by rw [Nat.succ_mul]; omega)).mpr
          ⟨hdvd, j', hj'_gt, hlen_j', hm⟩

/-- Language equivalence `(damAutomatonJ n hn).language = langJ n` for all `n > 0`. -/
theorem damAutomatonJ_language (n : ℕ) (hn : 0 < n) :
    (damAutomatonJ n hn).language = langJ n := by
  ext w
  rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff, mem_langJ_iff_blocks]
  simp only [OneLimitedAutomaton.reachable_iff]
  rw [← prefCfg_zero_eq_init hn w]
  have hmf := run_markFirst hn w
  by_cases hnw : n ≤ w.length
  · rw [damRun_accept_iff (hmf.1 hnw)]
    have hblk := run_block_accept_iff hn w 1 le_rfl (by simpa using hnw)
    simp only [Nat.one_mul] at hblk
    rw [hblk]
    constructor
    · rintro ⟨⟨B, hB_eq⟩, j, hj1, hlen_j, hm⟩
      have hlen : w.length = B * n := by rw [hB_eq, mul_comm]
      have hB2 : 2 ≤ B := by
        have h2 : 2 * n ≤ B * n := by
          have : 2 * n ≤ (j + 1) * n := Nat.mul_le_mul_right n (by omega)
          omega
        exact Nat.le_of_mul_le_mul_right h2 hn
      have hjB : j < B := by
        have : (j + 1) * n ≤ B * n := by omega
        have := Nat.le_of_mul_le_mul_right this hn
        omega
      exact ⟨B, j, hB2, hlen, hj1, hjB, hm⟩
    · rintro ⟨B, j, hB2, hlen, hj1, hjB, hm⟩
      refine ⟨⟨B, by rw [hlen, mul_comm]⟩, j, hj1, ?_, hm⟩
      rw [hlen]; exact Nat.mul_le_mul_right n (by omega)
  · rcases hmf.2 (by omega) with ⟨c_st, hp_st, hrun_st, hstuck⟩
    rw [damRun_accept_iff hrun_st]
    constructor
    · intro hacc; exact False.elim (not_accept_of_stuck hp_st hstuck hacc)
    · rintro ⟨B, _, hB2, hlen, _⟩
      have : 1 * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
      omega

end AutomatonJ

/-! ### Theorem 7 (`th:DAM->2DFA`) and `K_n` `AM-1-LA` Lower Bound -/

section Headline

/-- **Theorem 7 (`th:DAM->2DFA`, `main.tex:1081-1120`)**: For every `n > 0`, the witness language
`J_n` is accepted by a deterministic always-marking `1-LA` with `10 * n + 3` (`O(n)`) states,
while no `2NFA` with fewer than `2^((n - 1) / 2)` states can accept `J_n`. -/
theorem langJ_damLA_vs_twoWayNFA (n : ℕ) (hn : 0 < n) :
    (∃ (Q : Type) (_ : Fintype Q) (M : OneLimitedAutomaton Q Bool (MarkedSym Bool)),
      M.IsDeterministic ∧ M.IsAlwaysMarking ∧ M.language = langJ n ∧
      Fintype.card Q = 10 * n + 3) ∧
    (∀ {Q : Type*} [Fintype Q] (M : TwoWayNFA Q Bool),
      M.language = langJ n →
      (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (Fintype.card Q : ℝ)) := by
  refine ⟨⟨DAMStateJ n, inferInstance, damAutomatonJ n hn,
    damAutomatonJ_isDeterministic n hn, damAutomatonJ_isAlwaysMarking n hn,
    damAutomatonJ_language n hn, card_damStateJ n⟩, ?_⟩
  intro Q _ M hlang
  exact (langJ_twoWayNFA_lower_bound hn M hlang).2.2

/-- **Conclusion remark (`main.tex:1213-1216`)**: Every `k`-state `AM-1-LA` accepting `K_n`
(`n > 0`) requires an exponential number of states (`2^n ≤ k + k^2`), whereas by Theorem 3
`K_n` is accepted by a `(10 * n + 1)`-state `OM-1-LA`. -/
theorem langK_amLA_lower_bound {Q : Type*} [Fintype Q] {n : ℕ} (hn : 0 < n)
    (M : OneLimitedAutomaton Q Bool (MarkedSym Bool))
    (ham : M.IsAlwaysMarking) (hlang : M.language = langK n) :
    2 ^ n ≤ Fintype.card Q + Fintype.card Q ^ 2 := by
  rcases (am_to_nfa_and_complete_dfa_bound M ham).2 with ⟨S, _, D, hDlang, hDcard⟩
  rw [hlang] at hDlang
  have hlb : 2 ^ (2 ^ n) ≤ Fintype.card S := langK_dfa_lower_bound hn D hDlang
  have hpow_pos : 1 ≤ 2 ^ Fintype.card Q ^ 2 := Nat.one_le_two_pow
  have hub : (2 ^ Fintype.card Q - 1) * 2 ^ Fintype.card Q ^ 2 + 1 ≤
      2 ^ (Fintype.card Q + Fintype.card Q ^ 2) := by
    have h1 : 1 ≤ 2 ^ Fintype.card Q := Nat.one_le_two_pow
    have hmul : (2 ^ Fintype.card Q - 1) * 2 ^ Fintype.card Q ^ 2 + 2 ^ Fintype.card Q ^ 2 =
        2 ^ Fintype.card Q * 2 ^ Fintype.card Q ^ 2 := by
      have : 2 ^ Fintype.card Q - 1 + 1 = 2 ^ Fintype.card Q := Nat.sub_add_cancel h1
      calc (2 ^ Fintype.card Q - 1) * 2 ^ Fintype.card Q ^ 2 + 2 ^ Fintype.card Q ^ 2
          = (2 ^ Fintype.card Q - 1 + 1) * 2 ^ Fintype.card Q ^ 2 := by ring
        _ = 2 ^ Fintype.card Q * 2 ^ Fintype.card Q ^ 2 := by rw [this]
    rw [pow_add]
    omega
  have hpow : 2 ^ (2 ^ n) ≤ 2 ^ (Fintype.card Q + Fintype.card Q ^ 2) :=
    le_trans hlb (le_trans hDcard.le hub)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

end Headline

end Papers.arxiv_2309_02763
