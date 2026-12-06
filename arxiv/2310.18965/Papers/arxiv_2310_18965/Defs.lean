module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Nonuniform Polynomial-Size Counting Automata

This module defines the machine models, partial counting/gap function classes, and nonuniform
polynomial state/stack-state complexity classes from Tomoyuki Yamakami,
*Power of Counting by Nonuniform Families of Polynomial-Size Finite Automata*
(`arXiv:2310.18965v1`, Sections 2–3).

## Main definitions

* `Endmarked`: input alphabet augmented with left (`▷`) and right (`◁`) endmarkers.
* `OneNFA`: one-way nondeterministic finite automata without `λ`-moves, together with accepting
  and rejecting path counts (`acceptCount`, `rejectCount`), `gap`, `IsOneDFA`, `Solves`, and
  `InBranchingNormalForm`.
* `OneDFT`: one-way deterministic finite transducers with write-once output tape, binary integer
  encoding `binNat` / `trans`, and output-state complexity `outputSize`.
* `OnePFA`: one-way probabilistic finite automata with rational stochastic matrices, `pAcc`, `pRej`.
* `OneNPDA`: one-way nondeterministic (and deterministic, `IsDeterministic`, and 1-turn,
  `IsOneTurn`) pushdown automata with `λ`-moves and stack-state complexity `ssc`.
* `PromiseFamily` (over `Cslib.Complexity.PromiseProblem`), `PartialIntFamily`, functional
  operations (`addFamily`, `mulFamily`, `subFamily`, `properSubFamily`, `properDecFamily`,
  `intDivFamily`, `intDivTwoFamily`, `minFamily`, `maxFamily`, `homMapFamily`,
  `invPrefFreeHomMapFamily`).
* Function classes `OneFNat`, `OneFInt`, `OneSharp`, `OneGap`, `OneGapNonneg`, and promise
  complexity classes `Class1D`, `Class1N`, `Class1U`, `Class1Parity`, `Class1CEqual`, `Class1SP`,
  `Class1P`, `Class1DPD`, `Class1NPD`, `Class1t1DPD`.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Endmarked strings and integer binary encodings -/

/-- Input alphabet `Σ` augmented with left (`▷`) and right (`◁`) endmarkers. -/
inductive Endmarked (Sym : Type*) where
  /-- Left endmarker `▷`. -/
  | left
  /-- Ordinary input symbol from `Σ`. -/
  | sym (a : Sym)
  /-- Right endmarker `◁`. -/
  | right
  deriving DecidableEq, Repr

instance instFintypeEndmarked {Sym : Type*} [Fintype Sym] : Fintype (Endmarked Sym) :=
  Fintype.ofEquiv (Option (Option Sym))
    { toFun := fun
        | none => .left
        | some none => .right
        | some (some a) => .sym a
      invFun := fun
        | .left => none
        | .right => some none
        | .sym a => some (some a)
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Endmarked tape word `▷ x ◁` corresponding to an input string `x : List Σ`. -/
def endmarked {Sym : Type*} (x : List Sym) : List (Endmarked Sym) :=
  Endmarked.left :: (x.map Endmarked.sym ++ [Endmarked.right])

@[simp]
lemma length_endmarked {Sym : Type*} (x : List Sym) : (endmarked x).length = x.length + 2 := by
  simp [endmarked]

lemma endmarked_eq_cons {Sym : Type*} (x : List Sym) :
    endmarked x = Endmarked.left :: (x.map Endmarked.sym ++ [Endmarked.right]) := by rfl

@[simp]
lemma endmarked_ne_nil {Sym : Type*} (x : List Sym) : endmarked x ≠ [] := by
  simp [endmarked]

@[simp]
lemma endmarked_getLast {Sym : Type*} (x : List Sym) :
    (endmarked x).getLast (endmarked_ne_nil x) = Endmarked.right := by
  simp [endmarked]

lemma endmarked_dropLast {Sym : Type*} (x : List Sym) :
    (endmarked x).dropLast = Endmarked.left :: x.map Endmarked.sym := by
  simp only [endmarked]
  rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_append_of_ne_nil (by simp)]
  simp

lemma endmarked_dropLast_ne_right {Sym : Type*} (x : List Sym) {a : Endmarked Sym}
    (ha : a ∈ (endmarked x).dropLast) : a ≠ Endmarked.right := by
  rw [endmarked_dropLast] at ha
  rcases List.mem_cons.mp ha with rfl | hx
  · intro h; cases h
  · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; intro h; cases h

lemma endmarked_append {Sym : Type*} (u v : List Sym) :
    endmarked (u ++ v) =
      (Endmarked.left :: u.map Endmarked.sym) ++ (v.map Endmarked.sym ++ [Endmarked.right]) := by
  simp [endmarked, List.map_append, List.append_assoc]

/-- Binary representation `bin(k)` of a natural number `k` (MSB first), with `bin(0) = []`
and `bin(k)` starting with `true` for `k > 0` (Section 2.1). -/
def binNat : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if (n + 1) / 2 = 0 then
      [true]
    else
      binNat ((n + 1) / 2) ++ [((n + 1) % 2 == 1)]
termination_by n => n

@[simp]
lemma binNat_zero : binNat 0 = [] := by simp [binNat]

@[simp]
lemma binNat_one : binNat 1 = [true] := by simp [binNat]

lemma binNat_two_pow (m : ℕ) : binNat (2 ^ m) = true :: List.replicate m false := by
  induction m with
  | zero => simp
  | succ m ihm =>
    have h2 : 2 ^ (m + 1) = (2 ^ m * 2 - 1) + 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    have hmod : 2 ^ (m + 1) % 2 = 0 := by
      rw [pow_succ, Nat.mul_mod_left]
    conv_lhs => rw [h2]
    unfold binNat
    rw [← h2, hdiv, ihm, hmod]
    simp [List.replicate_succ']

/-- Value of a big-endian binary bitstring `w : List Bool`. -/
def bitsVal : List Bool → ℕ :=
  List.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

@[simp]
lemma bitsVal_nil : bitsVal [] = 0 := by rfl

@[simp]
lemma bitsVal_singleton (b : Bool) : bitsVal [b] = if b then 1 else 0 := by
  simp [bitsVal]

lemma bitsVal_append (u v : List Bool) :
    bitsVal (u ++ v) = bitsVal u * 2 ^ v.length + bitsVal v := by
  have hfold : ∀ (w : List Bool) (c : ℕ),
      List.foldl (fun acc d ↦ 2 * acc + if d then 1 else 0) c w =
        c * 2 ^ w.length + bitsVal w := by
    intro w
    induction w with
    | nil => intro c; simp [bitsVal]
    | cons d ws ihw =>
      intro c
      simp only [bitsVal, List.foldl_cons, List.length_cons, mul_zero, zero_add] at ihw ⊢
      rw [ihw, ihw (if d then 1 else 0)]
      ring
  cases v with
  | nil => simp [bitsVal]
  | cons b vs =>
    simp only [bitsVal, List.foldl_append, List.foldl_cons, List.length_cons, mul_zero, zero_add]
      at hfold ⊢
    rw [hfold, hfold vs (if b then 1 else 0)]
    ring

lemma bitsVal_cons (b : Bool) (w : List Bool) :
    bitsVal (b :: w) = (if b then 1 else 0) * 2 ^ w.length + bitsVal w := by
  simpa [List.singleton_append] using bitsVal_append [b] w

lemma bitsVal_lt_two_pow (w : List Bool) : bitsVal w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    rw [bitsVal_cons, List.length_cons, pow_succ']
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add] <;> omega

lemma bitsVal_injective_of_length_eq {u v : List Bool} (hlen : u.length = v.length)
    (hval : bitsVal u = bitsVal v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [bitsVal_cons, bitsVal_cons, hlen] at hval
      have hu := bitsVal_lt_two_pow us
      have hv := bitsVal_lt_two_pow vs
      rw [hlen] at hu
      have hab : a = b := by
        cases a <;> cases b <;>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add] at hval ⊢ <;>
          omega
      subst hab
      have htail : bitsVal us = bitsVal vs := by omega
      rw [ih hlen htail]

@[simp]
lemma bitsVal_binNat (n : ℕ) : bitsVal (binNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      unfold binNat
      split_ifs with h0
      · have hm : m = 0 := by omega
        subst hm; rfl
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        rw [bitsVal_append, ih _ hlt]
        simp only [List.length_singleton, pow_one, bitsVal, List.foldl_cons, List.foldl_nil]
        rcases (by omega : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1) with hmod | hmod <;>
          rw [hmod] <;> simp only [show ((0 : ℕ) == 1) = false from rfl,
            show ((1 : ℕ) == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
            mul_zero, zero_add, add_zero] <;> omega

/-- Signed integer binary encoding `trans(k)` (Section 2.1): `trans(0) = []`,
`trans(k) = true :: bin(k)` for `k > 0`, and `trans(-k) = false :: bin(k)` for `k > 0`. -/
def trans (k : ℤ) : List Bool :=
  if k = 0 then []
  else if 0 < k then true :: binNat k.natAbs
  else false :: binNat k.natAbs

@[simp]
lemma trans_zero : trans 0 = [] := by simp [trans]

lemma trans_pos {k : ℤ} (hk : 0 < k) : trans k = true :: binNat k.natAbs := by
  simp [trans, ne_of_gt hk, hk]

lemma trans_neg {k : ℤ} (hk : k < 0) : trans k = false :: binNat k.natAbs := by
  simp [trans, ne_of_lt hk, not_lt.mpr (le_of_lt hk)]

lemma trans_injective : Function.Injective trans := by
  intro a b hab
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · exfalso
    rw [ha, trans_zero] at hab
    by_cases hbp : 0 < b
    · rw [trans_pos hbp] at hab; cases hab
    · rw [trans_neg (lt_of_le_of_ne (not_lt.mp hbp) hb)] at hab; cases hab
  · exfalso
    rw [hb, trans_zero] at hab
    by_cases hap : 0 < a
    · rw [trans_pos hap] at hab; cases hab
    · rw [trans_neg (lt_of_le_of_ne (not_lt.mp hap) ha)] at hab; cases hab
  · by_cases hap : 0 < a <;> by_cases hbp : 0 < b
    · rw [trans_pos hap, trans_pos hbp] at hab
      have hbin := List.cons.inj hab |>.2
      have hval := congrArg bitsVal hbin
      simp only [bitsVal_binNat] at hval
      omega
    · rw [trans_pos hap, trans_neg (lt_of_le_of_ne (not_lt.mp hbp) hb)] at hab
      exact absurd (List.cons.inj hab).1 (by decide)
    · rw [trans_neg (lt_of_le_of_ne (not_lt.mp hap) ha), trans_pos hbp] at hab
      exact absurd (List.cons.inj hab).1 (by decide)
    · rw [trans_neg (lt_of_le_of_ne (not_lt.mp hap) ha),
          trans_neg (lt_of_le_of_ne (not_lt.mp hbp) hb)] at hab
      have hbin := List.cons.inj hab |>.2
      have hval := congrArg bitsVal hbin
      simp only [bitsVal_binNat] at hval
      omega

/-! ### 2. One-way nondeterministic and deterministic finite automata (1nfa / 1dfa) -/

/-- Polymorphic computation-path counter on any finite-state transition system `(acc, rej, delta)`,
counting paths starting from `q` on remaining word `w` that halt properly in `target`
(`acc` or `rej`). Once a state in `acc ∪ rej` is entered, the path halts immediately. -/
def nfaCountFrom {Q Sym : Type*} [DecidableEq Q] (acc rej : Finset Q)
    (delta : Q → Endmarked Sym → Finset Q) (target : Finset Q) :
    Q → List (Endmarked Sym) → ℕ
  | q, w =>
    if q ∈ acc ∨ q ∈ rej then
      if q ∈ target then 1 else 0
    else
      match w with
      | [] => 0
      | a :: ws => ∑ q' ∈ delta q a, nfaCountFrom acc rej delta target q' ws

lemma nfaCountFrom_of_mem_acc {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} {q : Q} (hq : q ∈ acc) (w : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta target q w = if q ∈ target then 1 else 0 := by
  unfold nfaCountFrom
  simp [hq]

lemma nfaCountFrom_of_mem_rej {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} {q : Q} (hq : q ∈ rej) (w : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta target q w = if q ∈ target then 1 else 0 := by
  unfold nfaCountFrom
  simp [hq]

lemma nfaCountFrom_nil_of_not_halt {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} {q : Q} (ha : q ∉ acc) (hr : q ∉ rej) :
    nfaCountFrom acc rej delta target q [] = 0 := by
  unfold nfaCountFrom
  simp [ha, hr]

lemma nfaCountFrom_cons_of_not_halt {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} {q : Q} (ha : q ∉ acc) (hr : q ∉ rej)
    (a : Endmarked Sym) (ws : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta target q (a :: ws) =
      ∑ q' ∈ delta q a, nfaCountFrom acc rej delta target q' ws := by
  rw [nfaCountFrom]
  simp [ha, hr]

lemma nfaCountFrom_of_mem_halt {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} {q : Q} (hq : q ∈ acc ∨ q ∈ rej)
    (w : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta target q w = if q ∈ target then 1 else 0 := by
  rw [nfaCountFrom.eq_def]
  simp [hq]

lemma nfaCountFrom_nil_eq {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} (q : Q) :
    nfaCountFrom acc rej delta target q [] =
      if q ∈ acc ∨ q ∈ rej then (if q ∈ target then 1 else 0) else 0 := by
  rw [nfaCountFrom]

lemma nfaCountFrom_cons_eq {Q Sym : Type*} [DecidableEq Q] {acc rej target : Finset Q}
    {delta : Q → Endmarked Sym → Finset Q} (q : Q) (a : Endmarked Sym) (ws : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta target q (a :: ws) =
      if q ∈ acc ∨ q ∈ rej then (if q ∈ target then 1 else 0)
      else ∑ q' ∈ delta q a, nfaCountFrom acc rej delta target q' ws := by
  rw [nfaCountFrom]

lemma nfaCountFrom_eq_zero_of_target_empty {Q Sym : Type*} [DecidableEq Q]
    (acc rej : Finset Q) (delta : Q → Endmarked Sym → Finset Q) (q : Q) (w : List (Endmarked Sym)) :
    nfaCountFrom acc rej delta ∅ q w = 0 := by
  induction w generalizing q with
  | nil => rw [nfaCountFrom]; simp
  | cons a ws ih =>
    rw [nfaCountFrom]
    by_cases h : q ∈ acc ∨ q ∈ rej
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact Finset.sum_eq_zero fun q' _ ↦ ih q'

lemma nfaCountFrom_equiv {Q₁ Q₂ Sym : Type*} [DecidableEq Q₁] [DecidableEq Q₂]
    (e : Q₁ ≃ Q₂) (acc rej target : Finset Q₁) (delta : Q₁ → Endmarked Sym → Finset Q₁)
    (q : Q₁) (w : List (Endmarked Sym)) :
    nfaCountFrom (acc.map e.toEmbedding) (rej.map e.toEmbedding)
      (fun q₂ a ↦ (delta (e.symm q₂) a).map e.toEmbedding)
      (target.map e.toEmbedding) (e q) w =
    nfaCountFrom acc rej delta target q w := by
  induction w generalizing q with
  | nil =>
    rw [nfaCountFrom, nfaCountFrom]
    by_cases h1 : q ∈ acc <;> by_cases h2 : q ∈ rej <;> by_cases h3 : q ∈ target <;>
      simp [h1, h2, h3]
  | cons a ws ih =>
    rw [nfaCountFrom, nfaCountFrom]
    by_cases h1 : q ∈ acc <;> by_cases h2 : q ∈ rej
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, h1, h2, or_self, ↓reduceIte,
        Finset.sum_map, Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun q' _ ↦ ih q'

/-- A one-way nondeterministic finite automaton (1nfa) over input alphabet `Σ` without
`λ`-moves (Section 2.2), using canonical state type `Fin numStates`. -/
structure OneNFA (Sym : Type*) where
  /-- Number of inner states `|Q|`. -/
  numStates : ℕ
  /-- Nonempty state space witness (`q₀ ∈ Q`). -/
  start : Fin numStates
  /-- Set of accepting halting states `Q_acc`. -/
  acc : Finset (Fin numStates)
  /-- Set of rejecting halting states `Q_rej`. -/
  rej : Finset (Fin numStates)
  /-- Accepting and rejecting states are disjoint (`Q_acc ∩ Q_rej = ∅`). -/
  disjoint_acc_rej : Disjoint acc rej
  /-- Transition function `δ : (Q \ Q_halt) × Σ̌ → P(Q)`. -/
  delta : Fin numStates → Endmarked Sym → Finset (Fin numStates)

namespace OneNFA

variable {Sym : Type*}

/-- State complexity `sc(M) = |Q|` of a 1nfa `M`. -/
def sc (M : OneNFA Sym) : ℕ := M.numStates

lemma sc_eq_numStates (M : OneNFA Sym) : M.sc = M.numStates := by rfl

/-- Construct a `OneNFA Σ` from any finite state type `Q` via `Fintype.equivFin Q`. -/
@[expose] noncomputable def ofFintype {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) : OneNFA Sym :=
  let e := Fintype.equivFin Q
  { numStates := Fintype.card Q
    start := e start
    acc := acc.map e.toEmbedding
    rej := rej.map e.toEmbedding
    disjoint_acc_rej := Finset.disjoint_map e.toEmbedding |>.mpr hdisj
    delta := fun q a ↦ (delta (e.symm q) a).map e.toEmbedding }

@[simp]
lemma sc_ofFintype {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) :
    (ofFintype start acc rej hdisj delta).sc = Fintype.card Q := by rfl

lemma start_ofFintype {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) :
    (ofFintype start acc rej hdisj delta).start = Fintype.equivFin Q start := by rfl

private lemma mem_map_equivFin_iff {Q : Type*} [Fintype Q]
    (s : Finset Q) (q : Fin (Fintype.card Q)) :
    q ∈ s.map (Fintype.equivFin Q).toEmbedding ↔ (Fintype.equivFin Q).symm q ∈ s := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨x, hx, hxq⟩ ↦ by rw [← hxq, Equiv.symm_apply_apply]; exact hx,
    fun hq ↦ ⟨_, hq, Equiv.apply_symm_apply _ _⟩⟩

lemma mem_acc_ofFintype_iff {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (q : Fin (Fintype.card Q)) :
    q ∈ (ofFintype start acc rej hdisj delta).acc ↔ (Fintype.equivFin Q).symm q ∈ acc :=
  mem_map_equivFin_iff acc q

lemma mem_rej_ofFintype_iff {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (q : Fin (Fintype.card Q)) :
    q ∈ (ofFintype start acc rej hdisj delta).rej ↔ (Fintype.equivFin Q).symm q ∈ rej :=
  mem_map_equivFin_iff rej q

lemma mem_delta_ofFintype_iff {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (q r : Fin (Fintype.card Q)) (a : Endmarked Sym) :
    r ∈ (ofFintype start acc rej hdisj delta).delta q a ↔
      (Fintype.equivFin Q).symm r ∈ delta ((Fintype.equivFin Q).symm q) a :=
  mem_map_equivFin_iff (delta ((Fintype.equivFin Q).symm q) a) r

lemma card_delta_ofFintype_eq {Q : Type*} [Fintype Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (c : ℕ)
    (h : ∀ s, s ∉ acc → s ∉ rej → ∀ a, (delta s a).card = c) :
    ∀ q, q ∉ (ofFintype start acc rej hdisj delta).acc →
      q ∉ (ofFintype start acc rej hdisj delta).rej →
      ∀ a, ((ofFintype start acc rej hdisj delta).delta q a).card = c := by
  intro q hqa hqr a
  have hqa' := (mem_acc_ofFintype_iff start acc rej hdisj delta q).not.mp hqa
  have hqr' := (mem_rej_ofFintype_iff start acc rej hdisj delta q).not.mp hqr
  simpa [ofFintype] using h ((Fintype.equivFin Q).symm q) hqa' hqr' a

/-- Total number of accepting computation paths `#M(x)` on input `x`. -/
def acceptCount (M : OneNFA Sym) (x : List Sym) : ℕ :=
  nfaCountFrom M.acc M.rej M.delta M.acc M.start (endmarked x)

lemma acceptCount_eq_nfaCountFrom (M : OneNFA Sym) (x : List Sym) :
    M.acceptCount x = nfaCountFrom M.acc M.rej M.delta M.acc M.start (endmarked x) := by rfl

/-- Total number of rejecting computation paths `#M̄(x)` on input `x`. -/
def rejectCount (M : OneNFA Sym) (x : List Sym) : ℕ :=
  nfaCountFrom M.acc M.rej M.delta M.rej M.start (endmarked x)

lemma rejectCount_eq_nfaCountFrom (M : OneNFA Sym) (x : List Sym) :
    M.rejectCount x = nfaCountFrom M.acc M.rej M.delta M.rej M.start (endmarked x) := by rfl

/-- Gap value `#M(x) - #M̄(x)` of a 1nfa `M` on input `x`. -/
def gap (M : OneNFA Sym) (x : List Sym) : ℤ :=
  (M.acceptCount x : ℤ) - (M.rejectCount x : ℤ)

lemma gap_eq_sub (M : OneNFA Sym) (x : List Sym) :
    M.gap x = (M.acceptCount x : ℤ) - (M.rejectCount x : ℤ) := by rfl

lemma acceptCount_ofFintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (x : List Sym) :
    (ofFintype start acc rej hdisj delta).acceptCount x =
      nfaCountFrom acc rej delta acc start (endmarked x) :=
  nfaCountFrom_equiv (Fintype.equivFin Q) acc rej acc delta start (endmarked x)

lemma rejectCount_ofFintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (x : List Sym) :
    (ofFintype start acc rej hdisj delta).rejectCount x =
      nfaCountFrom acc rej delta rej start (endmarked x) :=
  nfaCountFrom_equiv (Fintype.equivFin Q) acc rej rej delta start (endmarked x)

lemma gap_ofFintype {Q : Type*} [Fintype Q] [DecidableEq Q]
    (start : Q) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Endmarked Sym → Finset Q) (x : List Sym) :
    (ofFintype start acc rej hdisj delta).gap x =
      (nfaCountFrom acc rej delta acc start (endmarked x) : ℤ) -
        (nfaCountFrom acc rej delta rej start (endmarked x) : ℤ) := by
  simp [gap, acceptCount_ofFintype, rejectCount_ofFintype]

/-- Flip accepting and rejecting states to obtain `M̄`. -/
def flip (M : OneNFA Sym) : OneNFA Sym where
  numStates := M.numStates
  start := M.start
  acc := M.rej
  rej := M.acc
  disjoint_acc_rej := M.disjoint_acc_rej.symm
  delta := M.delta

@[simp]
lemma sc_flip (M : OneNFA Sym) : M.flip.sc = M.sc := by rfl

private lemma nfaCountFrom_swap_halting (M : OneNFA Sym) (target : Finset (Fin M.numStates))
    (q : Fin M.numStates) (w : List (Endmarked Sym)) :
    nfaCountFrom M.rej M.acc M.delta target q w =
      nfaCountFrom M.acc M.rej M.delta target q w := by
  induction w generalizing q with
  | nil =>
    rw [nfaCountFrom, nfaCountFrom]
    by_cases h1 : q ∈ M.acc <;> by_cases h2 : q ∈ M.rej <;> simp [h1, h2]
  | cons a ws ih =>
    rw [nfaCountFrom, nfaCountFrom]
    by_cases h1 : q ∈ M.acc <;> by_cases h2 : q ∈ M.rej
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, or_self, ↓reduceIte]
      exact Finset.sum_congr rfl fun q' _ ↦ ih q'

lemma acceptCount_flip (M : OneNFA Sym) (x : List Sym) :
    M.flip.acceptCount x = M.rejectCount x :=
  nfaCountFrom_swap_halting M M.rej M.start (endmarked x)

lemma rejectCount_flip (M : OneNFA Sym) (x : List Sym) :
    M.flip.rejectCount x = M.acceptCount x :=
  nfaCountFrom_swap_halting M M.acc M.start (endmarked x)

lemma gap_flip (M : OneNFA Sym) (x : List Sym) : M.flip.gap x = -M.gap x := by
  simp [gap, acceptCount_flip, rejectCount_flip]

/-- A 1nfa is deterministic (a 1dfa) if every non-halting state has at most one outgoing
transition on every endmarked symbol (in fact, exactly one for a total 1dfa). -/
@[expose] def IsOneDFA (M : OneNFA Sym) : Prop :=
  ∀ q, q ∉ M.acc → q ∉ M.rej → ∀ a, (M.delta q a).card = 1

/-- A 1nfa `M` solves a promise problem `Q` if it accepts every yes-instance (`#M(x) > 0`)
and has zero accepting paths on every no-instance (`#M(x) = 0`). -/
@[expose] def Solves (M : OneNFA Sym) (Q : Cslib.Complexity.PromiseProblem (List Sym)) : Prop :=
  (∀ x ∈ Q.yes, 0 < M.acceptCount x) ∧ (∀ x ∈ Q.no, M.acceptCount x = 0)

/-- A 1dfa `M` solves a promise problem `Q` if it accepts every yes-instance (`#M(x) = 1`)
and rejects every no-instance (`#M̄(x) = 1`). -/
@[expose] def SolvesDet (M : OneNFA Sym) (Q : Cslib.Complexity.PromiseProblem (List Sym)) : Prop :=
  M.IsOneDFA ∧ (∀ x ∈ Q.yes, M.acceptCount x = 1) ∧ (∀ x ∈ Q.no, M.rejectCount x = 1)

lemma SolvesDet.solves {M : OneNFA Sym} {Q : Cslib.Complexity.PromiseProblem (List Sym)}
    (h : M.SolvesDet Q) : M.Solves Q := by
  refine ⟨fun x hx ↦ by rw [h.2.1 x hx]; exact Nat.one_pos, fun x hx ↦ ?_⟩
  have hsum : ∀ q w, nfaCountFrom M.acc M.rej M.delta M.acc q w +
      nfaCountFrom M.acc M.rej M.delta M.rej q w ≤ 1 := by
    intro q w
    induction w generalizing q with
    | nil =>
      unfold nfaCountFrom
      by_cases ha : q ∈ M.acc
      · have hr : q ∉ M.rej := Finset.disjoint_left.mp M.disjoint_acc_rej ha
        simp [ha, hr]
      · by_cases hr : q ∈ M.rej <;> simp [ha, hr]
    | cons a ws ih =>
      unfold nfaCountFrom
      by_cases ha : q ∈ M.acc
      · have hr : q ∉ M.rej := Finset.disjoint_left.mp M.disjoint_acc_rej ha
        simp [ha, hr]
      · by_cases hr : q ∈ M.rej
        · simp [ha, hr]
        · simp only [ha, hr, or_self, ↓reduceIte]
          obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp (h.1 q ha hr a)
          rw [hq₀, Finset.sum_singleton, Finset.sum_singleton]
          exact ih q₀
  have hle := hsum M.start (endmarked x)
  have hrej := h.2.2 x hx
  change M.acceptCount x + M.rejectCount x ≤ 1 at hle
  omega

/-- A 1nfa `N` is in branching normal form with branching factor `c ≥ 1` if every non-halting
state makes exactly `c` choices on every symbol and `N` produces exactly `c ^ (|x| + 2)` total
proper halting paths on every input `x` (Section 2.2). -/
@[expose] def InBranchingNormalForm (N : OneNFA Sym) (c : ℕ) : Prop :=
  0 < c ∧
  (∀ q, q ∉ N.acc → q ∉ N.rej → ∀ a, (N.delta q a).card = c) ∧
  (∀ x : List Sym, N.acceptCount x + N.rejectCount x = c ^ (x.length + 2))

end OneNFA

/-! ### 3. One-way deterministic finite transducers (1dft) -/

/-- A one-way deterministic finite transducer (1dft) over input alphabet `Σ` and output alphabet
`Γ` (Section 2.2). -/
structure OneDFT (Sym Γ : Type*) where
  /-- Number of inner states `|Q|`. -/
  numStates : ℕ
  /-- Initial state `q₀`. -/
  start : Fin numStates
  /-- Deterministic transition function `δ : Q × Σ̌ → Q × Γ*`. -/
  delta : Fin numStates → Endmarked Sym → Fin numStates × List Γ

namespace OneDFT

variable {Sym Γ : Type*}

/-- Run a 1dft `M` from state `q` on endmarked word `w`, returning final state and output. -/
def runFrom (M : OneDFT Sym Γ) : Fin M.numStates → List (Endmarked Sym) → Fin M.numStates × List Γ
  | q, [] => (q, [])
  | q, a :: ws =>
    let step := M.delta q a
    let rest := M.runFrom step.1 ws
    (rest.1, step.2 ++ rest.2)

@[simp]
lemma runFrom_nil (M : OneDFT Sym Γ) (q : Fin M.numStates) : M.runFrom q [] = (q, []) := by rfl

lemma runFrom_cons (M : OneDFT Sym Γ) (q : Fin M.numStates) (a : Endmarked Sym)
    (ws : List (Endmarked Sym)) :
    M.runFrom q (a :: ws) =
      ((M.runFrom (M.delta q a).1 ws).1, (M.delta q a).2 ++ (M.runFrom (M.delta q a).1 ws).2) := by
  have _ := M.delta q a; rfl

/-- Output string produced by a 1dft `M` on input `x`. -/
def output (M : OneDFT Sym Γ) (x : List Sym) : List Γ :=
  (M.runFrom M.start (endmarked x)).2

lemma output_eq_runFrom (M : OneDFT Sym Γ) (x : List Sym) :
    M.output x = (M.runFrom M.start (endmarked x)).2 := by rfl

/-- Maximum length `e` of an output string written in a single transition of `M`. -/
@[expose] noncomputable def maxOutLen [Fintype Sym] (M : OneDFT Sym Γ) : ℕ :=
  (Finset.univ : Finset (Fin M.numStates × Endmarked Sym)).sup fun p ↦ (M.delta p.1 p.2).2.length

/-- Output-state complexity `|Q| · |Γ^{≤ e}|` of a 1dft `M`, analogous to `ssc` for pushdown
automata (Section 2.3). -/
noncomputable def outputSize [Fintype Sym] [Fintype Γ] (M : OneDFT Sym Γ) : ℕ :=
  M.numStates * ∑ i ∈ Finset.range (M.maxOutLen + 1), (Fintype.card Γ) ^ i

lemma outputSize_eq [Fintype Sym] [Fintype Γ] (M : OneDFT Sym Γ) :
    M.outputSize = M.numStates * ∑ i ∈ Finset.range (M.maxOutLen + 1), (Fintype.card Γ) ^ i := by
  have _ := M.numStates; rfl

lemma output_len_le [Fintype Sym] (M : OneDFT Sym Γ) (q : Fin M.numStates) (a : Endmarked Sym) :
    (M.delta q a).2.length ≤ M.maxOutLen :=
  Finset.le_sup (f := fun p : Fin M.numStates × Endmarked Sym ↦ (M.delta p.1 p.2).2.length)
    (Finset.mem_univ (q, a))

lemma card_pow_maxOutLen_le [Fintype Sym] [Fintype Γ] (M : OneDFT Sym Γ) :
    (Fintype.card Γ) ^ M.maxOutLen ≤
      ∑ i ∈ Finset.range (M.maxOutLen + 1), (Fintype.card Γ) ^ i := by
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self M.maxOutLen))

/-- Construct a `OneDFT Σ Γ` from any finite state type `Q`. -/
@[expose] noncomputable def ofFintype {Q : Type*} [Fintype Q] (start : Q)
    (delta : Q → Endmarked Sym → Q × List Γ) : OneDFT Sym Γ :=
  let e := Fintype.equivFin Q
  { numStates := Fintype.card Q
    start := e start
    delta := fun q a ↦
      let res := delta (e.symm q) a
      (e res.1, res.2) }

lemma output_ofFintype {Q : Type*} [Fintype Q] (start : Q)
    (delta : Q → Endmarked Sym → Q × List Γ) (x : List Sym) :
    (ofFintype start delta).output x =
      (List.foldl (fun (acc : Q × List Γ) a ↦
        let r := delta acc.1 a
        (r.1, acc.2 ++ r.2)) (start, []) (endmarked x)).2 := by
  let e := Fintype.equivFin Q
  have h : ∀ (w : List (Endmarked Sym)) (q : Q) (pref : List Γ),
      pref ++ ((ofFintype start delta).runFrom (e q) w).2 =
        (List.foldl (fun (acc : Q × List Γ) a ↦
          let r := delta acc.1 a
          (r.1, acc.2 ++ r.2)) (q, pref) w).2 := by
    intro w
    induction w with
    | nil => intro q pref; simp [runFrom]
    | cons a ws ih =>
      intro q pref
      simp only [runFrom, ofFintype, e, Equiv.symm_apply_apply, List.foldl_cons]
      rw [← List.append_assoc]
      exact ih (delta q a).1 (pref ++ (delta q a).2)
  simpa [output, ofFintype] using h (endmarked x) start []

end OneDFT

/-! ### 4. One-way probabilistic finite automata (1pfa) -/

/-- A one-way probabilistic finite automaton (1pfa) over `Σ` with rational stochastic transition
matrices (Section 4.3). -/
structure OnePFA (Sym : Type*) where
  /-- Number of inner states `|Q|`. -/
  numStates : ℕ
  /-- Initial state row vector `ν_ini ∈ ℚ^{|Q|}`. -/
  init : Fin numStates → ℚ
  /-- Rational stochastic transition matrix `M_σ` for each `σ ∈ Σ̌`. -/
  trans : Endmarked Sym → Matrix (Fin numStates) (Fin numStates) ℚ
  /-- Accepting state subset `Q_acc`. -/
  acc : Finset (Fin numStates)
  /-- Rejecting state subset `Q_rej`. -/
  rej : Finset (Fin numStates)
  /-- Accepting and rejecting states are disjoint. -/
  disjoint_acc_rej : Disjoint acc rej
  /-- Initial distribution entries are nonnegative. -/
  init_nonneg : ∀ q, 0 ≤ init q
  /-- Initial distribution sums to `1`. -/
  init_sum_one : ∑ q, init q = 1
  /-- Transition matrix entries are nonnegative. -/
  trans_nonneg : ∀ σ q r, 0 ≤ trans σ q r
  /-- Every row of every transition matrix sums to `1`. -/
  trans_row_sum_one : ∀ σ q, ∑ r, trans σ q r = 1

namespace OnePFA

variable {Sym : Type*}

/-- State complexity `|Q|` of a 1pfa `M`. -/
def sc (M : OnePFA Sym) : ℕ := M.numStates

lemma sc_eq_numStates (M : OnePFA Sym) : M.sc = M.numStates := by rfl

/-- Matrix product `M_w` along an endmarked word `w`. -/
def transWord (M : OnePFA Sym) : List (Endmarked Sym) → Matrix (Fin M.numStates) (Fin M.numStates) ℚ
  | [] => 1
  | a :: ws => M.trans a * M.transWord ws

@[simp]
lemma transWord_nil (M : OnePFA Sym) : M.transWord [] = 1 := by rfl

lemma transWord_cons (M : OnePFA Sym) (a : Endmarked Sym) (ws : List (Endmarked Sym)) :
    M.transWord (a :: ws) = M.trans a * M.transWord ws := by rfl

/-- State distribution row vector `ν_ini · M_w`. -/
def distAfter (M : OnePFA Sym) (w : List (Endmarked Sym)) : Fin M.numStates → ℚ :=
  Matrix.vecMul M.init (M.transWord w)

lemma distAfter_eq_vecMul (M : OnePFA Sym) (w : List (Endmarked Sym)) :
    M.distAfter w = Matrix.vecMul M.init (M.transWord w) := by rfl

/-- Acceptance probability `p_acc(x) = ν_ini M_{▷ x ◁} ξ_{Q_acc}^T`. -/
def pAcc (M : OnePFA Sym) (x : List Sym) : ℚ :=
  ∑ q ∈ M.acc, M.distAfter (endmarked x) q

lemma pAcc_eq_sum (M : OnePFA Sym) (x : List Sym) :
    M.pAcc x = ∑ q ∈ M.acc, M.distAfter (endmarked x) q := by rfl

/-- Rejection probability `p_rej(x) = ν_ini M_{▷ x ◁} ξ_{Q_rej}^T`. -/
def pRej (M : OnePFA Sym) (x : List Sym) : ℚ :=
  ∑ q ∈ M.rej, M.distAfter (endmarked x) q

lemma pRej_eq_sum (M : OnePFA Sym) (x : List Sym) :
    M.pRej x = ∑ q ∈ M.rej, M.distAfter (endmarked x) q := by rfl

lemma transWord_append (M : OnePFA Sym) (u v : List (Endmarked Sym)) :
    M.transWord (u ++ v) = M.transWord u * M.transWord v := by
  induction u with
  | nil => simp [transWord]
  | cons a us ih => simp [transWord, ih, Matrix.mul_assoc]

lemma distAfter_append (M : OnePFA Sym) (u v : List (Endmarked Sym)) :
    M.distAfter (u ++ v) = Matrix.vecMul (M.distAfter u) (M.transWord v) := by
  simp [distAfter, transWord_append, Matrix.vecMul_vecMul]

lemma sum_distAfter (M : OnePFA Sym) (w : List (Endmarked Sym)) :
    ∑ q, M.distAfter w q = 1 := by
  have hrow : ∀ (u : List (Endmarked Sym)) (q : Fin M.numStates), ∑ r, M.transWord u q r = 1 := by
    intro u
    induction u with
    | nil =>
      intro q; simp [transWord, Matrix.one_apply]
    | cons a us ih =>
      intro q
      simp only [transWord, Matrix.mul_apply]
      calc ∑ r, ∑ k, M.trans a q k * M.transWord us k r
          = ∑ k, M.trans a q k * ∑ r, M.transWord us k r := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ k, M.trans a q k * 1 := Finset.sum_congr rfl fun k _ ↦ by rw [ih k]
        _ = 1 := by simpa using M.trans_row_sum_one a q
  simp only [distAfter, Matrix.vecMul, dotProduct]
  calc ∑ r, ∑ q, M.init q * M.transWord w q r
      = ∑ q, M.init q * ∑ r, M.transWord w q r := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ q, M.init q * 1 := Finset.sum_congr rfl fun q _ ↦ by rw [hrow w q]
    _ = 1 := by simpa using M.init_sum_one

end OnePFA

/-! ### 5. One-way pushdown automata (1npda / 1dpda / 1-turn 1dpda) -/

/-- A one-way nondeterministic pushdown automaton (1npda) over `Σ` with `λ`-moves and bounded push
size `e` (Section 2.2). -/
structure OneNPDA (Sym : Type*) where
  /-- Number of inner states `|Q|`. -/
  numStates : ℕ
  /-- Number of stack symbols `|Γ|`. -/
  numStack : ℕ
  /-- Push size bound `e = max |γ|`. -/
  pushBound : ℕ
  /-- Initial state `q₀`. -/
  start : Fin numStates
  /-- Bottom stack marker `⊥`. -/
  bottom : Fin numStack
  /-- Accepting halting states `Q_acc`. -/
  acc : Finset (Fin numStates)
  /-- Rejecting halting states `Q_rej`. -/
  rej : Finset (Fin numStates)
  /-- Accepting and rejecting states are disjoint. -/
  disjoint_acc_rej : Disjoint acc rej
  /-- Transition function `δ : (Q \ Q_halt) × (Σ̌ ∪ {λ}) × Γ → P(Q × Γ^{≤ e})`. -/
  delta : Fin numStates → Option (Endmarked Sym) → Fin numStack →
    Finset (Fin numStates × List (Fin numStack))
  /-- Every pushed string has length at most `pushBound`. -/
  delta_push_le : ∀ q a γ p w, (p, w) ∈ delta q a γ → w.length ≤ pushBound

namespace OneNPDA

variable {Sym : Type*}

/-- Configuration `(q, w, γ)` of a 1npda: current state, unread endmarked input, and stack
(top symbol at head of list). -/
@[ext]
structure Config (M : OneNPDA Sym) where
  /-- Current control state. -/
  state : Fin M.numStates
  /-- Remaining unread endmarked input. -/
  input : List (Endmarked Sym)
  /-- Stack content, top symbol first. -/
  stack : List (Fin M.numStack)

/-- Stack-state complexity `ssc(M) = |Q| · |Γ^{≤ e}|` (Section 2.3). -/
def ssc (M : OneNPDA Sym) : ℕ :=
  M.numStates * ∑ i ∈ Finset.range (M.pushBound + 1), M.numStack ^ i

lemma ssc_eq (M : OneNPDA Sym) :
    M.ssc = M.numStates * ∑ i ∈ Finset.range (M.pushBound + 1), M.numStack ^ i := by rfl

/-- A 1npda is deterministic (a 1dpda) if `|δ(q, σ, γ)| + |δ(q, λ, γ)| ≤ 1` for all
`(q, σ, γ)` with `q ∉ Q_halt` (Section 2.2), ensuring at most one enabled move and mutual
exclusion of `λ`-moves and input-consuming moves. -/
@[expose] def IsDeterministic (M : OneNPDA Sym) : Prop :=
  ∀ q, q ∉ M.acc → q ∉ M.rej → ∀ σ γ,
    (M.delta q (some σ) γ).card + (M.delta q none γ).card ≤ 1

/-- Single-step transition relation `⊢_M` on configurations. Halting states take no transitions,
and an empty stack takes no transitions. -/
inductive Step (M : OneNPDA Sym) : Config M → Config M → Prop
  | eps {q : Fin M.numStates} {w : List (Endmarked Sym)} {γ : Fin M.numStack}
      {tail : List (Fin M.numStack)} {p : Fin M.numStates} {rep : List (Fin M.numStack)}
      (hq_acc : q ∉ M.acc) (hq_rej : q ∉ M.rej)
      (hmove : (p, rep) ∈ M.delta q none γ) :
      Step M ⟨q, w, γ :: tail⟩ ⟨p, w, rep ++ tail⟩
  | sym {q : Fin M.numStates} {a : Endmarked Sym} {w : List (Endmarked Sym)}
      {γ : Fin M.numStack} {tail : List (Fin M.numStack)}
      {p : Fin M.numStates} {rep : List (Fin M.numStack)}
      (hq_acc : q ∉ M.acc) (hq_rej : q ∉ M.rej)
      (hmove : (p, rep) ∈ M.delta q (some a) γ) :
      Step M ⟨q, a :: w, γ :: tail⟩ ⟨p, w, rep ++ tail⟩

/-- Initial configuration on input `x`. -/
def initial (M : OneNPDA Sym) (x : List Sym) : Config M :=
  ⟨M.start, endmarked x, [M.bottom]⟩

lemma initial_eq_mk (M : OneNPDA Sym) (x : List Sym) :
    M.initial x = ⟨M.start, endmarked x, [M.bottom]⟩ := by rfl

/-- Multi-step transition relation `⊢*_M`. -/
@[expose] def Steps (M : OneNPDA Sym) : Config M → Config M → Prop :=
  Relation.ReflTransGen (Step M)

/-- `M` accepts `x` if some run from the initial configuration reaches an accepting state. -/
@[expose] def Accepts (M : OneNPDA Sym) (x : List Sym) : Prop :=
  ∃ q ∈ M.acc, ∃ w s, M.Steps (M.initial x) ⟨q, w, s⟩

/-- `M` rejects `x` if some run from the initial configuration reaches a rejecting state. -/
@[expose] def Rejects (M : OneNPDA Sym) (x : List Sym) : Prop :=
  ∃ q ∈ M.rej, ∃ w s, M.Steps (M.initial x) ⟨q, w, s⟩

/-- `M` solves a promise problem `Q` if it accepts every yes-instance and rejects every
no-instance (and never both accepts and rejects a no-instance). -/
@[expose] def Solves (M : OneNPDA Sym) (Q : Cslib.Complexity.PromiseProblem (List Sym)) : Prop :=
  (∀ x ∈ Q.yes, M.Accepts x) ∧ (∀ x ∈ Q.no, M.Rejects x ∧ ¬ M.Accepts x)

/-- A pushdown automaton is 1-turn if along every run from an initial configuration, once a step
strictly decreases stack height, no subsequent step increases stack height (Section 5). -/
@[expose] def IsOneTurn (M : OneNPDA Sym) : Prop :=
  ∀ x c₁ c₂ c₃ c₄,
    M.Steps (M.initial x) c₁ → M.Step c₁ c₂ → M.Steps c₂ c₃ → M.Step c₃ c₄ →
    c₂.stack.length < c₁.stack.length → c₄.stack.length ≤ c₃.stack.length

lemma step_deterministic {M : OneNPDA Sym} (hdet : M.IsDeterministic) {c d₁ d₂ : Config M}
    (h₁ : M.Step c d₁) (h₂ : M.Step c d₂) : d₁ = d₂ := by
  cases h₁ with
  | @eps q w γ tail p1 rep1 hqa hqr hm1 =>
    cases h₂ with
    | @eps _ _ _ _ p2 rep2 _ _ hm2 =>
      have hcard := hdet q hqa hqr Endmarked.left γ
      have hle : (M.delta q none γ).card ≤ 1 := by omega
      have heq := Finset.card_le_one.mp hle _ hm1 _ hm2
      cases Prod.mk.inj heq with
      | intro hp hr => subst hp hr; rfl
    | @sym _ a _ _ _ p2 rep2 _ _ hm2 =>
      have hcard := hdet q hqa hqr a γ
      have h1 : 0 < (M.delta q none γ).card := Finset.card_pos.mpr ⟨_, hm1⟩
      have h2 : 0 < (M.delta q (some a) γ).card := Finset.card_pos.mpr ⟨_, hm2⟩
      omega
  | @sym q a w γ tail p1 rep1 hqa hqr hm1 =>
    cases h₂ with
    | @eps _ _ _ _ p2 rep2 _ _ hm2 =>
      have hcard := hdet q hqa hqr a γ
      have h1 : 0 < (M.delta q (some a) γ).card := Finset.card_pos.mpr ⟨_, hm1⟩
      have h2 : 0 < (M.delta q none γ).card := Finset.card_pos.mpr ⟨_, hm2⟩
      omega
    | @sym _ _ _ _ _ p2 rep2 _ _ hm2 =>
      have hcard := hdet q hqa hqr a γ
      have hle : (M.delta q (some a) γ).card ≤ 1 := by omega
      have heq := Finset.card_le_one.mp hle _ hm1 _ hm2
      cases Prod.mk.inj heq with
      | intro hp hr => subst hp hr; rfl

lemma step_of_mem_acc {M : OneNPDA Sym} {c d : Config M} (hc : c.state ∈ M.acc) :
    ¬ M.Step c d := by
  intro h
  cases h <;> exact ‹_ ∉ M.acc› hc

lemma step_of_mem_rej {M : OneNPDA Sym} {c d : Config M} (hc : c.state ∈ M.rej) :
    ¬ M.Step c d := by
  intro h
  cases h <;> exact ‹_ ∉ M.rej› hc

lemma steps_eq_of_mem_acc {M : OneNPDA Sym} {c d : Config M} (hc : c.state ∈ M.acc)
    (h : M.Steps c d) : d = c := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact absurd hstep (step_of_mem_acc hc)

lemma steps_eq_of_mem_rej {M : OneNPDA Sym} {c d : Config M} (hc : c.state ∈ M.rej)
    (h : M.Steps c d) : d = c := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ => exact absurd hstep (step_of_mem_rej hc)

lemma not_accepts_of_rejects_det {M : OneNPDA Sym} (hdet : M.IsDeterministic) {x : List Sym}
    (hrej : M.Rejects x) : ¬ M.Accepts x := by
  rintro ⟨qa, hqa, wa, sa, ha⟩
  rcases hrej with ⟨qr, hqr, wr, sr, hr⟩
  have htot : ∀ c d₁ d₂, M.Steps c d₁ → M.Steps c d₂ → M.Steps d₁ d₂ ∨ M.Steps d₂ d₁ := by
    intro c d₁ d₂ h1 h2
    induction h1 using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl h2
    | head hstep _ ih =>
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inr (Relation.ReflTransGen.head hstep ‹_›)
      | head hstep2 hrest2 =>
        have heq := step_deterministic hdet hstep hstep2
        subst heq
        exact ih hrest2
  rcases htot _ _ _ ha hr with har | hra
  · have heq := steps_eq_of_mem_acc hqa har
    have hstate : qr = qa := congrArg Config.state heq
    subst hstate
    exact Finset.disjoint_left.mp M.disjoint_acc_rej hqa hqr
  · have heq := steps_eq_of_mem_rej hqr hra
    have hstate : qa = qr := congrArg Config.state heq
    subst hstate
    exact Finset.disjoint_left.mp M.disjoint_acc_rej hqa hqr

/-- Construct a `OneNPDA Σ` from finite state type `Q` and finite stack alphabet `Γ`. -/
noncomputable def ofFintype {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    (pushBound : ℕ) (start : Q) (bottom : Γ) (acc rej : Finset Q) (hdisj : Disjoint acc rej)
    (delta : Q → Option (Endmarked Sym) → Γ → Finset (Q × List Γ))
    (hpush : ∀ q a γ p w, (p, w) ∈ delta q a γ → w.length ≤ pushBound) : OneNPDA Sym :=
  let eQ := Fintype.equivFin Q
  let eG := Fintype.equivFin Γ
  { numStates := Fintype.card Q
    numStack := Fintype.card Γ
    pushBound := pushBound
    start := eQ start
    bottom := eG bottom
    acc := acc.map eQ.toEmbedding
    rej := rej.map eQ.toEmbedding
    disjoint_acc_rej := Finset.disjoint_map eQ.toEmbedding |>.mpr hdisj
    delta := fun q a γ ↦
      (delta (eQ.symm q) a (eG.symm γ)).image fun pr ↦ (eQ pr.1, pr.2.map eG)
    delta_push_le := by
      intro q a γ p w hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨p', w'⟩, h', hp⟩
      cases Prod.mk.inj hp with
      | intro _ hw =>
        subst hw
        simpa using hpush _ _ _ _ _ h' }

end OneNPDA

/-! ### 6. Promise problem families, partial integer functions, and complexity classes -/

/-- A nonuniform family `L = {(L_n^(+), L_n^(-))}_{n ∈ ℕ}` of promise decision problems over a
fixed alphabet `Σ` (Section 2.3), built on canonical `Cslib.Complexity.PromiseProblem`. -/
abbrev PromiseFamily (Sym : Type*) := ℕ → Cslib.Complexity.PromiseProblem (List Sym)

/-- Complement family `co-L = {(L_n^(-), L_n^(+))}_{n ∈ ℕ}` (Section 2.3). -/
@[expose] def coFamily {Sym : Type*} (L : PromiseFamily Sym) : PromiseFamily Sym :=
  fun n ↦ (L n)ᶜ

/-- Intersection family `L ∩ K = {(L_n^(+) ∩ K_n^(+), L_n^(-) ∪ K_n^(-))}_{n ∈ ℕ}`
(Section 2.3). -/
@[expose] def interFamily {Sym : Type*} (L K : PromiseFamily Sym) : PromiseFamily Sym :=
  fun n ↦
    { yes := (L n).yes ∩ (K n).yes
      no := (L n).no ∪ (K n).no
      disjoint := by
        rw [Set.disjoint_left]
        intro x hx hno
        rcases hno with hL | hK
        · exact Set.disjoint_left.mp (L n).disjoint hx.1 hL
        · exact Set.disjoint_left.mp (K n).disjoint hx.2 hK }

/-- Union family `L ∪ K = {(L_n^(+) ∪ K_n^(+), L_n^(-) ∩ K_n^(-))}_{n ∈ ℕ}` (Section 2.3). -/
@[expose] def unionFamily {Sym : Type*} (L K : PromiseFamily Sym) : PromiseFamily Sym :=
  fun n ↦
    { yes := (L n).yes ∪ (K n).yes
      no := (L n).no ∩ (K n).no
      disjoint := by
        rw [Set.disjoint_left]
        intro x hxy hno
        rcases hxy with hL | hK
        · exact Set.disjoint_left.mp (L n).disjoint hL hno.1
        · exact Set.disjoint_left.mp (K n).disjoint hK hno.2 }

/-- Complement class `co-C = { L | co-L ∈ C }` (Section 2.3). -/
@[expose] def coClass {Sym : Type*} (C : Set (PromiseFamily Sym)) : Set (PromiseFamily Sym) :=
  { L | coFamily L ∈ C }

lemma mem_coClass_iff {Sym : Type*} {C : Set (PromiseFamily Sym)} {L : PromiseFamily Sym} :
    L ∈ coClass C ↔ coFamily L ∈ C := Iff.rfl

@[simp]
lemma coFamily_coFamily {Sym : Type*} (L : PromiseFamily Sym) : coFamily (coFamily L) = L := by
  funext n; exact Cslib.Complexity.PromiseProblem.compl_compl

@[simp]
lemma coClass_coClass {Sym : Type*} (C : Set (PromiseFamily Sym)) : coClass (coClass C) = C := by
  ext L; simp [coClass]

lemma coFamily_interFamily {Sym : Type*} (L K : PromiseFamily Sym) :
    coFamily (interFamily L K) = unionFamily (coFamily L) (coFamily K) := by
  funext n; ext x <;> rfl

lemma coFamily_unionFamily {Sym : Type*} (L K : PromiseFamily Sym) :
    coFamily (unionFamily L K) = interFamily (coFamily L) (coFamily K) := by
  funext n; ext x <;> rfl

/-- A nonuniform family `F = {(f_n, D_n)}_{n ∈ ℕ}` of partial integer-valued functions over `Σ`
(Section 2.3), encoded extensionally as `ℕ → List Σ → Option ℤ`. -/
abbrev PartialIntFamily (Sym : Type*) := ℕ → List Sym → Option ℤ

/-- Pointwise binary operation lifted to partial integer function families on the intersection of
domains `D_n ∩ E_n` (Section 3.2). -/
def binOpFamily {Sym : Type*} (op : ℤ → ℤ → ℤ) (F G : PartialIntFamily Sym) :
    PartialIntFamily Sym :=
  fun n x ↦
    match F n x, G n x with
    | some a, some b => some (op a b)
    | _, _ => none

lemma binOpFamily_apply {Sym : Type*} (op : ℤ → ℤ → ℤ) (F G : PartialIntFamily Sym)
    (n : ℕ) (x : List Sym) :
    binOpFamily op F G n x = match F n x, G n x with
      | some a, some b => some (op a b)
      | _, _ => none := by rfl

/-- Pointwise unary operation lifted to partial integer function families on the same domain
`D_n`. -/
def unaryOpFamily {Sym : Type*} (op : ℤ → ℤ) (F : PartialIntFamily Sym) : PartialIntFamily Sym :=
  fun n x ↦ (F n x).map op

lemma unaryOpFamily_apply {Sym : Type*} (op : ℤ → ℤ) (F : PartialIntFamily Sym)
    (n : ℕ) (x : List Sym) :
    unaryOpFamily op F n x = (F n x).map op := by rfl

/-- Pointwise addition `F + G` (Section 3.2). -/
def addFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  binOpFamily (· + ·) F G

lemma addFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    addFamily F G n x = binOpFamily (· + ·) F G n x := by rfl

/-- Pointwise multiplication `F · G` (Section 3.2). -/
def mulFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  binOpFamily (· * ·) F G

lemma mulFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    mulFamily F G n x = binOpFamily (· * ·) F G n x := by rfl

/-- Pointwise subtraction `F - G` (Section 3.2). -/
def subFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  binOpFamily (· - ·) F G

lemma subFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    subFamily F G n x = binOpFamily (· - ·) F G n x := by rfl

/-- Proper subtraction `a ⊖ b = max (a - b) 0` (Section 2.1, Section 6). -/
def properSub (a b : ℤ) : ℤ := max (a - b) 0

lemma properSub_eq_max (a b : ℤ) : properSub a b = max (a - b) 0 := by rfl

/-- Proper decrement `a ⊖ 1 = max (a - 1) 0` (Section 2.1, Section 6). -/
def properDec (a : ℤ) : ℤ := properSub a 1

lemma properDec_eq_max (a : ℤ) : properDec a = max (a - 1) 0 := by rfl

/-- Integer division `a ⊘ b = ⌊a / b⌋` (with `a ⊘ 0 = 0`; Section 2.1, Section 6). -/
def intDiv (a b : ℤ) : ℤ := Int.fdiv a b

lemma intDiv_eq_fdiv (a b : ℤ) : intDiv a b = Int.fdiv a b := by rfl

/-- Integer division by two `a ⊘ 2 = ⌊a / 2⌋` (Section 2.1, Section 6). -/
def intDivTwo (a : ℤ) : ℤ := Int.fdiv a 2

lemma intDivTwo_eq_fdiv (a : ℤ) : intDivTwo a = Int.fdiv a 2 := by rfl

lemma intDivTwo_eq_div (a : ℤ) : intDivTwo a = a / 2 := Int.fdiv_eq_ediv_of_nonneg a (by omega)

/-- Pointwise proper subtraction `F ⊖ G` (Section 6). -/
def properSubFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  binOpFamily properSub F G

lemma properSubFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    properSubFamily F G n x = binOpFamily properSub F G n x := by rfl

/-- Pointwise proper decrement `F ⊖ 1` (Section 6). -/
def properDecFamily {Sym : Type*} (F : PartialIntFamily Sym) : PartialIntFamily Sym :=
  unaryOpFamily properDec F

lemma properDecFamily_apply {Sym : Type*} (F : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    properDecFamily F n x = unaryOpFamily properDec F n x := by rfl

/-- Pointwise integer division `F ⊘ G` on valid inputs where `G n x ≠ 0` (Section 6). -/
def intDivFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  fun n x ↦
    match F n x, G n x with
    | some a, some b => if b = 0 then none else some (intDiv a b)
    | _, _ => none

lemma intDivFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    intDivFamily F G n x = match F n x, G n x with
      | some a, some b => if b = 0 then none else some (intDiv a b)
      | _, _ => none := by rfl

/-- Pointwise integer division by two `F ⊘ 2` (Section 6). -/
def intDivTwoFamily {Sym : Type*} (F : PartialIntFamily Sym) : PartialIntFamily Sym :=
  unaryOpFamily intDivTwo F

lemma intDivTwoFamily_apply {Sym : Type*} (F : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    intDivTwoFamily F n x = unaryOpFamily intDivTwo F n x := by rfl

/-- Pointwise minimum `min(F, G)` (Section 6). -/
def minFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  binOpFamily min F G

lemma minFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    minFamily F G n x = binOpFamily min F G n x := by rfl

/-- Pointwise maximum `max(F, G)` (Section 6). -/
def maxFamily {Sym : Type*} (F G : PartialIntFamily Sym) : PartialIntFamily Sym :=
  binOpFamily max F G

lemma maxFamily_apply {Sym : Type*} (F G : PartialIntFamily Sym) (n : ℕ) (x : List Sym) :
    maxFamily F G n x = binOpFamily max F G n x := by rfl

/-- Class subtraction `U - V` (Section 3.2). -/
@[expose] def subClass {Sym : Type*} (U V : Set (PartialIntFamily Sym)) :
    Set (PartialIntFamily Sym) :=
  { F | ∃ G ∈ U, ∃ H ∈ V, F = subFamily G H }

/-- Homomorphic extension of `k : Γ → List Σ` to `List Γ → List Σ`. -/
def homExtend {Γ Sym : Type*} (k : Γ → List Sym) (x : List Γ) : List Sym :=
  x.flatMap k

@[simp]
lemma homExtend_nil {Γ Sym : Type*} (k : Γ → List Sym) : homExtend k [] = [] := by rfl

@[simp]
lemma homExtend_cons {Γ Sym : Type*} (k : Γ → List Sym) (a : Γ) (x : List Γ) :
    homExtend k (a :: x) = k a ++ homExtend k x := by rfl

lemma homExtend_append {Γ Sym : Type*} (k : Γ → List Sym) (x y : List Γ) :
    homExtend k (x ++ y) = homExtend k x ++ homExtend k y := by
  simp [homExtend]

/-- A homomorphism `h : Σ → List Γ` is non-erasing if `h(σ) ≠ []` for all `σ ∈ Σ`. -/
@[expose] def IsNonErasing {Sym Γ : Type*} (h : Sym → List Γ) : Prop :=
  ∀ a, h a ≠ []

/-- A homomorphism `h : Σ → List Γ` is prefix-free (a prefix code) if for `a ≠ b`, `h(a)` is not
a prefix of `h(b)` (Section 3.2). -/
@[expose] def IsPrefixFree {Sym Γ : Type*} (h : Sym → List Γ) : Prop :=
  ∀ a b, a ≠ b → ¬ (h a <+: h b)

/-- Pullback of a partial function family `F` along a homomorphism `k : Γ → List Σ`:
`C_n = {x | k(x) ∈ D_n}` and `l_n(x) = f_n(k(x))` (Section 3.2). -/
@[expose] def homMapFamily {Γ Sym : Type*} (k : Γ → List Sym) (F : PartialIntFamily Sym) :
    PartialIntFamily Γ :=
  fun n x ↦ F n (homExtend k x)

/-- Pushforward of a partial function family `F` along the inverse of a non-erasing prefix-free
homomorphism `h : Σ → List Γ`: `E_n = {h(x) | x ∈ D_n}` and `g_n(h(x)) = f_n(x)` (Section 3.2). -/
noncomputable def invPrefFreeHomMapFamily {Sym Γ : Type*} (h : Sym → List Γ)
    (F : PartialIntFamily Sym) : PartialIntFamily Γ := by
  classical
  exact fun n y ↦ if hex : ∃ x, homExtend h x = y then F n hex.choose else none

lemma invPrefFreeHomMapFamily_eq_some_iff {Sym Γ : Type*} (h : Sym → List Γ)
    (F : PartialIntFamily Sym) (n : ℕ) (y : List Γ) (v : ℤ) :
    invPrefFreeHomMapFamily h F n y = some v ↔
      ∃ hex : ∃ x, homExtend h x = y, F n hex.choose = some v := by
  classical
  simp only [invPrefFreeHomMapFamily]
  split_ifs with hex
  · exact ⟨fun h ↦ ⟨hex, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ ↦ absurd h hex⟩

/-! ### 7. Counting/gap function classes and promise complexity classes -/

/-- Function class `1#` over alphabet `Σ` (Section 3.1): families computed as `#M_n(x)` by
polynomial-size 1nfa families. -/
@[expose] def OneSharp (Sym : Type*) : Set (PartialIntFamily Sym) :=
  { F | ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
      (∀ n, (M n).sc ≤ p.eval n) ∧
      (∀ n x v, F n x = some v → v = ((M n).acceptCount x : ℤ)) }

/-- Function class `1Gap` over alphabet `Σ` (Section 3.1): families computed as
`#M_n(x) - #M̄_n(x)` by polynomial-size 1nfa families. -/
@[expose] def OneGap (Sym : Type*) : Set (PartialIntFamily Sym) :=
  { F | ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
      (∀ n, (M n).sc ≤ p.eval n) ∧
      (∀ n x v, F n x = some v → v = (M n).gap x) }

/-- Nonnegative gap function class `1Gap_{≥ 0}` over alphabet `Σ` (Section 3.1). -/
@[expose] def OneGapNonneg (Sym : Type*) : Set (PartialIntFamily Sym) :=
  { F | F ∈ OneGap Sym ∧ ∀ n x v, F n x = some v → 0 ≤ v }

/-- Function class `1F_ℤ` over alphabet `Σ` (Section 3.1): integer-valued partial function families
whose `trans`-encodings are computed by polynomial-size 1dft families. -/
@[expose] def OneFInt (Sym : Type*) [Fintype Sym] : Set (PartialIntFamily Sym) :=
  { F | ∃ (p : Polynomial ℕ) (M : ℕ → OneDFT Sym Bool),
      (∀ n, (M n).outputSize ≤ p.eval n) ∧
      (∀ n x v, F n x = some v → (M n).output x = trans v) }

/-- Nonnegative transducer function class `1F_ℕ` over alphabet `Σ` (Section 3.1). -/
@[expose] def OneFNat (Sym : Type*) [Fintype Sym] : Set (PartialIntFamily Sym) :=
  { F | F ∈ OneFInt Sym ∧ ∀ n x v, F n x = some v → 0 ≤ v }

/-- Deterministic state complexity class `1D` over alphabet `Σ` (Section 2.3). -/
@[expose] def Class1D (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
      (∀ n, (M n).sc ≤ p.eval n) ∧ (∀ n, (M n).SolvesDet (L n)) }

/-- Nondeterministic state complexity class `1N` over alphabet `Σ` (Sections 2.3, 3.3). -/
@[expose] def Class1N (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ F ∈ OneSharp Sym, ∀ n,
      (∀ x ∈ (L n).yes, ∃ v, F n x = some v ∧ 0 < v) ∧
      (∀ x ∈ (L n).no, F n x = some 0) }

/-- Unambiguous state complexity class `1U` over alphabet `Σ` (Section 3.3). -/
@[expose] def Class1U (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ F ∈ OneSharp Sym, ∀ n,
      (∀ x ∈ (L n).yes, F n x = some 1) ∧
      (∀ x ∈ (L n).no, F n x = some 0) }

/-- Parity state complexity class `1⊕` over alphabet `Σ` (Section 3.3). -/
@[expose] def Class1Parity (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ F ∈ OneSharp Sym, ∀ n,
      (∀ x ∈ (L n).yes, ∃ v, F n x = some v ∧ Odd v) ∧
      (∀ x ∈ (L n).no, ∃ v, F n x = some v ∧ Even v) }

/-- Exact counting state complexity class `1C_=` over alphabet `Σ` (Section 3.3). -/
@[expose] def Class1CEqual (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ F ∈ OneGap Sym, ∀ n,
      (∀ x ∈ (L n).yes, F n x = some 0) ∧
      (∀ x ∈ (L n).no, ∃ v, F n x = some v ∧ v ≠ 0) }

/-- Stoic probabilistic state complexity class `1SP` over alphabet `Σ` (Section 3.3). -/
@[expose] def Class1SP (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ F ∈ OneGap Sym, ∀ n,
      (∀ x ∈ (L n).yes, F n x = some 1) ∧
      (∀ x ∈ (L n).no, F n x = some 0) }

/-- Unbounded-error probabilistic state complexity class `1P` over alphabet `Σ` (Section 3.3). -/
@[expose] def Class1P (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ F ∈ OneGap Sym, ∀ n,
      (∀ x ∈ (L n).yes, ∃ v, F n x = some v ∧ 0 < v) ∧
      (∀ x ∈ (L n).no, ∃ v, F n x = some v ∧ v ≤ 0) }

/-- Deterministic pushdown stack-state complexity class `1DPD` over alphabet `Σ` (Section 2.3). -/
@[expose] def Class1DPD (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ (p : Polynomial ℕ) (M : ℕ → OneNPDA Sym),
      (∀ n, (M n).ssc ≤ p.eval n) ∧ (∀ n, (M n).IsDeterministic) ∧
      (∀ n, (M n).Solves (L n)) }

/-- Nondeterministic pushdown stack-state complexity class `1NPD` over alphabet `Σ`
(Section 2.3). -/
@[expose] def Class1NPD (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ (p : Polynomial ℕ) (M : ℕ → OneNPDA Sym),
      (∀ n, (M n).ssc ≤ p.eval n) ∧ (∀ n, (M n).Solves (L n)) }

/-- 1-turn deterministic pushdown stack-state complexity class `1t1DPD` over alphabet `Σ`
(Section 5). -/
@[expose] def Class1t1DPD (Sym : Type*) : Set (PromiseFamily Sym) :=
  { L | ∃ (p : Polynomial ℕ) (M : ℕ → OneNPDA Sym),
      (∀ n, (M n).ssc ≤ p.eval n) ∧ (∀ n, (M n).IsDeterministic) ∧
      (∀ n, (M n).IsOneTurn) ∧ (∀ n, (M n).Solves (L n)) }

/-- Direct 1nfa characterization of `1N` (matching Section 2.3). -/
lemma mem_Class1N_iff_oneNFA {Sym : Type*} {L : PromiseFamily Sym} :
    L ∈ Class1N Sym ↔
      ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
        (∀ n, (M n).sc ≤ p.eval n) ∧ (∀ n, (M n).Solves (L n)) := by
  constructor
  · rintro ⟨F, ⟨p, M, hsc, hF⟩, hL⟩
    refine ⟨p, M, hsc, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hL n).1 x hx with ⟨v, hv, hpos⟩
      have heq := hF n x v hv
      omega
    · have heq := hF n x 0 ((hL n).2 x hx)
      omega
  · rintro ⟨p, M, hsc, hsol⟩
    refine ⟨fun n x ↦ some ((M n).acceptCount x : ℤ), ⟨p, M, hsc, ?_⟩, fun n ↦ ⟨?_, ?_⟩⟩
    · intro n x v hv
      exact (Option.some.inj hv).symm
    · intro x hx
      exact ⟨((M n).acceptCount x : ℤ), rfl, by exact_mod_cast (hsol n).1 x hx⟩
    · intro x hx
      simp [(hsol n).2 x hx]

/-- Direct 1nfa characterization of `1U`. -/
lemma mem_Class1U_iff_oneNFA {Sym : Type*} {L : PromiseFamily Sym} :
    L ∈ Class1U Sym ↔
      ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
        (∀ n, (M n).sc ≤ p.eval n) ∧
        (∀ n, (∀ x ∈ (L n).yes, (M n).acceptCount x = 1) ∧
              (∀ x ∈ (L n).no, (M n).acceptCount x = 0)) := by
  constructor
  · rintro ⟨F, ⟨p, M, hsc, hF⟩, hL⟩
    refine ⟨p, M, hsc, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · have := hF n x 1 ((hL n).1 x hx); omega
    · have := hF n x 0 ((hL n).2 x hx); omega
  · rintro ⟨p, M, hsc, hM⟩
    refine ⟨fun n x ↦ some ((M n).acceptCount x : ℤ), ⟨p, M, hsc, fun _ _ _ hv ↦
      (Option.some.inj hv).symm⟩, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · simp [(hM n).1 x hx]
    · simp [(hM n).2 x hx]

/-- Direct 1nfa characterization of `1⊕`. -/
lemma mem_Class1Parity_iff_oneNFA {Sym : Type*} {L : PromiseFamily Sym} :
    L ∈ Class1Parity Sym ↔
      ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
        (∀ n, (M n).sc ≤ p.eval n) ∧
        (∀ n, (∀ x ∈ (L n).yes, Odd ((M n).acceptCount x)) ∧
              (∀ x ∈ (L n).no, Even ((M n).acceptCount x))) := by
  constructor
  · rintro ⟨F, ⟨p, M, hsc, hF⟩, hL⟩
    refine ⟨p, M, hsc, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hL n).1 x hx with ⟨v, hv, ⟨k, hk⟩⟩
      rw [hF n x v hv] at hk
      exact ⟨k.natAbs, by omega⟩
    · rcases (hL n).2 x hx with ⟨v, hv, ⟨k, hk⟩⟩
      rw [hF n x v hv] at hk
      exact ⟨k.natAbs, by omega⟩
  · rintro ⟨p, M, hsc, hM⟩
    refine ⟨fun n x ↦ some ((M n).acceptCount x : ℤ), ⟨p, M, hsc, fun _ _ _ hv ↦
      (Option.some.inj hv).symm⟩, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hM n).1 x hx with ⟨k, hk⟩
      exact ⟨_, rfl, ⟨(k : ℤ), by omega⟩⟩
    · rcases (hM n).2 x hx with ⟨k, hk⟩
      exact ⟨_, rfl, ⟨(k : ℤ), by omega⟩⟩

/-- Direct 1nfa characterization of `1C_=`. -/
lemma mem_Class1CEqual_iff_oneNFA {Sym : Type*} {L : PromiseFamily Sym} :
    L ∈ Class1CEqual Sym ↔
      ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
        (∀ n, (M n).sc ≤ p.eval n) ∧
        (∀ n, (∀ x ∈ (L n).yes, (M n).gap x = 0) ∧
              (∀ x ∈ (L n).no, (M n).gap x ≠ 0)) := by
  constructor
  · rintro ⟨F, ⟨p, M, hsc, hF⟩, hL⟩
    refine ⟨p, M, hsc, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · exact (hF n x 0 ((hL n).1 x hx)).symm
    · rcases (hL n).2 x hx with ⟨v, hv, hne⟩
      rw [← hF n x v hv]; exact hne
  · rintro ⟨p, M, hsc, hM⟩
    refine ⟨fun n x ↦ some ((M n).gap x), ⟨p, M, hsc, fun _ _ _ hv ↦
      (Option.some.inj hv).symm⟩, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · simp [(hM n).1 x hx]
    · exact ⟨_, rfl, (hM n).2 x hx⟩

/-- Direct 1nfa characterization of `1SP`. -/
lemma mem_Class1SP_iff_oneNFA {Sym : Type*} {L : PromiseFamily Sym} :
    L ∈ Class1SP Sym ↔
      ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
        (∀ n, (M n).sc ≤ p.eval n) ∧
        (∀ n, (∀ x ∈ (L n).yes, (M n).gap x = 1) ∧
              (∀ x ∈ (L n).no, (M n).gap x = 0)) := by
  constructor
  · rintro ⟨F, ⟨p, M, hsc, hF⟩, hL⟩
    refine ⟨p, M, hsc, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · exact (hF n x 1 ((hL n).1 x hx)).symm
    · exact (hF n x 0 ((hL n).2 x hx)).symm
  · rintro ⟨p, M, hsc, hM⟩
    refine ⟨fun n x ↦ some ((M n).gap x), ⟨p, M, hsc, fun _ _ _ hv ↦
      (Option.some.inj hv).symm⟩, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · simp [(hM n).1 x hx]
    · simp [(hM n).2 x hx]

/-- Direct 1nfa characterization of `1P`. -/
lemma mem_Class1P_iff_oneNFA {Sym : Type*} {L : PromiseFamily Sym} :
    L ∈ Class1P Sym ↔
      ∃ (p : Polynomial ℕ) (M : ℕ → OneNFA Sym),
        (∀ n, (M n).sc ≤ p.eval n) ∧
        (∀ n, (∀ x ∈ (L n).yes, 0 < (M n).gap x) ∧
              (∀ x ∈ (L n).no, (M n).gap x ≤ 0)) := by
  constructor
  · rintro ⟨F, ⟨p, M, hsc, hF⟩, hL⟩
    refine ⟨p, M, hsc, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rcases (hL n).1 x hx with ⟨v, hv, hpos⟩
      rwa [← hF n x v hv]
    · rcases (hL n).2 x hx with ⟨v, hv, hle⟩
      rwa [← hF n x v hv]
  · rintro ⟨p, M, hsc, hM⟩
    refine ⟨fun n x ↦ some ((M n).gap x), ⟨p, M, hsc, fun _ _ _ hv ↦
      (Option.some.inj hv).symm⟩, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · exact ⟨_, rfl, (hM n).1 x hx⟩
    · exact ⟨_, rfl, (hM n).2 x hx⟩

/-- `1D ⊆ 1U`. -/
lemma Class1D_subset_Class1U {Sym : Type*} : Class1D Sym ⊆ Class1U Sym := by
  intro L hL
  rcases hL with ⟨p, M, hsc, hdet⟩
  rw [mem_Class1U_iff_oneNFA]
  exact ⟨p, M, hsc, fun n ↦ ⟨(hdet n).2.1, fun x hx ↦ ((hdet n).solves).2 x hx⟩⟩

/-- `1U ⊆ 1N`. -/
lemma Class1U_subset_Class1N {Sym : Type*} : Class1U Sym ⊆ Class1N Sym := by
  rintro L ⟨F, hF, hL⟩
  exact ⟨F, hF, fun n ↦ ⟨fun x hx ↦ ⟨1, (hL n).1 x hx, by omega⟩, (hL n).2⟩⟩

/-- `1D` is closed under complementation. -/
lemma Class1D_eq_coClass_Class1D {Sym : Type*} : Class1D Sym = coClass (Class1D Sym) := by
  have hsub : ∀ {L : PromiseFamily Sym}, L ∈ Class1D Sym → coFamily L ∈ Class1D Sym := by
    rintro L ⟨p, M, hsc, hdet⟩
    refine ⟨p, fun n ↦ (M n).flip, fun n ↦ by simpa using hsc n, fun n ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro q hqa hqr a
      exact (hdet n).1 q hqr hqa a
    · intro x hx
      simpa [OneNFA.acceptCount_flip] using (hdet n).2.2 x hx
    · intro x hx
      simpa [OneNFA.rejectCount_flip] using (hdet n).2.1 x hx
  ext L
  exact ⟨fun h ↦ hsub h, fun h ↦ by simpa [coClass] using hsub h⟩

/-- `1t1DPD ⊆ 1DPD`. -/
lemma Class1t1DPD_subset_Class1DPD {Sym : Type*} : Class1t1DPD Sym ⊆ Class1DPD Sym := by
  rintro L ⟨p, M, hsc, hdet, _, hsol⟩
  exact ⟨p, M, hsc, hdet, hsol⟩

/-- `1DPD ⊆ 1NPD`. -/
lemma Class1DPD_subset_Class1NPD {Sym : Type*} : Class1DPD Sym ⊆ Class1NPD Sym := by
  rintro L ⟨p, M, hsc, _, hsol⟩
  exact ⟨p, M, hsc, hsol⟩

end Papers.arxiv_2310_18965
