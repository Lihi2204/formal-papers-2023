module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Mittal, Karthik Mittal, "Determining
   Smallest Path Size of Multiplication Transducers Without a Restricted Digit Set",
   arXiv:2306.14904, https://arxiv.org/abs/2306.14904. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Transducers.Transducer
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplication Transducers: Definitions and Core API

This module defines the base-`b` multiplication transducer `T_{m, b}` from Section 1.1
(Equations (2)–(5)) of Aditya Mittal and Karthik Mittal, *"Determining Smallest Path Size of
Multiplication Transducers Without a Restricted Digit Set"* (`arXiv:2306.14904`), built on
`Cslib.LTS`, `Cslib.Automata.Transducer`, `Digraph`, and `Nat.ofDigits`.

## Main definitions

* `Papers.arxiv_2306_14904.MulTransducer`: a base-`b` multiplication transducer `T_{m, b}`
  with multiplier `m = T.multiplier`, carry states `Fin T.multiplier`, and read/write digits
  `Fin b`.
* `Papers.arxiv_2306_14904.MulTransducer.toLTS`: the labelled transition system (`Cslib.LTS`)
  on carry states `Fin T.multiplier` with `(read, write) : Fin b × Fin b` edge labels.
* `Papers.arxiv_2306_14904.MulTransducer.toDigraph`: the underlying directed graph (`Digraph`)
  on carry states `Fin T.multiplier`.
* `Papers.arxiv_2306_14904.MulTransducer.IsClosedWalk`,
  `Papers.arxiv_2306_14904.MulTransducer.IsClosedLoop`, and
  `Papers.arxiv_2306_14904.MulTransducer.IsNonzeroReadLoop`: closed loops starting and ending
  at carry state `0`.
* `Papers.arxiv_2306_14904.MulTransducer.minClosedLoopLength` and
  `Papers.arxiv_2306_14904.MulTransducer.minNonzeroReadLoopLength`: minimum carry-path lengths.
* `Papers.arxiv_2306_14904.canonicalCarry`: the recursive carry sequence of Conjecture 1
  (`c₀ = 0`, `c₁ = ⌊m / b⌋`, `c_{i+1} = ⌊c_i / b⌋`).

## Main results

* `Papers.arxiv_2306_14904.MulTransducer.mtr_iff_runCarry_writeDigits`: exact equivalence
  between multi-step transitions in `toLTS` and deterministic runs.
* `Papers.arxiv_2306_14904.MulTransducer.isChain_iff_exists_carryPath`: exact equivalence
  between directed walks in `toDigraph` and transducer carry paths.
* `Papers.arxiv_2306_14904.MulTransducer.ofDigits_writeDigits_add` and
  `Papers.arxiv_2306_14904.MulTransducer.translates_ofDigits_eq`: fundamental base-`b`
  multiplication correctness of `T_{m, b}`.
-/

public section

namespace Papers.arxiv_2306_14904

/-- A base-`b` multiplication transducer `T_{m, b}` for multiplier `m = multiplier` and base `b`
(Section 1.1, Equations (3)–(5)). Carry states are `Fin multiplier` (`{0, …, m - 1}`) and
read/write digits are `Fin b` (`{0, …, b - 1}`). -/
@[ext]
public structure MulTransducer (b : ℕ) where
  /-- The multiplier `m` of `T_{m, b}`. -/
  multiplier : ℕ
  /-- Multiplier positivity, ensuring carry state `0 : Fin multiplier` exists. -/
  hm : 0 < multiplier
  /-- Base positivity, ensuring digits `Fin b` are nonempty and division by `b` is
  non-degenerate. -/
  hb : 0 < b

namespace MulTransducer

variable {b : ℕ}

/-- The initial/terminal zero carry state `0 : Fin T.multiplier` of `T_{m, b}`. -/
public def zeroState (T : MulTransducer b) : Fin T.multiplier :=
  ⟨0, T.hm⟩

@[simp]
public theorem val_zeroState (T : MulTransducer b) : T.zeroState.val = 0 := by
  rfl

/-- The step total `t_i = r_i * m + c_i` (Equation (3)). -/
public def total (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) : ℕ :=
  r.val * T.multiplier + c.val

public theorem total_eq (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    T.total c r = r.val * T.multiplier + c.val := by
  rfl

/-- Bound `t_i < b * m` ensuring the next carry `⌊t_i / b⌋` stays in `{0, …, m - 1}`. -/
public theorem total_lt_mul (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    T.total c r < b * T.multiplier := by
  have hr : r.val + 1 ≤ b := r.isLt
  have hc : c.val < T.multiplier := c.isLt
  have h1 : (r.val + 1) * T.multiplier ≤ b * T.multiplier := Nat.mul_le_mul_right T.multiplier hr
  dsimp [total]
  linarith

/-- The carry-over transition `c_{i+1} = ⌊(r_i * m + c_i) / b⌋` (Equation (4)). -/
public def nextCarry (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) : Fin T.multiplier :=
  ⟨T.total c r / b, Nat.div_lt_of_lt_mul (T.total_lt_mul c r)⟩

/-- The write-digit output `w_i = (r_i * m + c_i) mod b` (Equation (4)). -/
public def writeDigit (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) : Fin b :=
  ⟨T.total c r % b, Nat.mod_lt _ T.hb⟩

@[simp]
public theorem val_nextCarry (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    (T.nextCarry c r).val = (r.val * T.multiplier + c.val) / b := by
  rfl

@[simp]
public theorem val_writeDigit (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    (T.writeDigit c r).val = (r.val * T.multiplier + c.val) % b := by
  rfl

/-- Step identity `r_i * m + c_i = b * c_{i+1} + w_i` (Equation (3)/(5)). -/
public theorem step_identity (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    r.val * T.multiplier + c.val = b * (T.nextCarry c r).val + (T.writeDigit c r).val :=
  (Nat.div_add_mod (r.val * T.multiplier + c.val) b).symm

/-- Uniqueness of the carry-over and write digit from Equation (5):
`r * m + c = b * c' + w` holds if and only if `c' = nextCarry c r` and `w = writeDigit c r`. -/
public theorem step_equation_iff (T : MulTransducer b) (c c' : Fin T.multiplier) (r w : Fin b) :
    r.val * T.multiplier + c.val = b * c'.val + w.val ↔
      c' = T.nextCarry c r ∧ w = T.writeDigit c r := by
  constructor
  · intro h
    have hq : c'.val = (r.val * T.multiplier + c.val) / b := by
      have hdiv : (b * c'.val + w.val) / b = c'.val := by
        rw [Nat.mul_add_div T.hb, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
      rw [h, hdiv]
    have hmod : w.val = (r.val * T.multiplier + c.val) % b := by
      have hm' : (b * c'.val + w.val) % b = w.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
      rw [h, hm']
    exact ⟨Fin.ext hq, Fin.ext hmod⟩
  · rintro ⟨rfl, rfl⟩
    exact T.step_identity c r

/-- The labelled transition system (`Cslib.LTS`) of `T_{m, b}` on carry states `Fin T.multiplier`
with labels `(r, w) : Fin b × Fin b` (Section 1.1, Figure 1). -/
public def toLTS (T : MulTransducer b) : Cslib.LTS (Fin T.multiplier) (Fin b × Fin b) where
  Tr c rw c' := rw.1.val * T.multiplier + c.val = b * c'.val + rw.2.val

public theorem toLTS_tr_iff (T : MulTransducer b) (c c' : Fin T.multiplier) (r w : Fin b) :
    T.toLTS.Tr c (r, w) c' ↔ c' = T.nextCarry c r ∧ w = T.writeDigit c r :=
  T.step_equation_iff c c' r w

public theorem toLTS_tr_step (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    T.toLTS.Tr c (r, T.writeDigit c r) (T.nextCarry c r) :=
  (T.toLTS_tr_iff c (T.nextCarry c r) r (T.writeDigit c r)).2 ⟨rfl, rfl⟩

/-- The underlying directed graph (`Digraph`) of `T_{m, b}` on carry states `Fin T.multiplier`
(Section 2.2.1), with an edge `c → c'` iff some read digit transitions `c` to `c'`. -/
public def toDigraph (T : MulTransducer b) : Digraph (Fin T.multiplier) where
  Adj c c' := T.toLTS.UnlabelledTr c c'

public theorem toDigraph_adj_iff (T : MulTransducer b) (c c' : Fin T.multiplier) :
    T.toDigraph.Adj c c' ↔ ∃ r : Fin b, c' = T.nextCarry c r := by
  constructor
  · rintro ⟨⟨r, w⟩, h⟩
    exact ⟨r, ((T.toLTS_tr_iff c c' r w).1 h).1⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(r, T.writeDigit c r), T.toLTS_tr_step c r⟩

public theorem toDigraph_adj_nextCarry (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b) :
    T.toDigraph.Adj c (T.nextCarry c r) :=
  (T.toDigraph_adj_iff c (T.nextCarry c r)).2 ⟨r, rfl⟩

/-- Final carry state after processing least-significant-first read digits `rs` from `c₀`. -/
public def runCarry (T : MulTransducer b) : Fin T.multiplier → List (Fin b) → Fin T.multiplier
  | c, [] => c
  | c, r :: rs => T.runCarry (T.nextCarry c r) rs

@[simp]
public theorem runCarry_nil (T : MulTransducer b) (c : Fin T.multiplier) :
    T.runCarry c [] = c := by
  rfl

@[simp]
public theorem runCarry_cons (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b)
    (rs : List (Fin b)) :
    T.runCarry c (r :: rs) = T.runCarry (T.nextCarry c r) rs := by
  rfl

public theorem runCarry_append (T : MulTransducer b) (c : Fin T.multiplier)
    (rs₁ rs₂ : List (Fin b)) :
    T.runCarry c (rs₁ ++ rs₂) = T.runCarry (T.runCarry c rs₁) rs₂ := by
  induction rs₁ generalizing c with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Sequence of carry states `[c₀, c₁, …, c_k]` visited when reading `rs` from `c₀`. -/
public def carryPath (T : MulTransducer b) :
    Fin T.multiplier → List (Fin b) → List (Fin T.multiplier)
  | c, [] => [c]
  | c, r :: rs => c :: T.carryPath (T.nextCarry c r) rs

@[simp]
public theorem carryPath_nil (T : MulTransducer b) (c : Fin T.multiplier) :
    T.carryPath c [] = [c] := by
  rfl

@[simp]
public theorem carryPath_cons (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b)
    (rs : List (Fin b)) :
    T.carryPath c (r :: rs) = c :: T.carryPath (T.nextCarry c r) rs := by
  rfl

@[simp]
public theorem length_carryPath (T : MulTransducer b) (c : Fin T.multiplier) (rs : List (Fin b)) :
    (T.carryPath c rs).length = rs.length + 1 := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => simp [ih]

@[simp]
public theorem head?_carryPath (T : MulTransducer b) (c : Fin T.multiplier) (rs : List (Fin b)) :
    (T.carryPath c rs).head? = some c := by
  cases rs <;> rfl

@[simp]
public theorem getLast?_carryPath (T : MulTransducer b) (c : Fin T.multiplier)
    (rs : List (Fin b)) :
    (T.carryPath c rs).getLast? = some (T.runCarry c rs) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    have hne : T.carryPath (T.nextCarry c r) rs ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
    rw [carryPath_cons, List.getLast?_cons_of_ne_nil hne, ih]
    rfl

public theorem isChain_carryPath (T : MulTransducer b) (c : Fin T.multiplier) (rs : List (Fin b)) :
    (T.carryPath c rs).IsChain T.toDigraph.Adj := by
  induction rs generalizing c with
  | nil => simp
  | cons r rs ih =>
    rw [carryPath_cons]
    cases rs with
    | nil =>
      simp [T.toDigraph_adj_nextCarry c r]
    | cons r' rs' =>
      rw [carryPath_cons, List.isChain_cons_cons]
      exact ⟨T.toDigraph_adj_nextCarry c r, ih (T.nextCarry c r)⟩

/-- Exact correspondence between directed walks in `T.toDigraph` and deterministic transducer
carry paths `T.carryPath`. -/
public theorem isChain_iff_exists_carryPath (T : MulTransducer b) (c₀ : Fin T.multiplier)
    (cs : List (Fin T.multiplier)) :
    cs.head? = some c₀ ∧ cs.IsChain T.toDigraph.Adj ↔
      ∃ rs : List (Fin b), cs = T.carryPath c₀ rs := by
  constructor
  · rintro ⟨hhead, hchain⟩
    induction cs generalizing c₀ with
    | nil => simp at hhead
    | cons c rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil => exact ⟨[], rfl⟩
      | cons c₁ tail =>
        rw [List.isChain_cons_cons] at hchain
        rcases (T.toDigraph_adj_iff c c₁).1 hchain.1 with ⟨r, rfl⟩
        rcases ih (T.nextCarry c r) rfl hchain.2 with ⟨rs, hrs⟩
        exact ⟨r :: rs, by rw [carryPath_cons, hrs]⟩
  · rintro ⟨rs, rfl⟩
    exact ⟨T.head?_carryPath c₀ rs, T.isChain_carryPath c₀ rs⟩

/-- Sequence of least-significant-first write digits `[w₀, …, w_{k-1}]` emitted from `c₀`. -/
public def writeDigits (T : MulTransducer b) : Fin T.multiplier → List (Fin b) → List (Fin b)
  | _, [] => []
  | c, r :: rs => T.writeDigit c r :: T.writeDigits (T.nextCarry c r) rs

@[simp]
public theorem writeDigits_nil (T : MulTransducer b) (c : Fin T.multiplier) :
    T.writeDigits c [] = [] := by
  rfl

@[simp]
public theorem writeDigits_cons (T : MulTransducer b) (c : Fin T.multiplier) (r : Fin b)
    (rs : List (Fin b)) :
    T.writeDigits c (r :: rs) = T.writeDigit c r :: T.writeDigits (T.nextCarry c r) rs := by
  rfl

@[simp]
public theorem length_writeDigits (T : MulTransducer b) (c : Fin T.multiplier)
    (rs : List (Fin b)) :
    (T.writeDigits c rs).length = rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Exact equivalence between multi-step transitions in `T.toLTS` and `writeDigits`/`runCarry`. -/
public theorem mtr_iff_runCarry_writeDigits (T : MulTransducer b) (c₀ c : Fin T.multiplier)
    (rs ws : List (Fin b)) (hlen : rs.length = ws.length) :
    T.toLTS.MTr c₀ (rs.zip ws) c ↔ ws = T.writeDigits c₀ rs ∧ c = T.runCarry c₀ rs := by
  induction rs generalizing c₀ ws with
  | nil =>
    cases ws with
    | nil => simp [Cslib.LTS.MTr.nil_iff, eq_comm]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.zip_cons_cons, Cslib.LTS.MTr.cons_iff]
      constructor
      · rintro ⟨c₁, htr, hmtr⟩
        rcases (T.toLTS_tr_iff c₀ c₁ r w).1 htr with ⟨rfl, rfl⟩
        rcases (ih (T.nextCarry c₀ r) ws hlen).1 hmtr with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨hws, rfl⟩
        simp only [writeDigits_cons, List.cons.injEq] at hws
        rcases hws with ⟨rfl, rfl⟩
        exact ⟨T.nextCarry c₀ r, T.toLTS_tr_step c₀ r,
          (ih (T.nextCarry c₀ r) (T.writeDigits (T.nextCarry c₀ r) rs)
            (T.length_writeDigits _ _).symm).2 ⟨rfl, rfl⟩⟩

/-- `Cslib.Automata.Transducer` instance for `T_{m, b}`: `rs` is translated to `ws` when
processing `rs` from carry state `0` emits `ws` and returns to carry state `0`. -/
public instance instCslibTransducer :
    Cslib.Automata.Transducer (MulTransducer b) (Fin b) (Fin b) where
  Translates T rs ws := rs.length = ws.length ∧ T.toLTS.MTr T.zeroState (rs.zip ws) T.zeroState

public theorem translates_iff (T : MulTransducer b) (rs ws : List (Fin b)) :
    Cslib.Automata.Transducer.Translates T rs ws ↔
      ws = T.writeDigits T.zeroState rs ∧ T.runCarry T.zeroState rs = T.zeroState := by
  change rs.length = ws.length ∧ T.toLTS.MTr T.zeroState (rs.zip ws) T.zeroState ↔ _
  constructor
  · rintro ⟨hlen, hmtr⟩
    rcases (T.mtr_iff_runCarry_writeDigits T.zeroState T.zeroState rs ws hlen).1 hmtr with
      ⟨hws, hrc⟩
    exact ⟨hws, hrc.symm⟩
  · rintro ⟨rfl, hrc⟩
    have hlen : rs.length = (T.writeDigits T.zeroState rs).length :=
      (T.length_writeDigits T.zeroState rs).symm
    exact ⟨hlen,
      (T.mtr_iff_runCarry_writeDigits T.zeroState T.zeroState rs _ hlen).2 ⟨rfl, hrc.symm⟩⟩

/-- Fundamental base-`b` multiplication invariant (Equations (2)–(3)):
`ofDigits b ws + c_k * b ^ k = c₀ + m * ofDigits b rs`. -/
public theorem ofDigits_writeDigits_add (T : MulTransducer b) (c₀ : Fin T.multiplier)
    (rs : List (Fin b)) :
    Nat.ofDigits b ((T.writeDigits c₀ rs).map Fin.val) +
        (T.runCarry c₀ rs).val * b ^ rs.length =
      c₀.val + T.multiplier * Nat.ofDigits b (rs.map Fin.val) := by
  induction rs generalizing c₀ with
  | nil => simp
  | cons r rs ih =>
    simp only [writeDigits_cons, runCarry_cons, List.map_cons, Nat.ofDigits_cons,
      List.length_cons, pow_succ']
    have hih := ih (T.nextCarry c₀ r)
    have hstep := T.step_identity c₀ r
    calc
      (T.writeDigit c₀ r).val + b * Nat.ofDigits b ((T.writeDigits (T.nextCarry c₀ r) rs).map
            Fin.val) + (T.runCarry (T.nextCarry c₀ r) rs).val * (b * b ^ rs.length)
          = (T.writeDigit c₀ r).val +
              b * (Nat.ofDigits b ((T.writeDigits (T.nextCarry c₀ r) rs).map Fin.val) +
                (T.runCarry (T.nextCarry c₀ r) rs).val * b ^ rs.length) := by ring
      _ = (T.writeDigit c₀ r).val +
            b * ((T.nextCarry c₀ r).val + T.multiplier * Nat.ofDigits b (rs.map Fin.val)) := by
          rw [hih]
      _ = (b * (T.nextCarry c₀ r).val + (T.writeDigit c₀ r).val) +
            b * T.multiplier * Nat.ofDigits b (rs.map Fin.val) := by ring
      _ = (r.val * T.multiplier + c₀.val) +
            b * T.multiplier * Nat.ofDigits b (rs.map Fin.val) := by rw [← hstep]
      _ = c₀.val + T.multiplier * (r.val + b * Nat.ofDigits b (rs.map Fin.val)) := by ring

/-- Base-`b` multiplication correctness on closed runs starting and ending at carry `0`. -/
public theorem ofDigits_writeDigits_eq_mul (T : MulTransducer b) {rs : List (Fin b)}
    (h : T.runCarry T.zeroState rs = T.zeroState) :
    Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val) =
      T.multiplier * Nat.ofDigits b (rs.map Fin.val) := by
  have key := T.ofDigits_writeDigits_add T.zeroState rs
  rw [h, val_zeroState] at key
  simpa using key

/-- Correctness of `T_{m, b}` as a `Cslib.Automata.Transducer`: any translated pair `(rs, ws)`
satisfies `w = m * r` in base `b`. -/
public theorem translates_ofDigits_eq (T : MulTransducer b) {rs ws : List (Fin b)}
    (h : Cslib.Automata.Transducer.Translates T rs ws) :
    Nat.ofDigits b (ws.map Fin.val) = T.multiplier * Nat.ofDigits b (rs.map Fin.val) := by
  rcases (T.translates_iff rs ws).1 h with ⟨rfl, hrc⟩
  exact T.ofDigits_writeDigits_eq_mul hrc

/-- A nontrivial closed walk in `T_{m, b}` starting and ending at carry `0` and visiting at least
one nonzero carry state (`main.tex:273`). -/
public def IsClosedWalk (T : MulTransducer b) (cs : List (Fin T.multiplier)) : Prop :=
  cs.head? = some T.zeroState ∧
  cs.getLast? = some T.zeroState ∧
  cs.IsChain T.toDigraph.Adj ∧
  ∃ c ∈ cs, c ≠ T.zeroState

public theorem isClosedWalk_iff (T : MulTransducer b) (cs : List (Fin T.multiplier)) :
    T.IsClosedWalk cs ↔
      cs.head? = some T.zeroState ∧
      cs.getLast? = some T.zeroState ∧
      cs.IsChain T.toDigraph.Adj ∧
      ∃ c ∈ cs, c ≠ T.zeroState := by
  rfl

public theorem IsClosedWalk.head?_eq {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedWalk cs) : cs.head? = some T.zeroState :=
  h.1

public theorem IsClosedWalk.getLast?_eq {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedWalk cs) : cs.getLast? = some T.zeroState :=
  h.2.1

public theorem IsClosedWalk.isChain {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedWalk cs) : cs.IsChain T.toDigraph.Adj :=
  h.2.2.1

public theorem IsClosedWalk.exists_ne_zero {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedWalk cs) : ∃ c ∈ cs, c ≠ T.zeroState :=
  h.2.2.2

/-- A simple closed loop in `T_{m, b}` starting and ending at carry `0`, visiting at least one
nonzero carry state (`main.tex:273`), with all states distinct except the shared start/end `0`
(`main.tex:56`). -/
public def IsClosedLoop (T : MulTransducer b) (cs : List (Fin T.multiplier)) : Prop :=
  T.IsClosedWalk cs ∧ cs.dropLast.Nodup

public theorem isClosedLoop_iff (T : MulTransducer b) (cs : List (Fin T.multiplier)) :
    T.IsClosedLoop cs ↔ T.IsClosedWalk cs ∧ cs.dropLast.Nodup := by
  rfl

public theorem IsClosedLoop.toWalk {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedLoop cs) : T.IsClosedWalk cs :=
  h.1

public theorem IsClosedLoop.dropLast_nodup {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedLoop cs) : cs.dropLast.Nodup :=
  h.2

/-- A closed run from carry `0` to carry `0` with nonzero read value (`r ≠ 0`). This coincides
with `IsClosedWalk` when `b ≤ m`, and additionally permits the 1-step self-loop `0 → 0` with
`r = 1` when `1 ≤ m < b`. -/
public def IsNonzeroReadLoop (T : MulTransducer b) (rs : List (Fin b)) : Prop :=
  T.runCarry T.zeroState rs = T.zeroState ∧ ∃ r ∈ rs, r.val ≠ 0

public theorem isNonzeroReadLoop_iff (T : MulTransducer b) (rs : List (Fin b)) :
    T.IsNonzeroReadLoop rs ↔ T.runCarry T.zeroState rs = T.zeroState ∧ ∃ r ∈ rs, r.val ≠ 0 := by
  rfl

public theorem IsNonzeroReadLoop.runCarry_eq {T : MulTransducer b} {rs : List (Fin b)}
    (h : T.IsNonzeroReadLoop rs) : T.runCarry T.zeroState rs = T.zeroState :=
  h.1

public theorem IsNonzeroReadLoop.exists_ne_zero {T : MulTransducer b} {rs : List (Fin b)}
    (h : T.IsNonzeroReadLoop rs) : ∃ r ∈ rs, r.val ≠ 0 :=
  h.2

/-- Minimum number of carry states in a simple closed loop (`IsClosedLoop`) starting and ending
at `0` in `T_{m, b}`. -/
public noncomputable def minClosedLoopLength (T : MulTransducer b) : ℕ :=
  sInf { k : ℕ | ∃ cs, T.IsClosedLoop cs ∧ cs.length = k }

public theorem minClosedLoopLength_le {T : MulTransducer b} {cs : List (Fin T.multiplier)}
    (h : T.IsClosedLoop cs) : T.minClosedLoopLength ≤ cs.length :=
  Nat.sInf_le ⟨cs, h, rfl⟩

public theorem le_minClosedLoopLength {T : MulTransducer b} {k : ℕ}
    (hne : ∃ cs, T.IsClosedLoop cs) (hle : ∀ cs, T.IsClosedLoop cs → k ≤ cs.length) :
    k ≤ T.minClosedLoopLength := by
  unfold minClosedLoopLength
  rcases hne with ⟨cs₀, hcs₀⟩
  apply le_csInf
  · exact ⟨cs₀.length, cs₀, hcs₀, rfl⟩
  · rintro n ⟨cs, hcs, rfl⟩
    exact hle cs hcs

public theorem minClosedLoopLength_eq_sInf (T : MulTransducer b) :
    T.minClosedLoopLength = sInf { k : ℕ | ∃ cs, T.IsClosedLoop cs ∧ cs.length = k } := by
  rfl

/-- Minimum number of carry states `rs.length + 1` in a nonzero-read closed run
(`IsNonzeroReadLoop`) starting and ending at `0` in `T_{m, b}`. -/
public noncomputable def minNonzeroReadLoopLength (T : MulTransducer b) : ℕ :=
  sInf { k : ℕ | ∃ rs, T.IsNonzeroReadLoop rs ∧ rs.length + 1 = k }

public theorem minNonzeroReadLoopLength_le {T : MulTransducer b} {rs : List (Fin b)}
    (h : T.IsNonzeroReadLoop rs) : T.minNonzeroReadLoopLength ≤ rs.length + 1 :=
  Nat.sInf_le ⟨rs, h, rfl⟩

public theorem le_minNonzeroReadLoopLength {T : MulTransducer b} {k : ℕ}
    (hne : ∃ rs, T.IsNonzeroReadLoop rs) (hle : ∀ rs, T.IsNonzeroReadLoop rs → k ≤ rs.length + 1) :
    k ≤ T.minNonzeroReadLoopLength := by
  unfold minNonzeroReadLoopLength
  rcases hne with ⟨rs₀, hrs₀⟩
  apply le_csInf
  · exact ⟨rs₀.length + 1, rs₀, hrs₀, rfl⟩
  · rintro n ⟨rs, hrs, rfl⟩
    exact hle rs hrs

end MulTransducer

/-- The recursive carry sequence of Conjecture 1 (`main.tex:254-259`):
`c₀ = 0`, `c₁ = ⌊m / b⌋`, and `c_i = ⌊c_{i-1} / b⌋` for `i ≥ 2`. -/
public def canonicalCarry (m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => m / b
  | i + 2 => canonicalCarry m b (i + 1) / b

@[simp]
public theorem canonicalCarry_zero (m b : ℕ) : canonicalCarry m b 0 = 0 := by
  rfl

@[simp]
public theorem canonicalCarry_one (m b : ℕ) : canonicalCarry m b 1 = m / b := by
  rfl

@[simp]
public theorem canonicalCarry_add_two (m b i : ℕ) :
    canonicalCarry m b (i + 2) = canonicalCarry m b (i + 1) / b := by
  rfl

/-- Closed form of the Conjecture 1 carry sequence: `c_{i+1} = ⌊m / b^{i+1}⌋`. -/
public theorem canonicalCarry_succ (m b i : ℕ) :
    canonicalCarry m b (i + 1) = m / b ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [canonicalCarry_add_two, ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- The canonical least-significant-first read-digit input `[1, 0, …, 0]` of length
`Nat.log b T.multiplier + 1` (read value `r = 1`), realizing the Conjecture 1 carry sequence. -/
public def MulTransducer.canonicalReadDigits {b : ℕ} (T : MulTransducer b) (hb : 2 ≤ b) :
    List (Fin b) :=
  ⟨1, by omega⟩ :: List.replicate (Nat.log b T.multiplier) ⟨0, T.hb⟩

public theorem MulTransducer.canonicalReadDigits_eq {b : ℕ} (T : MulTransducer b)
    (hb : 2 ≤ b) :
    T.canonicalReadDigits hb =
      ⟨1, by omega⟩ :: List.replicate (Nat.log b T.multiplier) ⟨0, T.hb⟩ := by
  rfl

@[simp]
public theorem MulTransducer.length_canonicalReadDigits {b : ℕ} (T : MulTransducer b)
    (hb : 2 ≤ b) :
    (T.canonicalReadDigits hb).length = Nat.log b T.multiplier + 1 := by
  simp [canonicalReadDigits]

end Papers.arxiv_2306_14904
