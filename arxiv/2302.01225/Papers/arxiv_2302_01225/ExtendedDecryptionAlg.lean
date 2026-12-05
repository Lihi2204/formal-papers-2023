module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import Papers.arxiv_2302_01225.Extensions
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Extended Partition Algorithm (`arXiv:2302.01225`, Lemma 6)

This module formalizes **Lemma 6 (`lemma:extended_2`, `main.tex:257-278`)** of Jakub Ruszil,
*Asymmetric Cryptosystem Using Careful Synchronization* (`arXiv:2302.01225`): there exists a
polynomial-time algorithm (in `|P|` and `|w|`) that computes the partition of `P` into the sets
`Q_0', Q_1', ..., Q_{|u|}'` from the `{a, b}`-restriction of an extended ciphertext `B` and the
private key `w = a^{m₁} b w'`.

We represent the `{a, b}`-DFA and key as `ExtendedDecryptInput` (`trA`, `trB` encoded in binary via
`encList encNat`, and `word` encoded as raw bits via `encBits`, so the total bit-length is
`O(|P| log |P| + |w|)`), prove that both the representative assignment (`extendedPartitionRepsAlg`)
and explicit partition block list (`extendedPartitionBlocksAlg`) are computable in polynomial time
on a multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime`), and prove exact
1-to-1 correctness against `ExtendedCiphertext.blockSet`.

## Main definitions

* `Papers.arxiv_2302_01225.ExtendedDecryptInput`, `encExtendedDecryptInput`: binary encoding of
  a finite `{a, b}`-DFA and binary private key `w`.
* `Papers.arxiv_2302_01225.extendedPartitionRepsAlg`: computable representative-recovery function
  mapping each state `p ∈ {0, ..., |P| - 1}` to its synchronizing representative `q_l^i`.
* `Papers.arxiv_2302_01225.extendedPartitionBlocksAlg`: computable function outputting the exact
  list of partition blocks `[Q_0', ..., Q_{|u|}']`.
* `Papers.arxiv_2302_01225.encodeExtendedInput`: encoder mapping any finite `ExtendedCiphertext`
  and synchronizing key `w` to `ExtendedDecryptInput`.

## Main results

* `Papers.arxiv_2302_01225.extendedPartitionRepsAlg_polyTime` and
  `Papers.arxiv_2302_01225.extendedPartitionBlocksAlg_polyTime`: multi-tape Turing machine
  polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`).
* `Papers.arxiv_2302_01225.lemma6_extended_partition_correct`: exact functional correctness
  recovering `ExtendedCiphertext.blockSet` (`Q_0', ..., Q_{|u|}'`).
* `Papers.arxiv_2302_01225.lemma6_extended_partition`: combined Lemma 6 (`lemma:extended_2`)
  packaging polynomial-time computability and exact partition recovery.

## References

* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 5.2, Lemma 6 (`main.tex:257-278`).
-/

public section

namespace Papers.arxiv_2302_01225

open Cslib Turing.MultiTapeTM

/-! ### Input Representation and Computable Partition Algorithm -/

/-- Binary-alphabet DFA transition tables (`a` and `b`) paired with a private key word
(`false = a`, `true = b`). -/
@[ext]
structure ExtendedDecryptInput where
  /-- `a`-transition table: `trA[p] = ρ(p, a)`. -/
  trA : List ℕ
  /-- `b`-transition table: `trB[p] = ρ(p, b)`. -/
  trB : List ℕ
  /-- Private key word (`false` for `a`, `true` for `b`). -/
  word : List Bool
  deriving DecidableEq

/-- Bit-string encoding of `ExtendedDecryptInput` using binary state indices (`encList encNat`)
and raw key bits (`encBits`), with total length `O(|P| log |P| + |w|)`. -/
@[expose]
def encExtendedDecryptInput : ExtendedDecryptInput ↪ List Bool where
  toFun inp :=
    encPair (encPair (encList encNat) (encList encNat)) encBits ((inp.trA, inp.trB), inp.word)
  inj' inp₁ inp₂ h := by
    have h1 := (encPair (encPair (encList encNat) (encList encNat)) encBits).injective h
    have h2 : inp₁.trA = inp₂.trA ∧ inp₁.trB = inp₂.trB := Prod.mk.inj (Prod.mk.inj h1).1
    have h3 : inp₁.word = inp₂.word := (Prod.mk.inj h1).2
    exact ExtendedDecryptInput.ext h2.1 h2.2 h3

/-- Evaluate a `{false = a, true = b}` word `w` from state `p` in `(trA, trB)`. -/
@[expose]
def evalBinaryDFA (trA trB : List ℕ) (p : ℕ) (w : List Bool) : ℕ :=
  w.foldl (fun s c => if c then trB.getD s 0 else trA.getD s 0) p

/-- Iterate the `a`-transition function `k` times from state `p`. -/
@[expose]
def iterateA (trA : List ℕ) (k p : ℕ) : ℕ :=
  (fun s => trA.getD s 0)^[k] p

/-- Exact decidable test for whether `p` and `x` lie in the same undirected `a`-component of an
`n = trA.length`-state functional graph: `∃ t < n, a^[t] (a^[n] p) = a^[n] x`. -/
@[expose]
def sameAComponent (trA : List ℕ) (p x : ℕ) : Bool :=
  let n := trA.length
  let pCyc := iterateA trA n p
  let xCyc := iterateA trA n x
  (List.range n).any fun t => decide (iterateA trA t pCyc = xCyc)

/-- Extract the suffix `w'` after the first `b` (`true`) in `w = a^{m₁} b w'`. -/
@[expose]
def wordAfterFirstB (w : List Bool) : List Bool :=
  w.drop (w.idxOf true + 1)

/-- Computable Lemma 6 representative assignment for state `p`: returns `p.w` when `x ↦ x.w` is
constant on `p`'s `a`-cluster, and otherwise identifies the branch destination `d` (`p` if `p` has
an incoming `a`-edge in its cluster, else `p.a`) and returns `(d.b).w'`. -/
@[expose]
def extendedPartitionRepAlg (inp : ExtendedDecryptInput) (p : ℕ) : ℕ :=
  let n := inp.trA.length
  let fp := evalBinaryDFA inp.trA inp.trB p inp.word
  let isConst := (List.range n).all fun x =>
    !(sameAComponent inp.trA p x) || decide (evalBinaryDFA inp.trA inp.trB x inp.word = fp)
  if isConst then
    fp
  else
    let isCenter := (List.range n).any fun x =>
      sameAComponent inp.trA p x && decide (inp.trA.getD x 0 = p)
    let d := if isCenter then p else inp.trA.getD p 0
    evalBinaryDFA inp.trA inp.trB (inp.trB.getD d 0) (wordAfterFirstB inp.word)

/-- Representative list `[rep 0, ..., rep (|P| - 1)]` computed for all states `p < |P|`. -/
@[expose]
def extendedPartitionRepsAlg (inp : ExtendedDecryptInput) : List ℕ :=
  (List.range inp.trA.length).map (extendedPartitionRepAlg inp)

/-- Explicit partition block list `[Q_0', ..., Q_{|u|}']`: groups `{0, ..., |P| - 1}` by their
computed representatives in ascending representative order. -/
@[expose]
def extendedPartitionBlocksAlg (inp : ExtendedDecryptInput) : List (List ℕ) :=
  let n := inp.trA.length
  let reps := extendedPartitionRepsAlg inp
  let distinctReps := (List.range n).filter fun k => reps.any (fun r => decide (r = k))
  distinctReps.map fun r => (List.range n).filter fun p => decide (reps.getD p 0 = r)

/-! ### Polynomial-Time Computability (`Turing.MultiTapeTM.ComputableInPolyTime`) -/

private theorem inp_trA_polyTime :
    ComputableInPolyTime (fun inp : ExtendedDecryptInput => inp.trA)
      encExtendedDecryptInput (encList encNat) := by
  have h1 : ComputableInPolyTime
      (fun inp : ExtendedDecryptInput => ((inp.trA, inp.trB), inp.word))
      encExtendedDecryptInput (encPair (encPair (encList encNat) (encList encNat)) encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encBits).comp h1)

private theorem inp_trB_polyTime :
    ComputableInPolyTime (fun inp : ExtendedDecryptInput => inp.trB)
      encExtendedDecryptInput (encList encNat) := by
  have h1 : ComputableInPolyTime
      (fun inp : ExtendedDecryptInput => ((inp.trA, inp.trB), inp.word))
      encExtendedDecryptInput (encPair (encPair (encList encNat) (encList encNat)) encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encBits).comp h1)

private theorem inp_word_polyTime :
    ComputableInPolyTime (fun inp : ExtendedDecryptInput => inp.word)
      encExtendedDecryptInput encBits := by
  have h1 : ComputableInPolyTime
      (fun inp : ExtendedDecryptInput => ((inp.trA, inp.trB), inp.word))
      encExtendedDecryptInput (encPair (encPair (encList encNat) (encList encNat)) encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encBits).comp h1

private theorem length_encNat_getD_le (l : List ℕ) (i : ℕ) :
    (encNat (l.getD i 0)).length ≤ (encList encNat l).length + (encNat 0).length := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : l[i] ∈ l := List.getElem_mem hi
    have hle := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) l _ hmem
    omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    omega

private theorem evalBinaryDFA_polyTime :
    ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List Bool) × ℕ => evalBinaryDFA q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encBits) encNat) encNat := by
  let encP := encPair (encList encNat) (encList encNat)
  let encIn := encPair (encPair encP encBits) encNat
  have hpar : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List Bool) × ℕ => q.1.1) encIn encP := by fun_prop
  have hlist : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List Bool) × ℕ => q.1.2) encIn encBits := by fun_prop
  have hinit : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List Bool) × ℕ => q.2) encIn encNat := by fun_prop
  have hstep : ComputableInPolyTime
      (fun r : ((List ℕ × List ℕ) × ℕ) × Bool =>
        if r.2 then r.1.1.2.getD r.1.2 0 else r.1.1.1.getD r.1.2 0)
      (encPair (encPair encP encNat) encBool) encNat := by
    have hcond : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × ℕ) × Bool => r.2)
        (encPair (encPair encP encNat) encBool) encBool := by fun_prop
    have hA : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × ℕ) × Bool => r.1.1.1)
        (encPair (encPair encP encNat) encBool) (encList encNat) := by fun_prop
    have hB : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × ℕ) × Bool => r.1.1.2)
        (encPair (encPair encP encNat) encBool) (encList encNat) := by fun_prop
    have hs : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × ℕ) × Bool => r.1.2)
        (encPair (encPair encP encNat) encBool) encNat := by fun_prop
    exact hcond.ite (ComputableInPolyTime.listGetD_binary 0 hB hs)
      (ComputableInPolyTime.listGetD_binary 0 hA hs)
  have hbound : PolyBounded (fun q : ((List ℕ × List ℕ) × List Bool) × ℕ => (encIn q).length)
      (fun q => (encIn q).length + (encNat 0).length) :=
    PolyBounded.self.add (.const _)
  dsimp only [evalBinaryDFA]
  apply ComputableInPolyTime.foldlWith (encA := encBool) (encL := encBits) (encB := encNat)
    (encP := encP) (step := fun p s c => if c then p.2.getD s 0 else p.1.getD s 0)
    hpar hlist hinit hstep hbound
  intro q i _
  have hfoldLe : ∀ (pref : List Bool),
      (encNat (pref.foldl
          (fun s c => if c then q.1.1.2.getD s 0 else q.1.1.1.getD s 0) q.2)).length ≤
        (encNat q.2).length + (encList encNat q.1.1.1).length +
        (encList encNat q.1.1.2).length + (encNat 0).length := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil => simp; omega
    | append_singleton xs c _ =>
      rw [List.foldl_concat]
      cases c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have := length_encNat_getD_le q.1.1.1
          (xs.foldl (fun s c => if c then q.1.1.2.getD s 0 else q.1.1.1.getD s 0) q.2)
        omega
      | true =>
        simp only [↓reduceIte]
        have := length_encNat_getD_le q.1.1.2
          (xs.foldl (fun s c => if c then q.1.1.2.getD s 0 else q.1.1.1.getD s 0) q.2)
        omega
  have hlenIn : (encNat q.2).length + (encList encNat q.1.1.1).length +
      (encList encNat q.1.1.2).length ≤ (encIn q).length := by
    simp only [encIn, encP, length_encPair]
    omega
  exact (hfoldLe (q.1.2.take i)).trans (by omega)

private theorem iterateA_polyTime :
    ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ => iterateA q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) encUnary) encNat) encNat := by
  let encIn := encPair (encPair (encList encNat) encUnary) encNat
  have hpar : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1) encIn (encList encNat) := by
    fun_prop
  have hcnt : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2) encIn encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2) encIn encNat := by
    fun_prop
  have hstep : ComputableInPolyTime (fun r : List ℕ × ℕ => r.1.getD r.2 0)
      (encPair (encList encNat) encNat) encNat :=
    ComputableInPolyTime.listGetD_binary 0 (by fun_prop) (by fun_prop)
  have hbound : PolyBounded (fun q : (List ℕ × ℕ) × ℕ => (encIn q).length)
      (fun q => (encIn q).length + (encNat 0).length) :=
    PolyBounded.self.add (.const _)
  dsimp only [iterateA]
  apply ComputableInPolyTime.iterateWith (encState := encNat) (encPar := encList encNat)
    (step := fun trA s => trA.getD s 0) hpar hcnt hinit hstep hbound
  intro q i _
  have hlenIn : (encNat q.2).length + (encList encNat q.1.1).length ≤ (encIn q).length := by
    simp only [encIn, length_encPair]
    omega
  cases i with
  | zero => simp only [Function.iterate_zero, id_eq]; omega
  | succ i =>
    rw [Function.iterate_succ_apply']
    have := length_encNat_getD_le q.1.1 ((fun s => q.1.1.getD s 0)^[i] q.2)
    omega

private theorem sameAComponent_polyTime :
    ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ => sameAComponent q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) encNat) encNat) encBool := by
  let encIn := encPair (encPair (encList encNat) encNat) encNat
  have htrA : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1) encIn (encList encNat) := by
    fun_prop
  have hp : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2) encIn encNat := by fun_prop
  have hx : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2) encIn encNat := by fun_prop
  have hn : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp htrA
  have hpCyc : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ => iterateA q.1.1 q.1.1.length q.1.2) encIn encNat :=
    iterateA_polyTime.comp ((htrA.prod hn).prod hp)
  have hxCyc : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × ℕ => iterateA q.1.1 q.1.1.length q.2) encIn encNat :=
    iterateA_polyTime.comp ((htrA.prod hn).prod hx)
  dsimp only [sameAComponent]
  apply ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hn)
  have hq : ComputableInPolyTime
      (fun y : ((List ℕ × ℕ) × ℕ) × ℕ => y.1) (encPair encIn encUnary) encIn := by fun_prop
  have ht : ComputableInPolyTime
      (fun y : ((List ℕ × ℕ) × ℕ) × ℕ => y.2) (encPair encIn encUnary) encUnary := by fun_prop
  have hiter : ComputableInPolyTime
      (fun y : ((List ℕ × ℕ) × ℕ) × ℕ =>
        iterateA y.1.1.1 y.2 (iterateA y.1.1.1 y.1.1.1.length y.1.1.2))
      (encPair encIn encUnary) encNat :=
    iterateA_polyTime.comp (((htrA.comp hq).prod ht).prod (hpCyc.comp hq))
  exact hiter.decide_eq' (hxCyc.comp hq)

private theorem wordAfterFirstB_polyTime :
    ComputableInPolyTime wordAfterFirstB encBits encBits := by
  have htoList : ComputableInPolyTime (fun w : List Bool => w) encBits (encList encBool) :=
    (bits_encList_polyTime encBool).1
  have hidx : ComputableInPolyTime (fun w : List Bool => w.idxOf true) encBits encUnary :=
    ComputableInPolyTime.idxOfWithInput htoList (.const true)
  have hcnt : ComputableInPolyTime (fun w : List Bool => w.idxOf true + 1) encBits encUnary :=
    .unary_add' hidx (.const 1)
  exact ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' hcnt

private theorem extendedPartitionRepAlg_polyTime :
    ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ => extendedPartitionRepAlg q.1 q.2)
      (encPair encExtendedDecryptInput encUnary) encNat := by
  let encIn := encPair encExtendedDecryptInput encUnary
  have hinp : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1)
      encIn encExtendedDecryptInput := by fun_prop
  have hpU : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.2) encIn encUnary := by
    fun_prop
  have hpN : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.2) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hpU
  have htrA : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1.trA)
      encIn (encList encNat) := inp_trA_polyTime.comp hinp
  have htrB : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1.trB)
      encIn (encList encNat) := inp_trB_polyTime.comp hinp
  have hword : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1.word)
      encIn encBits := inp_word_polyTime.comp hinp
  have hn : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1.trA.length)
      encIn encUnary := (ComputableInPolyTime.length_list encNat).comp htrA
  have hfp : ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ => evalBinaryDFA q.1.trA q.1.trB q.2 q.1.word)
      encIn encNat :=
    evalBinaryDFA_polyTime.comp (((htrA.prod htrB).prod hword).prod hpN)
  have hisConst : ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ =>
        (List.range q.1.trA.length).all fun x =>
          !(sameAComponent q.1.trA q.2 x) ||
            decide (evalBinaryDFA q.1.trA q.1.trB x q.1.word =
              evalBinaryDFA q.1.trA q.1.trB q.2 q.1.word))
      encIn encBool := by
    apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hn)
    have hq : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.1) (encPair encIn encUnary) encIn := by
      fun_prop
    have hxN : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.2) (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hsc : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => sameAComponent y.1.1.trA y.1.2 y.2)
        (encPair encIn encUnary) encBool :=
      sameAComponent_polyTime.comp (((htrA.comp hq).prod (hpN.comp hq)).prod hxN)
    have hfx : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ =>
          evalBinaryDFA y.1.1.trA y.1.1.trB y.2 y.1.1.word)
        (encPair encIn encUnary) encNat :=
      evalBinaryDFA_polyTime.comp
        ((((htrA.comp hq).prod (htrB.comp hq)).prod (hword.comp hq)).prod hxN)
    exact (ComputableInPolyTime.bool_not.comp hsc).bool_or' (hfx.decide_eq' (hfp.comp hq))
  have hisCenter : ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ =>
        (List.range q.1.trA.length).any fun x =>
          sameAComponent q.1.trA q.2 x && decide (q.1.trA.getD x 0 = q.2))
      encIn encBool := by
    apply ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hn)
    have hq : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.1) (encPair encIn encUnary) encIn := by
      fun_prop
    have hxN : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.2) (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hsc : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => sameAComponent y.1.1.trA y.1.2 y.2)
        (encPair encIn encUnary) encBool :=
      sameAComponent_polyTime.comp (((htrA.comp hq).prod (hpN.comp hq)).prod hxN)
    have hstep : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.1.1.trA.getD y.2 0)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.listGetD_binary 0 (htrA.comp hq) hxN
    exact hsc.bool_and' (hstep.decide_eq' (hpN.comp hq))
  have hd : ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ =>
        if ((List.range q.1.trA.length).any fun x =>
            sameAComponent q.1.trA q.2 x && decide (q.1.trA.getD x 0 = q.2)) then
          q.2
        else q.1.trA.getD q.2 0)
      encIn encNat :=
    hisCenter.ite hpN (ComputableInPolyTime.listGetD_binary 0 htrA hpN)
  have hbranchVal : ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ =>
        evalBinaryDFA q.1.trA q.1.trB
          (q.1.trB.getD
            (if ((List.range q.1.trA.length).any fun x =>
                sameAComponent q.1.trA q.2 x && decide (q.1.trA.getD x 0 = q.2)) then
              q.2
            else q.1.trA.getD q.2 0) 0)
          (wordAfterFirstB q.1.word))
      encIn encNat :=
    evalBinaryDFA_polyTime.comp
      (((htrA.prod htrB).prod (wordAfterFirstB_polyTime.comp hword)).prod
        (ComputableInPolyTime.listGetD_binary 0 htrB hd))
  exact hisConst.ite hfp hbranchVal

/-- Multi-tape Turing machine polynomial-time computability of the state-to-representative map
`extendedPartitionRepsAlg`. -/
theorem extendedPartitionRepsAlg_polyTime :
    ComputableInPolyTime extendedPartitionRepsAlg encExtendedDecryptInput (encList encNat) := by
  have hn : ComputableInPolyTime (fun inp : ExtendedDecryptInput => inp.trA.length)
      encExtendedDecryptInput encUnary :=
    (ComputableInPolyTime.length_list encNat).comp inp_trA_polyTime
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    extendedPartitionRepAlg_polyTime

/-- Multi-tape Turing machine polynomial-time computability of the explicit partition block list
`extendedPartitionBlocksAlg` (`[Q_0', ..., Q_{|u|}']`). -/
theorem extendedPartitionBlocksAlg_polyTime :
    ComputableInPolyTime extendedPartitionBlocksAlg
      encExtendedDecryptInput (encList (encList encNat)) := by
  have hn : ComputableInPolyTime (fun inp : ExtendedDecryptInput => inp.trA.length)
      encExtendedDecryptInput encUnary :=
    (ComputableInPolyTime.length_list encNat).comp inp_trA_polyTime
  have hreps := extendedPartitionRepsAlg_polyTime
  have hdistinct : ComputableInPolyTime
      (fun inp : ExtendedDecryptInput =>
        (List.range inp.trA.length).filter fun k =>
          (extendedPartitionRepsAlg inp).any fun r => decide (r = k))
      encExtendedDecryptInput (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hn)
    have hinp : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1)
        (encPair encExtendedDecryptInput encUnary) encExtendedDecryptInput := by fun_prop
    have hkN : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.2)
        (encPair encExtendedDecryptInput encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    apply ComputableInPolyTime.anyWithInput (hreps.comp hinp)
    have hq : ComputableInPolyTime (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.1)
        (encPair (encPair encExtendedDecryptInput encUnary) encNat)
        (encPair encExtendedDecryptInput encUnary) := by fun_prop
    have hr : ComputableInPolyTime (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.2)
        (encPair (encPair encExtendedDecryptInput encUnary) encNat) encNat := by fun_prop
    exact hr.decide_eq' (hkN.comp hq)
  unfold extendedPartitionBlocksAlg
  dsimp only
  apply ComputableInPolyTime.mapWithInput hdistinct
  have hinp : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.1)
      (encPair encExtendedDecryptInput encUnary) encExtendedDecryptInput := by fun_prop
  have hrN : ComputableInPolyTime (fun q : ExtendedDecryptInput × ℕ => q.2)
      (encPair encExtendedDecryptInput encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hblocksU : ComputableInPolyTime
      (fun q : ExtendedDecryptInput × ℕ =>
        (List.range q.1.trA.length).filter fun p =>
          decide ((extendedPartitionRepsAlg q.1).getD p 0 = q.2))
      (encPair encExtendedDecryptInput encUnary) (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (hn.comp hinp))
    have hq : ComputableInPolyTime (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.1)
        (encPair (encPair encExtendedDecryptInput encUnary) encUnary)
        (encPair encExtendedDecryptInput encUnary) := by fun_prop
    have hpU : ComputableInPolyTime (fun y : (ExtendedDecryptInput × ℕ) × ℕ => y.2)
        (encPair (encPair encExtendedDecryptInput encUnary) encUnary) encUnary := by fun_prop
    have hget : ComputableInPolyTime
        (fun y : (ExtendedDecryptInput × ℕ) × ℕ => (extendedPartitionRepsAlg y.1.1).getD y.2 0)
        (encPair (encPair encExtendedDecryptInput encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hreps.comp (hinp.comp hq)) hpU 0
    exact hget.decide_eq' (hrN.comp hq)
  have hcast : ComputableInPolyTime (fun l : List ℕ => l) (encList encUnary) (encList encNat) :=
    (ComputableInPolyTime.map (f := id) ComputableInPolyTime.unary_to_binary).of_enc_eq
      fun l => by simp
  exact hcast.comp hblocksU

/-! ### Finite Functional-Graph Component Characterization & Correctness Bridge -/

private theorem iterate_card_isPeriodic {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    IsPeriodic f (f^[n] x) := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hne, hab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => f^[i.val] x) hcard
  have hord : ∃ lo hi : ℕ, lo < hi ∧ hi ≤ n ∧ f^[lo] x = f^[hi] x := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hab⟩
    · exact ⟨b.val, a.val, hgt, Nat.le_of_lt_succ a.isLt, hab.symm⟩
  obtain ⟨lo, hi, hlt, hhi, heq⟩ := hord
  refine ⟨hi - lo, by omega, ?_⟩
  have hperLo : f^[hi - lo] (f^[lo] x) = f^[lo] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact heq.symm
  have hnEq : f^[n] x = f^[n - lo] (f^[lo] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  rw [hnEq, ← Function.iterate_add_apply, Nat.add_comm (hi - lo), Function.iterate_add_apply,
    hperLo]

private theorem sameComponent_fin_iff {n : ℕ} (f : Fin n → Fin n) (p x : Fin n) :
    SameComponent f p x ↔ ∃ t < n, f^[t] (f^[n] p) = f^[n] x := by
  rw [sameComponent_iff_exists_iterate]
  constructor
  · rintro ⟨i, j, hij⟩
    have hperX : IsPeriodic f (f^[n] x) := iterate_card_isPeriodic f x
    obtain ⟨c, hcPos, hcEq⟩ := hperX
    have hcycleMul : ∀ m : ℕ, f^[m * c] (f^[n] x) = f^[n] x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hcEq, ih]
    have hexT : ∃ t : ℕ, f^[t] (f^[n] p) = f^[n] x := by
      let m := n + i + j + 1
      have hge : j ≤ m * c + n := by
        have : m ≤ m * c := Nat.le_mul_of_pos_right m hcPos
        omega
      have hge2 : n ≤ m * c + n - j + i := by
        have : m ≤ m * c := Nat.le_mul_of_pos_right m hcPos
        omega
      refine ⟨(m * c + n - j + i) - n, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hge2, Function.iterate_add_apply, hij,
        ← Function.iterate_add_apply, Nat.sub_add_cancel hge, Function.iterate_add_apply,
        hcycleMul m]
    classical
    let t₀ := Nat.find hexT
    have ht₀ : f^[t₀] (f^[n] p) = f^[n] x := Nat.find_spec hexT
    have ht₀Lt : t₀ < n := by
      by_contra hge
      have hle : n ≤ t₀ := Nat.le_of_not_lt hge
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨a, b, hne, hab⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => f^[k.val] (f^[n] p)) hcard
      have hord : ∃ lo hi : ℕ, lo < hi ∧ hi ≤ n ∧ f^[lo] (f^[n] p) = f^[hi] (f^[n] p) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨a.val, b.val, hlt, Nat.le_of_lt_succ b.isLt, hab⟩
        · exact ⟨b.val, a.val, hgt, Nat.le_of_lt_succ a.isLt, hab.symm⟩
      obtain ⟨lo, hi, hlt, hhi, heq⟩ := hord
      have hsmaller : f^[t₀ - (hi - lo)] (f^[n] p) = f^[n] x := by
        have hsplit : t₀ - (hi - lo) = (t₀ - hi) + lo := by omega
        rw [hsplit, Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (by omega)]
        exact ht₀
      exact Nat.find_min hexT (show t₀ - (hi - lo) < t₀ by omega) hsmaller
    exact ⟨t₀, ht₀Lt, ht₀⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t + n, n, by rw [Function.iterate_add_apply, ht]⟩

/-- Encode any finite `ExtendedCiphertext B` (with state numbering `eP`) and private key `w` as
an `ExtendedDecryptInput`. -/
@[expose]
noncomputable def encodeExtendedInput {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w : List Letter) : ExtendedDecryptInput where
  trA := (List.finRange n).map fun p => (eP (B.sigmaDFA.tr (eP.symm p) .a)).val
  trB := (List.finRange n).map fun p => (eP (B.sigmaDFA.tr (eP.symm p) .b)).val
  word := w.map fun | .a => false | .b => true

private theorem encodeExtendedInput_trA_length {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w : List Letter) : (encodeExtendedInput B eP w).trA.length = n := by
  simp [encodeExtendedInput]

private theorem encodeExtendedInput_trA_getD {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w : List Letter) (p : Fin n) :
    (encodeExtendedInput B eP w).trA.getD p.val 0 =
      (eP (B.sigmaDFA.tr (eP.symm p) .a)).val := by
  have hlt : p.val < (encodeExtendedInput B eP w).trA.length := by
    rw [encodeExtendedInput_trA_length]; exact p.isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp [encodeExtendedInput]

private theorem encodeExtendedInput_trB_getD {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w : List Letter) (p : Fin n) :
    (encodeExtendedInput B eP w).trB.getD p.val 0 =
      (eP (B.sigmaDFA.tr (eP.symm p) .b)).val := by
  have hlt : p.val < (encodeExtendedInput B eP w).trB.length := by
    simp [encodeExtendedInput]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [encodeExtendedInput]

private theorem evalBinaryDFA_encodeExtendedInput {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w v : List Letter) (p : Fin n) :
    evalBinaryDFA (encodeExtendedInput B eP w).trA (encodeExtendedInput B eP w).trB p.val
      (v.map fun | .a => false | .b => true) =
        (eP (B.sigmaDFA.mtr (eP.symm p) v)).val := by
  induction v generalizing p with
  | nil => simp [evalBinaryDFA]
  | cons c v ih =>
    simp only [List.map_cons, evalBinaryDFA, List.foldl_cons]
    change _ = (eP (B.sigmaDFA.mtr (B.sigmaDFA.tr (eP.symm p) c) v)).val
    cases c with
    | a =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeExtendedInput_trA_getD]
      have h1 := ih (eP (B.sigmaDFA.tr (eP.symm p) .a))
      simpa [evalBinaryDFA] using h1
    | b =>
      simp only [↓reduceIte]
      rw [encodeExtendedInput_trB_getD]
      have h1 := ih (eP (B.sigmaDFA.tr (eP.symm p) .b))
      simpa [evalBinaryDFA] using h1

private theorem iterateA_encodeExtendedInput {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w : List Letter) (k : ℕ) (p : Fin n) :
    iterateA (encodeExtendedInput B eP w).trA k p.val =
      (eP (B.aStep^[k] (eP.symm p))).val := by
  induction k generalizing p with
  | zero => simp [iterateA]
  | succ k ih =>
    unfold iterateA
    rw [Function.iterate_succ_apply, encodeExtendedInput_trA_getD]
    have h1 := ih (eP (B.sigmaDFA.tr (eP.symm p) .a))
    unfold iterateA at h1
    rw [h1, Equiv.symm_apply_apply, Function.iterate_succ_apply]
    rfl

private theorem sameAComponent_encodeExtendedInput_iff {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    (w : List Letter) (p x : Fin n) :
    sameAComponent (encodeExtendedInput B eP w).trA p.val x.val = true ↔
      SameComponent B.aStep (eP.symm p) (eP.symm x) := by
  let f : Fin n → Fin n := fun s => eP (B.aStep (eP.symm s))
  have hfIter : ∀ (k : ℕ) (s : Fin n), f^[k] s = eP (B.aStep^[k] (eP.symm s)) := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      simp [f]
  have hsameEquiv : SameComponent B.aStep (eP.symm p) (eP.symm x) ↔ SameComponent f p x := by
    rw [sameComponent_iff_exists_iterate, sameComponent_iff_exists_iterate]
    constructor
    · rintro ⟨i, j, hij⟩
      exact ⟨i, j, by rw [hfIter, hfIter, hij]⟩
    · rintro ⟨i, j, hij⟩
      rw [hfIter, hfIter] at hij
      exact ⟨i, j, eP.injective hij⟩
  rw [hsameEquiv, sameComponent_fin_iff f p x]
  unfold sameAComponent
  rw [encodeExtendedInput_trA_length, List.any_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, hEq⟩
    refine ⟨t, ht, Fin.ext ?_⟩
    rw [iterateA_encodeExtendedInput B eP w n p, iterateA_encodeExtendedInput B eP w n x,
      iterateA_encodeExtendedInput B eP w t (eP (B.aStep^[n] (eP.symm p))),
      Equiv.symm_apply_apply] at hEq
    rw [hfIter t, hfIter n, Equiv.symm_apply_apply, hfIter n]
    exact hEq
  · rintro ⟨t, ht, hEq⟩
    refine ⟨t, ht, ?_⟩
    rw [iterateA_encodeExtendedInput B eP w n p, iterateA_encodeExtendedInput B eP w n x,
      iterateA_encodeExtendedInput B eP w t (eP (B.aStep^[n] (eP.symm p))),
      Equiv.symm_apply_apply]
    have hval := congrArg Fin.val hEq
    rw [hfIter t, hfIter n, Equiv.symm_apply_apply, hfIter n] at hval
    exact hval

private theorem wordAfterFirstB_eq {m₁ : ℕ} (w' : List Letter) :
    wordAfterFirstB ((List.replicate m₁ Letter.a ++ (Letter.b :: w')).map
      fun | .a => false | .b => true) =
      w'.map (fun | .a => false | .b => true) := by
  unfold wordAfterFirstB
  have hmap : ((List.replicate m₁ Letter.a ++ (Letter.b :: w')).map
      fun | .a => false | .b => true) =
      List.replicate m₁ false ++ (true :: w'.map (fun | .a => false | .b => true)) := by
    simp [List.map_replicate]
  rw [hmap]
  clear hmap
  have hidx : (List.replicate m₁ false ++ (true :: w'.map (fun | .a => false | .b => true))).idxOf
      true = m₁ := by
    induction m₁ with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]
  rw [hidx]
  have hlen : (List.replicate m₁ false ++ [true]).length = m₁ + 1 := by simp
  rw [show List.replicate m₁ false ++ (true :: w'.map (fun | .a => false | .b => true)) =
    (List.replicate m₁ false ++ [true]) ++ w'.map (fun | .a => false | .b => true) by simp]
  rw [List.drop_left' hlen]

/-- Exact functional correctness of `extendedPartitionRepAlg` on an encoded `ExtendedCiphertext`:
it agrees verbatim with `B.decryptPartitionRep`, hence equals `(eP (.inl (B.extBlock p, qbar)))`. -/
theorem extendedPartitionRepAlg_correct {Q : Type*} [Fintype Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar) (p : Fin n) :
    extendedPartitionRepAlg (encodeExtendedInput B eP w) p.val =
      (eP (.inl (B.extBlock (eP.symm p), qbar))).val := by
  classical
  rw [← B.extended_decrypt_partition_correct hm₁ hwEq hw (eP.symm p), B.decryptPartitionRep_eq]
  unfold extendedPartitionRepAlg
  have hlen : (encodeExtendedInput B eP w).trA.length = n := encodeExtendedInput_trA_length B eP w
  have hevalW : ∀ s : Fin n,
      evalBinaryDFA (encodeExtendedInput B eP w).trA (encodeExtendedInput B eP w).trB s.val
        (encodeExtendedInput B eP w).word = (eP (B.sigmaDFA.mtr (eP.symm s) w)).val :=
    fun s => evalBinaryDFA_encodeExtendedInput B eP w w s
  have hfp := hevalW p
  have hconstIff :
      ((List.range (encodeExtendedInput B eP w).trA.length).all fun x =>
          !(sameAComponent (encodeExtendedInput B eP w).trA p.val x) ||
            decide (evalBinaryDFA (encodeExtendedInput B eP w).trA
              (encodeExtendedInput B eP w).trB x (encodeExtendedInput B eP w).word =
              evalBinaryDFA (encodeExtendedInput B eP w).trA
              (encodeExtendedInput B eP w).trB p.val (encodeExtendedInput B eP w).word)) = true ↔
        ∀ x, SameComponent B.aStep (eP.symm p) x →
          B.sigmaDFA.mtr x w = B.sigmaDFA.mtr (eP.symm p) w := by
    rw [hlen, List.all_eq_true]
    simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro h x hx
      have hx' := h (eP x).val (eP x).isLt
      have hsc : sameAComponent (encodeExtendedInput B eP w).trA p.val (eP x).val = true := by
        rw [sameAComponent_encodeExtendedInput_iff]
        simpa using hx
      rcases hx' with hfalse | heq
      · rw [hsc] at hfalse; cases hfalse
      · rw [hfp, hevalW (eP x)] at heq
        simpa using eP.injective (Fin.ext heq)
    · intro h x hx
      by_cases hsc : sameAComponent (encodeExtendedInput B eP w).trA p.val x = true
      · right
        have hcomp : SameComponent B.aStep (eP.symm p) (eP.symm ⟨x, hx⟩) :=
          (sameAComponent_encodeExtendedInput_iff B eP w p ⟨x, hx⟩).mp hsc
        rw [hfp, hevalW ⟨x, hx⟩, h _ hcomp]
      · left
        cases hb : sameAComponent (encodeExtendedInput B eP w).trA p.val x <;> simp_all
  dsimp only
  by_cases hC : ∀ x, SameComponent B.aStep (eP.symm p) x →
      B.sigmaDFA.mtr x w = B.sigmaDFA.mtr (eP.symm p) w
  · have hCt : ((List.range (encodeExtendedInput B eP w).trA.length).all fun x =>
        !(sameAComponent (encodeExtendedInput B eP w).trA p.val x) ||
          decide (evalBinaryDFA (encodeExtendedInput B eP w).trA
            (encodeExtendedInput B eP w).trB x (encodeExtendedInput B eP w).word =
            evalBinaryDFA (encodeExtendedInput B eP w).trA
            (encodeExtendedInput B eP w).trB p.val (encodeExtendedInput B eP w).word)) = true :=
      hconstIff.mpr hC
    rw [ite_eq_left_of_eq_true _ _ (eq_true hCt), ite_eq_left_of_eq_true _ _ (eq_true hC), hfp]
  · have hCf : ((List.range (encodeExtendedInput B eP w).trA.length).all fun x =>
        !(sameAComponent (encodeExtendedInput B eP w).trA p.val x) ||
          decide (evalBinaryDFA (encodeExtendedInput B eP w).trA
            (encodeExtendedInput B eP w).trB x (encodeExtendedInput B eP w).word =
            evalBinaryDFA (encodeExtendedInput B eP w).trA
            (encodeExtendedInput B eP w).trB p.val (encodeExtendedInput B eP w).word)) = false :=
      Bool.eq_false_iff.mpr fun ht => hC (hconstIff.mp ht)
    rw [ite_eq_right_of_eq_false _ _ (by rw [hCf]; decide),
      ite_eq_right_of_eq_false _ _ (eq_false hC)]
    have hcenIff :
        ((List.range (encodeExtendedInput B eP w).trA.length).any fun x =>
            sameAComponent (encodeExtendedInput B eP w).trA p.val x &&
              decide ((encodeExtendedInput B eP w).trA.getD x 0 = p.val)) = true ↔
          ∃ x, SameComponent B.aStep (eP.symm p) x ∧ B.aStep x = eP.symm p := by
      rw [hlen, List.any_eq_true]
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨x, hx, hsc, htr⟩
        refine ⟨eP.symm ⟨x, hx⟩,
          (sameAComponent_encodeExtendedInput_iff B eP w p ⟨x, hx⟩).mp hsc, ?_⟩
        rw [encodeExtendedInput_trA_getD B eP w ⟨x, hx⟩] at htr
        have hfin : eP (B.sigmaDFA.tr (eP.symm ⟨x, hx⟩) .a) = p := Fin.ext htr
        exact (eP.symm_apply_eq).mpr hfin.symm |>.symm
      · rintro ⟨x, hx, hstep⟩
        refine ⟨(eP x).val, (eP x).isLt, ?_, ?_⟩
        · rw [sameAComponent_encodeExtendedInput_iff]; simpa using hx
        · rw [encodeExtendedInput_trA_getD B eP w (eP x), Equiv.symm_apply_apply, ← B.aStep_eq,
            hstep, Equiv.apply_symm_apply]
    have hdVal :
        (if ((List.range (encodeExtendedInput B eP w).trA.length).any fun x =>
              sameAComponent (encodeExtendedInput B eP w).trA p.val x &&
                decide ((encodeExtendedInput B eP w).trA.getD x 0 = p.val)) = true then
            p.val
          else (encodeExtendedInput B eP w).trA.getD p.val 0) =
          (eP (if ∃ x, SameComponent B.aStep (eP.symm p) x ∧ B.aStep x = eP.symm p then
            eP.symm p else B.aStep (eP.symm p))).val := by
      by_cases hcen : ∃ x, SameComponent B.aStep (eP.symm p) x ∧ B.aStep x = eP.symm p
      · have hct := hcenIff.mpr hcen
        rw [ite_eq_left_of_eq_true _ _ (eq_true hct), ite_eq_left_of_eq_true _ _ (eq_true hcen)]
        simp
      · have hcf : ((List.range (encodeExtendedInput B eP w).trA.length).any fun x =>
              sameAComponent (encodeExtendedInput B eP w).trA p.val x &&
                decide ((encodeExtendedInput B eP w).trA.getD x 0 = p.val)) = false :=
          Bool.eq_false_iff.mpr fun ht => hcen (hcenIff.mp ht)
        rw [ite_eq_right_of_eq_false _ _ (by rw [hcf]; decide),
          ite_eq_right_of_eq_false _ _ (eq_false hcen)]
        exact encodeExtendedInput_trA_getD B eP w p
    set dState :=
      if ∃ x, SameComponent B.aStep (eP.symm p) x ∧ B.aStep x = eP.symm p then
        eP.symm p
      else B.aStep (eP.symm p)
    have htail : wordAfterFirstB (encodeExtendedInput B eP w).word =
        w'.map (fun | .a => false | .b => true) := by
      simp only [encodeExtendedInput, hwEq]
      exact wordAfterFirstB_eq w'
    change evalBinaryDFA (encodeExtendedInput B eP w).trA (encodeExtendedInput B eP w).trB
      ((encodeExtendedInput B eP w).trB.getD _ 0)
      (wordAfterFirstB (encodeExtendedInput B eP w).word) =
        (eP (B.sigmaDFA.mtr (B.sigmaDFA.tr dState .b) w')).val
    rw [hdVal, htail, encodeExtendedInput_trB_getD B eP w (eP dState), Equiv.symm_apply_apply]
    have hfin := evalBinaryDFA_encodeExtendedInput B eP w w' (eP (B.sigmaDFA.tr dState .b))
    simpa using hfin

/-- **Correctness of Lemma 6 (`lemma:extended_2`, `main.tex:257-278`)**: Given any finite
`ExtendedCiphertext B` (`[Nonempty Q]`) and private key `w = a^{m₁} b w'` (`1 ≤ m₁`),
`extendedPartitionRepsAlg` and `extendedPartitionBlocksAlg` compute the exact partition
`{Q_0', ..., Q_{|u|}'}` of `P`:
1. Every entry `p < n` of `extendedPartitionRepsAlg` equals `(eP (.inl (B.extBlock p, qbar))).val`;
2. `extendedPartitionBlocksAlg` returns exactly `|u| + 1` duplicate-free, nonempty blocks;
3. For every `i : Fin (u.length + 1)`, there is a unique block `blk` in the output containing
   precisely `{p.val | eP.symm p ∈ B.blockSet i}`, and conversely every output block corresponds to
   a unique `i`. -/
theorem lemma6_extended_partition_correct {Q : Type*} [Fintype Q] [Nonempty Q] {A : PFA Q Letter}
    {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
    (B : ExtendedCiphertext A ha u)
    (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
    {w w' : List Letter} {m₁ : ℕ} {qbar : Q}
    (hm₁ : 1 ≤ m₁) (hwEq : w = List.replicate m₁ .a ++ (.b :: w'))
    (hw : A.IsCarefullySyncWordTo w qbar) :
    let inp := encodeExtendedInput B eP w
    let reps := extendedPartitionRepsAlg inp
    let blocks := extendedPartitionBlocksAlg inp
    (∀ p : Fin n, reps.getD p.val 0 = (eP (.inl (B.extBlock (eP.symm p), qbar))).val) ∧
    blocks.length = u.length + 1 ∧
    (∀ blk ∈ blocks, blk.Nodup ∧ blk ≠ []) ∧
    (∀ i : Fin (u.length + 1), ∃ blk ∈ blocks,
      ∀ p : Fin n, p.val ∈ blk ↔ eP.symm p ∈ B.blockSet i) ∧
    (∀ blk ∈ blocks, ∃ i : Fin (u.length + 1),
      ∀ p : Fin n, p.val ∈ blk ↔ eP.symm p ∈ B.blockSet i) := by
  intro inp reps blocks
  have htrALen : inp.trA.length = n := encodeExtendedInput_trA_length B eP w
  have hrepsLen : reps.length = n := by
    simp [reps, extendedPartitionRepsAlg, htrALen]
  have hrepsGet : ∀ p : Fin n, reps.getD p.val 0 =
      (eP (.inl (B.extBlock (eP.symm p), qbar))).val := by
    intro p
    have hlt : p.val < reps.length := by rw [hrepsLen]; exact p.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [reps, extendedPartitionRepsAlg, List.getElem_map, List.getElem_range]
    exact extendedPartitionRepAlg_correct B eP hm₁ hwEq hw p
  let distinctReps := (List.range n).filter fun k => reps.any fun r => decide (r = k)
  have hdistMem : ∀ k : ℕ, k ∈ distinctReps ↔
      ∃ i : Fin (u.length + 1), k = (eP (.inl (i, qbar))).val := by
    intro k
    simp only [distinctReps, List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, r, hrMem, rfl⟩
      obtain ⟨pIdx, hpLt, hpEq⟩ := List.getElem_of_mem hrMem
      have hpN : pIdx < n := by rwa [hrepsLen] at hpLt
      have hget := hrepsGet ⟨pIdx, hpN⟩
      rw [List.getD_eq_getElem _ _ hpLt, hpEq] at hget
      exact ⟨B.extBlock (eP.symm ⟨pIdx, hpN⟩), hget⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(eP (.inl (i, qbar))).isLt, (eP (.inl (i, qbar))).val, ?_, rfl⟩
      let p : Fin n := eP (.inl (i, qbar))
      have hpLt : p.val < reps.length := by rw [hrepsLen]; exact p.isLt
      have hget := hrepsGet p
      rw [List.getD_eq_getElem _ _ hpLt] at hget
      have hblk : B.extBlock (eP.symm p) = i := by
        simp only [p, Equiv.symm_apply_apply]
        exact B.extBlock_inl i qbar
      rw [hblk] at hget
      rw [← hget]
      exact List.getElem_mem hpLt
  have hdistNodup : distinctReps.Nodup := List.nodup_range.filter _
  have hdistLen : distinctReps.length = u.length + 1 := by
    let f : Fin (u.length + 1) → ℕ := fun i => (eP (.inl (i, qbar))).val
    have hfInj : Function.Injective f := by
      intro i j h
      have h1 := eP.injective (Fin.ext h)
      injection h1 with h2
      exact congrArg Prod.fst h2
    have hset : distinctReps.toFinset = Finset.univ.image f := by
      ext k
      simp only [List.mem_toFinset, hdistMem, Finset.mem_image, Finset.mem_univ, true_and, f,
        eq_comm]
    have hcard := congrArg Finset.card hset
    rw [List.toFinset_card_of_nodup hdistNodup, Finset.card_image_of_injective _ hfInj,
      Finset.card_fin] at hcard
    exact hcard
  have hblocksEq : blocks =
      distinctReps.map fun r => (List.range n).filter fun p => decide (reps.getD p 0 = r) := by
    simp [blocks, extendedPartitionBlocksAlg, distinctReps, htrALen, reps]
  have hblkChar : ∀ i : Fin (u.length + 1), ∀ p : Fin n,
      p.val ∈ (List.range n).filter (fun q => decide (reps.getD q 0 = (eP (.inl (i, qbar))).val)) ↔
        eP.symm p ∈ B.blockSet i := by
    intro i p
    rw [B.mem_blockSet_iff]
    simp only [List.mem_filter, List.mem_range, p.isLt, true_and, decide_eq_true_eq, hrepsGet p]
    constructor
    · intro h
      have h1 := eP.injective (Fin.ext h)
      injection h1 with h2
      exact congrArg Prod.fst h2
    · intro hi
      rw [hi]
  refine ⟨hrepsGet, ?_, ?_, ?_, ?_⟩
  · rw [hblocksEq, List.length_map, hdistLen]
  · intro blk hblk
    rw [hblocksEq, List.mem_map] at hblk
    obtain ⟨r, hr, rfl⟩ := hblk
    obtain ⟨i, rfl⟩ := (hdistMem r).mp hr
    refine ⟨List.nodup_range.filter _, ?_⟩
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    let p₀ : Fin n := eP (.inl (i, q₀))
    have hmem : p₀.val ∈ (List.range n).filter
        (fun q => decide (reps.getD q 0 = (eP (.inl (i, qbar))).val)) := by
      rw [hblkChar i p₀, B.mem_blockSet_iff]
      simp only [p₀, Equiv.symm_apply_apply]
      exact B.extBlock_inl i q₀
    exact List.ne_nil_of_mem hmem
  · intro i
    refine ⟨(List.range n).filter (fun q => decide (reps.getD q 0 = (eP (.inl (i, qbar))).val)),
      ?_, hblkChar i⟩
    rw [hblocksEq, List.mem_map]
    exact ⟨(eP (.inl (i, qbar))).val, (hdistMem _).mpr ⟨i, rfl⟩, rfl⟩
  · intro blk hblk
    rw [hblocksEq, List.mem_map] at hblk
    obtain ⟨r, hr, rfl⟩ := hblk
    obtain ⟨i, rfl⟩ := (hdistMem r).mp hr
    exact ⟨i, hblkChar i⟩

/-- **Lemma 6 (`lemma:extended_2`, `main.tex:257-278`)**: Combined polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) and exact correctness of the extended decryption
partition algorithm `extendedPartitionBlocksAlg` (computing `{Q_0', ..., Q_{|u|}'}` in time
polynomial in `|P|` and `|w|`). -/
theorem lemma6_extended_partition :
    ComputableInPolyTime extendedPartitionRepsAlg encExtendedDecryptInput (encList encNat) ∧
    ComputableInPolyTime extendedPartitionBlocksAlg
      encExtendedDecryptInput (encList (encList encNat)) ∧
    (∀ {Q : Type} [Fintype Q] [Nonempty Q] {A : PFA Q Letter}
      {ha : A.IsTotalOnLetter .a} {u : List Bool} {n : ℕ}
      (B : ExtendedCiphertext A ha u)
      (eP : ExtState Q (u.length + 1) B.numClusters B.addStates B.clusterStates ≃ Fin n)
      {w w' : List Letter} {m₁ : ℕ} {qbar : Q},
      1 ≤ m₁ → w = List.replicate m₁ .a ++ (.b :: w') → A.IsCarefullySyncWordTo w qbar →
      let inp := encodeExtendedInput B eP w
      (extendedPartitionBlocksAlg inp).length = u.length + 1 ∧
      (∀ i : Fin (u.length + 1), ∃ blk ∈ extendedPartitionBlocksAlg inp,
        ∀ p : Fin n, p.val ∈ blk ↔ eP.symm p ∈ B.blockSet i) ∧
      (∀ blk ∈ extendedPartitionBlocksAlg inp, ∃ i : Fin (u.length + 1),
        ∀ p : Fin n, p.val ∈ blk ↔ eP.symm p ∈ B.blockSet i)) := by
  refine ⟨extendedPartitionRepsAlg_polyTime, extendedPartitionBlocksAlg_polyTime, ?_⟩
  intro Q _ _ A ha u n B eP w w' m₁ qbar hm₁ hwEq hw
  have h := lemma6_extended_partition_correct B eP hm₁ hwEq hw
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Papers.arxiv_2302_01225
