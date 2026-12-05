module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyong Li, "Symmetric Exponential Time
   Requires Near-Maximum Circuit Size: Simplified, Truly Uniform", arXiv:2310.17762,
   https://arxiv.org/abs/2310.17762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_17762/README.md.
-/

public import Papers.arxiv_2310_17762.HistreeSelector
public import Papers.arxiv_2310_17762.OracleCircuit
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-Time Oracle Evaluation of GGM Trees and `Histree` Verifiers

Formalizes `Lemma lem:GGM_eval` and the polynomial-time `A`-oracle computability of
`evalDesc` and `verifyHistory` for `OracleCircuitInst` against `allStringsLeaf` from
Sections 3.1, 3.3, and 4.1 of Zeyong Li, *Symmetric Exponential Time Requires
Near-Maximum Circuit Size: Simplified, Truly Uniform* (`arXiv:2310.17762`).

## Main definitions

* `ggmEvalOracle`: bounded-width polynomial-time `A`-oracle evaluator for GGM tree nodes.
* `evalDescOracle`: bounded-width `A`-oracle evaluator for succinct `Histree` descriptions.
* `verifyHistoryOracle`: `A`-oracle `Π₁` verifier on `allStringsLeaf`.

## Main results

* `computableInPolyTimeWithOracle_iterate_map`: reusable bounded-growth iteration
  combinator for `ComputableInPolyTimeWithOracle`.
* `computableInPolyTimeWithOracle_ggmEvalOracle`: `Lemma lem:GGM_eval` (relativized).
* `computableInPolyTimeWithOracle_evalDescOracle`: `Lemma lem:short_description` runtime
  bound (relativized).
* `computableInPolyTimeWithOracle_verifyHistoryOracle`: `Lemma lem:verify_history` runtime
  bound (relativized).
-/

public section

namespace Papers.arxiv_2310_17762

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Probability Turing.MultiTapeTM

/-! ### Reusable Oracle Iteration and Equality Combinators -/

/-- Boolean equality on any `LawfulBEq` type is polynomial-time from `ComputableInPolyTime.bne`. -/
theorem computableInPolyTime_beq {α β : Type} [BEq β] [LawfulBEq β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {left right : α → β}
    (hleft : ComputableInPolyTime left encA encB)
    (hright : ComputableInPolyTime right encA encB) :
    ComputableInPolyTime (fun x => left x == right x) encA encBool := by
  have h := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bne hleft hright)
  refine h.of_enc_eq fun x => ?_
  congr 1
  simp only [Function.comp_apply, bne, Bool.not_not]

/-- Bounded-growth iteration combinator for `ComputableInPolyTimeWithOracle`. -/
theorem computableInPolyTimeWithOracle_iterate_map
    {A : Set (List Bool)} {α σ τ : Type}
    {encIn : α ↪ List Bool} {encSt : σ ↪ List Bool} {encObs : τ ↪ List Bool}
    {count : α → ℕ} {init : α → σ}
    {obs : α × σ → τ} {trans : (α × σ) × τ → σ}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encSt)
    (hobs : ComputableInPolyTimeWithOracle A obs (encPair encIn encSt) encObs)
    (htrans : ComputableInPolyTime trans (encPair (encPair encIn encSt) encObs) encSt)
    {growth : α → ℕ} (hgrowth : PolyBounded (fun a => (encIn a).length) growth)
    (hbound : ∀ a st r, (encSt (trans ((a, st), r))).length ≤ (encSt st).length + growth a) :
    ComputableInPolyTimeWithOracle A
      (fun a => (fun st => trans ((a, st), obs (a, st)))^[count a] (init a))
      encIn encSt := by
  obtain ⟨obsProg, hobsPPT, hobsEq⟩ := hobs
  let stepProg : α → σ → WordQueryComp Unit σ :=
    fun a st => (fun r => trans ((a, st), r)) <$> obsProg (a, st)
  let stepProb : α → σ → WordOracleComp Unit σ :=
    fun a st => OracleComp.interpret ProbOracleComp.query (stepProg a st)
  have hstepPPT : IsOraclePPTOn (encPair encIn encSt) encSt (fun p => stepProb p.1 p.2) := by
    have h := hobsPPT.map_with (f := fun p r => trans (p, r)) htrans
    refine Eq.mp ?_ h
    congr 1
    funext ⟨a, st⟩
    simp only [stepProb, stepProg, OracleComp.interpret_map]
  have hiterPPT := IsOraclePPTOn.iterateWith_of_bounded_growth (step := stepProb)
    hcount hinit hstepPPT hgrowth (fun a st next hnext => by
      simp only [stepProb, stepProg, OracleComp.interpret_map] at hnext
      obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact hbound a st r)
  refine ⟨fun a => OracleComp.iterate (count a) (stepProg a) (init a), ?_, ?_⟩
  · refine Eq.mp ?_ hiterPPT
    congr 1
    funext a
    simp only [stepProb, OracleComp.interpret_iterate]
  · intro a
    have hrec : ∀ m (st : σ),
        OracleComp.interpret (m := Id) (languageOracle A)
          (OracleComp.iterate m (stepProg a) st) =
        (fun s => trans ((a, s), obs (a, s)))^[m] st := by
      intro m
      induction m with
      | zero =>
        intro st
        rw [OracleComp.iterate_zero, OracleComp.interpret_pure, Function.iterate_zero_apply]
        rfl
      | succ m ih =>
        intro st
        rw [OracleComp.iterate_succ, OracleComp.interpret_bind, ih,
          Function.iterate_succ_apply']
        simp only [stepProg, OracleComp.interpret_map, hobsEq]
        rfl
    exact hrec (count a) (init a)

/-! ### Pure Polynomial-Time Certificates for `Histree` Primitives -/

/-- `decodeNat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decodeNat :
    ComputableInPolyTime decodeNat encBits encNat :=
  ComputableInPolyTime.bitsBinaryValue.comp ComputableInPolyTime.bitsReverse

/-- `encodeNat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encodeNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => encodeNat p.1 p.2)
      (encPair encUnary encNat) encBits :=
  ComputableInPolyTime.bitsLow (ComputableInPolyTime.fst encUnary encNat)
    (ComputableInPolyTime.snd encUnary encNat)

/-- `Nat.testBit` with binary `j` and unary bit index `r` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_testBit :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encNat encUnary) encBool := by
  have h1 : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (0 < ((p.1 >>> p.2) &&& 1)))
      (encPair encNat encUnary) encBool := by
    have hshift : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 >>> p.2)
        (encPair encNat encUnary) encNat :=
      ComputableInPolyTime.binary_shiftRight' (ComputableInPolyTime.fst encNat encUnary)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary))
    have hand : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 >>> p.2) &&& 1)
        (encPair encNat encUnary) encNat :=
      ComputableInPolyTime.binary_and' hshift (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_pos.comp hand
  refine h1.of_enc_eq fun ⟨j, r⟩ => ?_
  congr 1
  rw [Nat.testBit]
  have hlt : (j >>> r &&& 1) = 0 ∨ (j >>> r &&& 1) = 1 := by
    rw [Nat.and_one_is_mod]; omega
  rcases hlt with h | h
  · have hm : j >>> r % 2 = 0 := by rwa [Nat.and_one_is_mod] at h
    simp [h, hm]
  · have hm : j >>> r % 2 = 1 := by rwa [Nat.and_one_is_mod] at h
    simp [h, hm]

/-- `isRightTurn` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isRightTurn :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => isRightTurn p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encBool := by
  simp_rw [isRightTurn_eq]
  have ht := ComputableInPolyTime.snd (encPair encUnary encNat) encUnary
  have hi := (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary).fst'
  have hj := (ComputableInPolyTime.fst (encPair encUnary encNat) encUnary).snd'
  have hlt := ComputableInPolyTime.unary_lt.comp (ht.prod hi)
  have hidx := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hi (ComputableInPolyTime.const 1)) ht
  have hbit := computableInPolyTime_testBit.comp (hj.prod hidx)
  exact ComputableInPolyTime.bool_and' hlt hbit

/-- `descBitLen` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descBitLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => descBitLen p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  simp_rw [descBitLen_eq]
  fun_prop

/-- `descTermVertex` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descTermVertex :
    ComputableInPolyTime (fun p : ℕ × List Bool => descTermVertex p.1 p.2)
      (encPair encUnary encBits) (encPair encUnary encNat) := by
  simp_rw [descTermVertex_eq]
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hbs := ComputableInPolyTime.snd encUnary encBits
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool =>
      boundedBinaryValue p.1 (p.2.take p.1).reverse) (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hk
      (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.bitsTakeWithInput hbs hk))
  have h2 : ComputableInPolyTime (fun p : ℕ × List Bool =>
      decodeNat ((p.2.drop p.1).take p.1)) (encPair encUnary encBits) encNat :=
    computableInPolyTime_decodeNat.comp
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hbs hk) hk)
  exact h1.prod h2

/-- `descSlot` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descSlot :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × List Bool) × ℕ => descSlot p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encBits := by
  simp_rw [descSlot_eq]
  fun_prop

/-- `descLeftChild` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descLeftChild :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => descLeftChild p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  simp_rw [descLeftChild_eq]
  fun_prop

/-- `descRightChild` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descRightChild :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => descRightChild p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  simp_rw [descRightChild_eq]
  fun_prop

/-- `descOutput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descOutput :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => descOutput p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
  simp_rw [descOutput_eq]
  fun_prop

/-- `isValidDescBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidDescBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => isValidDescBits p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) encBool := by
  let encP := encPair (encPair encUnary encUnary) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).fst'
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.1.2) encP encUnary :=
    (ComputableInPolyTime.fst _ _).snd'
  have hbs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2) encP encBits :=
    ComputableInPolyTime.snd _ _
  have hlenEq : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => p.2.length == descBitLen p.1.1 p.1.2) encP encBool := by
    have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.length) encP encUnary :=
      ComputableInPolyTime.length_bits.comp hbs
    have hdbl := computableInPolyTime_descBitLen.comp (hn.prod hk)
    exact ComputableInPolyTime.unary_beq hlen hdbl
  have hiRawLt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => decide (decodeNat (p.2.take p.1.2) < p.1.2))
      encP encBool := by
    have hiRaw := computableInPolyTime_decodeNat.comp
      (ComputableInPolyTime.bitsTakeWithInput hbs hk)
    exact ComputableInPolyTime.binary_lt' hiRaw
      (ComputableInPolyTime.unary_to_binary.comp hk)
  have huStar := computableInPolyTime_descTermVertex.comp (hk.prod hbs)
  have hjLt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        decide ((descTermVertex p.1.2 p.2).2 < 2 ^ (descTermVertex p.1.2 p.2).1))
      encP encBool :=
    ComputableInPolyTime.binary_lt' huStar.snd'
      (ComputableInPolyTime.binary_two_pow.comp huStar.fst')
  have hslots : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        (List.range p.1.2).all fun t =>
          isRightTurn (descTermVertex p.1.2 p.2).1 (descTermVertex p.1.2 p.2).2 t ||
            (descSlot p.1.1 p.1.2 p.2 t == List.replicate p.1.1 false)) encP encBool := by
    have hbody : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
          isRightTurn (descTermVertex q.1.1.2 q.1.2).1 (descTermVertex q.1.1.2 q.1.2).2 q.2 ||
            (descSlot q.1.1.1 q.1.1.2 q.1.2 q.2 == List.replicate q.1.1.1 false))
        (encPair encP encUnary) encBool := by
      have hrt : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
            isRightTurn (descTermVertex q.1.1.2 q.1.2).1 (descTermVertex q.1.1.2 q.1.2).2 q.2)
          (encPair encP encUnary) encBool :=
        computableInPolyTime_isRightTurn.comp
          ((huStar.comp (ComputableInPolyTime.fst encP encUnary)).prod
            (ComputableInPolyTime.snd encP encUnary))
      have hpad : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
            descSlot q.1.1.1 q.1.1.2 q.1.2 q.2 == List.replicate q.1.1.1 false)
          (encPair encP encUnary) encBool := by
        have hrep : ComputableInPolyTime
            (fun q : ((ℕ × ℕ) × List Bool) × ℕ => List.replicate q.1.1.1 false)
            (encPair encP encUnary) encBits :=
          (ComputableInPolyTime.bitsReplicate false).comp
            (ComputableInPolyTime.fst encP encUnary).fst'.fst'
        exact computableInPolyTime_beq computableInPolyTime_descSlot hrep
      exact ComputableInPolyTime.bool_or' hrt hpad
    exact ComputableInPolyTime.allWithInput (computableInPolyTime_listRange.comp hk) hbody
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlenEq hiRawLt) hjLt) hslots

/-- `isTreeVertexBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isTreeVertexBool :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => isTreeVertexBool p.1 p.2)
      (encPair encUnary (encPair encUnary encNat)) encBool := by
  simp_rw [isTreeVertexBool_eq]
  have hk := ComputableInPolyTime.fst encUnary (encPair encUnary encNat)
  have hu1 := (ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).fst'
  have hu2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encNat)).snd'
  have h1 := ComputableInPolyTime.unary_le.comp (hu1.prod hk)
  have h2 := ComputableInPolyTime.binary_lt' hu2 (ComputableInPolyTime.binary_two_pow.comp hu1)
  exact ComputableInPolyTime.bool_and' h1 h2

/-- `lcaLevel` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lcaLevel :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => lcaLevel p.1 p.2)
      (encPair (encPair encUnary encNat) (encPair encUnary encNat)) encUnary := by
  let encV := encPair encUnary encNat
  let encP := encPair encV encV
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range (min p.1.1 p.2.1 + 1)).filter fun t =>
          (p.1.2 >>> (p.1.1 - t)) == (p.2.2 >>> (p.2.1 - t)))
      encP (encList encUnary) := by
    have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => min p.1.1 p.2.1 + 1)
        encP encUnary := by
      have hm := ComputableInPolyTime.unary_min.comp
        ((ComputableInPolyTime.fst encV encV).fst'.prod (ComputableInPolyTime.snd encV encV).fst')
      exact ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
    have htest : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
          (q.1.1.2 >>> (q.1.1.1 - q.2)) == (q.1.2.2 >>> (q.1.2.1 - q.2)))
        (encPair encP encUnary) encBool := by
      have hu1 := (ComputableInPolyTime.fst encP encUnary).fst'.fst'
      have hu2 := (ComputableInPolyTime.fst encP encUnary).fst'.snd'
      have hv1 := (ComputableInPolyTime.fst encP encUnary).snd'.fst'
      have hv2 := (ComputableInPolyTime.fst encP encUnary).snd'.snd'
      have ht := ComputableInPolyTime.snd encP encUnary
      have ha := ComputableInPolyTime.binary_shiftRight' hu2
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hu1 ht))
      have hb := ComputableInPolyTime.binary_shiftRight' hv2
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hv1 ht))
      exact computableInPolyTime_beq ha hb
    exact ComputableInPolyTime.filterWithInput (computableInPolyTime_listRange.comp hlen) htest
  have hrev := (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
    ((ComputableInPolyTime.listReverse encUnary).comp hfilt)
  refine hrev.of_enc_eq fun p => ?_
  congr 1
  change (List.filter _ _).getLastD 0 = (List.filter _ _).reverse.headD 0
  have hgetLastD : ∀ (l : List ℕ) (d : ℕ), l.getLastD d = l.reverse.headD d := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro d
      cases as with
      | nil => rfl
      | cons b bs =>
        have hne : (b :: bs).reverse ≠ [] := by simp
        cases hr : (b :: bs).reverse with
        | nil => exact (hne hr).elim
        | cons x xs =>
          rw [List.reverse_cons, hr, List.cons_append]
          have hih := ih a
          simp only [List.getLastD, List.headD, hr] at hih ⊢
          exact (List.getLast_cons (List.cons_ne_nil b bs)).trans hih
  exact hgetLastD _ 0

/-- `allStringsLeaf` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_allStringsLeaf :
    ComputableInPolyTime (fun p : ℕ × ℕ => allStringsLeaf p.1 p.2)
      (encPair encUnary encNat) encBits := by
  have hn := ComputableInPolyTime.fst encUnary encNat
  have hj := ComputableInPolyTime.snd encUnary encNat
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 &&& 1) == 0)
      (encPair encUnary encNat) encBool :=
    computableInPolyTime_beq
      (ComputableInPolyTime.binary_and' hj (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => lowBits p.1 (p.2 >>> 1))
      (encPair encUnary encNat) encBits :=
    ComputableInPolyTime.bitsLow hn
      (ComputableInPolyTime.binary_shiftRight' hj (ComputableInPolyTime.const 1))
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => lowBits p.1 (p.2 >>> (p.1 + 1)))
      (encPair encUnary encNat) encBits :=
    ComputableInPolyTime.bitsLow hn
      (ComputableInPolyTime.binary_shiftRight' hj
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))))
  refine (ComputableInPolyTime.ite' hcond h1 h2).of_enc_eq fun ⟨n, j⟩ => ?_
  congr 1
  simp only [allStringsLeaf_eq, Nat.and_one_is_mod]

/-! ### Polynomial-Time Oracle Evaluation of GGM Tree Nodes (`Lemma lem:GGM_eval`) -/

/-- Bounded-width GGM tree evaluation for an `A`-oracle circuit instance. -/
noncomputable def ggmEvalOracle (A : Language Bool) (c : OracleCircuitInst)
    (y : List Bool) (d j : ℕ) : List Bool :=
  let n := c.1.1
  let step : ℕ × List Bool → ℕ × List Bool := fun st =>
    let out := evalOracleInst A c st.2
    let slice := if j.testBit (d - 1 - st.1) then out.drop n else out.take n
    (st.1 + 1, (slice ++ List.replicate n false).take n)
  (step^[d] (0, (y ++ List.replicate n false).take n)).2

/-- When `c` doubles input length (`c.1.2 = 2 * c.1.1`) and `y.length = c.1.1`,
`ggmEvalOracle` agrees exactly with `ggmNodeVal`. -/
theorem ggmEvalOracle_eq_ggmNodeVal (A : Language Bool) (c : OracleCircuitInst)
    (h2n : c.1.2 = 2 * c.1.1) {y : List Bool} (hy : y.length = c.1.1) (d j : ℕ) :
    ggmEvalOracle A c y d j = ggmNodeVal c.1.1 (evalOracleInst A c) y d j := by
  let n := c.1.1
  let step : ℕ × List Bool → ℕ × List Bool := fun st =>
    let out := evalOracleInst A c st.2
    let slice := if j.testBit (d - 1 - st.1) then out.drop n else out.take n
    (st.1 + 1, (slice ++ List.replicate n false).take n)
  have hstepEq : ∀ m ≤ d,
      step^[m] (0, y) =
        (m, (List.range m).foldl
          (fun acc t => ggmStep n (evalOracleInst A c) acc (j.testBit (d - 1 - t))) y) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm), List.range_succ,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine Prod.ext rfl ?_
      dsimp only [step]
      rw [ggmStep_eq]
      cases j.testBit (d - 1 - m)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.take_left' (by rw [List.length_take, length_evalOracleInst, h2n]; omega)
      · simp only [↓reduceIte]
        exact List.take_left' (by rw [List.length_drop, length_evalOracleInst, h2n]; omega)
  unfold ggmEvalOracle
  dsimp only
  rw [List.take_left' hy]
  change (step^[d] (0, y)).2 = _
  rw [hstepEq d le_rfl, ggmNodeVal_eq_foldl]

/-- **Lemma `lem:GGM_eval` (relativized)** (`ECCC_4_4_2024.tex:465-470`): evaluating any
node `(d, j)` in the GGM tree of an `A`-oracle circuit runs in polynomial time with
oracle `A`. -/
theorem computableInPolyTimeWithOracle_ggmEvalOracle (A : Language Bool) :
    ComputableInPolyTimeWithOracle A
      (fun p : (OracleCircuitInst × List Bool) × (ℕ × ℕ) =>
        ggmEvalOracle A p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encOracleCircuitInst encBits) (encPair encUnary encNat)) encBits := by
  let encIn := encPair (encPair encOracleCircuitInst encBits) (encPair encUnary encNat)
  let encSt := encPair encUnary encBits
  have hc : ComputableInPolyTime
      (fun p : (OracleCircuitInst × List Bool) × (ℕ × ℕ) => p.1.1) encIn encOracleCircuitInst :=
    (ComputableInPolyTime.fst _ _).fst'
  have hy : ComputableInPolyTime
      (fun p : (OracleCircuitInst × List Bool) × (ℕ × ℕ) => p.1.2) encIn encBits :=
    (ComputableInPolyTime.fst _ _).snd'
  have hd : ComputableInPolyTime
      (fun p : (OracleCircuitInst × List Bool) × (ℕ × ℕ) => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).fst'
  have hn : ComputableInPolyTime
      (fun p : (OracleCircuitInst × List Bool) × (ℕ × ℕ) => p.1.1.1.1) encIn encUnary :=
    (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have hinit : ComputableInPolyTime
      (fun p : (OracleCircuitInst × List Bool) × (ℕ × ℕ) =>
        (0, (p.1.2 ++ List.replicate p.1.1.1.1 false).take p.1.1.1.1)) encIn encSt :=
    (ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.bitsTakeWithInput
        (hy.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hn)) hn)
  have hobs : ComputableInPolyTimeWithOracle A
      (fun q : ((OracleCircuitInst × List Bool) × (ℕ × ℕ)) × (ℕ × List Bool) =>
        evalOracleInst A q.1.1.1 q.2.2)
      (encPair encIn encSt) encBits :=
    computableInPolyTimeWithOracle_evalOracleInst A
      ((hc.comp (ComputableInPolyTime.fst encIn encSt)).computableInPolyTimeWithOracle A)
      (((ComputableInPolyTime.snd encIn encSt).snd').computableInPolyTimeWithOracle A)
  let transFn :
      (((OracleCircuitInst × List Bool) × (ℕ × ℕ)) × (ℕ × List Bool)) × List Bool →
        ℕ × List Bool :=
    fun qr =>
      let n := qr.1.1.1.1.1.1
      let d := qr.1.1.2.1
      let j := qr.1.1.2.2
      let t := qr.1.2.1
      let out := qr.2
      let slice := if j.testBit (d - 1 - t) then out.drop n else out.take n
      (t + 1, (slice ++ List.replicate n false).take n)
  have htrans : ComputableInPolyTime transFn (encPair (encPair encIn encSt) encBits) encSt := by
    let encQ := encPair (encPair encIn encSt) encBits
    have hq1 := ComputableInPolyTime.fst (encPair encIn encSt) encBits
    have ha := hq1.fst'
    have hst := hq1.snd'
    have hout := ComputableInPolyTime.snd (encPair encIn encSt) encBits
    have hn' := hn.comp ha
    have hd' := hd.comp ha
    have hj' := (ComputableInPolyTime.snd _ _).snd'.comp ha
    have ht' := hst.fst'
    have hbit : ComputableInPolyTime (fun qr => qr.1.1.2.2.testBit (qr.1.1.2.1 - 1 - qr.1.2.1))
        encQ encBool :=
      computableInPolyTime_testBit.comp
        (hj'.prod (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.unary_sub' hd' (ComputableInPolyTime.const 1)) ht'))
    have hslice := ComputableInPolyTime.ite' hbit
      (ComputableInPolyTime.bitsDropWithInput hout hn')
      (ComputableInPolyTime.bitsTakeWithInput hout hn')
    have hnextBits := ComputableInPolyTime.bitsTakeWithInput
      (hslice.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hn')) hn'
    have hnextT := ComputableInPolyTime.unary_add' ht' (ComputableInPolyTime.const 1)
    exact hnextT.prod hnextBits
  have hgrowth : PolyBounded (fun p => (encIn p).length) (fun p => p.1.1.1.1 + 5) := by
    have hhn := hn.polyBounded_length
    have hle : ∀ p : (OracleCircuitInst × List Bool) × (ℕ × ℕ),
        p.1.1.1.1 + 5 ≤ (encUnary p.1.1.1.1).length + 5 := fun p => by
      change p.1.1.1.1 + 5 ≤ (List.replicate p.1.1.1.1 true).length + 5
      rw [List.length_replicate]
    exact (hhn.add (.const 5)).mono hle
  have hiter := computableInPolyTimeWithOracle_iterate_map (A := A) hd hinit hobs htrans hgrowth
    (fun a st r => by
      have hlen : (((if a.2.2.testBit (a.2.1 - 1 - st.1) then r.drop a.1.1.1.1 else
          r.take a.1.1.1.1) ++ List.replicate a.1.1.1.1 false).take a.1.1.1.1).length ≤
          a.1.1.1.1 := by simp
      dsimp only [transFn]
      enc_len [encSt])
  have hres := hiter.map (ComputableInPolyTime.snd encUnary encBits)
  refine Eq.mp ?_ hres
  congr 1

/-! ### Polynomial-Time Oracle Evaluation of `evalDesc` and `verifyHistory` -/

/-- Bounded-width oracle version of `evalDesc` for an `A`-oracle circuit instance. -/
noncomputable def evalDescOracle (A : Language Bool) (c : OracleCircuitInst) (k : ℕ)
    (bs : List Bool) (u : ℕ × ℕ) : Option (List Bool) :=
  let n := c.1.1
  if !isValidDescBits n k bs then none
  else
    let uStar := descTermVertex k bs
    if !postOrderLt u uStar then none
    else
      let l := lcaLevel u uStar
      let rootVal :=
        if l == uStar.1 then
          if u.2.testBit (u.1 - 1 - uStar.1) then descRightChild n k bs
          else descLeftChild n k bs
        else descSlot n k bs l
      let depth := if l == uStar.1 then u.1 - (uStar.1 + 1) else u.1 - (l + 1)
      some (ggmEvalOracle A c rootVal depth u.2)

/-- On length-doubling oracle circuits, `evalDescOracle` agrees with `evalDesc`. -/
theorem evalDescOracle_eq_evalDesc (A : Language Bool) (c : OracleCircuitInst)
    (h2n : c.1.2 = 2 * c.1.1) (k : ℕ) (bs : List Bool) {u : ℕ × ℕ} (hu : IsTreeVertex k u) :
    evalDescOracle A c k bs u = evalDesc c.1.1 k (evalOracleInst A c) bs u := by
  unfold evalDescOracle
  rw [evalDesc_eq]
  dsimp only
  cases hv : isValidDescBits c.1.1 k bs with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hlt : postOrderLt u (descTermVertex k bs) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huStarV, huStarLt⟩ := isTreeVertex_descTermVertex hv
      obtain ⟨hlLe, _, _⟩ := lcaLevel_spec hu huStarV
      by_cases hlEq : lcaLevel u (descTermVertex k bs) = (descTermVertex k bs).1
      · simp only [hlEq, beq_self_eq_true, ↓reduceIte]
        congr 1
        apply ggmEvalOracle_eq_ggmNodeVal A c h2n
        split
        · exact length_descRightChild_of_valid hv
        · exact length_descLeftChild_of_valid hv
      · have hbeq : (lcaLevel u (descTermVertex k bs) == (descTermVertex k bs).1) = false :=
          beq_false_of_ne hlEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have hlk : lcaLevel u (descTermVertex k bs) < k := lt_of_le_of_lt hlLe (by omega)
        exact ggmEvalOracle_eq_ggmNodeVal A c h2n (length_descSlot_of_valid hv hlk) _ _

/-- `evalDescOracle A` is computable in polynomial time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_evalDescOracle (A : Language Bool) :
    ComputableInPolyTimeWithOracle A
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ)) =>
        evalDescOracle A p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encOracleCircuitInst encUnary)
        (encPair encBits (encPair encUnary encNat)))
      (encOption encBits) := by
  let encP := encPair (encPair encOracleCircuitInst encUnary)
    (encPair encBits (encPair encUnary encNat))
  have hc : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.1)
      encP encOracleCircuitInst := (ComputableInPolyTime.fst _ _).fst'
  have hk : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.2)
      encP encUnary := (ComputableInPolyTime.fst _ _).snd'
  have hn : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ)) => p.1.1.1.1)
      encP encUnary := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have hbs : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ)) => p.2.1)
      encP encBits := (ComputableInPolyTime.snd _ _).fst'
  have hu : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ)) => p.2.2)
      encP (encPair encUnary encNat) := (ComputableInPolyTime.snd _ _).snd'
  have huStar := computableInPolyTime_descTermVertex.comp (hk.prod hbs)
  have hl := computableInPolyTime_lcaLevel.comp (hu.prod huStar)
  have hlEq := ComputableInPolyTime.unary_beq hl huStar.fst'
  have hbit := computableInPolyTime_testBit.comp
    (hu.snd'.prod (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hu.fst' (ComputableInPolyTime.const 1)) huStar.fst'))
  have hchild := ComputableInPolyTime.ite' hbit
    (computableInPolyTime_descRightChild.comp ((hn.prod hk).prod hbs))
    (computableInPolyTime_descLeftChild.comp ((hn.prod hk).prod hbs))
  have hslot := computableInPolyTime_descSlot.comp (((hn.prod hk).prod hbs).prod hl)
  have hrootVal := ComputableInPolyTime.ite' hlEq hchild hslot
  have hdepth := ComputableInPolyTime.ite' hlEq
    (ComputableInPolyTime.unary_sub' hu.fst'
      (ComputableInPolyTime.unary_add' huStar.fst' (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.unary_sub' hu.fst'
      (ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.const 1)))
  have hggm := (computableInPolyTimeWithOracle_ggmEvalOracle A).preprocess
    ((hc.prod hrootVal).prod (hdepth.prod hu.snd'))
  have hvalid := computableInPolyTime_isValidDescBits.comp ((hn.prod hk).prod hbs)
  have hlt := computableInPolyTime_postOrderLt.comp (hu.prod huStar)
  have hok := ComputableInPolyTime.bool_and' hvalid hlt
  let postFn : ((OracleCircuitInst × ℕ) × (List Bool × (ℕ × ℕ))) → List Bool → Option (List Bool) :=
    fun p r =>
      if isValidDescBits p.1.1.1.1 p.1.2 p.2.1 &&
          postOrderLt p.2.2 (descTermVertex p.1.2 p.2.1) then
        some r
      else none
  have hpost : ComputableInPolyTime (fun pr => postFn pr.1 pr.2)
      (encPair encP encBits) (encOption encBits) :=
    ComputableInPolyTime.ite' (hok.comp (ComputableInPolyTime.fst encP encBits))
      ((ComputableInPolyTime.optionSome encBits).comp (ComputableInPolyTime.snd encP encBits))
      (ComputableInPolyTime.const none)
  have hres := hggm.map_with (g := postFn) hpost
  refine Eq.mp ?_ hres
  congr 1
  funext ⟨⟨c, k⟩, ⟨bs, u⟩⟩
  unfold evalDescOracle postFn
  dsimp only
  cases isValidDescBits c.1.1 k bs <;> cases postOrderLt u (descTermVertex k bs) <;> rfl

/-- Oracle verifier for `verifyHistory` on `allStringsLeaf` using `evalDescOracle`. -/
noncomputable def verifyHistoryOracle (A : Language Bool) (c : OracleCircuitInst) (k : ℕ)
    (bs w : List Bool) : Bool :=
  let n := c.1.1
  if !isValidDescBits n k bs then false
  else
    let uStar := descTermVertex k bs
    let i := boundedBinaryValue k (w.take k).reverse
    let j := decodeNat ((w.drop k).take k)
    let x := ((w.drop (2 * k)) ++ List.replicate n false).take n
    if evalOracleInst A c x == descOutput n k bs then false
    else if !isTreeVertexBool k (i, j) then true
    else if !postOrderLt (i, j) uStar then
      (evalDescOracle A c k bs (i, j)).isNone
    else if i == k then
      evalDescOracle A c k bs (i, j) == some (allStringsLeaf n j)
    else
      let v := (evalDescOracle A c k bs (i, j)).getD []
      let vL := (evalDescOracle A c k bs (leftChild (i, j))).getD []
      let vR := (evalDescOracle A c k bs (rightChild (i, j))).getD []
      (evalOracleInst A c v == vL ++ vR) && (!wordLt x v || (evalOracleInst A c x != vL ++ vR))

/-- On length-doubling oracle circuits, `verifyHistoryOracle` agrees with `verifyHistory`. -/
theorem verifyHistoryOracle_eq_verifyHistory (A : Language Bool) (c : OracleCircuitInst)
    (h2n : c.1.2 = 2 * c.1.1) (k : ℕ) (bs w : List Bool) :
    verifyHistoryOracle A c k bs w =
      verifyHistory c.1.1 k (evalOracleInst A c) (allStringsLeaf c.1.1) bs w := by
  unfold verifyHistoryOracle
  rw [verifyHistory_eq]
  dsimp only
  cases hv : isValidDescBits c.1.1 k bs with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · cases hV : isTreeVertexBool k (boundedBinaryValue k (w.take k).reverse,
          decodeNat ((w.drop k).take k)) with
      | false => rfl
      | true =>
        have hu : IsTreeVertex k (boundedBinaryValue k (w.take k).reverse,
            decodeNat ((w.drop k).take k)) := (isTreeVertexBool_eq_true_iff k _).mp hV
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [evalDescOracle_eq_evalDesc A c h2n k bs hu]
        split
        · rfl
        · by_cases hleaf : boundedBinaryValue k (w.take k).reverse = k
          · simp [hleaf]
          · have hne : (boundedBinaryValue k (w.take k).reverse == k) = false :=
              beq_false_of_ne hleaf
            have hi : (boundedBinaryValue k (w.take k).reverse,
                decodeNat ((w.drop k).take k)).1 < k := lt_of_le_of_ne hu.1 hleaf
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            rw [evalDescOracle_eq_evalDesc A c h2n k bs (isTreeVertex_leftChild hu hi),
              evalDescOracle_eq_evalDesc A c h2n k bs (isTreeVertex_rightChild hu hi)]

/-- `verifyHistoryOracle A` is computable in polynomial time with oracle `A`. -/
theorem computableInPolyTimeWithOracle_verifyHistoryOracle (A : Language Bool) :
    ComputableInPolyTimeWithOracle A
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        verifyHistoryOracle A p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encOracleCircuitInst encUnary) (encPair encBits encBits)) encBool := by
  let encP := encPair (encPair encOracleCircuitInst encUnary) (encPair encBits encBits)
  have hc : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.1)
      encP encOracleCircuitInst := (ComputableInPolyTime.fst _ _).fst'
  have hk : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.2)
      encP encUnary := (ComputableInPolyTime.fst _ _).snd'
  have hn : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.1.1.1.1)
      encP encUnary := (computableInPolyTime_oracleCircuitInst_parts.comp hc).fst'.fst'
  have hbs : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.2.1)
      encP encBits := (ComputableInPolyTime.snd _ _).fst'
  have hw : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => p.2.2)
      encP encBits := (ComputableInPolyTime.snd _ _).snd'
  have hi : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        boundedBinaryValue p.1.2 (p.2.2.take p.1.2).reverse) encP encUnary :=
    ComputableInPolyTime.bitsBoundedBinaryValueWithInput hk
      (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.bitsTakeWithInput hw hk))
  have hj : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        decodeNat ((p.2.2.drop p.1.2).take p.1.2)) encP encNat :=
    computableInPolyTime_decodeNat.comp
      (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hw hk) hk)
  have hu := hi.prod hj
  have h2k : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) => 2 * p.1.2) encP encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
  have hx : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        ((p.2.2.drop (2 * p.1.2)) ++ List.replicate p.1.1.1.1 false).take p.1.1.1.1)
      encP encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      ((ComputableInPolyTime.bitsDropWithInput hw h2k).bitsAppend
        ((ComputableInPolyTime.bitsReplicate false).comp hn)) hn
  have hleftU : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        leftChild (boundedBinaryValue p.1.2 (p.2.2.take p.1.2).reverse,
          decodeNat ((p.2.2.drop p.1.2).take p.1.2))) encP (encPair encUnary encNat) :=
    (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hj))
  have hrightU : ComputableInPolyTime
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        rightChild (boundedBinaryValue p.1.2 (p.2.2.take p.1.2).reverse,
          decodeNat ((p.2.2.drop p.1.2).take p.1.2))) encP (encPair encUnary encNat) :=
    (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)).prod
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hj))
        (ComputableInPolyTime.const 1))
  have hCx := computableInPolyTimeWithOracle_evalOracleInst A
    (hc.computableInPolyTimeWithOracle A) (hx.computableInPolyTimeWithOracle A)
  have heU := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs.prod hu))
  have heL := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs.prod hleftU))
  have heR := (computableInPolyTimeWithOracle_evalDescOracle A).preprocess
    ((hc.prod hk).prod (hbs.prod hrightU))
  have hvBits : ComputableInPolyTimeWithOracle A
      (fun p : (OracleCircuitInst × ℕ) × (List Bool × List Bool) =>
        (evalDescOracle A p.1.1 p.1.2 p.2.1
          (boundedBinaryValue p.1.2 (p.2.2.take p.1.2).reverse,
            decodeNat ((p.2.2.drop p.1.2).take p.1.2))).getD []) encP encBits :=
    heU.map (ComputableInPolyTime.optionGetDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const []))
  have hCv := computableInPolyTimeWithOracle_evalOracleInst A
    (hc.computableInPolyTimeWithOracle A) hvBits
  have hbundle := ((hCx.prod heU).prod (heL.prod heR)).prod hCv
  let encB := encPair (encPair (encPair encBits (encOption encBits))
    (encPair (encOption encBits) (encOption encBits))) encBits
  let postFn : ((OracleCircuitInst × ℕ) × (List Bool × List Bool)) →
      (((List Bool × Option (List Bool)) × (Option (List Bool) × Option (List Bool))) ×
        List Bool) → Bool := fun p b =>
    let n := p.1.1.1.1
    let k := p.1.2
    let bs := p.2.1
    let w := p.2.2
    let cx := b.1.1.1
    let eu := b.1.1.2
    let el := b.1.2.1
    let er := b.1.2.2
    let cv := b.2
    if !isValidDescBits n k bs then false
    else
      let uStar := descTermVertex k bs
      let i := boundedBinaryValue k (w.take k).reverse
      let j := decodeNat ((w.drop k).take k)
      let x := ((w.drop (2 * k)) ++ List.replicate n false).take n
      if cx == descOutput n k bs then false
      else if !isTreeVertexBool k (i, j) then true
      else if !postOrderLt (i, j) uStar then eu.isNone
      else if i == k then eu == some (allStringsLeaf n j)
      else
        let v := eu.getD []
        let vL := el.getD []
        let vR := er.getD []
        (cv == vL ++ vR) && (!wordLt x v || (cx != vL ++ vR))
  have hpost : ComputableInPolyTime (fun q => postFn q.1 q.2) (encPair encP encB) encBool := by
    have hp := ComputableInPolyTime.fst encP encB
    have hq := ComputableInPolyTime.snd encP encB
    have hcx := hq.fst'.fst'.fst'
    have heu := hq.fst'.fst'.snd'
    have hel := hq.fst'.snd'.fst'
    have her := hq.fst'.snd'.snd'
    have hcv := hq.snd'
    have hn' := hn.comp hp
    have hk' := hk.comp hp
    have hbs' := hbs.comp hp
    have hi' := hi.comp hp
    have hj' := hj.comp hp
    have hu' := hu.comp hp
    have hx' := hx.comp hp
    have hvalid := computableInPolyTime_isValidDescBits.comp ((hn'.prod hk').prod hbs')
    have hout := computableInPolyTime_descOutput.comp ((hn'.prod hk').prod hbs')
    have huStar := computableInPolyTime_descTermVertex.comp (hk'.prod hbs')
    have hV := computableInPolyTime_isTreeVertexBool.comp (hk'.prod hu')
    have hlt := computableInPolyTime_postOrderLt.comp (hu'.prod huStar)
    have hleaf := computableInPolyTime_allStringsLeaf.comp (hn'.prod hj')
    have hv := ComputableInPolyTime.optionGetDWithInput heu (ComputableInPolyTime.const [])
    have hvL := ComputableInPolyTime.optionGetDWithInput hel (ComputableInPolyTime.const [])
    have hvR := ComputableInPolyTime.optionGetDWithInput her (ComputableInPolyTime.const [])
    have hvLR := hvL.bitsAppend hvR
    have hbranchInt := ComputableInPolyTime.bool_and'
      (computableInPolyTime_beq hcv hvLR)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsWordLt hx' hv))
        (ComputableInPolyTime.bne hcx hvLR))
    have hbranchLeaf := computableInPolyTime_beq heu
      ((ComputableInPolyTime.optionSome encBits).comp hleaf)
    have hbranch4 := ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hi' hk')
      hbranchLeaf hbranchInt
    have hbranch3 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp hlt)
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome heu))
      hbranch4
    have hbranch2 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp hV) (ComputableInPolyTime.const true) hbranch3
    have hbranch1 := ComputableInPolyTime.ite'
      (computableInPolyTime_beq hcx hout) (ComputableInPolyTime.const false) hbranch2
    have hbranch0 := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_not.comp hvalid) (ComputableInPolyTime.const false) hbranch1
    refine hbranch0.of_enc_eq fun q => ?_
    congr 1
    rcases q with ⟨p, ⟨⟨⟨cx, eu⟩, ⟨el, er⟩⟩, cv⟩⟩
    cases eu <;> rfl
  exact hbundle.map_with (g := postFn) hpost

end Papers.arxiv_2310_17762
