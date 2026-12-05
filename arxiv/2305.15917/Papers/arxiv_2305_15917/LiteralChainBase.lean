module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.Counterexamples
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Literal Chain Membership Problem and Polynomial-Time `SAT` Reduction

This module defines the literal chain membership decision problem `LiteralChainPairLang` on
4-consistent, globally consistent TOP-composed POT networks (`main.tex:419-436, 707`), constructs
the many-one reduction `satToLiteralChain` from `Cslib.Complexity.SAT`, proves
`computableInPolyTime_satToLiteralChain`, and establishes the node-index and multi-relational
network characterization lemmas used in `LiteralChainNPHard.lean`.
-/

public section

namespace Papers.arxiv_2305_15917

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Decision Problem: Literal Chain Membership on 4-Consistent TOP Networks -/

/-- A concrete instance of the literal chain membership problem: a POT instance `pot`, a TOP
layer assignment `cls : List ℕ` (inducing `poOfLayer (fun i => cls.getD i.val 0)`), and a target
ordered pair `(targetA, targetB)`. -/
@[ext]
public structure LiteralChainPairInstance where
  /-- Underlying POT instance. -/
  pot : RawPotInstance
  /-- Layer index for each variable `0 .. pot.numVars - 1` defining the TOP `P`. -/
  cls : List ℕ
  /-- First variable of the target pair. -/
  targetA : ℕ
  /-- Second variable of the target pair. -/
  targetB : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `LiteralChainPairInstance` with `cls`, `targetA`, and `targetB` in unary. -/
@[expose]
public def encLiteralChainPairInstance : LiteralChainPairInstance ↪ List Bool :=
  ⟨fun inst =>
      encPair (encPair encRawPotInstance (encList encUnary))
        (encPair encUnary encUnary)
        ((inst.pot, inst.cls), (inst.targetA, inst.targetB)),
    fun a b h => by
      have h' := (encPair (encPair encRawPotInstance (encList encUnary))
        (encPair encUnary encUnary)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl⟩

/-- The literal chain membership decision problem on 4-consistent, globally consistent TOP-composed
POT networks (`main.tex:419-436, 707`). -/
@[expose]
public def LiteralChainPairLang : Set LiteralChainPairInstance :=
  { inst |
    ∃ (hA : inst.targetA < inst.pot.numVars) (hB : inst.targetB < inst.pot.numVars),
      let P : PartialOrder (Fin inst.pot.numVars) := poOfLayer fun i => inst.cls.getD i.val 0
      let f : MultiRelNet (Fin inst.pot.numVars) := inst.pot.toMultiRelNet
      IsTOP P ∧
      composePO P f = f ∧
      IsFourConsistent f ∧
      IsConsistentMultiRelNet f ∧
      ∃ x y C, IsChain P f x y C ∧ ∃ L ∈ C, (⟨inst.targetA, hA⟩, ⟨inst.targetB, hB⟩) ∈ L }

/-! ### Polynomial-Time Reduction from `SAT` -/

/-- Node metadata used during the reduction: `(((idx, kind), layer), (var, pol))`.
Kinds: `0 = x`, `1 = a_init`, `2 = b_init`, `3 = a_lit`, `4 = b_lit`, `5 = a_end`, `6 = b_end`,
`7 = y`. -/
public abbrev SatNode := ((ℕ × ℕ) × ℕ) × (ℕ × Bool)

/-- Encoding of `SatNode`. -/
@[expose]
public def encSatNode : SatNode ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encNat encBool)

/-- Flatten a CNF formula into `(clauseIndex, (var, pol))` occurrences. -/
@[expose]
public def flatLits (φ : CNF ℕ) : List (ℕ × (ℕ × Bool)) :=
  φ.zipIdx.flatMap fun jc => jc.1.map fun l => (jc.2, l)

/-- Build the node list of length `2 * (flatLits φ).length + 6`. -/
@[expose]
public def satNodes (φ : CNF ℕ) : List SatNode :=
  let fl := flatLits φ
  let K := fl.length
  let m := φ.length
  let mid : List SatNode := fl.zipIdx.flatMap fun p =>
    [ (((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2),
      (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ]
  [ (((0, 0), 0), (0, false)),
    (((1, 1), 1), (0, false)),
    (((2, 2), 1), (0, false)) ] ++
  mid ++
  [ (((3 + 2 * K, 5), m + 2), (0, false)),
    (((4 + 2 * K, 6), m + 2), (0, false)),
    (((5 + 2 * K, 7), m + 3), (0, false)) ]

/-- Relation mask `(hasLt, hasGt, hasPar, hasEq)` for an ordered pair `u.idx < v.idx`. -/
@[expose]
public def satEdgeMask (u v : SatNode) : (Bool × Bool) × (Bool × Bool) :=
  let ui := u.1.1.1; let ku := u.1.1.2; let lu := u.1.2; let vu := u.2.1; let pu := u.2.2
  let vi := v.1.1.1; let kv := v.1.1.2; let lv := v.1.2; let vv := v.2.1; let pv := v.2.2
  let isA := fun k => k == 1 || k == 3 || k == 5
  let isB := fun k => k == 2 || k == 4 || k == 6
  let isComp := (ku == 3 || ku == 4) && (kv == 3 || kv == 4) && (vu == vv) && (pu != pv)
  if lu == lv then
    if (ku == 1 && kv == 2) || (ku == 5 && kv == 6) ||
        (ku == 3 && kv == 4 && ui + 1 == vi) then
      ((true, true), (false, false))
    else
      ((false, false), (true, false))
  else if (ku == 0 && kv == 7) || (ku == 0 && kv == 5) ||
      (ku == 2 && kv == 7) || (ku == 2 && kv == 5) ||
      (ku == 4 && isA kv) then
    ((false, false), (true, false))
  else if (ku == 0 && kv == 2) || (ku == 5 && kv == 7) ||
      (isA ku && isB kv && (lv == lu + 1) && !isComp) then
    ((true, false), (false, false))
  else if ((isA ku && isA kv) || (isB ku && isB kv)) && isComp then
    ((false, false), (true, false))
  else
    ((true, false), (true, false))

/-- Same-layer branch of `satEdgeMask`. -/
public theorem satEdgeMask_sameLayer (u v : SatNode) (hl : u.1.2 = v.1.2) :
    satEdgeMask u v =
      if (u.1.1.2 == 1 && v.1.1.2 == 2) || (u.1.1.2 == 5 && v.1.1.2 == 6) ||
          (u.1.1.2 == 3 && v.1.1.2 == 4 && u.1.1.1 + 1 == v.1.1.1) then
        ((true, true), (false, false))
      else
        ((false, false), (true, false)) := by
  unfold satEdgeMask; simp [hl]

/-- Distinct-layer branch of `satEdgeMask`. -/
public theorem satEdgeMask_diffLayer (u v : SatNode) (hl : u.1.2 ≠ v.1.2) :
    satEdgeMask u v =
      let ku := u.1.1.2; let kv := v.1.1.2
      let isA := fun k => k == 1 || k == 3 || k == 5
      let isB := fun k => k == 2 || k == 4 || k == 6
      let isComp := (ku == 3 || ku == 4) && (kv == 3 || kv == 4) &&
        (u.2.1 == v.2.1) && (u.2.2 != v.2.2)
      if (ku == 0 && kv == 7) || (ku == 0 && kv == 5) ||
          (ku == 2 && kv == 7) || (ku == 2 && kv == 5) || (ku == 4 && isA kv) then
        ((false, false), (true, false))
      else if (ku == 0 && kv == 2) || (ku == 5 && kv == 7) ||
          (isA ku && isB kv && (v.1.2 == u.1.2 + 1) && !isComp) then
        ((true, false), (false, false))
      else if ((isA ku && isA kv) || (isB ku && isB kv)) && isComp then
        ((false, false), (true, false))
      else
        ((true, false), (true, false)) := by
  unfold satEdgeMask; simp [beq_false_of_ne hl]

/-- Constraint emitted for an ordered pair `(u, v)` (`u.idx ≤ v.idx`). -/
public def mkSatConstraint (u v : SatNode) : RawConstraint :=
  if u.1.1.1 == v.1.1.1 then
    ⟨u.1.1.1, v.1.1.1, false, false, false, true⟩
  else
    let mask := satEdgeMask u v
    ⟨u.1.1.1, v.1.1.1, mask.1.1, mask.1.2, mask.2.1, mask.2.2⟩

/-- Fixed 2-variable NO instance used when `φ` contains an empty clause. -/
@[expose]
public def noChainInstance : LiteralChainPairInstance where
  pot := ⟨2, [⟨0, 1, true, true, false, false⟩]⟩
  cls := [0, 0]
  targetA := 0
  targetB := 1

/-- Strict TOP layer list `[0, 1, 1, 2, 2, ..., K+1, K+1, K+2, K+2, K+3]` giving every literal
pair its own size-2 TOP layer (`cls i = (i + 1) / 2`), guaranteeing `IsTOP P`. -/
@[expose]
public def satTopLayers (φ : CNF ℕ) : List ℕ :=
  let K := (flatLits φ).length
  [0, 1, 1] ++
  ((flatLits φ).zipIdx.flatMap fun p => [p.2 + 2, p.2 + 2]) ++
  [K + 2, K + 2, K + 3]

/-- Build the literal chain instance from a CNF formula `φ` with no empty clauses. -/
@[expose]
public def satBuildInstance (φ : CNF ℕ) : LiteralChainPairInstance :=
  let ns := satNodes φ
  let cs := ns.flatMap fun u =>
    (ns.filter fun v => decide (u.1.1.1 ≤ v.1.1.1)).map fun v => mkSatConstraint u v
  ⟨⟨ns.length, cs⟩, satTopLayers φ, 1, 2⟩

/-- Many-one reduction from `SAT` to `LiteralChainPairLang`. -/
@[expose]
public def satToLiteralChain (φ : CNF ℕ) : LiteralChainPairInstance :=
  if φ.any List.isEmpty then noChainInstance else satBuildInstance φ

/-! ### Polynomial-Time Computability of `satToLiteralChain` -/

private theorem computableInPolyTime_flatLits :
    ComputableInPolyTime flatLits encCNF (encList (encPair encUnary (encPair encNat encBool))) := by
  unfold flatLits
  have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx)
      encCNF (encList (encPair (encList (encPair encNat encBool)) encUnary)) :=
    ComputableInPolyTime.zipIdx (encList (encPair encNat encBool))
  refine ComputableInPolyTime.flatMapWithInput hzip ?_
  have h1 : ComputableInPolyTime
      (fun p : CNF ℕ × (List (ℕ × Bool) × ℕ) => p.2.2)
      (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary)) encUnary := by fun_prop
  have h2 : ComputableInPolyTime
      (fun p : CNF ℕ × (List (ℕ × Bool) × ℕ) => p.2.1)
      (encPair encCNF (encPair (encList (encPair encNat encBool)) encUnary))
      (encList (encPair encNat encBool)) := by fun_prop
  exact ComputableInPolyTime.mapWith
    (by fun_prop : ComputableInPolyTime (fun p : ℕ × (ℕ × Bool) => p)
      (encPair encUnary (encPair encNat encBool)) (encPair encUnary (encPair encNat encBool)))
    h1 h2

private theorem computableInPolyTime_satNodes :
    ComputableInPolyTime satNodes encCNF (encList encSatNode) := by
  unfold satNodes
  let encFL := encPair encUnary (encPair encNat encBool)
  have hfl : ComputableInPolyTime flatLits encCNF (encList encFL) :=
    computableInPolyTime_flatLits
  have hK : ComputableInPolyTime (fun φ : CNF ℕ => (flatLits φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encFL).comp hfl
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    ComputableInPolyTime.length_list (encList (encPair encNat encBool))
  have hmid : ComputableInPolyTime
      (fun φ : CNF ℕ => (flatLits φ).zipIdx.flatMap fun p =>
        [ (((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2),
          (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ])
      encCNF (encList encSatNode) := by
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ => (flatLits φ).zipIdx)
        encCNF (encList (encPair encFL encUnary)) :=
      (ComputableInPolyTime.zipIdx encFL).comp hfl
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    let encQ := encPair encCNF (encPair encFL encUnary)
    have hid : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q) encQ encQ :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hidx : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.2) encQ encUnary := hid.snd'.snd'
    have hlay : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.1.1) encQ encUnary := hid.snd'.fst'.fst'
    have hlit : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.1.2) encQ (encPair encNat encBool) :=
      hid.snd'.fst'.snd'
    have h2t : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => 2 * q.2.2) encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hidx)
    have hl : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.1.1 + 2) encQ encUnary :=
      ComputableInPolyTime.unary_add.comp (hlay.prod (ComputableInPolyTime.const 2))
    have h3 : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) =>
          ((((3 + 2 * q.2.2, 3), q.2.1.1 + 2), q.2.1.2) : SatNode)) encQ encSatNode :=
      (((ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 3).prod h2t)).prod
        (ComputableInPolyTime.const 3)).prod hl).prod hlit
    have h4 : ComputableInPolyTime
        (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) =>
          ((((4 + 2 * q.2.2, 4), q.2.1.1 + 2), q.2.1.2) : SatNode)) encQ encSatNode :=
      (((ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 4).prod h2t)).prod
        (ComputableInPolyTime.const 4)).prod hl).prod hlit
    refine ((ComputableInPolyTime.cons encSatNode).comp
      (h3.prod ((ComputableInPolyTime.cons encSatNode).comp
        (h4.prod (ComputableInPolyTime.const (encIn := encQ)
          (encOut := encList encSatNode) []))))).of_enc_eq fun _ => rfl
  have h2K : ComputableInPolyTime (fun φ : CNF ℕ => 2 * (flatLits φ).length) encCNF encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hK)
  have htail : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        [ ((((3 + 2 * (flatLits φ).length, 5), φ.length + 2), (0, false)) : SatNode),
          (((4 + 2 * (flatLits φ).length, 6), φ.length + 2), (0, false)),
          (((5 + 2 * (flatLits φ).length, 7), φ.length + 3), (0, false)) ])
      encCNF (encList encSatNode) := by
    have ha3 := ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 3).prod h2K)
    have ha4 := ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 4).prod h2K)
    have ha5 := ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 5).prod h2K)
    have hm2 := ComputableInPolyTime.unary_add.comp (hm.prod (ComputableInPolyTime.const 2))
    have hm3 := ComputableInPolyTime.unary_add.comp (hm.prod (ComputableInPolyTime.const 3))
    have hn1 := ((ha3.prod
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encUnary) 5)).prod hm2).prod
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encPair encNat encBool) (0, false))
    have hn2 := ((ha4.prod
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encUnary) 6)).prod hm2).prod
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encPair encNat encBool) (0, false))
    have hn3 := ((ha5.prod
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encUnary) 7)).prod hm3).prod
      (ComputableInPolyTime.const (encIn := encCNF) (encOut := encPair encNat encBool) (0, false))
    exact ((ComputableInPolyTime.cons encSatNode).comp
      (hn1.prod ((ComputableInPolyTime.cons encSatNode).comp
        (hn2.prod ((ComputableInPolyTime.cons encSatNode).comp
          (hn3.prod (ComputableInPolyTime.const (encIn := encCNF)
            (encOut := encList encSatNode) []))))))).of_enc_eq fun _ => rfl
  have hhead : ComputableInPolyTime
      (fun _ : CNF ℕ =>
        [ ((((0, 0), 0), (0, false)) : SatNode),
          (((1, 1), 1), (0, false)),
          (((2, 2), 1), (0, false)) ]) encCNF (encList encSatNode) :=
    ComputableInPolyTime.const _
  exact ((ComputableInPolyTime.listAppend encSatNode).comp
    (((ComputableInPolyTime.listAppend encSatNode).comp
      (hhead.prod hmid)).prod htail)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_satEdgeMask :
    ComputableInPolyTime (fun p : SatNode × SatNode => satEdgeMask p.1 p.2)
      (encPair encSatNode encSatNode)
      (encPair (encPair encBool encBool) (encPair encBool encBool)) := by
  let encP := encPair encSatNode encSatNode
  have hui : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.1.1.1) encP encUnary := by
    fun_prop
  have hku : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.1.1.2) encP encUnary := by
    fun_prop
  have hlu : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.1.2) encP encUnary := by
    fun_prop
  have hvu : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.2.1) encP encNat := by
    fun_prop
  have hpu : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.2.2) encP encBool := by
    fun_prop
  have hvi : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.1.1.1) encP encUnary := by
    fun_prop
  have hkv : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.1.1.2) encP encUnary := by
    fun_prop
  have hlv : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.1.2) encP encUnary := by
    fun_prop
  have hvv : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.2.1) encP encNat := by
    fun_prop
  have hpv : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.2.2) encP encBool := by
    fun_prop
  have b_and := ComputableInPolyTime.bool_and
  have b_or := ComputableInPolyTime.bool_or
  have b_not := ComputableInPolyTime.bool_not
  have beqU := fun (f g : SatNode × SatNode → ℕ)
      (hf : ComputableInPolyTime f encP encUnary) (hg : ComputableInPolyTime g encP encUnary) =>
    hf.beq hg
  have eqk : ∀ {f : SatNode × SatNode → ℕ}, ComputableInPolyTime f encP encUnary → ∀ c : ℕ,
      ComputableInPolyTime (fun p => f p == c) encP encBool :=
    fun h c => h.beq (ComputableInPolyTime.const c)
  have hisA : ∀ {f : SatNode × SatNode → ℕ}, ComputableInPolyTime f encP encUnary →
      ComputableInPolyTime (fun p => f p == 1 || f p == 3 || f p == 5) encP encBool :=
    fun hk => b_or.comp ((b_or.comp ((eqk hk 1).prod (eqk hk 3))).prod (eqk hk 5))
  have hisB : ∀ {f : SatNode × SatNode → ℕ}, ComputableInPolyTime f encP encUnary →
      ComputableInPolyTime (fun p => f p == 2 || f p == 4 || f p == 6) encP encBool :=
    fun hk => b_or.comp ((b_or.comp ((eqk hk 2).prod (eqk hk 4))).prod (eqk hk 6))
  have hisComp : ComputableInPolyTime
      (fun p : SatNode × SatNode =>
        (p.1.1.1.2 == 3 || p.1.1.1.2 == 4) && (p.2.1.1.2 == 3 || p.2.1.1.2 == 4) &&
        (p.1.2.1 == p.2.2.1) && (p.1.2.2 != p.2.2.2)) encP encBool :=
    b_and.comp ((b_and.comp ((b_and.comp
      ((b_or.comp ((eqk hku 3).prod (eqk hku 4))).prod
        (b_or.comp ((eqk hkv 3).prod (eqk hkv 4))))).prod
      (hvu.beq hvv))).prod (b_not.comp (hpu.beq hpv)))
  have hsp : ComputableInPolyTime
      (fun p : SatNode × SatNode =>
        (p.1.1.1.2 == 1 && p.2.1.1.2 == 2) || (p.1.1.1.2 == 5 && p.2.1.1.2 == 6) ||
        (p.1.1.1.2 == 3 && p.2.1.1.2 == 4 && p.1.1.1.1 + 1 == p.2.1.1.1)) encP encBool := by
    have hui1 := ComputableInPolyTime.unary_add.comp (hui.prod (ComputableInPolyTime.const 1))
    exact b_or.comp ((b_or.comp
      ((b_and.comp ((eqk hku 1).prod (eqk hkv 2))).prod
        (b_and.comp ((eqk hku 5).prod (eqk hkv 6))))).prod
      (b_and.comp ((b_and.comp ((eqk hku 3).prod (eqk hkv 4))).prod (hui1.beq hvi))))
  have hc1 : ComputableInPolyTime
      (fun p : SatNode × SatNode =>
        (p.1.1.1.2 == 0 && p.2.1.1.2 == 7) || (p.1.1.1.2 == 0 && p.2.1.1.2 == 5) ||
        (p.1.1.1.2 == 2 && p.2.1.1.2 == 7) || (p.1.1.1.2 == 2 && p.2.1.1.2 == 5) ||
        (p.1.1.1.2 == 4 && (p.2.1.1.2 == 1 || p.2.1.1.2 == 3 || p.2.1.1.2 == 5))) encP encBool :=
    b_or.comp ((b_or.comp ((b_or.comp ((b_or.comp
      ((b_and.comp ((eqk hku 0).prod (eqk hkv 7))).prod
        (b_and.comp ((eqk hku 0).prod (eqk hkv 5))))).prod
      (b_and.comp ((eqk hku 2).prod (eqk hkv 7))))).prod
      (b_and.comp ((eqk hku 2).prod (eqk hkv 5))))).prod
      (b_and.comp ((eqk hku 4).prod (hisA hkv))))
  have hc2 : ComputableInPolyTime
      (fun p : SatNode × SatNode =>
        (p.1.1.1.2 == 0 && p.2.1.1.2 == 2) || (p.1.1.1.2 == 5 && p.2.1.1.2 == 7) ||
        ((p.1.1.1.2 == 1 || p.1.1.1.2 == 3 || p.1.1.1.2 == 5) &&
          (p.2.1.1.2 == 2 || p.2.1.1.2 == 4 || p.2.1.1.2 == 6) &&
          (p.2.1.2 == p.1.1.2 + 1) &&
          !((p.1.1.1.2 == 3 || p.1.1.1.2 == 4) && (p.2.1.1.2 == 3 || p.2.1.1.2 == 4) &&
            (p.1.2.1 == p.2.2.1) && (p.1.2.2 != p.2.2.2)))) encP encBool := by
    have hlu1 := ComputableInPolyTime.unary_add.comp (hlu.prod (ComputableInPolyTime.const 1))
    exact b_or.comp ((b_or.comp
      ((b_and.comp ((eqk hku 0).prod (eqk hkv 2))).prod
        (b_and.comp ((eqk hku 5).prod (eqk hkv 7))))).prod
      (b_and.comp ((b_and.comp ((b_and.comp ((hisA hku).prod (hisB hkv))).prod
        (hlv.beq hlu1))).prod (b_not.comp hisComp))))
  have hc3 : ComputableInPolyTime
      (fun p : SatNode × SatNode =>
        (((p.1.1.1.2 == 1 || p.1.1.1.2 == 3 || p.1.1.1.2 == 5) &&
          (p.2.1.1.2 == 1 || p.2.1.1.2 == 3 || p.2.1.1.2 == 5)) ||
         ((p.1.1.1.2 == 2 || p.1.1.1.2 == 4 || p.1.1.1.2 == 6) &&
          (p.2.1.1.2 == 2 || p.2.1.1.2 == 4 || p.2.1.1.2 == 6))) &&
        ((p.1.1.1.2 == 3 || p.1.1.1.2 == 4) && (p.2.1.1.2 == 3 || p.2.1.1.2 == 4) &&
          (p.1.2.1 == p.2.2.1) && (p.1.2.2 != p.2.2.2))) encP encBool :=
    b_and.comp ((b_or.comp ((b_and.comp ((hisA hku).prod (hisA hkv))).prod
      (b_and.comp ((hisB hku).prod (hisB hkv))))).prod hisComp)
  unfold satEdgeMask
  exact (beqU _ _ hlu hlv).ite
    (hsp.ite (ComputableInPolyTime.const ((true, true), (false, false)))
      (ComputableInPolyTime.const ((false, false), (true, false))))
    (hc1.ite (ComputableInPolyTime.const ((false, false), (true, false)))
      (hc2.ite (ComputableInPolyTime.const ((true, false), (false, false)))
        (hc3.ite (ComputableInPolyTime.const ((false, false), (true, false)))
          (ComputableInPolyTime.const ((true, false), (true, false))))))

private theorem computableInPolyTime_mkSatConstraint :
    ComputableInPolyTime (fun p : SatNode × SatNode => mkSatConstraint p.1 p.2)
      (encPair encSatNode encSatNode) encRawConstraint := by
  have hmk : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool))) =>
        (⟨p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩ : RawConstraint))
      (encPair (encPair encNat encNat)
        (encPair (encPair encBool encBool) (encPair encBool encBool)))
      encRawConstraint :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hmask : ComputableInPolyTime
      (fun p : SatNode × SatNode =>
        if p.1.1.1.1 == p.2.1.1.1 then ((false, false), (false, true))
        else satEdgeMask p.1 p.2)
      (encPair encSatNode encSatNode)
      (encPair (encPair encBool encBool) (encPair encBool encBool)) := by
    have hcond : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.1.1.1 == p.2.1.1.1)
        (encPair encSatNode encSatNode) encBool := by
      have h1 : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.1.1.1)
          (encPair encSatNode encSatNode) encUnary := by fun_prop
      have h2 : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.1.1.1)
          (encPair encSatNode encSatNode) encUnary := by fun_prop
      exact h1.beq h2
    exact hcond.ite (ComputableInPolyTime.const _) computableInPolyTime_satEdgeMask
  have hui : ComputableInPolyTime (fun p : SatNode × SatNode => p.1.1.1.1)
      (encPair encSatNode encSatNode) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hvi : ComputableInPolyTime (fun p : SatNode × SatNode => p.2.1.1.1)
      (encPair encSatNode encSatNode) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  refine (hmk.comp ((hui.prod hvi).prod hmask)).of_enc_eq fun p => ?_
  unfold mkSatConstraint
  simp only [Function.comp_apply]
  split_ifs with h <;> simp

/-- The reduction `satToLiteralChain` is computable in polynomial time. -/
public theorem computableInPolyTime_satToLiteralChain :
    ComputableInPolyTime satToLiteralChain encCNF encLiteralChainPairInstance := by
  unfold satToLiteralChain
  have hcond : ComputableInPolyTime (fun φ : CNF ℕ => φ.any List.isEmpty) encCNF encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    exact (ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp (by fun_prop)
  have hbuild : ComputableInPolyTime satBuildInstance encCNF encLiteralChainPairInstance := by
    unfold satBuildInstance
    have hns := computableInPolyTime_satNodes
    have hcs : ComputableInPolyTime
        (fun φ : CNF ℕ => (satNodes φ).flatMap fun u =>
          ((satNodes φ).filter fun v => decide (u.1.1.1 ≤ v.1.1.1)).map fun v =>
            mkSatConstraint u v)
        encCNF (encList encRawConstraint) := by
      refine ComputableInPolyTime.flatMapWithInput hns ?_
      let encCS := encPair encCNF encSatNode
      have hidCS : ComputableInPolyTime (fun p : CNF ℕ × SatNode => p) encCS encCS :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have hfilt : ComputableInPolyTime
          (fun p : CNF ℕ × SatNode =>
            (satNodes p.1).filter fun v => decide (p.2.1.1.1 ≤ v.1.1.1))
          encCS (encList encSatNode) := by
        refine ComputableInPolyTime.filterWithInput (hns.comp hidCS.fst') ?_
        let encF := encPair encCS encSatNode
        have hidF : ComputableInPolyTime (fun q : (CNF ℕ × SatNode) × SatNode => q) encF encF :=
          ComputableInPolyTime.of_eq fun _ => rfl
        exact ComputableInPolyTime.unary_le' hidF.fst'.snd'.fst'.fst'.fst'
          hidF.snd'.fst'.fst'.fst'
      exact ComputableInPolyTime.mapWith computableInPolyTime_mkSatConstraint hidCS.snd' hfilt
    have hlen : ComputableInPolyTime (fun φ : CNF ℕ => (satNodes φ).length) encCNF encUnary :=
      (ComputableInPolyTime.length_list encSatNode).comp hns
    have hpot : ComputableInPolyTime
        (fun φ : CNF ℕ => (⟨(satNodes φ).length, (satNodes φ).flatMap fun u =>
          ((satNodes φ).filter fun v => decide (u.1.1.1 ≤ v.1.1.1)).map fun v =>
            mkSatConstraint u v⟩ : RawPotInstance))
        encCNF encRawPotInstance :=
      (ComputableInPolyTime.of_eq (fun _ => rfl)).comp (hlen.prod hcs)
    have hcls : ComputableInPolyTime satTopLayers encCNF (encList encUnary) := by
      unfold satTopLayers
      let encFL := encPair encUnary (encPair encNat encBool)
      have hfl := computableInPolyTime_flatLits
      have hK : ComputableInPolyTime (fun φ : CNF ℕ => (flatLits φ).length) encCNF encUnary :=
        (ComputableInPolyTime.length_list encFL).comp hfl
      have hzip : ComputableInPolyTime (fun φ : CNF ℕ => (flatLits φ).zipIdx)
          encCNF (encList (encPair encFL encUnary)) :=
        (ComputableInPolyTime.zipIdx encFL).comp hfl
      have hmid : ComputableInPolyTime
          (fun φ : CNF ℕ => (flatLits φ).zipIdx.flatMap fun p => [p.2 + 2, p.2 + 2])
          encCNF (encList encUnary) := by
        refine ComputableInPolyTime.flatMapWithInput hzip ?_
        let encM := encPair encCNF (encPair encFL encUnary)
        have hidM : ComputableInPolyTime (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q)
            encM encM := ComputableInPolyTime.of_eq fun _ => rfl
        have hidx : ComputableInPolyTime
            (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.2) encM encUnary := hidM.snd'.snd'
        have hp2 : ComputableInPolyTime
            (fun q : CNF ℕ × ((ℕ × (ℕ × Bool)) × ℕ) => q.2.2 + 2) encM encUnary :=
          ComputableInPolyTime.unary_add.comp (hidx.prod (ComputableInPolyTime.const 2))
        refine ((ComputableInPolyTime.cons encUnary).comp
          (hp2.prod ((ComputableInPolyTime.cons encUnary).comp
            (hp2.prod (ComputableInPolyTime.const (encIn := encM)
              (encOut := encList encUnary) []))))).of_enc_eq fun _ => rfl
      have htail : ComputableInPolyTime
          (fun φ : CNF ℕ => [(flatLits φ).length + 2, (flatLits φ).length + 2,
            (flatLits φ).length + 3])
          encCNF (encList encUnary) := by
        have hk2 := ComputableInPolyTime.unary_add.comp (hK.prod (ComputableInPolyTime.const 2))
        have hk3 := ComputableInPolyTime.unary_add.comp (hK.prod (ComputableInPolyTime.const 3))
        refine ((ComputableInPolyTime.cons encUnary).comp
          (hk2.prod ((ComputableInPolyTime.cons encUnary).comp
            (hk2.prod ((ComputableInPolyTime.cons encUnary).comp
              (hk3.prod (ComputableInPolyTime.const
                (encIn := encCNF) (encOut := encList encUnary) []))))))).of_enc_eq fun _ => rfl
      have hhead : ComputableInPolyTime (fun _ : CNF ℕ => [0, 1, 1]) encCNF (encList encUnary) :=
        ComputableInPolyTime.const _
      exact ((ComputableInPolyTime.listAppend encUnary).comp
        (((ComputableInPolyTime.listAppend encUnary).comp (hhead.prod hmid)).prod htail)).of_enc_eq
        fun _ => rfl
    have hwrap : ComputableInPolyTime
        (fun p : (RawPotInstance × List ℕ) × (ℕ × ℕ) =>
          (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : LiteralChainPairInstance))
        (encPair (encPair encRawPotInstance (encList encUnary)) (encPair encUnary encUnary))
        encLiteralChainPairInstance :=
      ComputableInPolyTime.of_eq fun _ => rfl
    refine (hwrap.comp ((hpot.prod hcls).prod
      (ComputableInPolyTime.const (encIn := encCNF)
        (encOut := encPair encUnary encUnary) (1, 2)))).of_enc_eq fun _ => rfl
  exact hcond.ite (ComputableInPolyTime.const noChainInstance) hbuild

/-! ### Structural Lemmas for `satNodes` and `satBuildInstance` -/

/-- Exact length of `satNodes φ`. -/
public theorem satNodes_length (φ : CNF ℕ) :
    (satNodes φ).length = 2 * (flatLits φ).length + 6 := by
  unfold satNodes
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hmid : ((flatLits φ).zipIdx.flatMap fun p =>
      [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
        (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ]).length = 2 * (flatLits φ).length := by
    rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_zipIdx]
    omega
  omega

/-- Exact middle-node lookup for literal pair `t < (flatLits φ).length`. -/
public theorem satNodes_mid_pair (φ : CNF ℕ) (t : ℕ) (ht : t < (flatLits φ).length) :
    ((satNodes φ)[3 + 2 * t]'(by rw [satNodes_length]; omega)) =
      (((3 + 2 * t, 3), ((flatLits φ)[t]).1 + 2), ((flatLits φ)[t]).2) ∧
    ((satNodes φ)[4 + 2 * t]'(by rw [satNodes_length]; omega)) =
      (((4 + 2 * t, 4), ((flatLits φ)[t]).1 + 2), ((flatLits φ)[t]).2) := by
  set fl := flatLits φ
  set mid : List SatNode := fl.zipIdx.flatMap fun p =>
    [ (((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2),
      (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ]
  have hmid_len : mid.length = 2 * fl.length := by
    simp only [mid, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_zipIdx]
    omega
  have hgen : ∀ (l : List ((ℕ × (ℕ × Bool)) × ℕ)) (j : ℕ) (hj : j < l.length),
      (l.flatMap fun p =>
        [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
          (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ])[2 * j]'(by
        rw [List.length_flatMap]; simp [List.sum_replicate]; omega) =
        (((3 + 2 * (l[j]).2, 3), (l[j]).1.1 + 2), (l[j]).1.2) ∧
      (l.flatMap fun p =>
        [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
          (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ])[2 * j + 1]'(by
        rw [List.length_flatMap]; simp [List.sum_replicate]; omega) =
        (((4 + 2 * (l[j]).2, 4), (l[j]).1.1 + 2), (l[j]).1.2) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a rest ih =>
      intro j hj
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rcases j with _ | j'
      · simp
      · have h1 : 2 * (j' + 1) = 2 * j' + 2 := by omega
        simp only [h1, List.getElem_cons_succ]
        exact ih j' (by simp at hj; omega)
  have hget_l : ∀ (k : ℕ) (hk : k < (satNodes φ).length),
      (satNodes φ)[k]'hk =
        (([ (((0, 0), 0), (0, false)),
            (((1, 1), 1), (0, false)),
            (((2, 2), 1), (0, false)) ] ++ mid) ++
         [ (((3 + 2 * fl.length, 5), φ.length + 2), (0, false)),
           (((4 + 2 * fl.length, 6), φ.length + 2), (0, false)),
           (((5 + 2 * fl.length, 7), φ.length + 3), (0, false)) ])[k]'(by
          simpa [satNodes, fl, mid] using hk) := fun _ _ => rfl
  constructor
  · rw [hget_l, List.getElem_append_left (by simp [hmid_len]; omega),
        List.getElem_append_right (by simp)]
    have h1 := (hgen fl.zipIdx t (by simpa)).1
    simp only [List.getElem_zipIdx, zero_add] at h1
    simpa [mid, fl, show 3 + 2 * t - 3 = 2 * t by omega] using h1
  · rw [hget_l, List.getElem_append_left (by simp [hmid_len]; omega),
        List.getElem_append_right (by simp; omega)]
    have h2 := (hgen fl.zipIdx t (by simpa)).2
    simp only [List.getElem_zipIdx, zero_add] at h2
    simpa [mid, fl, show 4 + 2 * t - 3 = 2 * t + 1 by omega] using h2

/-- Exact middle-node lookup at arbitrary index `3 ≤ i < 3 + 2 * K`. -/
public theorem satNodes_mid_getElem (φ : CNF ℕ) (i : ℕ)
    (h3 : 3 ≤ i) (hlt : i < 3 + 2 * (flatLits φ).length) :
    ((satNodes φ)[i]'(by rw [satNodes_length]; omega)) =
      if (i - 3) % 2 = 0 then
        (((i, 3), ((flatLits φ)[(i - 3) / 2]'(by omega)).1 + 2),
          ((flatLits φ)[(i - 3) / 2]'(by omega)).2)
      else
        (((i, 4), ((flatLits φ)[(i - 3) / 2]'(by omega)).1 + 2),
          ((flatLits φ)[(i - 3) / 2]'(by omega)).2) := by
  have hp := satNodes_mid_pair φ ((i - 3) / 2) (by omega)
  by_cases he : (i - 3) % 2 = 0
  · simp only [he, ↓reduceIte]
    have hi : i = 3 + 2 * ((i - 3) / 2) := by omega
    convert hp.1 using 1
    · congr 1
    · rw [← hi]
  · simp only [he, ↓reduceIte]
    have hi : i = 4 + 2 * ((i - 3) / 2) := by omega
    convert hp.2 using 1
    · congr 1
    · rw [← hi]

/-- Every node in `satNodes φ` stores its own array position as its `idx` field. -/
public theorem satNodes_idx_eq (φ : CNF ℕ) (i : ℕ) (hi : i < (satNodes φ).length) :
    ((satNodes φ)[i]).1.1.1 = i := by
  have hlen := satNodes_length φ
  set K := (flatLits φ).length
  have hmid_len : ((flatLits φ).zipIdx.flatMap fun p =>
      [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
        (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ]).length = 2 * K := by
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_zipIdx]; omega
  have hget_l : ∀ (k : ℕ) (hk : k < (satNodes φ).length),
      (satNodes φ)[k]'hk =
        (([ (((0, 0), 0), (0, false)),
            (((1, 1), 1), (0, false)),
            (((2, 2), 1), (0, false)) ] ++
          ((flatLits φ).zipIdx.flatMap fun p =>
            [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
              (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ])) ++
         [ (((3 + 2 * K, 5), φ.length + 2), (0, false)),
           (((4 + 2 * K, 6), φ.length + 2), (0, false)),
           (((5 + 2 * K, 7), φ.length + 3), (0, false)) ])[k]'(by
          simpa [satNodes, K] using hk) := fun _ _ => rfl
  by_cases h0 : i < 3
  · rw [hget_l, List.getElem_append_left (by simp [hmid_len]; omega),
        List.getElem_append_left (by simp; omega)]
    interval_cases i <;> rfl
  · by_cases h1 : i < 3 + 2 * K
    · rw [satNodes_mid_getElem φ i (by omega) h1]
      split_ifs <;> rfl
    · rw [hget_l, List.getElem_append_right (by simp [hmid_len]; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
      have h2 : i - (3 + 2 * K) = 0 ∨ i - (3 + 2 * K) = 1 ∨ i - (3 + 2 * K) = 2 := by omega
      rcases h2 with heq | heq | heq <;> simp [heq] <;> omega

/-- Complete classification of kind and layer invariants for every node of `satNodes φ`. -/
public theorem satNodes_invariants (φ : CNF ℕ) (i : Fin (satNodes φ).length) :
    let u := (satNodes φ)[i.val]
    let k := u.1.1.2
    let l := u.1.2
    (i.val = 0 ↔ k = 0) ∧
    (i.val = 1 ↔ k = 1) ∧
    (i.val = 2 ↔ k = 2) ∧
    (i.val = 3 + 2 * (flatLits φ).length ↔ k = 5) ∧
    (i.val = 4 + 2 * (flatLits φ).length ↔ k = 6) ∧
    (i.val = 5 + 2 * (flatLits φ).length ↔ k = 7) ∧
    (k = 0 → l = 0) ∧
    (k = 1 ∨ k = 2 → l = 1) ∧
    (k = 3 ∨ k = 4 → 2 ≤ l ∧ l < φ.length + 2) ∧
    (k = 5 ∨ k = 6 → l = φ.length + 2) ∧
    (k = 7 → l = φ.length + 3) ∧
    (k ≤ 7) ∧
    (∀ j : Fin (satNodes φ).length, i.val ≤ j.val → l ≤ ((satNodes φ)[j.val]).1.2) := by
  have hlen := satNodes_length φ
  set fl := flatLits φ
  set K := fl.length
  have hfl_lt : ∀ p ∈ fl, p.1 < φ.length := by
    intro p hp
    simp only [fl, flatLits, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨⟨c, idx⟩, hmem, ⟨l, _, rfl⟩⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
    simp only [List.length_zipIdx] at hk
    omega
  have hfl_mono : ∀ a b (ha : a < fl.length) (hb : b < fl.length), a ≤ b →
      (fl[a]).1 ≤ (fl[b]).1 := by
    have hgen : ∀ (cs : List (List (ℕ × Bool) × ℕ)),
        (∀ x y (hx : x < cs.length) (hy : y < cs.length), x ≤ y → (cs[x]).2 ≤ (cs[y]).2) →
        ∀ a b (ha : a < (cs.flatMap fun jc : List (ℕ × Bool) × ℕ => jc.1.map fun l => (jc.2,
          l)).length)
          (hb : b < (cs.flatMap fun jc : List (ℕ × Bool) × ℕ => jc.1.map fun l => (jc.2,
            l)).length),
          a ≤ b →
          ((cs.flatMap fun jc : List (ℕ × Bool) × ℕ => jc.1.map fun l => (jc.2, l))[a]).1 ≤
            ((cs.flatMap fun jc : List (ℕ × Bool) × ℕ => jc.1.map fun l => (jc.2, l))[b]).1 := by
      intro cs; induction cs with
      | nil => intro _ a _ ha; simp at ha
      | cons hd tl ih =>
        intro hcs a b ha hb hab
        set pfx := hd.1.map fun l => (hd.2, l)
        set rst := tl.flatMap fun jc => jc.1.map fun l => (jc.2, l)
        have hcons_eq : ∀ (k : ℕ) (hk : k < ((hd :: tl).flatMap fun jc => jc.1.map fun l => (jc.2,
          l)).length),
            ((hd :: tl).flatMap fun jc => jc.1.map fun l => (jc.2, l))[k]'hk =
              (pfx ++ rst)[k]'(by simpa [pfx, rst] using hk) := fun _ _ => rfl
        have hpfx : ∀ x (hx : x < pfx.length), (pfx[x]).1 = hd.2 := fun x hx => by simp [pfx]
        have hlen_eq : ((hd :: tl).flatMap fun jc => jc.1.map fun l => (jc.2, l)).length =
            pfx.length + rst.length := by simp [pfx, rst]
        rw [hcons_eq, hcons_eq]
        by_cases ha_p : a < pfx.length
        · by_cases hb_p : b < pfx.length
          · rw [List.getElem_append_left ha_p, List.getElem_append_left hb_p, hpfx a ha_p,
              hpfx b hb_p]
          · rw [List.getElem_append_left ha_p, List.getElem_append_right (by omega), hpfx a ha_p]
            have htl_mem : rst[b - pfx.length]'(by omega) ∈ rst := List.getElem_mem _
            simp only [rst, List.mem_flatMap, List.mem_map] at htl_mem
            rcases htl_mem with ⟨jc, hjc, ⟨_, _, heq⟩⟩
            rw [← heq]
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hjc
            have hle := hcs 0 (idx + 1) (by simp) (by simp; omega) (by omega)
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hget] using hle
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact ih (fun x y hx hy hxy => by
              have hle := hcs (x + 1) (y + 1) (by simp; omega) (by simp; omega) (by omega)
              simpa only [List.getElem_cons_succ] using hle)
            (a - pfx.length) (b - pfx.length) (by omega) (by omega) (by omega)
    exact hgen φ.zipIdx (fun x y hx hy hxy => by simp; omega)
  have hmid_len : ((flatLits φ).zipIdx.flatMap fun p =>
      [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
        (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ]).length = 2 * K := by
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_zipIdx]
    dsimp only [K, fl]; omega
  have hget_l : ∀ (k : ℕ) (hk : k < (satNodes φ).length),
      (satNodes φ)[k]'hk =
        (([ (((0, 0), 0), (0, false)),
            (((1, 1), 1), (0, false)),
            (((2, 2), 1), (0, false)) ] ++
          ((flatLits φ).zipIdx.flatMap fun p =>
            [ ((((3 + 2 * p.2, 3), p.1.1 + 2), p.1.2) : SatNode),
              (((4 + 2 * p.2, 4), p.1.1 + 2), p.1.2) ])) ++
         [ (((3 + 2 * K, 5), φ.length + 2), (0, false)),
           (((4 + 2 * K, 6), φ.length + 2), (0, false)),
           (((5 + 2 * K, 7), φ.length + 3), (0, false)) ])[k]'(by
          simpa [satNodes, K] using hk) := fun _ _ => rfl
  have hcls : ∀ t (ht : t < (satNodes φ).length),
      let u := (satNodes φ)[t]
      (t = 0 → u.1.1.2 = 0 ∧ u.1.2 = 0) ∧
      (t = 1 → u.1.1.2 = 1 ∧ u.1.2 = 1) ∧
      (t = 2 → u.1.1.2 = 2 ∧ u.1.2 = 1) ∧
      (∀ h : 3 ≤ t ∧ t < 3 + 2 * K,
        (u.1.1.2 = if (t - 3) % 2 = 0 then 3 else 4) ∧
        u.1.2 = (fl[(t - 3) / 2]'(by
          have h1 := h.1; have h2 := h.2; dsimp only [K, fl] at h2 ⊢; omega)).1 + 2) ∧
      (t = 3 + 2 * K → u.1.1.2 = 5 ∧ u.1.2 = φ.length + 2) ∧
      (t = 4 + 2 * K → u.1.1.2 = 6 ∧ u.1.2 = φ.length + 2) ∧
      (t = 5 + 2 * K → u.1.1.2 = 7 ∧ u.1.2 = φ.length + 3) := by
    intro t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; unfold satNodes; simp
    · rintro rfl; unfold satNodes; simp
    · rintro rfl; unfold satNodes; simp
    · rintro ⟨h3, hlt⟩
      rw [satNodes_mid_getElem φ t h3 hlt]
      split_ifs <;> simp [fl]
    · rintro rfl
      rw [hget_l, List.getElem_append_right (by simp [hmid_len]; omega)]
      have hidx : 3 + 2 * K - (0 + 1 + 1 + 1 + 2 * K) = 0 := by omega
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len, hidx,
        List.getElem_cons_zero, and_self]
    · rintro rfl
      rw [hget_l, List.getElem_append_right (by simp [hmid_len]; omega)]
      have hidx : 4 + 2 * K - (0 + 1 + 1 + 1 + 2 * K) = 1 := by omega
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len, hidx,
        List.getElem_cons_succ, List.getElem_cons_zero, and_self]
    · rintro rfl
      rw [hget_l, List.getElem_append_right (by simp [hmid_len]; omega)]
      have hidx : 5 + 2 * K - (0 + 1 + 1 + 1 + 2 * K) = 2 := by omega
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len, hidx,
        List.getElem_cons_succ, List.getElem_cons_zero, and_self]
  have hi := hcls i.val i.isLt
  have hi_lt : i.val < 2 * K + 6 := hlen ▸ i.isLt
  have hkc :
      (i.val = 0 ∧ ((satNodes φ)[i.val]).1.1.2 = 0 ∧ ((satNodes φ)[i.val]).1.2 = 0) ∨
      (i.val = 1 ∧ ((satNodes φ)[i.val]).1.1.2 = 1 ∧ ((satNodes φ)[i.val]).1.2 = 1) ∨
      (i.val = 2 ∧ ((satNodes φ)[i.val]).1.1.2 = 2 ∧ ((satNodes φ)[i.val]).1.2 = 1) ∨
      (3 ≤ i.val ∧ i.val < 3 + 2 * K ∧
        (((satNodes φ)[i.val]).1.1.2 = 3 ∨ ((satNodes φ)[i.val]).1.1.2 = 4) ∧
        2 ≤ ((satNodes φ)[i.val]).1.2 ∧ ((satNodes φ)[i.val]).1.2 < φ.length + 2) ∨
      (i.val = 3 + 2 * K ∧ ((satNodes φ)[i.val]).1.1.2 = 5 ∧
        ((satNodes φ)[i.val]).1.2 = φ.length + 2) ∨
      (i.val = 4 + 2 * K ∧ ((satNodes φ)[i.val]).1.1.2 = 6 ∧
        ((satNodes φ)[i.val]).1.2 = φ.length + 2) ∨
      (i.val = 5 + 2 * K ∧ ((satNodes φ)[i.val]).1.1.2 = 7 ∧
        ((satNodes φ)[i.val]).1.2 = φ.length + 3) := by
    by_cases h0 : i.val = 0
    · exact Or.inl ⟨h0, hi.1 h0⟩
    · by_cases h1 : i.val = 1
      · exact Or.inr (Or.inl ⟨h1, hi.2.1 h1⟩)
      · by_cases h2 : i.val = 2
        · exact Or.inr (Or.inr (Or.inl ⟨h2, hi.2.2.1 h2⟩))
        · by_cases hm : i.val < 3 + 2 * K
          · obtain ⟨hk, hl⟩ := hi.2.2.2.1 ⟨by omega, hm⟩
            have hlt_fl := hfl_lt _ (List.getElem_mem (show (i.val - 3) / 2 < fl.length by omega))
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hm, ?_, by omega, by omega⟩)))
            split_ifs at hk <;> [exact Or.inl hk; exact Or.inr hk]
          · by_cases h3 : i.val = 3 + 2 * K
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hi.2.2.2.2.1 h3⟩))))
            · by_cases h4 : i.val = 4 + 2 * K
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, hi.2.2.2.2.2.1 h4⟩)))))
              · have h5 : i.val = 5 + 2 * K := by omega
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, hi.2.2.2.2.2.2 h5⟩)))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; rcases hkc with ⟨_, hk, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h',
      _⟩ <;> first | exact hk | omega
    · intro hk; rcases hkc with ⟨h, _, _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
      hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact h | omega
  · constructor
    · intro h; rcases hkc with ⟨h', _⟩ | ⟨_, hk, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h',
      _⟩ <;> first | exact hk | omega
    · intro hk; rcases hkc with ⟨_, hk', _⟩ | ⟨h, _, _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
      hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact h | omega
  · constructor
    · intro h; rcases hkc with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hk, _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h',
      _⟩ <;> first | exact hk | omega
    · intro hk; rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨h, _, _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
      hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact h | omega
  · constructor
    · intro h; rcases hkc with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨_, hk, _⟩ | ⟨h',
      _⟩ | ⟨h', _⟩ <;> first | exact hk | omega
    · intro hk; rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨h,
      _, _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact h | omega
  · constructor
    · intro h; rcases hkc with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨h', _⟩ | ⟨_, hk,
      _⟩ | ⟨h', _⟩ <;> first | exact hk | omega
    · intro hk; rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
      hk', _⟩ | ⟨h, _, _⟩ | ⟨_, hk', _⟩ <;> first | exact h | omega
  · constructor
    · intro h; rcases hkc with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_,
      hk, _⟩ <;> first | exact hk | omega
    · intro hk; rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
      hk', _⟩ | ⟨_, hk', _⟩ | ⟨h, _, _⟩ <;> first | exact h | omega
  · intro hk; rcases hkc with ⟨_, _, hl⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
    hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact hl | omega
  · rintro (hk | hk) <;> (rcases hkc with ⟨_, hk', _⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, _, hk' | hk',
    _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact hl | omega)
  · rintro (hk | hk) <;> (rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, _,
    hl⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ <;> first | exact hl | omega)
  · rintro (hk | hk) <;> (rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _,
    hk' | hk', _⟩ | ⟨_, _, hl⟩ | ⟨_, _, hl⟩ | ⟨_, hk', _⟩ <;> first | exact hl | omega)
  · intro hk; rcases hkc with ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hk' | hk', _⟩ | ⟨_,
    hk', _⟩ | ⟨_, hk', _⟩ | ⟨_, _, hl⟩ <;> first | exact hl | omega
  · rcases hkc with ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, _, hk | hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk,
    _⟩ | ⟨_, hk, _⟩ <;> omega
  · intro j hij
    have hj := hcls j.val j.isLt
    have hj_lt : j.val < 2 * K + 6 := hlen ▸ j.isLt
    rcases hkc with ⟨hi0, _, hli⟩ | ⟨hi1, _, hli⟩ | ⟨hi2, _, hli⟩ |
        ⟨hi3, him, _, hli1, hli2⟩ | ⟨hi3, _, hli⟩ | ⟨hi4, _, hli⟩ | ⟨hi5, _, hli⟩
    · omega
    · rw [hli]
      by_cases hj1 : j.val = 1; · rw [(hj.2.1 hj1).2]
      by_cases hj2 : j.val = 2; · rw [(hj.2.2.1 hj2).2]
      by_cases hjm : j.val < 3 + 2 * K; · rw [(hj.2.2.2.1 ⟨by omega, hjm⟩).2]; omega
      by_cases hj3 : j.val = 3 + 2 * K; · rw [(hj.2.2.2.2.1 hj3).2]; omega
      by_cases hj4 : j.val = 4 + 2 * K; · rw [(hj.2.2.2.2.2.1 hj4).2]; omega
      rw [(hj.2.2.2.2.2.2 (by omega)).2]; omega
    · rw [hli]
      by_cases hj2 : j.val = 2; · rw [(hj.2.2.1 hj2).2]
      by_cases hjm : j.val < 3 + 2 * K; · rw [(hj.2.2.2.1 ⟨by omega, hjm⟩).2]; omega
      by_cases hj3 : j.val = 3 + 2 * K; · rw [(hj.2.2.2.2.1 hj3).2]; omega
      by_cases hj4 : j.val = 4 + 2 * K; · rw [(hj.2.2.2.2.2.1 hj4).2]; omega
      rw [(hj.2.2.2.2.2.2 (by omega)).2]; omega
    · by_cases hjm : j.val < 3 + 2 * K
      · rw [(hi.2.2.2.1 ⟨hi3, him⟩).2, (hj.2.2.2.1 ⟨by omega, hjm⟩).2]
        have := hfl_mono ((i.val - 3) / 2) ((j.val - 3) / 2) (by omega) (by omega) (by omega)
        omega
      by_cases hj3 : j.val = 3 + 2 * K; · rw [(hj.2.2.2.2.1 hj3).2]; omega
      by_cases hj4 : j.val = 4 + 2 * K; · rw [(hj.2.2.2.2.2.1 hj4).2]; omega
      rw [(hj.2.2.2.2.2.2 (by omega)).2]; omega
    · rw [hli]
      by_cases hj3 : j.val = 3 + 2 * K; · rw [(hj.2.2.2.2.1 hj3).2]
      by_cases hj4 : j.val = 4 + 2 * K; · rw [(hj.2.2.2.2.2.1 hj4).2]
      rw [(hj.2.2.2.2.2.2 (by omega)).2]; omega
    · rw [hli]
      by_cases hj4 : j.val = 4 + 2 * K; · rw [(hj.2.2.2.2.2.1 hj4).2]
      rw [(hj.2.2.2.2.2.2 (by omega)).2]; omega
    · rw [hli, (hj.2.2.2.2.2.2 (by omega)).2]

/-- Exact number of variables in `satBuildInstance φ`. -/
public theorem satBuildInstance_numVars_eq (φ : CNF ℕ) :
    (satBuildInstance φ).pot.numVars = 2 * (flatLits φ).length + 6 :=
  satNodes_length φ

/-- Membership characterization for `flatLits`. -/
public theorem mem_flatLits_iff (φ : CNF ℕ) (j : ℕ) (l : ℕ × Bool) :
    (j, l) ∈ flatLits φ ↔ ∃ hj : j < φ.length, l ∈ φ[j] := by
  simp only [flatLits, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, idx⟩, hzc, ⟨l', hl', rfl, rfl⟩⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hzc
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
    rcases hget with ⟨hget1, rfl⟩
    dsimp only at hl'; rw [← hget1] at hl'
    exact ⟨by simpa using hk, hl'⟩
  · rintro ⟨hj, hl⟩
    refine ⟨(φ[j], j), ?_, ⟨l, hl, rfl, rfl⟩⟩
    exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩

/-- Empty-clause branch of `satToLiteralChain`. -/
public theorem satToLiteralChain_eq_noChain (φ : CNF ℕ) (h : φ.any List.isEmpty = true) :
    satToLiteralChain φ = noChainInstance := by
  unfold satToLiteralChain; simp [h]

/-- Nonempty-clauses branch of `satToLiteralChain`. -/
public theorem satToLiteralChain_eq_build (φ : CNF ℕ) (h : φ.any List.isEmpty = false) :
    satToLiteralChain φ = satBuildInstance φ := by
  unfold satToLiteralChain; simp [h]

/-- `noChainInstance` is never in `LiteralChainPairLang` because its TOP has no strict pairs. -/
public theorem noChainInstance_not_mem : noChainInstance ∉ LiteralChainPairLang := by
  rintro ⟨_, _, _, _, _, _, x, y, _, hC, _⟩
  have hlt := hC.1
  rw [← inducedRel_eq_lt_iff
    (poOfLayer fun i : Fin noChainInstance.pot.numVars => noChainInstance.cls.getD i.val 0),
    inducedRel_poOfLayer] at hlt
  fin_cases x <;> fin_cases y <;> simp [noChainInstance] at hlt

private theorem mem_satBuildInstance_constraints_iff (φ : CNF ℕ) (rc : RawConstraint) :
    rc ∈ (satBuildInstance φ).pot.constraints ↔
      ∃ (iu : ℕ) (hiu : iu < (satNodes φ).length) (iv : ℕ) (hiv : iv < (satNodes φ).length),
        iu ≤ iv ∧ rc = mkSatConstraint ((satNodes φ)[iu]) ((satNodes φ)[iv]) := by
  dsimp only [satBuildInstance]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hle⟩, rfl⟩
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
    have hle' := of_decide_eq_true hle
    rw [satNodes_idx_eq φ iu hiu, satNodes_idx_eq φ iv hiv] at hle'
    exact ⟨iu, hiu, iv, hiv, hle', rfl⟩
  · rintro ⟨iu, hiu, iv, hiv, hle, rfl⟩
    exact ⟨(satNodes φ)[iu], List.getElem_mem hiu, (satNodes φ)[iv],
      ⟨List.getElem_mem hiv, by
        rw [satNodes_idx_eq φ iu hiu, satNodes_idx_eq φ iv hiv]; exact decide_eq_true hle⟩, rfl⟩

/-- Exact characterization of `(satBuildInstance φ).pot.toMultiRelNet` on `i < j`. -/
public theorem satBuildInstance_mrn_of_lt (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (hij : i.val < j.val) :
    (satBuildInstance φ).pot.toMultiRelNet i j =
      (⟨i.val, j.val, (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).1.1,
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).1.2,
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).2.1,
        (satEdgeMask ((satNodes φ)[i.val]) ((satNodes φ)[j.val])).2.2⟩ :
        RawConstraint).allowedSet := by
  have hne : (i.val == j.val) = false := beq_false_of_ne (ne_of_lt hij)
  let i' : Fin (satBuildInstance φ).pot.numVars := i
  let j' : Fin (satBuildInstance φ).pot.numVars := j
  ext r
  change r ∈ (satBuildInstance φ).pot.toMultiRelNet i' j' ↔ _
  rw [RawPotInstance.mem_toMultiRelNet_iff]
  constructor
  · intro h
    have hmem_rc : mkSatConstraint ((satNodes φ)[i.val]) ((satNodes φ)[j.val]) ∈
        (satBuildInstance φ).pot.constraints :=
      (mem_satBuildInstance_constraints_iff φ _).mpr ⟨i.val, i.isLt, j.val, j.isLt,
        le_of_lt hij, rfl⟩
    have h1 := (h _ hmem_rc).1
    simp only [mkSatConstraint, satNodes_idx_eq, hne, Bool.false_eq_true, ↓reduceIte] at h1
    exact h1 ⟨rfl, rfl⟩
  · intro hr rc hrc
    obtain ⟨iu, hiu, iv, hiv, hle_uv, rfl⟩ := (mem_satBuildInstance_constraints_iff φ rc).mp hrc
    simp only [mkSatConstraint, satNodes_idx_eq]
    split_ifs with heq <;> dsimp only
    · constructor
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; have := beq_iff_eq.mp heq; omega
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; omega
    · constructor
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; subst h1; subst h2; exact hr
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; omega

/-- Diagonal entries of `(satBuildInstance φ).pot.toMultiRelNet` are `{.eq}`. -/
public theorem satBuildInstance_mrn_self (φ : CNF ℕ) (i : Fin (satNodes φ).length) :
    (satBuildInstance φ).pot.toMultiRelNet i i = {.eq} := by
  let i' : Fin (satBuildInstance φ).pot.numVars := i
  ext r
  change r ∈ (satBuildInstance φ).pot.toMultiRelNet i' i' ↔ _
  rw [RawPotInstance.mem_toMultiRelNet_iff]
  constructor
  · intro h
    have hmem_rc : mkSatConstraint ((satNodes φ)[i.val]) ((satNodes φ)[i.val]) ∈
        (satBuildInstance φ).pot.constraints :=
      (mem_satBuildInstance_constraints_iff φ _).mpr ⟨i.val, i.isLt, i.val, i.isLt, le_rfl, rfl⟩
    have h1 := (h _ hmem_rc).1 ⟨by simp [mkSatConstraint, satNodes_idx_eq, i'],
      by simp [mkSatConstraint, satNodes_idx_eq, i']⟩
    simp only [mkSatConstraint, satNodes_idx_eq, beq_self_eq_true, ↓reduceIte] at h1
    cases r <;> simp at h1 ⊢
  · intro hr rc hrc
    have hreq : r = .eq := Finset.mem_singleton.mp hr
    subst hreq
    obtain ⟨iu, hiu, iv, hiv, _, rfl⟩ := (mem_satBuildInstance_constraints_iff φ rc).mp hrc
    simp only [mkSatConstraint, satNodes_idx_eq]
    split_ifs <;> dsimp only
    · constructor
      · rintro ⟨_, _⟩; simp
      · rintro ⟨_, _⟩; simp
    · constructor
      · rintro ⟨h1, h2⟩; dsimp only [i'] at h1 h2; simp [h1, h2] at *
      · rintro ⟨h1, h2⟩; dsimp only [i'] at h1 h2; simp [h1, h2] at *

/-- Reverse entries `i > j` of `(satBuildInstance φ).pot.toMultiRelNet` are `invSet`. -/
public theorem satBuildInstance_mrn_of_gt (φ : CNF ℕ) (i j : Fin (satNodes φ).length)
    (hji : j.val < i.val) :
    (satBuildInstance φ).pot.toMultiRelNet i j =
      PotRel.invSet ((satBuildInstance φ).pot.toMultiRelNet j i) := by
  have hne : (j.val == i.val) = false := beq_false_of_ne (ne_of_lt hji)
  let i' : Fin (satBuildInstance φ).pot.numVars := i
  let j' : Fin (satBuildInstance φ).pot.numVars := j
  rw [satBuildInstance_mrn_of_lt φ j i hji]
  ext r
  change r ∈ (satBuildInstance φ).pot.toMultiRelNet i' j' ↔ _
  rw [RawPotInstance.mem_toMultiRelNet_iff, PotRel.mem_invSet]
  constructor
  · intro h
    have hmem_rc : mkSatConstraint ((satNodes φ)[j.val]) ((satNodes φ)[i.val]) ∈
        (satBuildInstance φ).pot.constraints :=
      (mem_satBuildInstance_constraints_iff φ _).mpr ⟨j.val, j.isLt, i.val, i.isLt,
        le_of_lt hji, rfl⟩
    have h2 := (h _ hmem_rc).2
    simp only [mkSatConstraint, satNodes_idx_eq, hne, Bool.false_eq_true, ↓reduceIte] at h2
    exact h2 ⟨rfl, rfl⟩
  · intro hr rc hrc
    obtain ⟨iu, hiu, iv, hiv, hle_uv, rfl⟩ := (mem_satBuildInstance_constraints_iff φ rc).mp hrc
    simp only [mkSatConstraint, satNodes_idx_eq]
    split_ifs with heq <;> dsimp only
    · constructor
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; have := beq_iff_eq.mp heq; omega
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; have := beq_iff_eq.mp heq; omega
    · constructor
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; omega
      · rintro ⟨h1, h2⟩; dsimp only [i', j'] at h1 h2; subst h1; subst h2; exact hr

/-- Exact TOP layer lookup for `satTopLayers φ`: entry `i` equals `(i + 1) / 2`. -/
public theorem satTopLayers_getD (φ : CNF ℕ) (i : Fin (satNodes φ).length) :
    (satTopLayers φ).getD i.val 0 = (i.val + 1) / 2 := by
  have hlen := satNodes_length φ
  set fl := flatLits φ
  set K := fl.length
  set mid : List ℕ := fl.zipIdx.flatMap fun p => [p.2 + 2, p.2 + 2]
  have hmid_len : mid.length = 2 * K := by
    simp only [mid, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_zipIdx]
    omega
  have hmid_get : ∀ (l : List ((ℕ × (ℕ × Bool)) × ℕ)) (j : ℕ) (hj : j < l.length),
      (l.flatMap fun p => [p.2 + 2, p.2 + 2])[2 * j]'(by
        rw [List.length_flatMap]; simp [List.sum_replicate]; omega) = (l[j]).2 + 2 ∧
      (l.flatMap fun p => [p.2 + 2, p.2 + 2])[2 * j + 1]'(by
        rw [List.length_flatMap]; simp [List.sum_replicate]; omega) = (l[j]).2 + 2 := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a rest ih =>
      intro j hj
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rcases j with _ | j'
      · simp
      · simp only [Nat.mul_succ, List.getElem_cons_succ]
        exact ih j' (by simp at hj; omega)
  have htot_len : (satTopLayers φ).length = 2 * K + 6 := by
    unfold satTopLayers
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hmid_len' : (fl.zipIdx.flatMap fun p => [p.2 + 2, p.2 + 2]).length = 2 * K := hmid_len
    dsimp only [K, fl] at hmid_len' ⊢
    omega
  rw [List.getD, List.getElem?_eq_getElem (by rw [htot_len]; omega)]
  dsimp only [Option.getD]
  unfold satTopLayers
  have hi_lt : i.val < 2 * K + 6 := by
    have := i.isLt; dsimp only [K, fl] at hlen ⊢; omega
  have hmid_len' : ((flatLits φ).zipIdx.flatMap fun p => [p.2 + 2, p.2 + 2]).length = 2 * K :=
    hmid_len
  by_cases h0 : i.val < 3
  · rw [List.getElem_append_left (by simp [hmid_len']; omega),
        List.getElem_append_left (by simp; omega)]
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h | h | h <;> simp [h]
  · by_cases h1 : i.val < 3 + 2 * K
    · rw [List.getElem_append_left (by simp [hmid_len']; omega),
          List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      have ht : (i.val - 3) / 2 < fl.length := by dsimp only [K] at h1; omega
      have hpair := hmid_get fl.zipIdx ((i.val - 3) / 2) (by simpa)
      by_cases he : (i.val - 3) % 2 = 0
      · have hget := hpair.1
        simp only [List.getElem_zipIdx, zero_add] at hget
        have hidx : i.val - (0 + 1 + 1 + 1) = 2 * ((i.val - 3) / 2) := by omega
        have hval : (i.val - 3) / 2 + 2 = (i.val + 1) / 2 := by omega
        rw [← hval, ← hget]
        congr 1
      · have hget := hpair.2
        simp only [List.getElem_zipIdx, zero_add] at hget
        have hidx : i.val - (0 + 1 + 1 + 1) = 2 * ((i.val - 3) / 2) + 1 := by omega
        have hval : (i.val - 3) / 2 + 2 = (i.val + 1) / 2 := by omega
        rw [← hval, ← hget]
        congr 1
    · rw [List.getElem_append_right (by simp [hmid_len']; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, hmid_len']
      have htail_get : ∀ m (hm : m < 3),
          ([(flatLits φ).length + 2, (flatLits φ).length + 2, (flatLits φ).length + 3])[m]'hm =
            if m = 2 then (flatLits φ).length + 3 else (flatLits φ).length + 2 := fun m hm => by
        interval_cases m <;> rfl
      rw [htail_get]
      dsimp only [K, fl] at hi_lt h1 ⊢
      split_ifs <;> omega

/-- No off-diagonal edge of `satEdgeMask` allows `.eq`. -/
public theorem satEdgeMask_hasEq_false (u v : SatNode) :
    (satEdgeMask u v).2.2 = false := by
  unfold satEdgeMask; dsimp only; split_ifs <;> rfl

end Papers.arxiv_2305_15917
