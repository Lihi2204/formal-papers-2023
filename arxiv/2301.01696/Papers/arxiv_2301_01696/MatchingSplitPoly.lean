module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.MatchingSplitCore
public import Papers.arxiv_2301_01696.MatchingSplitDetPoly
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Executable Polynomial-Time Algorithm for `⊕Sub(ℋ)` on Matching-Splittable Classes

This file defines the executable decision procedure `decideMatchingSplitSub B : SubInstance → Bool`
for counting subgraphs modulo `2` when the pattern graph has matching-split number at most `B`,
and proves `computableInPolyTime_decideMatchingSplitSub`: for every fixed `B : ℕ`,
`decideMatchingSplitSub B` is computable in deterministic polynomial time (`ComputableInPolyTime`)
in the multi-tape Turing machine model.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Basic List, Lexicographic, and Bounded-Arity Primitives -/

/-- All length-`k` tuples from `xs` up to constant depth cap `d`. -/
@[expose]
def boundedTuples {α : Type} : ℕ → ℕ → List α → List (List α)
  | 0, _, _ => [[]]
  | d + 1, k, xs =>
    if k == 0 then [[]]
    else xs.flatMap fun x => (boundedTuples d (k - 1) xs).map fun tl => x :: tl

theorem boundedTuples_zero {α : Type} (k : ℕ) (xs : List α) :
    boundedTuples 0 k xs = [[]] := rfl

theorem boundedTuples_succ {α : Type} (d k : ℕ) (xs : List α) :
    boundedTuples (d + 1) k xs =
      (if k == 0 then [[]]
       else xs.flatMap fun x => (boundedTuples d (k - 1) xs).map fun tl => x :: tl) := rfl

/-- Bounded unary exponentiation `b ^ e` for constant exponent cap `d`. -/
@[expose]
def boundedPow : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d + 1, b, e => if e == 0 then 1 else b * boundedPow d b (e - 1)

theorem boundedPow_zero (b e : ℕ) : boundedPow 0 b e = 1 := rfl

theorem boundedPow_succ (d b e : ℕ) :
    boundedPow (d + 1) b e = (if e == 0 then 1 else b * boundedPow d b (e - 1)) := rfl

/-- Unary sum of a list of natural numbers. -/
@[expose]
def listSumUnary (ns : List ℕ) : ℕ :=
  ns.foldl (· + ·) 0

theorem listSumUnary_def (ns : List ℕ) :
    listSumUnary ns = (ns.foldl (· + ·) 0) := rfl

/-- State transition for lexicographic comparison from a list of `(lt, eq)` pairs. -/
@[expose]
def lexStep (st cmp : Bool × Bool) : Bool × Bool :=
  if st.1 then st
  else if cmp.1 then (true, true)
  else if cmp.2 then (false, true)
  else (true, false)

theorem lexStep_def (st cmp : Bool × Bool) :
    lexStep st cmp = (
      if st.1 then st
      else if cmp.1 then (true, true)
      else if cmp.2 then (false, true)
      else (true, false)) := rfl

/-- Lexicographic `≤` fold on a list of `(lt, eq)` comparison bits. -/
@[expose]
def lexFold (cmps : List (Bool × Bool)) : Bool :=
  (cmps.foldl lexStep (false, true)).2

theorem lexFold_def (cmps : List (Bool × Bool)) :
    lexFold cmps = ((cmps.foldl lexStep (false, true)).2) := rfl

/-- Lexicographic `≤` on equal-length lists of natural numbers. -/
@[expose]
def listNatLexLe (xs ys : List ℕ) : Bool :=
  lexFold ((List.range xs.length).map fun i =>
    (decide (xs.getD i 0 < ys.getD i 0), xs.getD i 0 == ys.getD i 0))

theorem listNatLexLe_def (xs ys : List ℕ) :
    listNatLexLe xs ys = (
      lexFold ((List.range xs.length).map fun i =>
        (decide (xs.getD i 0 < ys.getD i 0), xs.getD i 0 == ys.getD i 0))) := rfl

/-- Lexicographic `≤` on equal-length bitmasks (`false < true`). -/
@[expose]
def listBoolLexLe (xs ys : List Bool) : Bool :=
  lexFold ((List.range xs.length).map fun i =>
    (!xs.getD i false && ys.getD i false, xs.getD i false == ys.getD i false))

theorem listBoolLexLe_def (xs ys : List Bool) :
    listBoolLexLe xs ys = (
      lexFold ((List.range xs.length).map fun i =>
        (!xs.getD i false && ys.getD i false, xs.getD i false == ys.getD i false))) := rfl

/-- Boolean check that a list of natural numbers has pairwise distinct entries. -/
@[expose]
def isNodupNat (xs : List ℕ) : Bool :=
  (List.range xs.length).all fun i =>
    (List.range xs.length).all fun j =>
      !decide (i < j) || !(xs.getD i 0 == xs.getD j 0)

theorem isNodupNat_def (xs : List ℕ) :
    isNodupNat xs = (
      (List.range xs.length).all fun i =>
        (List.range xs.length).all fun j =>
          !decide (i < j) || !(xs.getD i 0 == xs.getD j 0)) := rfl

/-- Truncated monomial `X^d mod X^L` represented as a length-`L` list of Booleans. -/
@[expose]
def polyMonomial (L d : ℕ) : List Bool :=
  (List.range L).map fun j => j == d

theorem polyMonomial_def (L d : ℕ) :
    polyMonomial L d = ((List.range L).map fun j => j == d) := rfl

/-! ### 2. Executable Matching-Split Algorithm -/

/-- Maximum number of active isolated-vertex and matching-edge types for bound `B`. -/
@[expose]
def maxTypes (B : ℕ) : ℕ :=
  2 ^ splitBound B + (2 ^ splitBound B) ^ 2

/-- Executable list version of `canonicalSplit B H.induced`. -/
@[expose]
def canonicalSplitList (B : ℕ) (H : Graph) : List ℕ :=
  let vs := H.distinctVertices
  let high := vs.filter fun v => decide (B + 1 < (vs.filter fun w => H.adjBool v w).length)
  let deg2 := vs.filter fun u =>
    !high.contains u &&
      vs.any fun x =>
        !high.contains x && H.adjBool u x &&
          vs.any fun y => !high.contains y && !(x == y) && H.adjBool u y
  let big := vs.filter fun v =>
    !high.contains v && (deg2.contains v || deg2.any fun u => H.adjBool v u)
  vs.filter fun v => high.contains v || big.contains v

/-- All `2^k` bitmasks of length `k` (when `k ≤ splitBound B`). -/
@[expose]
def allMasks (B k : ℕ) : List (List Bool) :=
  boundedTuples (splitBound B) k [false, true]

theorem allMasks_def (B k : ℕ) :
    allMasks B k = (boundedTuples (splitBound B) k [false, true]) := rfl

/-- Neighbourhood bitmask of vertex `v` in `H` relative to the ordered core list `uList`. -/
@[expose]
def nbrMask (H : Graph) (uList : List ℕ) (v : ℕ) : List Bool :=
  uList.map fun u => H.adjBool v u

theorem nbrMask_def (H : Graph) (uList : List ℕ) (v : ℕ) :
    nbrMask H uList v = (uList.map fun u => H.adjBool v u) := rfl

/-- Vertices of `H` outside `uList`. -/
@[expose]
def restVerts (H : Graph) (uList : List ℕ) : List ℕ :=
  H.distinctVertices.filter fun v => !uList.contains v

theorem restVerts_def (H : Graph) (uList : List ℕ) :
    restVerts H uList = (H.distinctVertices.filter fun v => !uList.contains v) := rfl

/-- Count of isolated vertices of `H - uList` with neighbourhood mask `mask`. -/
@[expose]
def isoCountList (H : Graph) (uList : List ℕ) (mask : List Bool) : ℕ :=
  let rest := restVerts H uList
  (rest.filter fun v => !(rest.any fun w => H.adjBool v w) && nbrMask H uList v == mask).length

theorem isoCountList_def (H : Graph) (uList : List ℕ) (mask : List Bool) :
    isoCountList H uList mask = (
      let rest := restVerts H uList
      (rest.filter fun v =>
        !(rest.any fun w => H.adjBool v w) && nbrMask H uList v == mask).length) := rfl

/-- Count of matching edges `{a, b}` of `H - uList` whose unordered endpoint masks equal
`{m1, m2}`. -/
@[expose]
def matchCountList (H : Graph) (uList : List ℕ) (m1 m2 : List Bool) : ℕ :=
  let rest := restVerts H uList
  let idx := List.range rest.length
  (idx.flatMap fun i =>
    idx.filter fun j =>
      let a := rest.getD i 0
      let b := rest.getD j 0
      let ma := nbrMask H uList a
      let mb := nbrMask H uList b
      decide (i < j) && H.adjBool a b &&
        ((ma == m1 && mb == m2) || (ma == m2 && mb == m1))).length

theorem matchCountList_def (H : Graph) (uList : List ℕ) (m1 m2 : List Bool) :
    matchCountList H uList m1 m2 = (
      let rest := restVerts H uList
      let idx := List.range rest.length
      (idx.flatMap fun i =>
        idx.filter fun j =>
          let a := rest.getD i 0
          let b := rest.getD j 0
          let ma := nbrMask H uList a
          let mb := nbrMask H uList b
          decide (i < j) && H.adjBool a b &&
            ((ma == m1 && mb == m2) || (ma == m2 && mb == m1))).length) := rfl

/-- Pullback of a bitmask `m` along a permutation `p` of `List.range k`. -/
@[expose]
def pullbackMask (p : List ℕ) (m : List Bool) : List Bool :=
  p.map fun i => m.getD i false

theorem pullbackMask_def (p : List ℕ) (m : List Bool) :
    pullbackMask p m = (p.map fun i => m.getD i false) := rfl

/-- Executable enumeration of `AutCore H U` as permutations `p` of `List.range uList.length`. -/
@[expose]
def autCorePerms (B : ℕ) (H : Graph) (uList : List ℕ) : List (List ℕ) :=
  let k := uList.length
  let idx := List.range k
  let masks := allMasks B k
  (boundedTuples (splitBound B) k idx).filter fun p =>
    isNodupNat p &&
      (idx.all fun i => idx.all fun j =>
        H.adjBool (uList.getD (p.getD i 0) 0) (uList.getD (p.getD j 0) 0) ==
          H.adjBool (uList.getD i 0) (uList.getD j 0)) &&
      (masks.all fun m =>
        isoCountList H uList (pullbackMask p m) == isoCountList H uList m) &&
      (masks.all fun m1 => masks.all fun m2 =>
        !listBoolLexLe m1 m2 ||
          matchCountList H uList (pullbackMask p m1) (pullbackMask p m2) ==
            matchCountList H uList m1 m2)

theorem autCorePerms_def (B : ℕ) (H : Graph) (uList : List ℕ) :
    autCorePerms B H uList = (
      let k := uList.length
      let idx := List.range k
      let masks := allMasks B k
      (boundedTuples (splitBound B) k idx).filter fun p =>
        isNodupNat p &&
          (idx.all fun i => idx.all fun j =>
            H.adjBool (uList.getD (p.getD i 0) 0) (uList.getD (p.getD j 0) 0) ==
              H.adjBool (uList.getD i 0) (uList.getD j 0)) &&
          (masks.all fun m =>
            isoCountList H uList (pullbackMask p m) == isoCountList H uList m) &&
          (masks.all fun m1 => masks.all fun m2 =>
            !listBoolLexLe m1 m2 ||
              matchCountList H uList (pullbackMask p m1) (pullbackMask p m2) ==
                matchCountList H uList m1 m2)) := rfl

/-- Executable enumeration of lex-minimal `AutCore`-orbit representatives of core embeddings
`H[uList] ↪ G`. -/
@[expose]
def coreEmbReps (B : ℕ) (H G : Graph) (uList : List ℕ) : List (List ℕ) :=
  let k := uList.length
  let idx := List.range k
  let auts := autCorePerms B H uList
  (boundedTuples (splitBound B) k G.distinctVertices).filter fun f =>
    isNodupNat f &&
      (idx.all fun i => idx.all fun j =>
        !H.adjBool (uList.getD i 0) (uList.getD j 0) ||
          G.adjBool (f.getD i 0) (f.getD j 0)) &&
      (auts.all fun p => listNatLexLe f (p.map fun i => f.getD i 0))

theorem coreEmbReps_def (B : ℕ) (H G : Graph) (uList : List ℕ) :
    coreEmbReps B H G uList = (
      let k := uList.length
      let idx := List.range k
      let auts := autCorePerms B H uList
      (boundedTuples (splitBound B) k G.distinctVertices).filter fun f =>
        isNodupNat f &&
          (idx.all fun i => idx.all fun j =>
            !H.adjBool (uList.getD i 0) (uList.getD j 0) ||
              G.adjBool (f.getD i 0) (f.getD j 0)) &&
          (auts.all fun p => listNatLexLe f (p.map fun i => f.getD i 0))) := rfl

/-- Active isolated-vertex types (`isoCountList > 0`). -/
@[expose]
def activeVTypes (B : ℕ) (H : Graph) (uList : List ℕ) : List (List Bool) :=
  (allMasks B uList.length).filter fun m => decide (0 < isoCountList H uList m)

/-- Active matching-edge types `(m1, m2)` with `m1 ≤_lex m2` and `matchCountList > 0`. -/
@[expose]
def activeETypes (B : ℕ) (H : Graph) (uList : List ℕ) : List (List Bool × List Bool) :=
  let masks := allMasks B uList.length
  masks.flatMap fun m1 =>
    (masks.filter fun m2 =>
      listBoolLexLe m1 m2 && decide (0 < matchCountList H uList m1 m2)).map fun m2 => (m1, m2)

theorem activeETypes_def (B : ℕ) (H : Graph) (uList : List ℕ) :
    activeETypes B H uList = (
      let masks := allMasks B uList.length
      masks.flatMap fun m1 =>
        (masks.filter fun m2 =>
          listBoolLexLe m1 m2 && decide (0 < matchCountList H uList m1 m2)).map fun m2 =>
        (m1, m2)) := rfl

/-- Check whether host vertex `w` is adjacent in `G` to every core image selected by `mask`. -/
@[expose]
def validVBool (G : Graph) (f : List ℕ) (w : ℕ) (mask : List Bool) : Bool :=
  (List.range f.length).all fun idx => !mask.getD idx false || G.adjBool w (f.getD idx 0)

theorem validVBool_def (G : Graph) (f : List ℕ) (w : ℕ) (mask : List Bool) :
    validVBool G f w mask = (
      (List.range f.length).all fun idx =>
        !mask.getD idx false || G.adjBool w (f.getD idx 0)) := rfl

/-- Parity of the number of valid orientations of host edge `(w1, w2)` for matching-edge type
`{m1, m2}`. -/
@[expose]
def orientOddBool (G : Graph) (f : List ℕ) (w1 w2 : ℕ) (m1 m2 : List Bool) : Bool :=
  G.adjBool w1 w2 &&
    if m1 == m2 then validVBool G f w1 m1 && validVBool G f w2 m2
    else xor (validVBool G f w1 m1 && validVBool G f w2 m2)
      (validVBool G f w1 m2 && validVBool G f w2 m1)

theorem orientOddBool_def (G : Graph) (f : List ℕ) (w1 w2 : ℕ) (m1 m2 : List Bool) :
    orientOddBool G f w1 w2 m1 m2 = (
      G.adjBool w1 w2 &&
        if m1 == m2 then validVBool G f w1 m1 && validVBool G f w2 m2
        else xor (validVBool G f w1 m1 && validVBool G f w2 m2)
          (validVBool G f w1 m2 && validVBool G f w2 m1)) := rfl

/-- Total vertex demand of `H - uList` (isolated vertices plus twice matching edges). -/
@[expose]
def extDemand (B : ℕ) (H : Graph) (uList : List ℕ) : ℕ :=
  let vTypes := activeVTypes B H uList
  let eTypes := activeETypes B H uList
  listSumUnary (vTypes.map fun mask => isoCountList H uList mask) +
    2 * listSumUnary (eTypes.map fun e => matchCountList H uList e.1 e.2)

/-- Target Kronecker exponent for `m` remaining host vertices. -/
@[expose]
def extTarget (B : ℕ) (H : Graph) (uList : List ℕ) (m : ℕ) : ℕ :=
  let vTypes := activeVTypes B H uList
  let eTypes := activeETypes B H uList
  let b := m + 1
  let s := vTypes.length
  let D := maxTypes B
  listSumUnary ((List.range s).map fun a =>
    isoCountList H uList (vTypes.getD a []) * boundedPow D b a) +
  listSumUnary ((List.range eTypes.length).map fun p =>
    let e := eTypes.getD p ([], [])
    2 * matchCountList H uList e.1 e.2 * boundedPow D b (s + p))

theorem extTarget_def (B : ℕ) (H : Graph) (uList : List ℕ) (m : ℕ) :
    extTarget B H uList m = (
      let vTypes := activeVTypes B H uList
      let eTypes := activeETypes B H uList
      let b := m + 1
      let s := vTypes.length
      let D := maxTypes B
      listSumUnary ((List.range s).map fun a =>
        isoCountList H uList (vTypes.getD a []) * boundedPow D b a) +
      listSumUnary ((List.range eTypes.length).map fun p =>
        let e := eTypes.getD p ([], [])
        2 * matchCountList H uList e.1 e.2 * boundedPow D b (s + p))) := rfl

/-- Truncated Kronecker polynomial matrix of length `L` for extension parity of `f`. -/
@[expose]
def extMat (B : ℕ) (H G : Graph) (uList f : List ℕ) (L : ℕ) : List (List (List Bool)) :=
  let gRest := G.distinctVertices.filter fun w => !f.contains w
  let m := gRest.length
  let b := m + 1
  let vTypes := activeVTypes B H uList
  let eTypes := activeETypes B H uList
  let s := vTypes.length
  let t := eTypes.length
  let D := maxTypes B
  let mIdx := List.range m
  mIdx.map fun i =>
    mIdx.map fun j =>
      let wi := gRest.getD i 0
      let wj := gRest.getD j 0
      if i == j then
        polySum L (polyOne L ::
          ((List.range s).filter fun a => validVBool G f wi (vTypes.getD a [])).map fun a =>
            polyMonomial L (boundedPow D b a))
      else
        polySum L
          (((List.range t).filter fun p =>
            let e := eTypes.getD p ([], [])
            orientOddBool G f wi wj e.1 e.2).map fun p =>
            polyMonomial L (boundedPow D b (s + p)))

theorem extMat_def (B : ℕ) (H G : Graph) (uList f : List ℕ) (L : ℕ) :
    extMat B H G uList f L = (
      let gRest := G.distinctVertices.filter fun w => !f.contains w
      let m := gRest.length
      let b := m + 1
      let vTypes := activeVTypes B H uList
      let eTypes := activeETypes B H uList
      let s := vTypes.length
      let t := eTypes.length
      let D := maxTypes B
      let mIdx := List.range m
      mIdx.map fun i =>
        mIdx.map fun j =>
          let wi := gRest.getD i 0
          let wj := gRest.getD j 0
          if i == j then
            polySum L (polyOne L ::
              ((List.range s).filter fun a => validVBool G f wi (vTypes.getD a [])).map fun a =>
                polyMonomial L (boundedPow D b a))
          else
            polySum L
              (((List.range t).filter fun p =>
                let e := eTypes.getD p ([], [])
                orientOddBool G f wi wj e.1 e.2).map fun p =>
                polyMonomial L (boundedPow D b (s + p)))) := rfl

/-- Parity of `#ExtSub(H, U, f, G)` computed via the truncated Berkowitz determinant of the
Kronecker polynomial matrix over `𝔽₂[X] / (X^{T+1})`. -/
@[expose]
def extParityList (B : ℕ) (H G : Graph) (uList f : List ℕ) : Bool :=
  let gRest := G.distinctVertices.filter fun w => !f.contains w
  let m := gRest.length
  if decide (m < extDemand B H uList) then false
  else
    let target := extTarget B H uList m
    let L := target + 1
    (berkowitzDet L (extMat B H G uList f L)).getD target false

/-- Executable decision procedure for `⊕Sub(ℋ)` on matching-splittable classes with bound `B`. -/
@[expose]
def decideMatchingSplitSub (B : ℕ) (x : SubInstance) : Bool :=
  let H := x.pattern
  let G := x.host
  let uList := canonicalSplitList B H
  if decide (uList.length ≤ splitBound B) then
    boolListXor ((coreEmbReps B H G uList).map fun f => extParityList B H G uList f)
  else false

theorem decideMatchingSplitSub_def (B : ℕ) (x : SubInstance) :
    decideMatchingSplitSub B x = (
      let H := x.pattern
      let G := x.host
      let uList := canonicalSplitList B H
      if decide (uList.length ≤ splitBound B) then
        boolListXor ((coreEmbReps B H G uList).map fun f => extParityList B H G uList f)
      else false) := rfl

/-! ### 3. Polynomial-Time Computability Proofs -/

private theorem computableInPolyTime_of_ext {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (hfg : ∀ x, f x = g x) : ComputableInPolyTime g encA encB := by
  have : f = g := funext hfg
  rwa [this] at hf

private theorem poly_not {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !f x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) not).comp hf

private theorem poly_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun p : Bool × Bool => p.1 && p.2).comp (hf.prod hg)

private theorem poly_or {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x || g x) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun p : Bool × Bool => p.1 || p.2).comp (hf.prod hg)

private theorem poly_xor {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => xor (f x) (g x)) enc encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun p : Bool × Bool => xor p.1 p.2).comp (hf.prod hg)

private theorem poly_iteBool {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {c : α → Bool} {t e : α → β}
    (hc : ComputableInPolyTime c encA encBool)
    (ht : ComputableInPolyTime t encA encB)
    (he : ComputableInPolyTime e encA encB) :
    ComputableInPolyTime (fun x => if c x = true then t x else e x) encA encB :=
  computableInPolyTime_of_ext (ComputableInPolyTime.cond' hc ht he) fun x => by
    cases c x <;> rfl

private theorem poly_length {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f encIn (encList encB)) :
    ComputableInPolyTime (fun x => (f x).length) encIn encUnary :=
  (ComputableInPolyTime.length encB).comp hf

theorem computableInPolyTime_boundedTuples {α : Type} {encA : α ↪ List Bool} (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List α => boundedTuples d p.1 p.2)
      (encPair encUnary (encList encA)) (encList (encList encA)) := by
  induction d with
  | zero =>
    exact ComputableInPolyTime.const [[]]
  | succ d ih =>
    have hk := ComputableInPolyTime.fst encUnary (encList encA)
    have hxs := ComputableInPolyTime.snd encUnary (encList encA)
    have hcond : ComputableInPolyTime (fun p : ℕ × List α => p.1 == 0)
        (encPair encUnary (encList encA)) encBool :=
      ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 0)
    have hrec : ComputableInPolyTime
        (fun p : ℕ × List α =>
          p.2.flatMap fun x => (boundedTuples d (p.1 - 1) p.2).map fun tl => x :: tl)
        (encPair encUnary (encList encA)) (encList (encList encA)) := by
      refine ComputableInPolyTime.flatMapWithInput hxs ?_
      have hp := ComputableInPolyTime.fst (encPair encUnary (encList encA)) encA
      have hx := ComputableInPolyTime.snd (encPair encUnary (encList encA)) encA
      have hsub : ComputableInPolyTime
          (fun q : (ℕ × List α) × α => boundedTuples d (q.1.1 - 1) q.1.2)
          (encPair (encPair encUnary (encList encA)) encA) (encList (encList encA)) :=
        ih.comp ((ComputableInPolyTime.unary_sub' (hk.comp hp)
          (ComputableInPolyTime.const 1)).prod (hxs.comp hp))
      refine ComputableInPolyTime.mapWithInput hsub ?_
      have hq := ComputableInPolyTime.fst
        (encPair (encPair encUnary (encList encA)) encA) (encList encA)
      have htl := ComputableInPolyTime.snd
        (encPair (encPair encUnary (encList encA)) encA) (encList encA)
      exact ComputableInPolyTime.cons' (hx.comp hq) htl
    exact computableInPolyTime_of_ext
      (poly_iteBool hcond (ComputableInPolyTime.const [[]]) hrec)
      fun p => rfl

theorem computableInPolyTime_boundedPow (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => boundedPow d p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  induction d with
  | zero => exact ComputableInPolyTime.const 1
  | succ d ih =>
    have hb := ComputableInPolyTime.fst encUnary encUnary
    have he := ComputableInPolyTime.snd encUnary encUnary
    have hcond := ComputableInPolyTime.unary_beq he (ComputableInPolyTime.const 0)
    have hrec := ComputableInPolyTime.unary_mul' hb
      (ih.comp (hb.prod (ComputableInPolyTime.unary_sub' he (ComputableInPolyTime.const 1))))
    exact computableInPolyTime_of_ext
      (poly_iteBool hcond (ComputableInPolyTime.const 1) hrec)
      fun _ => rfl

private theorem length_encUnary_eq' (n : ℕ) : (encUnary n).length = n := by
  change (List.replicate n true).length = n
  simp

private theorem foldl_add_le_sum (l : List ℕ) (acc : ℕ) :
    l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

private theorem list_sum_le_length_encList_unary (l : List ℕ) :
    l.sum ≤ (encList encUnary l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, length_encUnary_eq'] at ih ⊢
    omega

theorem computableInPolyTime_listSumUnary :
    ComputableInPolyTime listSumUnary (encList encUnary) encUnary := by
  unfold listSumUnary
  refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (list := id) (init := fun _ => 0) (step := (· + ·))
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary))
    (B := fun l => (encList encUnary l).length)
    (PolyBounded.of_forall_le 1 1 fun n => by simp)
    fun l i _ => ?_
  rw [length_encUnary_eq', foldl_add_le_sum, Nat.zero_add]
  have hsub : (l.take i).sum ≤ l.sum := by
    have h := List.take_append_drop i l
    have hsum := congrArg List.sum h
    rw [List.sum_append] at hsum
    omega
  exact hsub.trans (list_sum_le_length_encList_unary l)

theorem computableInPolyTime_lexFold :
    ComputableInPolyTime lexFold (encList (encPair encBool encBool)) encBool := by
  let encBB := encPair encBool encBool
  have hfold : ComputableInPolyTime
      (fun l : List (Bool × Bool) => l.foldl lexStep (false, true))
      (encList encBB) encBB := by
    refine ComputableInPolyTime.foldl' (encA := encBB) (encL := encList encBB) (encB := encBB)
      (list := id) (init := fun _ => (false, true)) (step := lexStep)
      ComputableInPolyTime.id' (ComputableInPolyTime.const (false, true))
      (ComputableInPolyTime.of_finite (encIn := encPair encBB encBB) (encOut := encBB)
        fun p => lexStep p.1 p.2)
      (B := fun _ => 4)
      (PolyBounded.of_forall_le 4 0 fun _ => by simp)
      fun l i _ => ?_
    have hlen : ∀ p : Bool × Bool, (encPair encBool encBool p).length ≤ 4 := by
      intro p
      have hp := length_encPair (enc₁ := encBool) (enc₂ := encBool) p
      have h1 : (encBool p.1).length = 1 := rfl
      have h2 : (encBool p.2).length = 1 := rfl
      omega
    exact hlen _
  exact (ComputableInPolyTime.snd encBool encBool).comp hfold

theorem computableInPolyTime_listNatLexLe :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listNatLexLe p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold listNatLexLe
  have hxs := ComputableInPolyTime.fst (encList encNat) (encList encNat)
  have hys := ComputableInPolyTime.snd (encList encNat) (encList encNat)
  have hcmps : ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        (List.range p.1.length).map fun i =>
          (decide (p.1.getD i 0 < p.2.getD i 0), p.1.getD i 0 == p.2.getD i 0))
      (encPair (encList encNat) (encList encNat)) (encList (encPair encBool encBool)) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (poly_length hxs)) ?_
    have hp := ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encUnary
    have hi := ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encUnary
    have ha := ComputableInPolyTime.listGetDWithInput (hxs.comp hp) hi 0
    have hb := ComputableInPolyTime.listGetDWithInput (hys.comp hp) hi 0
    exact (ComputableInPolyTime.binary_lt' ha hb).prod (ComputableInPolyTime.beq ha hb)
  exact computableInPolyTime_lexFold.comp hcmps

theorem computableInPolyTime_listBoolLexLe :
    ComputableInPolyTime (fun p : List Bool × List Bool => listBoolLexLe p.1 p.2)
      (encPair encPoly encPoly) encBool := by
  unfold listBoolLexLe
  have hxs := ComputableInPolyTime.fst encPoly encPoly
  have hys := ComputableInPolyTime.snd encPoly encPoly
  have hcmps : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (List.range p.1.length).map fun i =>
          (!p.1.getD i false && p.2.getD i false, p.1.getD i false == p.2.getD i false))
      (encPair encPoly encPoly) (encList (encPair encBool encBool)) := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (poly_length hxs)) ?_
    have hp := ComputableInPolyTime.fst (encPair encPoly encPoly) encUnary
    have hi := ComputableInPolyTime.snd (encPair encPoly encPoly) encUnary
    have ha := ComputableInPolyTime.listGetDWithInput (hxs.comp hp) hi false
    have hb := ComputableInPolyTime.listGetDWithInput (hys.comp hp) hi false
    exact (poly_and (poly_not ha) hb).prod (ComputableInPolyTime.beq ha hb)
  exact computableInPolyTime_lexFold.comp hcmps

theorem computableInPolyTime_isNodupNat (encN : ℕ ↪ List Bool) :
    ComputableInPolyTime isNodupNat (encList encN) encBool := by
  unfold isNodupNat
  have hlen : ComputableInPolyTime (fun xs : List ℕ => List.range xs.length)
      (encList encN) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length encN)
  refine ComputableInPolyTime.allWithInput hlen ?_
  have hxs := ComputableInPolyTime.fst (encList encN) encUnary
  have hi := ComputableInPolyTime.snd (encList encN) encUnary
  refine ComputableInPolyTime.allWithInput (hlen.comp hxs) ?_
  have hq := ComputableInPolyTime.fst (encPair (encList encN) encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair (encList encN) encUnary) encUnary
  have hxs' := hxs.comp hq
  have hi' := hi.comp hq
  have hlt := ComputableInPolyTime.unary_lt' hi' hj
  have heq := ComputableInPolyTime.beq
    (ComputableInPolyTime.listGetDWithInput hxs' hi' 0)
    (ComputableInPolyTime.listGetDWithInput hxs' hj 0)
  exact poly_or (poly_not hlt) (poly_not heq)

theorem computableInPolyTime_polyMonomial :
    ComputableInPolyTime (fun p : ℕ × ℕ => polyMonomial p.1 p.2)
      (encPair encUnary encUnary) encPoly := by
  unfold polyMonomial
  have hL := ComputableInPolyTime.fst encUnary encUnary
  have hd := ComputableInPolyTime.snd encUnary encUnary
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hL) ?_
  have hp := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  exact ComputableInPolyTime.unary_beq hj (hd.comp hp)

theorem computableInPolyTime_canonicalSplitList (B : ℕ) :
    ComputableInPolyTime (canonicalSplitList B) encGraph (encList encNat) := by
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hhigh : ComputableInPolyTime
      (fun H : Graph => H.distinctVertices.filter fun v =>
        decide (B + 1 < (H.distinctVertices.filter fun w => H.adjBool v w).length))
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hvs ?_
    have hH := ComputableInPolyTime.fst encGraph encNat
    have hv := ComputableInPolyTime.snd encGraph encNat
    have hnbrs : ComputableInPolyTime
        (fun p : Graph × ℕ => p.1.distinctVertices.filter fun w => p.1.adjBool p.2 w)
        (encPair encGraph encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (hvs.comp hH) ?_
      have hp := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
      have hw := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
      exact Graph.computableInPolyTime_adjBool_comp (hH.comp hp) (hv.comp hp) hw
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const (B + 1))
      (poly_length hnbrs)
  have hdeg2 : ComputableInPolyTime
      (fun H : Graph =>
        let vs := H.distinctVertices
        let high := vs.filter fun v => decide (B + 1 < (vs.filter fun w => H.adjBool v w).length)
        vs.filter fun u =>
          !high.contains u &&
            vs.any fun x =>
              !high.contains x && H.adjBool u x &&
                vs.any fun y => !high.contains y && !(x == y) && H.adjBool u y)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hvs ?_
    have hH := ComputableInPolyTime.fst encGraph encNat
    have hu := ComputableInPolyTime.snd encGraph encNat
    have hnotu := poly_not (ComputableInPolyTime.contains (hhigh.comp hH) hu)
    have hanyx : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          let vs := p.1.distinctVertices
          let high := vs.filter fun v =>
            decide (B + 1 < (vs.filter fun w => p.1.adjBool v w).length)
          vs.any fun x =>
            !high.contains x && p.1.adjBool p.2 x &&
              vs.any fun y => !high.contains y && !(x == y) && p.1.adjBool p.2 y)
        (encPair encGraph encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (hvs.comp hH) ?_
      have hp := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
      have hx := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
      have hH' := hH.comp hp
      have hu' := hu.comp hp
      have hnotx := poly_not (ComputableInPolyTime.contains (hhigh.comp hH') hx)
      have hadjux := Graph.computableInPolyTime_adjBool_comp hH' hu' hx
      have hanyy : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ =>
            let vs := q.1.1.distinctVertices
            let high := vs.filter fun v =>
              decide (B + 1 < (vs.filter fun w => q.1.1.adjBool v w).length)
            vs.any fun y => !high.contains y && !(q.2 == y) && q.1.1.adjBool q.1.2 y)
          (encPair (encPair encGraph encNat) encNat) encBool := by
        refine ComputableInPolyTime.anyWithInput (hvs.comp hH') ?_
        have hq := ComputableInPolyTime.fst (encPair (encPair encGraph encNat) encNat) encNat
        have hy := ComputableInPolyTime.snd (encPair (encPair encGraph encNat) encNat) encNat
        have hH'' := hH'.comp hq
        exact poly_and
          (poly_and (poly_not (ComputableInPolyTime.contains (hhigh.comp hH'') hy))
            (poly_not (ComputableInPolyTime.beq (hx.comp hq) hy)))
          (Graph.computableInPolyTime_adjBool_comp hH'' (hu'.comp hq) hy)
      exact poly_and (poly_and hnotx hadjux) hanyy
    exact poly_and hnotu hanyx
  have hbig : ComputableInPolyTime
      (fun H : Graph =>
        let vs := H.distinctVertices
        let high := vs.filter fun v => decide (B + 1 < (vs.filter fun w => H.adjBool v w).length)
        let deg2 := vs.filter fun u =>
          !high.contains u &&
            vs.any fun x =>
              !high.contains x && H.adjBool u x &&
                vs.any fun y => !high.contains y && !(x == y) && H.adjBool u y
        vs.filter fun v =>
          !high.contains v && (deg2.contains v || deg2.any fun u => H.adjBool v u))
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hvs ?_
    have hH := ComputableInPolyTime.fst encGraph encNat
    have hv := ComputableInPolyTime.snd encGraph encNat
    have hnotv := poly_not (ComputableInPolyTime.contains (hhigh.comp hH) hv)
    have hmem2 := ComputableInPolyTime.contains (hdeg2.comp hH) hv
    have hany2 : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          let vs := p.1.distinctVertices
          let high := vs.filter fun v =>
            decide (B + 1 < (vs.filter fun w => p.1.adjBool v w).length)
          let deg2 := vs.filter fun u =>
            !high.contains u &&
              vs.any fun x =>
                !high.contains x && p.1.adjBool u x &&
                  vs.any fun y => !high.contains y && !(x == y) && p.1.adjBool u y
          deg2.any fun u => p.1.adjBool p.2 u)
        (encPair encGraph encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (hdeg2.comp hH) ?_
      have hp := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
      have hu := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
      exact Graph.computableInPolyTime_adjBool_comp (hH.comp hp) (hv.comp hp) hu
    exact poly_and hnotv (poly_or hmem2 hany2)
  refine computableInPolyTime_of_ext (ComputableInPolyTime.filterWithInput hvs ?_) fun _ => rfl
  have hH := ComputableInPolyTime.fst encGraph encNat
  have hv := ComputableInPolyTime.snd encGraph encNat
  exact poly_or (ComputableInPolyTime.contains (hhigh.comp hH) hv)
    (ComputableInPolyTime.contains (hbig.comp hH) hv)

theorem computableInPolyTime_nbrMask :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => nbrMask p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encPoly := by
  unfold nbrMask
  have hHU := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hv := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat
  have hH := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hHU
  have hU := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hHU
  refine ComputableInPolyTime.mapWithInput hU ?_
  have hp := ComputableInPolyTime.fst (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hu := ComputableInPolyTime.snd (encPair (encPair encGraph (encList encNat)) encNat) encNat
  exact Graph.computableInPolyTime_adjBool_comp (hH.comp hp) (hv.comp hp) hu

theorem computableInPolyTime_restVerts :
    ComputableInPolyTime (fun p : Graph × List ℕ => restVerts p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold restVerts
  have hH := ComputableInPolyTime.fst encGraph (encList encNat)
  have hU := ComputableInPolyTime.snd encGraph (encList encNat)
  refine ComputableInPolyTime.filterWithInput
    (Graph.computableInPolyTime_distinctVertices.comp hH) ?_
  have hp := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat
  have hv := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat
  exact poly_not (ComputableInPolyTime.contains (hU.comp hp) hv)

theorem computableInPolyTime_isoCountList :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List Bool => isoCountList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encPoly) encUnary := by
  unfold isoCountList
  let encIn := encPair (encPair encGraph (encList encNat)) encPoly
  have hHU := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encPoly
  have hmask := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encPoly
  have hH := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hHU
  have hrest := computableInPolyTime_restVerts.comp hHU
  refine poly_length (ComputableInPolyTime.filterWithInput hrest ?_)
  have hp := ComputableInPolyTime.fst encIn encNat
  have hv := ComputableInPolyTime.snd encIn encNat
  have hnotAdj : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List Bool) × ℕ =>
        !((restVerts q.1.1.1 q.1.1.2).any fun w => q.1.1.1.adjBool q.2 w))
      (encPair encIn encNat) encBool := by
    refine poly_not (ComputableInPolyTime.anyWithInput (hrest.comp hp) ?_)
    have hq := ComputableInPolyTime.fst (encPair encIn encNat) encNat
    have hw := ComputableInPolyTime.snd (encPair encIn encNat) encNat
    exact Graph.computableInPolyTime_adjBool_comp ((hH.comp hp).comp hq) (hv.comp hq) hw
  have hmaskEq := ComputableInPolyTime.beq
    (computableInPolyTime_nbrMask.comp ((hHU.comp hp).prod hv)) (hmask.comp hp)
  exact poly_and hnotAdj hmaskEq

theorem computableInPolyTime_matchCountList :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (List Bool × List Bool) =>
        matchCountList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encPoly encPoly)) encUnary := by
  unfold matchCountList
  let encM2 := encPair encPoly encPoly
  let encIn := encPair (encPair encGraph (encList encNat)) encM2
  have hHU := ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encM2
  have hMM := ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encM2
  have hH := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hHU
  have hm1 := (ComputableInPolyTime.fst encPoly encPoly).comp hMM
  have hm2 := (ComputableInPolyTime.snd encPoly encPoly).comp hMM
  have hrest := computableInPolyTime_restVerts.comp hHU
  have hidx := ComputableInPolyTime.range.comp (poly_length hrest)
  refine poly_length (encB := encUnary)
    (ComputableInPolyTime.flatMapWithInput (encB := encUnary) hidx ?_)
  have hp := ComputableInPolyTime.fst encIn encUnary
  have hi := ComputableInPolyTime.snd encIn encUnary
  refine ComputableInPolyTime.filterWithInput (hidx.comp hp) ?_
  have hq := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
  have hp' := hp.comp hq
  have hi' := hi.comp hq
  have ha := ComputableInPolyTime.listGetDWithInput (hrest.comp hp') hi' 0
  have hb := ComputableInPolyTime.listGetDWithInput (hrest.comp hp') hj 0
  have hma := computableInPolyTime_nbrMask.comp ((hHU.comp hp').prod ha)
  have hmb := computableInPolyTime_nbrMask.comp ((hHU.comp hp').prod hb)
  exact poly_and
    (poly_and (ComputableInPolyTime.unary_lt' hi' hj)
      (Graph.computableInPolyTime_adjBool_comp (hH.comp hp') ha hb))
    (poly_or
      (poly_and (ComputableInPolyTime.beq hma (hm1.comp hp'))
        (ComputableInPolyTime.beq hmb (hm2.comp hp')))
      (poly_and (ComputableInPolyTime.beq hma (hm2.comp hp'))
        (ComputableInPolyTime.beq hmb (hm1.comp hp'))))

private theorem poly_matchCountList_comp {γ : Type} {enc : γ ↪ List Bool}
    {fHU : γ → Graph × List ℕ} {fm1 fm2 : γ → List Bool}
    (hHU : ComputableInPolyTime fHU enc (encPair encGraph (encList encNat)))
    (hm1 : ComputableInPolyTime fm1 enc encPoly)
    (hm2 : ComputableInPolyTime fm2 enc encPoly) :
    ComputableInPolyTime
      (fun x => matchCountList (fHU x).1 (fHU x).2 (fm1 x) (fm2 x)) enc encUnary :=
  computableInPolyTime_of_ext
    (computableInPolyTime_matchCountList.comp (hHU.prod (hm1.prod hm2)))
    fun _ => rfl

theorem computableInPolyTime_pullbackMask :
    ComputableInPolyTime (fun p : List ℕ × List Bool => pullbackMask p.1 p.2)
      (encPair (encList encUnary) encPoly) encPoly := by
  unfold pullbackMask
  have hp := ComputableInPolyTime.fst (encList encUnary) encPoly
  have hm := ComputableInPolyTime.snd (encList encUnary) encPoly
  refine ComputableInPolyTime.mapWithInput hp ?_
  have hq := ComputableInPolyTime.fst (encPair (encList encUnary) encPoly) encUnary
  have hi := ComputableInPolyTime.snd (encPair (encList encUnary) encPoly) encUnary
  exact ComputableInPolyTime.listGetDWithInput (hm.comp hq) hi false

theorem computableInPolyTime_allMasks (B : ℕ) :
    ComputableInPolyTime (allMasks B) encUnary (encList encPoly) := by
  unfold allMasks
  exact (computableInPolyTime_boundedTuples (encA := encBool) (splitBound B)).comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const [false, true]))

theorem computableInPolyTime_autCorePerms (B : ℕ) :
    ComputableInPolyTime (fun p : Graph × List ℕ => autCorePerms B p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encList encUnary)) := by
  unfold autCorePerms
  let encHU := encPair encGraph (encList encNat)
  have hH := ComputableInPolyTime.fst encGraph (encList encNat)
  have hU := ComputableInPolyTime.snd encGraph (encList encNat)
  have hk := poly_length hU
  have hidx := ComputableInPolyTime.range.comp hk
  have hmasks := (computableInPolyTime_allMasks B).comp hk
  have hcands : ComputableInPolyTime
      (fun p : Graph × List ℕ => boundedTuples (splitBound B) p.2.length (List.range p.2.length))
      encHU (encList (encList encUnary)) :=
    (computableInPolyTime_boundedTuples (encA := encUnary) (splitBound B)).comp (hk.prod hidx)
  refine ComputableInPolyTime.filterWithInput hcands ?_
  have hhu := ComputableInPolyTime.fst encHU (encList encUnary)
  have hp := ComputableInPolyTime.snd encHU (encList encUnary)
  have hnodup := (computableInPolyTime_isNodupNat encUnary).comp hp
  have hadj : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List ℕ =>
        (List.range q.1.2.length).all fun i =>
          (List.range q.1.2.length).all fun j =>
            q.1.1.adjBool (q.1.2.getD (q.2.getD i 0) 0) (q.1.2.getD (q.2.getD j 0) 0) ==
              q.1.1.adjBool (q.1.2.getD i 0) (q.1.2.getD j 0))
      (encPair encHU (encList encUnary)) encBool := by
    refine ComputableInPolyTime.allWithInput (hidx.comp hhu) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encHU (encList encUnary)) encUnary
    have hi := ComputableInPolyTime.snd (encPair encHU (encList encUnary)) encUnary
    refine ComputableInPolyTime.allWithInput ((hidx.comp hhu).comp hq1) ?_
    have hq2 := ComputableInPolyTime.fst
      (encPair (encPair encHU (encList encUnary)) encUnary) encUnary
    have hj := ComputableInPolyTime.snd
      (encPair (encPair encHU (encList encUnary)) encUnary) encUnary
    have hhu2 := (hhu.comp hq1).comp hq2
    have hp2 := (hp.comp hq1).comp hq2
    have hi2 := hi.comp hq2
    have hH2 := hH.comp hhu2
    have hU2 := hU.comp hhu2
    have hpi := ComputableInPolyTime.listGetDWithInput hp2 hi2 0
    have hpj := ComputableInPolyTime.listGetDWithInput hp2 hj 0
    exact ComputableInPolyTime.beq
      (Graph.computableInPolyTime_adjBool_comp hH2
        (ComputableInPolyTime.listGetDWithInput hU2 hpi 0)
        (ComputableInPolyTime.listGetDWithInput hU2 hpj 0))
      (Graph.computableInPolyTime_adjBool_comp hH2
        (ComputableInPolyTime.listGetDWithInput hU2 hi2 0)
        (ComputableInPolyTime.listGetDWithInput hU2 hj 0))
  have hiso : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List ℕ =>
        (allMasks B q.1.2.length).all fun m =>
          isoCountList q.1.1 q.1.2 (pullbackMask q.2 m) == isoCountList q.1.1 q.1.2 m)
      (encPair encHU (encList encUnary)) encBool := by
    refine ComputableInPolyTime.allWithInput (hmasks.comp hhu) ?_
    have hq := ComputableInPolyTime.fst (encPair encHU (encList encUnary)) encPoly
    have hm := ComputableInPolyTime.snd (encPair encHU (encList encUnary)) encPoly
    have hpb := computableInPolyTime_pullbackMask.comp ((hp.comp hq).prod hm)
    exact ComputableInPolyTime.beq
      (computableInPolyTime_isoCountList.comp ((hhu.comp hq).prod hpb))
      (computableInPolyTime_isoCountList.comp ((hhu.comp hq).prod hm))
  have hmatch : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List ℕ =>
        (allMasks B q.1.2.length).all fun m1 =>
          (allMasks B q.1.2.length).all fun m2 =>
            !listBoolLexLe m1 m2 ||
              matchCountList q.1.1 q.1.2 (pullbackMask q.2 m1) (pullbackMask q.2 m2) ==
                matchCountList q.1.1 q.1.2 m1 m2)
      (encPair encHU (encList encUnary)) encBool := by
    refine ComputableInPolyTime.allWithInput (hmasks.comp hhu) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encHU (encList encUnary)) encPoly
    have hm1 := ComputableInPolyTime.snd (encPair encHU (encList encUnary)) encPoly
    refine ComputableInPolyTime.allWithInput ((hmasks.comp hhu).comp hq1) ?_
    have hq2 := ComputableInPolyTime.fst
      (encPair (encPair encHU (encList encUnary)) encPoly) encPoly
    have hm2 := ComputableInPolyTime.snd
      (encPair (encPair encHU (encList encUnary)) encPoly) encPoly
    have hhu2 := (hhu.comp hq1).comp hq2
    have hp2 := (hp.comp hq1).comp hq2
    have hm1' := hm1.comp hq2
    have hpb1 := computableInPolyTime_pullbackMask.comp (hp2.prod hm1')
    have hpb2 := computableInPolyTime_pullbackMask.comp (hp2.prod hm2)
    exact computableInPolyTime_of_ext
      (poly_or (poly_not (computableInPolyTime_listBoolLexLe.comp (hm1'.prod hm2)))
        (ComputableInPolyTime.beq
          (poly_matchCountList_comp hhu2 hpb1 hpb2)
          (poly_matchCountList_comp hhu2 hm1' hm2)))
      fun _ => rfl
  exact poly_and (poly_and (poly_and hnodup hadj) hiso) hmatch

theorem computableInPolyTime_coreEmbReps (B : ℕ) :
    ComputableInPolyTime (fun p : (Graph × Graph) × List ℕ => coreEmbReps B p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) (encList encNat)) (encList (encList encNat)) := by
  unfold coreEmbReps
  let encIn := encPair (encPair encGraph encGraph) (encList encNat)
  have hHG := ComputableInPolyTime.fst (encPair encGraph encGraph) (encList encNat)
  have hU := ComputableInPolyTime.snd (encPair encGraph encGraph) (encList encNat)
  have hH := (ComputableInPolyTime.fst encGraph encGraph).comp hHG
  have hG := (ComputableInPolyTime.snd encGraph encGraph).comp hHG
  have hk := poly_length hU
  have hidx := ComputableInPolyTime.range.comp hk
  have hauts := (computableInPolyTime_autCorePerms B).comp (hH.prod hU)
  have hcands : ComputableInPolyTime
      (fun p : (Graph × Graph) × List ℕ =>
        boundedTuples (splitBound B) p.2.length p.1.2.distinctVertices)
      encIn (encList (encList encNat)) :=
    (computableInPolyTime_boundedTuples (encA := encNat) (splitBound B)).comp
      (hk.prod (Graph.computableInPolyTime_distinctVertices.comp hG))
  refine ComputableInPolyTime.filterWithInput hcands ?_
  have hp := ComputableInPolyTime.fst encIn (encList encNat)
  have hf := ComputableInPolyTime.snd encIn (encList encNat)
  have hnodup := (computableInPolyTime_isNodupNat encNat).comp hf
  have hhom : ComputableInPolyTime
      (fun q : ((Graph × Graph) × List ℕ) × List ℕ =>
        (List.range q.1.2.length).all fun i =>
          (List.range q.1.2.length).all fun j =>
            !q.1.1.1.adjBool (q.1.2.getD i 0) (q.1.2.getD j 0) ||
              q.1.1.2.adjBool (q.2.getD i 0) (q.2.getD j 0))
      (encPair encIn (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (hidx.comp hp) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encIn (encList encNat)) encUnary
    have hi := ComputableInPolyTime.snd (encPair encIn (encList encNat)) encUnary
    refine ComputableInPolyTime.allWithInput ((hidx.comp hp).comp hq1) ?_
    have hq2 := ComputableInPolyTime.fst
      (encPair (encPair encIn (encList encNat)) encUnary) encUnary
    have hj := ComputableInPolyTime.snd
      (encPair (encPair encIn (encList encNat)) encUnary) encUnary
    have hp2 := (hp.comp hq1).comp hq2
    have hf2 := (hf.comp hq1).comp hq2
    have hi2 := hi.comp hq2
    exact poly_or
      (poly_not (Graph.computableInPolyTime_adjBool_comp (hH.comp hp2)
        (ComputableInPolyTime.listGetDWithInput (hU.comp hp2) hi2 0)
        (ComputableInPolyTime.listGetDWithInput (hU.comp hp2) hj 0)))
      (Graph.computableInPolyTime_adjBool_comp (hG.comp hp2)
        (ComputableInPolyTime.listGetDWithInput hf2 hi2 0)
        (ComputableInPolyTime.listGetDWithInput hf2 hj 0))
  have hmin : ComputableInPolyTime
      (fun q : ((Graph × Graph) × List ℕ) × List ℕ =>
        (autCorePerms B q.1.1.1 q.1.2).all fun perm =>
          listNatLexLe q.2 (perm.map fun i => q.2.getD i 0))
      (encPair encIn (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (hauts.comp hp) ?_
    have hq := ComputableInPolyTime.fst (encPair encIn (encList encNat)) (encList encUnary)
    have hperm := ComputableInPolyTime.snd (encPair encIn (encList encNat)) (encList encUnary)
    have hact : ComputableInPolyTime
        (fun r : (((Graph × Graph) × List ℕ) × List ℕ) × List ℕ =>
          r.2.map fun i => r.1.2.getD i 0)
        (encPair (encPair encIn (encList encNat)) (encList encUnary)) (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hperm ?_
      have hr := ComputableInPolyTime.fst
        (encPair (encPair encIn (encList encNat)) (encList encUnary)) encUnary
      have hi := ComputableInPolyTime.snd
        (encPair (encPair encIn (encList encNat)) (encList encUnary)) encUnary
      exact ComputableInPolyTime.listGetDWithInput ((hf.comp hq).comp hr) hi 0
    exact computableInPolyTime_listNatLexLe.comp ((hf.comp hq).prod hact)
  exact poly_and (poly_and hnodup hhom) hmin

theorem computableInPolyTime_activeVTypes (B : ℕ) :
    ComputableInPolyTime (fun p : Graph × List ℕ => activeVTypes B p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encPoly) := by
  unfold activeVTypes
  let encHU := encPair encGraph (encList encNat)
  have hU := ComputableInPolyTime.snd encGraph (encList encNat)
  have hmasks := (computableInPolyTime_allMasks B).comp (poly_length hU)
  refine ComputableInPolyTime.filterWithInput hmasks ?_
  have hhu := ComputableInPolyTime.fst encHU encPoly
  have hm := ComputableInPolyTime.snd encHU encPoly
  exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
    (computableInPolyTime_isoCountList.comp (hhu.prod hm))

theorem computableInPolyTime_activeETypes (B : ℕ) :
    ComputableInPolyTime (fun p : Graph × List ℕ => activeETypes B p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encPair encPoly encPoly)) := by
  unfold activeETypes
  let encHU := encPair encGraph (encList encNat)
  have hU := ComputableInPolyTime.snd encGraph (encList encNat)
  have hmasks := (computableInPolyTime_allMasks B).comp (poly_length hU)
  refine ComputableInPolyTime.flatMapWithInput hmasks ?_
  have hhu := ComputableInPolyTime.fst encHU encPoly
  have hm1 := ComputableInPolyTime.snd encHU encPoly
  have hfilt : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × List Bool =>
        (allMasks B q.1.2.length).filter fun m2 =>
          listBoolLexLe q.2 m2 && decide (0 < matchCountList q.1.1 q.1.2 q.2 m2))
      (encPair encHU encPoly) (encList encPoly) := by
    refine ComputableInPolyTime.filterWithInput (hmasks.comp hhu) ?_
    have hq := ComputableInPolyTime.fst (encPair encHU encPoly) encPoly
    have hm2 := ComputableInPolyTime.snd (encPair encHU encPoly) encPoly
    exact computableInPolyTime_of_ext
      (poly_and
        (computableInPolyTime_listBoolLexLe.comp ((hm1.comp hq).prod hm2))
        (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
          (poly_matchCountList_comp (hhu.comp hq) (hm1.comp hq) hm2)))
      fun _ => rfl
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hq := ComputableInPolyTime.fst (encPair encHU encPoly) encPoly
  have hm2 := ComputableInPolyTime.snd (encPair encHU encPoly) encPoly
  exact (hm1.comp hq).prod hm2

theorem computableInPolyTime_validVBool :
    ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (ℕ × List Bool) => validVBool p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encPoly)) encBool := by
  unfold validVBool
  let encGf := encPair encGraph (encList encNat)
  let encWm := encPair encNat encPoly
  let encIn := encPair encGf encWm
  have hGf := ComputableInPolyTime.fst encGf encWm
  have hWm := ComputableInPolyTime.snd encGf encWm
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hGf
  have hf := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hGf
  have hw := (ComputableInPolyTime.fst encNat encPoly).comp hWm
  have hm := (ComputableInPolyTime.snd encNat encPoly).comp hWm
  refine ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range.comp (poly_length hf)) ?_
  have hp := ComputableInPolyTime.fst encIn encUnary
  have hidx := ComputableInPolyTime.snd encIn encUnary
  exact poly_or
    (poly_not (ComputableInPolyTime.listGetDWithInput (hm.comp hp) hidx false))
    (Graph.computableInPolyTime_adjBool_comp (hG.comp hp) (hw.comp hp)
      (ComputableInPolyTime.listGetDWithInput (hf.comp hp) hidx 0))

theorem computableInPolyTime_orientOddBool :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        orientOddBool p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat))
        (encPair encPoly encPoly)) encBool := by
  unfold orientOddBool
  let encGf := encPair encGraph (encList encNat)
  let encW2 := encPair encNat encNat
  let encM2 := encPair encPoly encPoly
  let encIn := encPair (encPair encGf encW2) encM2
  have h1 := ComputableInPolyTime.fst (encPair encGf encW2) encM2
  have hM2 := ComputableInPolyTime.snd (encPair encGf encW2) encM2
  have hGf := (ComputableInPolyTime.fst encGf encW2).comp h1
  have hW2 := (ComputableInPolyTime.snd encGf encW2).comp h1
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hGf
  have hw1 := (ComputableInPolyTime.fst encNat encNat).comp hW2
  have hw2 := (ComputableInPolyTime.snd encNat encNat).comp hW2
  have hm1 := (ComputableInPolyTime.fst encPoly encPoly).comp hM2
  have hm2 := (ComputableInPolyTime.snd encPoly encPoly).comp hM2
  have hv11 := computableInPolyTime_validVBool.comp (hGf.prod (hw1.prod hm1))
  have hv22 := computableInPolyTime_validVBool.comp (hGf.prod (hw2.prod hm2))
  have hv12 := computableInPolyTime_validVBool.comp (hGf.prod (hw1.prod hm2))
  have hv21 := computableInPolyTime_validVBool.comp (hGf.prod (hw2.prod hm1))
  exact poly_and
    (Graph.computableInPolyTime_adjBool_comp hG hw1 hw2)
    (poly_iteBool (ComputableInPolyTime.beq hm1 hm2)
      (poly_and hv11 hv22)
      (poly_xor (poly_and hv11 hv22) (poly_and hv12 hv21)))

theorem computableInPolyTime_extDemand (B : ℕ) :
    ComputableInPolyTime (fun p : Graph × List ℕ => extDemand B p.1 p.2)
      (encPair encGraph (encList encNat)) encUnary := by
  let encHU := encPair encGraph (encList encNat)
  have hvTypes := computableInPolyTime_activeVTypes B
  have heTypes := computableInPolyTime_activeETypes B
  have hdemV : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        listSumUnary ((activeVTypes B p.1 p.2).map fun mask => isoCountList p.1 p.2 mask))
      encHU encUnary := by
    refine computableInPolyTime_listSumUnary.comp (ComputableInPolyTime.mapWithInput hvTypes ?_)
    have hp := ComputableInPolyTime.fst encHU encPoly
    have hmask := ComputableInPolyTime.snd encHU encPoly
    exact computableInPolyTime_of_ext
      (computableInPolyTime_isoCountList.comp (hp.prod hmask)) fun _ => rfl
  have hdemE : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        listSumUnary ((activeETypes B p.1 p.2).map fun e => matchCountList p.1 p.2 e.1 e.2))
      encHU encUnary := by
    refine computableInPolyTime_listSumUnary.comp (ComputableInPolyTime.mapWithInput heTypes ?_)
    have hp := ComputableInPolyTime.fst encHU (encPair encPoly encPoly)
    have he := ComputableInPolyTime.snd encHU (encPair encPoly encPoly)
    exact computableInPolyTime_of_ext
      (computableInPolyTime_matchCountList.comp (hp.prod he)) fun _ => rfl
  exact computableInPolyTime_of_ext
    (ComputableInPolyTime.unary_add' hdemV
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hdemE))
    fun _ => rfl

theorem computableInPolyTime_extTarget (B : ℕ) :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => extTarget B p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) encUnary := by
  let encHU := encPair encGraph (encList encNat)
  let encIn := encPair encHU encUnary
  have hHU := ComputableInPolyTime.fst encHU encUnary
  have hm := ComputableInPolyTime.snd encHU encUnary
  have hb := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have hvTypes := (computableInPolyTime_activeVTypes B).comp hHU
  have heTypes := (computableInPolyTime_activeETypes B).comp hHU
  have hs := poly_length hvTypes
  have ht := poly_length heTypes
  have htargetV : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        let vTypes := activeVTypes B p.1.1 p.1.2
        listSumUnary ((List.range vTypes.length).map fun a =>
          isoCountList p.1.1 p.1.2 (vTypes.getD a []) *
            boundedPow (maxTypes B) (p.2 + 1) a))
      encIn encUnary := by
    refine computableInPolyTime_listSumUnary.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hs) ?_)
    have hp := ComputableInPolyTime.fst encIn encUnary
    have ha := ComputableInPolyTime.snd encIn encUnary
    have hv := ComputableInPolyTime.listGetDWithInput (hvTypes.comp hp) ha []
    exact computableInPolyTime_of_ext
      (ComputableInPolyTime.unary_mul'
        (computableInPolyTime_isoCountList.comp ((hHU.comp hp).prod hv))
        ((computableInPolyTime_boundedPow (maxTypes B)).comp ((hb.comp hp).prod ha)))
      fun _ => rfl
  have htargetE : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        let vTypes := activeVTypes B p.1.1 p.1.2
        let eTypes := activeETypes B p.1.1 p.1.2
        listSumUnary ((List.range eTypes.length).map fun idx =>
          let e := eTypes.getD idx ([], [])
          2 * matchCountList p.1.1 p.1.2 e.1 e.2 *
            boundedPow (maxTypes B) (p.2 + 1) (vTypes.length + idx)))
      encIn encUnary := by
    refine computableInPolyTime_listSumUnary.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp ht) ?_)
    have hp := ComputableInPolyTime.fst encIn encUnary
    have hidx := ComputableInPolyTime.snd encIn encUnary
    have he := ComputableInPolyTime.listGetDWithInput (heTypes.comp hp) hidx ([], [])
    exact computableInPolyTime_of_ext
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (computableInPolyTime_matchCountList.comp ((hHU.comp hp).prod he)))
        ((computableInPolyTime_boundedPow (maxTypes B)).comp
          ((hb.comp hp).prod (ComputableInPolyTime.unary_add' (hs.comp hp) hidx))))
      fun _ => rfl
  exact computableInPolyTime_of_ext
    (ComputableInPolyTime.unary_add' htargetV htargetE) fun _ => rfl

theorem computableInPolyTime_extMat (B : ℕ) :
    ComputableInPolyTime
      (fun p : (((Graph × Graph) × List ℕ) × List ℕ) × ℕ =>
        extMat B p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph encGraph) (encList encNat)) (encList encNat))
        encUnary) encPolyMat := by
  let encHG := encPair encGraph encGraph
  let encHGU := encPair encHG (encList encNat)
  let encHGUf := encPair encHGU (encList encNat)
  let encIn := encPair encHGUf encUnary
  have hHGUf := ComputableInPolyTime.fst encHGUf encUnary
  have hL := ComputableInPolyTime.snd encHGUf encUnary
  have hHGU := (ComputableInPolyTime.fst encHGU (encList encNat)).comp hHGUf
  have hf := (ComputableInPolyTime.snd encHGU (encList encNat)).comp hHGUf
  have hHG := (ComputableInPolyTime.fst encHG (encList encNat)).comp hHGU
  have hU := (ComputableInPolyTime.snd encHG (encList encNat)).comp hHGU
  have hH := (ComputableInPolyTime.fst encGraph encGraph).comp hHG
  have hG := (ComputableInPolyTime.snd encGraph encGraph).comp hHG
  have hHU := hH.prod hU
  have hGf := hG.prod hf
  have hgRest : ComputableInPolyTime
      (fun p : (((Graph × Graph) × List ℕ) × List ℕ) × ℕ =>
        p.1.1.1.2.distinctVertices.filter fun w => !p.1.2.contains w)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    have hp := ComputableInPolyTime.fst encIn encNat
    have hw := ComputableInPolyTime.snd encIn encNat
    exact poly_not (ComputableInPolyTime.contains (hf.comp hp) hw)
  have hm := poly_length hgRest
  have hb := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 1)
  have hvTypes := (computableInPolyTime_activeVTypes B).comp hHU
  have heTypes := (computableInPolyTime_activeETypes B).comp hHU
  have hs := poly_length hvTypes
  have ht := poly_length heTypes
  have hmIdx := ComputableInPolyTime.range.comp hm
  refine computableInPolyTime_of_ext (ComputableInPolyTime.mapWithInput hmIdx ?_) fun _ => rfl
  have hp1 := ComputableInPolyTime.fst encIn encUnary
  have hi := ComputableInPolyTime.snd encIn encUnary
  refine ComputableInPolyTime.mapWithInput (hmIdx.comp hp1) ?_
  have hq2 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
  have hj := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
  have hp2 := hp1.comp hq2
  have hi2 := hi.comp hq2
  have hL2 := hL.comp hp2
  have hb2 := hb.comp hp2
  have hs2 := hs.comp hp2
  have ht2 := ht.comp hp2
  have hwi := ComputableInPolyTime.listGetDWithInput (hgRest.comp hp2) hi2 0
  have hwj := ComputableInPolyTime.listGetDWithInput (hgRest.comp hp2) hj 0
  have hdiagFilt : ComputableInPolyTime
      (fun r : (((((Graph × Graph) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        let p := r.1.1
        let gRest := p.1.1.1.2.distinctVertices.filter fun w => !p.1.2.contains w
        let vTypes := activeVTypes B p.1.1.1.1 p.1.1.2
        (List.range vTypes.length).filter fun a =>
          validVBool p.1.1.1.2 p.1.2 (gRest.getD r.1.2 0) (vTypes.getD a []))
      (encPair (encPair encIn encUnary) encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hs2) ?_
    have hr := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have ha := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary) encUnary
    exact computableInPolyTime_of_ext
      (computableInPolyTime_validVBool.comp
        (((hGf.comp hp2).comp hr).prod
          ((hwi.comp hr).prod
            (ComputableInPolyTime.listGetDWithInput ((hvTypes.comp hp2).comp hr) ha []))))
      fun _ => rfl
  have hdiagTerms : ComputableInPolyTime
      (fun r : (((((Graph × Graph) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        let p := r.1.1
        let gRest := p.1.1.1.2.distinctVertices.filter fun w => !p.1.2.contains w
        let vTypes := activeVTypes B p.1.1.1.1 p.1.1.2
        ((List.range vTypes.length).filter fun a =>
          validVBool p.1.1.1.2 p.1.2 (gRest.getD r.1.2 0) (vTypes.getD a [])).map fun a =>
          polyMonomial p.2 (boundedPow (maxTypes B) (gRest.length + 1) a))
      (encPair (encPair encIn encUnary) encUnary) encPolyVec := by
    refine ComputableInPolyTime.mapWithInput hdiagFilt ?_
    have hr := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have ha := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary) encUnary
    exact computableInPolyTime_of_ext
      (computableInPolyTime_polyMonomial.comp
        ((hL2.comp hr).prod
          ((computableInPolyTime_boundedPow (maxTypes B)).comp ((hb2.comp hr).prod ha))))
      fun _ => rfl
  have hdiag := computableInPolyTime_polySum.comp
    (hL2.prod (ComputableInPolyTime.cons' (computableInPolyTime_polyOne.comp hL2) hdiagTerms))
  have hoffFilt : ComputableInPolyTime
      (fun r : (((((Graph × Graph) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        let p := r.1.1
        let gRest := p.1.1.1.2.distinctVertices.filter fun w => !p.1.2.contains w
        let eTypes := activeETypes B p.1.1.1.1 p.1.1.2
        (List.range eTypes.length).filter fun idx =>
          let e := eTypes.getD idx ([], [])
          orientOddBool p.1.1.1.2 p.1.2 (gRest.getD r.1.2 0) (gRest.getD r.2 0) e.1 e.2)
      (encPair (encPair encIn encUnary) encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp ht2) ?_
    have hr := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have hidx := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary) encUnary
    have he := ComputableInPolyTime.listGetDWithInput
      ((heTypes.comp hp2).comp hr) hidx ([], [])
    exact computableInPolyTime_of_ext
      (computableInPolyTime_orientOddBool.comp
        ((((hGf.comp hp2).comp hr).prod ((hwi.comp hr).prod (hwj.comp hr))).prod he))
      fun _ => rfl
  have hoffTerms : ComputableInPolyTime
      (fun r : (((((Graph × Graph) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        let p := r.1.1
        let gRest := p.1.1.1.2.distinctVertices.filter fun w => !p.1.2.contains w
        let vTypes := activeVTypes B p.1.1.1.1 p.1.1.2
        let eTypes := activeETypes B p.1.1.1.1 p.1.1.2
        ((List.range eTypes.length).filter fun idx =>
          let e := eTypes.getD idx ([], [])
          orientOddBool p.1.1.1.2 p.1.2 (gRest.getD r.1.2 0) (gRest.getD r.2 0) e.1 e.2).map
          fun idx =>
            polyMonomial p.2 (boundedPow (maxTypes B) (gRest.length + 1) (vTypes.length + idx)))
      (encPair (encPair encIn encUnary) encUnary) encPolyVec := by
    refine ComputableInPolyTime.mapWithInput hoffFilt ?_
    have hr := ComputableInPolyTime.fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have hidx := ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encUnary) encUnary
    exact computableInPolyTime_of_ext
      (computableInPolyTime_polyMonomial.comp
        ((hL2.comp hr).prod
          ((computableInPolyTime_boundedPow (maxTypes B)).comp
            ((hb2.comp hr).prod (ComputableInPolyTime.unary_add' (hs2.comp hr) hidx)))))
      fun _ => rfl
  have hoff := computableInPolyTime_polySum.comp (hL2.prod hoffTerms)
  exact computableInPolyTime_of_ext
    (poly_iteBool (ComputableInPolyTime.unary_beq hi2 hj) hdiag hoff) fun _ => rfl

theorem computableInPolyTime_extParityList (B : ℕ) :
    ComputableInPolyTime
      (fun p : ((Graph × Graph) × List ℕ) × List ℕ =>
        extParityList B p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encGraph) (encList encNat)) (encList encNat))
      encBool := by
  let encHG := encPair encGraph encGraph
  let encHGU := encPair encHG (encList encNat)
  let encIn := encPair encHGU (encList encNat)
  have hHGU := ComputableInPolyTime.fst encHGU (encList encNat)
  have hf := ComputableInPolyTime.snd encHGU (encList encNat)
  have hHG := (ComputableInPolyTime.fst encHG (encList encNat)).comp hHGU
  have hU := (ComputableInPolyTime.snd encHG (encList encNat)).comp hHGU
  have hH := (ComputableInPolyTime.fst encGraph encGraph).comp hHG
  have hG := (ComputableInPolyTime.snd encGraph encGraph).comp hHG
  have hHU := hH.prod hU
  have hgRest : ComputableInPolyTime
      (fun p : ((Graph × Graph) × List ℕ) × List ℕ =>
        p.1.1.2.distinctVertices.filter fun w => !p.2.contains w)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    have hp := ComputableInPolyTime.fst encIn encNat
    have hw := ComputableInPolyTime.snd encIn encNat
    exact poly_not (ComputableInPolyTime.contains (hf.comp hp) hw)
  have hm := poly_length hgRest
  have hdemand := (computableInPolyTime_extDemand B).comp hHU
  have htarget := (computableInPolyTime_extTarget B).comp (hHU.prod hm)
  have hL := ComputableInPolyTime.unary_add' htarget (ComputableInPolyTime.const 1)
  have hmat := (computableInPolyTime_extMat B).comp (ComputableInPolyTime.id'.prod hL)
  have hdet := computableInPolyTime_berkowitzDet.comp (hL.prod hmat)
  have hbit := ComputableInPolyTime.listGetDWithInput hdet htarget false
  exact computableInPolyTime_of_ext
    (poly_iteBool (ComputableInPolyTime.unary_lt' hm hdemand)
      (ComputableInPolyTime.const false) hbit)
    fun _ => rfl

/-- For every fixed bound `B : ℕ`, the matching-splittable subgraph-parity algorithm
`decideMatchingSplitSub B` runs in deterministic polynomial time. -/
theorem computableInPolyTime_decideMatchingSplitSub (B : ℕ) :
    ComputableInPolyTime (decideMatchingSplitSub B) encSubInstance encBool := by
  have hH : ComputableInPolyTime SubInstance.pattern encSubInstance encGraph :=
    encSubInstance_pattern_polyTime ComputableInPolyTime.id'
  have hG : ComputableInPolyTime SubInstance.host encSubInstance encGraph :=
    encSubInstance_host_polyTime ComputableInPolyTime.id'
  have huList := (computableInPolyTime_canonicalSplitList B).comp hH
  have hcond := ComputableInPolyTime.unary_le'
    (poly_length huList) (ComputableInPolyTime.const (splitBound B))
  have hreps := (computableInPolyTime_coreEmbReps B).comp ((hH.prod hG).prod huList)
  have hbits : ComputableInPolyTime
      (fun x : SubInstance =>
        (coreEmbReps B x.pattern x.host (canonicalSplitList B x.pattern)).map fun f =>
          extParityList B x.pattern x.host (canonicalSplitList B x.pattern) f)
      encSubInstance encPoly := by
    refine ComputableInPolyTime.mapWithInput hreps ?_
    have hx := ComputableInPolyTime.fst encSubInstance (encList encNat)
    have hf := ComputableInPolyTime.snd encSubInstance (encList encNat)
    exact computableInPolyTime_of_ext
      ((computableInPolyTime_extParityList B).comp
        ((((hH.comp hx).prod (hG.comp hx)).prod (huList.comp hx)).prod hf))
      fun _ => rfl
  exact computableInPolyTime_of_ext
    (poly_iteBool hcond (computableInPolyTime_boolListXor_list.comp hbits)
      (ComputableInPolyTime.const false))
    fun _ => rfl

end Papers.arxiv_2301_01696
