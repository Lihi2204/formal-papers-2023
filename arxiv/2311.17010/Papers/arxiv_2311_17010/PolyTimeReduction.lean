module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.DegreeReduction
public import Papers.arxiv_2311_17010.PolyTimeChainEq
public import Papers.arxiv_2311_17010.PolyTimeEdgeCover
public import Papers.arxiv_2311_17010.PolyTimeFactorization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Degree Reduction (`Lemma~\ref{lem:reducedegrees}`)

Implements table-level partial-cover construction (`computePartialCoverTable`), degree reduction
(`reducedInstanceTable`), and solution lifting (`liftReducedCoverTable`), certifying all three
under `Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2311_17010.encObs4Table`: canonical encoding of a `4`-Obstruction Covering table
  triple `(adj, links, cost)`.
* `Papers.arxiv_2311_17010.tabLink`, `symNatCostAt`, `compCornersTable`, `compDegTable`,
  `highDegCompsTable`, `highDegCornersTable`, `isCutEdgeTable`.
* `Papers.arxiv_2311_17010.computePartialCoverTable`, `reducedInstanceTable`,
  `liftReducedCoverTable`.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_computePartialCoverTable`,
  `Papers.arxiv_2311_17010.computableInPolyTime_reducedInstanceTable`,
  `Papers.arxiv_2311_17010.computableInPolyTime_liftReducedCoverTable`.
-/

public section

namespace Papers.arxiv_2311_17010

open Cslib.Algorithms.Lean.Euler Turing.MultiTapeTM ComputableInPolyTime

private lemma polyEqR {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private lemma anyPairR {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).any fun a => p (x, a)) encIn encBool :=
  anyWithInput (test := fun x a => p (x, a)) hlist hp

private lemma filterPairR {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {p : γ × α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).filter fun a => p (x, a)) encIn (encList encA) :=
  filterWithInput (test := fun x a => p (x, a)) hlist hp

private lemma mapPairR {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput (f := fun x a => f (x, a)) hlist hf

private lemma optionElimPairR {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {opt : γ → Option α} {fb : γ → β} {f : γ × α → β}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    (hfb : ComputableInPolyTime fb encIn encB)
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (opt x).elim (fb x) fun a => f (x, a)) encIn encB :=
  optionElimWithInput (body := fun x a => f (x, a)) hopt hfb hf

/-! ### Shared `4`-Obstruction Table Encodings and Subroutines -/

/-- Canonical encoding of a `4`-Obstruction Covering table triple `(adj, links, cost)`. -/
abbrev encObs4Table :
    (List (List Bool) × List (List Bool) × List (List ℕ)) ↪ List Bool :=
  encPair encAdjTable (encPair encAdjTable encNatTable)

/-- Symmetrized available-link test: `(u, v)` is both an edge of `adj` and a link of `links`. -/
@[expose] def tabLink (adj links : List (List Bool)) (u v : ℕ) : Bool :=
  cAdj adj u v && cAdj links u v

/-- Symmetrized binary `ℕ` cost lookup `natCostAt cost (min u v) (max u v)`. -/
@[expose] def symNatCostAt (cost : List (List ℕ)) (u v : ℕ) : ℕ :=
  natCostAt cost (min u v) (max u v)

/-- `tabLink` is computable in polynomial time. -/
theorem computableInPolyTime_tabLink {γ : Type} {encIn : γ ↪ List Bool}
    {adj links : γ → List (List Bool)} {u v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encAdjTable)
    (hlinks : ComputableInPolyTime links encIn encAdjTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => tabLink (adj x) (links x) (u x) (v x)) encIn encBool :=
  bool_and.comp
    ((computableInPolyTime_cAdj hadj hu hv).prod (computableInPolyTime_cAdj hlinks hu hv))

/-- `symNatCostAt` is computable in polynomial time. -/
theorem computableInPolyTime_symNatCostAt {γ : Type} {encIn : γ ↪ List Bool}
    {cost : γ → List (List ℕ)} {u v : γ → ℕ}
    (hcost : ComputableInPolyTime cost encIn encNatTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => symNatCostAt (cost x) (u x) (v x)) encIn encNat :=
  computableInPolyTime_natCostAt hcost
    (computableInPolyTime_unary_min' hu hv) (computableInPolyTime_unary_max' hu hv)

/-- Table-level corners of chain component `c`: vertices in `tabCompVerts c` adjacent to some
vertex outside `tabCompVerts c`. -/
@[expose] def compCornersTable (adj : List (List Bool)) (c : TabComp) : List ℕ :=
  let vs := tabCompVerts c
  (List.range adj.length).filter fun u =>
    vs.contains u && (List.range adj.length).any fun w => !(vs.contains w) && cAdj adj u w

/-- Table-level cut degree of chain component `c`. -/
@[expose] def compDegTable (adj : List (List Bool)) (c : TabComp) : ℕ :=
  let vs := tabCompVerts c
  ((List.range adj.length).flatMap fun u =>
    (List.range adj.length).filter fun w =>
      vs.contains u && !(vs.contains w) && cAdj adj u w).length

/-- High-degree (`cut degree ≥ 3`) chain components of `adj`. -/
@[expose] def highDegCompsTable (adj : List (List Bool)) : List TabComp :=
  (findChainDecompositionTable adj).1.filter fun c => decide (3 ≤ compDegTable adj c)

/-- All corners of high-degree chain components of `adj`. -/
@[expose] def highDegCornersTable (adj : List (List Bool)) : List ℕ :=
  (List.range adj.length).filter fun u =>
    (highDegCompsTable adj).any fun c => (compCornersTable adj c).contains u

/-- Decidable table-level cut-edge test matching `isCutEdgeBool`. -/
@[expose] def isCutEdgeTable (adj : List (List Bool)) (u v : ℕ) : Bool :=
  (findChainDecompositionTable adj).1.any fun c =>
    let vs := tabCompVerts c
    cAdj adj u v &&
      ((vs.contains u && !(vs.contains v)) || (vs.contains v && !(vs.contains u)))

/-- Index of the unique high-degree component having `u` as a corner, if any. -/
@[expose] def highDegCompIdxTable (adj : List (List Bool)) (u : ℕ) : Option ℕ :=
  let comps := highDegCompsTable adj
  (List.range comps.length).find? fun j =>
    (compCornersTable adj (comps.getD j (false, [], []))).contains u

/-- Single-step reducer for `buildAuxMultigraphTable`. -/
@[expose] def auxMultiStepTable (adj : List (List Bool))
    (acc : List ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) (p : (ℕ × ℕ) × ℕ) :
    List ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let u := p.1.1; let v := p.1.2; let idx := p.2
  let k := (highDegCompsTable adj).length
  let cu := if acc.1.contains u then none else highDegCompIdxTable adj u
  let cv := if acc.1.contains v then none else highDegCompIdxTable adj v
  cu.elim
    (cv.elim acc fun b => (v :: acc.1, acc.2 ++ [((k + idx, b), (u, v))]))
    (fun a =>
      cv.elim
        (u :: acc.1, acc.2 ++ [((a, k + idx), (u, v))])
        (fun b => (u :: v :: acc.1, acc.2 ++ [((a, b), (u, v))])))

/-- Table-level auxiliary multigraph construction matching `buildAuxMultigraph`. -/
@[expose] def buildAuxMultigraphTable (adj : List (List Bool)) (pairs : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pairs.zipIdx.foldl (auxMultiStepTable adj) ([], [])).2

/-- Single-step reducer for `extractRealEntriesTable`. -/
@[expose] def extractRealStepTable (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))
    (entry : (ℕ × ℕ) × (ℕ × ℕ)) : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let p := (min entry.1.1 entry.1.2, max entry.1.1 entry.1.2)
  if acc.1.contains p then (acc.1.erase p, acc.2.1 ++ [entry.2], acc.2.2)
  else (acc.1, acc.2.1, acc.2.2 ++ [entry.2])

/-- Table-level real-edge extraction matching `extractRealEntries`. -/
@[expose] def extractRealEntriesTable (n₀ : ℕ) (P : List (ℕ × ℕ))
    (H_lab : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let rem0 := (P.filter fun e => decide (e.1 < n₀) && decide (e.2 < n₀)).map fun e =>
    (min e.1 e.2, max e.1 e.2)
  let res := H_lab.foldl extractRealStepTable (rem0, [], [])
  (res.2.1, res.2.2)

/-- Table-level half-cost partial cover `F₁` matching `computePartialCover`. -/
@[expose] def computePartialCoverTable (adj links : List (List Bool)) (cost : List (List ℕ)) :
    Option (List (ℕ × ℕ)) :=
  let n := adj.length
  let linkAdj := (List.range n).map fun u =>
    (List.range n).map fun v => tabLink adj links u v
  let corners := highDegCornersTable adj
  let req := (List.range n).map fun u => corners.contains u
  let intCost := (List.range n).map fun u =>
    (List.range n).map fun v => (symNatCostAt cost u v : ℤ)
  (solveNEdgeCoverTable linkAdj req intCost).map fun pairs =>
    let H_lab := buildAuxMultigraphTable adj pairs
    let k := (highDegCompsTable adj).length
    let n₀ := k + pairs.length
    let H := H_lab.map Prod.fst
    let padded := safePadTo4Regular n₀ H
    let dec := decompose4RegularList padded.1 padded.2
    let ext := extractRealEntriesTable n₀ dec.1 H_lab
    let F₁ := canonicalizeEdges n ext.1
    let F₂ := canonicalizeEdges n ext.2
    let c₁ := (F₁.map fun e => symNatCostAt cost e.1 e.2).sum
    let c₂ := (F₂.map fun e => symNatCostAt cost e.1 e.2).sum
    if !(c₂ < c₁) then F₁ else F₂

/-- Table-level test for whether corner `u` is detached by `F₁` (`isDetachedCorner`). -/
@[expose] def isDetachedCornerTable (adj : List (List Bool)) (F₁ : List (ℕ × ℕ)) (u : ℕ) : Bool :=
  (highDegCornersTable adj).contains u &&
    F₁.any fun e => (e.1 == u || e.2 == u) && !(isCutEdgeTable adj e.1 e.2)

/-- Undirected edge membership test in a table edge list. -/
@[expose] def edgeInListTable (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Table-level reduced adjacency matching `reducedAdj`. -/
@[expose] def reducedAdjTableEntry (adj : List (List Bool)) (F₁ : List (ℕ × ℕ))
    (x y : ℕ) : Bool :=
  let n := adj.length
  let a := if x < n then x else x - n
  let b := if y < n then y else y - n
  cAdj adj a b &&
    if !(isCutEdgeTable adj a b) then
      decide (x < n) && decide (y < n)
    else
      !(edgeInListTable F₁ a b) &&
        ((decide (x < n) && decide (y < n) &&
            !(isDetachedCornerTable adj F₁ a) && !(isDetachedCornerTable adj F₁ b)) ||
         (decide (n ≤ x) && decide (y < n) &&
            isDetachedCornerTable adj F₁ a && !(isDetachedCornerTable adj F₁ b)) ||
         (decide (x < n) && decide (n ≤ y) &&
            !(isDetachedCornerTable adj F₁ a) && isDetachedCornerTable adj F₁ b))

/-- Table-level reduced `4`-Obstruction Covering instance `(G'', 4, L'', c'')` matching
`reducedInstance`. -/
@[expose] def reducedInstanceTable (adj links : List (List Bool)) (cost : List (List ℕ))
    (F₁ : List (ℕ × ℕ)) : List (List Bool) × List (List Bool) × List (List ℕ) :=
  let n := adj.length
  let adj'' := (List.range (2 * n)).map fun x =>
    (List.range (2 * n)).map fun y => reducedAdjTableEntry adj F₁ x y
  let links'' := (List.range (2 * n)).map fun x =>
    (List.range (2 * n)).map fun y =>
      let a := if x < n then x else x - n
      let b := if y < n then y else y - n
      reducedAdjTableEntry adj F₁ x y && tabLink adj links a b
  let cost'' := (List.range (2 * n)).map fun x =>
    (List.range (2 * n)).map fun y =>
      let a := if x < n then x else x - n
      let b := if y < n then y else y - n
      if edgeInListTable F₁ a b then 0 else symNatCostAt cost a b
  (adj'', links'', cost'')

/-- Table-level solution lifting matching `liftReducedCover`. -/
@[expose] def liftReducedCoverTable (n : ℕ) (F₁ F : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  canonicalizeEdges n ((F.map fun e =>
    (if e.1 < n then e.1 else e.1 - n, if e.2 < n then e.2 else e.2 - n)) ++ F₁)

/-! ### Polynomial-Time Certificates -/

/-- `compCornersTable` is computable in polynomial time. -/
theorem computableInPolyTime_compCornersTable :
    ComputableInPolyTime (fun p : List (List Bool) × TabComp => compCornersTable p.1 p.2)
      (encPair encAdjTable encTabComp) (encList encUnary) := by
  let encIn := encPair encAdjTable encTabComp
  let encU := encPair encIn encUnary
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encTabComp
  have hc : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encTabComp :=
    snd encAdjTable encTabComp
  have hvs : ComputableInPolyTime (fun p : List (List Bool) × TabComp => tabCompVerts p.2)
      encIn (encList encUnary) :=
    listAppend'
      ((fst (encList encUnary) (encList encUnary)).comp
        ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
      ((snd (encList encUnary) (encList encUnary)).comp
        ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
  have hn := (length_list (encList encBool)).comp hadj
  unfold compCornersTable
  refine filterWithInput (unary_range' hn) ?_
  have hadj1 := hadj.comp (fst encIn encUnary)
  have hvs1 := hvs.comp (fst encIn encUnary)
  have hn1 := hn.comp (fst encIn encUnary)
  have hu1 := snd encIn encUnary
  have hany : ComputableInPolyTime (fun q : (List (List Bool) × TabComp) × ℕ =>
      (List.range q.1.1.length).any fun w => !(tabCompVerts q.1.2).contains w && cAdj q.1.1 q.2 w)
      encU encBool :=
    anyWithInput (unary_range' hn1)
      (bool_and.comp
        ((bool_not.comp (computableInPolyTime_listContains
          (hvs1.comp (fst encU encUnary)) (snd encU encUnary))).prod
          (computableInPolyTime_cAdj (hadj1.comp (fst encU encUnary))
            (hu1.comp (fst encU encUnary)) (snd encU encUnary))))
  exact bool_and.comp ((computableInPolyTime_listContains hvs1 hu1).prod hany)

/-- `compDegTable` is computable in polynomial time. -/
theorem computableInPolyTime_compDegTable :
    ComputableInPolyTime (fun p : List (List Bool) × TabComp => compDegTable p.1 p.2)
      (encPair encAdjTable encTabComp) encUnary := by
  let encIn := encPair encAdjTable encTabComp
  let encU := encPair encIn encUnary
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encTabComp
  have hc : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encTabComp :=
    snd encAdjTable encTabComp
  have hvs : ComputableInPolyTime (fun p : List (List Bool) × TabComp => tabCompVerts p.2)
      encIn (encList encUnary) :=
    listAppend'
      ((fst (encList encUnary) (encList encUnary)).comp
        ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
      ((snd (encList encUnary) (encList encUnary)).comp
        ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc))
  have hn := (length_list (encList encBool)).comp hadj
  unfold compDegTable
  refine (length_list encUnary).comp (flatMapWithInput (unary_range' hn) ?_)
  have hadj1 := hadj.comp (fst encIn encUnary)
  have hvs1 := hvs.comp (fst encIn encUnary)
  have hn1 := hn.comp (fst encIn encUnary)
  have hu1 := snd encIn encUnary
  refine filterWithInput (unary_range' hn1) ?_
  have hadj2 := hadj1.comp (fst encU encUnary)
  have hvs2 := hvs1.comp (fst encU encUnary)
  have hu2 := hu1.comp (fst encU encUnary)
  have hw2 := snd encU encUnary
  exact bool_and.comp
    ((bool_and.comp ((computableInPolyTime_listContains hvs2 hu2).prod
      (bool_not.comp (computableInPolyTime_listContains hvs2 hw2)))).prod
      (computableInPolyTime_cAdj hadj2 hu2 hw2))

/-- `highDegCompsTable` is computable in polynomial time. -/
theorem computableInPolyTime_highDegCompsTable :
    ComputableInPolyTime highDegCompsTable encAdjTable (encList encTabComp) := by
  unfold highDegCompsTable
  refine filterWithInput
    ((fst (encList encTabComp) (encList encUnary)).comp
      computableInPolyTime_findChainDecompositionTable) ?_
  exact unary_le' (const 3) computableInPolyTime_compDegTable

/-- `highDegCornersTable` is computable in polynomial time. -/
theorem computableInPolyTime_highDegCornersTable :
    ComputableInPolyTime highDegCornersTable encAdjTable (encList encUnary) := by
  let encU := encPair encAdjTable encUnary
  unfold highDegCornersTable
  refine filterWithInput (unary_range' (length_list (encList encBool))) ?_
  have hadj1 := fst encAdjTable encUnary
  have hu1 := snd encAdjTable encUnary
  refine anyWithInput (computableInPolyTime_highDegCompsTable.comp hadj1) ?_
  exact computableInPolyTime_listContains
    (computableInPolyTime_compCornersTable.comp
      ((hadj1.comp (fst encU encTabComp)).prod (snd encU encTabComp)))
    (hu1.comp (fst encU encTabComp))

/-- `isCutEdgeTable` is computable in polynomial time. -/
theorem computableInPolyTime_isCutEdgeTable :
    ComputableInPolyTime (fun p : List (List Bool) × (ℕ × ℕ) => isCutEdgeTable p.1 p.2.1 p.2.2)
      (encPair encAdjTable encEdge) encBool := by
  let encIn := encPair encAdjTable encEdge
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encIn encAdjTable :=
    fst encAdjTable encEdge
  have huv : ComputableInPolyTime (fun p : _ × _ => p.2) encIn encEdge := snd encAdjTable encEdge
  have hu := (fst encUnary encUnary).comp huv
  have hv := (snd encUnary encUnary).comp huv
  unfold isCutEdgeTable
  refine anyWithInput
    (((fst (encList encTabComp) (encList encUnary)).comp
      computableInPolyTime_findChainDecompositionTable).comp hadj) ?_
  have hadj1 := hadj.comp (fst encIn encTabComp)
  have hu1 := hu.comp (fst encIn encTabComp)
  have hv1 := hv.comp (fst encIn encTabComp)
  have hc1 := snd encIn encTabComp
  have hvs := listAppend'
    ((fst (encList encUnary) (encList encUnary)).comp
      ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc1))
    ((snd (encList encUnary) (encList encUnary)).comp
      ((snd encBool (encPair (encList encUnary) (encList encUnary))).comp hc1))
  have hcu := computableInPolyTime_listContains hvs hu1
  have hcv := computableInPolyTime_listContains hvs hv1
  exact bool_and.comp
    ((computableInPolyTime_cAdj hadj1 hu1 hv1).prod
      (bool_or.comp
        ((bool_and.comp (hcu.prod (bool_not.comp hcv))).prod
         (bool_and.comp (hcv.prod (bool_not.comp hcu))))))

private lemma computableInPolyTime_highDegCompIdxTable :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ => highDegCompIdxTable p.1 p.2)
      (encPair encAdjTable encUnary) (encOption encUnary) := by
  let encIn := encPair encAdjTable encUnary
  have hadj : ComputableInPolyTime (fun p : _ × ℕ => p.1) encIn encAdjTable :=
    fst encAdjTable encUnary
  have hu : ComputableInPolyTime (fun p : _ × ℕ => p.2) encIn encUnary := snd encAdjTable encUnary
  have hcomps := computableInPolyTime_highDegCompsTable.comp hadj
  unfold highDegCompIdxTable
  refine findWithInput (unary_range' ((length_list encTabComp).comp hcomps)) ?_
  have hadj1 := hadj.comp (fst encIn encUnary)
  have hu1 := hu.comp (fst encIn encUnary)
  have hcomps1 := hcomps.comp (fst encIn encUnary)
  have hj1 := snd encIn encUnary
  exact computableInPolyTime_listContains
    (computableInPolyTime_compCornersTable.comp
      (hadj1.prod (listGetDWithInput hcomps1 hj1 (false, [], []))))
    hu1

private lemma computableInPolyTime_buildAuxMultigraphTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (ℕ × ℕ) => buildAuxMultigraphTable p.1 p.2)
      (encPair encAdjTable encEdgeList) (encList (encPair encEdge encEdge)) := by
  let encEE := encPair encEdge encEdge
  let encAcc := encPair (encList encUnary) (encList encEE)
  let encIn := encPair encAdjTable encEdgeList
  let encElem := encPair encEdge encUnary
  let encQ := encPair (encPair encAdjTable encAcc) encElem
  have hstep : ComputableInPolyTime
      (fun q : (List (List Bool) × (List ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)))) × ((ℕ × ℕ) × ℕ) =>
        auxMultiStepTable q.1.1 q.1.2 q.2) encQ encAcc := by
    have hadj : ComputableInPolyTime (fun q : _ × _ => q.1.1) encQ encAdjTable :=
      (fst encAdjTable encAcc).comp (fst (encPair encAdjTable encAcc) encElem)
    have hacc : ComputableInPolyTime (fun q : _ × _ => q.1.2) encQ encAcc :=
      (snd encAdjTable encAcc).comp (fst (encPair encAdjTable encAcc) encElem)
    have hsat := (fst (encList encUnary) (encList encEE)).comp hacc
    have hout := (snd (encList encUnary) (encList encEE)).comp hacc
    have helem : ComputableInPolyTime (fun q : _ × _ => q.2) encQ encElem :=
      snd (encPair encAdjTable encAcc) encElem
    have he := (fst encEdge encUnary).comp helem
    have hu := (fst encUnary encUnary).comp he
    have hv := (snd encUnary encUnary).comp he
    have hidx := (snd encEdge encUnary).comp helem
    have hk := (length_list encTabComp).comp (computableInPolyTime_highDegCompsTable.comp hadj)
    have hki := unary_add' hk hidx
    have hcu := ComputableInPolyTime.ite (computableInPolyTime_listContains hsat hu)
      (const (encOut := encOption encUnary) none)
      (computableInPolyTime_highDegCompIdxTable.comp (hadj.prod hu))
    have hcv := ComputableInPolyTime.ite (computableInPolyTime_listContains hsat hv)
      (const (encOut := encOption encUnary) none)
      (computableInPolyTime_highDegCompIdxTable.comp (hadj.prod hv))
    let encQ1 := encPair encQ encUnary
    have hnoneU := optionElimPairR hcv hacc
      (((cons encUnary).comp
          ((hv.comp (fst encQ encUnary)).prod (hsat.comp (fst encQ encUnary)))).prod
        (listAppend' (hout.comp (fst encQ encUnary))
          ((cons encEE).comp
            ((((hki.comp (fst encQ encUnary)).prod (snd encQ encUnary)).prod
              ((hu.comp (fst encQ encUnary)).prod (hv.comp (fst encQ encUnary)))).prod
              (const (encOut := encList encEE) [])))))
    have hp1 := fst encQ encUnary
    have ha1 := snd encQ encUnary
    have hnoneV := ((cons encUnary).comp ((hu.comp hp1).prod (hsat.comp hp1))).prod
      (listAppend' (hout.comp hp1)
        ((cons encEE).comp
          (((ha1.prod (hki.comp hp1)).prod ((hu.comp hp1).prod (hv.comp hp1))).prod
            (const (encOut := encList encEE) []))))
    have hp2 := hp1.comp (fst encQ1 encUnary)
    have ha2 := ha1.comp (fst encQ1 encUnary)
    have hb2 := snd encQ1 encUnary
    have hsomeV := ((cons encUnary).comp ((hu.comp hp2).prod
        ((cons encUnary).comp ((hv.comp hp2).prod (hsat.comp hp2))))).prod
      (listAppend' (hout.comp hp2)
        ((cons encEE).comp
          (((ha2.prod hb2).prod ((hu.comp hp2).prod (hv.comp hp2))).prod
            (const (encOut := encList encEE) []))))
    have hsomeU := optionElimPairR (hcv.comp hp1) hnoneV hsomeV
    exact polyEqR (optionElimPairR hcu hnoneU hsomeU) fun q => by
      simp only [auxMultiStepTable, Function.comp_apply]
  have hfold := foldlWith_of_bounded_growth
    (encIn := encIn) (encP := encAdjTable) (encA := encElem)
    (encB := encAcc) (encL := encList encElem)
    (par := fun p => p.1) (list := fun p => p.2.zipIdx) (init := fun _ => ([], []))
    (step := auxMultiStepTable)
    (fst encAdjTable encEdgeList) ((zipIdx encEdge).comp (snd encAdjTable encEdgeList))
    (const (encOut := encAcc) ([], [])) hstep
    (growth := fun p => 100 * (encIn p).length + 100)
    (by
      refine PolyBounded.of_forall_le 100 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun p acc el hel => by
      have hmem_zip : el.1 ∈ p.2 ∧ el.2 < p.2.length := by
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hel
        rw [List.getElem_zipIdx] at heq
        simp only [List.length_zipIdx] at hi
        rw [← heq]; exact ⟨List.getElem_mem _, by omega⟩
      have he_le : el.1.1 ≤ (encIn p).length ∧ el.1.2 ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encEdge) (encL := encEdgeList)
          p.2 el.1 hmem_zip.1
        have h2 : (encEdgeList p.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        simp only [encEdge_apply, length_encPair, encUnary_apply,
          List.length_replicate] at h1; omega
      have hidx_le : el.2 ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_le (encA := encEdge) (encL := encEdgeList) p.2
        have h2 : (encEdgeList p.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      have hk_le : (highDegCompsTable p.1).length ≤ (encIn p).length := by
        have h1 : (highDegCompsTable p.1).length ≤ (findChainDecompositionTable p.1).1.length :=
          List.length_filter_le _ _
        have h2 : (findChainDecompositionTable p.1).1.length ≤ p.1.length := by
          have hstep_len : ∀ (vs : List ℕ) (a : List ℕ × List TabComp × List ℕ),
              (vs.foldl (chainDecompStepTable p.1) a).2.1.length ≤ a.2.1.length + vs.length := by
            intro vs; induction vs with
            | nil => intro a; simp
            | cons v r ih =>
              intro a; simp only [List.foldl_cons, List.length_cons]
              have h1' := ih (chainDecompStepTable p.1 a v)
              have h2' : (chainDecompStepTable p.1 a v).2.1.length ≤ a.2.1.length + 1 := by
                simp only [chainDecompStepTable_eq]; split_ifs
                · omega
                · cases findSquareContainingTable p.1 v <;> simp
              omega
          simpa [findChainDecompositionTable_eq_foldl] using hstep_len (List.range p.1.length) ([],
            [], [])
        have h3 := SizedListEncoding.length_le (encA := encList encBool) (encL := encAdjTable) p.1
        have h4 : (encAdjTable p.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      have hidx_lt : ∀ w x, highDegCompIdxTable p.1 w = some x →
        x < (highDegCompsTable p.1).length := by
        intro w x hx; unfold highDegCompIdxTable at hx
        exact List.mem_range.mp (List.mem_of_find?_eq_some hx)
      unfold auxMultiStepTable; dsimp only
      cases hcu : (if acc.1.contains el.1.1 then none else highDegCompIdxTable p.1 el.1.1) with
      | none =>
        cases hcv : (if acc.1.contains el.1.2 then none else highDegCompIdxTable p.1 el.1.2) with
        | none => simp only [Option.elim_none]; omega
        | some b =>
          have hb : b < (highDegCompsTable p.1).length := by
            split_ifs at hcv
            exact hidx_lt _ _ hcv
          simp only [Option.elim_none, Option.elim_some, encAcc, encEE, encEdge_apply,
            length_encPair,
            length_encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
            length_frame, encUnary_apply, List.length_replicate]
          omega
      | some a =>
        have ha : a < (highDegCompsTable p.1).length := by
          split_ifs at hcu
          exact hidx_lt _ _ hcu
        cases hcv : (if acc.1.contains el.1.2 then none else highDegCompIdxTable p.1 el.1.2) with
        | none =>
          simp only [Option.elim_none, Option.elim_some, encAcc, encEE, encEdge_apply,
            length_encPair,
            length_encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
            length_frame, encUnary_apply, List.length_replicate]
          omega
        | some b =>
          have hb : b < (highDegCompsTable p.1).length := by
            split_ifs at hcv
            exact hidx_lt _ _ hcv
          simp only [Option.elim_some, encAcc, encEE, encEdge_apply, length_encPair,
            length_encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
            length_frame, encUnary_apply, List.length_replicate]
          omega)
  exact (snd (encList encUnary) (encList encEE)).comp hfold

private lemma computableInPolyTime_safePadTo4Regular :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => safePadTo4Regular p.1 p.2)
      (encPair encUnary encEdgeList) (encPair encUnary encEdgeList) := by
  let encIn := encPair encUnary encEdgeList
  have hn0 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encIn encUnary :=
    fst encUnary encEdgeList
  have hH : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encIn encEdgeList :=
    snd encUnary encEdgeList
  have hstubs : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) =>
      (List.range p.1).flatMap fun v => List.replicate (4 - degree p.2 v) v)
      encIn (encList encUnary) := by
    refine flatMapWithInput (unary_range' hn0) ?_
    have hH1 := hH.comp (fst encIn encUnary)
    have hv1 := snd encIn encUnary
    have hdef := unary_sub' (const 4) (computableInPolyTime_degree.comp (hH1.prod hv1))
    have hnil : ComputableInPolyTime (fun _ : (ℕ × List (ℕ × ℕ)) × ℕ => ([] : List ℕ))
        (encPair encIn encUnary) (encList encUnary) := const []
    have h1 := (cons encUnary).comp (hv1.prod hnil)
    have h2 := (cons encUnary).comp (hv1.prod h1)
    have h3 := (cons encUnary).comp (hv1.prod h2)
    have h4 := (cons encUnary).comp (hv1.prod h3)
    have hite := ComputableInPolyTime.ite (unary_beq hdef (const 0)) hnil
      (ComputableInPolyTime.ite (unary_beq hdef (const 1)) h1
        (ComputableInPolyTime.ite (unary_beq hdef (const 2)) h2
          (ComputableInPolyTime.ite (unary_beq hdef (const 3)) h3 h4)))
    refine Eq.subst (motive :=
      fun fn => ComputableInPolyTime fn (encPair encIn encUnary) (encList encUnary))
      ?_ hite
    funext ⟨⟨n₀, H⟩, v⟩
    simp only [Function.comp_apply]
    have hle : 4 - degree H v ≤ 4 := Nat.sub_le 4 _
    generalize h : 4 - degree H v = d at hle ⊢
    interval_cases d <;> rfl
  have hm := (length_list encUnary).comp hstubs
  have hbridges : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) =>
      (List.range ((List.range p.1).flatMap fun v => List.replicate (4 -
        degree p.2 v) v).length).filterMap
        fun s => ((List.range p.1).flatMap fun v => List.replicate (4 - degree p.2 v) v)[s]?.map
          fun v => (v, p.1 + s)) encIn encEdgeList := by
    have hmap : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) =>
        (List.range ((List.range p.1).flatMap fun v => List.replicate (4 -
          degree p.2 v) v).length).map
          fun s =>
            (((List.range p.1).flatMap fun v => List.replicate (4 - degree p.2 v) v).getD s 0,
              p.1 + s)) encIn encEdgeList :=
      mapWithInput (unary_range' hm)
        ((listGetDWithInput (hstubs.comp (fst encIn encUnary)) (snd encIn encUnary) 0).prod
          (unary_add' (hn0.comp (fst encIn encUnary)) (snd encIn encUnary)))
    refine Eq.subst (motive := fun fn => ComputableInPolyTime fn encIn encEdgeList) ?_ hmap
    funext ⟨n₀, H⟩
    set stubs := (List.range n₀).flatMap fun v => List.replicate (4 - degree H v) v
    have haux : ∀ (l : List ℕ), (∀ s ∈ l, s < stubs.length) →
        l.map (fun s => (stubs.getD s 0, n₀ + s)) =
        l.filterMap (fun s => stubs[s]?.map fun v => (v, n₀ + s)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons s r ih =>
        intro hl; have hs := hl s List.mem_cons_self
        rw [List.map_cons, List.filterMap_cons,
          ih (fun x hx => hl x (List.mem_cons_of_mem s hx)),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
        rfl
    exact haux (List.range stubs.length) (fun s hs => List.mem_range.mp hs)
  have hdumStubs : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) =>
      (List.range ((List.range p.1).flatMap fun v => List.replicate (4 -
        degree p.2 v) v).length).flatMap
        fun s => List.replicate 3 s) encIn (encList encUnary) := by
    refine flatMapWithInput (unary_range' hm) ?_
    have hs := snd encIn encUnary
    exact (cons encUnary).comp (hs.prod
      ((cons encUnary).comp (hs.prod
        ((cons encUnary).comp (hs.prod (const (encOut := encList encUnary) []))))))
  have hdumEdges := mapPairR (computableInPolyTime_pairUp.comp hdumStubs)
    ((unary_add' (hn0.comp (fst encIn encEdge))
      ((fst encUnary encUnary).comp (snd encIn encEdge))).prod
      (unary_add' (hn0.comp (fst encIn encEdge))
        ((snd encUnary encUnary).comp (snd encIn encEdge))))
  exact polyEqR
    ((unary_add' hn0 hm).prod (listAppend' (listAppend' hH hbridges) hdumEdges))
    fun _ => by simp only [safePadTo4Regular_eq, Function.comp_apply]

private lemma computableInPolyTime_extractRealEntriesTable :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        extractRealEntriesTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encEdgeList) (encList (encPair encEdge encEdge)))
      (encPair encEdgeList encEdgeList) := by
  let encEE := encPair encEdge encEdge
  let encIn := encPair (encPair encUnary encEdgeList) (encList encEE)
  let encAcc := encPair encEdgeList (encPair encEdgeList encEdgeList)
  let encQ := encPair encAcc encEE
  have hn0 : ComputableInPolyTime (fun p : _ × _ => p.1.1) encIn encUnary :=
    (fst encUnary encEdgeList).comp (fst (encPair encUnary encEdgeList) (encList encEE))
  have hP : ComputableInPolyTime (fun p : _ × _ => p.1.2) encIn encEdgeList :=
    (snd encUnary encEdgeList).comp (fst (encPair encUnary encEdgeList) (encList encEE))
  have hH : ComputableInPolyTime (fun p : _ × _ => p.2) encIn (encList encEE) :=
    snd (encPair encUnary encEdgeList) (encList encEE)
  have hrem0 : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (p.1.2.filter fun e => decide (e.1 < p.1.1) && decide (e.2 < p.1.1)).map fun e =>
          (min e.1 e.2, max e.1 e.2)) encIn encEdgeList := by
    have hfil := filterPairR hP
      (bool_and.comp
        ((unary_lt' ((fst encUnary encUnary).comp (snd encIn encEdge))
          (hn0.comp (fst encIn encEdge))).prod
         (unary_lt' ((snd encUnary encUnary).comp (snd encIn encEdge))
          (hn0.comp (fst encIn encEdge)))))
    have hmap := mapPairR hfil
      ((computableInPolyTime_unary_min'
          ((fst encUnary encUnary).comp (snd encIn encEdge))
          ((snd encUnary encUnary).comp (snd encIn encEdge))).prod
        (computableInPolyTime_unary_max'
          ((fst encUnary encUnary).comp (snd encIn encEdge))
          ((snd encUnary encUnary).comp (snd encIn encEdge))))
    exact polyEqR hmap fun _ => by simp only [Function.comp_apply]
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) =>
        ((p.1.2.filter fun e => decide (e.1 < p.1.1) && decide (e.2 < p.1.1)).map fun e =>
          (min e.1 e.2, max e.1 e.2), ([] : List (ℕ × ℕ)), ([] : List (ℕ × ℕ)))) encIn encAcc :=
    polyEqR
      (hrem0.prod ((const (encOut := encEdgeList) []).prod (const (encOut := encEdgeList) [])))
      fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        extractRealStepTable q.1 q.2) encQ encAcc := by
    have hacc := fst encAcc encEE
    have hrem := (fst encEdgeList (encPair encEdgeList encEdgeList)).comp hacc
    have hL12 := (snd encEdgeList (encPair encEdgeList encEdgeList)).comp hacc
    have hL1 := (fst encEdgeList encEdgeList).comp hL12
    have hL2 := (snd encEdgeList encEdgeList).comp hL12
    have hent := snd encAcc encEE
    have he1 := (fst encEdge encEdge).comp hent
    have he2 := (snd encEdge encEdge).comp hent
    have hp := (computableInPolyTime_unary_min' ((fst encUnary encUnary).comp he1)
        ((snd encUnary encUnary).comp he1)).prod
      (computableInPolyTime_unary_max' ((fst encUnary encUnary).comp he1)
        ((snd encUnary encUnary).comp he1))
    have hsing := (cons encEdge).comp (he2.prod (const (encOut := encEdgeList) []))
    exact polyEqR (ComputableInPolyTime.ite (computableInPolyTime_listContains hrem hp)
      ((computableInPolyTime_listErase hrem hp).prod ((listAppend' hL1 hsing).prod hL2))
      (hrem.prod (hL1.prod (listAppend' hL2 hsing)))) fun _ => by
      simp only [extractRealStepTable, Function.comp_apply]
  have hstep' : ComputableInPolyTime
      (fun q : (Bool × (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        extractRealStepTable q.1.2 q.2)
      (encPair (encPair encBool encAcc) encEE) encAcc :=
    polyEqR (hstep.comp (((snd encBool encAcc).comp (fst (encPair encBool encAcc) encEE)).prod
      (snd (encPair encBool encAcc) encEE))) fun _ => rfl
  have hfold := foldlWith_of_bounded_growth
    (encIn := encIn) (encP := encBool) (encA := encEE) (encB := encAcc) (encL := encList encEE)
    (par := fun _ => false) (list := fun p => p.2)
    (step := fun _ acc ent => extractRealStepTable acc ent)
    (const false) hH hinit hstep'
    (growth := fun p => 10 * (encIn p).length + 10)
    (by
      refine PolyBounded.of_forall_le 10 1 fun p => ?_
      have : ((encIn p).length + 1) ^ 1 = (encIn p).length + 1 := pow_one _
      omega)
    (fun p acc ent hent => by
      have he2_le : (encEdge ent.2).length ≤ (encIn p).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encEE) (encL := encList encEE)
          p.2 ent hent
        have h2 : (encEdge ent.2).length ≤ (encEE ent).length := by
          simp only [encEE, length_encPair]; omega
        have h3 : (encList encEE p.2).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      unfold extractRealStepTable; dsimp only
      simp only [encEdge_apply, length_encPair] at he2_le
      split_ifs
      · have her := length_encList_sublist encEdge
          (List.erase_sublist (l := acc.1) (a := (min ent.1.1 ent.1.2, max ent.1.1 ent.1.2)))
        simp only [encAcc, encEdgeList_apply, encEdge_apply, length_encPair, length_encList_append,
          encList_cons, encList_nil, List.append_nil, length_frame]
        omega
      · simp only [encAcc, encEdgeList_apply, encEdge_apply, length_encPair, length_encList_append,
          encList_cons, encList_nil, List.append_nil, length_frame]
        omega)
  exact polyEqR ((snd encEdgeList (encPair encEdgeList encEdgeList)).comp hfold) fun _ => by
    simp only [extractRealEntriesTable, Function.comp_apply]

/-- `computePartialCoverTable` is computable in polynomial time. -/
theorem computableInPolyTime_computePartialCoverTable :
    ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        computePartialCoverTable p.1 p.2.1 p.2.2)
      encObs4Table (encOption encEdgeList) := by
  have hadj : ComputableInPolyTime (fun p : _ × _ => p.1) encObs4Table encAdjTable :=
    fst encAdjTable (encPair encAdjTable encNatTable)
  have hlinks : ComputableInPolyTime (fun p : _ × _ => p.2.1) encObs4Table encAdjTable :=
    (fst encAdjTable encNatTable).comp (snd encAdjTable (encPair encAdjTable encNatTable))
  have hcost : ComputableInPolyTime (fun p : _ × _ => p.2.2) encObs4Table encNatTable :=
    (snd encAdjTable encNatTable).comp (snd encAdjTable (encPair encAdjTable encNatTable))
  have hn := (length_list (encList encBool)).comp hadj
  have hlinkAdj : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        (List.range p.1.length).map fun u =>
          (List.range p.1.length).map fun v => tabLink p.1 p.2.1 u v)
      encObs4Table encAdjTable := by
    let encU := encPair encObs4Table encUnary
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst encObs4Table encUnary))) ?_
    exact computableInPolyTime_tabLink
      (hadj.comp ((fst encObs4Table encUnary).comp (fst encU encUnary)))
      (hlinks.comp ((fst encObs4Table encUnary).comp (fst encU encUnary)))
      ((snd encObs4Table encUnary).comp (fst encU encUnary))
      (snd encU encUnary)
  have hreq : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        (List.range p.1.length).map fun u => (highDegCornersTable p.1).contains u)
      encObs4Table (encList encBool) :=
    mapWithInput (unary_range' hn)
      (computableInPolyTime_listContains
        (computableInPolyTime_highDegCornersTable.comp (hadj.comp (fst encObs4Table encUnary)))
        (snd encObs4Table encUnary))
  have hintCost : ComputableInPolyTime
      (fun p : List (List Bool) × List (List Bool) × List (List ℕ) =>
        (List.range p.1.length).map fun u =>
          (List.range p.1.length).map fun v => (symNatCostAt p.2.2 u v : ℤ))
      encObs4Table encIntTable := by
    let encU := encPair encObs4Table encUnary
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst encObs4Table encUnary))) ?_
    exact intBin_natCast.comp
      (computableInPolyTime_symNatCostAt
        (hcost.comp ((fst encObs4Table encUnary).comp (fst encU encUnary)))
        ((snd encObs4Table encUnary).comp (fst encU encUnary))
        (snd encU encUnary))
  have hsol := computableInPolyTime_solveNEdgeCoverTable.comp
    (hlinkAdj.prod (hreq.prod hintCost))
  let encP := encPair encObs4Table encEdgeList
  refine computableInPolyTime_optionMapWithInput hsol ?_
  have hadjP := hadj.comp (fst encObs4Table encEdgeList)
  have hcostP := hcost.comp (fst encObs4Table encEdgeList)
  have hnP := hn.comp (fst encObs4Table encEdgeList)
  have hpairs := snd encObs4Table encEdgeList
  have hHlab := computableInPolyTime_buildAuxMultigraphTable.comp (hadjP.prod hpairs)
  have hkP := (length_list encTabComp).comp (computableInPolyTime_highDegCompsTable.comp hadjP)
  have hn0P := unary_add' hkP ((length_list encEdge).comp hpairs)
  have hHP := mapPairR hHlab ((fst encEdge encEdge).comp (snd encP (encPair encEdge encEdge)))
  have hpad := computableInPolyTime_safePadTo4Regular.comp (hn0P.prod hHP)
  have hdec := computableInPolyTime_decompose4RegularList.comp hpad
  have hext := computableInPolyTime_extractRealEntriesTable.comp
    ((hn0P.prod ((fst encEdgeList encEdgeList).comp hdec)).prod hHlab)
  have hF1 := computableInPolyTime_canonicalizeEdges.comp
    (hnP.prod ((fst encEdgeList encEdgeList).comp hext))
  have hF2 := computableInPolyTime_canonicalizeEdges.comp
    (hnP.prod ((snd encEdgeList encEdgeList).comp hext))
  have hc1 := binary_sum.comp (mapPairR hF1
    (computableInPolyTime_symNatCostAt (hcostP.comp (fst encP encEdge))
      ((fst encUnary encUnary).comp (snd encP encEdge))
      ((snd encUnary encUnary).comp (snd encP encEdge))))
  have hc2 := binary_sum.comp (mapPairR hF2
    (computableInPolyTime_symNatCostAt (hcostP.comp (fst encP encEdge))
      ((fst encUnary encUnary).comp (snd encP encEdge))
      ((snd encUnary encUnary).comp (snd encP encEdge))))
  exact polyEqR (ComputableInPolyTime.ite (bool_not.comp (binary_lt' hc2 hc1)) hF1 hF2) fun _ => by
    simp only [Function.comp_apply]

private lemma computableInPolyTime_isDetachedCornerTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (ℕ × ℕ)) × ℕ => isDetachedCornerTable p.1.1 p.1.2 p.2)
      (encPair (encPair encAdjTable encEdgeList) encUnary) encBool := by
  let encP := encPair encAdjTable encEdgeList
  let encIn := encPair encP encUnary
  have hadj := (fst encAdjTable encEdgeList).comp (fst encP encUnary)
  have hF1 := (snd encAdjTable encEdgeList).comp (fst encP encUnary)
  have hu := snd encP encUnary
  have hany := anyPairR hF1
    (bool_and.comp
      ((bool_or.comp
        ((unary_beq ((fst encUnary encUnary).comp (snd encIn encEdge))
            (hu.comp (fst encIn encEdge))).prod
         (unary_beq ((snd encUnary encUnary).comp (snd encIn encEdge))
            (hu.comp (fst encIn encEdge))))).prod
        (bool_not.comp (computableInPolyTime_isCutEdgeTable.comp
          ((hadj.comp (fst encIn encEdge)).prod (snd encIn encEdge))))))
  exact polyEqR (bool_and.comp
    ((computableInPolyTime_listContains
      (computableInPolyTime_highDegCornersTable.comp hadj) hu).prod hany)) fun _ => by
    simp only [isDetachedCornerTable, Function.comp_apply]

private lemma computableInPolyTime_edgeInListTable :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => edgeInListTable p.1 p.2.1 p.2.2)
      (encPair encEdgeList encEdge) encBool := by
  let encIn := encPair encEdgeList encEdge
  have hE := fst encEdgeList encEdge
  have ha := (fst encUnary encUnary).comp (snd encEdgeList encEdge)
  have hb := (snd encUnary encUnary).comp (snd encEdgeList encEdge)
  refine anyWithInput hE ?_
  have he1 := (fst encUnary encUnary).comp (snd encIn encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encIn encEdge)
  have ha1 := ha.comp (fst encIn encEdge)
  have hb1 := hb.comp (fst encIn encEdge)
  exact bool_or.comp
    ((bool_and.comp ((unary_beq he1 ha1).prod (unary_beq he2 hb1))).prod
     (bool_and.comp ((unary_beq he1 hb1).prod (unary_beq he2 ha1))))

private lemma computableInPolyTime_reducedAdjTableEntry :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        reducedAdjTableEntry p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encAdjTable encEdgeList) encEdge) encBool := by
  let encP := encPair encAdjTable encEdgeList
  have hAF := fst encP encEdge
  have hadj := (fst encAdjTable encEdgeList).comp hAF
  have hF1 := (snd encAdjTable encEdgeList).comp hAF
  have hn := (length_list (encList encBool)).comp hadj
  have hx := (fst encUnary encUnary).comp (snd encP encEdge)
  have hy := (snd encUnary encUnary).comp (snd encP encEdge)
  have hxl := unary_lt' hx hn
  have hyl := unary_lt' hy hn
  have hxge := unary_le' hn hx
  have hyge := unary_le' hn hy
  have ha := ComputableInPolyTime.ite hxl hx (unary_sub' hx hn)
  have hb := ComputableInPolyTime.ite hyl hy (unary_sub' hy hn)
  have hcut := computableInPolyTime_isCutEdgeTable.comp (hadj.prod (ha.prod hb))
  have hinF1 := computableInPolyTime_edgeInListTable.comp (hF1.prod (ha.prod hb))
  have hda := computableInPolyTime_isDetachedCornerTable.comp (hAF.prod ha)
  have hdb := computableInPolyTime_isDetachedCornerTable.comp (hAF.prod hb)
  have hc1 := bool_and.comp ((bool_and.comp ((bool_and.comp (hxl.prod hyl)).prod
    (bool_not.comp hda))).prod (bool_not.comp hdb))
  have hc2 := bool_and.comp ((bool_and.comp ((bool_and.comp (hxge.prod hyl)).prod
    hda)).prod (bool_not.comp hdb))
  have hc3 := bool_and.comp ((bool_and.comp ((bool_and.comp (hxl.prod hyge)).prod
    (bool_not.comp hda))).prod hdb)
  have hcutBranch := bool_and.comp
    ((bool_not.comp hinF1).prod (bool_or.comp ((bool_or.comp (hc1.prod hc2)).prod hc3)))
  exact polyEqR (bool_and.comp
    ((computableInPolyTime_cAdj hadj ha hb).prod
      (ComputableInPolyTime.ite (bool_not.comp hcut) (bool_and.comp (hxl.prod hyl)) hcutBranch)))
    fun _ => by simp only [reducedAdjTableEntry, Function.comp_apply, decide_eq_true_eq]

/-- `reducedInstanceTable` is computable in polynomial time. -/
theorem computableInPolyTime_reducedInstanceTable :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool) × List (List ℕ)) × List (ℕ × ℕ) =>
        reducedInstanceTable p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encObs4Table encEdgeList) encObs4Table := by
  let encIn := encPair encObs4Table encEdgeList
  let encX := encPair encIn encUnary
  have hobs := fst encObs4Table encEdgeList
  have hadj := (fst encAdjTable (encPair encAdjTable encNatTable)).comp hobs
  have hlinks := (fst encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hcost := (snd encAdjTable encNatTable).comp
    ((snd encAdjTable (encPair encAdjTable encNatTable)).comp hobs)
  have hF1 := snd encObs4Table encEdgeList
  have hn := (length_list (encList encBool)).comp hadj
  have h2n := unary_mul' (const 2) hn
  have hbase := (fst encIn encUnary).comp (fst encX encUnary)
  have hadj2 := hadj.comp hbase
  have hlinks2 := hlinks.comp hbase
  have hcost2 := hcost.comp hbase
  have hF12 := hF1.comp hbase
  have hn2 := hn.comp hbase
  have hx2 := (snd encIn encUnary).comp (fst encX encUnary)
  have hy2 := snd encX encUnary
  have ha2 := ComputableInPolyTime.ite (unary_lt' hx2 hn2) hx2 (unary_sub' hx2 hn2)
  have hb2 := ComputableInPolyTime.ite (unary_lt' hy2 hn2) hy2 (unary_sub' hy2 hn2)
  have hred2 := computableInPolyTime_reducedAdjTableEntry.comp
    ((hadj2.prod hF12).prod (hx2.prod hy2))
  have hadj'' := mapPairR (unary_range' h2n)
    (mapPairR (unary_range' (h2n.comp (fst encIn encUnary))) hred2)
  have hlinks'' := mapPairR (unary_range' h2n)
    (mapPairR (unary_range' (h2n.comp (fst encIn encUnary)))
      (bool_and.comp (hred2.prod (computableInPolyTime_tabLink hadj2 hlinks2 ha2 hb2))))
  have hcost'' := mapPairR (unary_range' h2n)
    (mapPairR (unary_range' (h2n.comp (fst encIn encUnary)))
      (ComputableInPolyTime.ite
        (computableInPolyTime_edgeInListTable.comp (hF12.prod (ha2.prod hb2)))
        (const (encOut := encNat) 0)
        (computableInPolyTime_symNatCostAt hcost2 ha2 hb2)))
  exact polyEqR (hadj''.prod (hlinks''.prod hcost'')) fun _ => by
    simp only [reducedInstanceTable, Function.comp_apply, decide_eq_true_eq]

/-- `liftReducedCoverTable` is computable in polynomial time. -/
theorem computableInPolyTime_liftReducedCoverTable :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) => liftReducedCoverTable p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encEdgeList encEdgeList)) encEdgeList := by
  let encIn := encPair encUnary (encPair encEdgeList encEdgeList)
  have hn := fst encUnary (encPair encEdgeList encEdgeList)
  have hF1 := (fst encEdgeList encEdgeList).comp (snd encUnary (encPair encEdgeList encEdgeList))
  have hF := (snd encEdgeList encEdgeList).comp (snd encUnary (encPair encEdgeList encEdgeList))
  have hn1 := hn.comp (fst encIn encEdge)
  have he1 := (fst encUnary encUnary).comp (snd encIn encEdge)
  have he2 := (snd encUnary encUnary).comp (snd encIn encEdge)
  have hmap := mapPairR hF
    ((ComputableInPolyTime.ite (unary_lt' he1 hn1) he1 (unary_sub' he1 hn1)).prod
      (ComputableInPolyTime.ite (unary_lt' he2 hn1) he2 (unary_sub' he2 hn1)))
  exact polyEqR (computableInPolyTime_canonicalizeEdges.comp (hn.prod (listAppend' hmap hF1)))
    fun _ => by simp only [liftReducedCoverTable, Function.comp_apply, decide_eq_true_eq]


/-! ### Semantic Characterization Lemmas -/

theorem encObs4Table_apply (x : List (List Bool) × List (List Bool) × List (List ℕ)) :
    encObs4Table x = encPair encAdjTable (encPair encAdjTable encNatTable) x :=
  rfl

theorem tabLink_eq (adj links : List (List Bool)) (u v : ℕ) :
    tabLink adj links u v = (cAdj adj u v && cAdj links u v) :=
  rfl

theorem symNatCostAt_eq (cost : List (List ℕ)) (u v : ℕ) :
    symNatCostAt cost u v = natCostAt cost (min u v) (max u v) :=
  rfl

theorem compCornersTable_eq (adj : List (List Bool)) (c : TabComp) :
    compCornersTable adj c =
      let vs := tabCompVerts c
      (List.range adj.length).filter fun u =>
        vs.contains u && (List.range adj.length).any fun w => !(vs.contains w) && cAdj adj u w :=
  rfl

theorem compDegTable_apply (adj : List (List Bool)) (c : TabComp) :
    compDegTable adj c =
      let vs := tabCompVerts c
      ((List.range adj.length).flatMap fun u =>
        (List.range adj.length).filter fun w =>
          vs.contains u && !(vs.contains w) && cAdj adj u w).length :=
  rfl

theorem highDegCompsTable_eq (adj : List (List Bool)) :
    highDegCompsTable adj =
      (findChainDecompositionTable adj).1.filter fun c => decide (3 ≤ compDegTable adj c) :=
  rfl

theorem highDegCornersTable_eq (adj : List (List Bool)) :
    highDegCornersTable adj =
      (List.range adj.length).filter fun u =>
        (highDegCompsTable adj).any fun c => (compCornersTable adj c).contains u :=
  rfl

theorem isCutEdgeTable_apply (adj : List (List Bool)) (u v : ℕ) :
    isCutEdgeTable adj u v =
      (findChainDecompositionTable adj).1.any fun c =>
        let vs := tabCompVerts c
        cAdj adj u v &&
          ((vs.contains u && !(vs.contains v)) || (vs.contains v && !(vs.contains u))) :=
  rfl

theorem highDegCompIdxTable_apply (adj : List (List Bool)) (u : ℕ) :
    highDegCompIdxTable adj u =
      let comps := highDegCompsTable adj
      (List.range comps.length).find? fun j =>
        (compCornersTable adj (comps.getD j (false, [], []))).contains u :=
  rfl

theorem auxMultiStepTable_eq (adj : List (List Bool))
    (acc : List ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) (p : (ℕ × ℕ) × ℕ) :
    auxMultiStepTable adj acc p =
      let u := p.1.1; let v := p.1.2; let idx := p.2
      let k := (highDegCompsTable adj).length
      let cu := if acc.1.contains u then none else highDegCompIdxTable adj u
      let cv := if acc.1.contains v then none else highDegCompIdxTable adj v
      cu.elim
        (cv.elim acc fun b => (v :: acc.1, acc.2 ++ [((k + idx, b), (u, v))]))
        (fun a =>
          cv.elim
            (u :: acc.1, acc.2 ++ [((a, k + idx), (u, v))])
            (fun b => (u :: v :: acc.1, acc.2 ++ [((a, b), (u, v))]))) :=
  rfl

theorem extractRealStepTable_eq (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))
    (entry : (ℕ × ℕ) × (ℕ × ℕ)) :
    extractRealStepTable acc entry =
      let p := (min entry.1.1 entry.1.2, max entry.1.1 entry.1.2)
      if acc.1.contains p then (acc.1.erase p, acc.2.1 ++ [entry.2], acc.2.2)
      else (acc.1, acc.2.1, acc.2.2 ++ [entry.2]) :=
  rfl

theorem extractRealEntriesTable_eq_foldl (n₀ : ℕ) (P : List (ℕ × ℕ))
    (H_lab : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    extractRealEntriesTable n₀ P H_lab =
      let rem0 := (P.filter fun e => decide (e.1 < n₀) && decide (e.2 < n₀)).map fun e =>
        (min e.1 e.2, max e.1 e.2)
      let res := H_lab.foldl extractRealStepTable (rem0, [], [])
      (res.2.1, res.2.2) :=
  rfl

theorem computePartialCoverTable_eq_map (adj links : List (List Bool)) (cost : List (List ℕ)) :
    computePartialCoverTable adj links cost =
      let n := adj.length
      let linkAdj := (List.range n).map fun u =>
        (List.range n).map fun v => tabLink adj links u v
      let corners := highDegCornersTable adj
      let req := (List.range n).map fun u => corners.contains u
      let intCost := (List.range n).map fun u =>
        (List.range n).map fun v => (symNatCostAt cost u v : ℤ)
      (solveNEdgeCoverTable linkAdj req intCost).map fun pairs =>
        let H_lab := buildAuxMultigraphTable adj pairs
        let k := (highDegCompsTable adj).length
        let n₀ := k + pairs.length
        let H := H_lab.map Prod.fst
        let padded := safePadTo4Regular n₀ H
        let dec := decompose4RegularList padded.1 padded.2
        let ext := extractRealEntriesTable n₀ dec.1 H_lab
        let F₁ := canonicalizeEdges n ext.1
        let F₂ := canonicalizeEdges n ext.2
        let c₁ := (F₁.map fun e => symNatCostAt cost e.1 e.2).sum
        let c₂ := (F₂.map fun e => symNatCostAt cost e.1 e.2).sum
        if !(c₂ < c₁) then F₁ else F₂ :=
  rfl

theorem isDetachedCornerTable_eq_and (adj : List (List Bool)) (F₁ : List (ℕ × ℕ)) (u : ℕ) :
    isDetachedCornerTable adj F₁ u =
      ((highDegCornersTable adj).contains u &&
        F₁.any fun e => (e.1 == u || e.2 == u) && !(isCutEdgeTable adj e.1 e.2)) :=
  rfl

theorem edgeInListTable_eq (E : List (ℕ × ℕ)) (a b : ℕ) :
    edgeInListTable E a b =
      E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a) :=
  rfl

theorem reducedAdjTableEntry_eq (adj : List (List Bool)) (F₁ : List (ℕ × ℕ)) (x y : ℕ) :
    reducedAdjTableEntry adj F₁ x y =
      let n := adj.length
      let a := if x < n then x else x - n
      let b := if y < n then y else y - n
      cAdj adj a b &&
        if !(isCutEdgeTable adj a b) then
          decide (x < n) && decide (y < n)
        else
          !(edgeInListTable F₁ a b) &&
            ((decide (x < n) && decide (y < n) &&
                !(isDetachedCornerTable adj F₁ a) && !(isDetachedCornerTable adj F₁ b)) ||
             (decide (n ≤ x) && decide (y < n) &&
                isDetachedCornerTable adj F₁ a && !(isDetachedCornerTable adj F₁ b)) ||
             (decide (x < n) && decide (n ≤ y) &&
                !(isDetachedCornerTable adj F₁ a) && isDetachedCornerTable adj F₁ b)) :=
  rfl

theorem reducedInstanceTable_eq (adj links : List (List Bool)) (cost : List (List ℕ))
    (F₁ : List (ℕ × ℕ)) :
    reducedInstanceTable adj links cost F₁ =
      let n := adj.length
      let adj'' := (List.range (2 * n)).map fun x =>
        (List.range (2 * n)).map fun y => reducedAdjTableEntry adj F₁ x y
      let links'' := (List.range (2 * n)).map fun x =>
        (List.range (2 * n)).map fun y =>
          let a := if x < n then x else x - n
          let b := if y < n then y else y - n
          reducedAdjTableEntry adj F₁ x y && tabLink adj links a b
      let cost'' := (List.range (2 * n)).map fun x =>
        (List.range (2 * n)).map fun y =>
          let a := if x < n then x else x - n
          let b := if y < n then y else y - n
          if edgeInListTable F₁ a b then 0 else symNatCostAt cost a b
      (adj'', links'', cost'') :=
  rfl

theorem liftReducedCoverTable_eq_can (n : ℕ) (F₁ F : List (ℕ × ℕ)) :
    liftReducedCoverTable n F₁ F =
      canonicalizeEdges n ((F.map fun e =>
        (if e.1 < n then e.1 else e.1 - n, if e.2 < n then e.2 else e.2 - n)) ++ F₁) :=
  rfl

end Papers.arxiv_2311_17010
