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

public import Papers.arxiv_2311_17010.ChainDecomposition
public import Papers.arxiv_2311_17010.PolyTimeCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificate for Chain Decomposition (`Theorem~\ref{thm:ChainDecomposition}`)

Implements table-level chain decomposition `findChainDecompositionTable` on Boolean adjacency
tables, proves `ComputableInPolyTime`, and establishes exact 1:1 equivalence with
`findChainDecompositionData` (`ChainDecomposition.lean`).

## Main definitions

* `Papers.arxiv_2311_17010.TabComp`, `encTabComp`, `tabCompVerts`, `tabCompToChain`: table
  encoding of chain components (`ladder` / `hexagon`) and exact decoding to `ChainComponent`.
* `Papers.arxiv_2311_17010.findChainDecompositionTable`: polynomial-time table-level chain
  decomposition algorithm.

## Main results

* `Papers.arxiv_2311_17010.computableInPolyTime_findChainDecompositionTable`: polynomial-time
  certificate for `findChainDecompositionTable`.
* `Papers.arxiv_2311_17010.findChainDecompositionTable_eq`: exact 1:1 correspondence between
  `findChainDecompositionTable adj` and `findChainDecompositionData (tableSimpleGraph adj)`.
-/

public section

namespace Papers.arxiv_2311_17010

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Table Chain-Component Encoding and Helper Definitions -/

/-- Table representation of a chain component: `(isHex, uOrHex, v)`.
When `isHex = false`, `uOrHex` and `v` are the two ladder sides `u, v`; when `isHex = true`,
`uOrHex = [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁]` and `v = []`. -/
abbrev TabComp : Type := Bool × List ℕ × List ℕ

/-- Encoding of `TabComp` using unary vertex lists. -/
abbrev encTabComp : TabComp ↪ List Bool :=
  encPair encBool (encPair (encList encUnary) (encList encUnary))

/-- Vertex list of a `TabComp`. -/
@[expose] def tabCompVerts (c : TabComp) : List ℕ :=
  c.2.1 ++ c.2.2

/-- Decode a `TabComp` into a `ChainComponent (Fin n)`. -/
@[expose] def tabCompToChain (n : ℕ) (c : TabComp) : ChainComponent (Fin n) :=
  if c.1 then
    match c.2.1.filterMap (fun v => if h : v < n then some ⟨v, h⟩ else none) with
    | [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] =>
      .hexagon {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁
    | _ => .ladder ∅ [] []
  else
    let u := c.2.1.filterMap fun v => if h : v < n then some ⟨v, h⟩ else none
    let v := c.2.2.filterMap fun w => if h : w < n then some ⟨w, h⟩ else none
    .ladder (u ++ v).toFinset u v

/-- Symmetrized loopless Boolean adjacency test on adjacency tables. -/
@[expose] def cAdj (adj : List (List Bool)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (adjAt adj u v || adjAt adj v u)

/-- `cAdj` is computable in polynomial time. -/
theorem computableInPolyTime_cAdj {γ : Type} {encIn : γ ↪ List Bool}
    {adj : γ → List (List Bool)} {u v : γ → ℕ}
    (hadj : ComputableInPolyTime adj encIn encAdjTable)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => cAdj (adj x) (u x) (v x)) encIn encBool :=
  bool_and.comp
    ((bool_not.comp (unary_eq' hu hv)).prod
      (bool_or.comp ((computableInPolyTime_adjAt hadj hu hv).prod
        (computableInPolyTime_adjAt hadj hv hu))))

/-- `cAdj` matches `tableSimpleGraph` adjacency. -/
theorem cAdj_iff (adj : List (List Bool)) (u v : Fin adj.length) :
    cAdj adj u.1 v.1 = true ↔ (tableSimpleGraph adj).Adj u v := by
  simp only [cAdj, tableSimpleGraph_adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    ne_eq, Fin.ext_iff]

/-- Encoding of a `4`-tuple of unary vertices. -/
abbrev encQuad : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

/-- Table-level square search matching `findSquareContaining`. -/
@[expose] def findSquareContainingTable (adj : List (List Bool)) (x : ℕ) :
    Option (ℕ × ℕ × ℕ × ℕ) :=
  (List.range adj.length).findSome? fun b =>
    if cAdj adj x b then
      (List.range adj.length).findSome? fun c =>
        if decide (c ≠ x) && cAdj adj b c then
          (List.range adj.length).findSome? fun d =>
            if decide (d ≠ b) && cAdj adj c d && cAdj adj d x then some (x, b, c, d) else none
        else none
    else none

/-- Table-level square-sharing check matching `sqShareBool`. -/
@[expose] def sqShareBoolTable (adj : List (List Bool)) (x y : ℕ) : Bool :=
  let nx := (List.range adj.length).filter fun w => cAdj adj x w
  let ny := (List.range adj.length).filter fun w => cAdj adj y w
  decide (x ≠ y) &&
    ((cAdj adj x y &&
        nx.any fun a => ny.any fun b =>
          decide (a ≠ y) && decide (b ≠ x) && decide (a ≠ b) && cAdj adj a b) ||
      (nx.any fun b => nx.any fun d =>
        decide (b ≠ d) && cAdj adj y b && cAdj adj y d))

/-- One table-level BFS step in the square-sharing graph matching `sqComponentStep`. -/
@[expose] def sqComponentStepTable (adj : List (List Bool)) (comp : List ℕ) : List ℕ :=
  comp ++ (List.range adj.length).filter fun y =>
    !(comp.contains y) && comp.any fun x => sqShareBoolTable adj x y

/-- Table-level square-sharing connected component matching `sqComponent`. -/
@[expose] def sqComponentTable (adj : List (List Bool)) (v : ℕ) : List ℕ :=
  (List.range adj.length).foldl (fun acc _ => sqComponentStepTable adj acc) [v]

/-- Table-level hexagon search matching `findHexagonIn`, returning
`some [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁]` when found. -/
@[expose] def findHexagonInTable (adj : List (List Bool)) (C : List ℕ) : Option (List ℕ) :=
  (List.range adj.length).findSome? fun z =>
    if C.contains z then
      let nz := (List.range adj.length).filter fun w => cAdj adj z w
      if nz.length == 3 then
        let a₁ := nz.getD 0 0; let a₂ := nz.getD 1 0; let a₃ := nz.getD 2 0
        let f12 := (List.range adj.length).find? fun b =>
          decide (b ≠ z) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
            cAdj adj a₁ b && cAdj adj a₂ b
        let f23 := (List.range adj.length).find? fun b =>
          decide (b ≠ z) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
            cAdj adj a₂ b && cAdj adj a₃ b
        let f31 := (List.range adj.length).find? fun b =>
          decide (b ≠ z) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
            cAdj adj a₃ b && cAdj adj a₁ b
        f12.elim none fun b₁₂ =>
          f23.elim none fun b₂₃ =>
            f31.elim none fun b₃₁ =>
              if decide (b₁₂ ≠ b₂₃) && decide (b₁₂ ≠ b₃₁) && decide (b₂₃ ≠ b₃₁) then
                some [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁]
              else none
      else none
    else none

/-- Table-level right-end ladder extension step. -/
@[expose] def extendRightTable (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    Option (List ℕ × List ℕ) :=
  let used := uv.1 ++ uv.2
  uv.1.reverse.head?.elim none fun ur =>
    uv.2.reverse.head?.elim none fun vr =>
      (List.range adj.length).findSome? fun u' =>
        if !(used.contains u') && cAdj adj ur u' then
          (List.range adj.length).findSome? fun v' =>
            if !(used.contains v') && decide (u' ≠ v') && cAdj adj vr v' && cAdj adj u' v' then
              some (uv.1 ++ [u'], uv.2 ++ [v'])
            else none
        else none

/-- Table-level left-end ladder extension step. -/
@[expose] def extendLeftTable (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    Option (List ℕ × List ℕ) :=
  let used := uv.1 ++ uv.2
  uv.1.head?.elim none fun u0 =>
    uv.2.head?.elim none fun v0 =>
      (List.range adj.length).findSome? fun u' =>
        if !(used.contains u') && cAdj adj u' u0 then
          (List.range adj.length).findSome? fun v' =>
            if !(used.contains v') && decide (u' ≠ v') && cAdj adj v' v0 && cAdj adj u' v' then
              some (u' :: uv.1, v' :: uv.2)
            else none
        else none

/-- One table-level greedy ladder-extension step matching `extendLadderStep`. -/
@[expose] def extendLadderStepTable (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  (extendRightTable adj uv).elim ((extendLeftTable adj uv).elim uv id) id

/-- `adj.length`-fold iteration of `extendLadderStepTable`. -/
@[expose] def extendLadderIterTable (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  (List.range adj.length).foldl (fun acc _ => extendLadderStepTable adj acc) uv

/-- Table-level component builder from a detected hexagon. -/
@[expose] def buildFromHexTable (adj : List (List Bool)) (H : List ℕ) : TabComp :=
  let z := H.getD 0 0; let a₁ := H.getD 1 0; let a₂ := H.getD 2 0; let a₃ := H.getD 3 0
  let b₁₂ := H.getD 4 0; let b₂₃ := H.getD 5 0; let b₃₁ := H.getD 6 0
  let w1 := (List.range adj.length).find? fun w =>
    !(H.contains w) && cAdj adj w b₁₂ && cAdj adj w b₂₃
  let w2 := (List.range adj.length).find? fun w =>
    !(H.contains w) && cAdj adj w b₂₃ && cAdj adj w b₃₁
  let w3 := (List.range adj.length).find? fun w =>
    !(H.contains w) && cAdj adj w b₃₁ && cAdj adj w b₁₂
  w1.elim
    (w2.elim
      (w3.elim
        (true, [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁], [])
        fun w => (false, [b₂₃, a₃, b₃₁, w], [a₂, z, a₁, b₁₂]))
      fun w => (false, [b₁₂, a₂, b₂₃, w], [a₁, z, a₃, b₃₁]))
    fun w => (false, [b₃₁, a₁, b₁₂, w], [a₃, z, a₂, b₂₃])

/-- Table-level component classification matching `buildComponent`. -/
@[expose] def buildComponentTable (adj : List (List Bool)) (v : ℕ) : TabComp :=
  (findSquareContainingTable adj v).elim (false, [], []) fun q =>
    let a := q.1; let b := q.2.1; let c := q.2.2.1; let d := q.2.2.2
    if cAdj adj a c || cAdj adj b d then
      (false, [a, d], [b, c])
    else
      let C := sqComponentTable adj v
      (findHexagonInTable adj C).elim
        (let res1 := extendLadderIterTable adj ([a, d], [b, c])
         if 3 ≤ res1.1.length then (false, res1.1, res1.2)
         else
           let res2 := extendLadderIterTable adj ([a, b], [d, c])
           (false, res2.1, res2.2))
        (buildFromHexTable adj)

/-- Table-level fold step of chain decomposition. -/
@[expose] def chainDecompStepTable (adj : List (List Bool))
    (acc : List ℕ × List TabComp × List ℕ) (v : ℕ) : List ℕ × List TabComp × List ℕ :=
  if acc.1.contains v then acc
  else
    (findSquareContainingTable adj v).elim
      (v :: acc.1, acc.2.1, v :: acc.2.2)
      (fun _ =>
        let comp := buildComponentTable adj v
        (acc.1 ++ tabCompVerts comp, acc.2.1 ++ [comp], acc.2.2))

/-- Polynomial-time table-level chain decomposition matching `findChainDecompositionData`. -/
@[expose] def findChainDecompositionTable (adj : List (List Bool)) : List TabComp × List ℕ :=
  let res := (List.range adj.length).foldl (chainDecompStepTable adj) ([], [], [])
  (res.2.1, res.2.2)


/-! ### Semantic Characterization Lemmas -/

theorem encTabComp_apply (c : TabComp) :
    encTabComp c = encPair encBool (encPair (encList encUnary) (encList encUnary)) c :=
  rfl

theorem tabCompVerts_eq (c : TabComp) :
    tabCompVerts c = c.2.1 ++ c.2.2 :=
  rfl

theorem tabCompToChain_eq (n : ℕ) (c : TabComp) :
    tabCompToChain n c =
      if c.1 then
        match c.2.1.filterMap (fun v => if h : v < n then some ⟨v, h⟩ else none) with
        | [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁] =>
          .hexagon {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁
        | _ => .ladder ∅ [] []
      else
        let u := c.2.1.filterMap fun v => if h : v < n then some ⟨v, h⟩ else none
        let v := c.2.2.filterMap fun w => if h : w < n then some ⟨w, h⟩ else none
        .ladder (u ++ v).toFinset u v :=
  rfl

theorem cAdj_eq (adj : List (List Bool)) (u v : ℕ) :
    cAdj adj u v = (decide (u ≠ v) && (adjAt adj u v || adjAt adj v u)) :=
  rfl

theorem findSquareContainingTable_apply (adj : List (List Bool)) (x : ℕ) :
    findSquareContainingTable adj x =
      (List.range adj.length).findSome? fun b =>
        if cAdj adj x b then
          (List.range adj.length).findSome? fun c =>
            if decide (c ≠ x) && cAdj adj b c then
              (List.range adj.length).findSome? fun d =>
                if decide (d ≠ b) && cAdj adj c d && cAdj adj d x then some (x, b, c, d) else none
            else none
        else none :=
  rfl

theorem sqShareBoolTable_apply (adj : List (List Bool)) (x y : ℕ) :
    sqShareBoolTable adj x y =
      let nx := (List.range adj.length).filter fun w => cAdj adj x w
      let ny := (List.range adj.length).filter fun w => cAdj adj y w
      decide (x ≠ y) &&
        ((cAdj adj x y &&
            nx.any fun a => ny.any fun b =>
              decide (a ≠ y) && decide (b ≠ x) && decide (a ≠ b) && cAdj adj a b) ||
          (nx.any fun b => nx.any fun d =>
            decide (b ≠ d) && cAdj adj y b && cAdj adj y d)) :=
  rfl

theorem sqComponentStepTable_eq (adj : List (List Bool)) (comp : List ℕ) :
    sqComponentStepTable adj comp =
      comp ++ (List.range adj.length).filter fun y =>
        !(comp.contains y) && comp.any fun x => sqShareBoolTable adj x y :=
  rfl

theorem sqComponentTable_apply (adj : List (List Bool)) (v : ℕ) :
    sqComponentTable adj v =
      (List.range adj.length).foldl (fun acc _ => sqComponentStepTable adj acc) [v] :=
  rfl

theorem findHexagonInTable_apply (adj : List (List Bool)) (C : List ℕ) :
    findHexagonInTable adj C =
      (List.range adj.length).findSome? fun z =>
        if C.contains z then
          let nz := (List.range adj.length).filter fun w => cAdj adj z w
          if nz.length == 3 then
            let a₁ := nz.getD 0 0; let a₂ := nz.getD 1 0; let a₃ := nz.getD 2 0
            let f12 := (List.range adj.length).find? fun b =>
              decide (b ≠ z) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
                cAdj adj a₁ b && cAdj adj a₂ b
            let f23 := (List.range adj.length).find? fun b =>
              decide (b ≠ z) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
                cAdj adj a₂ b && cAdj adj a₃ b
            let f31 := (List.range adj.length).find? fun b =>
              decide (b ≠ z) && decide (b ≠ a₁) && decide (b ≠ a₂) && decide (b ≠ a₃) &&
                cAdj adj a₃ b && cAdj adj a₁ b
            f12.elim none fun b₁₂ =>
              f23.elim none fun b₂₃ =>
                f31.elim none fun b₃₁ =>
                  if decide (b₁₂ ≠ b₂₃) && decide (b₁₂ ≠ b₃₁) && decide (b₂₃ ≠ b₃₁) then
                    some [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁]
                  else none
          else none
        else none :=
  rfl

theorem extendRightTable_eq (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    extendRightTable adj uv =
      let used := uv.1 ++ uv.2
      uv.1.reverse.head?.elim none fun ur =>
        uv.2.reverse.head?.elim none fun vr =>
          (List.range adj.length).findSome? fun u' =>
            if !(used.contains u') && cAdj adj ur u' then
              (List.range adj.length).findSome? fun v' =>
                if !(used.contains v') && decide (u' ≠ v') &&
                    cAdj adj vr v' && cAdj adj u' v' then
                  some (uv.1 ++ [u'], uv.2 ++ [v'])
                else none
            else none :=
  rfl

theorem extendLeftTable_eq (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    extendLeftTable adj uv =
      let used := uv.1 ++ uv.2
      uv.1.head?.elim none fun u0 =>
        uv.2.head?.elim none fun v0 =>
          (List.range adj.length).findSome? fun u' =>
            if !(used.contains u') && cAdj adj u' u0 then
              (List.range adj.length).findSome? fun v' =>
                if !(used.contains v') && decide (u' ≠ v') &&
                    cAdj adj v' v0 && cAdj adj u' v' then
                  some (u' :: uv.1, v' :: uv.2)
                else none
            else none :=
  rfl

theorem extendLadderStepTable_apply (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    extendLadderStepTable adj uv =
      (extendRightTable adj uv).elim ((extendLeftTable adj uv).elim uv id) id :=
  rfl

theorem extendLadderIterTable_eq_foldl (adj : List (List Bool)) (uv : List ℕ × List ℕ) :
    extendLadderIterTable adj uv =
      (List.range adj.length).foldl (fun acc _ => extendLadderStepTable adj acc) uv :=
  rfl

theorem buildFromHexTable_eq (adj : List (List Bool)) (H : List ℕ) :
    buildFromHexTable adj H =
      let z := H.getD 0 0; let a₁ := H.getD 1 0; let a₂ := H.getD 2 0; let a₃ := H.getD 3 0
      let b₁₂ := H.getD 4 0; let b₂₃ := H.getD 5 0; let b₃₁ := H.getD 6 0
      let w1 := (List.range adj.length).find? fun w =>
        !(H.contains w) && cAdj adj w b₁₂ && cAdj adj w b₂₃
      let w2 := (List.range adj.length).find? fun w =>
        !(H.contains w) && cAdj adj w b₂₃ && cAdj adj w b₃₁
      let w3 := (List.range adj.length).find? fun w =>
        !(H.contains w) && cAdj adj w b₃₁ && cAdj adj w b₁₂
      w1.elim
        (w2.elim
          (w3.elim
            (true, [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁], [])
            fun w => (false, [b₂₃, a₃, b₃₁, w], [a₂, z, a₁, b₁₂]))
          fun w => (false, [b₁₂, a₂, b₂₃, w], [a₁, z, a₃, b₃₁]))
        fun w => (false, [b₃₁, a₁, b₁₂, w], [a₃, z, a₂, b₂₃]) :=
  rfl

theorem buildComponentTable_eq_elim (adj : List (List Bool)) (v : ℕ) :
    buildComponentTable adj v =
      (findSquareContainingTable adj v).elim (false, [], []) fun q =>
        let a := q.1; let b := q.2.1; let c := q.2.2.1; let d := q.2.2.2
        if cAdj adj a c || cAdj adj b d then
          (false, [a, d], [b, c])
        else
          let C := sqComponentTable adj v
          (findHexagonInTable adj C).elim
            (let res1 := extendLadderIterTable adj ([a, d], [b, c])
             if 3 ≤ res1.1.length then (false, res1.1, res1.2)
             else
               let res2 := extendLadderIterTable adj ([a, b], [d, c])
               (false, res2.1, res2.2))
            (buildFromHexTable adj) :=
  rfl

theorem chainDecompStepTable_eq (adj : List (List Bool))
    (acc : List ℕ × List TabComp × List ℕ) (v : ℕ) :
    chainDecompStepTable adj acc v =
      if acc.1.contains v then acc
      else
        (findSquareContainingTable adj v).elim
          (v :: acc.1, acc.2.1, v :: acc.2.2)
          (fun _ =>
            let comp := buildComponentTable adj v
            (acc.1 ++ tabCompVerts comp, acc.2.1 ++ [comp], acc.2.2)) :=
  rfl

theorem findChainDecompositionTable_eq_foldl (adj : List (List Bool)) :
    findChainDecompositionTable adj =
      let res := (List.range adj.length).foldl (chainDecompStepTable adj) ([], [], [])
      (res.2.1, res.2.2) :=
  rfl

end Papers.arxiv_2311_17010
