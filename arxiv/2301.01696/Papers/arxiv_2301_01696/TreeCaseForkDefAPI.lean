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
public import Papers.arxiv_2301_01696.TreeCaseForkDef
/-!
# Public Unfolding API for `TreeCaseForkDef`

Public definitional unfolding lemmas for definitions in `TreeCaseForkDef`.
-/
public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

theorem deglBool_def (T : Graph) (s : ℕ) :
    deglBool T s = (((treeNbrs T s).filter (isRayNbrBool T s)).length) := rfl

theorem findCaseFork_def (k : ℕ) (T : Graph) :
    findCaseFork k T = (
      if k < 2 then none
      else
        let n := (graphVerts T).length
        (List.range n).findSome? fun a0 =>
          let a := a0 + 1
          (List.range (n - a0)).findSome? fun d0 =>
            let b := a + d0
            tryCaseForkAB k T a b) := rfl

theorem forkBInt_def (k a b v t : ℕ) :
    forkBInt k a b v t = (
      2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) +
        v * (a - 1) + (t - 1)) := rfl

theorem forkCoreMap_def (k a b : ℕ) (sources : List ℕ) (raysA raysB : List (List ℕ)) :
    forkCoreMap k a b sources raysA raysB = (
      let N := 2 * k * (2 * k)
      (List.range N).flatMap fun v =>
        let s1 := sources.getD (2 * v) 0
        let s2 := sources.getD (2 * v + 1) 0
        let rA1 := raysA.getD (2 * v) []
        let rB1 := raysB.getD (2 * v) []
        let rA2 := raysA.getD (2 * v + 1) []
        let rB2 := raysB.getD (2 * v + 1) []
        [(s1, forkV1 v)] ++
        ((List.range a).map fun t =>
          (rA1.getD (t + 1) 0,
            if t + 1 < a then forkSInt k a v (t + 1) else forkMid k a b 0 v)) ++
        ((List.range b).map fun t =>
          (rB1.getD (t + 1) 0,
            if t + 1 < b then forkMInt k a b v (t + 1) else forkMid k a b 1 v)) ++
        [(s2, forkV2 v)] ++
        ((List.range a).map fun t =>
          (rA2.getD (t + 1) 0,
            if t + 1 < a then forkBInt k a b v (t + 1) else forkV1 v)) ++
        ((List.range b).map fun t =>
          (rB2.getD (t + 1) 0,
            if t + 1 < b then forkLInt k a b v (t + 1) else forkMid k a b 2 v))) := rfl

theorem forkLInt_def (k a b v t : ℕ) :
    forkLInt k a b v t = (
      2 * (2 * k * (2 * k)) + 2 * (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (b - 1) +
        v * (b - 1) + (t - 1)) := rfl

theorem forkMInt_def (k a b v t : ℕ) :
    forkMInt k a b v t = (
      2 * (2 * k * (2 * k)) + (2 * k * (2 * k)) * (a - 1) + v * (b - 1) + (t - 1)) := rfl

theorem forkMid_def (k a b c v : ℕ) :
    forkMid k a b c v = (
      let N := 2 * k * (2 * k)
      let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
      let u := hexWallNbr k v fc
      2 * N + 2 * N * (a - 1) + 2 * N * (b - 1) + 3 * min v u + c) := rfl

theorem forkQ_def (k a b : ℕ) :
    forkQ k a b = (
      let N := 2 * k * (2 * k)
      let v12 := (List.range N).flatMap fun v => [forkV1 v, forkV2 v]
      let sVerts := (List.range N).flatMap fun v =>
        (List.range (a - 1)).map fun s => forkSInt k a v (s + 1)
      let mVerts := (List.range N).flatMap fun v =>
        (List.range (b - 1)).map fun s => forkMInt k a b v (s + 1)
      let bVerts := (List.range N).flatMap fun v =>
        (List.range (a - 1)).map fun s => forkBInt k a b v (s + 1)
      let lVerts := (List.range N).flatMap fun v =>
        (List.range (b - 1)).map fun s => forkLInt k a b v (s + 1)
      let midVerts := (List.range N).flatMap fun v =>
        (List.range 3).filterMap fun c =>
          let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
          if v < hexWallNbr k v fc then some (forkMid k a b c v) else none
      let edges := (List.range N).flatMap fun v =>
        forkPathEdges (forkV1 v) (forkMid k a b 0 v) a (forkSInt k a v) ++
        forkPathEdges (forkV1 v) (forkMid k a b 1 v) b (forkMInt k a b v) ++
        forkPathEdges (forkV2 v) (forkV1 v) a (forkBInt k a b v) ++
        forkPathEdges (forkV2 v) (forkMid k a b 2 v) b (forkLInt k a b v)
      ⟨v12 ++ sVerts ++ mVerts ++ bVerts ++ lVerts ++ midVerts, edges⟩) := rfl

theorem forkQCert_def (k a b : ℕ) :
    forkQCert k a b = (
      let m := 2 * k
      let bagOf (v : ℕ) (coord : ℕ × ℕ) : List (ℕ × (ℕ × ℕ)) :=
        [(forkV1 v, coord), (forkV2 v, coord)] ++
        ((List.range (a - 1)).map fun s => (forkSInt k a v (s + 1), coord)) ++
        ((List.range (b - 1)).map fun s => (forkMInt k a b v (s + 1), coord)) ++
        ((List.range (a - 1)).map fun s => (forkBInt k a b v (s + 1), coord)) ++
        ((List.range (b - 1)).map fun s => (forkLInt k a b v (s + 1), coord)) ++
        ((List.range 3).filterMap fun c =>
          let fc : Fin 3 := if h : c < 3 then ⟨c, h⟩ else ⟨0, by omega⟩
          let u := hexWallNbr k v fc
          if v < u || decide (k ≤ u / m) then some (forkMid k a b c v, coord) else none)
      let cells := (List.range k).flatMap fun r =>
        (List.range k).flatMap fun c =>
          bagOf (r * m + 2 * c) (r, c) ++ bagOf (r * m + (2 * c + 1)) (r, c)
      ⟨forkQ k a b, k, cells⟩) := rfl

theorem forkSInt_def (k a v t : ℕ) :
    forkSInt k a v t = (2 * (2 * k * (2 * k)) + v * (a - 1) + (t - 1)) := rfl

theorem forkV1_def (v : ℕ) :
    forkV1 v = (2 * v) := rfl

theorem forkV2_def (v : ℕ) :
    forkV2 v = (2 * v + 1) := rfl

theorem pickForkRayA_def (T : Graph) (a s : ℕ) :
    pickForkRayA T a s = (
      ((treeNbrs T s).filterMap fun w =>
        match rayEndLen T s w with
        | some p => if p.length = a + 1 then some p else none
        | none => none).getD 0 []) := rfl

theorem pickForkRayB_def (T : Graph) (a b s : ℕ) :
    pickForkRayB T a b s = (
      let rA := pickForkRayA T a s
      ((treeNbrs T s).filterMap fun w =>
        match rayEndLen T s w with
        | some p => if p.length = b + 1 && !decide (p = rA) then some p else none
        | none => none).getD 0 []) := rfl

theorem sortDescBy_def (key : ℕ → ℕ) (l : List ℕ) :
    sortDescBy key l = (
      l.foldr (fun x acc =>
        acc.filter (fun y => decide (key x < key y)) ++ [x] ++
          acc.filter (fun y => decide (key y ≤ key x))) []) := rfl

theorem tryCaseForkAB_def (k : ℕ) (T : Graph) (a b : ℕ) :
    tryCaseForkAB k T a b = (
      let N := 2 * k * (2 * k)
      let cands := (graphVerts T).filter fun s => isABForkBool T a b s
      let sorted := sortDescBy (deglBool T) cands
      if 2 * N ≤ sorted.length then
        let sources := sorted.take (2 * N)
        let raysA := sources.map (pickForkRayA T a)
        let raysB := sources.map (pickForkRayB T a b)
        some (forkQCert k a b, forkCoreMap k a b sources raysA raysB)
      else none) := rfl

end Papers.arxiv_2301_01696
