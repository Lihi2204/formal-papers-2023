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
public import Papers.arxiv_2301_01696.TreeCaseH2PathDef
/-!
# Public Unfolding API for `TreeCaseH2PathDef`

Public definitional unfolding lemmas for definitions in `TreeCaseH2PathDef`.
-/
public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

theorem twoPathHost_def (p : TwoPathFam × CpHomInstance) :
    twoPathHost p = (
      let m := p.1.1.2
      let T := p.1.2.1
      let path := p.1.2.2
      let x := p.2
      let M := twoPathSubdivLen m
      let L := twoPathLen m
      let interior := twoPathInterior m path
      let q0 := path.getD 0 0
      let qL := path.getD (L + 2) 0
      let vFixed := T.distinctVertices.filter fun v => decide (v ∉ interior)
      let eInt := T.edgeList.filter fun e => decide (e.1 ∉ interior ∧ e.2 ∉ interior)
      let nInt := eInt.length
      let arcs := splitTorusArcs m
      let insts := validArcInsts m x
      let verts0 := vFixed.map fun v => 4 * v
      let verts1 := (x.host.distinctVertices.filter fun u =>
        decide (lookupCol x.host x.colList u < m * m ∨
          lookupCol x.host x.colList u = m * m + 1)).map fun u => 4 * u + 1
      let verts2 := (x.host.distinctVertices.filter fun u =>
        decide (lookupCol x.host x.colList u < m * m ∨
          lookupCol x.host x.colList u = m * m)).map fun u => 4 * u + 2
      let verts3 := (List.range (insts.length * (M - 1))).map fun r => 4 * r + 3
      let bridges := (x.host.distinctVertices.filter fun u =>
        decide (lookupCol x.host x.colList u < m * m)).map fun u => (4 * u + 1, 4 * u + 2)
      let subdivAlways := (List.range insts.length).flatMap fun idx =>
        let e := insts.getD idx (0, 0)
        let midEdges := (List.range (M - 2)).map fun t =>
          (4 * (idx * (M - 1) + t) + 3, 4 * (idx * (M - 1) + (t + 1)) + 3)
        midEdges ++ [(4 * (idx * (M - 1) + (M - 2)) + 3, 4 * e.2 + 1)]
      let colInt := (List.range nInt).map fun j =>
        let e := eInt.getD j (0, 0)
        ((4 * e.1, 4 * e.2), j)
      let colStart := (x.host.distinctVertices.filter fun u =>
        decide (lookupCol x.host x.colList u = m * m)).map fun u => ((4 * q0, 4 * u + 2), nInt)
      let colEnd := (x.host.distinctVertices.filter fun u =>
        decide (lookupCol x.host x.colList u = m * m + 1)).map fun u =>
          ((4 * qL, 4 * u + 1), nInt + 1)
      let colArcs := (List.range insts.length).map fun idx =>
        let e := insts.getD idx (0, 0)
        let arcIdx := arcs.idxOf (lookupCol x.host x.colList e.1, lookupCol x.host x.colList e.2)
        ((4 * e.1 + 2, 4 * (idx * (M - 1)) + 3), nInt + 2 + arcIdx)
      (T,
        ⟨verts0 ++ verts1 ++ verts2 ++ verts3,
         bridges ++ subdivAlways,
         colInt ++ colStart ++ colEnd ++ colArcs,
         nInt + 2 + arcs.length⟩)) := rfl

theorem twoPathInterior_def (m : ℕ) (path : List ℕ) :
    twoPathInterior m path = ((path.drop 1).take (twoPathLen m + 1)) := rfl

theorem twoPathLen_def (m : ℕ) :
    twoPathLen m = ((2 * (m * m) + 1) * twoPathSubdivLen m + 2 * (m * m)) := rfl

theorem twoPathSubdivLen_def (m : ℕ) :
    twoPathSubdivLen m = (2 * (m * m) + 2) := rfl

theorem validArcInsts_def (m : ℕ) (x : CpHomInstance) :
    validArcInsts m x = (
      (x.host.edgeList ++ x.host.edgeList.map Prod.swap).filter fun e =>
        decide ((lookupCol x.host x.colList e.1, lookupCol x.host x.colList e.2) ∈
          splitTorusArcs m)) := rfl

end Papers.arxiv_2301_01696
