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
public import Papers.arxiv_2301_01696.GridMinor
/-!
# Public Unfolding API for `GridMinor`

Public definitional unfolding lemmas for definitions in `GridMinor`.
-/
public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

theorem cellCoord_def (cell : List (ℕ × (ℕ × ℕ))) (q : ℕ) :
    cellCoord cell q = (cell.foldl (fun acc e => if e.1 = q then e.2 else acc) (0, 0)) := rfl

theorem gridEdgeCompat_def (i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ : ℕ) :
    gridEdgeCompat i₁ j₁ i₂ j₂ u₁ v₁ u₂ v₂ = (
      (!decide (i₁ = i₂) || decide (u₁ = u₂)) && (!decide (j₁ = j₂) || decide (v₁ = v₂))) := rfl

theorem gridMinorHost_def (c : GridMinorCert) (G : Graph) :
    gridMinorHost c G = (
      let vc := gridMinorHostVertsWithCol c G
      { pattern := c.pattern
        host := ⟨vc.map Prod.fst, gridMinorHostEdges c G⟩
        colList := vc.map Prod.snd }) := rfl

theorem gridMinorHostEdges_def (c : GridMinorCert) (G : Graph) :
    gridMinorHostEdges c G = (
      let qs := c.pattern.distinctVertices
      let gs := G.distinctVertices
      let n := gs.length
      let stride := n * n + 2
      (List.range qs.length).flatMap fun idx₁ =>
        let q₁ := qs.getD idx₁ 0
        (List.range qs.length).flatMap fun idx₂ =>
          let q₂ := qs.getD idx₂ 0
          if decide (idx₁ < idx₂) && c.pattern.adjBool q₁ q₂ then
            if inBag c.cell q₁ then
              let ij₁ := cellCoord c.cell q₁
              if inBag c.cell q₂ then
                let ij₂ := cellCoord c.cell q₂
                (List.range n).flatMap fun u₁ =>
                  ((List.range n).filter fun v₁ => gridPairValid G gs ij₁.1 ij₁.2 u₁ v₁).flatMap
                    fun v₁ =>
                      (List.range n).flatMap fun u₂ =>
                        ((List.range n).filter fun v₂ =>
                          gridPairValid G gs ij₂.1 ij₂.2 u₂ v₂ &&
                            gridEdgeCompat ij₁.1 ij₁.2 ij₂.1 ij₂.2 u₁ v₁ u₂ v₂).map fun v₂ =>
                          (idx₁ * stride + u₁ * n + v₁, idx₂ * stride + u₂ * n + v₂)
              else
                (List.range n).flatMap fun u₁ =>
                  ((List.range n).filter fun v₁ =>
                    gridPairValid G gs ij₁.1 ij₁.2 u₁ v₁).map fun v₁ =>
                    (idx₁ * stride + u₁ * n + v₁, idx₂ * stride + n * n)
            else
              if inBag c.cell q₂ then
                let ij₂ := cellCoord c.cell q₂
                (List.range n).flatMap fun u₂ =>
                  ((List.range n).filter fun v₂ =>
                    gridPairValid G gs ij₂.1 ij₂.2 u₂ v₂).map fun v₂ =>
                    (idx₁ * stride + n * n, idx₂ * stride + u₂ * n + v₂)
              else
                [(idx₁ * stride + n * n, idx₂ * stride + n * n)]
          else []) := rfl

theorem gridMinorHostVertsWithCol_def (c : GridMinorCert) (G : Graph) :
    gridMinorHostVertsWithCol c G = (
      let qs := c.pattern.distinctVertices
      let gs := G.distinctVertices
      let n := gs.length
      let stride := n * n + 2
      (List.range qs.length).flatMap fun idx =>
        let q := qs.getD idx 0
        if inBag c.cell q then
          let ij := cellCoord c.cell q
          ((List.range n).flatMap fun u =>
            ((List.range n).filter fun v => gridPairValid G gs ij.1 ij.2 u v).map fun v =>
              (idx * stride + u * n + v, q)) ++ [(idx * stride + n * n + 1, q)]
        else
          [(idx * stride + n * n, q)]) := rfl

theorem inBag_def (cell : List (ℕ × (ℕ × ℕ))) (q : ℕ) :
    inBag cell q = (decide (q ∈ cell.map Prod.fst)) := rfl

end Papers.arxiv_2301_01696
