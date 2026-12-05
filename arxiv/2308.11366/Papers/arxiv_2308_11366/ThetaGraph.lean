module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, "A class of graphs of zero
   Turán density in a hypercube", arXiv:2308.11366 (v1), https://arxiv.org/abs/2308.11366v1 (DOI:
   https://doi.org/10.1017/s0963548324000063; Combinatorics, Probability and Computing, 2024).
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.PartiteRepresentation
public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Finset.SymmDiff

import Mathlib.Tactic.FinCases

/-!
# Theta Graphs $\Theta(q) = K_{q,2}(1)$, $2$-Partite Representation, and Nice Edge-Colorings

This module formalizes the theta graph $\Theta(q) = K_{q,2}(1)$, its $2$-partite representation in
$Q_{q+2}$, and Havel–Morávek nice edge-colorings (Figure 1, ) from Maria
Axenovich, *"A class of graphs of zero Turán density in a hypercube"* (`arXiv:2308.11366v1`):

1. **Theta graph $\Theta(q) = K_{q,2}(1)$**: `thetaGraph`, vertex constructors (`thetaMainPole`,
   `thetaSidePole`, `thetaSubdiv`), `thetaVertexEquiv`, symmetries `thetaGraphAut`, bipartiteness,
   connectedness (`1 ≤ q`), and absence of cut vertices / single-block structure (`2 ≤ q`).
2. **$2$-partite and cubical realization of $\Theta(q)$**: `thetaLayerSetMap` realizing $\Theta(q)$
   inside $V_1(Q_{q+2}) \cup V_2(Q_{q+2})$ with top sets forming $K_{2,q}$, canonical
   `thetaGraphPartiteRep : PartiteRep (thetaGraph q) 2 (q + 2)`, `hasKPartiteRep_thetaGraph`,
   `hasPartiteRep_thetaGraph`, `thetaLayerBoolEmb`, and `isCubical_thetaGraph`.
3. **Nice edge-colorings (Figure 1)**: `walkColorCount`, `IsNiceEdgeColoring`, coordinate-flip nice
   edge-coloring `hypercubeEmbEdgeColoring` for any hypercube embedding, and
   `thetaNiceEdgeColoring` on $\Theta(q)$ using $q + 2$ colors ($5$ colors for $q = 3$).

## Main declarations

- `Papers.arxiv_2308_11366.thetaGraph`, `Papers.arxiv_2308_11366.thetaMainPole`,
  `Papers.arxiv_2308_11366.thetaSidePole`, `Papers.arxiv_2308_11366.thetaSubdiv`,
  `Papers.arxiv_2308_11366.thetaVertexEquiv`, `Papers.arxiv_2308_11366.thetaGraphAut`,
  `Papers.arxiv_2308_11366.isBipartite_thetaGraph`,
  `Papers.arxiv_2308_11366.connected_thetaGraph`,
  `Papers.arxiv_2308_11366.not_isCutVertex_thetaGraph`,
  `Papers.arxiv_2308_11366.isBlock_thetaGraph_iff`.
- `Papers.arxiv_2308_11366.thetaLayerSetMap`, `Papers.arxiv_2308_11366.thetaLayerPart`,
  `Papers.arxiv_2308_11366.thetaGraphPartiteRep`,
  `Papers.arxiv_2308_11366.hasKPartiteRep_thetaGraph`,
  `Papers.arxiv_2308_11366.hasPartiteRep_thetaGraph`,
  `Papers.arxiv_2308_11366.thetaLayerBoolEmb`,
  `Papers.arxiv_2308_11366.isCubical_thetaGraph`.
- `Papers.arxiv_2308_11366.walkColorCount`, `Papers.arxiv_2308_11366.IsNiceEdgeColoring`,
  `Papers.arxiv_2308_11366.hypercubeEmbEdgeColoring`,
  `Papers.arxiv_2308_11366.isNiceEdgeColoring_hypercubeEmbEdgeColoring`,
  `Papers.arxiv_2308_11366.thetaNiceEdgeColoring`,
  `Papers.arxiv_2308_11366.isNiceEdgeColoring_thetaNiceEdgeColoring`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
- Section 1 ($G(1)$, $\Theta(q) = K_{q,2}(1)$, main poles, subdivision vertices, Figure 1
  ): `thetaGraph`, `thetaMainPole`, `thetaSidePole`, `thetaSubdiv`,
  `thetaNiceEdgeColoring`.
- Section 2, Proof of  (nice edge-coloring and $2$-partite representation of
  $\Theta(q)$): `IsNiceEdgeColoring`, `isNiceEdgeColoring_thetaNiceEdgeColoring`,
  `thetaGraphPartiteRep`, `hasKPartiteRep_thetaGraph`, `hasPartiteRep_thetaGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph
open scoped symmDiff

namespace Papers.arxiv_2308_11366

section ThetaGraph

/-- The theta graph $\Theta(q) = K_{q,2}(1)$ with `q` legs of length `4`. -/
def thetaGraph (q : ℕ) :
    SimpleGraph (OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) :=
  (completeBipartiteGraph (Fin q) (Fin 2)).oneSubdivision

theorem thetaGraph_def (q : ℕ) :
    thetaGraph q = (completeBipartiteGraph (Fin q) (Fin 2)).oneSubdivision := rfl

/-- Decidability of adjacency in `thetaGraph`. -/
instance instDecidableRelThetaGraph (q : ℕ) : DecidableRel (thetaGraph q).Adj :=
  inferInstanceAs (DecidableRel (completeBipartiteGraph (Fin q) (Fin 2)).oneSubdivision.Adj)

/-- One of the two main poles (the `Fin 2` part of $K_{q,2}$) of `thetaGraph q`. -/
def thetaMainPole (q : ℕ) (b : Fin 2) :
    OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) := .inl (.inr b)

/-- The `i`-th side pole (the `Fin q` part of $K_{q,2}$, midpoint of leg `i`) of `thetaGraph q`. -/
def thetaSidePole (q : ℕ) (i : Fin q) :
    OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) := .inl (.inl i)

/-- The subdivision vertex of `thetaGraph q` subdividing the edge between `i` and `b`. -/
def thetaSubdiv (q : ℕ) (i : Fin q) (b : Fin 2) :
    OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) :=
  .inr ⟨s(.inl i, .inr b), by rw [mem_edgeSet]; simp⟩

theorem thetaMainPole_def (q : ℕ) (b : Fin 2) : thetaMainPole q b = .inl (.inr b) := rfl
theorem thetaSidePole_def (q : ℕ) (i : Fin q) : thetaSidePole q i = .inl (.inl i) := rfl
theorem thetaSubdiv_def (q : ℕ) (i : Fin q) (b : Fin 2) :
    thetaSubdiv q i b = .inr ⟨s(.inl i, .inr b), by rw [mem_edgeSet]; simp⟩ := rfl

/-- Injectivity of `thetaMainPole`. -/
theorem thetaMainPole_injective (q : ℕ) : Function.Injective (thetaMainPole q) :=
  fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)

/-- Injectivity of `thetaSidePole`. -/
theorem thetaSidePole_injective (q : ℕ) : Function.Injective (thetaSidePole q) :=
  fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)

@[simp] theorem thetaMainPole_inj {q : ℕ} {b₁ b₂ : Fin 2} :
    thetaMainPole q b₁ = thetaMainPole q b₂ ↔ b₁ = b₂ := (thetaMainPole_injective q).eq_iff
@[simp] theorem thetaSidePole_inj {q : ℕ} {i₁ i₂ : Fin q} :
    thetaSidePole q i₁ = thetaSidePole q i₂ ↔ i₁ = i₂ := (thetaSidePole_injective q).eq_iff
@[simp] theorem thetaSubdiv_inj {q : ℕ} {i₁ i₂ : Fin q} {b₁ b₂ : Fin 2} :
    thetaSubdiv q i₁ b₁ = thetaSubdiv q i₂ b₂ ↔ i₁ = i₂ ∧ b₁ = b₂ := by simp [thetaSubdiv_def]
@[simp] theorem thetaMainPole_ne_thetaSidePole {q : ℕ} (b : Fin 2) (i : Fin q) :
    thetaMainPole q b ≠ thetaSidePole q i := by simp [thetaMainPole_def, thetaSidePole_def]
@[simp] theorem thetaSidePole_ne_thetaMainPole {q : ℕ} (i : Fin q) (b : Fin 2) :
    thetaSidePole q i ≠ thetaMainPole q b := (thetaMainPole_ne_thetaSidePole b i).symm
@[simp] theorem thetaMainPole_ne_thetaSubdiv {q : ℕ} (b₁ : Fin 2) (i : Fin q) (b₂ : Fin 2) :
    thetaMainPole q b₁ ≠ thetaSubdiv q i b₂ := by simp [thetaMainPole_def, thetaSubdiv_def]
@[simp] theorem thetaSubdiv_ne_thetaMainPole {q : ℕ} (i : Fin q) (b₁ b₂ : Fin 2) :
    thetaSubdiv q i b₁ ≠ thetaMainPole q b₂ := (thetaMainPole_ne_thetaSubdiv b₂ i b₁).symm
@[simp] theorem thetaSidePole_ne_thetaSubdiv {q : ℕ} (i₁ i₂ : Fin q) (b : Fin 2) :
    thetaSidePole q i₁ ≠ thetaSubdiv q i₂ b := by simp [thetaSidePole_def, thetaSubdiv_def]
@[simp] theorem thetaSubdiv_ne_thetaSidePole {q : ℕ} (i₁ : Fin q) (b : Fin 2) (i₂ : Fin q) :
    thetaSubdiv q i₁ b ≠ thetaSidePole q i₂ := (thetaSidePole_ne_thetaSubdiv i₂ i₁ b).symm

private lemma eq_thetaSubdiv_of_inr {q : ℕ}
    (e : {e : Sym2 (Fin q ⊕ Fin 2) // e ∈ (completeBipartiteGraph (Fin q) (Fin 2)).edgeSet}) :
    ∃ (i : Fin q) (b : Fin 2), (.inr e : OneSubdivVertex _) = thetaSubdiv q i b := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, completeBipartiteGraph_adj] at he
  rcases u with i | b <;> rcases v with j | c
  · simp at he
  · exact ⟨i, c, rfl⟩
  · exact ⟨j, b, by simp [thetaSubdiv_def, Sym2.eq_swap]⟩
  · simp at he

/-- Exhaustive decomposition of every vertex of `thetaGraph q` into a main pole, a side pole, or a
subdivision vertex. -/
theorem thetaVertex_cases {q : ℕ}
    (v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) :
    (∃ b : Fin 2, v = thetaMainPole q b) ∨ (∃ i : Fin q, v = thetaSidePole q i) ∨
      (∃ (i : Fin q) (b : Fin 2), v = thetaSubdiv q i b) := by
  rcases v with (i | b) | e
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr (Or.inr (eq_thetaSubdiv_of_inr e))

/-- Explicit equivalence between `(Fin 2 ⊕ Fin q) ⊕ (Fin q × Fin 2)` and the vertex type of
`thetaGraph q`. -/
def thetaVertexEquiv (q : ℕ) :
    (Fin 2 ⊕ Fin q) ⊕ (Fin q × Fin 2) ≃
      OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) where
  toFun
    | .inl (.inl b) => thetaMainPole q b
    | .inl (.inr i) => thetaSidePole q i
    | .inr (i, b) => thetaSubdiv q i b
  invFun
    | .inl (.inl i) => .inl (.inr i)
    | .inl (.inr b) => .inl (.inl b)
    | .inr e => Quot.liftOn e.1
        (fun | (.inl i, .inr b) => .inr (i, b) | (.inr b, .inl i) => .inr (i, b)
             | _ => .inl (.inl 0))
        (fun uv₁ uv₂ hrel ↦ by
          rcases uv₁ with ⟨a₁ | b₁, a₂ | b₂⟩ <;> rcases uv₂ with ⟨c₁ | d₁, c₂ | d₂⟩ <;>
            cases hrel <;> rfl)
  left_inv x := by rcases x with (b | i) | ⟨i, b⟩ <;> rfl
  right_inv v := by rcases thetaVertex_cases v with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩ <;> rfl

/-- Exact vertex count `3 * q + 2` of `thetaGraph q`. -/
theorem card_thetaVertex (q : ℕ) :
    Fintype.card (OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) = 3 * q + 2 := by
  rw [← Fintype.card_congr (thetaVertexEquiv q)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

@[simp] theorem thetaGraph_adj_mainPole_subdiv {q : ℕ} {b₁ b₂ : Fin 2} {i : Fin q} :
    (thetaGraph q).Adj (thetaMainPole q b₁) (thetaSubdiv q i b₂) ↔ b₁ = b₂ := by
  simp [thetaGraph_def, thetaMainPole_def, thetaSubdiv_def]
@[simp] theorem thetaGraph_adj_subdiv_mainPole {q : ℕ} {i : Fin q} {b₁ b₂ : Fin 2} :
    (thetaGraph q).Adj (thetaSubdiv q i b₁) (thetaMainPole q b₂) ↔ b₁ = b₂ := by
  rw [adj_comm, thetaGraph_adj_mainPole_subdiv, eq_comm]
@[simp] theorem thetaGraph_adj_sidePole_subdiv {q : ℕ} {i₁ i₂ : Fin q} {b : Fin 2} :
    (thetaGraph q).Adj (thetaSidePole q i₁) (thetaSubdiv q i₂ b) ↔ i₁ = i₂ := by
  simp [thetaGraph_def, thetaSidePole_def, thetaSubdiv_def]
@[simp] theorem thetaGraph_adj_subdiv_sidePole {q : ℕ} {i₁ i₂ : Fin q} {b : Fin 2} :
    (thetaGraph q).Adj (thetaSubdiv q i₁ b) (thetaSidePole q i₂) ↔ i₁ = i₂ := by
  rw [adj_comm, thetaGraph_adj_sidePole_subdiv, eq_comm]

/-- Main pole `b` is adjacent to subdivision vertex `(i, b)` in `thetaGraph q`. -/
theorem thetaMainPole_adj_thetaSubdiv (q : ℕ) (i : Fin q) (b : Fin 2) :
    (thetaGraph q).Adj (thetaMainPole q b) (thetaSubdiv q i b) :=
  thetaGraph_adj_mainPole_subdiv.mpr rfl

/-- Side pole `i` is adjacent to subdivision vertex `(i, b)` in `thetaGraph q`. -/
theorem thetaSidePole_adj_thetaSubdiv (q : ℕ) (i : Fin q) (b : Fin 2) :
    (thetaGraph q).Adj (thetaSidePole q i) (thetaSubdiv q i b) :=
  thetaGraph_adj_sidePole_subdiv.mpr rfl

@[simp] theorem not_thetaGraph_adj_mainPole_mainPole {q : ℕ} (b₁ b₂ : Fin 2) :
    ¬(thetaGraph q).Adj (thetaMainPole q b₁) (thetaMainPole q b₂) := by
  simp [thetaGraph_def, thetaMainPole_def]
@[simp] theorem not_thetaGraph_adj_sidePole_sidePole {q : ℕ} (i₁ i₂ : Fin q) :
    ¬(thetaGraph q).Adj (thetaSidePole q i₁) (thetaSidePole q i₂) := by
  simp [thetaGraph_def, thetaSidePole_def]
@[simp] theorem not_thetaGraph_adj_mainPole_sidePole {q : ℕ} (b : Fin 2) (i : Fin q) :
    ¬(thetaGraph q).Adj (thetaMainPole q b) (thetaSidePole q i) := by
  simp [thetaGraph_def, thetaMainPole_def, thetaSidePole_def]
@[simp] theorem not_thetaGraph_adj_sidePole_mainPole {q : ℕ} (i : Fin q) (b : Fin 2) :
    ¬(thetaGraph q).Adj (thetaSidePole q i) (thetaMainPole q b) := by
  simp [thetaGraph_def, thetaMainPole_def, thetaSidePole_def]
@[simp] theorem not_thetaGraph_adj_subdiv_subdiv {q : ℕ} (i₁ i₂ : Fin q) (b₁ b₂ : Fin 2) :
    ¬(thetaGraph q).Adj (thetaSubdiv q i₁ b₁) (thetaSubdiv q i₂ b₂) := by
  simp [thetaGraph_def, thetaSubdiv_def]

/-- Characterization of neighbors of `thetaMainPole q b` in `thetaGraph q`. -/
theorem adj_thetaMainPole_iff {q : ℕ} {b : Fin 2}
    {v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))} :
    (thetaGraph q).Adj (thetaMainPole q b) v ↔ ∃ i : Fin q, v = thetaSubdiv q i b := by
  rcases thetaVertex_cases v with ⟨b', rfl⟩ | ⟨i, rfl⟩ | ⟨i, b', rfl⟩
  · simp
  · simp
  · simp only [thetaGraph_adj_mainPole_subdiv, thetaSubdiv_inj]
    exact ⟨fun h ↦ ⟨i, rfl, h.symm⟩, fun ⟨_, _, hb⟩ ↦ hb.symm⟩

/-- Characterization of neighbors of `thetaSidePole q i` in `thetaGraph q`. -/
theorem adj_thetaSidePole_iff {q : ℕ} {i : Fin q}
    {v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))} :
    (thetaGraph q).Adj (thetaSidePole q i) v ↔ ∃ b : Fin 2, v = thetaSubdiv q i b := by
  rcases thetaVertex_cases v with ⟨b, rfl⟩ | ⟨i', rfl⟩ | ⟨i', b, rfl⟩
  · simp
  · simp
  · simp only [thetaGraph_adj_sidePole_subdiv, thetaSubdiv_inj]
    exact ⟨fun h ↦ ⟨b, h.symm, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi.symm⟩

/-- Characterization of neighbors of `thetaSubdiv q i b` in `thetaGraph q`. -/
theorem adj_thetaSubdiv_iff {q : ℕ} {i : Fin q} {b : Fin 2}
    {v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))} :
    (thetaGraph q).Adj (thetaSubdiv q i b) v ↔
      v = thetaSidePole q i ∨ v = thetaMainPole q b := by
  rcases thetaVertex_cases v with ⟨b', rfl⟩ | ⟨i', rfl⟩ | ⟨i', b', rfl⟩ <;> simp [eq_comm]

/-- Automorphism of `thetaGraph q` induced by `σ : Perm (Fin q)` and `τ : Perm (Fin 2)`. -/
def thetaGraphAut {q : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin 2)) :
    thetaGraph q ≃g thetaGraph q :=
  (completeBipartiteGraphCongr σ τ).oneSubdivisionCongr

@[simp] theorem thetaGraphAut_mainPole {q : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin 2))
    (b : Fin 2) : thetaGraphAut σ τ (thetaMainPole q b) = thetaMainPole q (τ b) := rfl
@[simp] theorem thetaGraphAut_sidePole {q : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin 2))
    (i : Fin q) : thetaGraphAut σ τ (thetaSidePole q i) = thetaSidePole q (σ i) := rfl
@[simp] theorem thetaGraphAut_subdiv {q : ℕ} (σ : Equiv.Perm (Fin q)) (τ : Equiv.Perm (Fin 2))
    (i : Fin q) (b : Fin 2) :
    thetaGraphAut σ τ (thetaSubdiv q i b) = thetaSubdiv q (σ i) (τ b) := by
  refine congrArg Sum.inr (Subtype.ext ?_)
  change (((completeBipartiteGraphCongr σ τ).toHom.mapEdgeSet ⟨s(Sum.inl i, Sum.inr b), _⟩ :
    {e // e ∈ (completeBipartiteGraph (Fin q) (Fin 2)).edgeSet}) : Sym2 (Fin q ⊕ Fin 2)) =
    s(Sum.inl (σ i), Sum.inr (τ b))
  simp [Hom.mapEdgeSet_coe]

end ThetaGraph

section ThetaConnectivity

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

/-- Canonical proper `2`-coloring of `thetaGraph q` (`0` on poles, `1` on subdivision vertices). -/
def thetaGraphColoring (q : ℕ) : (thetaGraph q).Coloring (Fin 2) :=
  Coloring.mk (fun | .inl _ => 0 | .inr _ => 1)
    (fun {x y} hadj ↦ by cases x <;> cases y <;> simp [thetaGraph_def] at hadj ⊢)

/-- For every `q : ℕ`, `thetaGraph q` is bipartite. -/
theorem isBipartite_thetaGraph (q : ℕ) : (thetaGraph q).IsBipartite := ⟨thetaGraphColoring q⟩

/-- For `1 ≤ q`, `thetaGraph q` is connected. -/
theorem connected_thetaGraph {q : ℕ} (hq : 1 ≤ q) : (thetaGraph q).Connected := by
  let i₀ : Fin q := ⟨0, hq⟩
  have hsub0 (i : Fin q) := (thetaMainPole_adj_thetaSubdiv q i 0).reachable
  have hside (i : Fin q) := (hsub0 i).trans (thetaSidePole_adj_thetaSubdiv q i 0).symm.reachable
  have hsub1 (i : Fin q) := (hside i).trans (thetaSidePole_adj_thetaSubdiv q i 1).reachable
  have hpole1 := (hsub1 i₀).trans (thetaMainPole_adj_thetaSubdiv q i₀ 1).symm.reachable
  rw [connected_iff_exists_forall_reachable]
  refine ⟨thetaMainPole q 0, fun v ↦ ?_⟩
  rcases thetaVertex_cases v with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩
  · exact (fin_two_cases b).elim (fun hb ↦ hb ▸ Reachable.rfl) (fun hb ↦ hb ▸ hpole1)
  · exact hside i
  · exact (fin_two_cases b).elim (fun hb ↦ hb ▸ hsub0 i) (fun hb ↦ hb ▸ hsub1 i)

private lemma reachable_compl_of_adj {V : Type*} {G : SimpleGraph V} {v x y : V}
    (hx : x ≠ v) (hy : y ≠ v) (hadj : G.Adj x y) :
    (G.induce ({v}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := Adj.reachable hadj

private lemma reachable_poles_via_leg {q : ℕ}
    (v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) (i₁ : Fin q)
    (hm0 : thetaMainPole q 0 ≠ v) (hm1 : thetaMainPole q 1 ≠ v)
    (hs0 : thetaSubdiv q i₁ 0 ≠ v) (hp : thetaSidePole q i₁ ≠ v) (hs1 : thetaSubdiv q i₁ 1 ≠ v) :
    ((thetaGraph q).induce ({v}ᶜ : Set _)).Reachable ⟨thetaMainPole q 0, hm0⟩
      ⟨thetaMainPole q 1, hm1⟩ :=
  (((reachable_compl_of_adj hm0 hs0 (thetaMainPole_adj_thetaSubdiv q i₁ 0)).trans
    (reachable_compl_of_adj hs0 hp (thetaSidePole_adj_thetaSubdiv q i₁ 0).symm)).trans
    (reachable_compl_of_adj hp hs1 (thetaSidePole_adj_thetaSubdiv q i₁ 1))).trans
    (reachable_compl_of_adj hs1 hm1 (thetaMainPole_adj_thetaSubdiv q i₁ 1).symm)

/-- For `2 ≤ q`, `thetaGraph q` has no cut vertices. -/
theorem not_isCutVertex_thetaGraph {q : ℕ} (hq : 2 ≤ q)
    (v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) :
    ¬(thetaGraph q).IsCutVertex v := by
  let i₀ : Fin q := ⟨0, by omega⟩
  let i₁ : Fin q := ⟨1, by omega⟩
  have hi10 : i₁ ≠ i₀ := by simp [i₀, i₁]
  rcases thetaVertex_cases v with ⟨b₀, rfl⟩ | ⟨j₀, rfl⟩ | ⟨j₀, b₀, rfl⟩
  · rw [← (thetaGraphAut 1 (Equiv.swap b₀ 0)).isCutVertex_iff, thetaGraphAut_mainPole,
      Equiv.swap_apply_left]
    apply not_isCutVertex_of_preconnected_induce_compl
    have hm1 : thetaMainPole q 1 ≠ thetaMainPole q 0 := by simp
    have hsub1 (i : Fin q) := reachable_compl_of_adj hm1 (by simp)
      (thetaMainPole_adj_thetaSubdiv q i 1)
    have hside (i : Fin q) := (hsub1 i).trans (reachable_compl_of_adj (by simp) (by simp)
      (thetaSidePole_adj_thetaSubdiv q i 1).symm)
    have hreach : ∀ u : ({thetaMainPole q 0}ᶜ : Set _),
        ((thetaGraph q).induce _).Reachable ⟨thetaMainPole q 1, hm1⟩ u := fun ⟨u, hu⟩ ↦ by
      change u ≠ thetaMainPole q 0 at hu
      rcases thetaVertex_cases u with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩
      · exact (fin_two_cases b).elim (fun hb ↦ False.elim (hu (hb ▸ rfl)))
          (fun hb ↦ by subst hb; exact Reachable.rfl)
      · exact hside i
      · exact (fin_two_cases b).elim
          (fun hb ↦ by subst hb; exact (hside i).trans (reachable_compl_of_adj (by simp) hu
            (thetaSidePole_adj_thetaSubdiv q i 0)))
          (fun hb ↦ by subst hb; exact hsub1 i)
    exact fun x y ↦ (hreach x).symm.trans (hreach y)
  · rw [← (thetaGraphAut (Equiv.swap j₀ i₀) 1).isCutVertex_iff, thetaGraphAut_sidePole,
      Equiv.swap_apply_left]
    apply not_isCutVertex_of_preconnected_induce_compl
    have hm01 := reachable_poles_via_leg (thetaSidePole q i₀) i₁ (by simp) (by simp) (by simp)
      (by simp [hi10]) (by simp)
    have hpole (b : Fin 2) : ((thetaGraph q).induce ({thetaSidePole q i₀}ᶜ : Set _)).Reachable
        ⟨thetaMainPole q 0, by simp⟩ ⟨thetaMainPole q b, by simp⟩ :=
      (fin_two_cases b).elim (fun hb ↦ by subst hb; exact Reachable.rfl)
        (fun hb ↦ by subst hb; exact hm01)
    have hreach : ∀ u : ({thetaSidePole q i₀}ᶜ : Set _),
        ((thetaGraph q).induce _).Reachable ⟨thetaMainPole q 0, by simp⟩ u := fun ⟨u, hu⟩ ↦ by
      change u ≠ thetaSidePole q i₀ at hu
      rcases thetaVertex_cases u with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩
      · exact hpole b
      · exact (reachable_compl_of_adj (by simp) (by simp)
          (thetaMainPole_adj_thetaSubdiv q i 0)).trans
          (reachable_compl_of_adj (by simp) hu (thetaSidePole_adj_thetaSubdiv q i 0).symm)
      · exact (hpole b).trans (reachable_compl_of_adj (by simp) hu
          (thetaMainPole_adj_thetaSubdiv q i b))
    exact fun x y ↦ (hreach x).symm.trans (hreach y)
  · rw [← (thetaGraphAut (Equiv.swap j₀ i₀) (Equiv.swap b₀ 0)).isCutVertex_iff,
      thetaGraphAut_subdiv, Equiv.swap_apply_left, Equiv.swap_apply_left]
    apply not_isCutVertex_of_preconnected_induce_compl
    have hm01 := reachable_poles_via_leg (thetaSubdiv q i₀ 0) i₁ (by simp) (by simp)
      (by simp [hi10]) (by simp) (by simp [hi10])
    have hpole (b : Fin 2) : ((thetaGraph q).induce ({thetaSubdiv q i₀ 0}ᶜ : Set _)).Reachable
        ⟨thetaMainPole q 0, by simp⟩ ⟨thetaMainPole q b, by simp⟩ :=
      (fin_two_cases b).elim (fun hb ↦ by subst hb; exact Reachable.rfl)
        (fun hb ↦ by subst hb; exact hm01)
    have hreach : ∀ u : ({thetaSubdiv q i₀ 0}ᶜ : Set _),
        ((thetaGraph q).induce _).Reachable ⟨thetaMainPole q 0, by simp⟩ u := fun ⟨u, hu⟩ ↦ by
      change u ≠ thetaSubdiv q i₀ 0 at hu
      rcases thetaVertex_cases u with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩
      · exact hpole b
      · exact (hm01.trans (reachable_compl_of_adj (by simp) (by simp)
          (thetaMainPole_adj_thetaSubdiv q i 1))).trans
          (reachable_compl_of_adj (by simp) hu (thetaSidePole_adj_thetaSubdiv q i 1).symm)
      · exact (hpole b).trans (reachable_compl_of_adj (by simp) hu
          (thetaMainPole_adj_thetaSubdiv q i b))
    exact fun x y ↦ (hreach x).symm.trans (hreach y)

/-- For `2 ≤ q`, `Set.univ` is a block of `thetaGraph q`. -/
theorem isBlock_univ_thetaGraph {q : ℕ} (hq : 2 ≤ q) : (thetaGraph q).IsBlock Set.univ :=
  isBlock_univ_of_forall_not_isCutVertex (connected_thetaGraph (by omega))
    (not_isCutVertex_thetaGraph hq)

/-- For `2 ≤ q`, `Set.univ` is the unique block of `thetaGraph q`. -/
theorem isBlock_thetaGraph_iff {q : ℕ} (hq : 2 ≤ q)
    {B : Set (OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)))} :
    (thetaGraph q).IsBlock B ↔ B = Set.univ :=
  isBlock_iff_eq_univ_of_forall_not_isCutVertex (connected_thetaGraph (by omega))
    (not_isCutVertex_thetaGraph hq)

end ThetaConnectivity

section ThetaLayerRealization

/-- Map embedding `thetaGraph q` into $\binom{[q+2]}{1} \cup \binom{[q+2]}{2}$ with top sets forming
$K_{2,q}$. -/
def thetaLayerSetMap (q : ℕ) :
    OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2)) → Finset (Fin (q + 2))
  | .inl (.inr b) => {⟨b.1, by omega⟩}
  | .inl (.inl i) => {⟨i.1 + 2, by omega⟩}
  | .inr e => Quot.liftOn e.1
      (fun | (.inl i, .inr b) => {⟨b.1, by omega⟩, ⟨i.1 + 2, by omega⟩}
           | (.inr b, .inl i) => {⟨b.1, by omega⟩, ⟨i.1 + 2, by omega⟩} | _ => ∅)
      (fun uv₁ uv₂ hrel ↦ by
        rcases uv₁ with ⟨a₁ | b₁, a₂ | b₂⟩ <;> rcases uv₂ with ⟨c₁ | d₁, c₂ | d₂⟩ <;>
          cases hrel <;> rfl)

@[simp] theorem thetaLayerSetMap_mainPole (q : ℕ) (b : Fin 2) :
    thetaLayerSetMap q (thetaMainPole q b) = {⟨b.1, by omega⟩} := rfl
@[simp] theorem thetaLayerSetMap_sidePole (q : ℕ) (i : Fin q) :
    thetaLayerSetMap q (thetaSidePole q i) = {⟨i.1 + 2, by omega⟩} := rfl
@[simp] theorem thetaLayerSetMap_subdiv (q : ℕ) (i : Fin q) (b : Fin 2) :
    thetaLayerSetMap q (thetaSubdiv q i b) = {⟨b.1, by omega⟩, ⟨i.1 + 2, by omega⟩} := rfl

private lemma pole_ne_side_fin {q : ℕ} (b : Fin 2) (i : Fin q) :
    (⟨b.1, by omega⟩ : Fin (q + 2)) ≠ ⟨i.1 + 2, by omega⟩ := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

theorem card_thetaLayerSetMap_mainPole (q : ℕ) (b : Fin 2) :
    #(thetaLayerSetMap q (thetaMainPole q b)) = 1 := by simp
theorem card_thetaLayerSetMap_sidePole (q : ℕ) (i : Fin q) :
    #(thetaLayerSetMap q (thetaSidePole q i)) = 1 := by simp
theorem card_thetaLayerSetMap_subdiv (q : ℕ) (i : Fin q) (b : Fin 2) :
    #(thetaLayerSetMap q (thetaSubdiv q i b)) = 2 := by
  rw [thetaLayerSetMap_subdiv, Finset.card_pair (pole_ne_side_fin b i)]

/-- Every image of `thetaLayerSetMap q` has cardinality `2` or `1`. -/
theorem card_thetaLayerSetMap_eq_two_or_one (q : ℕ)
    (v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) :
    #(thetaLayerSetMap q v) = 2 ∨ #(thetaLayerSetMap q v) = 1 := by
  rcases thetaVertex_cases v with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inr (card_thetaLayerSetMap_mainPole q b)
  · exact Or.inr (card_thetaLayerSetMap_sidePole q i)
  · exact Or.inl (card_thetaLayerSetMap_subdiv q i b)

/-- Characterization of the top vertices (`card = 2`) under `thetaLayerSetMap q`. -/
theorem card_thetaLayerSetMap_eq_two_iff (q : ℕ)
    (v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) :
    #(thetaLayerSetMap q v) = 2 ↔ ∃ (i : Fin q) (b : Fin 2), v = thetaSubdiv q i b := by
  rcases thetaVertex_cases v with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, b, rfl⟩
  · simp
  · simp
  · simp only [card_thetaLayerSetMap_subdiv, thetaSubdiv_inj, true_iff]; exact ⟨i, b, rfl, rfl⟩

/-- Injectivity of `thetaLayerSetMap`. -/
theorem thetaLayerSetMap_injective (q : ℕ) : Function.Injective (thetaLayerSetMap q) := by
  intro u v huv
  have hcard : #(thetaLayerSetMap q u) = #(thetaLayerSetMap q v) := congrArg Finset.card huv
  rcases thetaVertex_cases u with ⟨b₁, rfl⟩ | ⟨i₁, rfl⟩ | ⟨i₁, b₁, rfl⟩ <;>
    rcases thetaVertex_cases v with ⟨b₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨i₂, b₂, rfl⟩
  · simp only [thetaLayerSetMap_mainPole, Finset.singleton_inj, Fin.ext_iff] at huv
    exact congrArg (thetaMainPole q) (Fin.ext huv)
  · exact False.elim (pole_ne_side_fin b₁ i₂ (Finset.singleton_inj.mp huv))
  · rw [card_thetaLayerSetMap_mainPole, card_thetaLayerSetMap_subdiv] at hcard; omega
  · exact False.elim (pole_ne_side_fin b₂ i₁ (Finset.singleton_inj.mp huv.symm))
  · simp only [thetaLayerSetMap_sidePole, Finset.singleton_inj, Fin.ext_iff] at huv
    exact congrArg (thetaSidePole q) (Fin.ext (by omega))
  · rw [card_thetaLayerSetMap_sidePole, card_thetaLayerSetMap_subdiv] at hcard; omega
  · rw [card_thetaLayerSetMap_subdiv, card_thetaLayerSetMap_mainPole] at hcard; omega
  · rw [card_thetaLayerSetMap_subdiv, card_thetaLayerSetMap_sidePole] at hcard; omega
  · have hb : (⟨b₁.1, by omega⟩ : Fin (q + 2)) ∈ thetaLayerSetMap q (thetaSubdiv q i₂ b₂) := by
      rw [← huv]; simp
    have hi : (⟨i₁.1 + 2, by omega⟩ : Fin (q + 2)) ∈ thetaLayerSetMap q (thetaSubdiv q i₂ b₂) := by
      rw [← huv]; simp
    simp only [thetaLayerSetMap_subdiv, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff] at hb hi
    simp [Fin.ext (by omega : i₁.1 = i₂.1), Fin.ext (by omega : b₁.1 = b₂.1)]

private lemma card_symmDiff_singleton_pair {α : Type*} [DecidableEq α] {x y z : α} (hyz : y ≠ z) :
    #(({x} : Finset α) ∆ ({y, z} : Finset α)) = 1 ↔ x = y ∨ x = z := by
  by_cases hxy : x = y
  · subst hxy
    have hdiff : ({x} : Finset α) ∆ ({x, z} : Finset α) = {z} := Finset.ext fun w ↦ by
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim (fun ⟨rfl, hn⟩ ↦ False.elim (hn (Or.inl rfl)))
        fun ⟨hw, hnx⟩ ↦ hw.resolve_left hnx, fun hw ↦ Or.inr ⟨Or.inr hw, hw ▸ hyz.symm⟩⟩
    simp [hdiff]
  · by_cases hxz : x = z
    · subst hxz
      have hdiff : ({x} : Finset α) ∆ ({y, x} : Finset α) = {y} := Finset.ext fun w ↦ by
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun ⟨rfl, hn⟩ ↦ False.elim (hn (Or.inr rfl)))
          fun ⟨hw, hnx⟩ ↦ hw.resolve_right hnx, fun hw ↦ Or.inr ⟨Or.inl hw, hw ▸ hyz⟩⟩
      simp [hdiff]
    · have hdisj : Disjoint ({x} : Finset α) ({y, z} : Finset α) := by simp [hxy, hxz]
      rw [Finset.symmDiff_eq_union hdisj, Finset.card_union_of_disjoint hdisj,
        Finset.card_singleton, Finset.card_pair hyz]; simp [hxy, hxz]

/-- Adjacency in `thetaGraph q` is equivalent to unit symmetric difference under
`thetaLayerSetMap q`. -/
theorem thetaGraph_adj_iff_card_symmDiff_thetaLayerSetMap (q : ℕ)
    (u v : OneSubdivVertex (completeBipartiteGraph (Fin q) (Fin 2))) :
    (thetaGraph q).Adj u v ↔ #(thetaLayerSetMap q u ∆ thetaLayerSetMap q v) = 1 := by
  have hmod2 (A B : Finset (Fin (q + 2))) (hAB : #A = #B) (h1 : #(A ∆ B) = 1) : False := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff] at h1
    have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.inter_comm B A ▸ Finset.card_sdiff_add_card_inter B A
    omega
  rcases thetaVertex_cases u with ⟨b₁, rfl⟩ | ⟨i₁, rfl⟩ | ⟨i₁, b₁, rfl⟩ <;>
    rcases thetaVertex_cases v with ⟨b₂, rfl⟩ | ⟨i₂, rfl⟩ | ⟨i₂, b₂, rfl⟩
  · exact iff_of_false (by simp) (hmod2 _ _ (by simp))
  · exact iff_of_false (by simp) (hmod2 _ _ (by simp))
  · rw [thetaGraph_adj_mainPole_subdiv, thetaLayerSetMap_mainPole, thetaLayerSetMap_subdiv,
      card_symmDiff_singleton_pair (pole_ne_side_fin b₂ i₂)]; simp only [Fin.ext_iff]; omega
  · exact iff_of_false (by simp) (hmod2 _ _ (by simp))
  · exact iff_of_false (by simp) (hmod2 _ _ (by simp))
  · rw [thetaGraph_adj_sidePole_subdiv, thetaLayerSetMap_sidePole, thetaLayerSetMap_subdiv,
      card_symmDiff_singleton_pair (pole_ne_side_fin b₂ i₂)]; simp only [Fin.ext_iff]; omega
  · rw [thetaGraph_adj_subdiv_mainPole, symmDiff_comm, thetaLayerSetMap_mainPole,
      thetaLayerSetMap_subdiv, card_symmDiff_singleton_pair (pole_ne_side_fin b₁ i₁)]
    simp only [Fin.ext_iff, eq_comm]; omega
  · rw [thetaGraph_adj_subdiv_sidePole, symmDiff_comm, thetaLayerSetMap_sidePole,
      thetaLayerSetMap_subdiv, card_symmDiff_singleton_pair (pole_ne_side_fin b₁ i₁)]
    simp only [Fin.ext_iff, eq_comm]; omega
  · exact iff_of_false (by simp)
      (hmod2 _ _ (by rw [card_thetaLayerSetMap_subdiv, card_thetaLayerSetMap_subdiv]))

/-- Two-part assignment on `Fin (q + 2)` sending `{0, 1}` to `0` and `{2, ..., q + 1}` to `1`. -/
def thetaLayerPart (q : ℕ) (x : Fin (q + 2)) : Fin 2 := if x.1 < 2 then 0 else 1

/-- Every top set `thetaLayerSetMap q (thetaSubdiv q i b)` meets each part of `thetaLayerPart q`
in at most one element (`Set.InjOn`). -/
theorem injOn_thetaLayerPart_subdiv (q : ℕ) (i : Fin q) (b : Fin 2) :
    Set.InjOn (thetaLayerPart q) (thetaLayerSetMap q (thetaSubdiv q i b) : Set (Fin (q + 2))) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, thetaLayerSetMap_subdiv, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hi_not_lt : ¬(i.1 + 2 < 2) := by omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | simp [thetaLayerPart, b.2, hi_not_lt] at hxy

/-- Support `Finset` of `true` coordinates of a Boolean bitstring `x : ι → Bool`. -/
def bitstringSupport {ι : Type*} [Fintype ι] (x : ι → Bool) : Finset ι :=
  Finset.univ.filter (fun j ↦ x j = true)

theorem mem_bitstringSupport {ι : Type*} [Fintype ι] {x : ι → Bool} {j : ι} :
    j ∈ bitstringSupport x ↔ x j = true := by simp [bitstringSupport]

/-- `bitstringSupport` is injective on Boolean bitstrings. -/
theorem bitstringSupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (bitstringSupport (ι := ι)) := fun x y hxy ↦ funext fun j ↦ by
  have hmem := (mem_bitstringSupport.symm.trans (Finset.ext_iff.mp hxy j)).trans
    mem_bitstringSupport
  cases hx : x j <;> cases hy : y j <;> simp_all

/-- The cardinality of the symmetric difference of `bitstringSupport`s equals `hammingDist`. -/
theorem card_symmDiff_bitstringSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → Bool) :
    #(bitstringSupport x ∆ bitstringSupport y) = hammingDist x y := by
  rw [hammingDist]; congr 1; ext j
  simp only [Finset.mem_symmDiff, mem_bitstringSupport, Finset.mem_filter, Finset.mem_univ,
    true_and]
  cases x j <;> cases y j <;> decide

/-- Explicit induced graph embedding of `thetaGraph q` into `hypercubeGraph (q + 2)`. -/
def thetaLayerBoolEmb (q : ℕ) : thetaGraph q ↪g hypercubeGraph (q + 2) where
  toFun v j := decide (j ∈ thetaLayerSetMap q v)
  inj' _ _ huv := thetaLayerSetMap_injective q <| Finset.ext fun j ↦ by simpa using congrFun huv j
  map_rel_iff' {u v} := by
    change (hypercubeGraph (q + 2)).Adj (fun j ↦ decide (j ∈ thetaLayerSetMap q u))
      (fun j ↦ decide (j ∈ thetaLayerSetMap q v)) ↔ (thetaGraph q).Adj u v
    have hsup (w) : bitstringSupport (fun j ↦ decide (j ∈ thetaLayerSetMap q w)) =
        thetaLayerSetMap q w := by ext j; simp [bitstringSupport]
    rw [hypercubeGraph_adj_iff_hammingDist_eq_one, ← card_symmDiff_bitstringSupport, hsup, hsup,
      ← thetaGraph_adj_iff_card_symmDiff_thetaLayerSetMap]

end ThetaLayerRealization


section ThetaPartiteAndNiceColoring

/-- Canonical `2`-partite representation of `thetaGraph q` in `setHypercubeGraph (q + 2)` mapping
the two main poles to `{0}` and `{1}`, side poles to `{i + 2}`, and subdivision vertices `(i, b)`
to `{b, i + 2}` with bipartition `U_0 = {0, 1}` and `U_1 = {2, ..., q + 1}`. -/
def thetaGraphPartiteRep (q : ℕ) : PartiteRep (thetaGraph q) 2 (q + 2) :=
  PartiteRep.mkOfSetHypercube (by omega) (by omega) (thetaLayerSetMap q)
    (thetaLayerSetMap_injective q) (card_thetaLayerSetMap_eq_two_or_one q)
    (fun hadj ↦ setHypercubeGraph_adj_iff_symmDiff_card.mpr
      ((thetaGraph_adj_iff_card_symmDiff_thetaLayerSetMap q _ _).mp hadj))
    (thetaLayerPart q)
    (fun v hv ↦ by
      obtain ⟨i, b, rfl⟩ := (card_thetaLayerSetMap_eq_two_iff q v).mp hv
      exact injOn_thetaLayerPart_subdiv q i b)

/-- For every `q : ℕ`, `thetaGraph q` admits a `2`-partite representation. -/
theorem hasKPartiteRep_thetaGraph (q : ℕ) : (thetaGraph q).HasKPartiteRep 2 :=
  ⟨q + 2, ⟨thetaGraphPartiteRep q⟩⟩

/-- For every `q : ℕ`, `thetaGraph q` admits a partite representation. -/
theorem hasPartiteRep_thetaGraph (q : ℕ) : (thetaGraph q).HasPartiteRep :=
  (hasKPartiteRep_thetaGraph q).hasPartiteRep

/-- For every `q : ℕ`, `thetaGraph q` is cubical. -/
theorem isCubical_thetaGraph (q : ℕ) : (thetaGraph q).IsCubical :=
  (hasPartiteRep_thetaGraph q).isCubical

/-- Number of edges along a walk `p : G.Walk u v` colored with color `c` under `χ`. -/
noncomputable def walkColorCount {V α : Type*} {G : SimpleGraph V} (χ : G.edgeSet → α) :
    ∀ {u v : V}, G.Walk u v → α → ℕ
  | _, _, .nil, _ => 0
  | u, _, @Walk.cons _ _ _ v _ h p, c =>
    (by classical exact if χ ⟨s(u, v), by rwa [mem_edgeSet]⟩ = c then 1 else 0) +
      walkColorCount χ p c

@[simp]
theorem walkColorCount_nil {V α : Type*} {G : SimpleGraph V} (χ : G.edgeSet → α) (u : V) (c : α) :
    walkColorCount χ (Walk.nil : G.Walk u u) c = 0 := rfl

theorem walkColorCount_cons {V α : Type*} [DecidableEq α] {G : SimpleGraph V} (χ : G.edgeSet → α)
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (c : α) :
    walkColorCount χ (Walk.cons h p) c =
      (if χ ⟨s(u, v), by rwa [mem_edgeSet]⟩ = c then 1 else 0) + walkColorCount χ p c := by
  dsimp [walkColorCount]
  congr 1
  by_cases hc : χ ⟨s(u, v), by rwa [mem_edgeSet]⟩ = c <;> simp [hc]

/-- Havel–Morávek **nice edge-coloring** of a simple graph `G`: every cycle uses each color an even
number of times, and every nontrivial path uses at least one color an odd number of times. -/
def IsNiceEdgeColoring {V α : Type*} {G : SimpleGraph V} (χ : G.edgeSet → α) : Prop :=
  (∀ (u : V) (p : G.Walk u u), p.IsCycle → ∀ c : α, Even (walkColorCount χ p c)) ∧
    (∀ {u v : V} (p : G.Walk u v), p.IsPath → 1 ≤ p.length → ∃ c : α, Odd (walkColorCount χ p c))

/-- Every edge under a hypercube embedding `emb : G ↪g hypercubeGraph m` flips a unique coordinate
direction `i : Fin m`. -/
theorem exists_coord_diff_of_hypercubeEmb {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (emb : G ↪g hypercubeGraph m) (e : G.edgeSet) :
    ∃ i : Fin m, ∀ u v : V, e.1 = s(u, v) →
      (emb u i ≠ emb v i ∧ ∀ j : Fin m, j ≠ i → emb u j = emb v j) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    obtain ⟨i, hi, hrest⟩ := hypercubeGraph_adj.mp (emb.map_rel_iff.mpr he)
    refine ⟨i, fun u v huv ↦ ?_⟩
    rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hi, hrest⟩
    · exact ⟨hi.symm, fun j hj ↦ (hrest j hj).symm⟩

/-- Coordinate-flip edge-coloring induced by an embedding `emb : G ↪g hypercubeGraph m`, assigning
each edge the unique coordinate flipped between its endpoints. -/
noncomputable def hypercubeEmbEdgeColoring {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (emb : G ↪g hypercubeGraph m) (e : G.edgeSet) : Fin m :=
  Classical.choose (exists_coord_diff_of_hypercubeEmb emb e)

private lemma walkColorCount_hypercubeEmb_even_iff {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (emb : G ↪g hypercubeGraph m) {u v : V} (p : G.Walk u v) (j : Fin m) :
    Even (walkColorCount (hypercubeEmbEdgeColoring emb) p j) ↔ emb u j = emb v j := by
  induction p with
  | @nil x => simp
  | @cons x y z hadj q ih =>
    rw [walkColorCount_cons]
    let e : G.edgeSet := ⟨s(x, y), by rwa [mem_edgeSet]⟩
    have hspec : emb x (hypercubeEmbEdgeColoring emb e) ≠ emb y (hypercubeEmbEdgeColoring emb e) ∧
        ∀ k : Fin m, k ≠ hypercubeEmbEdgeColoring emb e → emb x k = emb y k :=
      Classical.choose_spec (exists_coord_diff_of_hypercubeEmb emb e) x y rfl
    change Even ((if hypercubeEmbEdgeColoring emb e = j then 1 else 0) +
        walkColorCount (hypercubeEmbEdgeColoring emb) q j) ↔ emb x j = emb z j
    split_ifs with hj
    · subst hj
      rw [Nat.add_comm, Nat.even_add_one, ih]
      cases hx : emb x (hypercubeEmbEdgeColoring emb e) <;>
        cases hy : emb y (hypercubeEmbEdgeColoring emb e) <;>
        cases hz : emb z (hypercubeEmbEdgeColoring emb e) <;> simp_all
    · rw [zero_add, ih, hspec.2 j (Ne.symm hj)]

/-- Every hypercube graph embedding `emb : G ↪g hypercubeGraph m` induces a Havel–Morávek nice
edge-coloring via coordinate flip directions. -/
theorem isNiceEdgeColoring_hypercubeEmbEdgeColoring {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (emb : G ↪g hypercubeGraph m) : IsNiceEdgeColoring (hypercubeEmbEdgeColoring emb) := by
  refine ⟨fun u p _ j ↦ (walkColorCount_hypercubeEmb_even_iff emb p j).mpr rfl,
    fun {u v} p hp hlen ↦ ?_⟩
  have huv : u ≠ v := by
    intro heq
    subst heq
    cases p with
    | nil => simp at hlen
    | cons hadj q =>
      exact (List.nodup_cons.mp hp.support_nodup).1 (Walk.end_mem_support q)
  have hemb : emb u ≠ emb v := emb.injective.ne huv
  obtain ⟨j, hj⟩ : ∃ j : Fin m, emb u j ≠ emb v j := Function.ne_iff.mp hemb
  exact ⟨j, Nat.not_even_iff_odd.mp (mt (walkColorCount_hypercubeEmb_even_iff emb p j).mp hj)⟩

/-- Nice `(q + 2)`-edge-coloring of `thetaGraph q` induced by `thetaLayerBoolEmb q` (giving the
$5$-color nice coloring of $\Theta(3)$ depicted in Figure 1). -/
noncomputable def thetaNiceEdgeColoring (q : ℕ) : (thetaGraph q).edgeSet → Fin (q + 2) :=
  hypercubeEmbEdgeColoring (thetaLayerBoolEmb q)

/-- `thetaNiceEdgeColoring q` is a Havel–Morávek nice edge-coloring of `thetaGraph q`. -/
theorem isNiceEdgeColoring_thetaNiceEdgeColoring (q : ℕ) :
    IsNiceEdgeColoring (thetaNiceEdgeColoring q) :=
  isNiceEdgeColoring_hypercubeEmbEdgeColoring (thetaLayerBoolEmb q)

end ThetaPartiteAndNiceColoring

end Papers.arxiv_2308_11366
