module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sanand Amita Dilip, Chirayu D. Athalye,
   "Structural Controllability of Bilinear Systems on $\mathbb{SE(n)}$", arXiv:2310.00589,
   https://arxiv.org/abs/2310.00589, DOI: https://doi.org/10.1007/s00498-026-00442-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2310_00589.PatternSE

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Pattern Graphs, Solid/Broken Transitive Closures, and Derived-Distribution Duality on `se(n)`

This module formalizes canonical subspaces of $\mathfrak{se}(n)$, the undirected pattern graph
$\mathcal{G}(\mathcal{B}_\Lambda)$ decomposed into solid rotation edges $\mathcal{E}_s$ and broken
translation edges $\mathcal{E}_b$, the two-sorted transitive closure $\mathcal{G}^{(l)}$ and its
simple-graph formulation, the inverse structured-subspace operator $\mathcal{B}(\mathcal{G})$, the
mutual-inverse identities $\mathcal{B} \circ \mathcal{G} = \mathrm{id}$ and
$\mathcal{G} \circ \mathcal{B} = \mathrm{id}$, the inductive equivalence between derived
distributions $\mathcal{D}^{(i)}$ and transitive closures $\mathcal{G}^{(i)}$ stabilizing at step
$n$, and the characterization of $\mathcal{G}^{(n)} = K_{n + 1}$ via connectivity of
$\mathcal{G}(\mathcal{B}_\Lambda)$ and its rotation subgraph
$\mathcal{G}(\mathcal{B}_\Lambda(1:n, 1:n))$.

## Main declarations

* `Papers.arxiv_2310_00589.IsCanonicalSESubspace`: subspaces of $\mathfrak{se}(n)$ spanned by a
  subset of the standard generator basis $\mathcal{BS}$.
* `Papers.arxiv_2310_00589.subspaceSolidEdgeSet`,
  `Papers.arxiv_2310_00589.subspaceBrokenEdgeSet`, `Papers.arxiv_2310_00589.subspaceGraph`,
  `Papers.arxiv_2310_00589.patternGraph`, `Papers.arxiv_2310_00589.patternRotationGraph`:
  solid/broken edge sets, associated undirected simple graph $\mathcal{G}(\mathcal{B}_\Lambda)$,
  and top-left rotation subgraph on $\mathrm{Fin}\, n$.
* `Papers.arxiv_2310_00589.SESolidBrokenGraph`,
  `Papers.arxiv_2310_00589.solidBrokenClosureStep`,
  `Papers.arxiv_2310_00589.literalTransitiveClosureStep`,
  `Papers.arxiv_2310_00589.literalTransitiveClosureStep_deletes_solid_edge_se2`,
  `Papers.arxiv_2310_00589.seTransitiveClosureStep`,
  `Papers.arxiv_2310_00589.patternTransitiveClosureIter`,
  `Papers.arxiv_2310_00589.patternTransitiveClosure`: two-sorted solid/broken closure steps and
  equivalent `SimpleGraph` transitive closures $\mathcal{G}^{(l)}$ and $\mathcal{G}^{(n)}$.
* `Papers.arxiv_2310_00589.graphPattern`, `Papers.arxiv_2310_00589.graphSubspace`,
  `Papers.arxiv_2310_00589.graphMatrixSubspace`: structured subspace $\mathcal{B}(\mathcal{G})$
  associated to a graph on $\mathrm{Fin}(n + 1)$ and its matrix-space formulation.
* `Papers.arxiv_2310_00589.graphSubspace_subspaceGraph_eq`,
  `Papers.arxiv_2310_00589.subspaceGraph_graphSubspace`,
  `Papers.arxiv_2310_00589.subspaceGraph_derivedDistribution_patternSubspace`,
  `Papers.arxiv_2310_00589.graphSubspace_patternTransitiveClosureIter`,
  `Papers.arxiv_2310_00589.derivedDistribution_patternSubspace_eq_derivedLieClosure`,
  `Papers.arxiv_2310_00589.lieSpan_patternSubspace_eq_top_iff`,
  `Papers.arxiv_2310_00589.patternTransitiveClosure_eq_top_iff_connected`.

## Source correspondence

Formalized from `struct_ctrl_bilinear1.tex` (`arXiv:2310.00589`):
* Section 2.4: `subspaceSolidEdgeSet`, `subspaceBrokenEdgeSet`,
  `patternSolidEdgeSet`, `patternBrokenEdgeSet`, `subspaceGraph`, `patternGraph`,
  `subspaceRotationGraph`, `patternRotationGraph`.
* Section 2.4: `SESolidBrokenGraph`, `solidBrokenClosureStep`,
  `literalTransitiveClosureStep`, `literalTransitiveClosureStep_deletes_solid_edge_se2`,
  `solidBrokenClosureIter`, `seTransitiveClosureStep`, `seTransitiveClosureIter`,
  `patternTransitiveClosureIter`, `patternTransitiveClosure`.
* Section 2.4, Footnote 3 & `\label{eq:subspace-B}`: `IsCanonicalSESubspace`, `graphPattern`,
  `graphSubspace`, `graphMatrixSubspace`.
* Section 3 (`\label{thm:s-controllability}`, `(ii) ↔ (iii)`):
  `seTransitiveClosureIter_eq_top_iff_connected`,
  `patternTransitiveClosure_eq_top_iff_connected`.
* Appendix:
  `graphSubspace_subspaceGraph_eq`, `subspaceGraph_graphSubspace`,
  `subspaceGraph_derivedDistribution_patternSubspace`,
  `graphSubspace_patternTransitiveClosureIter`,
  `derivedDistribution_patternSubspace_eq_derivedLieClosure`.

## Formalization Notes

1. In `\label{def:transitive-closure}`, the third `elseif` branch writes $(i, k) \notin
   \mathcal{E}^{(l)}$ when $(i, j), (j, k) \in \mathcal{E}_b^{(l - 1)}$; as witnessed on
   $\mathrm{SE}(2)$ by `literalTransitiveClosureStep_deletes_solid_edge_se2`, reading this
   literally deletes preexisting solid edges `(0, 1)`. As confirmed by Figure 1 and the proof of
   `\label{lem:core-lemma}`, each closure step retains
   $\mathcal{E}^{(l - 1)} \subseteq \mathcal{E}^{(l)}$ (`solidBrokenClosureStep`) while a pair of
   broken edges incident at vertex $n + 1$ contributes no newly generated edge $(i, k)$.
-/

public section

namespace Papers.arxiv_2310_00589

open Matrix LieAlgebra.SpecialEuclidean PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Canonical subspaces of `se(n)` -/

section CanonicalSubspace

variable {n : ℕ}

/-- A linear subspace `D ≤ se n` is canonical if it is spanned by a subset of `seBasis n`. -/
def IsCanonicalSESubspace (D : Submodule ℝ (se n)) : Prop :=
  ∃ S : Set (SEBasisIdx n), D = Submodule.span ℝ (seBasis n '' S)

theorem isCanonicalSESubspace_def (D : Submodule ℝ (se n)) :
    IsCanonicalSESubspace D ↔
      ∃ S : Set (SEBasisIdx n), D = Submodule.span ℝ (seBasis n '' S) := by
  rfl

/-- Every pattern subspace `patternSubspace Λ` is a canonical subspace of `se n`. -/
theorem isCanonicalSESubspace_patternSubspace (Λ : SEPattern n) :
    IsCanonicalSESubspace (patternSubspace Λ) :=
  ⟨{idx | seBasisEntry idx ∈ Λ}, patternSubspace_eq_span_seBasis Λ⟩

/-- A subspace of `se n` is canonical iff it equals `patternSubspace Λ` for an upper pattern
`Λ`. -/
theorem isCanonicalSESubspace_iff_exists_upperSEPattern {D : Submodule ℝ (se n)} :
    IsCanonicalSESubspace D ↔ ∃ Λ : SEPattern n, IsUpperSEPattern Λ ∧ D = patternSubspace Λ := by
  refine ⟨?_, fun ⟨Λ, _, hD⟩ ↦ hD ▸ isCanonicalSESubspace_patternSubspace Λ⟩
  rintro ⟨S, rfl⟩
  classical
  let Λ : SEPattern n := (Finset.univ.filter fun idx : SEBasisIdx n ↦ idx ∈ S).image seBasisEntry
  have hupper : IsUpperSEPattern Λ := isUpperSEPattern_iff_castSucc_lt.mpr fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨idx, _, rfl⟩
    exact castSucc_fst_lt_snd_seBasisEntry idx
  have hset : {idx : SEBasisIdx n | seBasisEntry idx ∈ Λ} = S := by
    ext idx; simp [Λ, seBasisEntry_injective.eq_iff]
  exact ⟨Λ, hupper, by rw [patternSubspace_eq_span_seBasis, hset]⟩

end CanonicalSubspace

/-! ### Solid/broken edge sets and undirected pattern graphs -/

section PatternGraph

variable {n : ℕ}

/-- Solid rotation edges `{s(i.castSucc, j.castSucc) | i < j ∧ seRotGenLie i j ∈ D}` of `D`. -/
def subspaceSolidEdgeSet (D : Submodule ℝ (se n)) : Set (Sym2 (Fin (n + 1))) :=
  {e | ∃ i j : Fin n, i < j ∧ seRotGenLie i j ∈ D ∧ s(i.castSucc, j.castSucc) = e}

theorem subspaceSolidEdgeSet_def (D : Submodule ℝ (se n)) :
    subspaceSolidEdgeSet D =
      {e | ∃ i j : Fin n, i < j ∧ seRotGenLie i j ∈ D ∧ s(i.castSucc, j.castSucc) = e} := by rfl

@[grind =]
theorem mem_subspaceSolidEdgeSet_iff {D : Submodule ℝ (se n)} {e : Sym2 (Fin (n + 1))} :
    e ∈ subspaceSolidEdgeSet D ↔
      ∃ i j : Fin n, i < j ∧ seRotGenLie i j ∈ D ∧ s(i.castSucc, j.castSucc) = e := by rfl

/-- Broken translation edges `{s(k.castSucc, Fin.last n) | seTransGenLie k ∈ D}` of `D`. -/
def subspaceBrokenEdgeSet (D : Submodule ℝ (se n)) : Set (Sym2 (Fin (n + 1))) :=
  {e | ∃ k : Fin n, seTransGenLie k ∈ D ∧ s(k.castSucc, Fin.last n) = e}

theorem subspaceBrokenEdgeSet_def (D : Submodule ℝ (se n)) :
    subspaceBrokenEdgeSet D =
      {e | ∃ k : Fin n, seTransGenLie k ∈ D ∧ s(k.castSucc, Fin.last n) = e} := by rfl

@[grind =]
theorem mem_subspaceBrokenEdgeSet_iff {D : Submodule ℝ (se n)} {e : Sym2 (Fin (n + 1))} :
    e ∈ subspaceBrokenEdgeSet D ↔
      ∃ k : Fin n, seTransGenLie k ∈ D ∧ s(k.castSucc, Fin.last n) = e := by rfl

/-- Solid edge set `E_s` associated to a pattern `Λ : SEPattern n`. -/
noncomputable def patternSolidEdgeSet (Λ : SEPattern n) : Set (Sym2 (Fin (n + 1))) :=
  subspaceSolidEdgeSet (patternSubspace Λ)

theorem patternSolidEdgeSet_def (Λ : SEPattern n) :
    patternSolidEdgeSet Λ = subspaceSolidEdgeSet (patternSubspace Λ) := by rfl

/-- Broken edge set `E_b` associated to a pattern `Λ : SEPattern n`. -/
noncomputable def patternBrokenEdgeSet (Λ : SEPattern n) : Set (Sym2 (Fin (n + 1))) :=
  subspaceBrokenEdgeSet (patternSubspace Λ)

theorem patternBrokenEdgeSet_def (Λ : SEPattern n) :
    patternBrokenEdgeSet Λ = subspaceBrokenEdgeSet (patternSubspace Λ) := by rfl

/-- Solid and broken edge sets of any subspace `D ≤ se n` are disjoint. -/
theorem disjoint_subspaceSolidEdgeSet_subspaceBrokenEdgeSet (D : Submodule ℝ (se n)) :
    Disjoint (subspaceSolidEdgeSet D) (subspaceBrokenEdgeSet D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, j, _, _, rfl⟩ ⟨k, _, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, hlast⟩ | ⟨_, hlast⟩ <;>
    exact Fin.castSucc_ne_last _ hlast.symm

/-- Solid and broken edge sets of any pattern `Λ : SEPattern n` are disjoint. -/
theorem disjoint_patternSolidEdgeSet_patternBrokenEdgeSet (Λ : SEPattern n) :
    Disjoint (patternSolidEdgeSet Λ) (patternBrokenEdgeSet Λ) :=
  disjoint_subspaceSolidEdgeSet_subspaceBrokenEdgeSet (patternSubspace Λ)

private lemma seRotGenLie_mem_comm {D : Submodule ℝ (se n)} {i j : Fin n} :
    seRotGenLie i j ∈ D ↔ seRotGenLie j i ∈ D := by
  rw [seRotGenLie_swap, Submodule.neg_mem_iff]

@[simp]
theorem castSucc_mem_subspaceSolidEdgeSet_iff {D : Submodule ℝ (se n)} {i j : Fin n} :
    s(i.castSucc, j.castSucc) ∈ subspaceSolidEdgeSet D ↔ i ≠ j ∧ seRotGenLie i j ∈ D := by
  refine ⟨?_, fun ⟨hne, hmem⟩ ↦ ?_⟩
  · rintro ⟨a, b, hab, hmem, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      cases Fin.castSucc_inj.mp ha <;> cases Fin.castSucc_inj.mp hb
    · exact ⟨ne_of_lt hab, hmem⟩
    · exact ⟨(ne_of_lt hab).symm, seRotGenLie_mem_comm.mp hmem⟩
  · rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, hmem, rfl⟩
    · exact ⟨j, i, hji, seRotGenLie_mem_comm.mp hmem, Sym2.eq_swap⟩

@[simp]
theorem castSucc_last_mem_subspaceBrokenEdgeSet_iff {D : Submodule ℝ (se n)} {k : Fin n} :
    s(k.castSucc, Fin.last n) ∈ subspaceBrokenEdgeSet D ↔ seTransGenLie k ∈ D := by
  refine ⟨?_, fun h ↦ ⟨k, h, rfl⟩⟩
  rintro ⟨m, hm, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨hk, _⟩ | ⟨hlast, _⟩
  · exact Fin.castSucc_inj.mp hk ▸ hm
  · exact (Fin.castSucc_ne_last m hlast).elim

@[simp]
theorem castSucc_mem_patternSolidEdgeSet_iff {Λ : SEPattern n} {i j : Fin n} :
    s(i.castSucc, j.castSucc) ∈ patternSolidEdgeSet Λ ↔
      (i < j ∧ (i, j.castSucc) ∈ Λ) ∨ (j < i ∧ (j, i.castSucc) ∈ Λ) := by
  rw [patternSolidEdgeSet_def, castSucc_mem_subspaceSolidEdgeSet_iff]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, ne_of_lt hij, asymm hij, seRotGenLie_mem_patternSubspace_iff hij]
  · simp
  · rw [seRotGenLie_mem_comm, seRotGenLie_mem_patternSubspace_iff hji]
    simp [hji, (ne_of_lt hji).symm, asymm hji]

theorem castSucc_mem_patternSolidEdgeSet_iff_of_lt {Λ : SEPattern n} {i j : Fin n} (hij : i < j) :
    s(i.castSucc, j.castSucc) ∈ patternSolidEdgeSet Λ ↔ (i, j.castSucc) ∈ Λ := by
  simp [hij, asymm hij]

@[simp]
theorem castSucc_last_mem_patternBrokenEdgeSet_iff {Λ : SEPattern n} {k : Fin n} :
    s(k.castSucc, Fin.last n) ∈ patternBrokenEdgeSet Λ ↔ (k, Fin.last n) ∈ Λ := by
  rw [patternBrokenEdgeSet_def, castSucc_last_mem_subspaceBrokenEdgeSet_iff,
    seTransGenLie_mem_patternSubspace_iff]

/-- Undirected simple graph on `Fin (n + 1)` associated to a subspace `D ≤ se n`. -/
def subspaceGraph (D : Submodule ℝ (se n)) : SimpleGraph (Fin (n + 1)) :=
  SimpleGraph.fromEdgeSet (subspaceSolidEdgeSet D ∪ subspaceBrokenEdgeSet D)

theorem subspaceGraph_def (D : Submodule ℝ (se n)) :
    subspaceGraph D =
      SimpleGraph.fromEdgeSet (subspaceSolidEdgeSet D ∪ subspaceBrokenEdgeSet D) := by rfl

/-- Undirected simple graph `G(B_Λ)` on `Fin (n + 1)` associated to `Λ : SEPattern n`. -/
noncomputable def patternGraph (Λ : SEPattern n) : SimpleGraph (Fin (n + 1)) :=
  subspaceGraph (patternSubspace Λ)

theorem patternGraph_def (Λ : SEPattern n) :
    patternGraph Λ = subspaceGraph (patternSubspace Λ) := by rfl

@[simp]
theorem edgeSet_subspaceGraph (D : Submodule ℝ (se n)) :
    (subspaceGraph D).edgeSet = subspaceSolidEdgeSet D ∪ subspaceBrokenEdgeSet D := by
  ext e
  rw [subspaceGraph_def, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine and_iff_left_iff_imp.mpr fun he hdiag ↦ ?_
  rcases he with ⟨i, j, hij, _, rfl⟩ | ⟨k, _, rfl⟩
  · exact ne_of_lt hij (Fin.castSucc_inj.mp (Sym2.mk_isDiag_iff.mp hdiag))
  · exact Fin.castSucc_ne_last k (Sym2.mk_isDiag_iff.mp hdiag)

@[simp]
theorem edgeSet_patternGraph (Λ : SEPattern n) :
    (patternGraph Λ).edgeSet = patternSolidEdgeSet Λ ∪ patternBrokenEdgeSet Λ :=
  edgeSet_subspaceGraph (patternSubspace Λ)

@[simp]
theorem subspaceGraph_adj_castSucc_castSucc {D : Submodule ℝ (se n)} {i j : Fin n} :
    (subspaceGraph D).Adj i.castSucc j.castSucc ↔ i ≠ j ∧ seRotGenLie i j ∈ D := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_subspaceGraph, Set.mem_union,
    castSucc_mem_subspaceSolidEdgeSet_iff]
  refine or_iff_left fun ⟨k, _, heq⟩ ↦ ?_
  rcases Sym2.eq_iff.mp heq with ⟨_, hlast⟩ | ⟨_, hlast⟩ <;>
    exact Fin.castSucc_ne_last _ hlast.symm

@[simp]
theorem subspaceGraph_adj_castSucc_last {D : Submodule ℝ (se n)} {k : Fin n} :
    (subspaceGraph D).Adj k.castSucc (Fin.last n) ↔ seTransGenLie k ∈ D := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_subspaceGraph, Set.mem_union,
    castSucc_last_mem_subspaceBrokenEdgeSet_iff]
  refine or_iff_right fun ⟨i, j, _, _, heq⟩ ↦ ?_
  rcases Sym2.eq_iff.mp heq with ⟨_, hlast⟩ | ⟨hlast, _⟩ <;>
    exact Fin.castSucc_ne_last _ hlast

@[simp]
theorem subspaceGraph_adj_last_castSucc {D : Submodule ℝ (se n)} {k : Fin n} :
    (subspaceGraph D).Adj (Fin.last n) k.castSucc ↔ seTransGenLie k ∈ D := by
  rw [SimpleGraph.adj_comm, subspaceGraph_adj_castSucc_last]

@[simp]
theorem patternGraph_adj_castSucc_castSucc {Λ : SEPattern n} {i j : Fin n} :
    (patternGraph Λ).Adj i.castSucc j.castSucc ↔
      (i < j ∧ (i, j.castSucc) ∈ Λ) ∨ (j < i ∧ (j, i.castSucc) ∈ Λ) := by
  rw [patternGraph_def, subspaceGraph_adj_castSucc_castSucc,
    ← castSucc_mem_subspaceSolidEdgeSet_iff, ← patternSolidEdgeSet_def,
    castSucc_mem_patternSolidEdgeSet_iff]

@[simp]
theorem patternGraph_adj_castSucc_last {Λ : SEPattern n} {k : Fin n} :
    (patternGraph Λ).Adj k.castSucc (Fin.last n) ↔ (k, Fin.last n) ∈ Λ := by
  rw [patternGraph_def, subspaceGraph_adj_castSucc_last, seTransGenLie_mem_patternSubspace_iff]

@[simp]
theorem patternGraph_adj_last_castSucc {Λ : SEPattern n} {k : Fin n} :
    (patternGraph Λ).Adj (Fin.last n) k.castSucc ↔ (k, Fin.last n) ∈ Λ := by
  rw [SimpleGraph.adj_comm, patternGraph_adj_castSucc_last]

@[simp]
theorem patternGraph_upperSEPattern (Λ : SEPattern n) :
    patternGraph (upperSEPattern Λ) = patternGraph Λ := by
  rw [patternGraph_def, patternSubspace_upperSEPattern, ← patternGraph_def]

/-- Top-left `n × n` rotation subgraph on `Fin n` induced from `subspaceGraph D`. -/
def subspaceRotationGraph (D : Submodule ℝ (se n)) : SimpleGraph (Fin n) :=
  (subspaceGraph D).comap Fin.castSucc

theorem subspaceRotationGraph_def (D : Submodule ℝ (se n)) :
    subspaceRotationGraph D = (subspaceGraph D).comap Fin.castSucc := by rfl

@[simp]
theorem subspaceRotationGraph_adj {D : Submodule ℝ (se n)} {i j : Fin n} :
    (subspaceRotationGraph D).Adj i j ↔ i ≠ j ∧ seRotGenLie i j ∈ D := by
  rw [subspaceRotationGraph_def, SimpleGraph.comap_adj, subspaceGraph_adj_castSucc_castSucc]

/-- Top-left `n × n` rotation subgraph `G(B_Λ(1:n, 1:n))` on `Fin n` induced from
`patternGraph Λ`. -/
noncomputable def patternRotationGraph (Λ : SEPattern n) : SimpleGraph (Fin n) :=
  (patternGraph Λ).comap Fin.castSucc

theorem patternRotationGraph_def (Λ : SEPattern n) :
    patternRotationGraph Λ = (patternGraph Λ).comap Fin.castSucc := by rfl

@[simp]
theorem patternRotationGraph_adj {Λ : SEPattern n} {i j : Fin n} :
    (patternRotationGraph Λ).Adj i j ↔ (patternGraph Λ).Adj i.castSucc j.castSucc := by rfl

@[simp]
theorem patternRotationGraph_upperSEPattern (Λ : SEPattern n) :
    patternRotationGraph (upperSEPattern Λ) = patternRotationGraph Λ := by
  rw [patternRotationGraph_def, patternGraph_upperSEPattern, ← patternRotationGraph_def]

end PatternGraph

/-! ### Solid/broken transitive closures on `Fin (n + 1)` -/

section TransitiveClosure

variable {n : ℕ}

/-- Two-sorted edge-set representation `(solid, broken)` of a graph on `Fin (n + 1)`. -/
@[ext]
structure SESolidBrokenGraph (n : ℕ) where
  /-- Solid edges corresponding to infinitesimal rotations among `{0, ..., n - 1}`. -/
  solid : Set (Sym2 (Fin (n + 1)))
  /-- Broken edges corresponding to infinitesimal translations incident to `Fin.last n`. -/
  broken : Set (Sym2 (Fin (n + 1)))

/-- Two-sorted solid/broken edge pair associated to `D ≤ se n`. -/
def subspaceSolidBrokenGraph (D : Submodule ℝ (se n)) : SESolidBrokenGraph n :=
  ⟨subspaceSolidEdgeSet D, subspaceBrokenEdgeSet D⟩

@[simp]
theorem solid_subspaceSolidBrokenGraph (D : Submodule ℝ (se n)) :
    (subspaceSolidBrokenGraph D).solid = subspaceSolidEdgeSet D := by rfl

@[simp]
theorem broken_subspaceSolidBrokenGraph (D : Submodule ℝ (se n)) :
    (subspaceSolidBrokenGraph D).broken = subspaceBrokenEdgeSet D := by rfl

/-- Two-sorted solid/broken edge pair `(E_s, E_b)` associated to `Λ : SEPattern n`. -/
noncomputable def patternSolidBrokenGraph (Λ : SEPattern n) : SESolidBrokenGraph n :=
  subspaceSolidBrokenGraph (patternSubspace Λ)

@[simp]
theorem solid_patternSolidBrokenGraph (Λ : SEPattern n) :
    (patternSolidBrokenGraph Λ).solid = patternSolidEdgeSet Λ := by rfl

@[simp]
theorem broken_patternSolidBrokenGraph (Λ : SEPattern n) :
    (patternSolidBrokenGraph Λ).broken = patternBrokenEdgeSet Λ := by rfl

/-- One-step two-sorted solid/broken transitive closure: solid+solid adds a solid edge,
solid+broken adds a broken edge, and broken+broken adds no new edge. -/
def solidBrokenClosureStep (E : SESolidBrokenGraph n) : SESolidBrokenGraph n where
  solid := E.solid ∪
    {e | ∃ a b c : Fin (n + 1), a ≠ c ∧ s(a, b) ∈ E.solid ∧ s(b, c) ∈ E.solid ∧ s(a, c) = e}
  broken := E.broken ∪
    {e | ∃ a b c : Fin (n + 1), a ≠ c ∧
      ((s(a, b) ∈ E.solid ∧ s(b, c) ∈ E.broken) ∨
        (s(a, b) ∈ E.broken ∧ s(b, c) ∈ E.solid)) ∧ s(a, c) = e}

theorem solid_solidBrokenClosureStep (E : SESolidBrokenGraph n) :
    (solidBrokenClosureStep E).solid =
      E.solid ∪ {e | ∃ a b c : Fin (n + 1), a ≠ c ∧ s(a, b) ∈ E.solid ∧
        s(b, c) ∈ E.solid ∧ s(a, c) = e} := by rfl

theorem broken_solidBrokenClosureStep (E : SESolidBrokenGraph n) :
    (solidBrokenClosureStep E).broken =
      E.broken ∪ {e | ∃ a b c : Fin (n + 1), a ≠ c ∧
        ((s(a, b) ∈ E.solid ∧ s(b, c) ∈ E.broken) ∨
          (s(a, b) ∈ E.broken ∧ s(b, c) ∈ E.solid)) ∧ s(a, c) = e} := by rfl

/-- Literal transcription of one closure iteration from `\label{def:transitive-closure}`
(`struct_ctrl_bilinear1.tex:396`), where the third `elseif` branch imposes `(i, k) ∉ E^{(l)}`
whenever `(i, j), (j, k) ∈ E_b^{(l - 1)}`. -/
def literalTransitiveClosureStep (E : SESolidBrokenGraph n) : SESolidBrokenGraph n where
  solid := (solidBrokenClosureStep E).solid \
    {e | ∃ a b c : Fin (n + 1), a ≠ c ∧ s(a, b) ∈ E.broken ∧ s(b, c) ∈ E.broken ∧ s(a, c) = e}
  broken := (solidBrokenClosureStep E).broken \
    {e | ∃ a b c : Fin (n + 1), a ≠ c ∧ s(a, b) ∈ E.broken ∧ s(b, c) ∈ E.broken ∧ s(a, c) = e}

/-- Iterated two-sorted solid/broken closure `E^{(l)}`. -/
def solidBrokenClosureIter (E : SESolidBrokenGraph n) : ℕ → SESolidBrokenGraph n
  | 0 => E
  | l + 1 => solidBrokenClosureStep (solidBrokenClosureIter E l)

@[simp]
theorem solidBrokenClosureIter_zero (E : SESolidBrokenGraph n) :
    solidBrokenClosureIter E 0 = E := by rfl

@[simp]
theorem solidBrokenClosureIter_succ (E : SESolidBrokenGraph n) (l : ℕ) :
    solidBrokenClosureIter E (l + 1) = solidBrokenClosureStep (solidBrokenClosureIter E l) := by
  rfl

/-- Solid edges of `G : SimpleGraph (Fin (n + 1))` among `castSucc` vertices. -/
def graphSolidEdgeSet (G : SimpleGraph (Fin (n + 1))) : Set (Sym2 (Fin (n + 1))) :=
  {e | ∃ i j : Fin n, G.Adj i.castSucc j.castSucc ∧ s(i.castSucc, j.castSucc) = e}

theorem graphSolidEdgeSet_def (G : SimpleGraph (Fin (n + 1))) :
    graphSolidEdgeSet G =
      {e | ∃ i j : Fin n, G.Adj i.castSucc j.castSucc ∧ s(i.castSucc, j.castSucc) = e} := by rfl

/-- Broken edges of `G : SimpleGraph (Fin (n + 1))` incident to `Fin.last n`. -/
def graphBrokenEdgeSet (G : SimpleGraph (Fin (n + 1))) : Set (Sym2 (Fin (n + 1))) :=
  {e | ∃ k : Fin n, G.Adj k.castSucc (Fin.last n) ∧ s(k.castSucc, Fin.last n) = e}

theorem graphBrokenEdgeSet_def (G : SimpleGraph (Fin (n + 1))) :
    graphBrokenEdgeSet G =
      {e | ∃ k : Fin n, G.Adj k.castSucc (Fin.last n) ∧ s(k.castSucc, Fin.last n) = e} := by rfl

private lemma mem_graphSolidEdgeSet_iff {G : SimpleGraph (Fin (n + 1))} {u v : Fin (n + 1)} :
    s(u, v) ∈ graphSolidEdgeSet G ↔
      ∃ i j : Fin n, u = i.castSucc ∧ v = j.castSucc ∧ G.Adj i.castSucc j.castSucc := by
  refine ⟨?_, fun ⟨i, j, hu, hv, hij⟩ ↦ hu ▸ hv ▸ ⟨i, j, hij, rfl⟩⟩
  rintro ⟨a, b, hab, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, b, rfl, rfl, hab⟩
  · exact ⟨b, a, rfl, rfl, hab.symm⟩

private lemma mem_graphBrokenEdgeSet_iff {G : SimpleGraph (Fin (n + 1))} {u v : Fin (n + 1)} :
    s(u, v) ∈ graphBrokenEdgeSet G ↔
      (∃ k : Fin n, u = k.castSucc ∧ v = Fin.last n ∧ G.Adj k.castSucc (Fin.last n)) ∨
        (∃ k : Fin n, u = Fin.last n ∧ v = k.castSucc ∧ G.Adj k.castSucc (Fin.last n)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨k, rfl, rfl, hk⟩
    · exact Or.inr ⟨k, rfl, rfl, hk⟩
  · rintro (⟨k, rfl, rfl, hk⟩ | ⟨k, rfl, rfl, hk⟩)
    · exact ⟨k, hk, rfl⟩
    · exact ⟨k, hk, Sym2.eq_swap⟩

@[simp]
theorem graphSolidEdgeSet_subspaceGraph (D : Submodule ℝ (se n)) :
    graphSolidEdgeSet (subspaceGraph D) = subspaceSolidEdgeSet D := by
  ext e; refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hadj, rfl⟩
    exact castSucc_mem_subspaceSolidEdgeSet_iff.mpr (subspaceGraph_adj_castSucc_castSucc.mp hadj)
  · rintro ⟨i, j, hij, hmem, rfl⟩
    exact ⟨i, j, subspaceGraph_adj_castSucc_castSucc.mpr ⟨ne_of_lt hij, hmem⟩, rfl⟩

@[simp]
theorem graphBrokenEdgeSet_subspaceGraph (D : Submodule ℝ (se n)) :
    graphBrokenEdgeSet (subspaceGraph D) = subspaceBrokenEdgeSet D := by
  ext e; simp [graphBrokenEdgeSet, mem_subspaceBrokenEdgeSet_iff]

theorem graphSolidEdgeSet_union_graphBrokenEdgeSet (G : SimpleGraph (Fin (n + 1))) :
    graphSolidEdgeSet G ∪ graphBrokenEdgeSet G = G.edgeSet := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [Set.mem_union, mem_graphSolidEdgeSet_iff, mem_graphBrokenEdgeSet_iff,
    SimpleGraph.mem_edgeSet]
  cases u using Fin.lastCases <;> cases v using Fin.lastCases <;>
    simp [Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm, SimpleGraph.adj_comm]

/-- One-step `se(n)` transitive closure on `SimpleGraph (Fin (n + 1))` via intermediate rotation
vertices `j.castSucc` (`j : Fin n`). -/
def seTransitiveClosureStep (G : SimpleGraph (Fin (n + 1))) : SimpleGraph (Fin (n + 1)) where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨ ∃ j : Fin n, G.Adj u j.castSucc ∧ G.Adj j.castSucc v)
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, h | ⟨j, h₁, h₂⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨j, h₂.symm, h₁.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem seTransitiveClosureStep_adj {G : SimpleGraph (Fin (n + 1))} {u v : Fin (n + 1)} :
    (seTransitiveClosureStep G).Adj u v ↔
      u ≠ v ∧ (G.Adj u v ∨ ∃ j : Fin n, G.Adj u j.castSucc ∧ G.Adj j.castSucc v) := by rfl

theorem le_seTransitiveClosureStep (G : SimpleGraph (Fin (n + 1))) :
    G ≤ seTransitiveClosureStep G :=
  fun _ _ h ↦ ⟨G.ne_of_adj h, Or.inl h⟩

/-- Equivalence of `solidBrokenClosureStep` with `seTransitiveClosureStep` on any graph `G`. -/
theorem solidBrokenClosureStep_graphEdgeSets (G : SimpleGraph (Fin (n + 1))) :
    solidBrokenClosureStep ⟨graphSolidEdgeSet G, graphBrokenEdgeSet G⟩ =
      ⟨graphSolidEdgeSet (seTransitiveClosureStep G),
        graphBrokenEdgeSet (seTransitiveClosureStep G)⟩ := by
  ext e
  · refine ⟨?_, ?_⟩
    · rintro (⟨i, j, hij, rfl⟩ | ⟨a, b, c, hac, hab, hbc, rfl⟩)
      · exact ⟨i, j, le_seTransitiveClosureStep G hij, rfl⟩
      · rcases mem_graphSolidEdgeSet_iff.mp hab with ⟨i, j, rfl, rfl, hij⟩
        rcases mem_graphSolidEdgeSet_iff.mp hbc with ⟨j', k, hj, rfl, hjk⟩
        cases Fin.castSucc_inj.mp hj
        exact ⟨i, k, ⟨hac, Or.inr ⟨j, hij, hjk⟩⟩, rfl⟩
    · rintro ⟨i, k, ⟨hik, h | ⟨j, hij, hjk⟩⟩, rfl⟩
      · exact Or.inl ⟨i, k, h, rfl⟩
      · exact Or.inr ⟨i.castSucc, j.castSucc, k.castSucc, hik,
          ⟨i, j, hij, rfl⟩, ⟨j, k, hjk, rfl⟩, rfl⟩
  · refine ⟨?_, ?_⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨a, b, c, _, (⟨hab, hbc⟩ | ⟨hab, hbc⟩), rfl⟩)
      · exact ⟨k, le_seTransitiveClosureStep G hk, rfl⟩
      · rcases mem_graphSolidEdgeSet_iff.mp hab with ⟨i, j, rfl, rfl, hij⟩
        rcases mem_graphBrokenEdgeSet_iff.mp hbc with ⟨m, hm, rfl, hml⟩ | ⟨_, hlast, _, _⟩
        · cases Fin.castSucc_inj.mp hm
          exact ⟨i, ⟨Fin.castSucc_ne_last i, Or.inr ⟨j, hij, hml⟩⟩, rfl⟩
        · exact (Fin.castSucc_ne_last j hlast).elim
      · rcases mem_graphSolidEdgeSet_iff.mp hbc with ⟨j, k, rfl, rfl, hjk⟩
        rcases mem_graphBrokenEdgeSet_iff.mp hab with ⟨_, _, hlast, _⟩ | ⟨m, rfl, hm, hml⟩
        · exact (Fin.castSucc_ne_last j hlast).elim
        · cases Fin.castSucc_inj.mp hm
          rw [Sym2.eq_swap]
          exact ⟨k, ⟨Fin.castSucc_ne_last k, Or.inr ⟨j, hjk.symm, hml⟩⟩, rfl⟩
    · rintro ⟨k, ⟨_, h | ⟨j, hkj, hjl⟩⟩, rfl⟩
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr ⟨k.castSucc, j.castSucc, Fin.last n, Fin.castSucc_ne_last k,
          Or.inl ⟨⟨k, j, hkj, rfl⟩, ⟨j, hjl, rfl⟩⟩, rfl⟩

/-- Iterated `se(n)` transitive closure `G^{(l)}` on `SimpleGraph (Fin (n + 1))`. -/
def seTransitiveClosureIter (G : SimpleGraph (Fin (n + 1))) : ℕ → SimpleGraph (Fin (n + 1))
  | 0 => G
  | l + 1 => seTransitiveClosureStep (seTransitiveClosureIter G l)

@[simp]
theorem seTransitiveClosureIter_zero (G : SimpleGraph (Fin (n + 1))) :
    seTransitiveClosureIter G 0 = G := by rfl

@[simp]
theorem seTransitiveClosureIter_succ (G : SimpleGraph (Fin (n + 1))) (l : ℕ) :
    seTransitiveClosureIter G (l + 1) =
      seTransitiveClosureStep (seTransitiveClosureIter G l) := by
  rfl

theorem seTransitiveClosureIter_mono (G : SimpleGraph (Fin (n + 1))) :
    Monotone (seTransitiveClosureIter G) :=
  monotone_nat_of_le_succ fun l ↦ le_seTransitiveClosureStep (seTransitiveClosureIter G l)

/-- The `l`-th transitive closure `G^{(l)}` of `patternGraph Λ`. -/
noncomputable def patternTransitiveClosureIter (Λ : SEPattern n) (l : ℕ) :
    SimpleGraph (Fin (n + 1)) :=
  seTransitiveClosureIter (patternGraph Λ) l

theorem patternTransitiveClosureIter_def (Λ : SEPattern n) (l : ℕ) :
    patternTransitiveClosureIter Λ l = seTransitiveClosureIter (patternGraph Λ) l := by rfl

@[simp]
theorem patternTransitiveClosureIter_zero (Λ : SEPattern n) :
    patternTransitiveClosureIter Λ 0 = patternGraph Λ := by rfl

@[simp]
theorem patternTransitiveClosureIter_succ (Λ : SEPattern n) (l : ℕ) :
    patternTransitiveClosureIter Λ (l + 1) =
      seTransitiveClosureStep (patternTransitiveClosureIter Λ l) := by rfl

/-- The transitive closure `G^{(n)}` of `patternGraph Λ`. -/
noncomputable def patternTransitiveClosure (Λ : SEPattern n) : SimpleGraph (Fin (n + 1)) :=
  patternTransitiveClosureIter Λ n

theorem patternTransitiveClosure_def (Λ : SEPattern n) :
    patternTransitiveClosure Λ = patternTransitiveClosureIter Λ n := by rfl

/-- `solidBrokenClosureIter` tracks the solid and broken edge sets of
`patternTransitiveClosureIter` at every step `l`. -/
theorem solidBrokenClosureIter_patternSolidBrokenGraph (Λ : SEPattern n) (l : ℕ) :
    solidBrokenClosureIter (patternSolidBrokenGraph Λ) l =
      ⟨graphSolidEdgeSet (patternTransitiveClosureIter Λ l),
        graphBrokenEdgeSet (patternTransitiveClosureIter Λ l)⟩ := by
  induction l with
  | zero => ext e <;> simp [patternGraph_def, patternSolidEdgeSet_def, patternBrokenEdgeSet_def]
  | succ l ih =>
    rw [solidBrokenClosureIter_succ, ih, solidBrokenClosureStep_graphEdgeSets,
      patternTransitiveClosureIter_succ]

@[simp]
theorem solid_solidBrokenClosureIter_pattern (Λ : SEPattern n) (l : ℕ) :
    (solidBrokenClosureIter (patternSolidBrokenGraph Λ) l).solid =
      graphSolidEdgeSet (patternTransitiveClosureIter Λ l) :=
  congrArg SESolidBrokenGraph.solid (solidBrokenClosureIter_patternSolidBrokenGraph Λ l)

@[simp]
theorem broken_solidBrokenClosureIter_pattern (Λ : SEPattern n) (l : ℕ) :
    (solidBrokenClosureIter (patternSolidBrokenGraph Λ) l).broken =
      graphBrokenEdgeSet (patternTransitiveClosureIter Λ l) :=
  congrArg SESolidBrokenGraph.broken (solidBrokenClosureIter_patternSolidBrokenGraph Λ l)

theorem edgeSet_patternTransitiveClosureIter (Λ : SEPattern n) (l : ℕ) :
    (patternTransitiveClosureIter Λ l).edgeSet =
      (solidBrokenClosureIter (patternSolidBrokenGraph Λ) l).solid ∪
        (solidBrokenClosureIter (patternSolidBrokenGraph Λ) l).broken := by
  rw [solid_solidBrokenClosureIter_pattern, broken_solidBrokenClosureIter_pattern,
    graphSolidEdgeSet_union_graphBrokenEdgeSet]

/-- On `SE(2)` with `Λ = {(0, 1), (0, 2), (1, 2)}`, `s(0, 1)` belongs to the initial solid edge set
(and `patternGraph Λ = ⊤`, `patternTransitiveClosure Λ = ⊤`), is retained by
`solidBrokenClosureStep`, yet is deleted from both solid and broken edge sets by
`literalTransitiveClosureStep` because `s(0, 2)` and `s(2, 1)` are both broken edges. -/
theorem literalTransitiveClosureStep_deletes_solid_edge_se2 :
    let Λ : SEPattern 2 := {(0, 1), (0, 2), (1, 2)}
    let E := patternSolidBrokenGraph Λ
    s((0 : Fin 3), 1) ∈ E.solid ∧
      s((0 : Fin 3), 1) ∈ (solidBrokenClosureStep E).solid ∧
      s((0 : Fin 3), 1) ∉ (literalTransitiveClosureStep E).solid ∧
      s((0 : Fin 3), 1) ∉ (literalTransitiveClosureStep E).broken ∧
      patternGraph Λ = ⊤ ∧
      patternTransitiveClosure Λ = ⊤ := by
  intro Λ E
  have h01 : s((0 : Fin 3), 1) ∈ E.solid := by
    change s((0 : Fin 2).castSucc, (1 : Fin 2).castSucc) ∈ patternSolidEdgeSet Λ
    rw [castSucc_mem_patternSolidEdgeSet_iff]
    exact Or.inl ⟨by decide, by decide⟩
  have h02 : s((0 : Fin 3), 2) ∈ E.broken := by
    change s((0 : Fin 2).castSucc, Fin.last 2) ∈ patternBrokenEdgeSet Λ
    rw [castSucc_last_mem_patternBrokenEdgeSet_iff]
    decide
  have h21 : s((2 : Fin 3), 1) ∈ E.broken := by
    rw [Sym2.eq_swap]
    change s((1 : Fin 2).castSucc, Fin.last 2) ∈ patternBrokenEdgeSet Λ
    rw [castSucc_last_mem_patternBrokenEdgeSet_iff]
    decide
  have hkill : s((0 : Fin 3), 1) ∈
      {e | ∃ a b c : Fin 3, a ≠ c ∧ s(a, b) ∈ E.broken ∧ s(b, c) ∈ E.broken ∧ s(a, c) = e} :=
    ⟨0, 2, 1, by decide, h02, h21, rfl⟩
  have htop : patternGraph Λ = ⊤ := by
    ext u v
    rw [SimpleGraph.top_adj]
    refine ⟨SimpleGraph.ne_of_adj _, fun hne ↦ ?_⟩
    cases u using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast j =>
        rw [patternGraph_adj_last_castSucc]
        fin_cases j <;> simp [Λ]
    | cast i =>
      cases v using Fin.lastCases with
      | last =>
        rw [patternGraph_adj_castSucc_last]
        fin_cases i <;> simp [Λ]
      | cast j =>
        rw [patternGraph_adj_castSucc_castSucc]
        have hij : i ≠ j := fun h ↦ hne (congrArg Fin.castSucc h)
        fin_cases i <;> fin_cases j <;> simp_all [Λ]
  have hclo : patternTransitiveClosure Λ = ⊤ := by
    rw [patternTransitiveClosure_def, patternTransitiveClosureIter_def]
    refine top_unique ?_
    calc
      (⊤ : SimpleGraph (Fin 3)) = patternGraph Λ := htop.symm
      _ = seTransitiveClosureIter (patternGraph Λ) 0 := rfl
      _ ≤ seTransitiveClosureIter (patternGraph Λ) 2 :=
        seTransitiveClosureIter_mono _ (Nat.zero_le 2)
  exact ⟨h01, Or.inl h01, fun h ↦ h.2 hkill, fun h ↦ h.2 hkill, htop, hclo⟩

end TransitiveClosure

/-! ### Structured subspace operator `B(G)` associated to a graph -/

section GraphSubspace

variable {n : ℕ}

/-- Upper-triangular `SEPattern n` extracted from `G : SimpleGraph (Fin (n + 1))`. -/
noncomputable def graphPattern (G : SimpleGraph (Fin (n + 1))) : SEPattern n :=
  @Finset.filter (Fin n × Fin (n + 1))
    (fun p ↦ p.1.castSucc < p.2 ∧ G.Adj p.1.castSucc p.2)
    (Classical.decPred _) Finset.univ

theorem graphPattern_def (G : SimpleGraph (Fin (n + 1))) :
    graphPattern G =
      @Finset.filter (Fin n × Fin (n + 1))
        (fun p ↦ p.1.castSucc < p.2 ∧ G.Adj p.1.castSucc p.2)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_graphPattern_iff {G : SimpleGraph (Fin (n + 1))} {p : Fin n × Fin (n + 1)} :
    p ∈ graphPattern G ↔ p.1.castSucc < p.2 ∧ G.Adj p.1.castSucc p.2 := by
  simp [graphPattern]

theorem isUpperSEPattern_graphPattern (G : SimpleGraph (Fin (n + 1))) :
    IsUpperSEPattern (graphPattern G) :=
  isUpperSEPattern_iff_castSucc_lt.mpr fun _ hp ↦ (mem_graphPattern_iff.mp hp).1

theorem graphPattern_mono : Monotone (@graphPattern n) :=
  fun _ _ hG _ hp ↦ mem_graphPattern_iff.mpr
    ⟨(mem_graphPattern_iff.mp hp).1, hG (mem_graphPattern_iff.mp hp).2⟩

@[simp]
theorem graphPattern_patternGraph (Λ : SEPattern n) :
    graphPattern (patternGraph Λ) = upperSEPattern Λ := by
  ext ⟨i, v⟩
  rw [mem_graphPattern_iff, mem_upperSEPattern_iff]
  cases v using Fin.lastCases with
  | last => simp [Fin.castSucc_lt_last]
  | cast j =>
    rw [Fin.castSucc_lt_castSucc_iff, patternGraph_adj_castSucc_castSucc]
    refine ⟨?_, fun ⟨hmem, hij⟩ ↦ ⟨hij, Or.inl ⟨hij, hmem⟩⟩⟩
    rintro ⟨hij, ⟨_, hmem⟩ | ⟨hji, _⟩⟩
    · exact ⟨hmem, hij⟩
    · exact (asymm hij hji).elim

/-- Bijection between `graphPattern G` and `G.edgeSet`. -/
noncomputable def graphPatternEquivEdgeSet (G : SimpleGraph (Fin (n + 1))) :
    {p : Fin n × Fin (n + 1) // p ∈ graphPattern G} ≃ G.edgeSet := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨s(p.1.1.castSucc, p.1.2), by simp [(mem_graphPattern_iff.mp p.2).2]⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨i₁, v₁⟩, hp₁⟩ ⟨⟨i₂, v₂⟩, hp₂⟩ heq
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨hi, rfl⟩ | ⟨h₁₂, h₂₁⟩
    · cases Fin.castSucc_inj.mp hi; rfl
    · exact (lt_asymm (h₁₂ ▸ (mem_graphPattern_iff.mp hp₁).1)
        (h₂₁ ▸ (mem_graphPattern_iff.mp hp₂).1)).elim
  · rintro ⟨e, he⟩
    refine Sym2.ind (fun u v he ↦ ?_) e he
    have hadj : G.Adj u v := by simpa using he
    rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with huv | hvu
    · cases u using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last v) huv).elim
      | cast i => exact ⟨⟨(i, v), mem_graphPattern_iff.mpr ⟨huv, hadj⟩⟩, rfl⟩
    · cases v using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last u) hvu).elim
      | cast i =>
        exact ⟨⟨(i, u), mem_graphPattern_iff.mpr ⟨hvu, hadj.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩

theorem card_graphPattern_eq_natCard_edgeSet (G : SimpleGraph (Fin (n + 1))) :
    (graphPattern G).card = Nat.card G.edgeSet := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (graphPatternEquivEdgeSet G)]

theorem card_graphPattern_eq_card_edgeFinset (G : SimpleGraph (Fin (n + 1)))
    [Fintype G.edgeSet] :
    (graphPattern G).card = G.edgeFinset.card := by
  rw [card_graphPattern_eq_natCard_edgeSet, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

/-- Structured Lie-algebra subspace `B(G) ≤ se n` associated to `G`. -/
noncomputable def graphSubspace (G : SimpleGraph (Fin (n + 1))) : Submodule ℝ (se n) :=
  patternSubspace (graphPattern G)

theorem graphSubspace_def (G : SimpleGraph (Fin (n + 1))) :
    graphSubspace G = patternSubspace (graphPattern G) := by rfl

theorem isCanonicalSESubspace_graphSubspace (G : SimpleGraph (Fin (n + 1))) :
    IsCanonicalSESubspace (graphSubspace G) :=
  isCanonicalSESubspace_patternSubspace (graphPattern G)

theorem graphSubspace_mono : Monotone (@graphSubspace n) :=
  fun _ _ hG ↦ patternSubspace_mono (graphPattern_mono hG)

theorem seRotGenLie_mem_graphSubspace_iff {G : SimpleGraph (Fin (n + 1))} {i j : Fin n}
    (hij : i ≠ j) :
    seRotGenLie i j ∈ graphSubspace G ↔ G.Adj i.castSucc j.castSucc := by
  rw [graphSubspace_def]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [seRotGenLie_mem_patternSubspace_iff hlt, mem_graphPattern_iff,
      Fin.castSucc_lt_castSucc_iff]
    exact and_iff_right hlt
  · rw [seRotGenLie_mem_comm, seRotGenLie_mem_patternSubspace_iff hgt, mem_graphPattern_iff,
      Fin.castSucc_lt_castSucc_iff, SimpleGraph.adj_comm]
    exact and_iff_right hgt

@[simp]
theorem seTransGenLie_mem_graphSubspace_iff {G : SimpleGraph (Fin (n + 1))} {k : Fin n} :
    seTransGenLie k ∈ graphSubspace G ↔ G.Adj k.castSucc (Fin.last n) := by
  rw [graphSubspace_def, seTransGenLie_mem_patternSubspace_iff, mem_graphPattern_iff]
  exact and_iff_right (Fin.castSucc_lt_last k)

theorem finrank_graphSubspace (G : SimpleGraph (Fin (n + 1))) :
    Module.finrank ℝ (graphSubspace G) = Nat.card G.edgeSet := by
  rw [graphSubspace_def, finrank_patternSubspace (isUpperSEPattern_graphPattern G),
    card_graphPattern_eq_natCard_edgeSet]

/-- Ambient `(n + 1) × (n + 1)` matrix subspace `B(G)` defined entrywise by upper-triangular edge
support, zero diagonal and last row, and top-left `n × n` skew-symmetry. -/
def graphMatrixSubspace (G : SimpleGraph (Fin (n + 1))) :
    Submodule ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  carrier := {M |
    (∀ j k : Fin (n + 1), j < k → ¬ G.Adj j k → M j k = 0) ∧
    (∀ j : Fin (n + 1), M j j = 0) ∧
    (∀ k : Fin (n + 1), M (Fin.last n) k = 0) ∧
    (∀ j k : Fin n, j < k → M k.castSucc j.castSucc = -M j.castSucc k.castSucc)}
  zero_mem' := by simp
  add_mem' {A B} hA hB :=
    ⟨fun j k hjk hadj ↦ by simp [hA.1 j k hjk hadj, hB.1 j k hjk hadj],
      fun j ↦ by simp [hA.2.1 j, hB.2.1 j],
      fun k ↦ by simp [hA.2.2.1 k, hB.2.2.1 k],
      fun j k hjk ↦ by simp [hA.2.2.2 j k hjk, hB.2.2.2 j k hjk]; ring⟩
  smul_mem' c {A} hA :=
    ⟨fun j k hjk hadj ↦ by simp [hA.1 j k hjk hadj],
      fun j ↦ by simp [hA.2.1 j],
      fun k ↦ by simp [hA.2.2.1 k],
      fun j k hjk ↦ by simp [hA.2.2.2 j k hjk]⟩

theorem graphMatrixSubspace_def (G : SimpleGraph (Fin (n + 1))) :
    (graphMatrixSubspace G : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) =
      {M | (∀ j k : Fin (n + 1), j < k → ¬ G.Adj j k → M j k = 0) ∧
        (∀ j : Fin (n + 1), M j j = 0) ∧
        (∀ k : Fin (n + 1), M (Fin.last n) k = 0) ∧
        (∀ j k : Fin n, j < k → M k.castSucc j.castSucc = -M j.castSucc k.castSucc)} := by rfl

@[simp, grind =]
theorem mem_graphMatrixSubspace_iff {G : SimpleGraph (Fin (n + 1))}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    M ∈ graphMatrixSubspace G ↔
      (∀ j k : Fin (n + 1), j < k → ¬ G.Adj j k → M j k = 0) ∧
        (∀ j : Fin (n + 1), M j j = 0) ∧
        (∀ k : Fin (n + 1), M (Fin.last n) k = 0) ∧
        (∀ j k : Fin n, j < k → M k.castSucc j.castSucc = -M j.castSucc k.castSucc) := by rfl

/-- `graphMatrixSubspace G` coincides with the image of `graphSubspace G ≤ se n`. -/
theorem graphMatrixSubspace_eq_map_subtype (G : SimpleGraph (Fin (n + 1))) :
    graphMatrixSubspace G = (graphSubspace G).map (se n).subtype := by
  ext M
  rw [mem_graphMatrixSubspace_iff, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨hupper, hdiag, hlast, hskew⟩
    have hMse : M ∈ se n := by
      rw [mem_se_iff]; refine ⟨?_, hlast⟩
      rw [LieAlgebra.Orthogonal.mem_so]; ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, seRotBlock_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hskew i j hij
      · simp [hdiag i.castSucc]
      · linarith [hskew j i hji]
    refine ⟨⟨M, hMse⟩, ?_, rfl⟩
    rw [graphSubspace_def, mem_patternSubspace_iff]
    exact ⟨fun i j hij hnot ↦ hupper i.castSucc j.castSucc
        (Fin.castSucc_lt_castSucc_iff.mpr hij) fun hadj ↦
          hnot (mem_graphPattern_iff.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr hij, hadj⟩),
      fun k hnot ↦ hupper k.castSucc (Fin.last n) (Fin.castSucc_lt_last k) fun hadj ↦
        hnot (mem_graphPattern_iff.mpr ⟨Fin.castSucc_lt_last k, hadj⟩)⟩
  · rintro ⟨X, hX, rfl⟩
    have hso : ∀ i j : Fin n, X.1 j.castSucc i.castSucc = -X.1 i.castSucc j.castSucc :=
      fun i j ↦ by
        have h := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ (seRotBlock X.1)).mp X.2.1
        simpa [Matrix.transpose_apply, seRotBlock_apply] using congrFun (congrFun h i) j
    rw [graphSubspace_def, mem_patternSubspace_iff] at hX
    refine ⟨?_, ?_, X.2.2, fun j k _ ↦ hso j k⟩
    · intro u v huv hadj
      cases u using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last v) huv).elim
      | cast i =>
        cases v using Fin.lastCases with
        | last => exact hX.2 i fun hp ↦ hadj (mem_graphPattern_iff.mp hp).2
        | cast j =>
          exact hX.1 i j (Fin.castSucc_lt_castSucc_iff.mp huv) fun hp ↦
            hadj (mem_graphPattern_iff.mp hp).2
    · intro u
      change X.1 u u = 0
      cases u using Fin.lastCases with
      | last => exact X.2.2 (Fin.last n)
      | cast i => linarith [hso i i]

end GraphSubspace

/-! ### Mutual-inverse operators, derived-distribution duality, and connectivity -/

section CoreLemmasAndConnectivity

variable {n : ℕ}

/-- On any canonical subspace `D ≤ se n`, `B(G(D)) = D`. -/
theorem graphSubspace_subspaceGraph_eq {D : Submodule ℝ (se n)} (hD : IsCanonicalSESubspace D) :
    graphSubspace (subspaceGraph D) = D := by
  rcases hD with ⟨S, rfl⟩
  rw [graphSubspace_def, patternSubspace_eq_span_seBasis]
  congr 2; ext idx
  rcases idx with ⟨⟨i, j⟩, hij⟩ | k
  · rw [Set.mem_ofPred, seBasisEntry_inl, mem_graphPattern_iff, Fin.castSucc_lt_castSucc_iff,
      subspaceGraph_adj_castSucc_castSucc]
    have hbasis : seRotGenLie i j = seBasis n (Sum.inl ⟨(i, j), hij⟩) :=
      (seBasis_inl ⟨(i, j), hij⟩).symm
    rw [hbasis, seBasis_mem_span_image_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hij, ne_of_lt hij, h⟩⟩
  · rw [Set.mem_ofPred, seBasisEntry_inr, mem_graphPattern_iff, subspaceGraph_adj_castSucc_last,
      ← seBasis_inr k, seBasis_mem_span_image_iff]
    exact and_iff_right (Fin.castSucc_lt_last k)

/-- On every simple graph `G` on `Fin (n + 1)`, `G(B(G)) = G`. -/
@[simp]
theorem subspaceGraph_graphSubspace (G : SimpleGraph (Fin (n + 1))) :
    subspaceGraph (graphSubspace G) = G := by
  ext u v
  cases u using Fin.lastCases with
  | last =>
    cases v using Fin.lastCases with
    | last => simp
    | cast j => simp [SimpleGraph.adj_comm]
  | cast i =>
    cases v using Fin.lastCases with
    | last => simp
    | cast j =>
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, seRotGenLie_mem_graphSubspace_iff hij]

@[simp]
theorem patternGraph_graphPattern (G : SimpleGraph (Fin (n + 1))) :
    patternGraph (graphPattern G) = G :=
  subspaceGraph_graphSubspace G

@[simp]
theorem graphSubspace_eq_top_iff {G : SimpleGraph (Fin (n + 1))} :
    graphSubspace G = ⊤ ↔ G = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun hG ↦ ?_⟩
  · rw [← subspaceGraph_graphSubspace G, htop]
    ext u v
    cases u using Fin.lastCases <;> cases v using Fin.lastCases <;>
      simp [Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm]
  · subst hG
    rw [graphSubspace_def, patternSubspace_eq_span_seBasis]
    have huniv : {idx : SEBasisIdx n | seBasisEntry idx ∈ graphPattern ⊤} = Set.univ := by
      ext idx
      simp [castSucc_fst_lt_snd_seBasisEntry idx, ne_of_lt (castSucc_fst_lt_snd_seBasisEntry idx)]
    rw [huniv, Set.image_univ, (seBasis n).span_eq]

private lemma span_lie_le {L : Type*} [LieRing L] [LieAlgebra ℝ L] {D M : Submodule ℝ L}
    {B : Set L} (hD : D = Submodule.span ℝ B) (hB : ∀ x ∈ B, ∀ y ∈ B, ⁅x, y⁆ ∈ M) :
    Submodule.span ℝ {Z : L | ∃ X ∈ D, ∃ Y ∈ D, ⁅X, Y⁆ = Z} ≤ M := by
  subst hD
  rw [Submodule.span_le]
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  have hleft : ∀ b ∈ B, ⁅b, Y⁆ ∈ M := fun b hb ↦
    (Submodule.span_le.mpr (fun y hy ↦ hB b hb y hy) :
      Submodule.span ℝ B ≤ M.comap (LieAlgebra.ad ℝ L b)) hY
  let φ : L →ₗ[ℝ] L :=
    { toFun := fun Z ↦ ⁅Z, Y⁆
      map_add' := fun u v ↦ add_lie u v Y
      map_smul' := fun c u ↦ smul_lie c u Y }
  exact (Submodule.span_le.mpr hleft : Submodule.span ℝ B ≤ M.comap φ) hX

private lemma seRotGenLie_mem_graphSubspace_step {G : SimpleGraph (Fin (n + 1))}
    {a b c : Fin n} (hab : G.Adj a.castSucc b.castSucc) (hbc : G.Adj b.castSucc c.castSucc) :
    seRotGenLie a c ∈ graphSubspace (seTransitiveClosureStep G) := by
  by_cases hac : a = c
  · subst hac; rw [seRotGenLie_self]; exact Submodule.zero_mem _
  · rw [seRotGenLie_mem_graphSubspace_iff hac, seTransitiveClosureStep_adj]
    exact ⟨Fin.castSucc_inj.not.mpr hac, Or.inr ⟨b, hab, hbc⟩⟩

private lemma bracket_rot_trans_mem_graphSubspace_step {G : SimpleGraph (Fin (n + 1))}
    {i j k : Fin n} (hadj₁ : G.Adj i.castSucc j.castSucc)
    (hadj₂ : G.Adj k.castSucc (Fin.last n)) :
    ⁅seRotGenLie i j, seTransGenLie k⁆ ∈ graphSubspace (seTransitiveClosureStep G) := by
  rw [bracket_seRotGenLie_seTransGenLie]
  refine Submodule.sub_mem _ ?_ ?_
  · split_ifs with hjk
    · subst hjk
      exact seTransGenLie_mem_graphSubspace_iff.mpr
        ⟨Fin.castSucc_ne_last i, Or.inr ⟨j, hadj₁, hadj₂⟩⟩
    · exact Submodule.zero_mem _
  · split_ifs with hik
    · subst hik
      exact seTransGenLie_mem_graphSubspace_iff.mpr
        ⟨Fin.castSucc_ne_last j, Or.inr ⟨i, hadj₁.symm, hadj₂⟩⟩
    · exact Submodule.zero_mem _

/-- One-step duality on canonical subspaces: `derivedDistributionStep D` equals
`graphSubspace (seTransitiveClosureStep (subspaceGraph D))`. -/
theorem derivedDistributionStep_eq_graphSubspace {D : Submodule ℝ (se n)}
    (hD : IsCanonicalSESubspace D) :
    derivedDistributionStep D = graphSubspace (seTransitiveClosureStep (subspaceGraph D)) := by
  apply le_antisymm
  · rw [derivedDistributionStep_def]
    refine sup_le ?_ ?_
    · calc
        D = graphSubspace (subspaceGraph D) := (graphSubspace_subspaceGraph_eq hD).symm
        _ ≤ graphSubspace (seTransitiveClosureStep (subspaceGraph D)) :=
          graphSubspace_mono (le_seTransitiveClosureStep (subspaceGraph D))
    · obtain ⟨S, hDS⟩ := hD
      refine span_lie_le hDS ?_
      rintro _ ⟨idx₁, h₁, rfl⟩ _ ⟨idx₂, h₂, rfl⟩
      have hm₁ : seBasis n idx₁ ∈ D := hDS ▸ Submodule.subset_span ⟨idx₁, h₁, rfl⟩
      have hm₂ : seBasis n idx₂ ∈ D := hDS ▸ Submodule.subset_span ⟨idx₂, h₂, rfl⟩
      rcases idx₁ with ⟨⟨i, j⟩, hij⟩ | k₁ <;> rcases idx₂ with ⟨⟨k, l⟩, hkl⟩ | k₂
      · simp only [seBasis_inl] at hm₁ hm₂ ⊢
        have hadj₁ : (subspaceGraph D).Adj i.castSucc j.castSucc :=
          subspaceGraph_adj_castSucc_castSucc.mpr ⟨ne_of_lt hij, hm₁⟩
        have hadj₂ : (subspaceGraph D).Adj k.castSucc l.castSucc :=
          subspaceGraph_adj_castSucc_castSucc.mpr ⟨ne_of_lt hkl, hm₂⟩
        rw [bracket_seRotGenLie]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · split_ifs with hjk
          · subst hjk; exact seRotGenLie_mem_graphSubspace_step hadj₁ hadj₂
          · exact Submodule.zero_mem _
        · split_ifs with hil
          · subst hil; exact seRotGenLie_mem_graphSubspace_step hadj₁.symm hadj₂.symm
          · exact Submodule.zero_mem _
        · split_ifs with hjl
          · subst hjl; exact seRotGenLie_mem_graphSubspace_step hadj₂ hadj₁.symm
          · exact Submodule.zero_mem _
        · split_ifs with hik
          · subst hik; exact seRotGenLie_mem_graphSubspace_step hadj₂.symm hadj₁
          · exact Submodule.zero_mem _
      · rw [seBasis_inl] at hm₁ ⊢; rw [seBasis_inr] at hm₂ ⊢; dsimp only at hm₁ ⊢
        exact bracket_rot_trans_mem_graphSubspace_step
          (subspaceGraph_adj_castSucc_castSucc.mpr ⟨ne_of_lt hij, hm₁⟩)
          (subspaceGraph_adj_castSucc_last.mpr hm₂)
      · rw [seBasis_inr] at hm₁ ⊢; rw [seBasis_inl] at hm₂ ⊢; dsimp only at hm₂ ⊢
        rw [← lie_skew]
        exact Submodule.neg_mem _ (bracket_rot_trans_mem_graphSubspace_step
          (subspaceGraph_adj_castSucc_castSucc.mpr ⟨ne_of_lt hkl, hm₂⟩)
          (subspaceGraph_adj_castSucc_last.mpr hm₁))
      · rw [seBasis_inr, seBasis_inr, bracket_seTransGenLie]
        exact Submodule.zero_mem _
  · rw [graphSubspace_def, patternSubspace_def, patternBasisSet_def, Submodule.span_le]
    rintro _ (⟨p, r, _, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rcases (seTransitiveClosureStep_adj.mp (mem_graphPattern_iff.mp hp).2).2 with
        hG | ⟨q, hpq, hqr⟩
      · exact le_derivedDistributionStep D ((subspaceGraph_adj_castSucc_castSucc.mp hG).2)
      · rcases subspaceGraph_adj_castSucc_castSucc.mp hpq with ⟨hpq_ne, hpq_mem⟩
        rcases subspaceGraph_adj_castSucc_castSucc.mp hqr with ⟨hqr_ne, hqr_mem⟩
        rw [← bracket_seRotGenLie_adjacent hpq_ne hqr_ne]
        exact lie_mem_derivedDistributionStep hpq_mem hqr_mem
    · rcases (seTransitiveClosureStep_adj.mp (mem_graphPattern_iff.mp hp).2).2 with
        hG | ⟨q, hpq, hql⟩
      · exact le_derivedDistributionStep D (subspaceGraph_adj_castSucc_last.mp hG)
      · rcases subspaceGraph_adj_castSucc_castSucc.mp hpq with ⟨hpq_ne, hpq_mem⟩
        rw [← bracket_seRotGenLie_seTransGenLie_right hpq_ne]
        exact lie_mem_derivedDistributionStep hpq_mem (subspaceGraph_adj_castSucc_last.mp hql)

/-- Core inductive identity `B(G^{(i)}) = D^{(i)}` for `D^{(0)} = B_Λ` and `G^{(0)} = G(B_Λ)`. -/
theorem graphSubspace_patternTransitiveClosureIter (Λ : SEPattern n) (i : ℕ) :
    graphSubspace (patternTransitiveClosureIter Λ i) =
      derivedDistribution (patternSubspace Λ) i := by
  induction i with
  | zero =>
    rw [patternTransitiveClosureIter_zero, derivedDistribution_zero, patternGraph_def,
      graphSubspace_subspaceGraph_eq (isCanonicalSESubspace_patternSubspace Λ)]
  | succ i ih =>
    have hcan : IsCanonicalSESubspace (derivedDistribution (patternSubspace Λ) i) :=
      ih ▸ isCanonicalSESubspace_graphSubspace (patternTransitiveClosureIter Λ i)
    have hgraph : subspaceGraph (derivedDistribution (patternSubspace Λ) i) =
        patternTransitiveClosureIter Λ i := by rw [← ih, subspaceGraph_graphSubspace]
    rw [derivedDistribution_succ, derivedDistributionStep_eq_graphSubspace hcan, hgraph,
      patternTransitiveClosureIter_succ]

/-- Every derived distribution `D^{(i)}` of `patternSubspace Λ` is canonical. -/
theorem isCanonicalSESubspace_derivedDistribution_patternSubspace (Λ : SEPattern n) (i : ℕ) :
    IsCanonicalSESubspace (derivedDistribution (patternSubspace Λ) i) :=
  graphSubspace_patternTransitiveClosureIter Λ i ▸
    isCanonicalSESubspace_graphSubspace (patternTransitiveClosureIter Λ i)

/-- Auxiliary identity `B(G(D^{(i)})) = D^{(i)}` for `D^{(0)} = patternSubspace Λ`. -/
theorem graphSubspace_subspaceGraph_derivedDistribution (Λ : SEPattern n) (i : ℕ) :
    graphSubspace (subspaceGraph (derivedDistribution (patternSubspace Λ) i)) =
      derivedDistribution (patternSubspace Λ) i :=
  graphSubspace_subspaceGraph_eq (isCanonicalSESubspace_derivedDistribution_patternSubspace Λ i)

/-- Auxiliary identity `G(B(G^{(i)})) = G^{(i)}` for `G^{(0)} = patternGraph Λ`. -/
theorem subspaceGraph_graphSubspace_patternTransitiveClosureIter (Λ : SEPattern n) (i : ℕ) :
    subspaceGraph (graphSubspace (patternTransitiveClosureIter Λ i)) =
      patternTransitiveClosureIter Λ i :=
  subspaceGraph_graphSubspace (patternTransitiveClosureIter Λ i)

/-- Core inductive identity `G(D^{(i)}) = G^{(i)}` for `D^{(0)} = B_Λ` and `G^{(0)} = G(B_Λ)`. -/
theorem subspaceGraph_derivedDistribution_patternSubspace (Λ : SEPattern n) (i : ℕ) :
    subspaceGraph (derivedDistribution (patternSubspace Λ) i) =
      patternTransitiveClosureIter Λ i := by
  rw [← graphSubspace_patternTransitiveClosureIter, subspaceGraph_graphSubspace]

private lemma reachable_of_seTransitiveClosureIter_castSucc {G : SimpleGraph (Fin (n + 1))} :
    ∀ {l : ℕ} {i j : Fin n},
      (seTransitiveClosureIter G l).Adj i.castSucc j.castSucc →
        i ≠ j ∧ (G.comap Fin.castSucc).Reachable i j
  | 0, _, _, hadj =>
    ⟨fun h ↦ G.ne_of_adj hadj (congrArg Fin.castSucc h), SimpleGraph.Adj.reachable hadj⟩
  | _ + 1, _, _, hadj => by
    rcases seTransitiveClosureStep_adj.mp hadj with ⟨hne, h | ⟨m, him, hmj⟩⟩
    · exact reachable_of_seTransitiveClosureIter_castSucc h
    · exact ⟨fun h ↦ hne (congrArg Fin.castSucc h),
        (reachable_of_seTransitiveClosureIter_castSucc him).2.trans
          (reachable_of_seTransitiveClosureIter_castSucc hmj).2⟩

private lemma exists_reachable_of_seTransitiveClosureIter_last {G : SimpleGraph (Fin (n + 1))} :
    ∀ {l : ℕ} {k : Fin n},
      (seTransitiveClosureIter G l).Adj k.castSucc (Fin.last n) →
        ∃ q : Fin n, (G.comap Fin.castSucc).Reachable k q ∧ G.Adj q.castSucc (Fin.last n)
  | 0, k, hadj => ⟨k, SimpleGraph.Reachable.rfl, hadj⟩
  | _ + 1, _, hadj => by
    rcases (seTransitiveClosureStep_adj.mp hadj).2 with h | ⟨m, hkm, hml⟩
    · exact exists_reachable_of_seTransitiveClosureIter_last h
    · obtain ⟨q, hmq, hql⟩ := exists_reachable_of_seTransitiveClosureIter_last hml
      exact ⟨q, (reachable_of_seTransitiveClosureIter_castSucc hkm).2.trans hmq, hql⟩

private lemma seTransitiveClosureIter_adj_of_isPath {G : SimpleGraph (Fin (n + 1))} :
    ∀ {i j : Fin n} (p : (G.comap Fin.castSucc).Walk i j),
      p.IsPath → 1 ≤ p.length →
        (seTransitiveClosureIter G (p.length - 1)).Adj i.castSucc j.castSucc
  | _, _, .nil, _, hlen => absurd hlen (by simp)
  | i, j, .cons (v := w) hadj p', hp, _ => by
    cases p' with
    | nil => simpa using hadj
    | cons hadj' p'' =>
      have hij : i ≠ j := fun h ↦ by
        subst h
        exact (SimpleGraph.Walk.cons_isPath_iff hadj _).mp hp |>.2
          (SimpleGraph.Walk.end_mem_support _)
      have hlen' : 1 ≤ (SimpleGraph.Walk.cons hadj' p'').length := by simp
      have ih := seTransitiveClosureIter_adj_of_isPath (.cons hadj' p'') hp.of_cons hlen'
      have hstep : (seTransitiveClosureIter G
          (((SimpleGraph.Walk.cons hadj' p'').length - 1) + 1)).Adj i.castSucc j.castSucc :=
        ⟨fun h ↦ hij (Fin.castSucc_inj.mp h),
          Or.inr ⟨w, seTransitiveClosureIter_mono G (Nat.zero_le _) hadj, ih⟩⟩
      simpa [Nat.sub_add_cancel hlen'] using hstep

/-- Rotation-vertex adjacency in `seTransitiveClosureIter G n` equals distinctness plus
reachability in `G.comap Fin.castSucc`. -/
theorem seTransitiveClosureIter_adj_castSucc_castSucc_iff (G : SimpleGraph (Fin (n + 1)))
    {i j : Fin n} :
    (seTransitiveClosureIter G n).Adj i.castSucc j.castSucc ↔
      i ≠ j ∧ (G.comap Fin.castSucc).Reachable i j := by
  refine ⟨reachable_of_seTransitiveClosureIter_castSucc, fun ⟨hij, ⟨w⟩⟩ ↦ ?_⟩
  let p := w.toPath
  have hlen : 1 ≤ p.1.length := by
    cases hp : p.1 with | nil => exact (hij rfl).elim | cons => simp
  have hlt : p.1.length < n := by simpa [Fintype.card_fin] using p.2.length_lt
  exact seTransitiveClosureIter_mono G (by omega)
    (seTransitiveClosureIter_adj_of_isPath p.1 p.2 hlen)

/-- Adjacency to `Fin.last n` in `seTransitiveClosureIter G n` holds iff `k` reaches some `q` in
`G.comap Fin.castSucc` adjacent to `Fin.last n` in `G`. -/
theorem seTransitiveClosureIter_adj_castSucc_last_iff (G : SimpleGraph (Fin (n + 1)))
    {k : Fin n} :
    (seTransitiveClosureIter G n).Adj k.castSucc (Fin.last n) ↔
      ∃ q : Fin n, (G.comap Fin.castSucc).Reachable k q ∧ G.Adj q.castSucc (Fin.last n) := by
  refine ⟨exists_reachable_of_seTransitiveClosureIter_last, fun ⟨q, ⟨w⟩, hql⟩ ↦ ?_⟩
  by_cases hkq : k = q
  · exact hkq ▸ seTransitiveClosureIter_mono G (Nat.zero_le n) hql
  · let p := w.toPath
    have hlen : 1 ≤ p.1.length := by
      cases hp : p.1 with | nil => exact (hkq rfl).elim | cons => simp
    have hlt : p.1.length < n := by simpa [Fintype.card_fin] using p.2.length_lt
    have hstep : (seTransitiveClosureIter G ((p.1.length - 1) + 1)).Adj
        k.castSucc (Fin.last n) :=
      ⟨Fin.castSucc_ne_last k, Or.inr ⟨q, seTransitiveClosureIter_adj_of_isPath p.1 p.2 hlen,
        seTransitiveClosureIter_mono G (Nat.zero_le _) hql⟩⟩
    exact seTransitiveClosureIter_mono G (by omega) hstep

/-- Stabilization of `seTransitiveClosureIter G` at step `n`: `G^{(n + j)} = G^{(n)}`. -/
theorem seTransitiveClosureIter_add_eq (G : SimpleGraph (Fin (n + 1))) (j : ℕ) :
    seTransitiveClosureIter G (n + j) = seTransitiveClosureIter G n := by
  apply le_antisymm _ (seTransitiveClosureIter_mono G (Nat.le_add_right n j))
  intro u v hadj
  cases u using Fin.lastCases with
  | last =>
    cases v using Fin.lastCases with
    | last => exact (hadj.ne rfl).elim
    | cast k =>
      exact ((seTransitiveClosureIter_adj_castSucc_last_iff G).mpr
        (exists_reachable_of_seTransitiveClosureIter_last hadj.symm)).symm
  | cast i =>
    cases v using Fin.lastCases with
    | last =>
      exact (seTransitiveClosureIter_adj_castSucc_last_iff G).mpr
        (exists_reachable_of_seTransitiveClosureIter_last hadj)
    | cast k =>
      exact (seTransitiveClosureIter_adj_castSucc_castSucc_iff G).mpr
        (reachable_of_seTransitiveClosureIter_castSucc hadj)

/-- Stabilization of `patternTransitiveClosureIter Λ` at step `n`: `G^{(n + j)} = G^{(n)}`. -/
theorem patternTransitiveClosureIter_add_eq (Λ : SEPattern n) (j : ℕ) :
    patternTransitiveClosureIter Λ (n + j) = patternTransitiveClosure Λ :=
  seTransitiveClosureIter_add_eq (patternGraph Λ) j

/-- The `n`-th derived distribution of `patternSubspace Λ` equals `lieSpan ℝ (se n) B_Λ`. -/
theorem lieSpan_patternSubspace_toSubmodule_eq (Λ : SEPattern n) :
    (LieSubalgebra.lieSpan ℝ (se n) (patternSubspace Λ : Set (se n))).toSubmodule =
      derivedDistribution (patternSubspace Λ) n := by
  refine lieSpan_toSubmodule_eq_of_derivedDistribution_eq_succ ?_
  rw [← graphSubspace_patternTransitiveClosureIter,
    ← graphSubspace_patternTransitiveClosureIter, patternTransitiveClosureIter_add_eq Λ 1,
    patternTransitiveClosure_def]

/-- For `D^{(0)} = patternSubspace Λ`, `D^{(n)}` already equals the Lie closure `D̄`. -/
theorem derivedDistribution_patternSubspace_eq_derivedLieClosure (Λ : SEPattern n) :
    derivedDistribution (patternSubspace Λ) n =
      (derivedLieClosure (patternSubspace Λ)).toSubmodule := by
  rw [derivedLieClosure_eq_lieSpan, lieSpan_patternSubspace_toSubmodule_eq]

/-- `lieSpan` of `patternSubspace Λ` is `⊤` iff `patternTransitiveClosure Λ` is complete (`⊤`). -/
theorem lieSpan_patternSubspace_eq_top_iff (Λ : SEPattern n) :
    LieSubalgebra.lieSpan ℝ (se n) (patternSubspace Λ : Set (se n)) = ⊤ ↔
      patternTransitiveClosure Λ = ⊤ := by
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule,
    lieSpan_patternSubspace_toSubmodule_eq, ← graphSubspace_patternTransitiveClosureIter,
    ← patternTransitiveClosure_def, graphSubspace_eq_top_iff]

private lemma reachable_of_comap_castSucc {G : SimpleGraph (Fin (n + 1))} {i j : Fin n}
    (h : (G.comap Fin.castSucc).Reachable i j) :
    G.Reachable i.castSucc j.castSucc := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hadj _ ih =>
    have hstep : G.Adj _ _ := hadj
    exact hstep.reachable.trans ih

private lemma exists_adj_of_walk_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (huv : u ≠ v) : ∃ x : V, G.Adj u x := by
  cases w with
  | nil => exact (huv rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- For `1 ≤ n`, `seTransitiveClosureIter G n = ⊤` iff both `G` and `G.comap Fin.castSucc` are
connected. -/
theorem seTransitiveClosureIter_eq_top_iff_connected (hn : 1 ≤ n)
    (G : SimpleGraph (Fin (n + 1))) :
    seTransitiveClosureIter G n = ⊤ ↔ G.Connected ∧ (G.comap Fin.castSucc).Connected := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun htop ↦ ?_, fun ⟨hG, hR⟩ ↦ ?_⟩
  · have hreachR : ∀ i j : Fin n, (G.comap Fin.castSucc).Reachable i j := fun i j ↦ by
      by_cases hij : i = j
      · exact hij ▸ SimpleGraph.Reachable.rfl
      · have hadj : (seTransitiveClosureIter G n).Adj i.castSucc j.castSucc := by
          rw [htop, SimpleGraph.top_adj]; exact fun h ↦ hij (Fin.castSucc_inj.mp h)
        exact (seTransitiveClosureIter_adj_castSucc_castSucc_iff G).mp hadj |>.2
    have hR : (G.comap Fin.castSucc).Connected :=
      ((G.comap Fin.castSucc).connected_iff_exists_forall_reachable).mpr ⟨i₀, hreachR i₀⟩
    have hlast : (seTransitiveClosureIter G n).Adj i₀.castSucc (Fin.last n) := by
      rw [htop, SimpleGraph.top_adj]; exact Fin.castSucc_ne_last i₀
    obtain ⟨q, _, hql⟩ := (seTransitiveClosureIter_adj_castSucc_last_iff G).mp hlast
    have htoLast : ∀ u : Fin (n + 1), G.Reachable (Fin.last n) u := fun u ↦ by
      cases u using Fin.lastCases with
      | last => exact SimpleGraph.Reachable.rfl
      | cast k =>
        exact hql.symm.reachable.trans (reachable_of_comap_castSucc (hreachR q k))
    exact ⟨(G.connected_iff_exists_forall_reachable).mpr ⟨Fin.last n, htoLast⟩, hR⟩
  · obtain ⟨w⟩ := hG.preconnected (Fin.last n) i₀.castSucc
    obtain ⟨x, hadj⟩ := exists_adj_of_walk_ne w (Fin.castSucc_ne_last i₀).symm
    have hexists : ∃ q : Fin n, G.Adj q.castSucc (Fin.last n) := by
      cases x using Fin.lastCases with
      | last => exact (hadj.ne rfl).elim
      | cast q => exact ⟨q, hadj.symm⟩
    obtain ⟨q, hql⟩ := hexists
    ext u v
    simp only [SimpleGraph.top_adj]
    refine ⟨SimpleGraph.ne_of_adj _, fun huv ↦ ?_⟩
    cases u using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last => exact (huv rfl).elim
      | cast k =>
        exact ((seTransitiveClosureIter_adj_castSucc_last_iff G).mpr
          ⟨q, hR.preconnected k q, hql⟩).symm
    | cast i =>
      cases v using Fin.lastCases with
      | last =>
        exact (seTransitiveClosureIter_adj_castSucc_last_iff G).mpr
          ⟨q, hR.preconnected i q, hql⟩
      | cast j =>
        exact (seTransitiveClosureIter_adj_castSucc_castSucc_iff G).mpr
          ⟨fun h ↦ huv (congrArg Fin.castSucc h), hR.preconnected i j⟩

/-- For `1 ≤ n`, `patternTransitiveClosure Λ = ⊤` iff both `patternGraph Λ` and
`patternRotationGraph Λ` are connected. -/
theorem patternTransitiveClosure_eq_top_iff_connected (hn : 1 ≤ n) (Λ : SEPattern n) :
    patternTransitiveClosure Λ = ⊤ ↔
      (patternGraph Λ).Connected ∧ (patternRotationGraph Λ).Connected :=
  seTransitiveClosureIter_eq_top_iff_connected hn (patternGraph Λ)

end CoreLemmasAndConnectivity

end Papers.arxiv_2310_00589
