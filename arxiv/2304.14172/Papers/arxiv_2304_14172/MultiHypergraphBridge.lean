module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Cut
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Papers.arxiv_2304_14172.Basic

import Mathlib.Tactic.FinCases

/-!
# Multi-Hypergraph Bridge: Loops, Parallel Edges, Associated Hypergraphs, and Levi Reductions

Bridges `arXiv:2304.14172v3` (*A sufficient condition for a hypergraph to have a Berge-$k$-factor*
by Yuping Gao, Songling Shan, and Gexin Yu, `arxiv.tex:136-200`)—allowing loops and parallel
edges—to `MultiHypergraph V E` and `Basic.lean`'s `({0,2}, k)`-factor theory.
-/

public section

namespace Papers.arxiv_2304_14172

open Hypergraph SimpleGraph

section MultiHypergraphDeletionToughness

variable {V E : Type*}

private lemma multiHypergraph_ext {H₁ H₂ : MultiHypergraph V E} (hv : H₁.verts = H₂.verts)
    (he : H₁.edges = H₂.edges) (hi : ∀ e ∈ H₁.edges, H₁.inc e = H₂.inc e) : H₁ = H₂ :=
  MultiHypergraph.IsSubhypergraph.antisymm ⟨hv.le, he.le, fun _ h ↦ hi _ h⟩
    ⟨hv.symm.le, he.symm.le, fun e h ↦ (hi e (he ▸ h)).symm⟩

/-- Vertex deletion `H - S` in a `MultiHypergraph` (`arxiv.tex:143-144`). -/
@[expose] noncomputable def multiHypergraphDelete (H : MultiHypergraph V E) (S : Finset V) :
    MultiHypergraph V E := H.induce (@Finset.filter V (· ∉ S) (Classical.decPred _) H.verts)

/-- Definitional unfolding of `multiHypergraphDelete`. -/
theorem multiHypergraphDelete_def (H : MultiHypergraph V E) (S : Finset V) :
    multiHypergraphDelete H S =
      H.induce (@Finset.filter V (· ∉ S) (Classical.decPred _) H.verts) := (rfl)

/-- Equivalence with `H.induce (H.verts \ S)` when `[DecidableEq V]` is available. -/
theorem multiHypergraphDelete_eq_induce_sdiff [DecidableEq V] (H : MultiHypergraph V E)
    (S : Finset V) : multiHypergraphDelete H S = H.induce (H.verts \ S) := by
  rw [multiHypergraphDelete_def]; congr 1; ext v; simp [Finset.mem_sdiff]

/-- Vertex membership in `multiHypergraphDelete H S`. -/
@[simp] theorem mem_multiHypergraphDelete_verts_iff {H : MultiHypergraph V E} {S : Finset V}
    {v : V} : v ∈ (multiHypergraphDelete H S).verts ↔ v ∈ H.verts ∧ v ∉ S := by
  simp only [multiHypergraphDelete_def, MultiHypergraph.mem_induce_verts_iff, Finset.mem_filter]
  exact ⟨fun ⟨h, _, hs⟩ ↦ ⟨h, hs⟩, fun ⟨h, hs⟩ ↦ ⟨h, h, hs⟩⟩

/-- Edge membership in `multiHypergraphDelete H S`. -/
@[simp] theorem mem_multiHypergraphDelete_edges_iff {H : MultiHypergraph V E} {S : Finset V}
    {e : E} : e ∈ (multiHypergraphDelete H S).edges ↔ e ∈ H.edges ∧ Disjoint (H.inc e) S := by
  simp only [multiHypergraphDelete_def, MultiHypergraph.mem_induce_edges_iff, Finset.subset_iff,
    Finset.mem_filter, Finset.disjoint_left]
  exact ⟨fun ⟨he, hs⟩ ↦ ⟨he, fun _ hv ↦ (hs hv).2⟩,
    fun ⟨he, hd⟩ ↦ ⟨he, fun _ hv ↦ ⟨H.inc_subset_verts he hv, hd hv⟩⟩⟩

/-- Incidence sets on surviving edges of `multiHypergraphDelete H S`. -/
theorem multiHypergraphDelete_inc_of_mem {H : MultiHypergraph V E} {S : Finset V} {e : E}
    (he : e ∈ (multiHypergraphDelete H S).edges) :
    (multiHypergraphDelete H S).inc e = H.inc e := MultiHypergraph.induce_inc_of_mem he

/-- Deleting the empty vertex set leaves `H` unchanged. -/
theorem multiHypergraphDelete_empty (H : MultiHypergraph V E) : multiHypergraphDelete H ∅ = H := by
  rw [multiHypergraphDelete_def]
  have hf : @Finset.filter V (· ∉ (∅ : Finset V)) (Classical.decPred _) H.verts = H.verts := by
    ext v; simp
  rw [hf, MultiHypergraph.induce_verts_self]

/-- `H` has nonempty edges if `H.inc e` is nonempty for all `e ∈ H.edges`. -/
def HasNonemptyEdgesMulti (H : MultiHypergraph V E) : Prop := ∀ e ∈ H.edges, (H.inc e).Nonempty
/-- Definitional unfolding of `HasNonemptyEdgesMulti`. -/
theorem hasNonemptyEdgesMulti_def (H : MultiHypergraph V E) :
    HasNonemptyEdgesMulti H = (∀ e ∈ H.edges, (H.inc e).Nonempty) := (rfl)
/-- Characterization of `HasNonemptyEdgesMulti`. -/
@[simp, grind =] theorem hasNonemptyEdgesMulti_iff {H : MultiHypergraph V E} :
    HasNonemptyEdgesMulti H ↔ ∀ e ∈ H.edges, (H.inc e).Nonempty := Iff.rfl

/-- Deleting vertices preserves `HasNonemptyEdgesMulti`. -/
theorem HasNonemptyEdgesMulti.multiHypergraphDelete {H : MultiHypergraph V E}
    (hH : HasNonemptyEdgesMulti H) (S : Finset V) :
    HasNonemptyEdgesMulti (multiHypergraphDelete H S) := fun e he ↦ by
  rw [multiHypergraphDelete_inc_of_mem he]; exact hH e (mem_multiHypergraphDelete_edges_iff.mp he).1

/-- `H` has *no cutset* if `c(H - S) < 2` for every `S ⊆ H.verts`. -/
def HasNoMultiHypergraphCutset (H : MultiHypergraph V E) : Prop :=
  ∀ S ⊆ H.verts, (multiHypergraphDelete H S).componentCount < 2
/-- Definitional unfolding of `HasNoMultiHypergraphCutset`. -/
theorem hasNoMultiHypergraphCutset_def (H : MultiHypergraph V E) :
    HasNoMultiHypergraphCutset H =
      (∀ S ⊆ H.verts, (multiHypergraphDelete H S).componentCount < 2) := (rfl)
/-- Characterization of `HasNoMultiHypergraphCutset`. -/
@[simp, grind =] theorem hasNoMultiHypergraphCutset_iff {H : MultiHypergraph V E} :
    HasNoMultiHypergraphCutset H ↔
      ∀ S ⊆ H.verts, (multiHypergraphDelete H S).componentCount < 2 := Iff.rfl

/-- `H` is *`t`-tough* if `|S| ≥ t * c(H - S)` for every `S ⊆ H.verts` with `c(H - S) ≥ 2`. -/
def IsMultiHypergraphTough (H : MultiHypergraph V E) (t : ℝ) : Prop :=
  ∀ S ⊆ H.verts, 2 ≤ (multiHypergraphDelete H S).componentCount →
    t * ((multiHypergraphDelete H S).componentCount : ℝ) ≤ (S.card : ℝ)
/-- Definitional unfolding of `IsMultiHypergraphTough`. -/
theorem isMultiHypergraphTough_def (H : MultiHypergraph V E) (t : ℝ) :
    IsMultiHypergraphTough H t = (∀ S ⊆ H.verts, 2 ≤ (multiHypergraphDelete H S).componentCount →
      t * ((multiHypergraphDelete H S).componentCount : ℝ) ≤ (S.card : ℝ)) := (rfl)
/-- Characterization of `IsMultiHypergraphTough`. -/
@[simp, grind =] theorem isMultiHypergraphTough_iff {H : MultiHypergraph V E} {t : ℝ} :
    IsMultiHypergraphTough H t ↔ ∀ S ⊆ H.verts, 2 ≤ (multiHypergraphDelete H S).componentCount →
      t * ((multiHypergraphDelete H S).componentCount : ℝ) ≤ (S.card : ℝ) := Iff.rfl

/-- Removing any empty hyperedges (`H.inc e = ∅`) from `H.edges` while fixing `H.verts`. -/
@[expose] def stripEmptyEdgesMulti (H : MultiHypergraph V E) : MultiHypergraph V E where
  verts := H.verts
  edges := H.edges.filter fun e ↦ (H.inc e).Nonempty
  inc := H.inc
  inc_subset_verts _ he := H.inc_subset_verts (Finset.mem_of_mem_filter _ he)
  inc_eq_empty_of_notMem e he := by
    by_cases heH : e ∈ H.edges
    · exact Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ he (Finset.mem_filter.mpr ⟨heH, hne⟩)
    · exact H.inc_eq_empty_of_notMem heH

/-- Vertex finset of `stripEmptyEdgesMulti H`. -/
@[simp] theorem stripEmptyEdgesMulti_verts (H : MultiHypergraph V E) :
    (stripEmptyEdgesMulti H).verts = H.verts := (rfl)
/-- Edge membership in `stripEmptyEdgesMulti H`. -/
@[simp] theorem mem_stripEmptyEdgesMulti_edges_iff {H : MultiHypergraph V E} {e : E} :
    e ∈ (stripEmptyEdgesMulti H).edges ↔ e ∈ H.edges ∧ (H.inc e).Nonempty := by
  simp only [stripEmptyEdgesMulti, Finset.mem_filter]
/-- Incidence map of `stripEmptyEdgesMulti H`. -/
@[simp] theorem stripEmptyEdgesMulti_inc (H : MultiHypergraph V E) (e : E) :
    (stripEmptyEdgesMulti H).inc e = H.inc e := (rfl)
/-- `stripEmptyEdgesMulti H` always has nonempty hyperedges. -/
theorem stripEmptyEdgesMulti_hasNonemptyEdges (H : MultiHypergraph V E) :
    HasNonemptyEdgesMulti (stripEmptyEdgesMulti H) := fun _ he ↦
  (mem_stripEmptyEdgesMulti_edges_iff.mp he).2

/-- Stripping empty hyperedges commutes with vertex deletion. -/
theorem multiHypergraphDelete_stripEmptyEdgesMulti (H : MultiHypergraph V E) (S : Finset V) :
    multiHypergraphDelete (stripEmptyEdgesMulti H) S =
      stripEmptyEdgesMulti (multiHypergraphDelete H S) := by
  refine multiHypergraph_ext (by ext v; simp) ?_ fun e he ↦ ?_
  · ext e; simp only [mem_multiHypergraphDelete_edges_iff, mem_stripEmptyEdgesMulti_edges_iff,
      stripEmptyEdgesMulti_inc]
    exact ⟨fun ⟨⟨heH, _⟩, hd⟩ ↦ ⟨⟨heH, hd⟩, by rwa [multiHypergraphDelete_inc_of_mem
        (mem_multiHypergraphDelete_edges_iff.mpr ⟨heH, hd⟩)]⟩,
      fun ⟨⟨heH, hd⟩, hne⟩ ↦ ⟨⟨heH, by rwa [multiHypergraphDelete_inc_of_mem
        (mem_multiHypergraphDelete_edges_iff.mpr ⟨heH, hd⟩)] at hne⟩, hd⟩⟩
  · rw [multiHypergraphDelete_inc_of_mem he, stripEmptyEdgesMulti_inc, stripEmptyEdgesMulti_inc,
      multiHypergraphDelete_inc_of_mem]
    simp only [mem_multiHypergraphDelete_edges_iff, mem_stripEmptyEdgesMulti_edges_iff,
      stripEmptyEdgesMulti_inc] at he ⊢; exact ⟨he.1.1, he.2⟩

/-- Vertex reachability is invariant under `stripEmptyEdgesMulti`. -/
theorem vertReachable_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E) (u v : V) :
    (stripEmptyEdgesMulti H).VertReachable u v ↔ H.VertReachable u v := by
  have hadj : (stripEmptyEdgesMulti H).Adj = H.Adj := funext fun u ↦ funext fun v ↦ propext (by
    simp only [MultiHypergraph.adj_def, mem_stripEmptyEdgesMulti_edges_iff,
      stripEmptyEdgesMulti_inc]
    exact ⟨fun ⟨e, ⟨he, _⟩, hu, hv⟩ ↦ ⟨e, he, hu, hv⟩,
      fun ⟨e, he, hu, hv⟩ ↦ ⟨e, ⟨he, ⟨u, hu⟩⟩, hu, hv⟩⟩)
  simp only [MultiHypergraph.vertReachable_def, stripEmptyEdgesMulti_verts, hadj]

/-- Component count is invariant under `stripEmptyEdgesMulti`. -/
theorem componentCount_stripEmptyEdgesMulti (H : MultiHypergraph V E) :
    (stripEmptyEdgesMulti H).componentCount = H.componentCount := by
  have hc : (stripEmptyEdgesMulti H).components = H.components := by
    ext C; simp only [MultiHypergraph.mem_components_iff, stripEmptyEdgesMulti_verts]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have heq : (stripEmptyEdgesMulti H).componentOf u = H.componentOf u := by
      ext v; simp only [MultiHypergraph.mem_componentOf_iff, vertReachable_stripEmptyEdgesMulti_iff]
    rw [heq]
  rw [MultiHypergraph.componentCount_def, MultiHypergraph.componentCount_def, hc]

/-- Connectedness is invariant under `stripEmptyEdgesMulti`. -/
theorem isConnected_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E) :
    (stripEmptyEdgesMulti H).IsConnected ↔ H.IsConnected := by
  simp only [MultiHypergraph.isConnected_def, stripEmptyEdgesMulti_verts,
    vertReachable_stripEmptyEdgesMulti_iff]

/-- Having no cutset is invariant under `stripEmptyEdgesMulti`. -/
theorem hasNoMultiHypergraphCutset_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E) :
    HasNoMultiHypergraphCutset (stripEmptyEdgesMulti H) ↔ HasNoMultiHypergraphCutset H := by
  simp only [hasNoMultiHypergraphCutset_iff, stripEmptyEdgesMulti_verts,
    multiHypergraphDelete_stripEmptyEdgesMulti, componentCount_stripEmptyEdgesMulti]

/-- `t`-toughness is invariant under `stripEmptyEdgesMulti`. -/
theorem isMultiHypergraphTough_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E) (t : ℝ) :
    IsMultiHypergraphTough (stripEmptyEdgesMulti H) t ↔ IsMultiHypergraphTough H t := by
  simp only [isMultiHypergraphTough_iff, stripEmptyEdgesMulti_verts,
    multiHypergraphDelete_stripEmptyEdgesMulti, componentCount_stripEmptyEdgesMulti]

end MultiHypergraphDeletionToughness

section MultiHypergraphBergeAndCompleteness

variable {V E : Type*}

/-- Literal Gerbner–Palmer simple-graph Berge containment (`arxiv.tex:155`). -/
def ContainsSimpleBergeMulti (H : MultiHypergraph V E) (F : SimpleGraph H.verts) : Prop :=
  ∃ φ : F.edgeSet ↪ H.edges,
    ∀ e : F.edgeSet, ∀ v : H.verts, v ∈ (e : Sym2 H.verts) → (v : V) ∈ H.inc (φ e : E)
/-- Definitional unfolding of `ContainsSimpleBergeMulti`. -/
theorem containsSimpleBergeMulti_def (H : MultiHypergraph V E) (F : SimpleGraph H.verts) :
    ContainsSimpleBergeMulti H F = (∃ φ : F.edgeSet ↪ H.edges,
      ∀ e : F.edgeSet, ∀ v : H.verts, v ∈ (e : Sym2 H.verts) → (v : V) ∈ H.inc (φ e : E)) := (rfl)
/-- Characterization of `ContainsSimpleBergeMulti`. -/
@[simp, grind =] theorem containsSimpleBergeMulti_iff {H : MultiHypergraph V E}
    {F : SimpleGraph H.verts} : ContainsSimpleBergeMulti H F ↔ ∃ φ : F.edgeSet ↪ H.edges,
      ∀ e : F.edgeSet, ∀ v : H.verts, v ∈ (e : Sym2 H.verts) → (v : V) ∈ H.inc (φ e : E) :=
  Iff.rfl

/-- `H` is *complete* (`arxiv.tex:160`) if it contains a Berge `(⊤ : SimpleGraph H.verts)`. -/
def IsCompleteMultiHypergraph (H : MultiHypergraph V E) : Prop :=
  ContainsSimpleBergeMulti H (⊤ : SimpleGraph H.verts)
/-- Definitional unfolding of `IsCompleteMultiHypergraph`. -/
theorem isCompleteMultiHypergraph_def (H : MultiHypergraph V E) :
    IsCompleteMultiHypergraph H = ContainsSimpleBergeMulti H (⊤ : SimpleGraph H.verts) := (rfl)
/-- Characterization of `IsCompleteMultiHypergraph`. -/
@[simp, grind =] theorem isCompleteMultiHypergraph_iff {H : MultiHypergraph V E} :
    IsCompleteMultiHypergraph H ↔ ContainsSimpleBergeMulti H (⊤ : SimpleGraph H.verts) := Iff.rfl

/-- Stripping empty hyperedges preserves simple-graph Berge containment on `H`. -/
theorem containsSimpleBergeMulti_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E)
    (F : SimpleGraph H.verts) :
    ContainsSimpleBergeMulti (stripEmptyEdgesMulti H) F ↔ ContainsSimpleBergeMulti H F := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨⟨fun e ↦ ⟨(φ e).1, (mem_stripEmptyEdgesMulti_edges_iff.mp (φ e).2).1⟩,
      fun _ _ h ↦ φ.injective (Subtype.ext (congrArg (fun x : H.edges ↦ x.1) h))⟩, hφ⟩
  · rintro ⟨φ, hφ⟩
    have hne : ∀ e : F.edgeSet, (H.inc (φ e).1).Nonempty := fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u _ => exact ⟨u.1, hφ ⟨s(u, _), he⟩ u (by simp)⟩
    exact ⟨⟨fun e ↦ ⟨(φ e).1, mem_stripEmptyEdgesMulti_edges_iff.mpr ⟨(φ e).2, hne e⟩⟩,
      fun _ _ h ↦ φ.injective
        (Subtype.ext (congrArg (fun x : (stripEmptyEdgesMulti H).edges ↦ x.1) h))⟩, hφ⟩

/-- Completeness is invariant under `stripEmptyEdgesMulti`. -/
theorem isCompleteMultiHypergraph_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E) :
    IsCompleteMultiHypergraph (stripEmptyEdgesMulti H) ↔ IsCompleteMultiHypergraph H :=
  containsSimpleBergeMulti_stripEmptyEdgesMulti_iff H ⊤

/-- The toughness `τ(H) ∈ EReal` (`arXiv:2304.14172v3`, `arxiv.tex:175-176`) for a
`MultiHypergraph`: `⊤` if `H` is Berge-complete (`IsCompleteMultiHypergraph H`), otherwise the
supremum of all `t : ℝ` for which `H` is `t`-tough (`IsMultiHypergraphTough H t`). -/
noncomputable def multiHypergraphToughness (H : MultiHypergraph V E) : EReal := by
  classical exact
    if IsCompleteMultiHypergraph H then ⊤
    else sSup (Real.toEReal '' {t : ℝ | IsMultiHypergraphTough H t})

/-- Definitional unfolding of `multiHypergraphToughness`. -/
theorem multiHypergraphToughness_def (H : MultiHypergraph V E) :
    multiHypergraphToughness H = by
      classical exact
        if IsCompleteMultiHypergraph H then ⊤
        else sSup (Real.toEReal '' {t : ℝ | IsMultiHypergraphTough H t}) := (rfl)

/-- Every Berge-complete multi-hypergraph has `multiHypergraphToughness H = ⊤`. -/
theorem multiHypergraphToughness_eq_top_of_isComplete {H : MultiHypergraph V E}
    (hc : IsCompleteMultiHypergraph H) : multiHypergraphToughness H = ⊤ := by
  dsimp only [multiHypergraphToughness]; split_ifs; rfl

/-- A real threshold `t` satisfies `(t : EReal) ≤ multiHypergraphToughness H` if and only if `H`
is Berge-complete or `t`-tough (`arxiv.tex:174-176`). -/
@[simp]
theorem coe_le_multiHypergraphToughness_iff {H : MultiHypergraph V E} {t : ℝ} :
    ((t : ℝ) : EReal) ≤ multiHypergraphToughness H ↔
      IsCompleteMultiHypergraph H ∨ IsMultiHypergraphTough H t := by
  dsimp only [multiHypergraphToughness]; split_ifs with hc
  · exact iff_of_true le_top (Or.inl hc)
  · simp only [hc, false_or]
    refine ⟨fun h S hSV hcomp ↦ ?_, fun h ↦ le_sSup ⟨t, h, rfl⟩⟩
    have hc_pos : (0 : ℝ) < ((multiHypergraphDelete H S).componentCount : ℝ) := by
      exact_mod_cast (show 0 < (multiHypergraphDelete H S).componentCount by omega)
    let q : ℝ := (S.card : ℝ) / ((multiHypergraphDelete H S).componentCount : ℝ)
    have hle_q : sSup (Real.toEReal '' {r : ℝ | IsMultiHypergraphTough H r}) ≤ (q : EReal) := by
      refine sSup_le fun _ ⟨r, hr, heq⟩ ↦ heq ▸ EReal.coe_le_coe_iff.mpr ?_
      exact (le_div_iff₀ hc_pos).mpr (hr S hSV hcomp)
    exact (le_div_iff₀ hc_pos).mp (EReal.coe_le_coe_iff.mp (h.trans hle_q))

/-- Stripping empty hyperedges preserves `multiHypergraphToughness`. -/
@[simp]
theorem multiHypergraphToughness_stripEmptyEdgesMulti (H : MultiHypergraph V E) :
    multiHypergraphToughness (stripEmptyEdgesMulti H) = multiHypergraphToughness H := by
  dsimp only [multiHypergraphToughness]; split_ifs
  · rfl
  · rename_i h₁ h₂; exact absurd ((isCompleteMultiHypergraph_stripEmptyEdgesMulti_iff H).mp h₁) h₂
  · rename_i h₁ h₂; exact absurd ((isCompleteMultiHypergraph_stripEmptyEdgesMulti_iff H).mpr h₂) h₁
  · simp only [isMultiHypergraphTough_stripEmptyEdgesMulti_iff]


/-- `H` has a *simple Berge-`k`-factor* if it contains a Berge copy of a `k`-regular graph. -/
def HasSimpleBergeKFactorMulti (H : MultiHypergraph V E) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph H.verts, (∀ v : H.verts, (F.neighborSet v).encard = k) ∧
    ContainsSimpleBergeMulti H F
/-- Definitional unfolding of `HasSimpleBergeKFactorMulti`. -/
theorem hasSimpleBergeKFactorMulti_def (H : MultiHypergraph V E) (k : ℕ) :
    HasSimpleBergeKFactorMulti H k = (∃ F : SimpleGraph H.verts,
      (∀ v : H.verts, (F.neighborSet v).encard = k) ∧ ContainsSimpleBergeMulti H F) := (rfl)
/-- Characterization of `HasSimpleBergeKFactorMulti`. -/
@[simp, grind =] theorem hasSimpleBergeKFactorMulti_iff {H : MultiHypergraph V E} {k : ℕ} :
    HasSimpleBergeKFactorMulti H k ↔ ∃ F : SimpleGraph H.verts,
      (∀ v : H.verts, (F.neighborSet v).encard = k) ∧ ContainsSimpleBergeMulti H F := Iff.rfl

/-- Multigraph Berge containment: a loopless spanning `Graph H.verts H.edges` inside `H.inc`. -/
def ContainsBergeMultiGraph (H : MultiHypergraph V E) (F : Graph H.verts H.edges) : Prop :=
  F.Loopless ∧ F.vertexSet = Set.univ ∧
    ∀ e u v, F.IsLink e u v → (u : V) ∈ H.inc (e : E) ∧ (v : V) ∈ H.inc (e : E)
/-- Definitional unfolding of `ContainsBergeMultiGraph`. -/
theorem containsBergeMultiGraph_def (H : MultiHypergraph V E) (F : Graph H.verts H.edges) :
    ContainsBergeMultiGraph H F = (F.Loopless ∧ F.vertexSet = Set.univ ∧
      ∀ e u v, F.IsLink e u v → (u : V) ∈ H.inc (e : E) ∧ (v : V) ∈ H.inc (e : E)) := (rfl)
/-- Characterization of `ContainsBergeMultiGraph`. -/
@[simp, grind =] theorem containsBergeMultiGraph_iff {H : MultiHypergraph V E}
    {F : Graph H.verts H.edges} : ContainsBergeMultiGraph H F ↔ F.Loopless ∧
      F.vertexSet = Set.univ ∧
      ∀ e u v, F.IsLink e u v → (u : V) ∈ H.inc (e : E) ∧ (v : V) ∈ H.inc (e : E) := Iff.rfl

/-- `H` has a *(multigraph) Berge-`k`-factor* (`arxiv.tex:159-160, 187-188`). -/
def HasBergeKFactorMulti (H : MultiHypergraph V E) (k : ℕ) : Prop :=
  ∃ F : Graph H.verts H.edges, ContainsBergeMultiGraph H F ∧
    ∀ v : H.verts, (F.incidenceSet v).encard = k
/-- Definitional unfolding of `HasBergeKFactorMulti`. -/
theorem hasBergeKFactorMulti_def (H : MultiHypergraph V E) (k : ℕ) :
    HasBergeKFactorMulti H k = (∃ F : Graph H.verts H.edges,
      ContainsBergeMultiGraph H F ∧ ∀ v : H.verts, (F.incidenceSet v).encard = k) := (rfl)
/-- Characterization of `HasBergeKFactorMulti`. -/
@[simp, grind =] theorem hasBergeKFactorMulti_iff {H : MultiHypergraph V E} {k : ℕ} :
    HasBergeKFactorMulti H k ↔ ∃ F : Graph H.verts H.edges,
      ContainsBergeMultiGraph H F ∧ ∀ v : H.verts, (F.incidenceSet v).encard = k := Iff.rfl

/-- Stripping empty hyperedges preserves `HasBergeKFactorMulti`. -/
theorem hasBergeKFactorMulti_stripEmptyEdgesMulti_iff (H : MultiHypergraph V E) (k : ℕ) :
    HasBergeKFactorMulti (stripEmptyEdgesMulti H) k ↔ HasBergeKFactorMulti H k := by
  let hmem : ∀ e : (stripEmptyEdgesMulti H).edges, e.1 ∈ H.edges ∧ (H.inc e.1).Nonempty :=
    fun e ↦ mem_stripEmptyEdgesMulti_edges_iff.mp e.2
  let mkE : ∀ e : H.edges, (H.inc e.1).Nonempty → (stripEmptyEdgesMulti H).edges :=
    fun e hne ↦ ⟨e.1, mem_stripEmptyEdgesMulti_edges_iff.mpr ⟨e.2, hne⟩⟩
  constructor
  · rintro ⟨F, ⟨hloop, _, hlink⟩, hdeg⟩
    let F' : Graph H.verts H.edges :=
      { vertexSet := Set.univ
        IsLink := fun e u v ↦ ∃ he : (H.inc e.1).Nonempty, F.IsLink (mkE e he) u v
        isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨he, h⟩ ↦ ⟨he, h.symm⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.left_eq_or_eq h₂
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    refine ⟨F', ⟨⟨fun _ x ⟨_, h⟩ ↦ hloop.not_isLoopAt _ x h⟩, rfl,
      fun _ u v ⟨_, h⟩ ↦ hlink _ u v h⟩, fun v ↦ ?_⟩
    rw [← hdeg ⟨v.1, v.2⟩]
    exact Set.encard_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨mkE e (by obtain ⟨_, hne, _⟩ := he; exact hne),
          by obtain ⟨w, _, hw⟩ := he; exact ⟨w, hw⟩⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨⟨e.1, (hmem e).1⟩,
          by obtain ⟨w, hw⟩ := he; exact ⟨w, (hmem e).2, hw⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  · rintro ⟨F, ⟨hloop, _, hlink⟩, hdeg⟩
    let F' : Graph (stripEmptyEdgesMulti H).verts (stripEmptyEdgesMulti H).edges :=
      { vertexSet := Set.univ
        IsLink := fun e u v ↦ F.IsLink ⟨e.1, (hmem e).1⟩ u v
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ h₁.left_eq_or_eq h₂
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    refine ⟨F', ⟨⟨fun _ x h ↦ hloop.not_isLoopAt _ x h⟩, rfl,
      fun _ u v h ↦ hlink _ u v h⟩, fun v ↦ ?_⟩
    rw [← hdeg ⟨v.1, v.2⟩]
    exact Set.encard_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨⟨e.1, (hmem e).1⟩, by obtain ⟨w, hw⟩ := he; exact ⟨w, hw⟩⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨mkE e (by obtain ⟨w, hw⟩ := he; exact ⟨v.1,
          (hlink e ⟨v.1, v.2⟩ w hw).1⟩), by obtain ⟨w, hw⟩ := he; exact ⟨w, hw⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Every simple Berge-`k`-factor induces a multigraph Berge-`k`-factor. -/
theorem HasSimpleBergeKFactorMulti.toHasBergeKFactorMulti {H : MultiHypergraph V E} {k : ℕ}
    (h : HasSimpleBergeKFactorMulti H k) : HasBergeKFactorMulti H k := by
  classical
  obtain ⟨F, hdeg, φ, hφ⟩ := h
  let G : Graph H.verts H.edges :=
    { vertexSet := Set.univ
      IsLink := fun e u v ↦ ∃ f : F.edgeSet, φ f = e ∧ (f : Sym2 H.verts) = s(u, v)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨f, hf, hs⟩ ↦ ⟨f, hf, hs.trans Sym2.eq_swap⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨f₁, hf₁, hs₁⟩ ⟨f₂, hf₂, hs₂⟩ ↦ by
        have hfeq := φ.injective (hf₁.trans hf₂.symm); subst hfeq
        rcases Sym2.eq_iff.mp (hs₁.symm.trans hs₂) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  refine ⟨G, ⟨⟨fun _ x ⟨f, _, hs⟩ ↦ F.loopless.irrefl x (by have hf := f.2; rwa [hs] at hf)⟩,
    rfl, fun e u v ⟨f, hf, hs⟩ ↦ by rw [← hf]; exact ⟨hφ f u (by rw [hs]; simp),
      hφ f v (by rw [hs]; simp)⟩⟩, fun v ↦ ?_⟩
  rw [← hdeg v]; symm
  exact Set.encard_congr
    { toFun := fun ⟨w, hw⟩ ↦ ⟨φ ⟨s(v, w), hw⟩, w, ⟨s(v, w), hw⟩, rfl, rfl⟩
      invFun := fun ⟨_, he⟩ ↦ ⟨Classical.choose (he : ∃ w, G.IsLink _ v w), by
        obtain ⟨f, _, hs⟩ := Classical.choose_spec (he : ∃ w, G.IsLink _ v w)
        have hf := f.2; rwa [hs] at hf⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        dsimp only; obtain ⟨f, hf, hs⟩ := Classical.choose_spec
          (⟨w, ⟨s(v, w), hw⟩, rfl, rfl⟩ : G.Inc (φ ⟨s(v, w), hw⟩) v)
        rw [φ.injective hf] at hs
        rcases Sym2.eq_iff.mp hs.symm with ⟨_, hww⟩ | ⟨hvw, _⟩
        · exact hww
        · exact absurd hvw (F.ne_of_adj hw))
      right_inv := fun ⟨_, he⟩ ↦ Subtype.ext (by
        dsimp only; obtain ⟨f, hf, hs⟩ := Classical.choose_spec (he : ∃ w, G.IsLink _ v w)
        have heq : (⟨s(v, Classical.choose (he : ∃ w, G.IsLink _ v w)),
            by have hf' := f.2; rw [hs] at hf'; exact hf'⟩ : F.edgeSet) = f := Subtype.ext hs.symm
        rw [heq, hf]) }

/-- Complete multi-hypergraphs admit simple Berge-`k`-factors. -/
theorem hasSimpleBergeKFactorMulti_of_isCompleteMultiHypergraph {H : MultiHypergraph V E}
    (hc : IsCompleteMultiHypergraph H) {k : ℕ} (hk : 1 ≤ k) (heven : Even (k * H.verts.card))
    (hVcard : k + 1 ≤ H.verts.card) : HasSimpleBergeKFactorMulti H k := by
  have hcard : Fintype.card H.verts = H.verts.card := Fintype.card_coe H.verts
  obtain ⟨K, hKk⟩ := exists_isKFactor_top_of_even_mul hk (hcard ▸ hVcard) (hcard ▸ heven)
  obtain ⟨φ, hφ⟩ := isCompleteMultiHypergraph_iff.mp hc
  let emb : K.edgeSet ↪ (⊤ : SimpleGraph H.verts).edgeSet :=
    ⟨fun e ↦ ⟨e.1, SimpleGraph.edgeSet_mono (le_top : K ≤ ⊤) e.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : (⊤ : SimpleGraph H.verts).edgeSet ↦ x.1) h)⟩
  exact ⟨K, SimpleGraph.isKFactor_top_iff.mp hKk, ⟨emb.trans φ, fun e v hv ↦ hφ (emb e) v hv⟩⟩

/-- Complete multi-hypergraphs admit multigraph Berge-`k`-factors. -/
theorem hasBergeKFactorMulti_of_isCompleteMultiHypergraph {H : MultiHypergraph V E}
    (hc : IsCompleteMultiHypergraph H) {k : ℕ} (hk : 1 ≤ k) (heven : Even (k * H.verts.card))
    (hVcard : k + 1 ≤ H.verts.card) : HasBergeKFactorMulti H k :=
  (hasSimpleBergeKFactorMulti_of_isCompleteMultiHypergraph hc
    hk heven hVcard).toHasBergeKFactorMulti

/-- For `k = 1`, a `MultiHypergraph` has a simple Berge-`1`-factor if and only if it has a
multigraph Berge-`1`-factor. -/
theorem hasSimpleBergeKFactorMulti_one_iff_hasBergeKFactorMulti_one (H : MultiHypergraph V E) :
    HasSimpleBergeKFactorMulti H 1 ↔ HasBergeKFactorMulti H 1 := by
  classical
  refine ⟨HasSimpleBergeKFactorMulti.toHasBergeKFactorMulti, ?_⟩
  rintro ⟨F, hF, hdeg⟩
  obtain ⟨hloop, _, hlink⟩ := containsBergeMultiGraph_iff.mp hF
  have _ : F.Loopless := hloop
  have hsimp : F.Simple := ⟨fun e f x y he hf ↦ by
    have h1 := hdeg x
    rw [Nat.cast_one, Set.encard_eq_one] at h1
    obtain ⟨g, hg⟩ := h1
    have heg : e ∈ ({g} : Set H.edges) := hg ▸ ⟨y, he⟩
    have hfg : f ∈ ({g} : Set H.edges) := hg ▸ ⟨y, hf⟩
    rw [Set.mem_singleton_iff] at heg hfg
    exact heg.trans hfg.symm⟩
  let G : SimpleGraph H.verts :=
    { Adj := fun u v ↦ F.Adj u v
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x ⟨ed, hed⟩ ↦ hloop.not_isLoopAt ed x hed⟩ }
  have hadj_edge : ∀ e : G.edgeSet, ∃ ed : H.edges,
      ∃ u v : H.verts, (e : Sym2 H.verts) = s(u, v) ∧ F.IsLink ed u v := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨ed, hed⟩ := he
    exact ⟨ed, u, v, rfl, hed⟩
  let pick : G.edgeSet → H.edges := fun e ↦ Classical.choose (hadj_edge e)
  have hpick_spec : ∀ e : G.edgeSet,
      ∃ u v : H.verts, (e : Sym2 H.verts) = s(u, v) ∧ F.IsLink (pick e) u v :=
    fun e ↦ Classical.choose_spec (hadj_edge e)
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ heq
    obtain ⟨u₁, v₁, hs₁, hl₁⟩ := hpick_spec e₁
    obtain ⟨u₂, v₂, hs₂, hl₂⟩ := hpick_spec e₂
    rw [← heq] at hl₂
    apply Subtype.ext
    rw [hs₁, hs₂, Sym2.eq_iff]
    exact hl₁.eq_and_eq_or_eq_and_eq hl₂
  have hGdeg : ∀ v : H.verts, (G.neighborSet v).encard = 1 := fun v ↦ by
    rw [← Nat.cast_one (R := ℕ∞), ← hdeg v]
    exact Set.encard_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨pick ⟨s(v, w), hw⟩, by
          obtain ⟨u, u', hs, hl⟩ := hpick_spec ⟨s(v, w), hw⟩
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨w, hl⟩
          · exact ⟨w, hl.symm⟩⟩
        invFun := fun ⟨ed, hed⟩ ↦ ⟨Classical.choose (hed : ∃ w, F.IsLink ed v w),
          ⟨ed, Classical.choose_spec (hed : ∃ w, F.IsLink ed v w)⟩⟩
        left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
          dsimp only
          obtain ⟨u, u', hs, hl⟩ := hpick_spec ⟨s(v, w), hw⟩
          have hvw : F.IsLink (pick ⟨s(v, w), hw⟩) v w := by
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hl
            · exact hl.symm
          have hspec := Classical.choose_spec (⟨w, hvw⟩ : F.Inc (pick ⟨s(v, w), hw⟩) v)
          exact (hvw.right_unique hspec).symm)
        right_inv := fun ⟨ed, hed⟩ ↦ Subtype.ext (by
          dsimp only
          have hed' := Classical.choose_spec (hed : ∃ w, F.IsLink ed v w)
          let e₀ : G.edgeSet := ⟨s(v, Classical.choose (hed : ∃ w, F.IsLink ed v w)), ⟨ed, hed'⟩⟩
          obtain ⟨u, u', hs, hl⟩ := hpick_spec e₀
          have hl' : F.IsLink (pick e₀) v (Classical.choose (hed : ∃ w, F.IsLink ed v w)) := by
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hl
            · exact hl.symm
          exact hsimp.eq_of_isLink hl' hed') }
  refine ⟨G, hGdeg, ⟨⟨pick, hpick_inj⟩, fun e w hw ↦ ?_⟩⟩
  obtain ⟨u, v, hs, hl⟩ := hpick_spec e
  have hmem := hlink (pick e) u v hl
  rw [hs, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact hmem.1
  · exact hmem.2


end MultiHypergraphBergeAndCompleteness

section SimpleAndAssociatedProjections

variable {V E : Type*}

/-- Canonical projection of `H : MultiHypergraph V E` onto a simple `Hypergraph V`. -/
@[expose] def toSimpleHypergraph (H : MultiHypergraph V E) : Hypergraph V where
  vertexSet := (H.verts : Set V)
  edgeSet := (fun e : E ↦ (H.inc e : Set V)) '' (H.edges : Set E)
  subset_vertexSet_of_mem_edgeSet' _ := by
    rintro ⟨e, he, rfl⟩; exact Finset.coe_subset.mpr (H.inc_subset_verts he)

/-- Vertex set of `toSimpleHypergraph H`. -/
@[simp] theorem toSimpleHypergraph_vertexSet (H : MultiHypergraph V E) :
    V(toSimpleHypergraph H) = (H.verts : Set V) := (rfl)
/-- Edge set of `toSimpleHypergraph H`. -/
@[simp] theorem toSimpleHypergraph_edgeSet (H : MultiHypergraph V E) :
    E(toSimpleHypergraph H) = (fun e : E ↦ (H.inc e : Set V)) '' (H.edges : Set E) := (rfl)

/-- `toSimpleHypergraph` commutes with vertex deletion. -/
theorem toSimpleHypergraph_delete (H : MultiHypergraph V E) (S : Finset V) :
    toSimpleHypergraph (multiHypergraphDelete H S) =
      hypergraphDelete (toSimpleHypergraph H) (S : Set V) := by
  ext x
  · simp [Set.mem_sdiff]
  · simp only [toSimpleHypergraph_edgeSet, hypergraphDelete_edgeSet, Set.mem_image, Finset.mem_coe,
      mem_multiHypergraphDelete_edges_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨e, ⟨he, hd⟩, heq⟩ ↦ ?_, fun ⟨⟨e, he, heq⟩, hd⟩ ↦ ?_⟩
    · rw [multiHypergraphDelete_inc_of_mem (mem_multiHypergraphDelete_edges_iff.mpr ⟨he, hd⟩)]
        at heq
      exact ⟨⟨e, he, heq⟩, heq ▸ Finset.disjoint_coe.mpr hd⟩
    · have hd' : Disjoint (H.inc e) S := Finset.disjoint_coe.mp (heq ▸ hd)
      exact ⟨e, ⟨he, hd'⟩, by rwa [multiHypergraphDelete_inc_of_mem
        (mem_multiHypergraphDelete_edges_iff.mpr ⟨he, hd'⟩)]⟩

/-- Vertex reachability in `toSimpleHypergraph H` coincides with `H.VertReachable`. -/
theorem vertReachable_toSimpleHypergraph_iff (H : MultiHypergraph V E) (u v : V) :
    (toSimpleHypergraph H).VertReachable u v ↔ H.VertReachable u v := by
  have hadj : (toSimpleHypergraph H).Adj = H.Adj := funext fun _ ↦ funext fun _ ↦ propext (by
    change (∃ s ∈ E(toSimpleHypergraph H), _ ∈ s ∧ _ ∈ s) ↔ _
    simp only [toSimpleHypergraph_edgeSet, MultiHypergraph.adj_def, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hu, hv⟩ ↦ ⟨e, he, hu, hv⟩,
      fun ⟨e, he, hu, hv⟩ ↦ ⟨(H.inc e : Set V), ⟨e, he, rfl⟩, hu, hv⟩⟩)
  simp only [Hypergraph.vertReachable_def, MultiHypergraph.vertReachable_def,
    toSimpleHypergraph_vertexSet, Finset.mem_coe, hadj]

/-- Component count is preserved by `toSimpleHypergraph`. -/
theorem componentCount_toSimpleHypergraph (H : MultiHypergraph V E) :
    (toSimpleHypergraph H).componentCount = H.componentCount := by
  let e : (toSimpleHypergraph H).components ≃ H.components :=
    { toFun := fun ⟨_, hC⟩ ↦ ⟨H.componentOf (Hypergraph.nonempty_of_mem_components hC).choose,
        MultiHypergraph.mem_components_iff.mpr ⟨_, Hypergraph.subset_vertexSet_of_mem_components hC
          (Hypergraph.nonempty_of_mem_components hC).choose_spec, rfl⟩⟩
      invFun := fun ⟨_, hC⟩ ↦ ⟨(toSimpleHypergraph H).componentOf
          (MultiHypergraph.nonempty_of_mem_components hC).choose,
        Hypergraph.mem_components_iff.mpr ⟨_, by
          obtain ⟨w, _, rfl⟩ := MultiHypergraph.mem_components_iff.mp hC
          exact MultiHypergraph.componentOf_subset_verts H w
            (MultiHypergraph.nonempty_of_mem_components hC).choose_spec, rfl⟩⟩
      left_inv := fun ⟨_, hC⟩ ↦ Subtype.ext (by
        have hx := (Hypergraph.nonempty_of_mem_components hC).choose_spec
        have hxV := Hypergraph.subset_vertexSet_of_mem_components hC hx
        have hy := (MultiHypergraph.nonempty_of_mem_components
          (MultiHypergraph.mem_components_iff.mpr ⟨_, hxV, rfl⟩)).choose_spec
        rw [MultiHypergraph.mem_componentOf_iff, ← vertReachable_toSimpleHypergraph_iff] at hy
        exact ((Hypergraph.componentOf_eq_componentOf_iff hxV).mpr hy).symm.trans
          (Hypergraph.componentOf_eq_of_mem_components hC hx))
      right_inv := fun ⟨_, hC⟩ ↦ Subtype.ext (by
        have hx := (MultiHypergraph.nonempty_of_mem_components hC).choose_spec
        obtain ⟨w, _, hw⟩ := MultiHypergraph.mem_components_iff.mp hC
        have hxV : (MultiHypergraph.nonempty_of_mem_components hC).choose ∈
            V(toSimpleHypergraph H) := MultiHypergraph.componentOf_subset_verts H w (hw ▸ hx)
        have hy := (Hypergraph.nonempty_of_mem_components
          (Hypergraph.mem_components_iff.mpr ⟨_, hxV, rfl⟩)).choose_spec
        rw [Hypergraph.mem_componentOf_iff, vertReachable_toSimpleHypergraph_iff] at hy
        exact ((MultiHypergraph.componentOf_eq_componentOf_iff hxV).mpr hy).symm.trans
          (MultiHypergraph.componentOf_eq_of_mem_components hC hx)) }
  rw [Hypergraph.componentCount_def, MultiHypergraph.componentCount_def,
    ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- Having no cutset coincides between `H` and `toSimpleHypergraph H`. -/
theorem hasNoMultiHypergraphCutset_iff_toSimpleHypergraph (H : MultiHypergraph V E) :
    HasNoMultiHypergraphCutset H ↔ HasNoHypergraphCutset (toSimpleHypergraph H) := by
  rw [hasNoMultiHypergraphCutset_iff, hasNoHypergraphCutset_iff]
  refine ⟨fun h S hSV ↦ ?_, fun h S hSV ↦ ?_⟩
  · let Sf := (H.verts.finite_toSet.subset hSV).toFinset
    rw [← (Set.Finite.coe_toFinset _ : (Sf : Set V) = S), ← toSimpleHypergraph_delete,
      componentCount_toSimpleHypergraph]
    exact h Sf (fun _ hv ↦ hSV ((Set.Finite.mem_toFinset _).mp hv))
  · rw [← componentCount_toSimpleHypergraph, toSimpleHypergraph_delete]
    exact h (S : Set V) (Finset.coe_subset.mpr hSV)

/-- `t`-toughness coincides between `H` and `toSimpleHypergraph H`. -/
theorem isMultiHypergraphTough_iff_toSimpleHypergraph (H : MultiHypergraph V E) (t : ℝ) :
    IsMultiHypergraphTough H t ↔ IsHypergraphTough (toSimpleHypergraph H) t := by
  rw [isMultiHypergraphTough_iff, isHypergraphTough_iff]
  refine ⟨fun h S hSV hcomp ↦ ?_, fun h S hSV hcomp ↦ ?_⟩
  · let Sf := (H.verts.finite_toSet.subset hSV).toFinset
    rw [← (Set.Finite.coe_toFinset _ : (Sf : Set V) = S), ← toSimpleHypergraph_delete,
      componentCount_toSimpleHypergraph] at hcomp ⊢
    rw [Set.ncard_coe_finset]; exact h Sf (fun _ hv ↦ hSV ((Set.Finite.mem_toFinset _).mp hv)) hcomp
  · rw [← componentCount_toSimpleHypergraph, toSimpleHypergraph_delete] at hcomp ⊢
    simpa [Set.ncard_coe_finset] using h (S : Set V) (Finset.coe_subset.mpr hSV) hcomp

/-- A Berge-`k`-factor of `toSimpleHypergraph H` lifts to a Berge-`k`-factor of `H`. -/
theorem HasBergeKFactor.toMulti {H : MultiHypergraph V E} {k : ℕ}
    (h : HasBergeKFactor (toSimpleHypergraph H) k) : HasBergeKFactorMulti H k := by
  classical
  rw [hasBergeKFactor_iff] at h; obtain ⟨F, hF, hdeg⟩ := h
  obtain ⟨hloop, _, hlink⟩ := containsBergeGraph_iff.mp hF
  let pick : E(toSimpleHypergraph H) → H.edges := fun s ↦
    ⟨Classical.choose s.2, (Classical.choose_spec s.2).1⟩
  have hpick_val : ∀ s : E(toSimpleHypergraph H), (H.inc (pick s).1 : Set V) = s.1 :=
    fun s ↦ (Classical.choose_spec s.2).2
  have hpick_inj : Function.Injective pick := fun s₁ s₂ hpeq ↦ Subtype.ext
    ((hpick_val s₁).symm.trans ((congrArg (fun e : H.edges ↦ (H.inc e.1 : Set V)) hpeq).trans
      (hpick_val s₂)))
  let F' : Graph H.verts H.edges :=
    { vertexSet := Set.univ
      IsLink := fun e u v ↦ ∃ s : E(toSimpleHypergraph H), pick s = e ∧ F.IsLink s u v
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨s, hs, hl⟩ ↦ ⟨s, hs, hl.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, h₁, hl₁⟩ ⟨_, h₂, hl₂⟩ ↦ by
        subst h₂; rw [hpick_inj h₁] at hl₁; exact hl₁.left_eq_or_eq hl₂
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  refine ⟨F', ⟨⟨fun _ x ⟨_, _, hl⟩ ↦ hloop.not_isLoopAt _ x hl⟩, rfl, fun e u v ⟨s, hs, hl⟩ ↦ ?_⟩,
    fun v ↦ ?_⟩
  · obtain ⟨hu, hv⟩ := hlink s u v hl; rw [← hpick_val s] at hu hv; rw [← hs]; exact ⟨hu, hv⟩
  · rw [← hdeg v]
    have hex : ∀ {e}, e ∈ F'.incidenceSet v → ∃ s, pick s = e ∧ F.Inc s v :=
      fun ⟨w, s, hs, hl⟩ ↦ ⟨s, hs, w, hl⟩
    exact Set.encard_congr
      { toFun := fun ⟨_, he⟩ ↦ ⟨Classical.choose (hex he), (Classical.choose_spec (hex he)).2⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨pick s, by obtain ⟨w, hl⟩ := hs; exact ⟨w, s, rfl, hl⟩⟩
        left_inv := fun ⟨_, he⟩ ↦ Subtype.ext (Classical.choose_spec (hex he)).1
        right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (hpick_inj
          (Classical.choose_spec (hex (by obtain ⟨w, hl⟩ := hs; exact ⟨w, s, rfl, hl⟩))).1) }

/-- When `H.inc` is injective on `H.edges`, `HasBergeKFactorMulti H k` coincides with
`HasBergeKFactor (toSimpleHypergraph H) k`. -/
theorem hasBergeKFactorMulti_iff_toSimpleHypergraph_of_inc_inj {H : MultiHypergraph V E}
    (hinj : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, H.inc e₁ = H.inc e₂ → e₁ = e₂) (k : ℕ) :
    HasBergeKFactorMulti H k ↔ HasBergeKFactor (toSimpleHypergraph H) k := by
  refine ⟨?_, HasBergeKFactor.toMulti⟩
  rw [hasBergeKFactorMulti_iff, hasBergeKFactor_iff]; rintro ⟨F, hF, hdeg⟩
  obtain ⟨hloop, _, hlink⟩ := containsBergeMultiGraph_iff.mp hF
  let eEquiv : H.edges ≃ E(toSimpleHypergraph H) :=
    Equiv.ofBijective (fun e ↦ ⟨(H.inc e.1 : Set V), ⟨e.1, e.2, rfl⟩⟩)
      ⟨fun e₁ e₂ h ↦ Subtype.ext (hinj e₁.1 e₁.2 e₂.1 e₂.2
        (Finset.coe_injective (congrArg (fun s : E(toSimpleHypergraph H) ↦ s.1) h))),
       fun ⟨_, e, he, hs⟩ ↦ ⟨⟨e, he⟩, Subtype.ext hs⟩⟩
  let F' : Graph V(toSimpleHypergraph H) E(toSimpleHypergraph H) :=
    { vertexSet := Set.univ
      IsLink := fun s u v ↦ F.IsLink (eEquiv.symm s) u v
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ h₁.left_eq_or_eq h₂
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  refine ⟨F', containsBergeGraph_iff.mpr ⟨⟨fun _ x h ↦ hloop.not_isLoopAt _ x h⟩, rfl,
    fun s u v h ↦ ?_⟩, fun v ↦ ?_⟩
  · have hm := hlink (eEquiv.symm s) u v h
    rwa [← (congrArg Subtype.val (eEquiv.apply_symm_apply s) :
      (H.inc (eEquiv.symm s).1 : Set V) = s.1)]
  · rw [← hdeg ⟨v.1, v.2⟩]
    exact Set.encard_congr
      { toFun := fun ⟨s, hs⟩ ↦ ⟨eEquiv.symm s, by obtain ⟨w, hw⟩ := hs; exact ⟨w, hw⟩⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨eEquiv e, by
          obtain ⟨w, hw⟩ := he
          exact ⟨w, show F.IsLink (eEquiv.symm (eEquiv e)) v w by
            rw [eEquiv.symm_apply_apply]; exact hw⟩⟩
        left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (eEquiv.apply_symm_apply s)
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (eEquiv.symm_apply_apply e) }

/-- A simple Berge-`k`-factor of `toSimpleHypergraph H` lifts to a simple Berge-`k`-factor of
`H`. -/
theorem HasSimpleBergeKFactor.toMulti {H : MultiHypergraph V E} {k : ℕ}
    (h : HasSimpleBergeKFactor (toSimpleHypergraph H) k) : HasSimpleBergeKFactorMulti H k := by
  classical
  obtain ⟨F, hdeg, hcb⟩ := hasSimpleBergeKFactor_iff.mp h
  obtain ⟨φ, hφ⟩ := containsSimpleBerge_iff.mp hcb
  have hmem : ∀ e : F.edgeSet, ∃ e' ∈ H.edges, (H.inc e' : Set V) = (φ e : Set V) := by
    intro e
    obtain ⟨e', he', heq⟩ := (φ e).2
    exact ⟨e', he', heq⟩
  let pick : F.edgeSet → H.edges := fun e ↦
    ⟨Classical.choose (hmem e), (Classical.choose_spec (hmem e)).1⟩
  have hpick_eq : ∀ e : F.edgeSet, (H.inc (pick e).1 : Set V) = (φ e : Set V) :=
    fun e ↦ (Classical.choose_spec (hmem e)).2
  have hpick_inj : Function.Injective pick := by
    intro e₁ e₂ heq
    apply φ.injective
    apply Subtype.ext
    rw [← hpick_eq e₁, ← hpick_eq e₂, congrArg Subtype.val heq]
  refine ⟨F, hdeg, containsSimpleBergeMulti_iff.mpr ⟨⟨pick, hpick_inj⟩, fun e v hv ↦ ?_⟩⟩
  have hv' := hφ e v hv
  rw [← hpick_eq e] at hv'
  exact Finset.mem_coe.mp hv'

/-- When `H.inc` is injective on `H.edges` and `toSimpleHypergraph H` is linear, simple and
multigraph Berge-`k`-factors of `H` coincide for all `k`. -/
theorem hasSimpleBergeKFactorMulti_iff_hasBergeKFactorMulti_of_inc_inj_isLinear
    {H : MultiHypergraph V E}
    (hinj : ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, H.inc e₁ = H.inc e₂ → e₁ = e₂)
    (hlin : (toSimpleHypergraph H).IsLinear) (k : ℕ) :
    HasSimpleBergeKFactorMulti H k ↔ HasBergeKFactorMulti H k := by
  refine ⟨HasSimpleBergeKFactorMulti.toHasBergeKFactorMulti, fun h ↦ ?_⟩
  rw [hasBergeKFactorMulti_iff_toSimpleHypergraph_of_inc_inj hinj k,
    ← hasSimpleBergeKFactor_iff_hasBergeKFactor_of_isLinear hlin k] at h
  exact h.toMulti


/-- Hypergraph associated with `G[X, Y]` (`arxiv.tex:147-149`): vertices `Y`, edges `X`,
`inc x = N_G(x) ∩ Y`. -/
@[expose] noncomputable def associatedMultiHypergraph [Finite V] (G : SimpleGraph V)
    (X Y : Set V) : MultiHypergraph V V where
  verts := (Set.toFinite Y).toFinset
  edges := (Set.toFinite X).toFinset
  inc x := by classical exact if x ∈ X then (Set.toFinite (G.neighborSet x ∩ Y)).toFinset else ∅
  inc_subset_verts x _ v hv := by
    by_cases hx : x ∈ X
    · simp only [hx, ↓reduceIte, Set.Finite.mem_toFinset, Set.mem_inter_iff] at hv
      exact (Set.Finite.mem_toFinset _).mpr hv.2
    · simp only [hx, ↓reduceIte, Finset.notMem_empty] at hv
  inc_eq_empty_of_notMem x hx := by
    have hxX : x ∉ X := fun h ↦ hx ((Set.Finite.mem_toFinset _).mpr h); simp only [hxX, ↓reduceIte]

/-- Vertex membership in `associatedMultiHypergraph G X Y`. -/
@[simp] theorem mem_associatedMultiHypergraph_verts_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {v : V} : v ∈ (associatedMultiHypergraph G X Y).verts ↔ v ∈ Y := by
  simp [associatedMultiHypergraph]
/-- Edge membership in `associatedMultiHypergraph G X Y`. -/
@[simp] theorem mem_associatedMultiHypergraph_edges_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {x : V} : x ∈ (associatedMultiHypergraph G X Y).edges ↔ x ∈ X := by
  simp [associatedMultiHypergraph]
/-- Incidence membership in `associatedMultiHypergraph G X Y`. -/
@[simp] theorem mem_associatedMultiHypergraph_inc_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {x v : V} :
    v ∈ (associatedMultiHypergraph G X Y).inc x ↔ x ∈ X ∧ v ∈ Y ∧ G.Adj x v := by
  dsimp only [associatedMultiHypergraph]; by_cases hx : x ∈ X <;> simp [hx, and_comm]

/-- `associatedMultiHypergraph G X Y` has nonempty edges iff `G` has no isolated vertices in `X`. -/
theorem associatedMultiHypergraph_hasNonemptyEdges_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) :
    HasNonemptyEdgesMulti (associatedMultiHypergraph G X Y) ↔ NoIsolatedX G X := by
  simp only [hasNonemptyEdgesMulti_iff, mem_associatedMultiHypergraph_edges_iff, Finset.Nonempty,
    mem_associatedMultiHypergraph_inc_iff, noIsolatedX_iff]
  exact ⟨fun h x hx ↦ let ⟨v, _, _, hadj⟩ := h x hx; ⟨v, hadj⟩,
    fun h x hx ↦ let ⟨v, hadj⟩ := h x hx; ⟨v, hx, hXY.mem_of_mem_adj hx hadj, hadj⟩⟩

end SimpleAndAssociatedProjections

section MultiHypergraphLeviBridge

variable {V E : Type*}

/-- Edge side `X = H.edges` in `H.leviGraph`. -/
def leviXMulti (H : MultiHypergraph V E) : Set (H.verts ⊕ H.edges) := Set.range Sum.inr
/-- Definitional unfolding of `leviXMulti`. -/
theorem leviXMulti_def (H : MultiHypergraph V E) : leviXMulti H = Set.range Sum.inr := (rfl)
/-- Membership in `leviXMulti H`. -/
@[simp, grind =] theorem mem_leviXMulti_iff {H : MultiHypergraph V E} {z : H.verts ⊕ H.edges} :
    z ∈ leviXMulti H ↔ ∃ e : H.edges, z = Sum.inr e := by simp [leviXMulti_def, eq_comm]

/-- Vertex side `Y = H.verts` in `H.leviGraph`. -/
def leviYMulti (H : MultiHypergraph V E) : Set (H.verts ⊕ H.edges) := Set.range Sum.inl
/-- Definitional unfolding of `leviYMulti`. -/
theorem leviYMulti_def (H : MultiHypergraph V E) : leviYMulti H = Set.range Sum.inl := (rfl)
/-- Membership in `leviYMulti H`. -/
@[simp, grind =] theorem mem_leviYMulti_iff {H : MultiHypergraph V E} {z : H.verts ⊕ H.edges} :
    z ∈ leviYMulti H ↔ ∃ v : H.verts, z = Sum.inl v := by simp [leviYMulti_def, eq_comm]

/-- `leviXMulti H` and `leviYMulti H` cover `H.verts ⊕ H.edges`. -/
@[simp] theorem leviXMulti_union_leviYMulti (H : MultiHypergraph V E) :
    leviXMulti H ∪ leviYMulti H = Set.univ := by ext (v | e) <;> simp
/-- `(leviYMulti H).ncard = H.verts.card`. -/
@[simp] theorem leviYMulti_ncard (H : MultiHypergraph V E) :
    (leviYMulti H).ncard = H.verts.card := by
  rw [leviYMulti_def, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
/-- `(leviXMulti H).ncard = H.edges.card`. -/
@[simp] theorem leviXMulti_ncard (H : MultiHypergraph V E) :
    (leviXMulti H).ncard = H.edges.card := by
  rw [leviXMulti_def, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
/-- The vertex type of `H.leviGraph` is finite. -/
theorem finite_leviVertsMulti (H : MultiHypergraph V E) : Finite (H.verts ⊕ H.edges) :=
  inferInstance
/-- `H.leviGraph` is bipartite with parts `(leviXMulti H, leviYMulti H)`. -/
theorem leviGraphMulti_isBipartiteWith (H : MultiHypergraph V E) :
    H.leviGraph.IsBipartiteWith (leviXMulti H) (leviYMulti H) := H.isBipartiteWith_leviGraph.symm

/-- If `H` has nonempty edges, `H.leviGraph` has no isolated vertices in `leviXMulti H`. -/
theorem leviGraphMulti_noIsolatedX_of_hasNonemptyEdges {H : MultiHypergraph V E}
    (hH : HasNonemptyEdgesMulti H) : NoIsolatedX H.leviGraph (leviXMulti H) := by
  rw [noIsolatedX_iff]; rintro x hx; obtain ⟨e, rfl⟩ := mem_leviXMulti_iff.mp hx
  obtain ⟨v, hv⟩ := hH e.1 e.2
  exact ⟨Sum.inl ⟨v, H.inc_subset_verts e.2 hv⟩,
    by rwa [SimpleGraph.mem_neighborSet, H.leviGraph_adj_inr_inl]⟩

/-- Component count of `K` equals that of `K.leviGraph` when `HasNonemptyEdgesMulti K`. -/
theorem componentCountMulti_eq_natCard_connectedComponent_leviGraph {K : MultiHypergraph V E}
    (hK : HasNonemptyEdgesMulti K) :
    K.componentCount = Nat.card K.leviGraph.ConnectedComponent := by
  classical
  let rep : K.verts ⊕ K.edges → K.verts := fun
    | Sum.inl v => v
    | Sum.inr e => ⟨(hK e.1 e.2).choose, K.inc_subset_verts e.2 (hK e.1 e.2).choose_spec⟩
  have hrep_adj : ∀ {x y : K.verts ⊕ K.edges}, K.leviGraph.Adj x y →
      K.VertReachable (rep x).1 (rep y).1 := by
    rintro (v | e) (w | f) hadj
    · exact absurd hadj (K.not_leviGraph_adj_inl_inl v w)
    · rw [K.leviGraph_adj_inl_inr] at hadj
      exact MultiHypergraph.VertReachable.of_mem_inc f.2 hadj (hK f.1 f.2).choose_spec
    · rw [K.leviGraph_adj_inr_inl] at hadj
      exact MultiHypergraph.VertReachable.of_mem_inc e.2 (hK e.1 e.2).choose_spec hadj
    · exact absurd hadj (K.not_leviGraph_adj_inr_inr e f)
  have hwalk_reach : ∀ {x y : K.verts ⊕ K.edges}, K.leviGraph.Walk x y →
      K.VertReachable (rep x).1 (rep y).1 := fun p ↦ by
    induction p with
    | nil => exact MultiHypergraph.VertReachable.refl (rep _).2
    | cons hadj _ ih => exact (hrep_adj hadj).trans ih
  have hreach_rep : ∀ x : K.verts ⊕ K.edges, K.leviGraph.Reachable x (Sum.inl (rep x)) := fun
    | Sum.inl _ => SimpleGraph.Reachable.refl _
    | Sum.inr e =>
      SimpleGraph.Adj.reachable ((K.leviGraph_adj_inr_inl e _).mpr (hK e.1 e.2).choose_spec)
  have hvert_levi : ∀ {u v : K.verts}, K.VertReachable u.1 v.1 →
      K.leviGraph.Reachable (Sum.inl u) (Sum.inl v) := fun ⟨_, _, hr⟩ ↦ by
    have key : ∀ {a b : V} (ha : a ∈ K.verts) (hb : b ∈ K.verts), Relation.ReflTransGen K.Adj a b →
        K.leviGraph.Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) := fun ha hb hrel ↦ by
      induction hrel with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail z _ _ hadj ih =>
        obtain ⟨e, he, hz, hw⟩ := hadj; have hzV := K.inc_subset_verts he hz
        exact (ih hzV).trans ((SimpleGraph.Adj.reachable ((K.leviGraph_adj_inl_inr ⟨z, hzV⟩
          ⟨e, he⟩).mpr hz)).trans (SimpleGraph.Adj.reachable ((K.leviGraph_adj_inr_inl ⟨e, he⟩
          ⟨_, hb⟩).mpr hw)))
    exact key _ _ hr
  let eqv : K.leviGraph.ConnectedComponent ≃ K.components :=
    { toFun := fun C ↦ C.liftOn (fun x ↦ ⟨K.componentOf (rep x).1,
        MultiHypergraph.mem_components_iff.mpr ⟨_, (rep x).2, rfl⟩⟩) fun _ _ ⟨p⟩ ↦
        Subtype.ext ((K.componentOf_eq_componentOf_iff (rep _).2).mpr (hwalk_reach p))
      invFun := fun ⟨_, hD⟩ ↦ K.leviGraph.connectedComponentMk (Sum.inl
        ⟨(K.nonempty_of_mem_components hD).choose, by
          obtain ⟨w, _, rfl⟩ := MultiHypergraph.mem_components_iff.mp hD
          exact MultiHypergraph.componentOf_subset_verts K w
            (K.nonempty_of_mem_components hD).choose_spec⟩)
      left_inv := fun C ↦ C.ind fun x ↦ by
        symm; apply SimpleGraph.ConnectedComponent.sound
        have hmem := (K.nonempty_of_mem_components
          (MultiHypergraph.mem_components_iff.mpr ⟨_, (rep x).2, rfl⟩)).choose_spec
        rw [K.mem_componentOf_iff] at hmem; exact (hreach_rep x).trans (hvert_levi hmem)
      right_inv := fun ⟨_, hD⟩ ↦ Subtype.ext
        (K.componentOf_eq_of_mem_components hD (K.nonempty_of_mem_components hD).choose_spec) }
  rw [MultiHypergraph.componentCount_def, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr eqv).symm

/-- Strong deletion in `H.leviGraph` preserves the component count of
`multiHypergraphDelete H S`. -/
theorem strongDeleteCompCount_leviGraphMulti_eq (H : MultiHypergraph V E)
    (hH : HasNonemptyEdgesMulti H) (S : Finset V) :
    strongDeleteCompCount H.leviGraph (Sum.inl '' {v : H.verts | v.1 ∈ S}) =
      (multiHypergraphDelete H S).componentCount := by
  let S_L : Set (H.verts ⊕ H.edges) := Sum.inl '' {v : H.verts | v.1 ∈ S}
  let H' := multiHypergraphDelete H S
  have hmem_inl : ∀ v : H.verts, Sum.inl v ∈ (strongDeleteVerts H.leviGraph S_L)ᶜ ↔
      v.1 ∈ H'.verts := fun v ↦ by
    rw [Set.mem_compl_iff, mem_strongDeleteVerts_iff, mem_multiHypergraphDelete_verts_iff]
    refine ⟨fun h ↦ ⟨v.2, fun hvS ↦ h (Or.inl ⟨v, hvS, rfl⟩)⟩, ?_⟩
    rintro ⟨_, hvS⟩ (⟨u, hu, heq⟩ | ⟨_, ⟨u, _, rfl⟩, hadj⟩)
    · exact hvS ((Sum.inl_injective heq) ▸ hu)
    · exact H.not_leviGraph_adj_inl_inl u v hadj
  have hmem_inr : ∀ e : H.edges, Sum.inr e ∈ (strongDeleteVerts H.leviGraph S_L)ᶜ ↔
      e.1 ∈ H'.edges := fun e ↦ by
    rw [Set.mem_compl_iff, mem_strongDeleteVerts_iff, mem_multiHypergraphDelete_edges_iff]
    refine ⟨fun h ↦ ⟨e.2, Finset.disjoint_left.mpr fun x hxe hxS ↦ h (Or.inr ⟨Sum.inl ⟨x,
      H.inc_subset_verts e.2 hxe⟩, ⟨⟨x, H.inc_subset_verts e.2 hxe⟩, hxS, rfl⟩,
      (H.leviGraph_adj_inl_inr _ _).mpr hxe⟩)⟩, ?_⟩
    rintro ⟨_, hd⟩ (⟨_, _, heq⟩ | ⟨_, ⟨u, huS, rfl⟩, hadj⟩)
    · cases heq
    · rw [H.leviGraph_adj_inl_inr] at hadj; exact Finset.disjoint_left.mp hd hadj huS
  let eIso : H'.leviGraph ≃g H.leviGraph.induce (strongDeleteVerts H.leviGraph S_L)ᶜ :=
    { toFun := fun
        | Sum.inl v => ⟨Sum.inl ⟨v.1, (mem_multiHypergraphDelete_verts_iff.mp v.2).1⟩,
            (hmem_inl _).mpr v.2⟩
        | Sum.inr e => ⟨Sum.inr ⟨e.1, (mem_multiHypergraphDelete_edges_iff.mp e.2).1⟩,
            (hmem_inr _).mpr e.2⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | Sum.inl v, hv => Sum.inl ⟨v.1, (hmem_inl v).mp hv⟩
        | Sum.inr e, he => Sum.inr ⟨e.1, (hmem_inr e).mp he⟩
      left_inv := fun x ↦ by rcases x with _ | _ <;> rfl
      right_inv := fun ⟨z, _⟩ ↦ by rcases z with _ | _ <;> rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with v | e <;> rcases y with w | f
        · simp [H.not_leviGraph_adj_inl_inl, H'.not_leviGraph_adj_inl_inl]
        · change H.leviGraph.Adj (Sum.inl ⟨v.1, _⟩) (Sum.inr ⟨f.1, _⟩) ↔
              H'.leviGraph.Adj (Sum.inl v) (Sum.inr f)
          rw [H.leviGraph_adj_inl_inr, H'.leviGraph_adj_inl_inr,
            multiHypergraphDelete_inc_of_mem f.2]
        · change H.leviGraph.Adj (Sum.inr ⟨e.1, _⟩) (Sum.inl ⟨w.1, _⟩) ↔
              H'.leviGraph.Adj (Sum.inr e) (Sum.inl w)
          rw [H.leviGraph_adj_inr_inl, H'.leviGraph_adj_inr_inl,
            multiHypergraphDelete_inc_of_mem e.2]
        · simp [H.not_leviGraph_adj_inr_inr, H'.not_leviGraph_adj_inr_inr] }
  rw [strongDeleteCompCount_def, SimpleGraph.componentsCard_def,
    ← Nat.card_congr eIso.connectedComponentEquiv,
    ← componentCountMulti_eq_natCard_connectedComponent_leviGraph
      (HasNonemptyEdgesMulti.multiHypergraphDelete hH S)]

private lemma image_inl_ncard_eq (H : MultiHypergraph V E) {S : Finset V} (hSV : S ⊆ H.verts) :
    (Sum.inl '' {v : H.verts | v.1 ∈ S} : Set (H.verts ⊕ H.edges)).ncard = S.card := by
  have hcoe : Subtype.val '' {v : H.verts | v.1 ∈ S} = (S : Set V) := by
    ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Finset.mem_coe]
    exact ⟨fun ⟨_, _, hvS, rfl⟩ ↦ hvS, fun hvS ↦ ⟨v, hSV hvS, hvS, rfl⟩⟩
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,
    ← Set.ncard_image_of_injective _ Subtype.val_injective, hcoe, Set.ncard_coe_finset]

private lemma leviYMulti_subset_lift (H : MultiHypergraph V E) {S' : Set (H.verts ⊕ H.edges)}
    (hS' : S' ⊆ leviYMulti H) :
    ∃ S : Finset V, S ⊆ H.verts ∧ S' = Sum.inl '' {v : H.verts | v.1 ∈ S} ∧ S'.ncard = S.card := by
  classical
  let T : Set V := {v : V | ∃ hv : v ∈ H.verts, Sum.inl ⟨v, hv⟩ ∈ S'}
  have hTV : T ⊆ H.verts := fun _ ⟨hv, _⟩ ↦ hv
  let S : Finset V := (H.verts.finite_toSet.subset hTV).toFinset
  have hSV : S ⊆ H.verts := fun _ hv ↦ hTV ((Set.Finite.mem_toFinset _).mp hv)
  have hS'_eq : S' = Sum.inl '' {v : H.verts | v.1 ∈ S} := by
    ext z; refine ⟨fun hz ↦ ?_, fun ⟨v, hvS, hvz⟩ ↦ hvz ▸ ((Set.Finite.mem_toFinset _).mp hvS).2⟩
    obtain ⟨v, hv⟩ := mem_leviYMulti_iff.mp (hS' hz); subst hv
    exact ⟨v, (Set.Finite.mem_toFinset _).mpr ⟨v.2, hz⟩, rfl⟩
  exact ⟨S, hSV, hS'_eq, hS'_eq ▸ image_inl_ncard_eq H hSV⟩

/-- `IsMultiHypergraphTough H t` coincides with `IsYTough H.leviGraph (leviYMulti H) t`. -/
theorem isMultiHypergraphTough_iff_leviGraph_isYTough (H : MultiHypergraph V E)
    (hH : HasNonemptyEdgesMulti H) (t : ℝ) :
    IsMultiHypergraphTough H t ↔ IsYTough H.leviGraph (leviYMulti H) t := by
  rw [isMultiHypergraphTough_iff, isYTough_iff]; constructor
  · intro htough S' hS'; obtain ⟨hS'Y, hcomp⟩ := isYCutset_iff.mp hS'
    obtain ⟨S, hSV, hS'_eq, hS_nc⟩ := leviYMulti_subset_lift H hS'Y
    rw [hS'_eq, strongDeleteCompCount_leviGraphMulti_eq H hH S] at hcomp
    have hineq := htough S hSV hcomp
    rw [← strongDeleteCompCount_leviGraphMulti_eq H hH S, ← hS'_eq] at hineq; rwa [hS_nc]
  · intro hYtough S hSV hcomp
    let S' : Set (H.verts ⊕ H.edges) := Sum.inl '' {v : H.verts | v.1 ∈ S}
    have hineq := hYtough S' (isYCutset_iff.mpr
      ⟨by rintro _ ⟨v, _, rfl⟩; simp, by rwa [strongDeleteCompCount_leviGraphMulti_eq H hH S]⟩)
    rwa [strongDeleteCompCount_leviGraphMulti_eq H hH S, image_inl_ncard_eq H hSV] at hineq

/-- `IsMultiHypergraphTough H t` coincides with `IsYTough` on
`(stripEmptyEdgesMulti H).leviGraph`. -/
theorem isMultiHypergraphTough_stripEmptyEdgesMulti_leviGraph (H : MultiHypergraph V E) (t : ℝ) :
    IsMultiHypergraphTough H t ↔
      IsYTough (stripEmptyEdgesMulti H).leviGraph (leviYMulti (stripEmptyEdgesMulti H)) t :=
  (isMultiHypergraphTough_stripEmptyEdgesMulti_iff H t).symm.trans
    (isMultiHypergraphTough_iff_leviGraph_isYTough (stripEmptyEdgesMulti H)
      (stripEmptyEdgesMulti_hasNonemptyEdges H) t)

/-- `IsMultiHypergraphTough H t` iff `(t : EReal) ≤ yToughness` on
`(stripEmptyEdgesMulti H).leviGraph`. -/
theorem isMultiHypergraphTough_iff_coe_le_yToughness (H : MultiHypergraph V E) (t : ℝ) :
    IsMultiHypergraphTough H t ↔
      ((t : ℝ) : EReal) ≤
        yToughness (stripEmptyEdgesMulti H).leviGraph (leviYMulti (stripEmptyEdgesMulti H)) :=
  (isMultiHypergraphTough_stripEmptyEdgesMulti_leviGraph H t).trans coe_le_yToughness_iff.symm

/-- `HasNoMultiHypergraphCutset H` coincides with non-existence of a `Y`-cutset in `H.leviGraph`. -/
theorem hasNoMultiHypergraphCutset_iff_not_exists_isYCutset (H : MultiHypergraph V E)
    (hH : HasNonemptyEdgesMulti H) :
    HasNoMultiHypergraphCutset H ↔ ¬ ∃ S, IsYCutset H.leviGraph (leviYMulti H) S := by
  rw [hasNoMultiHypergraphCutset_iff]; constructor
  · rintro hno ⟨S', hS'⟩; obtain ⟨hS'Y, hcomp⟩ := isYCutset_iff.mp hS'
    obtain ⟨S, hSV, hS'_eq, _⟩ := leviYMulti_subset_lift H hS'Y
    rw [hS'_eq, strongDeleteCompCount_leviGraphMulti_eq H hH S] at hcomp
    exact absurd (hno S hSV) (by omega)
  · intro hno S hSV; by_contra hlt
    refine hno ⟨Sum.inl '' {v : H.verts | v.1 ∈ S}, isYCutset_iff.mpr
      ⟨by rintro _ ⟨v, _, rfl⟩; simp, ?_⟩⟩
    rw [strongDeleteCompCount_leviGraphMulti_eq H hH S]; omega

/-- `HasNoMultiHypergraphCutset H` coincides with non-existence of a `Y`-cutset in
`(stripEmptyEdgesMulti H).leviGraph`. -/
theorem hasNoMultiHypergraphCutset_stripEmptyEdgesMulti_iff_not_exists_isYCutset
    (H : MultiHypergraph V E) :
    HasNoMultiHypergraphCutset H ↔
      ¬ ∃ S, IsYCutset (stripEmptyEdgesMulti H).leviGraph
        (leviYMulti (stripEmptyEdgesMulti H)) S :=
  (hasNoMultiHypergraphCutset_stripEmptyEdgesMulti_iff H).symm.trans
    (hasNoMultiHypergraphCutset_iff_not_exists_isYCutset (stripEmptyEdgesMulti H)
      (stripEmptyEdgesMulti_hasNonemptyEdges H))

/-- Exact incidence equivalence (`arxiv.tex:187-188`): `H` has a Berge-`k`-factor iff
`H.leviGraph` has a `({0,2}, k)`-factor. -/
theorem hasBergeKFactorMulti_iff_leviGraph_hasTwoKFactor (H : MultiHypergraph V E) (k : ℕ) :
    HasBergeKFactorMulti H k ↔ HasTwoKFactor H.leviGraph (leviXMulti H) (leviYMulti H) k := by
  rw [hasBergeKFactorMulti_iff, hasTwoKFactor_iff]; constructor
  · rintro ⟨F, hF, hdeg⟩
    let G' : SimpleGraph (H.verts ⊕ H.edges) :=
      { Adj := fun x y ↦ match x, y with
          | Sum.inl v, Sum.inr e => F.Inc e v
          | Sum.inr e, Sum.inl v => F.Inc e v
          | _, _ => False
        symm := ⟨fun x y h ↦ by rcases x with v | e <;> rcases y with w | f <;> exact h⟩
        loopless := ⟨fun x h ↦ by rcases x with v | e <;> exact h⟩ }
    refine ⟨G', isTwoKFactor_iff.mpr ⟨fun x y hadj ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
    · cases x <;> cases y <;> simp only [G', H.leviGraph_adj_inl_inr, H.leviGraph_adj_inr_inl]
        at hadj ⊢ <;> obtain ⟨_, hw⟩ := hadj <;> exact (hF.2.2 _ _ _ hw).1
    · obtain ⟨e, rfl⟩ := mem_leviXMulti_iff.mp hx
      have hns : G'.neighborSet (Sum.inr e) = Sum.inl '' {v : H.verts | F.Inc e v} := by
        ext z; rcases z with v | f <;> simp [G', SimpleGraph.mem_neighborSet]
      rw [hns, Sum.inl_injective.encard_image]
      by_cases heE : e ∈ F.edgeSet
      · obtain ⟨u, v, huv⟩ := F.exists_isLink_of_mem_edgeSet heE
        have hset : {w : H.verts | F.Inc e w} = {u, v} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun hw ↦ hw.eq_or_eq_of_isLink huv,
            by rintro (rfl | rfl) <;> [exact huv.inc_left; exact huv.inc_right]⟩
        have _ := hF.1; rw [hset, Set.encard_pair huv.ne]; exact Or.inr rfl
      · have hset : {w : H.verts | F.Inc e w} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hw ↦ heE hw.edge_mem
        rw [hset, Set.encard_empty]; exact Or.inl rfl
    · obtain ⟨v, rfl⟩ := mem_leviYMulti_iff.mp hy
      have hns : G'.neighborSet (Sum.inl v) = Sum.inr '' F.incidenceSet v := by
        ext z; rcases z with u | e <;> simp [G', SimpleGraph.mem_neighborSet,
          Graph.mem_incidenceSet]
      rw [hns, Sum.inr_injective.encard_image, hdeg v]
  · rintro ⟨G', hG'⟩; obtain ⟨hG'le, hX, hY⟩ := isTwoKFactor_iff.mp hG'
    let F : Graph H.verts H.edges :=
      { vertexSet := Set.univ
        edgeSet := {e : H.edges | (G'.neighborSet (Sum.inr e)).encard = 2}
        IsLink := fun e u v ↦ u ≠ v ∧ G'.neighborSet (Sum.inr e) = {Sum.inl u, Sum.inl v}
        isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨hn, hs⟩ ↦ ⟨hn.symm, hs.trans (Set.pair_comm _ _)⟩⟩
        eq_or_eq_of_isLink_of_isLink := fun _ x _ z w ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ by
          have hm : Sum.inl x ∈ ({Sum.inl z, Sum.inl w} : Set (H.verts ⊕ H.edges)) := by
            rw [← h₂, h₁]; exact Set.mem_insert _ _
          rcases hm with h | h <;> [exact Or.inl (Sum.inl_injective h);
            exact Or.inr (Sum.inl_injective h)]
        edge_mem_iff_exists_isLink := fun e ↦ ⟨fun h2 ↦ by
          obtain ⟨a, b, hab, hs⟩ := Set.encard_eq_two.mp h2
          have ha := hG'le (show a ∈ G'.neighborSet (Sum.inr e) by rw [hs]; simp)
          have hb := hG'le (show b ∈ G'.neighborSet (Sum.inr e) by rw [hs]; simp)
          rcases a with u | a' <;> rcases b with v | b'
          · exact ⟨u, v, fun h ↦ hab (congrArg Sum.inl h), hs⟩
          · exact absurd hb (H.not_leviGraph_adj_inr_inr e b')
          · exact absurd ha (H.not_leviGraph_adj_inr_inr e a')
          · exact absurd ha (H.not_leviGraph_adj_inr_inr e a'),
          fun ⟨_, _, hn, hs⟩ ↦ by
            change (G'.neighborSet (Sum.inr e)).encard = 2
            rw [hs, Set.encard_pair (Sum.inl_injective.ne hn)]⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    refine ⟨F, ⟨⟨fun _ _ ⟨hn, _⟩ ↦ hn rfl⟩, rfl, fun e u v ⟨_, hs⟩ ↦
      ⟨(H.leviGraph_adj_inr_inl e u).mp (hG'le (show Sum.inl u ∈ G'.neighborSet (Sum.inr e)
        by rw [hs]; simp)),
       (H.leviGraph_adj_inr_inl e v).mp (hG'le (show Sum.inl v ∈ G'.neighborSet (Sum.inr e)
        by rw [hs]; simp))⟩⟩, fun v ↦ ?_⟩
    rw [← hY (Sum.inl v) (mem_leviYMulti_iff.mpr ⟨v, rfl⟩)]
    have hns : G'.neighborSet (Sum.inl v) = Sum.inr '' F.incidenceSet v := by
      ext z; rcases z with u | e
      · exact ⟨fun hu ↦ absurd (hG'le hu) (H.not_leviGraph_adj_inl_inl v u),
          fun ⟨_, _, h⟩ ↦ by cases h⟩
      · simp only [Set.mem_image, Graph.mem_incidenceSet, SimpleGraph.mem_neighborSet]
        refine ⟨fun hadj ↦ ⟨e, ?_, rfl⟩, fun ⟨_, ⟨_, _, hs⟩, heq⟩ ↦ ?_⟩
        · have he2 := (hX (Sum.inr e) (mem_leviXMulti_iff.mpr ⟨e, rfl⟩)).resolve_left
            (Set.encard_ne_zero.mpr ⟨Sum.inl v, hadj.symm⟩)
          obtain ⟨a, b, hab, hs⟩ := Set.encard_eq_two.mp he2
          have ha := hG'le (show a ∈ G'.neighborSet (Sum.inr e) by rw [hs]; simp)
          have hb := hG'le (show b ∈ G'.neighborSet (Sum.inr e) by rw [hs]; simp)
          rcases a with u | a' <;> rcases b with w | b'
          · have hvmem : Sum.inl v ∈ ({Sum.inl u, Sum.inl w} : Set (H.verts ⊕ H.edges)) :=
              hs ▸ hadj.symm
            rcases hvmem with hvu | hvw
            · cases Sum.inl_injective hvu; exact ⟨w, fun h ↦ hab (congrArg Sum.inl h), hs⟩
            · cases Sum.inl_injective hvw
              exact ⟨u, fun h ↦ hab (congrArg Sum.inl h.symm), hs.trans (Set.pair_comm _ _)⟩
          · exact absurd hb (H.not_leviGraph_adj_inr_inr e b')
          · exact absurd ha (H.not_leviGraph_adj_inr_inr e a')
          · exact absurd ha (H.not_leviGraph_adj_inr_inr e a')
        · cases heq; exact (show Sum.inl v ∈ G'.neighborSet (Sum.inr e) by rw [hs]; simp).symm
    rw [hns, Sum.inr_injective.encard_image]

/-- A `({0,2}, k)`-factor of `(stripEmptyEdgesMulti H).leviGraph` yields a Berge-`k`-factor of
`H`. -/
theorem hasBergeKFactorMulti_of_stripEmptyEdges_leviGraph_hasTwoKFactor
    {H : MultiHypergraph V E} {k : ℕ}
    (h2k : HasTwoKFactor (stripEmptyEdgesMulti H).leviGraph
      (leviXMulti (stripEmptyEdgesMulti H)) (leviYMulti (stripEmptyEdgesMulti H)) k) :
    HasBergeKFactorMulti H k :=
  (hasBergeKFactorMulti_stripEmptyEdgesMulti_iff H k).mp
    ((hasBergeKFactorMulti_iff_leviGraph_hasTwoKFactor (stripEmptyEdgesMulti H) k).mpr h2k)

/-- Every `MultiHypergraph` with no cutset admits a Berge-`k`-factor when `1 ≤ k`,
`Even (k * H.verts.card)`, and `k + 1 ≤ H.verts.card`. -/
theorem hasBergeKFactorMulti_of_hasNoMultiHypergraphCutset {H : MultiHypergraph V E} {k : ℕ}
    (hk : 1 ≤ k) (hnoCut : HasNoMultiHypergraphCutset H) (heven : Even (k * H.verts.card))
    (hVcard : k + 1 ≤ H.verts.card) : HasBergeKFactorMulti H k := by
  let H' := stripEmptyEdgesMulti H
  have _ : Finite (H'.verts ⊕ H'.edges) := finite_leviVertsMulti H'
  exact hasBergeKFactorMulti_of_stripEmptyEdges_leviGraph_hasTwoKFactor
    (hasTwoKFactor_of_not_exists_isYCutset (leviGraphMulti_isBipartiteWith H') hk
      (by simpa [H'] using heven) (by simpa [H'] using hVcard)
      ((hasNoMultiHypergraphCutset_stripEmptyEdgesMulti_iff_not_exists_isYCutset H).mp hnoCut))

/-- Graph isomorphism `(associatedMultiHypergraph G X Y).leviGraph ≃g G` when `G` is bipartite with
`X ∪ Y = Set.univ` (`arxiv.tex:147-149`). -/
noncomputable def associatedMultiHypergraphLeviGraphIso [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) :
    (associatedMultiHypergraph G X Y).leviGraph ≃g G := by
  classical
  let H := associatedMultiHypergraph G X Y
  exact
    { toFun := fun | Sum.inl v => v.1 | Sum.inr x => x.1
      invFun := fun z ↦ if hz : z ∈ Y
        then Sum.inl ⟨z, mem_associatedMultiHypergraph_verts_iff.mpr hz⟩
        else Sum.inr ⟨z, mem_associatedMultiHypergraph_edges_iff.mpr
          (((Set.mem_union z X Y).mp (hcov ▸ Set.mem_univ z)).resolve_right hz)⟩
      left_inv := fun z ↦ by
        rcases z with v | x
        · simp [mem_associatedMultiHypergraph_verts_iff.mp v.2]
        · simp [Set.disjoint_left.mp hXY.disjoint (mem_associatedMultiHypergraph_edges_iff.mp x.2)]
      right_inv := fun z ↦ by dsimp only; split_ifs <;> rfl
      map_rel_iff' := fun {a b} ↦ by
        rcases a with v | x <;> rcases b with w | y
        · exact iff_of_false (fun h ↦ Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj'
            (mem_associatedMultiHypergraph_verts_iff.mp w.2) h)
            (mem_associatedMultiHypergraph_verts_iff.mp v.2)) (H.not_leviGraph_adj_inl_inl v w)
        · rw [H.leviGraph_adj_inl_inr, mem_associatedMultiHypergraph_inc_iff]
          exact ⟨fun h ↦ ⟨mem_associatedMultiHypergraph_edges_iff.mp y.2,
            mem_associatedMultiHypergraph_verts_iff.mp v.2, h.symm⟩, fun h ↦ h.2.2.symm⟩
        · rw [H.leviGraph_adj_inr_inl, mem_associatedMultiHypergraph_inc_iff]
          exact ⟨fun h ↦ ⟨mem_associatedMultiHypergraph_edges_iff.mp x.2,
            mem_associatedMultiHypergraph_verts_iff.mp w.2, h⟩, fun h ↦ h.2.2⟩
        · exact iff_of_false (fun h ↦ Set.disjoint_left.mp hXY.disjoint
            (mem_associatedMultiHypergraph_edges_iff.mp y.2) (hXY.mem_of_mem_adj
              (mem_associatedMultiHypergraph_edges_iff.mp x.2) h))
                (H.not_leviGraph_adj_inr_inr x y) }

/-- Application of `associatedMultiHypergraphLeviGraphIso` on `Sum.inl`. -/
@[simp] theorem associatedMultiHypergraph_leviGraphIso_inl [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (v : (associatedMultiHypergraph G X Y).verts) :
    associatedMultiHypergraphLeviGraphIso hXY hcov (Sum.inl v) = v.1 := by
  dsimp [associatedMultiHypergraphLeviGraphIso]

/-- Application of `associatedMultiHypergraphLeviGraphIso` on `Sum.inr`. -/
@[simp] theorem associatedMultiHypergraph_leviGraphIso_inr [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (x : (associatedMultiHypergraph G X Y).edges) :
    associatedMultiHypergraphLeviGraphIso hXY hcov (Sum.inr x) = x.1 := by
  dsimp [associatedMultiHypergraphLeviGraphIso]

private lemma iso_strongDeleteCompCount_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (S : Set V₁) :
    strongDeleteCompCount G₂ (e '' S) = strongDeleteCompCount G₁ S := by
  have himg : strongDeleteVerts G₂ (e '' S) = e '' strongDeleteVerts G₁ S := by
    ext w; simp only [mem_strongDeleteVerts_iff, Set.mem_image]; constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, hadj⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨e.symm w, Or.inr ⟨v, hv, by rw [← e.map_rel_iff]; simpa using hadj⟩,
          e.apply_symm_apply w⟩
    · rintro ⟨v, (hv | ⟨u, hu, hadj⟩), rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨e u, ⟨u, hu, rfl⟩, e.map_rel_iff.mpr hadj⟩
  have hcompl : (strongDeleteVerts G₂ (e '' S))ᶜ = e '' (strongDeleteVerts G₁ S)ᶜ := by
    rw [himg]; ext w
    exact ⟨fun hw ↦ ⟨e.symm w, fun h ↦ hw ⟨_, h, e.apply_symm_apply w⟩, e.apply_symm_apply w⟩,
      fun ⟨_, hv, heq⟩ ⟨_, hu, heq'⟩ ↦ hv (e.injective (heq.trans heq'.symm) ▸ hu)⟩
  let eInd : G₁.induce (strongDeleteVerts G₁ S)ᶜ ≃g G₂.induce (strongDeleteVerts G₂ (e '' S))ᶜ :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, hcompl ▸ ⟨v, hv, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun h ↦ hw (himg ▸ ⟨e.symm w, h, e.apply_symm_apply w⟩)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
      map_rel_iff' := fun {_ _} ↦ by simp [e.map_rel_iff] }
  rw [strongDeleteCompCount_def, strongDeleteCompCount_def, SimpleGraph.componentsCard_def,
    SimpleGraph.componentsCard_def, ← Nat.card_congr eInd.connectedComponentEquiv]

private lemma iso_isYTough_mp {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {Y₁ : Set V₁} {Y₂ : Set V₂} (hY : e '' Y₁ = Y₂) (t : ℝ)
    (h : IsYTough G₁ Y₁ t) : IsYTough G₂ Y₂ t := by
  rw [isYTough_iff] at h ⊢; intro S₂ hS₂
  obtain ⟨hS₂Y, hcomp⟩ := isYCutset_iff.mp hS₂
  have hS₁Y : e ⁻¹' S₂ ⊆ Y₁ := fun _ hx ↦ by
    obtain ⟨y, hy, heq⟩ := hY ▸ hS₂Y hx; exact (e.injective heq) ▸ hy
  have himg : e '' (e ⁻¹' S₂) = S₂ := e.toEquiv.image_preimage S₂
  rw [← himg, iso_strongDeleteCompCount_eq e] at hcomp ⊢
  rw [Set.ncard_image_of_injective _ e.injective]
  exact h (e ⁻¹' S₂) (isYCutset_iff.mpr ⟨hS₁Y, hcomp⟩)

private lemma iso_hasTwoKFactor_mp {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {X₁ Y₁ : Set V₁} {X₂ Y₂ : Set V₂} (hX : e '' X₁ = X₂) (hY : e '' Y₁ = Y₂)
    (k : ℕ) (h : HasTwoKFactor G₁ X₁ Y₁ k) : HasTwoKFactor G₂ X₂ Y₂ k := by
  rw [hasTwoKFactor_iff] at h ⊢; obtain ⟨F₁, hF₁⟩ := h
  obtain ⟨hFle, hFX, hFY⟩ := isTwoKFactor_iff.mp hF₁
  refine ⟨F₁.map e.toEquiv.toEmbedding, isTwoKFactor_iff.mpr
    ⟨fun _ _ ⟨_, _, _, hab, ha, hb⟩ ↦ ha ▸ hb ▸ e.map_rel_iff.mpr (hFle hab),
     fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨x₁, hx₁, rfl⟩ := hX ▸ hx
    have hns := F₁.neighborSet_map e.toEquiv.toEmbedding x₁
    change (F₁.map e.toEquiv.toEmbedding).neighborSet (e x₁) = _ at hns
    rw [hns, e.toEquiv.toEmbedding.injective.encard_image]; exact hFX x₁ hx₁
  · obtain ⟨y₁, hy₁, rfl⟩ := hY ▸ hy
    have hns := F₁.neighborSet_map e.toEquiv.toEmbedding y₁
    change (F₁.map e.toEquiv.toEmbedding).neighborSet (e y₁) = _ at hns
    rw [hns, e.toEquiv.toEmbedding.injective.encard_image]; exact hFY y₁ hy₁

private lemma associatedMultiHypergraph_levi_images [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) :
    let e := associatedMultiHypergraphLeviGraphIso hXY hcov
    let H := associatedMultiHypergraph G X Y
    e '' leviXMulti H = X ∧ e '' leviYMulti H = Y := by
  intro e H; constructor
  · ext x; refine ⟨fun ⟨_, hz, hx⟩ ↦ ?_, fun hx ↦ ⟨Sum.inr ⟨x, by simpa⟩, by simp, ?_⟩⟩
    · obtain ⟨x', rfl⟩ := mem_leviXMulti_iff.mp hz
      dsimp only [e] at hx; rw [associatedMultiHypergraph_leviGraphIso_inr] at hx
      exact hx ▸ mem_associatedMultiHypergraph_edges_iff.mp x'.2
    · exact associatedMultiHypergraph_leviGraphIso_inr hXY hcov _
  · ext y; refine ⟨fun ⟨_, hz, hy⟩ ↦ ?_, fun hy ↦ ⟨Sum.inl ⟨y, by simpa⟩, by simp, ?_⟩⟩
    · obtain ⟨y', rfl⟩ := mem_leviYMulti_iff.mp hz
      dsimp only [e] at hy; rw [associatedMultiHypergraph_leviGraphIso_inl] at hy
      exact hy ▸ mem_associatedMultiHypergraph_verts_iff.mp y'.2
    · exact associatedMultiHypergraph_leviGraphIso_inl hXY hcov _

/-- `t`-toughness of `associatedMultiHypergraph G X Y` coincides with `IsYTough G Y t`. -/
theorem associatedMultiHypergraph_isMultiHypergraphTough_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    (t : ℝ) : IsMultiHypergraphTough (associatedMultiHypergraph G X Y) t ↔ IsYTough G Y t := by
  let e := associatedMultiHypergraphLeviGraphIso hXY hcov
  have hY : e '' leviYMulti (associatedMultiHypergraph G X Y) = Y :=
    (associatedMultiHypergraph_levi_images hXY hcov).2
  refine (isMultiHypergraphTough_iff_leviGraph_isYTough _
    ((associatedMultiHypergraph_hasNonemptyEdges_iff hXY).mpr hno) t).trans
    ⟨iso_isYTough_mp e hY t, iso_isYTough_mp e.symm
      ((congrArg (e.symm '' ·) hY.symm).trans (by simp [Set.image_image])) t⟩

/-- Existence of a Berge-`k`-factor in `associatedMultiHypergraph G X Y` coincides with
`HasTwoKFactor G X Y k`. -/
theorem associatedMultiHypergraph_hasBergeKFactorMulti_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (k : ℕ) :
    HasBergeKFactorMulti (associatedMultiHypergraph G X Y) k ↔ HasTwoKFactor G X Y k := by
  obtain ⟨hX, hY⟩ := associatedMultiHypergraph_levi_images hXY hcov
  let e := associatedMultiHypergraphLeviGraphIso hXY hcov
  refine (hasBergeKFactorMulti_iff_leviGraph_hasTwoKFactor _ k).trans
    ⟨iso_hasTwoKFactor_mp e hX hY k, iso_hasTwoKFactor_mp e.symm
      ((congrArg (e.symm '' ·) hX.symm).trans (by simp [e, Set.image_image]))
      ((congrArg (e.symm '' ·) hY.symm).trans (by simp [e, Set.image_image])) k⟩

end MultiHypergraphLeviBridge

section MultiHypergraphIntendedWitness

private def witnessMultiLoopParallel : MultiHypergraph (Fin 4) (Fin 7) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {0, 1} | 2 => {1, 2} | 3 => {2, 3} | 4 => {0, 3}
      | 5 => {0, 1, 2} | 6 => {0}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma witnessMultiLoopParallel_isConnected : witnessMultiLoopParallel.IsConnected := by
  have h01 := MultiHypergraph.VertReachable.of_mem_inc (H := witnessMultiLoopParallel)
    (e := 0) (u := 0) (v := 1) (Finset.mem_univ _) (by decide) (by decide)
  have h12 := MultiHypergraph.VertReachable.of_mem_inc (H := witnessMultiLoopParallel)
    (e := 2) (u := 1) (v := 2) (Finset.mem_univ _) (by decide) (by decide)
  have h23 := MultiHypergraph.VertReachable.of_mem_inc (H := witnessMultiLoopParallel)
    (e := 3) (u := 2) (v := 3) (Finset.mem_univ _) (by decide) (by decide)
  have hr : ∀ x : Fin 4, witnessMultiLoopParallel.VertReachable x 1 := fun x ↦ by
    fin_cases x <;> [exact h01; exact MultiHypergraph.VertReachable.refl (Finset.mem_univ _);
      exact h12.symm; exact h23.symm.trans h12.symm]
  exact ⟨⟨1, Finset.mem_univ _⟩, fun u _ v _ ↦ (hr u).trans (hr v).symm⟩

private lemma witnessMultiLoopParallel_cutset :
    2 ≤ (multiHypergraphDelete witnessMultiLoopParallel {1, 3}).componentCount := by
  let K := multiHypergraphDelete witnessMultiLoopParallel {1, 3}
  have hno02 : ∀ e ∈ K.edges, e = 6 := fun e he ↦ by
    have h := (mem_multiHypergraphDelete_edges_iff.mp he).2; fin_cases e <;> revert h <;> decide
  have hnot_reach : ¬ K.VertReachable 0 2 := fun h ↦ by
    have hstay : ∀ x y : Fin 4, Relation.ReflTransGen K.Adj x y → x = y := fun _ _ hr ↦ by
      induction hr with
      | refl => rfl
      | tail _ ha ih =>
        rcases ha with ⟨e, he, hx, hy⟩
        have hinc : K.inc e = {0} := by
          dsimp only [K]; rw [multiHypergraphDelete_inc_of_mem he, hno02 e he]; rfl
        rw [hinc] at hx hy
        exact ih.trans ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
    exact (by decide : (0 : Fin 4) ≠ 2) (hstay 0 2 h.2.2)
  have h0K : (0 : Fin 4) ∈ K.verts :=
    mem_multiHypergraphDelete_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩
  have h2K : (2 : Fin 4) ∈ K.verts :=
    mem_multiHypergraphDelete_verts_iff.mpr ⟨Finset.mem_univ _, by decide⟩
  have hne := fun heq ↦ hnot_reach ((K.componentOf_eq_componentOf_iff h0K).mp heq)
  rw [MultiHypergraph.componentCount_def]
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card fun C hC ↦ by
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact MultiHypergraph.mem_components_iff.mpr ⟨0, h0K, rfl⟩
    · rw [Finset.mem_singleton.mp hC]; exact MultiHypergraph.mem_components_iff.mpr ⟨2, h2K, rfl⟩)

private lemma witnessMultiLoopParallel_induce_conn {T : Finset (Fin 4)} {a b c : Fin 4}
    (hb : b ∈ T) (hT : ∀ x ∈ T, x = a ∨ x = b ∨ x = c) {e₁ e₂ : Fin 7}
    (he₁ : witnessMultiLoopParallel.inc e₁ ⊆ T) (ha₁ : a ∈ witnessMultiLoopParallel.inc e₁)
    (hb₁ : b ∈ witnessMultiLoopParallel.inc e₁) (he₂ : witnessMultiLoopParallel.inc e₂ ⊆ T)
    (hb₂ : b ∈ witnessMultiLoopParallel.inc e₂) (hc₂ : c ∈ witnessMultiLoopParallel.inc e₂) :
    (witnessMultiLoopParallel.induce T).IsConnected := by
  let K := witnessMultiLoopParallel.induce T
  have he₁K : e₁ ∈ K.edges := MultiHypergraph.mem_induce_edges_iff.mpr ⟨Finset.mem_univ _, he₁⟩
  have he₂K : e₂ ∈ K.edges := MultiHypergraph.mem_induce_edges_iff.mpr ⟨Finset.mem_univ _, he₂⟩
  have hab := MultiHypergraph.VertReachable.of_mem_inc he₁K
    (by rw [MultiHypergraph.induce_inc_of_mem he₁K]; exact ha₁)
    (by rw [MultiHypergraph.induce_inc_of_mem he₁K]; exact hb₁)
  have hbc := MultiHypergraph.VertReachable.of_mem_inc he₂K
    (by rw [MultiHypergraph.induce_inc_of_mem he₂K]; exact hb₂)
    (by rw [MultiHypergraph.induce_inc_of_mem he₂K]; exact hc₂)
  have hbK : b ∈ K.verts := MultiHypergraph.mem_induce_verts_iff.mpr ⟨Finset.mem_univ _, hb⟩
  exact ⟨⟨b, hbK⟩, fun u hu v hv ↦ by
    have hr : ∀ x ∈ K.verts, K.VertReachable x b := fun x hx ↦ by
      rcases hT x (MultiHypergraph.mem_induce_verts_iff.mp hx).2 with rfl | rfl | rfl
      · exact hab
      · exact MultiHypergraph.VertReachable.refl hbK
      · exact hbc.symm
    exact (hr u hu).trans (hr v hv).symm⟩

private lemma witnessMultiLoopParallel_one_tough :
    IsMultiHypergraphTough witnessMultiLoopParallel 1 := by
  intro S _ hcomp; rw [multiHypergraphDelete_eq_induce_sdiff] at hcomp
  by_cases hS2 : 2 ≤ S.card
  · have h1 : (witnessMultiLoopParallel.induce
        (witnessMultiLoopParallel.verts \ S)).componentCount ≤
        (witnessMultiLoopParallel.induce (witnessMultiLoopParallel.verts \ S)).verts.card := by
      let _ : DecidableEq (Finset (Fin 4)) := Classical.decEq _
      rw [MultiHypergraph.componentCount_def, MultiHypergraph.components_def]
      exact Finset.card_image_le
    have h2 : (witnessMultiLoopParallel.induce (witnessMultiLoopParallel.verts \ S)).verts.card ≤
        (Finset.univ \ S).card :=
      Finset.card_le_card fun _ hv ↦ (MultiHypergraph.mem_induce_verts_iff.mp hv).2
    have h3 : (Finset.univ \ S).card + S.card = 4 := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset (Finset.subset_univ S), Finset.card_fin]
    have hnat : (witnessMultiLoopParallel.induce
        (witnessMultiLoopParallel.verts \ S)).componentCount ≤ S.card := by omega
    simpa [one_mul, multiHypergraphDelete_eq_induce_sdiff] using (Nat.cast_le (α := ℝ)).mpr hnat
  · by_cases hS0 : S.card = 0
    · rw [Finset.card_eq_zero.mp hS0, Finset.sdiff_empty,
      MultiHypergraph.induce_verts_self] at hcomp
      have h1 := (MultiHypergraph.isConnected_iff_componentCount_eq_one _).mp
        witnessMultiLoopParallel_isConnected; omega
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      have hconn : (witnessMultiLoopParallel.induce
          (witnessMultiLoopParallel.verts \ {s})).IsConnected := by
        fin_cases s
        · exact witnessMultiLoopParallel_induce_conn (a := 1) (b := 2) (c := 3) (e₁ := 2) (e₂ := 3)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact witnessMultiLoopParallel_induce_conn (a := 2) (b := 3) (c := 0) (e₁ := 3) (e₂ := 4)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact witnessMultiLoopParallel_induce_conn (a := 3) (b := 0) (c := 1) (e₁ := 4) (e₂ := 0)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact witnessMultiLoopParallel_induce_conn (a := 0) (b := 1) (c := 2) (e₁ := 0) (e₂ := 2)
            (by decide) (fun x hx ↦ by revert hx; fin_cases x <;> decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h1 := (MultiHypergraph.isConnected_iff_componentCount_eq_one _).mp hconn; omega

private lemma witnessMultiLoopParallel_hasBergeOneFactor :
    HasBergeKFactorMulti witnessMultiLoopParallel 1 := by
  let F : Graph witnessMultiLoopParallel.verts witnessMultiLoopParallel.edges :=
    { vertexSet := Set.univ
      IsLink := fun e u v ↦ (e.1 = 0 ∧ s(u.1, v.1) = s(0, 1)) ∨ (e.1 = 3 ∧ s(u.1, v.1) = s(2, 3))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases h₁ with ⟨he₁, hs₁⟩ | ⟨he₁, hs₁⟩ <;> rcases h₂ with ⟨he₂, hs₂⟩ | ⟨he₂, hs₂⟩
        · rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
            [exact Or.inl (Subtype.ext hx); exact Or.inr (Subtype.ext hx)]
        · exact absurd (he₁.symm.trans he₂) (by decide)
        · exact absurd (he₁.symm.trans he₂) (by decide)
        · rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
            [exact Or.inl (Subtype.ext hx); exact Or.inr (Subtype.ext hx)]
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  have hloop : F.Loopless := ⟨fun _ _ h ↦ by
    rcases h with ⟨_, hs⟩ | ⟨_, hs⟩ <;> rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)⟩
  refine ⟨F, ⟨hloop, rfl, fun _ _ _ h ↦ by
    rcases h with ⟨he, hs⟩ | ⟨he, hs⟩ <;> rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [he, h1, h2]; exact ⟨by decide, by decide⟩⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have hset : F.incidenceSet ⟨v, hv⟩ =
      {⟨if v = 0 ∨ v = 1 then 0 else 3, by split_ifs <;> decide⟩} := by
    ext ⟨e, he⟩
    simp only [Graph.mem_incidenceSet, Graph.Inc, Set.mem_singleton_iff, F, Subtype.exists,
      Subtype.mk.injEq]
    clear hv he; fin_cases v <;> fin_cases e <;> decide
  rw [hset, Set.encard_singleton]; rfl

/-- Intended-domain witness for a `MultiHypergraph` with a loop, parallel edges, non-uniformity,
non-completeness, a separating cutset, `1`-toughness, and a Berge-`1`-factor. -/
theorem exists_intended_domain_multiHypergraph_factor :
    ∃ H : MultiHypergraph (Fin 4) (Fin 7),
      H.verts = Finset.univ ∧ HasNonemptyEdgesMulti H ∧
      (∃ e ∈ H.edges, (H.inc e).card = 1) ∧
      (∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, e₁ ≠ e₂ ∧ H.inc e₁ = H.inc e₂) ∧
      ¬ H.IsUniform 2 ∧ H.IsConnected ∧ ¬ IsCompleteMultiHypergraph H ∧
      (∃ S ⊆ H.verts, 2 ≤ (multiHypergraphDelete H S).componentCount) ∧
      IsMultiHypergraphTough H 1 ∧ HasBergeKFactorMulti H 1 :=
  ⟨witnessMultiLoopParallel, rfl, fun e _ ↦ by fin_cases e <;> decide,
    ⟨6, Finset.mem_univ _, by decide⟩,
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide, rfl⟩,
    fun hu ↦ by have h5 := hu 5 (Finset.mem_univ _); revert h5; decide,
    witnessMultiLoopParallel_isConnected, fun ⟨φ, hφ⟩ ↦ by
      let v₁ : witnessMultiLoopParallel.verts := ⟨1, Finset.mem_univ 1⟩
      let v₃ : witnessMultiLoopParallel.verts := ⟨3, Finset.mem_univ 3⟩
      let e13 : (⊤ : SimpleGraph witnessMultiLoopParallel.verts).edgeSet :=
        ⟨s(v₁, v₃), by decide⟩
      have hex : ∃ e : Fin 7, (1 : Fin 4) ∈ witnessMultiLoopParallel.inc e ∧
          (3 : Fin 4) ∈ witnessMultiLoopParallel.inc e :=
        ⟨(φ e13).1, hφ e13 v₁ (by simp [e13]), hφ e13 v₃ (by simp [e13])⟩
      obtain ⟨e, h1, h3⟩ := hex; fin_cases e <;> revert h1 h3 <;> decide,
    ⟨{1, 3}, Finset.subset_univ _, witnessMultiLoopParallel_cutset⟩,
    witnessMultiLoopParallel_one_tough, witnessMultiLoopParallel_hasBergeOneFactor⟩

/-- Concrete `Fin 4` non-collapse evaluation witness for `multiHypergraphToughness` in the
non-complete regime with a loop and parallel hyperedges: `¬ IsCompleteMultiHypergraph H` and
`multiHypergraphToughness H = ((1 : ℝ) : EReal)`. -/
theorem exists_intended_domain_multiHypergraph_toughness :
    ∃ H : MultiHypergraph (Fin 4) (Fin 7),
      H.verts = Finset.univ ∧
      ¬ IsCompleteMultiHypergraph H ∧
      multiHypergraphToughness H = ((1 : ℝ) : EReal) := by
  have hnot_comp : ¬ IsCompleteMultiHypergraph witnessMultiLoopParallel := fun ⟨φ, hφ⟩ ↦ by
    let v₁ : witnessMultiLoopParallel.verts := ⟨1, Finset.mem_univ 1⟩
    let v₃ : witnessMultiLoopParallel.verts := ⟨3, Finset.mem_univ 3⟩
    let e13 : (⊤ : SimpleGraph witnessMultiLoopParallel.verts).edgeSet := ⟨s(v₁, v₃), by decide⟩
    have hex : ∃ e : Fin 7, (1 : Fin 4) ∈ witnessMultiLoopParallel.inc e ∧
        (3 : Fin 4) ∈ witnessMultiLoopParallel.inc e :=
      ⟨(φ e13).1, hφ e13 v₁ (by simp [e13]), hφ e13 v₃ (by simp [e13])⟩
    obtain ⟨e, h1, h3⟩ := hex; fin_cases e <;> revert h1 h3 <;> decide
  have hcut := witnessMultiLoopParallel_cutset
  have hnot_gt : ∀ r : ℝ, 1 < r → ¬ IsMultiHypergraphTough witnessMultiLoopParallel r := by
    intro r hgt hr
    have hineq := hr {1, 3} (Finset.subset_univ _) hcut
    have hcard : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
    have hc2 :
        (2 : ℝ) ≤ ((multiHypergraphDelete witnessMultiLoopParallel {1, 3}).componentCount : ℝ) :=
      by exact_mod_cast hcut
    rw [hcard] at hineq
    norm_num at hineq
    nlinarith
  have hle : multiHypergraphToughness witnessMultiLoopParallel ≤ ((1 : ℝ) : EReal) := by
    by_contra hnot
    have hlt : ((1 : ℝ) : EReal) < multiHypergraphToughness witnessMultiLoopParallel :=
      lt_of_not_ge hnot
    cases hval : multiHypergraphToughness witnessMultiLoopParallel with
    | bot => rw [hval] at hlt; exact not_lt_bot hlt
    | top =>
      have ht : ((2 : ℝ) : EReal) ≤ multiHypergraphToughness witnessMultiLoopParallel := by
        rw [hval]; exact le_top
      rcases coe_le_multiHypergraphToughness_iff.mp ht with hc | ht2
      · exact hnot_comp hc
      · exact hnot_gt 2 (by norm_num) ht2
    | coe r =>
      rw [hval, EReal.coe_lt_coe_iff] at hlt
      have ht : ((r : ℝ) : EReal) ≤ multiHypergraphToughness witnessMultiLoopParallel := by
        rw [hval]
      rcases coe_le_multiHypergraphToughness_iff.mp ht with hc | htr
      · exact hnot_comp hc
      · exact hnot_gt r hlt htr
  have hge : ((1 : ℝ) : EReal) ≤ multiHypergraphToughness witnessMultiLoopParallel :=
    coe_le_multiHypergraphToughness_iff.mpr (Or.inr witnessMultiLoopParallel_one_tough)
  exact ⟨witnessMultiLoopParallel, rfl, hnot_comp, le_antisymm hle hge⟩

end MultiHypergraphIntendedWitness

end Papers.arxiv_2304_14172
