module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiep Trinh, Trevor M. Wilson, "The infinite
   Fibonacci cube and its generalizations", arXiv:2312.05242 (v1),
   https://arxiv.org/abs/2312.05242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2312_05242.ComponentIso

/-!
# The Infinite Fibonacci Cube: Asymmetry and Non-Isomorphic Components

This module formalizes the corollary on the infinite Fibonacci cube `Γ_∞` from Hiep Trinh and
Trevor M. Wilson, *The infinite Fibonacci cube and its generalizations* (`arXiv:2312.05242v1`),
proving that every connected component of `Γ_∞` is asymmetric and no two distinct connected
components of `Γ_∞` are isomorphic, built on `SimpleGraph.natRayGraph`, `SimpleGraph.toHypergraph`,
`SimpleGraph.IsIndepSet`, and `SimpleGraph.IsAsymmetric`. It also provides intended-domain
non-vacuity and sharpness witnesses.

## Main declarations

- `isStrongIndep_toHypergraph_iff`: strong independent sets of `G.toHypergraph` coincide with
  `SimpleGraph.IsIndepSet` of `G`.
- `natRayHypergraph`: the one-way infinite path graph `SimpleGraph.natRayGraph` viewed as a
  hypergraph via `SimpleGraph.toHypergraph`.
- `infiniteFibCube`: the infinite Fibonacci cube `Γ_∞ = fibCube natRayHypergraph`.
- `isAsymmetric_natRayGraph`, `natRayHypergraph_iso_eq_refl`: asymmetry of the one-way infinite
  path graph and its associated hypergraph.
- `isAsymmetric_connectedComponent_infiniteFibCube`,
  `eq_of_nonempty_iso_connectedComponent_infiniteFibCube`,
  `infiniteFibCube_components_asymmetric_and_nonisomorphic`: every connected component of `Γ_∞` is
  asymmetric, and no two distinct connected components of `Γ_∞` are isomorphic.
- `exists_distinct_connectedComponents_infiniteFibCube`: intended-domain non-vacuity witness
  showing `Γ_∞` has at least two distinct connected components and nontrivial edges.
- `sharpness_isolatedVertex_not_induced`: sharpness witness showing that the isolated-vertex-free
  hypothesis in `exists_hypergraphIso_mapSet_eq_of_componentIso` cannot be dropped.

## Source correspondence

- Abstract & Corollary 1.1 (`main.tex`, lines 26–31, 303–308):
  `natRayHypergraph`, `infiniteFibCube`, `isAsymmetric_natRayGraph`,
  `isAsymmetric_connectedComponent_infiniteFibCube`,
  `eq_of_nonempty_iso_connectedComponent_infiniteFibCube`,
  `infiniteFibCube_components_asymmetric_and_nonisomorphic`.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph symmDiff

namespace Papers.arxiv_2312_05242

section SimpleGraphHypergraph

variable {α : Type*}

/-- Strong independent sets of `G.toHypergraph` coincide with graph-theoretic independent sets
`G.IsIndepSet`. -/
theorem isStrongIndep_toHypergraph_iff (G : SimpleGraph α) (s : Set α) :
    G.toHypergraph.IsStrongIndep s ↔ G.IsIndepSet s := by
  rw [Hypergraph.isStrongIndep_iff]
  constructor
  · intro h u hu v hv _ hadj
    exact h {u, v} (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hadj)
      (Set.pair_subset hu hv)
  · rintro h _ ⟨u, v, hadj, rfl⟩ hsub
    exact h (hsub (Set.mem_insert u {v}))
      (hsub (Set.mem_insert_of_mem u (Set.mem_singleton v))) hadj.ne hadj

/-- Every simple graph viewed as a `2`-uniform hypergraph is finitary. -/
theorem isFinitary_toHypergraph (G : SimpleGraph α) : IsFinitary G.toHypergraph := by
  rw [isFinitary_def]
  rintro _ ⟨u, v, -, rfl⟩
  exact (Set.finite_singleton v).insert u

/-- Every simple graph viewed as a `2`-uniform hypergraph is simple. -/
theorem isSimple_toHypergraph (G : SimpleGraph α) : IsSimple G.toHypergraph := by
  rw [isSimple_def]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, v, huv, rfl⟩
    exact ⟨u, Set.mem_insert u {v}, v, Set.mem_insert_of_mem u (Set.mem_singleton v), huv.ne⟩
  · rintro e₁ he₁ e₂ he₂ hne hsub
    apply hne
    have hfin₂ : e₂.Finite := (isFinitary_toHypergraph G).finite_of_mem he₂
    have hcard₁ : e₁.ncard = 2 := (G.toHypergraph_isUniform e₁ he₁).2
    have hcard₂ : e₂.ncard = 2 := (G.toHypergraph_isUniform e₂ he₂).2
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard₁, hcard₂]) hfin₂

/-- Every locally finite simple graph viewed as a hypergraph is locally finite. -/
theorem isLocallyFinite_toHypergraph (G : SimpleGraph α) [G.LocallyFinite] :
    IsLocallyFinite G.toHypergraph := by
  rw [isLocallyFinite_def]
  intro v _
  have hsub : G.toHypergraph.incEdges v ⊆ (fun w ↦ ({v, w} : Set α)) '' G.neighborSet v := by
    rintro e ⟨⟨a, b, hab, rfl⟩, hve⟩
    rcases Set.mem_insert_iff.mp hve with rfl | hvb
    · exact ⟨b, hab, rfl⟩
    · rw [Set.mem_singleton_iff] at hvb
      subst hvb
      exact ⟨a, hab.symm, Set.pair_comm v a⟩
  exact ((Set.toFinite (G.neighborSet v)).image _).subset hsub

end SimpleGraphHypergraph

section InfiniteFibCube

/-- The one-way infinite path graph `SimpleGraph.natRayGraph` viewed as a hypergraph on `ℕ`. -/
def natRayHypergraph : Hypergraph ℕ :=
  SimpleGraph.natRayGraph.toHypergraph

/-- Definitional unfolding of `natRayHypergraph`. -/
lemma natRayHypergraph_def : natRayHypergraph = SimpleGraph.natRayGraph.toHypergraph := by rfl

/-- The *infinite Fibonacci cube* `Γ_∞`: the generalized Fibonacci cube of the one-way infinite
path graph `SimpleGraph.natRayGraph`. -/
def infiniteFibCube : SimpleGraph (IndepSubset natRayHypergraph) :=
  fibCube natRayHypergraph

/-- Definitional unfolding of `infiniteFibCube`. -/
lemma infiniteFibCube_def : infiniteFibCube = fibCube natRayHypergraph := by rfl

/-- `natRayHypergraph` is finitary. -/
theorem isFinitary_natRayHypergraph : IsFinitary natRayHypergraph :=
  isFinitary_toHypergraph SimpleGraph.natRayGraph

/-- `natRayHypergraph` is simple. -/
theorem isSimple_natRayHypergraph : IsSimple natRayHypergraph :=
  isSimple_toHypergraph SimpleGraph.natRayGraph

/-- `natRayHypergraph` is locally finite. -/
theorem isLocallyFinite_natRayHypergraph : IsLocallyFinite natRayHypergraph :=
  isLocallyFinite_toHypergraph SimpleGraph.natRayGraph

/-- `natRayHypergraph` has no isolated vertices. -/
theorem hasNoIsolated_natRayHypergraph : natRayHypergraph.HasNoIsolated := by
  rw [Hypergraph.hasNoIsolated_iff_forall_not_isIsolated]
  intro n _ hIso
  exact hIso {n, n + 1} (SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr (Or.inl rfl))
    (Set.mem_insert n {n + 1})

/-- The one-way infinite path graph `SimpleGraph.natRayGraph` is asymmetric. -/
theorem isAsymmetric_natRayGraph :
    PaperLib.SimpleGraph.IsAsymmetric SimpleGraph.natRayGraph := by
  rw [PaperLib.SimpleGraph.isAsymmetric_iff_forall_eq_one]
  intro φ
  have hzero : φ 0 = 0 := by
    cases h0 : φ 0 with
    | zero => rfl
    | succ k =>
      have hadj1 : SimpleGraph.natRayGraph.Adj (φ 0) k := by
        rw [h0, SimpleGraph.natRayGraph_adj]
        exact Or.inr rfl
      have hadj2 : SimpleGraph.natRayGraph.Adj (φ 0) (k + 2) := by
        rw [h0, SimpleGraph.natRayGraph_adj]
        exact Or.inl rfl
      have h1 : SimpleGraph.natRayGraph.Adj 0 (φ.symm k) := by
        have := φ.symm.map_rel_iff.mpr hadj1
        simpa using this
      have h2 : SimpleGraph.natRayGraph.Adj 0 (φ.symm (k + 2)) := by
        have := φ.symm.map_rel_iff.mpr hadj2
        simpa using this
      rw [SimpleGraph.natRayGraph_adj] at h1 h2
      have heq : φ.symm k = φ.symm (k + 2) := by omega
      have hcontra := φ.symm.injective heq
      omega
  have hone : φ 1 = 1 := by
    have hadj : SimpleGraph.natRayGraph.Adj (φ 0) (φ 1) :=
      φ.map_rel_iff.mpr (Or.inl rfl)
    rw [hzero, SimpleGraph.natRayGraph_adj] at hadj
    omega
  have hall : ∀ n : ℕ, φ n = n ∧ φ (n + 1) = n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨hzero, hone⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hadj : SimpleGraph.natRayGraph.Adj (φ (n + 1)) (φ (n + 1 + 1)) :=
        φ.map_rel_iff.mpr (Or.inl rfl)
      rw [ih.2, SimpleGraph.natRayGraph_adj] at hadj
      rcases hadj with h | h
      · omega
      · exfalso
        have hEq : φ (n + 1 + 1) = φ n := by rw [ih.1]; omega
        have := φ.injective hEq
        omega
  ext n
  exact (hall n).1

/-- Every hypergraph automorphism of `natRayHypergraph` is the identity. -/
theorem natRayHypergraph_iso_eq_refl (f : natRayHypergraph.Iso natRayHypergraph) :
    f = Hypergraph.Iso.refl natRayHypergraph := by
  let e : ℕ ≃ ℕ :=
    { toFun := fun n ↦ (f.toEquiv ⟨n, Set.mem_univ n⟩).1
      invFun := fun n ↦ (f.toEquiv.symm ⟨n, Set.mem_univ n⟩).1
      left_inv := fun n ↦ congrArg Subtype.val (f.toEquiv.symm_apply_apply ⟨n, Set.mem_univ n⟩)
      right_inv := fun n ↦ congrArg Subtype.val (f.toEquiv.apply_symm_apply ⟨n, Set.mem_univ n⟩) }
  have hmap_pair : ∀ m n : ℕ, f.mapSet {m, n} = {e m, e n} := by
    intro m n
    ext k
    rw [f.mem_mapSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e]
    constructor
    · rintro ⟨_, hm | hn⟩
      · left
        have := congrArg (fun x : V(natRayHypergraph) ↦ (f.toEquiv x).1)
          (Subtype.ext hm : f.toEquiv.symm ⟨k, Set.mem_univ k⟩ = ⟨m, Set.mem_univ m⟩)
        simpa using this
      · right
        have := congrArg (fun x : V(natRayHypergraph) ↦ (f.toEquiv x).1)
          (Subtype.ext hn : f.toEquiv.symm ⟨k, Set.mem_univ k⟩ = ⟨n, Set.mem_univ n⟩)
        simpa using this
    · rintro (rfl | rfl)
      · exact ⟨Set.mem_univ _, Or.inl (by simp)⟩
      · exact ⟨Set.mem_univ _, Or.inr (by simp)⟩
  let φ : SimpleGraph.natRayGraph ≃g SimpleGraph.natRayGraph :=
    { toEquiv := e
      map_rel_iff' := by
        intro m n
        rw [← SimpleGraph.pair_mem_toHypergraph_edgeSet_iff,
          ← SimpleGraph.pair_mem_toHypergraph_edgeSet_iff, ← hmap_pair m n]
        exact f.mapSet_mem_edgeSet_iff (Set.subset_univ _) }
  have hφ_one : φ = 1 :=
    (PaperLib.SimpleGraph.isAsymmetric_iff_forall_eq_one.mp isAsymmetric_natRayGraph) φ
  apply Hypergraph.Iso.ext
  ext ⟨n, _⟩
  exact congrArg (fun ψ : SimpleGraph.natRayGraph ≃g SimpleGraph.natRayGraph ↦ ψ n) hφ_one

/-- Any graph isomorphism between two connected components of `infiniteFibCube` acts as the
identity on underlying independent subsets, and forces the two components to coincide. -/
private lemma infiniteFibCube_componentIso_eq_val
    {C₁ C₂ : infiniteFibCube.ConnectedComponent}
    (g : C₁.toSimpleGraph ≃g C₂.toSimpleGraph) :
    ∀ r : C₁, (g r).1 = r.1 := by
  induction C₁ using SimpleGraph.ConnectedComponent.ind with
  | h s =>
    induction C₂ using SimpleGraph.ConnectedComponent.ind with
    | h t =>
      obtain ⟨f, hf⟩ := exists_hypergraphIso_mapSet_eq_of_componentIso
        isFinitary_natRayHypergraph isSimple_natRayHypergraph isLocallyFinite_natRayHypergraph
        isFinitary_natRayHypergraph isSimple_natRayHypergraph isLocallyFinite_natRayHypergraph
        hasNoIsolated_natRayHypergraph g
      have hfid : f = Hypergraph.Iso.refl natRayHypergraph := natRayHypergraph_iso_eq_refl f
      intro r
      apply Subtype.ext
      have hfr : (g r).1.1 = f.mapSet r.1.1 := hf r
      rw [hfr, hfid, Hypergraph.Iso.mapSet_def, Hypergraph.Iso.refl_toEquiv,
        Hypergraph.mapSet_refl r.1.2.1]

/-- Every connected component of the infinite Fibonacci cube `Γ_∞` is asymmetric (has no nontrivial
automorphism). -/
theorem isAsymmetric_connectedComponent_infiniteFibCube
    (C : infiniteFibCube.ConnectedComponent) :
    PaperLib.SimpleGraph.IsAsymmetric C.toSimpleGraph := by
  rw [PaperLib.SimpleGraph.isAsymmetric_iff_forall_eq_one]
  intro g
  exact RelIso.ext fun r ↦ Subtype.ext (infiniteFibCube_componentIso_eq_val g r)

/-- No two distinct connected components of the infinite Fibonacci cube `Γ_∞` are isomorphic. -/
theorem eq_of_nonempty_iso_connectedComponent_infiniteFibCube
    {C₁ C₂ : infiniteFibCube.ConnectedComponent}
    (h : Nonempty (C₁.toSimpleGraph ≃g C₂.toSimpleGraph)) :
    C₁ = C₂ := by
  obtain ⟨g⟩ := h
  induction C₁ using SimpleGraph.ConnectedComponent.ind with
  | h s =>
    let s₀ : infiniteFibCube.connectedComponentMk s :=
      ⟨s, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
    have hgs : (g s₀).1 = s := infiniteFibCube_componentIso_eq_val g s₀
    have hs_in_C₂ : s ∈ C₂ := hgs ▸ (g s₀).2
    exact hs_in_C₂

/-- Every connected component of the infinite Fibonacci cube `Γ_∞` is asymmetric, and no two
distinct connected components of `Γ_∞` are isomorphic. -/
theorem infiniteFibCube_components_asymmetric_and_nonisomorphic :
    (∀ C : infiniteFibCube.ConnectedComponent,
      PaperLib.SimpleGraph.IsAsymmetric C.toSimpleGraph) ∧
      ∀ ⦃C₁ C₂ : infiniteFibCube.ConnectedComponent⦄,
        C₁ ≠ C₂ → IsEmpty (C₁.toSimpleGraph ≃g C₂.toSimpleGraph) :=
  ⟨isAsymmetric_connectedComponent_infiniteFibCube,
    fun _ _ hne ↦ ⟨fun g ↦ hne (eq_of_nonempty_iso_connectedComponent_infiniteFibCube ⟨g⟩)⟩⟩

end InfiniteFibCube

section NonVacuityAndSharpness

/-- Intended-domain non-vacuity witness: `infiniteFibCube` has at least two distinct connected
components (the component of `∅` and the component of the set of even natural numbers), and the
component of `∅` is nontrivial (containing adjacent vertices `∅` and `{0}`). -/
theorem exists_distinct_connectedComponents_infiniteFibCube :
    ∃ (C₁ C₂ : infiniteFibCube.ConnectedComponent),
      C₁ ≠ C₂ ∧ ∃ u v : C₁, C₁.toSimpleGraph.Adj u v := by
  let emptyIndep : IndepSubset natRayHypergraph :=
    ⟨∅, Set.empty_subset _, fun e he hsub ↦
      (isSimple_natRayHypergraph.nonempty_of_mem he).ne_empty (Set.subset_empty_iff.mp hsub)⟩
  let zeroIndep : IndepSubset natRayHypergraph :=
    ⟨{0}, Set.subset_univ _, fun e he hsub ↦ by
      obtain ⟨u, v, huv, rfl⟩ := he
      have hu : u = 0 := Set.mem_singleton_iff.mp (hsub (Set.mem_insert u {v}))
      have hv : v = 0 :=
        Set.mem_singleton_iff.mp (hsub (Set.mem_insert_of_mem u (Set.mem_singleton v)))
      exact huv.ne (hu.trans hv.symm)⟩
  let evenIndep : IndepSubset natRayHypergraph :=
    ⟨{n : ℕ | Even n}, Set.subset_univ _, fun e he hsub ↦ by
      obtain ⟨u, v, huv, rfl⟩ := he
      have hu : Even u := hsub (Set.mem_insert u {v})
      have hv : Even v := hsub (Set.mem_insert_of_mem u (Set.mem_singleton v))
      rw [SimpleGraph.natRayGraph_adj] at huv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      omega⟩
  refine ⟨infiniteFibCube.connectedComponentMk emptyIndep,
    infiniteFibCube.connectedComponentMk evenIndep, ?_, ?_⟩
  · intro heq
    have hmem : evenIndep ∈ infiniteFibCube.connectedComponentMk emptyIndep := by
      rw [heq]
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have hfin : (emptyIndep.1 ∆ evenIndep.1).Finite :=
      mem_connectedComponentMk_fibCube_iff.mp hmem
    have heven_fin : ({n : ℕ | Even n}).Finite := by
      have hsd : emptyIndep.1 ∆ evenIndep.1 = {n : ℕ | Even n} := by
        simp [emptyIndep, evenIndep]
      rwa [hsd] at hfin
    have hinf : ({n : ℕ | Even n}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
        (fun a b h ↦ by dsimp only at h; omega) (fun k ↦ ⟨k, by omega⟩)
    exact hinf heven_fin
  · have hadj : infiniteFibCube.Adj emptyIndep zeroIndep :=
      fibCube_adj_iff.mpr ⟨0, by simp [emptyIndep, zeroIndep]⟩
    refine ⟨⟨emptyIndep, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
      ⟨zeroIndep, SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp
        (infiniteFibCube.connectedComponentMk emptyIndep)
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem hadj⟩,
      hadj⟩

/-- Sharpness witness for the isolated-vertex-free hypothesis: on the single-isolated-vertex
hypergraph `H = Hypergraph.trivialOn Set.univ` on `Fin 1`, `H` is finitary, simple, and locally
finite, yet the connected component `Γ_H(∅)` admits a nontrivial automorphism `r ↦ r ∆ {0}` that is
not induced by any hypergraph automorphism `f : H.Iso H`. -/
theorem sharpness_isolatedVertex_not_induced :
    let H : Hypergraph (Fin 1) := Hypergraph.trivialOn Set.univ
    let s : IndepSubset H := ⟨∅, Set.empty_subset _, Hypergraph.trivialOn_isStrongIndep _ _⟩
    IsFinitary H ∧ IsSimple H ∧ IsLocallyFinite H ∧
      ∃ g : ((fibCube H).connectedComponentMk s).toSimpleGraph ≃g
          ((fibCube H).connectedComponentMk s).toSimpleGraph,
        ∀ f : H.Iso H,
          ¬ ∀ r : (fibCube H).connectedComponentMk s, (g r).1.1 = f.mapSet r.1.1 := by
  intro H s
  refine ⟨by rw [isFinitary_def]; intro _ h; exact h.elim,
    by rw [isSimple_def]; exact ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩,
    by rw [isLocallyFinite_def]; intro v _; simp [H, Hypergraph.incEdges_def], ?_⟩
  let flipIndep : IndepSubset H → IndepSubset H := fun r ↦
    ⟨r.1 ∆ {(0 : Fin 1)}, Set.subset_univ _, Hypergraph.trivialOn_isStrongIndep _ _⟩
  have hflip_mem : ∀ r : (fibCube H).connectedComponentMk s,
      flipIndep r.1 ∈ (fibCube H).connectedComponentMk s := fun r ↦ by
    rw [mem_connectedComponentMk_fibCube_iff]
    exact Set.toFinite _
  let g : ((fibCube H).connectedComponentMk s).toSimpleGraph ≃g
      ((fibCube H).connectedComponentMk s).toSimpleGraph :=
    { toFun := fun r ↦ ⟨flipIndep r.1, hflip_mem r⟩
      invFun := fun r ↦ ⟨flipIndep r.1, hflip_mem r⟩
      left_inv := fun r ↦
        Subtype.ext (Subtype.ext (symmDiff_symmDiff_cancel_right {(0 : Fin 1)} r.1.1))
      right_inv := fun r ↦
        Subtype.ext (Subtype.ext (symmDiff_symmDiff_cancel_right {(0 : Fin 1)} r.1.1))
      map_rel_iff' := by
        intro a b
        rw [SimpleGraph.ConnectedComponent.toSimpleGraph_adj,
          SimpleGraph.ConnectedComponent.toSimpleGraph_adj, fibCube_adj_iff, fibCube_adj_iff]
        change (∃ v : Fin 1, (a.1.1 ∆ {0}) ∆ (b.1.1 ∆ {0}) = {v}) ↔
          ∃ v : Fin 1, a.1.1 ∆ b.1.1 = {v}
        have heq : (a.1.1 ∆ {(0 : Fin 1)}) ∆ (b.1.1 ∆ {(0 : Fin 1)}) = a.1.1 ∆ b.1.1 := by
          ext x
          simp only [Set.mem_symmDiff]
          tauto
        rw [heq] }
  refine ⟨g, fun f hfg ↦ ?_⟩
  let s₀ : (fibCube H).connectedComponentMk s :=
    ⟨s, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have h0 := hfg s₀
  have hL : (g s₀).1.1 = {(0 : Fin 1)} := by
    simp [g, flipIndep, s₀, s]
  have hR : f.mapSet s₀.1.1 = ∅ := by
    ext x
    simp [f.mem_mapSet_iff, s₀, s]
  rw [hL, hR] at h0
  exact Set.singleton_ne_empty (0 : Fin 1) h0

end NonVacuityAndSharpness

end Papers.arxiv_2312_05242
