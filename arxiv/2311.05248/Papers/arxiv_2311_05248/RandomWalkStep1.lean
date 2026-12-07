module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05248.CutPosterior

/-!
# Random Walk States, Null State, Mutual Connectivity, and Step 1 Moves

This module formalizes the state carrier `CutWalkPoint` (`(G_M, S, \mathcal{D})`), the null
Bayesian state (`main.tex:427-429`), Lemma 2 (`main.tex:394-396`),
and Definition 6 Step 1 parameter-decision perturbations (`main.tex:354-366`)
of Tianjin Li, *A General Space of Belief Updates for Model Misspecification in Bayesian Networks*
(`arXiv:2311.05248v1`). Step 2 (module merging and splitting) and Proposition 5
are formalized in `Papers.arxiv_2311_05248.RandomWalk`.

## Main declarations

- `Papers.arxiv_2311_05248.CutWalkPoint`, `Papers.arxiv_2311_05248.nullWalkPoint`:
  state representation for the Appendix A walk and the 1-module Bayesian reference state.
- `Papers.arxiv_2311_05248.undirectedModuleGraph_isClique_moduleSetOfParam`,
  `Papers.arxiv_2311_05248.decisionmutuallyconnected`:
  Lemma 2 (`main.tex:394-396`).
- `Papers.arxiv_2311_05248.step1a1MoveToT`, `Papers.arxiv_2311_05248.step1a1Rewire`,
  `Papers.arxiv_2311_05248.step1a2MoveToC`, `Papers.arxiv_2311_05248.step1bChangeKeepIdx`:
  Step 1 moves on `ParamDecision` and `CutWalkPoint`.
- `Papers.arxiv_2311_05248.step1a2_literal_counterexample_zero`,
  `Papers.arxiv_2311_05248.step1a2_literal_counterexample_keepIdx`:
  counterexamples showing why Step 1(a)(ii) (`main.tex:363`) requires `i ≠ 0` and
  `i ≠ d.keepIdx`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Definition 6 Step 1 (`main.tex:354-366`):
    `step1a1MoveToT`, `step1a1Rewire`, `step1a2MoveToC`, `step1bChangeKeepIdx`
  - Lemma 2 (`main.tex:394-396`):
    `undirectedModuleGraph_isClique_moduleSetOfParam`, `decisionmutuallyconnected`
  - Appendix B null state (`main.tex:427-429`): `nullWalkPoint`, `tildeCutPosterior_nullWalkPoint`

## Formalization notes

Step 1(a)(ii) (`main.tex:363`) instructs sampling any `v_i ∈ T_θ` with `d(v_i) = 0`, moving it to
`C_θ`, and connecting it to a smaller-index vertex in `T_θ`. When `i = 0` (`v₁`), moving `v₁` out
of `T_θ` violates `v₁ ∈ T_θ` (and no smaller index exists); when `i = x_θ` (`d.keepIdx`), moving
`v_i` out of `T_θ` violates `x_θ ∈ T_θ`. Both literal boundary counterexamples are proved below,
together with the repaired precondition `i ≠ 0 ∧ i ≠ d.keepIdx`.
-/

public section

namespace Papers.arxiv_2311_05248

section WalkPointAndNullState

/-- A point `(P, G_M, S, \mathcal{D})` in the Appendix A random walk (Definition 6,
`main.tex:340-352`), bundling a partition `P` of `X`, a directed module graph `G_M`, a compatible
topological ordering `S`, and a decision set `\mathcal{D}`. -/
structure CutWalkPoint {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) where
  /-- Partition of observed data nodes `X` into core module blocks. -/
  partition : Finpartition X
  /-- Directed module graph `G_M` orienting `undirectedModuleGraph D X partition`. -/
  dirGraph : Digraph partition.parts
  /-- Witness that `dirGraph` is an acyclic orientation of `undirectedModuleGraph`. -/
  isDirected : IsDirectedModuleGraph D X partition dirGraph
  /-- Topological ordering `S` of `dirGraph`. -/
  ordering : Fin (Fintype.card partition.parts) ≃ partition.parts
  /-- Witness that `ordering` is a topological ordering of `dirGraph`. -/
  isTopological : dirGraph.IsTopologicalOrdering ordering
  /-- Decision set `\mathcal{D}` assigning bipartite graphs to hidden parameters. -/
  decisionSet : DecisionSet D X partition

/-- Heterogenous equality criterion for `CutWalkPoint`. -/
theorem CutWalkPoint.eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} {s₁ s₂ : CutWalkPoint D X}
    (hp : s₁.partition = s₂.partition)
    (hg : HEq s₁.dirGraph s₂.dirGraph)
    (ho : HEq s₁.ordering s₂.ordering)
    (hd : HEq s₁.decisionSet s₂.decisionSet) : s₁ = s₂ := by
  cases s₁; cases s₂
  dsimp only at hp hg ho hd
  subst hp; subst hg; subst ho; subst hd
  rfl

/-- Cut-posterior induced at a walk point `s` (`main.tex:246, 345`). -/
noncomputable def CutWalkPoint.posterior {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    s.partition.parts → Option (ActiveUpdateTerm V s.partition.parts) :=
  cutPosteriorFactors D X s.partition s.ordering s.decisionSet

/-- Unfolding lemma for `CutWalkPoint.posterior`. -/
@[simp] theorem CutWalkPoint.posterior_eq {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    s.posterior = cutPosteriorFactors D X s.partition s.ordering s.decisionSet := by rfl

/-- Every `CutWalkPoint` induces a posterior in its own `CutPosteriorSpace`. -/
theorem CutWalkPoint.posterior_mem {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) :
    s.posterior ∈ CutPosteriorSpace D X s.partition s.dirGraph :=
  mem_cutPosteriorSpace_iff.mpr ⟨s.ordering, s.decisionSet, s.isTopological, rfl⟩

/-- The trivial valid parameter decision on `m ≥ 1` modules placing every module in `T_θ` with
`keepIdx = 0` and empty bipartite graph. -/
def allUpdateDecision (m : ℕ) [NeZero m] : ParamDecision m where
  graph := ⊥
  updateVerts := Finset.univ
  condVerts := ∅
  keepIdx := 0
  isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
  disjoint_verts := Finset.disjoint_empty_right _
  union_eq_univ := by simp
  zero_mem := Finset.mem_univ _
  keepIdx_mem := Finset.mem_univ _
  unique_neighbor := fun i hi ↦ by simp at hi
  neighbor_lt := fun i hi ↦ by simp at hi

@[simp] theorem allUpdateDecision_updateVerts (m : ℕ) [NeZero m] :
    (allUpdateDecision m).updateVerts = Finset.univ := by rfl

@[simp] theorem allUpdateDecision_graph (m : ℕ) [NeZero m] :
    (allUpdateDecision m).graph = ⊥ := by rfl

/-- **Null state** (`main.tex:427`): canonical 1-module walk point on `Finpartition.indiscrete`. -/
noncomputable def nullWalkPoint {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {X : Finset V} (hX : X.Nonempty) : CutWalkPoint D X :=
  let P := Finpartition.indiscrete hX.ne_empty
  { partition := P
    dirGraph := ⊥
    isDirected := by
      rw [isDirectedModuleGraph_iff]
      refine ⟨?_, Digraph.isAcyclic_bot⟩
      have hH : undirectedModuleGraph D X P = ⊥ := by
        ext A B
        change (undirectedModuleGraph D X P).Adj A B ↔ False
        rw [undirectedModuleGraph_adj]
        refine ⟨fun ⟨hne, _⟩ ↦ ?_, False.elim⟩
        have hA : A.1 ∈ ({X} : Finset (Finset V)) :=
          (Finpartition.indiscrete_parts hX.ne_empty) ▸ A.2
        have hB : B.1 ∈ ({X} : Finset (Finset V)) :=
          (Finpartition.indiscrete_parts hX.ne_empty) ▸ B.2
        exact absurd (Subtype.ext ((Finset.mem_singleton.mp hA).trans
          (Finset.mem_singleton.mp hB).symm)) hne
      rw [hH, Digraph.isOrientationOf_bot_iff]
    ordering := (Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Finpartition.indiscrete_parts, Finset.card_singleton,
        Fintype.card_fin])).symm
    isTopological := Digraph.isTopologicalOrdering_bot _
    decisionSet := fun _ _ _ ↦ allUpdateDecision _ }

@[simp] theorem nullWalkPoint_partition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {X : Finset V} (hX : X.Nonempty) :
    (nullWalkPoint D hX).partition = Finpartition.indiscrete hX.ne_empty := by rfl

/-- On `nullWalkPoint D hX`, if `isolatedParams = ∅`, then `tildeCutPosteriorDensity` recovers
the exact normalized Bayesian posterior density (`main.tex:427`). -/
theorem tildeCutPosterior_nullWalkPoint {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, MeasurableSpace (α v)] (μ : ∀ v, MeasureTheory.Measure (α v))
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    {X : Finset V} (hX : X.Nonempty)
    (hisol : isolatedParams D X (Finpartition.indiscrete hX.ne_empty) = ∅)
    (tildePrior : ∀ v : V, α v → ℝ) (xData θMain : ∀ v, α v)
    (hmarg : bayesianDataMarginalDensity D μ K X xData ≠ 0) :
    let s := nullWalkPoint D hX
    let z : ∀ v, α v := fun v ↦ if v ∈ X then xData v else θMain v
    tildeCutPosteriorDensity D μ K X s.partition s.ordering s.decisionSet tildePrior xData
        θMain =
      bayesianJointDensity D K z / bayesianDataMarginalDensity D μ K X xData :=
  tildeCutPosterior_indiscrete_eq_bayesian μ hX.ne_empty hisol _ _ tildePrior xData θMain hmarg

/-- Discrete counting-measure specialization of `tildeCutPosterior_nullWalkPoint`. -/
theorem tildeCutPosterior_nullWalkPoint_discrete {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    {X : Finset V} (hX : X.Nonempty)
    (hisol : isolatedParams D X (Finpartition.indiscrete hX.ne_empty) = ∅)
    (tildePrior : ∀ v : V, α v → ℝ) (xData θMain : ∀ v, α v)
    (hmarg : ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
      (X : Set V) (fun v ↦ if v ∈ X then xData v else θMain v) ≠ 0) :
    let s := nullWalkPoint D hX
    let z : ∀ v, α v := fun v ↦ if v ∈ X then xData v else θMain v
    tildeCutPosteriorDensity D (fun _ ↦ MeasureTheory.Measure.count) K X s.partition
        s.ordering s.decisionSet tildePrior xData θMain =
      ProbabilityTheory.bayesianJointDist D K z /
        ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
          (X : Set V) z :=
  tildeCutPosterior_indiscrete_eq_bayesian_discrete hX.ne_empty hisol _ _ tildePrior xData θMain
    hmarg

end WalkPointAndNullState

section MutualConnectivity

variable {V : Type*} [DecidableEq V]

/-- For every parameter `θ`, the set `moduleSetOfParam D X P θ` forms a clique in
`undirectedModuleGraph D X P` (`main.tex:394-396`). -/
theorem undirectedModuleGraph_isClique_moduleSetOfParam (D : Digraph V) (X : Finset V)
    (P : Finpartition X) (θ : V) :
    (undirectedModuleGraph D X P).IsClique (moduleSetOfParam D X P θ : Set P.parts) := by
  intro A hA B hB hne
  rw [undirectedModuleGraph_adj]
  exact ⟨hne, Set.not_disjoint_iff.mpr
    ⟨θ, mem_moduleSetOfParam_iff.mp (Finset.mem_coe.mp hA),
      mem_moduleSetOfParam_iff.mp (Finset.mem_coe.mp hB)⟩⟩

/-- **Lemma 2 (`main.tex:394-396`)**: for any directed module
graph `G_M` with topological ordering `S` and any parameter `θ`, distinct modules `A, B` containing
`θ` are adjacent in `G_M`, directed from smaller to larger position under `S`. -/
theorem decisionmutuallyconnected {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {θ : V} {A B : P.parts}
    (hA : A ∈ moduleSetOfParam D X P θ) (hB : B ∈ moduleSetOfParam D X P θ) (hne : A ≠ B) :
    (G_M.Adj A B ∨ G_M.Adj B A) ∧ (S.symm A < S.symm B → G_M.Adj A B) := by
  rcases (isDirectedModuleGraph_iff D X P).mp hGM with ⟨horient, hacyc⟩
  have hadj : (undirectedModuleGraph D X P).Adj A B :=
    undirectedModuleGraph_isClique_moduleSetOfParam D X P θ hA hB hne
  rcases horient.adj_or_adj_of_adj hadj with hAB | hBA
  · refine ⟨Or.inl hAB, fun _ ↦ hAB⟩
  · refine ⟨Or.inr hBA, fun hlt ↦ ?_⟩
    have hlt' : S.symm B < S.symm A := (hacyc.isTopologicalOrdering_iff_adj_imp_lt.mp hS) hBA
    exact absurd hlt (lt_asymm hlt')

/-- Consequence of `decisionmutuallyconnected`: for `i < j`, `paramModuleAt S θ i` has a directed
arc to `paramModuleAt S θ j` in `G_M`. -/
theorem adj_paramModuleAt_of_lt {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {θ : V} {i j : Fin (moduleSetOfParam D X P θ).card} (hij : i < j) :
    G_M.Adj (paramModuleAt D X P S θ i) (paramModuleAt D X P S θ j) := by
  have hne : paramModuleAt D X P S θ i ≠ paramModuleAt D X P S θ j :=
    (paramModuleAt_injective D X P S θ).ne (ne_of_lt hij)
  exact (decisionmutuallyconnected hGM hS (paramModuleAt_mem D X P S θ i)
    (paramModuleAt_mem D X P S θ j) hne).2 ((paramModuleAt_strictMono D X P S θ).mp hij)

end MutualConnectivity

section StepOneDecisionMoves

/-- **Step 1(a)(i)(a)** (`main.tex:360`): move a conditioned vertex `j ∈ d.condVerts` to
`T_θ` and delete its incident edge in `d.graph`. -/
def step1a1MoveToT {m : ℕ} [NeZero m] (d : ParamDecision m) {j : Fin m}
    (hj : j ∈ d.condVerts) : ParamDecision m where
  graph :=
    { Adj := fun a b ↦ d.graph.Adj a b ∧ a ≠ j ∧ b ≠ j
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h ↦ d.graph.loopless.irrefl a h.1⟩ }
  updateVerts := insert j d.updateVerts
  condVerts := d.condVerts.erase j
  keepIdx := d.keepIdx
  isBipartiteWith :=
    { disjoint := by
        rw [Finset.coe_insert, Finset.coe_erase, Set.disjoint_insert_left]
        refine ⟨fun h ↦ h.2 rfl, ?_⟩
        exact (Set.disjoint_of_subset_right Set.sdiff_subset
          (Finset.disjoint_coe.mpr d.disjoint_verts))
      mem_of_adj := fun {a b} hab ↦ by
        rcases d.isBipartiteWith.mem_of_adj hab.1 with ⟨haT, hbC⟩ | ⟨haC, hbT⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem haT,
            Finset.mem_erase.mpr ⟨hab.2.2, hbC⟩⟩
        · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hab.2.1, haC⟩,
            Finset.mem_insert_of_mem hbT⟩ }
  disjoint_verts := by
    rw [Finset.disjoint_insert_left]
    exact ⟨Finset.notMem_erase j _, Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
      d.disjoint_verts⟩
  union_eq_univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
    by_cases hij : i = j
    · exact Or.inl (Or.inl hij)
    · have hi : i ∈ d.updateVerts ∪ d.condVerts := by rw [d.union_eq_univ]; exact Finset.mem_univ i
      rcases Finset.mem_union.mp hi with hiT | hiC
      · exact Or.inl (Or.inr hiT)
      · exact Or.inr ⟨hij, hiC⟩
  zero_mem := Finset.mem_insert_of_mem d.zero_mem
  keepIdx_mem := Finset.mem_insert_of_mem d.keepIdx_mem
  unique_neighbor := fun i hi ↦ by
    have hi' := Finset.mem_erase.mp hi
    let s := (d.condSource hi'.2).1.1
    have hsT : s ∈ d.updateVerts := (d.condSource hi'.2).1.2
    have hsj : s ≠ j := fun h ↦ Finset.disjoint_left.mp d.disjoint_verts (h ▸ hsT) hj
    refine ⟨s, ⟨d.adj_condSource hi'.2, hi'.1, hsj⟩, fun k hk ↦ ?_⟩
    exact d.eq_condSource_of_adj hi'.2 hk.1
  neighbor_lt := fun i hi k hk ↦
    d.neighbor_lt i (Finset.mem_erase.mp hi).2 k hk.1

/-- **Step 1(a)(i)(b)** (`main.tex:361`): rewire the unique edge at `j ∈ d.condVerts` to a new
parent `k ∈ d.updateVerts` with `k < j`. -/
def step1a1Rewire {m : ℕ} [NeZero m] (d : ParamDecision m) {j k : Fin m}
    (hj : j ∈ d.condVerts) (hkT : k ∈ d.updateVerts) (hk : k < j) : ParamDecision m where
  graph :=
    { Adj := fun a b ↦
        (d.graph.Adj a b ∧ a ≠ j ∧ b ≠ j) ∨ (a = j ∧ b = k) ∨ (a = k ∧ b = j)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨hab, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hab.symm, h2, h1⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with ⟨haa, -⟩ | ⟨rfl, hjk⟩ | ⟨rfl, hkj⟩
        · exact d.graph.loopless.irrefl a haa
        · exact absurd hjk (ne_of_gt hk)
        · exact absurd hkj (ne_of_lt hk)⟩ }
  updateVerts := d.updateVerts
  condVerts := d.condVerts
  keepIdx := d.keepIdx
  isBipartiteWith :=
    { disjoint := Finset.disjoint_coe.mpr d.disjoint_verts
      mem_of_adj := fun {a b} hab ↦ by
        rcases hab with ⟨hab, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d.isBipartiteWith.mem_of_adj hab
        · exact Or.inr ⟨hj, hkT⟩
        · exact Or.inl ⟨hkT, hj⟩ }
  disjoint_verts := d.disjoint_verts
  union_eq_univ := d.union_eq_univ
  zero_mem := d.zero_mem
  keepIdx_mem := d.keepIdx_mem
  unique_neighbor := fun i hi ↦ by
    by_cases hij : i = j
    · subst hij
      refine ⟨k, Or.inr (Or.inl ⟨rfl, rfl⟩), fun w hw ↦ ?_⟩
      rcases hw with ⟨-, hne, -⟩ | ⟨-, rfl⟩ | ⟨hjk, -⟩
      · exact absurd rfl hne
      · rfl
      · exact absurd hjk (ne_of_gt hk)
    · let s := (d.condSource hi).1.1
      have hsT : s ∈ d.updateVerts := (d.condSource hi).1.2
      have hsj : s ≠ j := fun h ↦ Finset.disjoint_left.mp d.disjoint_verts (h ▸ hsT) hj
      refine ⟨s, Or.inl ⟨d.adj_condSource hi, hij, hsj⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨hw, -⟩ | ⟨h1, -⟩ | ⟨h1, rfl⟩
      · exact d.eq_condSource_of_adj hi hw
      · exact absurd h1 hij
      · exact absurd (h1 ▸ hkT) (Finset.disjoint_right.mp d.disjoint_verts hi)
  neighbor_lt := fun i hi w hw ↦ by
    rcases hw with ⟨hw, -⟩ | ⟨rfl, rfl⟩ | ⟨hik, rfl⟩
    · exact d.neighbor_lt i hi w hw
    · exact hk
    · exact absurd (hik ▸ hkT) (Finset.disjoint_right.mp d.disjoint_verts hi)

/-- **Step 1(a)(ii) literal counterexample 1 (`i = 0`)**: in `main.tex:363`, vertex `0`
(`v₁`) can belong to `T_θ` with degree `0` (e.g. `allUpdateDecision 2`), yet moving `0` to `C_θ`
violates `0 ∈ T_θ'` (and no `k < 0` exists). -/
theorem step1a2_literal_counterexample_zero :
    let d := allUpdateDecision 2
    (0 : Fin 2) ∈ d.updateVerts ∧ (∀ j : Fin 2, ¬ d.graph.Adj 0 j) ∧
      (0 : Fin 2) ∉ d.updateVerts.erase 0 ∧ ¬ ∃ k : Fin 2, k < 0 := by
  refine ⟨by decide, fun j h ↦ False.elim h, by decide, ?_⟩
  rintro ⟨k, hk⟩
  fin_cases k <;> simp at hk

/-- **Step 1(a)(ii) literal counterexample 2 (`i = d.keepIdx`)**: in `main.tex:363`, the
kept vertex `d.keepIdx` (`x_θ`) can have degree `0` (e.g. `1` in `allUpdateDecision 2` with
`keepIdx := 1`), yet moving `1` to `C_θ` violates `keepIdx ∈ T_θ'`. -/
theorem step1a2_literal_counterexample_keepIdx :
    let d : ParamDecision 2 :=
      { allUpdateDecision 2 with keepIdx := 1, keepIdx_mem := by simp }
    (1 : Fin 2) ∈ d.updateVerts ∧ (∀ j : Fin 2, ¬ d.graph.Adj 1 j) ∧
      d.keepIdx ∉ d.updateVerts.erase 1 := by
  refine ⟨by simp, fun j h ↦ False.elim h, by simp⟩

/-- **Step 1(a)(ii), repaired** (`main.tex:363`): given a degree-0 vertex `i ∈ d.updateVerts`
satisfying `i ≠ 0` and `i ≠ d.keepIdx` together with `k ∈ d.updateVerts` and `k < i`, move `i` to
`C_θ` and connect `(i, k)`. -/
def step1a2MoveToC {m : ℕ} [NeZero m] (d : ParamDecision m) {i k : Fin m}
    (hiT : i ∈ d.updateVerts) (hdeg : ∀ j : Fin m, ¬ d.graph.Adj i j)
    (hne0 : i ≠ 0) (hnek : i ≠ d.keepIdx)
    (hkT : k ∈ d.updateVerts) (hk : k < i) : ParamDecision m where
  graph :=
    { Adj := fun a b ↦ d.graph.Adj a b ∨ (a = i ∧ b = k) ∨ (a = k ∧ b = i)
      symm := ⟨fun _ _ h ↦ by
        rcases h with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hab.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a h ↦ by
        rcases h with haa | ⟨rfl, hik⟩ | ⟨rfl, hki⟩
        · exact d.graph.loopless.irrefl a haa
        · exact absurd hik (ne_of_gt hk)
        · exact absurd hki (ne_of_lt hk)⟩ }
  updateVerts := d.updateVerts.erase i
  condVerts := insert i d.condVerts
  keepIdx := d.keepIdx
  isBipartiteWith :=
    { disjoint := by
        rw [Finset.coe_erase, Finset.coe_insert, Set.disjoint_insert_right]
        exact ⟨fun h ↦ h.2 rfl, Set.disjoint_of_subset_left Set.sdiff_subset
          (Finset.disjoint_coe.mpr d.disjoint_verts)⟩
      mem_of_adj := fun {a b} hab ↦ by
        rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hai : a ≠ i := fun h ↦ hdeg b (h ▸ hab)
          have hbi : b ≠ i := fun h ↦ hdeg a (h ▸ hab.symm)
          rcases d.isBipartiteWith.mem_of_adj hab with ⟨haT, hbC⟩ | ⟨haC, hbT⟩
          · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hai, haT⟩, Finset.mem_insert_of_mem hbC⟩
          · exact Or.inr ⟨Finset.mem_insert_of_mem haC, Finset.mem_erase.mpr ⟨hbi, hbT⟩⟩
        · exact Or.inr ⟨Finset.mem_insert_self _ _, Finset.mem_erase.mpr ⟨ne_of_lt hk, hkT⟩⟩
        · exact Or.inl ⟨Finset.mem_erase.mpr ⟨ne_of_lt hk, hkT⟩, Finset.mem_insert_self _ _⟩ }
  disjoint_verts := by
    rw [Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase i _, Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      d.disjoint_verts⟩
  union_eq_univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hvi : v = i
    · exact Or.inr (Or.inl hvi)
    · have hv : v ∈ d.updateVerts ∪ d.condVerts := by rw [d.union_eq_univ]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hv with hvT | hvC
      · exact Or.inl ⟨hvi, hvT⟩
      · exact Or.inr (Or.inr hvC)
  zero_mem := Finset.mem_erase.mpr ⟨hne0.symm, d.zero_mem⟩
  keepIdx_mem := Finset.mem_erase.mpr ⟨hnek.symm, d.keepIdx_mem⟩
  unique_neighbor := fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haC
    · refine ⟨k, Or.inr (Or.inl ⟨rfl, rfl⟩), fun w hw ↦ ?_⟩
      rcases hw with hadj | ⟨-, rfl⟩ | ⟨hik, -⟩
      · exact absurd hadj (hdeg w)
      · rfl
      · exact absurd hik (ne_of_gt hk)
    · have hai : a ≠ i := fun h ↦ Finset.disjoint_left.mp d.disjoint_verts hiT (h ▸ haC)
      have hak : a ≠ k := fun h ↦ Finset.disjoint_left.mp d.disjoint_verts hkT (h ▸ haC)
      refine ⟨(d.condSource haC).1.1, Or.inl (d.adj_condSource haC), fun w hw ↦ ?_⟩
      rcases hw with hadj | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact d.eq_condSource_of_adj haC hadj
      · exact absurd h1 hai
      · exact absurd h1 hak
  neighbor_lt := fun a ha w hw ↦ by
    rcases Finset.mem_insert.mp ha with rfl | haC
    · rcases hw with hadj | ⟨-, rfl⟩ | ⟨hik, -⟩
      · exact absurd hadj (hdeg w)
      · exact hk
      · exact absurd hik (ne_of_gt hk)
    · have hai : a ≠ i := fun h ↦ Finset.disjoint_left.mp d.disjoint_verts hiT (h ▸ haC)
      have hak : a ≠ k := fun h ↦ Finset.disjoint_left.mp d.disjoint_verts hkT (h ▸ haC)
      rcases hw with hadj | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact d.neighbor_lt a haC w hadj
      · exact absurd h1 hai
      · exact absurd h1 hak

/-- **Step 1(b)** (`main.tex:365`): update `keepIdx` (`x_θ`) to a vertex `k ∈ d.updateVerts`. -/
def step1bChangeKeepIdx {m : ℕ} [NeZero m] (d : ParamDecision m) {k : Fin m}
    (hk : k ∈ d.updateVerts) : ParamDecision m where
  graph := d.graph
  updateVerts := d.updateVerts
  condVerts := d.condVerts
  keepIdx := k
  isBipartiteWith := d.isBipartiteWith
  disjoint_verts := d.disjoint_verts
  union_eq_univ := d.union_eq_univ
  zero_mem := d.zero_mem
  keepIdx_mem := hk
  unique_neighbor := d.unique_neighbor
  neighbor_lt := d.neighbor_lt

/-- Replace the `ParamDecision` at parameter `θ` inside a `DecisionSet D X P`. -/
noncomputable def DecisionSet.updateAt {V : Type*} [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X}
    (𝒟 : DecisionSet D X P) (θ : V)
    (d' : ∀ [NeZero (moduleSetOfParam D X P θ).card],
      ParamDecision (moduleSetOfParam D X P θ).card) :
    DecisionSet D X P :=
  fun θ' hθ' _ ↦
    if h : θ' = θ then by
      subst h
      exact d'
    else 𝒟 θ' hθ'

/-- Replace the `ParamDecision` at parameter `θ` inside a `CutWalkPoint D X`, preserving
`partition`, `dirGraph`, and `ordering`. -/
noncomputable def CutWalkPoint.updateDecision {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {X : Finset V} (s : CutWalkPoint D X) (θ : V)
    (d' : ∀ [NeZero (moduleSetOfParam D X s.partition θ).card],
      ParamDecision (moduleSetOfParam D X s.partition θ).card) :
    CutWalkPoint D X :=
  { s with decisionSet := s.decisionSet.updateAt θ d' }

/-- Evaluating `DecisionSet.updateAt` at `θ` returns `d'`. -/
@[simp] theorem DecisionSet.updateAt_self {V : Type*} [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X}
    (𝒟 : DecisionSet D X P) (θ : V) (hθX : θ ∉ X)
    {hne : NeZero (moduleSetOfParam D X P θ).card}
    (d' : ∀ [NeZero (moduleSetOfParam D X P θ).card],
      ParamDecision (moduleSetOfParam D X P θ).card) :
    𝒟.updateAt θ d' θ hθX = d' := by
  dsimp only [DecisionSet.updateAt]
  simp only [↓reduceDIte]

/-- Evaluating `DecisionSet.updateAt` away from `θ` is unchanged. -/
@[simp] theorem DecisionSet.updateAt_of_ne {V : Type*} [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X}
    (𝒟 : DecisionSet D X P) {θ θ' : V} (hne_θ : θ' ≠ θ) (hθ'X : θ' ∉ X)
    {hne : NeZero (moduleSetOfParam D X P θ').card}
    (d' : ∀ [NeZero (moduleSetOfParam D X P θ).card],
      ParamDecision (moduleSetOfParam D X P θ).card) :
    𝒟.updateAt θ d' θ' hθ'X = 𝒟 θ' hθ'X := by
  dsimp only [DecisionSet.updateAt]
  simp only [dite_eq_right hne_θ]

end StepOneDecisionMoves

end Papers.arxiv_2311_05248
