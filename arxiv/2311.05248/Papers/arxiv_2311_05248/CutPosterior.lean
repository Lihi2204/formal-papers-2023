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

public import Papers.arxiv_2311_05248.Decisions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Algorithm 2, Cut-Posterior Space, Order Invariance, and Uniqueness

This module formalizes Section 3.2 (`main.tex:195-250`) and the corresponding justifications in
Section B (`main.tex:407-415`) of Tianjin Li, *A General Space of Belief Updates for Model
Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.arxiv_2311_05248.dag_iff_exists_isTopologicalOrdering`
  (Lemma, `main.tex:197-199`): a finite directed graph is a DAG iff it admits a topological
  ordering consistent with all edge directions.
- `Papers.arxiv_2311_05248.moduleParams`, `Papers.arxiv_2311_05248.moduleActiveVars`,
  `Papers.arxiv_2311_05248.exists_adj_activeVars_of_mem_moduleVertices_sdiff`
  (Section 3.2 remark, `main.tex:234`): every omitted boundary data vertex `x ∈ X_{M_i} \ X_{M_i}^*`
  is a parent of some node in `\Theta_{M_i} \cup X_{M_i}^*`.
- `Papers.arxiv_2311_05248.moduleUpdateSet`, `Papers.arxiv_2311_05248.moduleTildeSet`,
  `Papers.arxiv_2311_05248.moduleCondSet`, `Papers.arxiv_2311_05248.condSourceModule`,
  `Papers.arxiv_2311_05248.condSourceModule_adj`, `Papers.arxiv_2311_05248.ActiveUpdateTerm`,
  `Papers.arxiv_2311_05248.moduleUpdateTerm`, `Papers.arxiv_2311_05248.cutPosteriorFactors`
  (Algorithm 2, `main.tex:201-232`).
- `Papers.arxiv_2311_05248.moduleCondDensity`,
  `Papers.arxiv_2311_05248.integral_moduleCondDensity_eq_one`,
  `Papers.arxiv_2311_05248.sum_moduleCondDensity_eq_one`,
  `Papers.arxiv_2311_05248.isolatedConditionalDensity_eq_prod`,
  `Papers.arxiv_2311_05248.tildeCutPosteriorDensity`,
  `Papers.arxiv_2311_05248.tildeCutPosterior_indiscrete_eq_bayesian`,
  `Papers.arxiv_2311_05248.tildeCutPosterior_indiscrete_eq_bayesian_discrete`
  (Algorithm 2 probabilistic factorization over arbitrary measurable spaces and discrete counting
  specialization, equations (3)–(5), `main.tex:218-230`).
- `Papers.arxiv_2311_05248.cutPosteriorFactors_surjective`
  (Proposition `any_ordering_works`, `main.tex:237-239`, `main.tex:407-408`).
- `Papers.arxiv_2311_05248.cutPosteriorFactors_injective`
  (Proposition `post_unique`, `main.tex:245-247`, `main.tex:410-415`).

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Lemma (`main.tex:197-199`): `dag_iff_exists_isTopologicalOrdering`
  - Definition 5 / Algorithm 2 (`main.tex:201-232`): `moduleUpdateSet`, `moduleTildeSet`,
    `moduleCondSet`, `condSourceModule`, `condSourceModule_adj`, `moduleUpdateTerm`,
    `cutPosteriorFactors`, `moduleCondDensity`, `integral_moduleCondDensity_eq_one`,
    `sum_moduleCondDensity_eq_one`, `tildeCutPosteriorDensity`
  - Boundary data node remark (`main.tex:234`):
    `exists_adj_activeVars_of_mem_moduleVertices_sdiff`
  - Proposition 3 (`main.tex:237-239`): `cutPosteriorFactors_surjective`
  - Proposition 4 (`main.tex:245-247`): `cutPosteriorFactors_injective`

## Formalization notes

Note that `main.tex:238` refers to "Algorithm 4" in the statement of Proposition 3
(and `main.tex:408` repeats "Algorithm 4"), referring to Algorithm 2 defined immediately above
(`main.tex:201-232`).
-/

public section

namespace Papers.arxiv_2311_05248

open scoped BigOperators

section TopologicalLemma

/-- **DAG Topological Ordering Lemma** (`main.tex:197-199`): a finite directed graph `G` is
acyclic if and only if its vertices admit a linear ordering `σ` consistent with every directed edge
`G.Adj u v → σ.symm u < σ.symm v`. -/
theorem dag_iff_exists_isTopologicalOrdering {V : Type*} [Fintype V] {G : Digraph V} :
    G.IsAcyclic ↔
      ∃ σ : Fin (Fintype.card V) ≃ V,
        G.IsTopologicalOrdering σ ∧ ∀ ⦃u v : V⦄, G.Adj u v → σ.symm u < σ.symm v := by
  rw [Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering]
  constructor
  · rintro ⟨hL, σ, hσ⟩
    exact ⟨σ, hσ, hL.isTopologicalOrdering_iff_adj_imp_lt.mp hσ⟩
  · rintro ⟨σ, hσ, hadj⟩
    exact ⟨fun _ hv ↦ lt_irrefl _ (hadj hv), σ, hσ⟩

/-- Every directed module graph admits at least one topological ordering. -/
theorem IsDirectedModuleGraph.exists_isTopologicalOrdering {V : Type*} [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X} {G_M : Digraph P.parts}
    (hGM : IsDirectedModuleGraph D X P G_M) :
    ∃ S : Fin (Fintype.card P.parts) ≃ P.parts, G_M.IsTopologicalOrdering S :=
  ((isDirectedModuleGraph_iff D X P).mp hGM).2.exists_isTopologicalOrdering

end TopologicalLemma

section ModuleVariablesAndBoundary

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Hidden parameters `\Theta_{M}` appearing in the module generated by block `B`. -/
noncomputable def moduleParams (D : Digraph V) (X B : Finset V) : Finset V :=
  let _ : Fintype V := Fintype.ofFinite V
  moduleVerticesFinset D X B ∩ paramNodes X

/-- Membership characterization for `moduleParams`. -/
@[simp] theorem mem_moduleParams_iff {D : Digraph V} {X B : Finset V} {θ : V} :
    θ ∈ moduleParams D X B ↔ θ ∈ moduleVertices D X B ∧ θ ∉ X := by
  let _ : Fintype V := Fintype.ofFinite V
  dsimp only [moduleParams]
  simp

/-- Active variables `\Theta_{M_i} \cup X_{M_i}^*` partitioned in Step 2 of Algorithm 2 for
block `B`. -/
noncomputable def moduleActiveVars (D : Digraph V) (X B : Finset V) : Finset V :=
  moduleParams D X B ∪ B

/-- Membership characterization for `moduleActiveVars`. -/
@[simp] theorem mem_moduleActiveVars_iff {D : Digraph V} {X B : Finset V} {v : V} :
    v ∈ moduleActiveVars D X B ↔
      v ∈ moduleVertices D X B ∧ (v ∉ X ∨ v ∈ B) := by
  dsimp only [moduleActiveVars]
  simp only [Finset.mem_union, mem_moduleParams_iff]
  constructor
  · rintro (⟨hvM, hvX⟩ | hvB)
    · exact ⟨hvM, Or.inl hvX⟩
    · exact ⟨subset_moduleVertices D X B hvB, Or.inr hvB⟩
  · rintro ⟨hvM, hvX | hvB⟩
    · exact Or.inl ⟨hvM, hvX⟩
    · exact Or.inr hvB

/-- A vertex of a module `moduleVertices D X B` lies in `moduleActiveVars D X B` if and only if
it is not in `X \ B`. -/
theorem mem_moduleActiveVars_iff_notMem_sdiff {D : Digraph V} {X B : Finset V} {v : V}
    (hv : v ∈ moduleVertices D X B) :
    v ∈ moduleActiveVars D X B ↔ v ∉ (X : Set V) \ (B : Set V) := by
  rw [mem_moduleActiveVars_iff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe, not_and, not_not]
  refine ⟨fun h hvX ↦ h.2.resolve_left (fun hn ↦ hn hvX), fun h ↦ ⟨hv, ?_⟩⟩
  by_cases hvX : v ∈ X
  · exact Or.inr (h hvX)
  · exact Or.inl hvX

/-- **Section 3.2 boundary data remark** (`main.tex:234`): any omitted data node
`x ∈ X_{M_i} \ X_{M_i}^*` appearing in `moduleVertices D X B` is a parent of some variable
`ψ ∈ \Theta_{M_i} \cup X_{M_i}^*` in `moduleActiveVars D X B`. -/
theorem exists_adj_activeVars_of_mem_moduleVertices_sdiff {D : Digraph V} {X B : Finset V} {x : V}
    (hxM : x ∈ moduleVertices D X B) (hx_out : x ∉ B) :
    ∃ ψ ∈ moduleActiveVars D X B, D.Adj x ψ := by
  rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hxM with
    hxB | ⟨w, Y, hYB, hxw, hreach⟩
  · exact absurd hxB hx_out
  · obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
    have hw_not : w ∉ (X : Set V) \ (B : Set V) := by
      have hhead : q.vertices.head? = some w := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
      exact hq w (List.mem_of_mem_head? hhead)
    have hwM : w ∈ moduleVertices D X B := by
      refine mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr ?_
      by_cases hwY : w = Y
      · subst hwY; exact Or.inl hYB
      · have hchain := TauCeti.ArrowWalk.isChain_vertices q
        have hhead : q.vertices.head? = some w := by
          rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
        have hlast := TauCeti.ArrowWalk.vertices_getLast? q
        cases hqv : q.vertices with
        | nil => simp [hqv] at hhead
        | cons a l =>
          rw [hqv] at hhead hlast hchain
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases l with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            exact absurd hlast hwY
          | cons z rest =>
            have hcc := List.isChain_cons_cons.mp hchain
            have hwz : D.Adj a z := hcc.1.some.down
            have hlast_tail : (z :: rest).getLast? = some Y := by
              simpa [List.getLast?_cons_cons] using hlast
            obtain ⟨r, hr⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hcc.2 rfl hlast_tail
            refine Or.inr ⟨z, Y, hYB, hwz, TauCeti.reachableAvoiding_def.mpr ⟨r, fun u hu ↦ ?_⟩⟩
            apply hq u
            rw [hqv, List.mem_cons]
            exact Or.inr (by rw [← hr]; exact hu)
    exact ⟨w, (mem_moduleActiveVars_iff_notMem_sdiff hwM).mpr hw_not, hxw⟩

/-- Every parent of a variable `ψ ∈ moduleActiveVars D X B` lies in `moduleVertices D X B`. -/
theorem inNeighborSet_subset_moduleVertices_of_mem_activeVars {D : Digraph V} {X B : Finset V}
    {ψ : V} (hψ : ψ ∈ moduleActiveVars D X B) :
    D.inNeighborSet ψ ⊆ moduleVertices D X B := by
  have hψM : ψ ∈ moduleVertices D X B := (mem_moduleActiveVars_iff.mp hψ).1
  have hψ_not := (mem_moduleActiveVars_iff_notMem_sdiff hψM).mp hψ
  exact inNeighborSet_subset_moduleVertices hψM hψ_not

end ModuleVariablesAndBoundary

section Algorithm2

/-- If `θ ∈ moduleVertices D X B.1`, then `moduleSetOfParam D X P θ` has positive cardinality. -/
theorem moduleSetOfParam_neZero_of_mem {V : Type*} [DecidableEq V] {D : Digraph V}
    {X : Finset V} {P : Finpartition X} {B : P.parts} {θ : V}
    (hθM : θ ∈ moduleVertices D X B.1) :
    NeZero (moduleSetOfParam D X P θ).card :=
  ⟨Nat.ne_of_gt (Finset.card_pos.mpr ⟨B, mem_moduleSetOfParam_iff.mpr hθM⟩)⟩

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Step 2 of Algorithm 2 (`main.tex:205-215`): updated hidden parameters `U_{M_i}` in module
`B`. Includes all unique-module parameters `\doubleunderline{\Theta}_{M_i}` and all shared
parameters whose kept copy `x_θ` is at module `B`. -/
noncomputable def moduleUpdateSet (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    Finset V := by
  classical
  let p : {v : V // v ∈ moduleParams D X B.1} → Prop := fun θ ↦
    have hθ := mem_moduleParams_iff.mp θ.2
    let _ : NeZero (moduleSetOfParam D X P θ.1).card := moduleSetOfParam_neZero_of_mem hθ.1
    paramModuleRank D X P S θ.1 (mem_moduleSetOfParam_iff.mpr hθ.1) = (𝒟 θ.1 hθ.2).keepIdx
  exact ((moduleParams D X B.1).attach.filter p).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `moduleUpdateSet`. -/
theorem mem_moduleUpdateSet_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P} {B : P.parts} {θ : V} :
    θ ∈ moduleUpdateSet D X P S 𝒟 B ↔
      ∃ (hθM : θ ∈ moduleVertices D X B.1) (hθX : θ ∉ X),
        let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
        paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) =
          (𝒟 θ hθX).keepIdx := by
  classical
  dsimp only [moduleUpdateSet]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_moduleParams_iff]
  constructor
  · rintro ⟨a, ⟨haM, haX⟩, hrank, rfl⟩
    exact ⟨haM, haX, hrank⟩
  · rintro ⟨hθM, hθX, hrank⟩
    exact ⟨θ, ⟨hθM, hθX⟩, hrank, rfl⟩

/-- Step 2(b) (`main.tex:208`): every unique-module parameter `θ ∈ \doubleunderline{\Theta}`
belonging to module `B` belongs to `U_B`. -/
theorem mem_moduleUpdateSet_of_mem_uniqueParams {D : Digraph V} {X : Finset V}
    {P : Finpartition X} {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P}
    {B : P.parts} {θ : V} (huniq : let _ := Fintype.ofFinite V; θ ∈ uniqueParams D X P)
    (hθM : θ ∈ moduleVertices D X B.1) :
    θ ∈ moduleUpdateSet D X P S 𝒟 B := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [mem_uniqueParams_iff] at huniq
  refine mem_moduleUpdateSet_iff.mpr ⟨hθM, huniq.1, ?_⟩
  let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
  have h1 : (moduleSetOfParam D X P θ).card = 1 := huniq.2
  have ha := (paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM)).isLt
  have hb := (𝒟 θ huniq.1).keepIdx.isLt
  exact Fin.ext (by omega)

/-- Step 2 of Algorithm 2 (`main.tex:212`): parameters `T_{M_i}` introduced as new tilde copies
in module `B`. -/
noncomputable def moduleTildeSet (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    Finset V := by
  classical
  let p : {v : V // v ∈ moduleParams D X B.1} → Prop := fun θ ↦
    have hθ := mem_moduleParams_iff.mp θ.2
    let _ : NeZero (moduleSetOfParam D X P θ.1).card := moduleSetOfParam_neZero_of_mem hθ.1
    let y := paramModuleRank D X P S θ.1 (mem_moduleSetOfParam_iff.mpr hθ.1)
    y ≠ (𝒟 θ.1 hθ.2).keepIdx ∧ y ∈ (𝒟 θ.1 hθ.2).updateVerts
  exact ((moduleParams D X B.1).attach.filter p).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `moduleTildeSet`. -/
theorem mem_moduleTildeSet_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P} {B : P.parts} {θ : V} :
    θ ∈ moduleTildeSet D X P S 𝒟 B ↔
      ∃ (hθM : θ ∈ moduleVertices D X B.1) (hθX : θ ∉ X),
        let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
        let y := paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM)
        y ≠ (𝒟 θ hθX).keepIdx ∧ y ∈ (𝒟 θ hθX).updateVerts := by
  classical
  dsimp only [moduleTildeSet]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_moduleParams_iff]
  constructor
  · rintro ⟨a, ⟨haM, haX⟩, hy, rfl⟩
    exact ⟨haM, haX, hy⟩
  · rintro ⟨hθM, hθX, hy⟩
    exact ⟨θ, ⟨hθM, hθX⟩, hy, rfl⟩

/-- Conditioned parameters `\Theta_{C_{M_i}} = C_{M_i} \cap \Theta` in module `B`. -/
noncomputable def moduleCondParams (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    Finset V := by
  classical
  let p : {v : V // v ∈ moduleParams D X B.1} → Prop := fun θ ↦
    have hθ := mem_moduleParams_iff.mp θ.2
    let _ : NeZero (moduleSetOfParam D X P θ.1).card := moduleSetOfParam_neZero_of_mem hθ.1
    paramModuleRank D X P S θ.1 (mem_moduleSetOfParam_iff.mpr hθ.1) ∈ (𝒟 θ.1 hθ.2).condVerts
  exact ((moduleParams D X B.1).attach.filter p).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `moduleCondParams`. -/
theorem mem_moduleCondParams_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P} {B : P.parts} {θ : V} :
    θ ∈ moduleCondParams D X P S 𝒟 B ↔
      ∃ (hθM : θ ∈ moduleVertices D X B.1) (hθX : θ ∉ X),
        let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
        paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) ∈
          (𝒟 θ hθX).condVerts := by
  classical
  dsimp only [moduleCondParams]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_moduleParams_iff]
  constructor
  · rintro ⟨a, ⟨haM, haX⟩, hC, rfl⟩
    exact ⟨haM, haX, hC⟩
  · rintro ⟨hθM, hθX, hC⟩
    exact ⟨θ, ⟨hθM, hθX⟩, hC, rfl⟩

/-- Step 2 of Algorithm 2 (`main.tex:207, 213`): conditioned variables `C_{M_i}` in module `B`,
consisting of core data nodes `B.1` and parameters whose decision places `B` in `C_θ`. -/
noncomputable def moduleCondSet (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    Finset V :=
  B.1 ∪ moduleCondParams D X P S 𝒟 B

/-- `moduleCondSet` is the disjoint union `B.1 ∪ moduleCondParams D X P S 𝒟 B`. -/
theorem moduleCondSet_eq_union (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    moduleCondSet D X P S 𝒟 B = B.1 ∪ moduleCondParams D X P S 𝒟 B := by rfl

/-- Membership characterization for `moduleCondSet`. -/
theorem mem_moduleCondSet_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P} {B : P.parts} {v : V} :
    v ∈ moduleCondSet D X P S 𝒟 B ↔ v ∈ B.1 ∨ v ∈ moduleCondParams D X P S 𝒟 B := by
  rw [moduleCondSet_eq_union, Finset.mem_union]

/-- `moduleCondSet ∩ X = B.1` (`X_{C_{M_i}} = X_{M_i}^*`). -/
@[simp] theorem moduleCondSet_inter_data (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    moduleCondSet D X P S 𝒟 B ∩ X = B.1 := by
  ext v
  simp only [Finset.mem_inter, mem_moduleCondSet_iff]
  constructor
  · rintro ⟨hvB | hvCP, hvX'⟩
    · exact hvB
    · rcases mem_moduleCondParams_iff.mp hvCP with ⟨_, hvX, _⟩
      exact absurd hvX' hvX
  · intro hvB
    exact ⟨Or.inl hvB, P.le B.2 hvB⟩

/-- `moduleCondSet ∩ paramNodes X = moduleCondParams` (`\Theta_{C_{M_i}}`). -/
@[simp] theorem moduleCondSet_inter_paramNodes (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    let _ : Fintype V := Fintype.ofFinite V
    moduleCondSet D X P S 𝒟 B ∩ paramNodes X = moduleCondParams D X P S 𝒟 B := by
  let _ : Fintype V := Fintype.ofFinite V
  ext v
  simp only [Finset.mem_inter, mem_moduleCondSet_iff, mem_paramNodes_iff]
  constructor
  · rintro ⟨hvB | hvCP, hvX'⟩
    · exact absurd (P.le B.2 hvB) hvX'
    · exact hvCP
  · intro hvCP
    exact ⟨Or.inr hvCP, (mem_moduleCondParams_iff.mp hvCP).2.1⟩

/-- `moduleUpdateSet`, `moduleTildeSet`, and `moduleCondSet` are pairwise disjoint. -/
theorem moduleUpdate_tilde_cond_disjoint (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    Disjoint (moduleUpdateSet D X P S 𝒟 B) (moduleTildeSet D X P S 𝒟 B) ∧
      Disjoint (moduleUpdateSet D X P S 𝒟 B) (moduleCondSet D X P S 𝒟 B) ∧
      Disjoint (moduleTildeSet D X P S 𝒟 B) (moduleCondSet D X P S 𝒟 B) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro θ hU hT
    rcases mem_moduleUpdateSet_iff.mp hU with ⟨hθM, hθX, hrank⟩
    rcases mem_moduleTildeSet_iff.mp hT with ⟨_, _, hne, _⟩
    exact hne hrank
  · rw [Finset.disjoint_left]
    intro θ hU hC
    rcases mem_moduleUpdateSet_iff.mp hU with ⟨hθM, hθX, hrank⟩
    rcases mem_moduleCondSet_iff.mp hC with hB | hCP
    · exact hθX (P.le B.2 hB)
    · rcases mem_moduleCondParams_iff.mp hCP with ⟨_, _, hmemC⟩
      let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
      have hk := (𝒟 θ hθX).keepIdx_mem
      have hrank' : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) =
          (𝒟 θ hθX).keepIdx := hrank
      have hmemC' : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) ∈
          (𝒟 θ hθX).condVerts := hmemC
      rw [hrank', ParamDecision.condVerts_eq_compl, Finset.mem_compl] at hmemC'
      exact hmemC' hk
  · rw [Finset.disjoint_left]
    intro θ hT hC
    rcases mem_moduleTildeSet_iff.mp hT with ⟨hθM, hθX, _, hmemT⟩
    rcases mem_moduleCondSet_iff.mp hC with hB | hCP
    · exact hθX (P.le B.2 hB)
    · rcases mem_moduleCondParams_iff.mp hCP with ⟨_, _, hmemC⟩
      let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
      have hmemT' : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) ∈
          (𝒟 θ hθX).updateVerts := hmemT
      have hmemC' : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) ∈
          (𝒟 θ hθX).condVerts := hmemC
      rw [ParamDecision.condVerts_eq_compl, Finset.mem_compl] at hmemC'
      exact hmemC' hmemT'

/-- `moduleUpdateSet ∪ moduleTildeSet ∪ moduleCondSet` partitions `moduleActiveVars D X B.1`. -/
theorem moduleUpdate_union_tilde_union_cond_eq (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B ∪ moduleCondSet D X P S 𝒟 B =
      moduleActiveVars D X B.1 := by
  ext v
  simp only [Finset.mem_union, mem_moduleCondSet_iff, mem_moduleActiveVars_iff]
  constructor
  · rintro ((hU | hT) | (hvB | hCP))
    · rcases mem_moduleUpdateSet_iff.mp hU with ⟨hM, hX, _⟩; exact ⟨hM, Or.inl hX⟩
    · rcases mem_moduleTildeSet_iff.mp hT with ⟨hM, hX, _⟩; exact ⟨hM, Or.inl hX⟩
    · exact ⟨subset_moduleVertices D X B.1 hvB, Or.inr hvB⟩
    · rcases mem_moduleCondParams_iff.mp hCP with ⟨hM, hX, _⟩; exact ⟨hM, Or.inl hX⟩
  · rintro ⟨hvM, hvX | hvB⟩
    · let _ : NeZero (moduleSetOfParam D X P v).card := moduleSetOfParam_neZero_of_mem hvM
      let d := 𝒟 v hvX
      let y := paramModuleRank D X P S v (mem_moduleSetOfParam_iff.mpr hvM)
      by_cases hyU : y ∈ d.updateVerts
      · by_cases hyk : y = d.keepIdx
        · exact Or.inl (Or.inl (mem_moduleUpdateSet_iff.mpr ⟨hvM, hvX, hyk⟩))
        · exact Or.inl (Or.inr (mem_moduleTildeSet_iff.mpr ⟨hvM, hvX, hyk, hyU⟩))
      · have hyC : y ∈ d.condVerts := by
          rw [d.condVerts_eq_compl, Finset.mem_compl]
          exact hyU
        exact Or.inr (Or.inr (mem_moduleCondParams_iff.mpr ⟨hvM, hvX, hyC⟩))
    · exact Or.inr (Or.inl hvB)

/-- Step 3 of Algorithm 2 (`main.tex:217`): for any conditioned parameter `θ ∈ moduleCondParams B`,
`condSourceModule D X P S 𝒟 B hθ` returns the strictly earlier module `M_j` whose version of `θ`
(either `θ` itself if `M_j ∈ U_θ`, or `\tilde{θ}^{(M_j)}` if `M_j ∈ T_θ \ {M_{x_θ}}`) is
conditioned on inside module `B`. -/
noncomputable def condSourceModule (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts)
    {θ : V} (hθ : θ ∈ moduleCondParams D X P S 𝒟 B) : P.parts :=
  have hspec := mem_moduleCondParams_iff.mp hθ
  have hθM : θ ∈ moduleVertices D X B.1 := hspec.1
  have hθX : θ ∉ X := hspec.2.1
  let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
  let y := paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM)
  have hyC : y ∈ (𝒟 θ hθX).condVerts := hspec.2.2
  paramModuleAt D X P S θ ((𝒟 θ hθX).condSource hyC).1.1

/-- The source module `condSourceModule` contains `θ`, precedes `B` in topological order `S`, and
either updates `θ` or creates a tilde copy of `θ`. -/
theorem condSourceModule_spec {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P} {B : P.parts}
    {θ : V} (hθ : θ ∈ moduleCondParams D X P S 𝒟 B) :
    let B' := condSourceModule D X P S 𝒟 B hθ
    θ ∈ moduleVertices D X B'.1 ∧ S.symm B' < S.symm B ∧
      (θ ∈ moduleUpdateSet D X P S 𝒟 B' ∨ θ ∈ moduleTildeSet D X P S 𝒟 B') := by
  dsimp only [condSourceModule]
  have hspec := mem_moduleCondParams_iff.mp hθ
  have hθM : θ ∈ moduleVertices D X B.1 := hspec.1
  have hθX : θ ∉ X := hspec.2.1
  let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθM
  let y := paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM)
  have hyC : y ∈ (𝒟 θ hθX).condVerts := hspec.2.2
  let src := (𝒟 θ hθX).condSource hyC
  let B' := paramModuleAt D X P S θ src.1.1
  have hB'M : B' ∈ moduleSetOfParam D X P θ := paramModuleAt_mem D X P S θ src.1.1
  have hθB' : θ ∈ moduleVertices D X B'.1 := mem_moduleSetOfParam_iff.mp hB'M
  have hlt : S.symm B' < S.symm B := by
    have h1 := (paramModuleAt_strictMono D X P S θ).mp src.2
    simpa only [B', y, paramModuleAt_paramModuleRank] using h1
  refine ⟨hθB', hlt, ?_⟩
  let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθB'
  have hrank : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθB') = src.1.1 := by
    simp [B']
  by_cases heq : src.1.1 = (𝒟 θ hθX).keepIdx
  · left
    exact mem_moduleUpdateSet_iff.mpr ⟨hθB', hθX, by convert hrank.trans heq⟩
  · right
    have h1 :
        let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθB'
        paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθB') ≠ (𝒟 θ hθX).keepIdx := by
      rw [hrank]; exact heq
    have h2 :
        let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hθB'
        paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθB') ∈
          (𝒟 θ hθX).updateVerts := by
      rw [hrank]; exact src.1.2
    exact mem_moduleTildeSet_iff.mpr ⟨hθB', hθX, h1, h2⟩

/-- The decision graph `(𝒟 θ hθX).graph` connects the rank of `B` to the rank of
`condSourceModule D X P S 𝒟 B hθ`. -/
theorem condSourceModule_adj {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P} {B : P.parts}
    {θ : V} (hθ : θ ∈ moduleCondParams D X P S 𝒟 B)
    [NeZero (moduleSetOfParam D X P θ).card] :
    (𝒟 θ (mem_moduleCondParams_iff.mp hθ).2.1).graph.Adj
      (paramModuleRank D X P S θ
        (mem_moduleSetOfParam_iff.mpr (mem_moduleCondParams_iff.mp hθ).1))
      (paramModuleRank D X P S θ
        (mem_moduleSetOfParam_iff.mpr (condSourceModule_spec hθ).1)) := by
  have hspec := mem_moduleCondParams_iff.mp hθ
  have hrank :
      paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr (condSourceModule_spec hθ).1) =
        ((𝒟 θ hspec.2.1).condSource hspec.2.2).1.1 := by
    apply paramModuleAt_injective D X P S θ
    rw [paramModuleAt_paramModuleRank]
    rfl
  rw [hrank]
  exact (𝒟 θ hspec.2.1).adj_condSource hspec.2.2

/-- Structural specification of a non-trivial Step 4 update term (`U_{M_i} ≠ ∅`,
`main.tex:218-222, 246`), recording `U_{M_i}`, `T_{M_i}`, `C_{M_i}`, and the source module `M_j`
for each conditioned parameter `θ ∈ \Theta_{C_{M_i}}`. -/
@[ext] structure ActiveUpdateTerm (V M : Type*) where
  /-- Updated parameters `U_{M_i}`. -/
  updateParams : Finset V
  /-- Tilde parameters `T_{M_i}` introduced in `M_i`. -/
  tildeParams : Finset V
  /-- Conditioned variables `C_{M_i}` (`X_{M_i}^* ∪ \Theta_{C_{M_i}}`). -/
  condVars : Finset V
  /-- For each `θ ∈ \Theta_{C_{M_i}}`, `some M_j` identifying the prior module whose copy of `θ`
  is conditioned on; `none` elsewhere. -/
  condSource : V → Option M

/-- Step 4 update term specification for module `B` (`none` represents the trivial constant factor
`1` when `U_B = ∅`, `main.tex:218-222`). -/
noncomputable def moduleUpdateTerm (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    Option (ActiveUpdateTerm V P.parts) :=
  if (moduleUpdateSet D X P S 𝒟 B).Nonempty then
    some
      { updateParams := moduleUpdateSet D X P S 𝒟 B
        tildeParams := moduleTildeSet D X P S 𝒟 B
        condVars := moduleCondSet D X P S 𝒟 B
        condSource := fun θ ↦
          if hθ : θ ∈ moduleCondParams D X P S 𝒟 B then
            some (condSourceModule D X P S 𝒟 B hθ)
          else none }
  else none

/-- Definitional characterization of `moduleUpdateTerm`. -/
lemma moduleUpdateTerm_def (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    moduleUpdateTerm D X P S 𝒟 B =
      if (moduleUpdateSet D X P S 𝒟 B).Nonempty then
        some
          { updateParams := moduleUpdateSet D X P S 𝒟 B
            tildeParams := moduleTildeSet D X P S 𝒟 B
            condVars := moduleCondSet D X P S 𝒟 B
            condSource := fun θ ↦
              if hθ : θ ∈ moduleCondParams D X P S 𝒟 B then
                some (condSourceModule D X P S 𝒟 B hθ)
              else none }
      else none := by rfl

/-- The family of module update terms produced by Algorithm 2 across all modules `B : P.parts`
(`main.tex:246`). -/
noncomputable def cutPosteriorFactors (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) :
    P.parts → Option (ActiveUpdateTerm V P.parts) :=
  fun B ↦ moduleUpdateTerm D X P S 𝒟 B

/-- Evaluation of `cutPosteriorFactors` at a block `B`. -/
@[simp] theorem cutPosteriorFactors_apply (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts) :
    cutPosteriorFactors D X P S 𝒟 B = moduleUpdateTerm D X P S 𝒟 B := by rfl

/-- **Space `\mathcal{P}` of cut-posteriors** for `(D, X, P, G_M)` (`main.tex:237-241`): the
image of `cutPosteriorFactors` over all topological orderings `S` of `G_M` and all decision sets
`𝒟 : DecisionSet D X P`. -/
def CutPosteriorSpace (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (G_M : Digraph P.parts) : Set (P.parts → Option (ActiveUpdateTerm V P.parts)) :=
  {p | ∃ (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P),
    G_M.IsTopologicalOrdering S ∧ cutPosteriorFactors D X P S 𝒟 = p}

/-- Membership characterization for `CutPosteriorSpace`. -/
theorem mem_cutPosteriorSpace_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} {p : P.parts → Option (ActiveUpdateTerm V P.parts)} :
    p ∈ CutPosteriorSpace D X P G_M ↔
      ∃ (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P),
        G_M.IsTopologicalOrdering S ∧ cutPosteriorFactors D X P S 𝒟 = p := by rfl

end Algorithm2

section ProbabilisticSemantics

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Variable configuration inside module `B` for Algorithm 2 Step 4: assigns observed data `xData`
on `X`, main parameters `θMain` on `U_B`, newly introduced tilde parameters `tilde B` on `T_B`,
and the linked upstream parameter copy (`θMain` or `tilde B'`) for `θ ∈ \Theta_{C_B}`. -/
noncomputable def moduleConfig {α : V → Type*} (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts)
    (xData : ∀ v, α v) (θMain : ∀ v, α v) (tilde : ∀ (_ : P.parts) (v : V), α v) (v : V) :
    α v :=
  if v ∈ X then xData v
  else if v ∈ moduleUpdateSet D X P S 𝒟 B then θMain v
  else if v ∈ moduleTildeSet D X P S 𝒟 B then tilde B v
  else if hv : v ∈ moduleCondParams D X P S 𝒟 B then
    let B' := condSourceModule D X P S 𝒟 B hv
    if v ∈ moduleUpdateSet D X P S 𝒟 B' then θMain v else tilde B' v
  else θMain v

/-- Definitional unfolding of `moduleConfig`. -/
lemma moduleConfig_def {α : V → Type*} (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) (B : P.parts)
    (xData : ∀ v, α v) (θMain : ∀ v, α v) (tilde : ∀ (_ : P.parts) (v : V), α v) (v : V) :
    moduleConfig D X P S 𝒟 B xData θMain tilde v =
      if v ∈ X then xData v
      else if v ∈ moduleUpdateSet D X P S 𝒟 B then θMain v
      else if v ∈ moduleTildeSet D X P S 𝒟 B then tilde B v
      else if hv : v ∈ moduleCondParams D X P S 𝒟 B then
        let B' := condSourceModule D X P S 𝒟 B hv
        if v ∈ moduleUpdateSet D X P S 𝒟 B' then θMain v else tilde B' v
      else θMain v := by rfl

/-- Unnormalized within-module joint factor
`∏ v ∈ \Theta_B ∪ X_B^*, K v (pa(v)) v` used in equation (3) (`main.tex:219-221`). -/
noncomputable def moduleJointWeight {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts) (xData θMain : ∀ v, α v)
    (tilde : ∀ (_ : P.parts) (v : V), α v) : ℝ :=
  let cfg := moduleConfig D X P S 𝒟 B xData θMain tilde
  ∏ v ∈ moduleActiveVars D X B.1, K v (fun w ↦ cfg w.1) (cfg v)

/-- Definitional unfolding of `moduleJointWeight`. -/
lemma moduleJointWeight_def {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts) (xData θMain : ∀ v, α v)
    (tilde : ∀ (_ : P.parts) (v : V), α v) :
    moduleJointWeight D K X P S 𝒟 B xData θMain tilde =
      ∏ v ∈ moduleActiveVars D X B.1,
        K v (fun w ↦ moduleConfig D X P S 𝒟 B xData θMain tilde w.1)
          (moduleConfig D X P S 𝒟 B xData θMain tilde v) := by rfl

/-- On a finite product of finite discrete spaces, Bochner integration against the product counting
measure `Measure.pi (fun _ ↦ Measure.count)` reduces to a finite sum. -/
theorem integral_pi_count {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (f : (∀ i, β i) → ℝ) :
    (∫ x : ∀ i, β i, f x ∂(MeasureTheory.Measure.pi fun _ ↦ MeasureTheory.Measure.count)) =
      ∑ x : ∀ i, β i, f x := by
  have : MeasurableSingletonClass (∀ i, β i) := ⟨fun x ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)⟩
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsing : (MeasureTheory.Measure.pi fun i : ι ↦
      (MeasureTheory.Measure.count : MeasureTheory.Measure (β i))) {x} = 1 := by
    rw [MeasureTheory.Measure.pi_singleton]; simp
  simp [MeasureTheory.Measure.real_def, hsing]

/-- Conditional density factor `p(\Theta_{U_B}, \tilde{\Theta}_{T_B} | X_{C_B}, \Theta'_{C_B})`
for module `B` (Step 4, `main.tex:218-222`), equal to `1` when `U_B = ∅`. For arbitrary
measurable coordinate spaces `α v` with reference measures `μ v`, the denominator integrates
`moduleJointWeight` over assignments to `U_B ∪ T_B` with respect to `Measure.pi (fun v ↦ μ v.1)`
while holding `X_{C_B}` and `\Theta'_{C_B}` fixed. -/
noncomputable def moduleCondDensity {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts) (xData θMain : ∀ v, α v)
    (tilde : ∀ (_ : P.parts) (v : V), α v) : ℝ :=
  if (moduleUpdateSet D X P S 𝒟 B).Nonempty then
    let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
    let num := moduleJointWeight D K X P S 𝒟 B xData θMain tilde
    let den := ∫ u : (∀ v : freeVars, α v.1),
      let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
      let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
        if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
      moduleJointWeight D K X P S 𝒟 B xData θ' tilde'
      ∂(MeasureTheory.Measure.pi fun v : freeVars ↦ μ v.1)
    if den = 0 then 0 else num / den
  else 1

/-- Definitional unfolding of `moduleCondDensity`. -/
lemma moduleCondDensity_def {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts) (xData θMain : ∀ v, α v)
    (tilde : ∀ (_ : P.parts) (v : V), α v) :
    moduleCondDensity D μ K X P S 𝒟 B xData θMain tilde =
      if (moduleUpdateSet D X P S 𝒟 B).Nonempty then
        let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
        let num := moduleJointWeight D K X P S 𝒟 B xData θMain tilde
        let den := ∫ u : (∀ v : freeVars, α v.1),
          let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
          let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
            if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
          moduleJointWeight D K X P S 𝒟 B xData θ' tilde'
          ∂(MeasureTheory.Measure.pi fun v : freeVars ↦ μ v.1)
        if den = 0 then 0 else num / den
      else 1 := by rfl

/-- **Conditional normalization of `moduleCondDensity`** (`main.tex:218-222`): whenever `U_B` is
nonempty and the marginalizing integral over `U_B ∪ T_B` is nonzero, integrating
`moduleCondDensity` over all assignments `u` to `freeVars = U_B ∪ T_B` against `Measure.pi`
equals `1`. -/
theorem integral_moduleCondDensity_eq_one {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts)
    (hU : (moduleUpdateSet D X P S 𝒟 B).Nonempty)
    (xData θMain : ∀ v, α v) (tilde : ∀ (_ : P.parts) (v : V), α v)
    (hden : (∫ u : (∀ v : ↥(moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B),
        α v.1),
      let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
      let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
      let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
        if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
      moduleJointWeight D K X P S 𝒟 B xData θ' tilde'
      ∂(MeasureTheory.Measure.pi fun v :
        ↥(moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B) ↦ μ v.1)) ≠ 0) :
    (∫ u : (∀ v : ↥(moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B), α v.1),
      let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
      let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
      let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
        if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
      moduleCondDensity D μ K X P S 𝒟 B xData θ' tilde'
      ∂(MeasureTheory.Measure.pi fun v :
        ↥(moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B) ↦ μ v.1)) = 1 := by
  classical
  let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
  let ν : MeasureTheory.Measure (∀ v : ↥freeVars, α v.1) :=
    MeasureTheory.Measure.pi fun v : ↥freeVars ↦ μ v.1
  let den : ℝ := ∫ u : (∀ v : ↥freeVars, α v.1),
    moduleJointWeight D K X P S 𝒟 B xData
      (fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v)
      (fun B₀ v ↦ if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v) ∂ν
  have hterm : ∀ u₀ : (∀ v : ↥freeVars, α v.1),
      moduleCondDensity D μ K X P S 𝒟 B xData
        (fun v ↦ if h : v ∈ freeVars then u₀ ⟨v, h⟩ else θMain v)
        (fun B₀ v ↦ if h : B₀ = B ∧ v ∈ freeVars then u₀ ⟨v, h.2⟩ else tilde B₀ v) =
      moduleJointWeight D K X P S 𝒟 B xData
        (fun v ↦ if h : v ∈ freeVars then u₀ ⟨v, h⟩ else θMain v)
        (fun B₀ v ↦ if h : B₀ = B ∧ v ∈ freeVars then u₀ ⟨v, h.2⟩ else tilde B₀ v) / den := by
    intro u₀
    rw [moduleCondDensity_def, ite_eq_left hU]
    have heq_den : (∫ u : (∀ v : ↥freeVars, α v.1),
        moduleJointWeight D K X P S 𝒟 B xData
          (fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else
            if h₀ : v ∈ freeVars then u₀ ⟨v, h₀⟩ else θMain v)
          (fun B₀ v ↦ if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else
            if h₀ : B₀ = B ∧ v ∈ freeVars then u₀ ⟨v, h₀.2⟩ else tilde B₀ v) ∂ν) = den := by
      congr 1; funext u; congr 1
      · funext v; by_cases hv : v ∈ freeVars <;> simp [hv]
      · funext B₀ v; by_cases hBv : B₀ = B ∧ v ∈ freeVars <;> simp [hBv]
    change (if _ = 0 then 0 else _ / _) = _
    rw [heq_den, ite_eq_right hden]
  calc
    (∫ u₀ : (∀ v : ↥freeVars, α v.1),
        moduleCondDensity D μ K X P S 𝒟 B xData
          (fun v ↦ if h : v ∈ freeVars then u₀ ⟨v, h⟩ else θMain v)
          (fun B₀ v ↦ if h : B₀ = B ∧ v ∈ freeVars then u₀ ⟨v, h.2⟩ else tilde B₀ v) ∂ν)
        = ∫ u₀ : (∀ v : ↥freeVars, α v.1),
            moduleJointWeight D K X P S 𝒟 B xData
              (fun v ↦ if h : v ∈ freeVars then u₀ ⟨v, h⟩ else θMain v)
              (fun B₀ v ↦ if h : B₀ = B ∧ v ∈ freeVars then u₀ ⟨v, h.2⟩ else tilde B₀ v) /
              den ∂ν := congrArg _ (funext hterm)
    _ = den / den := MeasureTheory.integral_div den _
    _ = 1 := div_self hden

/-- Counting-measure specialization of `moduleCondDensity` on finite state spaces. -/
theorem moduleCondDensity_count_eq {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts) (xData θMain : ∀ v, α v)
    (tilde : ∀ (_ : P.parts) (v : V), α v) :
    moduleCondDensity D (fun _ ↦ MeasureTheory.Measure.count) K X P S 𝒟 B xData θMain tilde =
      if (moduleUpdateSet D X P S 𝒟 B).Nonempty then
        let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
        let num := moduleJointWeight D K X P S 𝒟 B xData θMain tilde
        let den := ∑ u : (∀ v : freeVars, α v.1),
          let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
          let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
            if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
          moduleJointWeight D K X P S 𝒟 B xData θ' tilde'
        if den = 0 then 0 else num / den
      else 1 := by
  rw [moduleCondDensity_def]
  simp only [integral_pi_count]

/-- Discrete counting-measure normalization of `moduleCondDensity` (`main.tex:218-222`). -/
theorem sum_moduleCondDensity_eq_one {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (B : P.parts)
    (hU : (moduleUpdateSet D X P S 𝒟 B).Nonempty)
    (xData θMain : ∀ v, α v) (tilde : ∀ (_ : P.parts) (v : V), α v)
    (hden : (∑ u : (∀ v : ↥(moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B),
        α v.1),
      let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
      let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
      let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
        if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
      moduleJointWeight D K X P S 𝒟 B xData θ' tilde') ≠ 0) :
    (∑ u : (∀ v : ↥(moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B), α v.1),
      let freeVars : Finset V := moduleUpdateSet D X P S 𝒟 B ∪ moduleTildeSet D X P S 𝒟 B
      let θ' : ∀ v, α v := fun v ↦ if h : v ∈ freeVars then u ⟨v, h⟩ else θMain v
      let tilde' : ∀ (_ : P.parts) (v : V), α v := fun B₀ v ↦
        if h : B₀ = B ∧ v ∈ freeVars then u ⟨v, h.2⟩ else tilde B₀ v
      moduleCondDensity D (fun _ ↦ MeasureTheory.Measure.count) K X P S 𝒟 B xData θ' tilde') =
      1 := by
  rw [← integral_pi_count]
  exact integral_moduleCondDensity_eq_one D (fun _ ↦ MeasureTheory.Measure.count) K X P S 𝒟 B hU
    xData θMain tilde (by rw [integral_pi_count]; exact hden)

/-- Active tilde variable pairs `(B, θ)` with `θ ∈ moduleTildeSet B`. -/
noncomputable def allTildePairs (D : Digraph V) (X : Finset V) (P : Finpartition X)
    (S : Fin (Fintype.card P.parts) ≃ P.parts) (𝒟 : DecisionSet D X P) :
    Finset (P.parts × V) :=
  (Finset.univ : Finset P.parts).biUnion fun B ↦
    (moduleTildeSet D X P S 𝒟 B).map ⟨fun θ ↦ (B, θ), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Membership characterization for `allTildePairs`. -/
@[simp] theorem mem_allTildePairs_iff {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {S : Fin (Fintype.card P.parts) ≃ P.parts} {𝒟 : DecisionSet D X P}
    {p : P.parts × V} :
    p ∈ allTildePairs D X P S 𝒟 ↔ p.2 ∈ moduleTildeSet D X P S 𝒟 p.1 := by
  dsimp only [allTildePairs]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨B, -, hB⟩
    rw [Finset.mem_map] at hB
    obtain ⟨θ, hθ, heq⟩ := hB
    have hEq := Prod.ext_iff.mp heq
    rw [← hEq.1, ← hEq.2]
    exact hθ
  · intro hp
    exact ⟨p.1, Finset.mem_univ _, Finset.mem_map.mpr ⟨p.2, hp, Prod.eta p⟩⟩

/-- When `P` is the 1-module indiscrete partition (`Finpartition.indiscrete hX`), there are no
shared parameters (`sharedParams = ∅`) and no tilde copies (`allTildePairs = ∅`). -/
theorem allTildePairs_indiscrete (D : Digraph V) {X : Finset V} (hX : X ≠ ∅)
    (S : Fin (Fintype.card (Finpartition.indiscrete hX).parts) ≃
      (Finpartition.indiscrete hX).parts)
    (𝒟 : DecisionSet D X (Finpartition.indiscrete hX)) :
    allTildePairs D X (Finpartition.indiscrete hX) S 𝒟 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨B, θ⟩ hmem
  dsimp only [allTildePairs] at hmem
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨B', -, hB'⟩ := hmem
  rw [Finset.mem_map] at hB'
  obtain ⟨θ', hθ', heq⟩ := hB'
  have hθT : θ ∈ moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B := by
    have : B' = B ∧ θ' = θ := Prod.mk.inj heq
    rw [← this.1, ← this.2]; exact hθ'
  rcases mem_moduleTildeSet_iff.mp hθT with ⟨hθM, _, hne, _⟩
  let _ : NeZero (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card :=
    moduleSetOfParam_neZero_of_mem hθM
  have hcard : (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card = 1 := by
    have hcard_le : (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card ≤ 1 := by
      have h1 : (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card ≤
          Fintype.card (Finpartition.indiscrete hX).parts := Finset.card_le_univ _
      have h2 : Fintype.card (Finpartition.indiscrete hX).parts = 1 := by
        rw [Fintype.card_coe, Finpartition.indiscrete_parts hX, Finset.card_singleton]
      exact h1.trans_eq h2
    have hpos := Finset.card_pos.mpr ⟨B, mem_moduleSetOfParam_iff.mpr hθM⟩
    omega
  have hsubFin : ∀ a b : Fin (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card, a = b :=
    fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)
  exact hne (hsubFin _ _)

end ProbabilisticSemantics

section BayesianComparison

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Step 5 isolated-parameter conditional factor
`p(\Theta_S | pa(\Theta_S)) = ∏ θ ∈ \Theta_S, K θ (pa(θ)) θ` (`main.tex:223-226`). -/
noncomputable def isolatedParamDensity {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (xData θMain : ∀ v, α v) : ℝ :=
  let cfg : ∀ v, α v := fun v ↦ if v ∈ X then xData v else θMain v
  ∏ θ ∈ isolatedParams D X P, K θ (fun w ↦ cfg w.1) (cfg θ)

/-- Definitional unfolding of `isolatedParamDensity`. -/
lemma isolatedParamDensity_def {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (xData θMain : ∀ v, α v) :
    isolatedParamDensity D K X P xData θMain =
      let cfg : ∀ v, α v := fun v ↦ if v ∈ X then xData v else θMain v
      ∏ θ ∈ isolatedParams D X P, K θ (fun w ↦ cfg w.1) (cfg θ) := by rfl

/-- **Ancestral isolated-parameter conditional identity** (Step 5, `main.tex:224-226`): since no arc
leaves `\Theta_S` into `V \ \Theta_S`, the complement `(isolatedParams D X P : Set V)ᶜ` is
ancestral in `D`, so `p(Θ_S | Θ \ Θ_S, X) = p(Θ_S | pa(Θ_S))` holds unconditionally in the
Bayesian network joint distribution whenever the conditioning marginal is nonzero. -/
theorem isAncestral_compl_isolatedParams (D : Digraph V) (X : Finset V) (P : Finpartition X) :
    D.IsAncestral (isolatedParams D X P : Set V)ᶜ := by
  rw [Digraph.isAncestral_iff]
  intro u v huv hv hu
  exact hv (mem_isolatedParams_of_adj hu huv)

/-- Exact product factorization of `bayesianJointDist D K z` into the conditioning marginal on
`V \ \Theta_S` and the isolated-parameter CPT product `∏ θ ∈ \Theta_S, K θ (pa(θ)) θ`
(`main.tex:224-226`). -/
theorem bayesianJointDist_eq_marginal_mul_isolated {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : ProbabilityTheory.IsCondProbTableFamily D K) (X : Finset V) (P : Finpartition X)
    (z : ∀ v, α v) :
    ProbabilityTheory.bayesianJointDist D K z =
      ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
          (isolatedParams D X P : Set V)ᶜ z *
        ∏ θ ∈ isolatedParams D X P, K θ (fun w ↦ z w.1) (z θ) := by
  classical
  have hanc := isAncestral_compl_isolatedParams D X P
  have hmarg := ProbabilityTheory.cylinderMarginal_bayesianJointDist_finset_of_isAncestral
    (U := (isolatedParams D X P)ᶜ) hD hK (by simpa using hanc) z
  have hsplit : ProbabilityTheory.bayesianJointDist D K z =
      (∏ v ∈ (isolatedParams D X P)ᶜ, K v (fun w ↦ z w.1) (z v)) *
        ∏ θ ∈ isolatedParams D X P, K θ (fun w ↦ z w.1) (z θ) := by
    rw [ProbabilityTheory.bayesianJointDist_apply,
      ← Finset.prod_compl_mul_prod (isolatedParams D X P)]
  rw [hsplit]
  congr 1
  simpa using hmarg.symm

/-- Corollary of `bayesianJointDist_eq_marginal_mul_isolated`: Step 5 equality
`p(\Theta_S | pa(\Theta_S)) = p(\Theta_S | \Theta \ \Theta_S, X)` (`main.tex:225`). -/
theorem isolatedConditionalDensity_eq_prod {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : ProbabilityTheory.IsCondProbTableFamily D K) (X : Finset V) (P : Finpartition X)
    (z : ∀ v, α v)
    (hmarg : ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
      (isolatedParams D X P : Set V)ᶜ z ≠ 0) :
    ProbabilityTheory.bayesianJointDist D K z /
        ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
          (isolatedParams D X P : Set V)ᶜ z =
      ∏ θ ∈ isolatedParams D X P, K θ (fun w ↦ z w.1) (z θ) := by
  rw [bayesianJointDist_eq_marginal_mul_isolated hD hK X P z, mul_comm,
    mul_div_cancel_right₀ _ hmarg]

/-- Step 6 tilde-cut posterior density (`main.tex:227-230`): multiplies the Step 5 term by
the integral over all active tilde configurations (with respect to the product reference measure
`Measure.pi (fun p ↦ μ p.1.2)`), weighted by the marginal prior density `tildePrior`, of the
product of Step 4 conditional factors across all modules `B : P.parts`. -/
noncomputable def tildeCutPosteriorDensity {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (tildePrior : ∀ v : V, α v → ℝ)
    (xData θMain : ∀ v, α v) : ℝ :=
  isolatedParamDensity D K X P xData θMain *
    ∫ t : (∀ p : allTildePairs D X P S 𝒟, α p.1.2),
      let tilde : ∀ (_ : P.parts) (v : V), α v := fun B v ↦
        if h : (B, v) ∈ allTildePairs D X P S 𝒟 then t ⟨(B, v), h⟩ else θMain v
      (∏ B : P.parts, moduleCondDensity D μ K X P S 𝒟 B xData θMain tilde) *
        ∏ p : allTildePairs D X P S 𝒟, tildePrior p.1.2 (t p)
      ∂(MeasureTheory.Measure.pi fun p : allTildePairs D X P S 𝒟 ↦ μ p.1.2)

/-- Definitional unfolding of `tildeCutPosteriorDensity`. -/
lemma tildeCutPosteriorDensity_def {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (tildePrior : ∀ v : V, α v → ℝ)
    (xData θMain : ∀ v, α v) :
    tildeCutPosteriorDensity D μ K X P S 𝒟 tildePrior xData θMain =
      isolatedParamDensity D K X P xData θMain *
        ∫ t : (∀ p : allTildePairs D X P S 𝒟, α p.1.2),
          let tilde : ∀ (_ : P.parts) (v : V), α v := fun B v ↦
            if h : (B, v) ∈ allTildePairs D X P S 𝒟 then t ⟨(B, v), h⟩ else θMain v
          (∏ B : P.parts, moduleCondDensity D μ K X P S 𝒟 B xData θMain tilde) *
            ∏ p : allTildePairs D X P S 𝒟, tildePrior p.1.2 (t p)
          ∂(MeasureTheory.Measure.pi fun p : allTildePairs D X P S 𝒟 ↦ μ p.1.2) := by rfl

/-- Counting-measure specialization of `tildeCutPosteriorDensity` on finite state spaces. -/
theorem tildeCutPosteriorDensity_count_eq {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (𝒟 : DecisionSet D X P) (tildePrior : ∀ v : V, α v → ℝ)
    (xData θMain : ∀ v, α v) :
    tildeCutPosteriorDensity D (fun _ ↦ MeasureTheory.Measure.count) K X P S 𝒟 tildePrior
        xData θMain =
      isolatedParamDensity D K X P xData θMain *
        ∑ t : (∀ p : allTildePairs D X P S 𝒟, α p.1.2),
          let tilde : ∀ (_ : P.parts) (v : V), α v := fun B v ↦
            if h : (B, v) ∈ allTildePairs D X P S 𝒟 then t ⟨(B, v), h⟩ else θMain v
          (∏ B : P.parts,
            moduleCondDensity D (fun _ ↦ MeasureTheory.Measure.count) K X P S 𝒟 B xData θMain
              tilde) *
            ∏ p : allTildePairs D X P S 𝒟, tildePrior p.1.2 (t p) := by
  rw [tildeCutPosteriorDensity_def]
  congr 1
  exact integral_pi_count (ι := allTildePairs D X P S 𝒟)
    (β := fun p : allTildePairs D X P S 𝒟 ↦ α p.1.2) _

/-- When there are no isolated parameters (`\Theta_S = ∅`), `isolatedParamDensity` equals `1`. -/
@[simp] theorem isolatedParamDensity_eq_one_of_eq_empty {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (P : Finpartition X) (xData θMain : ∀ v, α v)
    (h : isolatedParams D X P = ∅) :
    isolatedParamDensity D K X P xData θMain = 1 := by
  simp [isolatedParamDensity, h]

/-- Bayesian network joint density `∏ v : V, K v (pa(v)) v` over general state spaces `α v`
(coinciding with `ProbabilityTheory.bayesianJointDist` in the finite discrete case). -/
noncomputable def bayesianJointDensity {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (z : ∀ v, α v) : ℝ :=
  ∏ v : V, K v (fun w ↦ z w.1) (z v)

omit [DecidableEq V] in
/-- Definitional unfolding of `bayesianJointDensity`. -/
lemma bayesianJointDensity_def {α : V → Type*} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (z : ∀ v, α v) :
    bayesianJointDensity D K z = ∏ v : V, K v (fun w ↦ z w.1) (z v) := by rfl

/-- Marginal data density `p(X) = ∫_{Θ} p(X, Θ) dμ(Θ)` obtained by integrating
`bayesianJointDensity` over the parameter coordinates `paramNodes X = Xᶜ` against the product
reference measure `Measure.pi (fun v : paramNodes X ↦ μ v.1)`. -/
noncomputable def bayesianDataMarginalDensity {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (xData : ∀ v, α v) : ℝ :=
  ∫ u : (∀ v : paramNodes X, α v.1),
    bayesianJointDensity D K
      (fun v ↦ if h : v ∈ paramNodes X then u ⟨v, h⟩ else xData v)
    ∂(MeasureTheory.Measure.pi fun v : paramNodes X ↦ μ v.1)

/-- Definitional unfolding of `bayesianDataMarginalDensity`. -/
lemma bayesianDataMarginalDensity_def {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (D : Digraph V) (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (xData : ∀ v, α v) :
    bayesianDataMarginalDensity D μ K X xData =
      ∫ u : (∀ v : paramNodes X, α v.1),
        bayesianJointDensity D K
          (fun v ↦ if h : v ∈ paramNodes X then u ⟨v, h⟩ else xData v)
        ∂(MeasureTheory.Measure.pi fun v : paramNodes X ↦ μ v.1) := by rfl

/-- **Null-state check** (`main.tex:427-429`): on the 1-module indiscrete partition with no
isolated parameters (`isolatedParams = ∅`), `moduleActiveVars D X X = Finset.univ`. -/
theorem moduleActiveVars_indiscrete_eq_univ {D : Digraph V} {X : Finset V} (hX : X ≠ ∅)
    (hisol : isolatedParams D X (Finpartition.indiscrete hX) = ∅) :
    moduleActiveVars D X X = Finset.univ := by
  ext v
  simp only [mem_moduleActiveVars_iff, Finset.mem_univ, iff_true]
  by_cases hvX : v ∈ X
  · exact ⟨subset_moduleVertices D X X hvX, Or.inr hvX⟩
  · have hnot : v ∉ isolatedParams D X (Finpartition.indiscrete hX) := by rw [hisol]; simp
    rw [mem_isolatedParams_iff, not_and] at hnot
    have hpos : 0 < (moduleSetOfParam D X (Finpartition.indiscrete hX) v).card :=
      Nat.pos_of_ne_zero (hnot hvX)
    obtain ⟨B, hB⟩ := Finset.card_pos.mp hpos
    have hmem : B.1 ∈ ({X} : Finset (Finset V)) :=
      (Finpartition.indiscrete_parts hX) ▸ B.2
    have hBX : B.1 = X := Finset.mem_singleton.mp hmem
    have hvB : v ∈ moduleVertices D X B.1 := mem_moduleSetOfParam_iff.mp hB
    rw [hBX] at hvB
    exact ⟨hvB, Or.inl hvX⟩

private lemma cylinderMarginal_eq_sum_subtype {α : V → Type*} [∀ v, Fintype (α v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (X : Finset V) (xData θMain : ∀ v, α v) :
    (∑ u : (∀ v : paramNodes X, α v.1),
      ProbabilityTheory.bayesianJointDist D K
        (fun v ↦ if h : v ∈ paramNodes X then u ⟨v, h⟩ else xData v)) =
      ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K) (X : Set V)
        (fun v ↦ if v ∈ X then xData v else θMain v) := by
  classical
  rw [ProbabilityTheory.cylinderMarginal_eq_sum]
  let e : (∀ v : paramNodes X, α v.1) ≃
      {y : ∀ v, α v // ∀ v ∈ (X : Set V), y v = xData v} :=
    { toFun := fun u ↦ ⟨fun v ↦ if hv : v ∈ paramNodes X then u ⟨v, hv⟩ else xData v,
        fun v hvX ↦ by
          have hv : v ∉ paramNodes X := by rw [mem_paramNodes_iff, not_not]; exact hvX
          simp [hv]⟩
      invFun := fun y v ↦ y.1 v.1
      left_inv := fun u ↦ funext fun ⟨v, hv⟩ ↦ by simp [hv]
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun v ↦ by
        by_cases hv : v ∈ paramNodes X
        · simp [hv]
        · rw [mem_paramNodes_iff, not_not] at hv
          simp [mem_paramNodes_iff, hv, hy v hv]) }
  have hsum_filter : (∑ y : ∀ v, α v, if ∀ v ∈ (X : Set V),
        y v = (if v ∈ X then xData v else θMain v) then
        ProbabilityTheory.bayesianJointDist D K y else 0) =
      ∑ y : {y : ∀ v, α v // ∀ v ∈ (X : Set V), y v = xData v},
        ProbabilityTheory.bayesianJointDist D K y.1 := by
    have hcongr : (∑ y : ∀ v, α v, if ∀ v ∈ (X : Set V),
          y v = (if v ∈ X then xData v else θMain v) then
          ProbabilityTheory.bayesianJointDist D K y else 0) =
        ∑ y : ∀ v, α v, if ∀ v ∈ (X : Set V), y v = xData v then
          ProbabilityTheory.bayesianJointDist D K y else 0 :=
      Finset.sum_congr rfl fun y _ ↦ by
        have hiff : (∀ v ∈ (X : Set V), y v = if v ∈ X then xData v else θMain v) ↔
            ∀ v ∈ (X : Set V), y v = xData v :=
          forall₂_congr fun v hv ↦ by simp [Finset.mem_coe.mp hv]
        simp only [hiff]
    rw [hcongr, ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun y : ∀ v, α v ↦
        ∀ v ∈ (X : Set V), y v = xData v) (by simp) _
  rw [hsum_filter]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma integral_pi_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, MeasureTheory.Measure (β i)) (f : (∀ i, β i) → ℝ) (t₀ : ∀ i, β i) :
    (∫ t : ∀ i, β i, f t ∂(MeasureTheory.Measure.pi ν)) = f t₀ := by
  have hcongr : f = fun _ ↦ f t₀ := funext fun t ↦ by rw [show t = t₀ from funext isEmptyElim]
  rw [hcongr, MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]

private lemma integral_pi_finset_congr {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (ν : ∀ i, MeasureTheory.Measure (β i))
    {s₁ s₂ : Finset ι} (hs : s₁ = s₂)
    (f₁ : (∀ v : s₁, β v.1) → ℝ) (f₂ : (∀ v : s₂, β v.1) → ℝ)
    (hf : ∀ u : ∀ v : s₂, β v.1, f₁ (fun v ↦ u ⟨v.1, hs ▸ v.2⟩) = f₂ u) :
    (∫ u : ∀ v : s₁, β v.1, f₁ u ∂(MeasureTheory.Measure.pi fun v : s₁ ↦ ν v.1)) =
      ∫ u : ∀ v : s₂, β v.1, f₂ u ∂(MeasureTheory.Measure.pi fun v : s₂ ↦ ν v.1) := by
  subst hs; congr 1; exact funext hf

/-- **Null-state Bayesian recovery** (`main.tex:427`): over arbitrary measurable coordinate spaces
`α v` and reference measures `μ v`, on the 1-module indiscrete partition with `isolatedParams = ∅`,
`tildeCutPosteriorDensity` recovers the exact normalized Bayesian posterior density
`bayesianJointDensity D K z / bayesianDataMarginalDensity D μ K X xData`. -/
theorem tildeCutPosterior_indiscrete_eq_bayesian {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    {X : Finset V} (hX : X ≠ ∅)
    (hisol : isolatedParams D X (Finpartition.indiscrete hX) = ∅)
    (S : Fin (Fintype.card (Finpartition.indiscrete hX).parts) ≃
      (Finpartition.indiscrete hX).parts)
    (𝒟 : DecisionSet D X (Finpartition.indiscrete hX))
    (tildePrior : ∀ v : V, α v → ℝ) (xData θMain : ∀ v, α v)
    (hmarg : bayesianDataMarginalDensity D μ K X xData ≠ 0) :
    let z : ∀ v, α v := fun v ↦ if v ∈ X then xData v else θMain v
    tildeCutPosteriorDensity D μ K X (Finpartition.indiscrete hX) S 𝒟 tildePrior xData θMain =
      bayesianJointDensity D K z / bayesianDataMarginalDensity D μ K X xData := by
  classical
  dsimp only [tildeCutPosteriorDensity]
  rw [isolatedParamDensity_eq_one_of_eq_empty _ _ _ _ _ _ hisol, one_mul]
  have hall := allTildePairs_indiscrete D hX S 𝒟
  have hnot : ∀ p, p ∉ allTildePairs D X (Finpartition.indiscrete hX) S 𝒟 := fun p hp ↦
    Finset.notMem_empty _ (hall ▸ hp)
  have : IsEmpty ↑(allTildePairs D X (Finpartition.indiscrete hX) S 𝒟) :=
    ⟨fun p ↦ False.elim (hnot p.1 p.2)⟩
  let t₀ : ∀ p : allTildePairs D X (Finpartition.indiscrete hX) S 𝒟, α p.1.2 := isEmptyElim
  rw [integral_pi_isEmpty (ι := allTildePairs D X (Finpartition.indiscrete hX) S 𝒟)
    (fun p ↦ μ p.1.2) _ t₀]
  have hprod_empty : (∏ p : allTildePairs D X (Finpartition.indiscrete hX) S 𝒟,
      tildePrior p.1.2 (t₀ p)) = 1 := Finset.prod_eq_one fun p _ ↦ False.elim (hnot p.1 p.2)
  rw [hprod_empty, mul_one]
  let B₀ : (Finpartition.indiscrete hX).parts :=
    ⟨X, by rw [Finpartition.indiscrete_parts hX]; exact Finset.mem_singleton_self X⟩
  have hB_uniq : ∀ B : (Finpartition.indiscrete hX).parts, B = B₀ := fun B ↦ Subtype.ext
    (Finset.mem_singleton.mp ((Finpartition.indiscrete_parts hX) ▸ B.2))
  rw [Fintype.prod_eq_single B₀ (fun B hB ↦ absurd (hB_uniq B) hB)]
  dsimp only [moduleCondDensity]
  have hact : moduleActiveVars D X B₀.1 = Finset.univ :=
    moduleActiveVars_indiscrete_eq_univ hX hisol
  have hT_empty : moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ hnot (B₀, θ) (mem_allTildePairs_iff.mpr hθ)
  have hC_empty : moduleCondParams D X (Finpartition.indiscrete hX) S 𝒟 B₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro θ hθ
    rcases mem_moduleCondParams_iff.mp hθ with ⟨hθM, hθX, hyC⟩
    let _ : NeZero (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card :=
      moduleSetOfParam_neZero_of_mem hθM
    have hcard : (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card = 1 := by
      have h1 : (moduleSetOfParam D X (Finpartition.indiscrete hX) θ).card ≤
          Fintype.card (Finpartition.indiscrete hX).parts := Finset.card_le_univ _
      have h2 : Fintype.card (Finpartition.indiscrete hX).parts = 1 := by
        rw [Fintype.card_coe, Finpartition.indiscrete_parts hX, Finset.card_singleton]
      have hpos := Finset.card_pos.mpr ⟨B₀, mem_moduleSetOfParam_iff.mpr hθM⟩
      omega
    have hrank0 : paramModuleRank D X (Finpartition.indiscrete hX) S θ
        (mem_moduleSetOfParam_iff.mpr hθM) = 0 :=
      Fin.ext (by
        have := (paramModuleRank D X (Finpartition.indiscrete hX) S θ
          (mem_moduleSetOfParam_iff.mpr hθM)).isLt
        omega)
    rw [hrank0] at hyC
    exact (𝒟 θ hθX).ne_zero_of_mem_condVerts hyC rfl
  have hU_eq : moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ = paramNodes X := by
    have hunion := moduleUpdate_union_tilde_union_cond_eq D X (Finpartition.indiscrete hX) S 𝒟 B₀
    rw [hT_empty, Finset.union_empty, moduleCondSet_eq_union, hC_empty, Finset.union_empty, hact]
      at hunion
    ext θ; simp only [mem_paramNodes_iff]
    refine ⟨fun h ↦ (mem_moduleUpdateSet_iff.mp h).2.1, fun hθX ↦ ?_⟩
    have hmem : θ ∈ moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪ B₀.1 :=
      hunion ▸ Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_right (fun hB ↦ hθX hB)
  have hcfg_eq : ∀ θ_alt t_alt, moduleConfig D X (Finpartition.indiscrete hX) S 𝒟 B₀
      xData θ_alt t_alt = fun v ↦ if v ∈ X then xData v else θ_alt v := by
    intro θ_alt t_alt; funext v; dsimp only [moduleConfig]
    by_cases hvX : v ∈ X <;> simp [hvX, hU_eq, mem_paramNodes_iff]
  by_cases hpar_ne : (paramNodes X).Nonempty
  · have hU_ne : (moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀).Nonempty :=
      hU_eq ▸ hpar_ne
    simp only [hU_ne, ↓reduceIte]
    have hfree_eq : moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪
        moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ = paramNodes X := by
      rw [hT_empty, Finset.union_empty, hU_eq]
    have hnum_eq : moduleJointWeight D K X (Finpartition.indiscrete hX) S 𝒟 B₀ xData θMain
        (fun B v ↦ if h : (B, v) ∈ allTildePairs D X (Finpartition.indiscrete hX) S 𝒟 then
          t₀ ⟨(B, v), h⟩ else θMain v) =
        bayesianJointDensity D K (fun v ↦ if v ∈ X then xData v else θMain v) := by
      dsimp only [moduleJointWeight, bayesianJointDensity]; rw [hact, hcfg_eq]
    have hden_eq : (∫ u : (∀ v : ↑(moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪
        moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀), α v.1),
        moduleJointWeight D K X (Finpartition.indiscrete hX) S 𝒟 B₀ xData
          (fun v ↦ if h : v ∈ moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪
            moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ then u ⟨v, h⟩ else θMain v)
          (fun B' v ↦ if h : B' = B₀ ∧ v ∈ moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟
            B₀ ∪ moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ then u ⟨v, h.2⟩
            else if h2 : (B', v) ∈ allTildePairs D X (Finpartition.indiscrete hX) S 𝒟 then
              t₀ ⟨(B', v), h2⟩ else θMain v)
        ∂(MeasureTheory.Measure.pi fun v :
          ↑(moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪
            moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀) ↦ μ v.1)) =
        bayesianDataMarginalDensity D μ K X xData := by
      dsimp only [bayesianDataMarginalDensity]
      refine integral_pi_finset_congr μ hfree_eq _ _ fun u ↦ ?_
      dsimp only [moduleJointWeight, bayesianJointDensity]
      rw [hact, hcfg_eq]
      have hpt : ∀ z : V, (if z ∈ X then xData z else
            if h : z ∈ moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪
                moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ then
              u ⟨z, hfree_eq ▸ h⟩ else θMain z) =
          if h : z ∈ paramNodes X then u ⟨z, h⟩ else xData z := by
        intro z
        by_cases hzX : z ∈ X
        · simp [hzX, mem_paramNodes_iff]
        · have hzP : z ∈ paramNodes X := mem_paramNodes_iff.mpr hzX
          have hzF : z ∈ moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ ∪
              moduleTildeSet D X (Finpartition.indiscrete hX) S 𝒟 B₀ := hfree_eq ▸ hzP
          simp only [hzX, ↓reduceIte, dite_eq_left hzF, dite_eq_left hzP]
      exact Finset.prod_congr rfl fun v _ ↦ by simp_rw [hpt]
    change (if _ = 0 then 0 else _ / _) = _
    rw [hnum_eq, hden_eq, ite_eq_right hmarg]
  · rw [Finset.not_nonempty_iff_eq_empty] at hpar_ne
    have hU_empty : ¬ (moduleUpdateSet D X (Finpartition.indiscrete hX) S 𝒟 B₀).Nonempty := by
      rw [hU_eq, hpar_ne]; simp
    simp only [hU_empty, ↓reduceIte]
    have hallX : ∀ v : V, v ∈ X := fun v ↦ by
      by_contra hnot; exact Finset.notMem_empty _ (hpar_ne ▸ mem_paramNodes_iff.mpr hnot)
    have : IsEmpty ↑(paramNodes X) :=
      ⟨fun ⟨v, hv⟩ ↦ by rw [hpar_ne] at hv; exact Finset.notMem_empty _ hv⟩
    have hmarg_eq : bayesianDataMarginalDensity D μ K X xData =
        bayesianJointDensity D K (fun v ↦ if v ∈ X then xData v else θMain v) := by
      dsimp only [bayesianDataMarginalDensity]
      rw [integral_pi_isEmpty (ι := paramNodes X) (fun v ↦ μ v.1) _ isEmptyElim]
      congr 1; funext v
      have hvX := hallX v
      simp [hvX, show v ∉ paramNodes X by rw [mem_paramNodes_iff, not_not]; exact hvX]
    rw [hmarg_eq] at hmarg ⊢
    exact (div_self hmarg).symm

/-- Discrete counting-measure specialization of `tildeCutPosterior_indiscrete_eq_bayesian`,
recovering `ProbabilityTheory.bayesianJointDist D K z / ProbabilityTheory.cylinderMarginal ...`. -/
theorem tildeCutPosterior_indiscrete_eq_bayesian_discrete {α : V → Type*} [∀ v, Fintype (α v)]
    [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    {X : Finset V} (hX : X ≠ ∅) (hisol : isolatedParams D X (Finpartition.indiscrete hX) = ∅)
    (S : Fin (Fintype.card (Finpartition.indiscrete hX).parts) ≃
      (Finpartition.indiscrete hX).parts)
    (𝒟 : DecisionSet D X (Finpartition.indiscrete hX))
    (tildePrior : ∀ v : V, α v → ℝ) (xData θMain : ∀ v, α v)
    (hmarg : ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
      (X : Set V) (fun v ↦ if v ∈ X then xData v else θMain v) ≠ 0) :
    let z : ∀ v, α v := fun v ↦ if v ∈ X then xData v else θMain v
    tildeCutPosteriorDensity D (fun _ ↦ MeasureTheory.Measure.count) K X
        (Finpartition.indiscrete hX) S 𝒟 tildePrior xData θMain =
      ProbabilityTheory.bayesianJointDist D K z /
        ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K)
          (X : Set V) z := by
  have hmarg' : bayesianDataMarginalDensity D (fun _ ↦ MeasureTheory.Measure.count) K X xData =
      ProbabilityTheory.cylinderMarginal (ProbabilityTheory.bayesianJointDist D K) (X : Set V)
        (fun v ↦ if v ∈ X then xData v else θMain v) := by
    dsimp only [bayesianDataMarginalDensity]
    rw [integral_pi_count (ι := paramNodes X) (β := fun v : paramNodes X ↦ α v.1)]
    exact cylinderMarginal_eq_sum_subtype D K X xData θMain
  have hres := tildeCutPosterior_indiscrete_eq_bayesian (fun _ ↦ MeasureTheory.Measure.count)
    hX hisol S 𝒟 tildePrior xData θMain (hmarg'.symm ▸ hmarg)
  simpa [hmarg', bayesianJointDensity, ProbabilityTheory.bayesianJointDist] using hres

end BayesianComparison

section OrderInvarianceAndUniqueness

/-- **Non-ancestor module disjointness** (`main.tex:408`): if `A` and `B` are distinct blocks
of `P` with no directed edge between them in `G_M`, then their modules `moduleVertices D X A.1`
and `moduleVertices D X B.1` are disjoint. -/
theorem disjoint_moduleVertices_of_not_adj {V : Type*} [DecidableEq V]
    {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M) {A B : P.parts}
    (hne : A ≠ B) (hnAB : ¬ G_M.Adj A B) (hnBA : ¬ G_M.Adj B A) :
    Disjoint (moduleVertices D X A.1) (moduleVertices D X B.1) := by
  by_contra hnot
  have hadjH : (undirectedModuleGraph D X P).Adj A B :=
    (undirectedModuleGraph_adj D X P).mpr ⟨hne, hnot⟩
  rcases ((isDirectedModuleGraph_iff D X P).mp hGM).1.adj_or_adj_of_adj hadjH with h1 | h2
  · exact hnAB h1
  · exact hnBA h2

variable {V : Type*} [Finite V] [DecidableEq V]

private lemma condSource_val_eq_of_eq {m : ℕ} [NeZero m] (d : ParamDecision m)
    {i₁ i₂ : Fin m} (h : i₁ = i₂) (hi₁ : i₁ ∈ d.condVerts) (hi₂ : i₂ ∈ d.condVerts) :
    (d.condSource hi₁).1.1 = (d.condSource hi₂).1.1 := by
  subst h; rfl

/-- **Topological-order invariance of Algorithm 2**: for any directed module graph `G_M`, any two
topological orderings `S` and `S'` of `G_M`, and any decision set `𝒟`, Algorithm 2 outputs the exact
same module update sets, tilde sets, conditioned sets, cond-source links, and update terms. -/
theorem moduleUpdateTerm_eq_of_isTopologicalOrdering {D : Digraph V} {X : Finset V}
    {P : Finpartition X} {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S S' : Fin (Fintype.card P.parts) ≃ P.parts}
    (hS : G_M.IsTopologicalOrdering S) (hS' : G_M.IsTopologicalOrdering S')
    (𝒟 : DecisionSet D X P) (B : P.parts) :
    moduleUpdateTerm D X P S 𝒟 B = moduleUpdateTerm D X P S' 𝒟 B := by
  have hfun := paramModuleAt_eq_of_isTopologicalOrdering hGM hS hS'
  have hrank : ∀ {θ : V} (hθM : θ ∈ moduleVertices D X B.1),
      paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) =
        paramModuleRank D X P S' θ (mem_moduleSetOfParam_iff.mpr hθM) := by
    intro θ hθM
    have h1 := paramModuleAt_paramModuleRank (D := D) (X := X) (P := P) (S := S) (θ := θ)
      (mem_moduleSetOfParam_iff.mpr hθM)
    have h2 := paramModuleAt_paramModuleRank (D := D) (X := X) (P := P) (S := S') (θ := θ)
      (mem_moduleSetOfParam_iff.mpr hθM)
    rw [hfun θ] at h1
    exact paramModuleAt_injective D X P S' θ (h1.trans h2.symm)
  have hU : moduleUpdateSet D X P S 𝒟 B = moduleUpdateSet D X P S' 𝒟 B := by
    ext θ; simp only [mem_moduleUpdateSet_iff]
    exact ⟨fun ⟨hθM, hθX, h⟩ ↦ ⟨hθM, hθX, (hrank hθM).symm.trans h⟩,
      fun ⟨hθM, hθX, h⟩ ↦ ⟨hθM, hθX, (hrank hθM).trans h⟩⟩
  have hT : moduleTildeSet D X P S 𝒟 B = moduleTildeSet D X P S' 𝒟 B := by
    ext θ; simp only [mem_moduleTildeSet_iff]
    exact ⟨fun ⟨hθM, hθX, h1, h2⟩ ↦ ⟨hθM, hθX, hrank hθM ▸ h1, hrank hθM ▸ h2⟩,
      fun ⟨hθM, hθX, h1, h2⟩ ↦ ⟨hθM, hθX, (hrank hθM).symm ▸ h1, (hrank hθM).symm ▸ h2⟩⟩
  have hCP : moduleCondParams D X P S 𝒟 B = moduleCondParams D X P S' 𝒟 B := by
    ext θ; simp only [mem_moduleCondParams_iff]
    exact ⟨fun ⟨hθM, hθX, h⟩ ↦ ⟨hθM, hθX, by rwa [← hrank hθM]⟩,
      fun ⟨hθM, hθX, h⟩ ↦ ⟨hθM, hθX, by rwa [hrank hθM]⟩⟩
  have hC : moduleCondSet D X P S 𝒟 B = moduleCondSet D X P S' 𝒟 B := by
    rw [moduleCondSet_eq_union, moduleCondSet_eq_union, hCP]
  dsimp only [moduleUpdateTerm]
  rw [hU]
  split_ifs with hne
  · congr 1
    refine ActiveUpdateTerm.ext rfl hT hC (funext fun θ ↦ ?_)
    by_cases hθ : θ ∈ moduleCondParams D X P S 𝒟 B
    · have hθ' : θ ∈ moduleCondParams D X P S' 𝒟 B := hCP ▸ hθ
      simp only [dite_eq_left hθ, dite_eq_left hθ', Option.some.injEq]
      dsimp only [condSourceModule]
      have hspec := mem_moduleCondParams_iff.mp hθ
      have hspec' := mem_moduleCondParams_iff.mp hθ'
      let _ : NeZero (moduleSetOfParam D X P θ).card := moduleSetOfParam_neZero_of_mem hspec.1
      rw [hfun θ]
      exact congrArg (paramModuleAt D X P S' θ)
        (condSource_val_eq_of_eq (𝒟 θ hspec.2.1) (hrank hspec.1) hspec.2.2 hspec'.2.2)
    · have hθ' : θ ∉ moduleCondParams D X P S' 𝒟 B := hCP ▸ hθ
      simp only [dite_eq_right hθ, dite_eq_right hθ']
  · rfl

/-- **Proposition 3 (`main.tex:237-239`)**: for any directed module
graph `G_M` and any topological ordering `S` of `G_M`, the map `𝒟 ↦ cutPosteriorFactors D X P S 𝒟`
is surjective onto the full space `CutPosteriorSpace D X P G_M` of cut-posteriors across all
topological orderings. -/
theorem cutPosteriorFactors_surjective {D : Digraph V} {X : Finset V} {P : Finpartition X}
    {G_M : Digraph P.parts} (hGM : IsDirectedModuleGraph D X P G_M)
    {S : Fin (Fintype.card P.parts) ≃ P.parts} (hS : G_M.IsTopologicalOrdering S)
    {p : P.parts → Option (ActiveUpdateTerm V P.parts)}
    (hp : p ∈ CutPosteriorSpace D X P G_M) :
    ∃ 𝒟 : DecisionSet D X P, cutPosteriorFactors D X P S 𝒟 = p := by
  rcases hp with ⟨S', 𝒟', hS', rfl⟩
  refine ⟨𝒟', funext fun B ↦ ?_⟩
  exact moduleUpdateTerm_eq_of_isTopologicalOrdering hGM hS hS' 𝒟' B

/-- **Proposition 4 (`main.tex:245-247`)**: assume every module
`B : P.parts` contains at least one unique-module parameter (`M_i ∩ \doubleunderline{\Theta} ≠ ∅`).
Then for any directed module graph `G_M` and topological ordering `S`, `𝒟 ↦ cutPosteriorFactors S 𝒟`
is injective (distinct decision sets produce distinct module update terms). -/
theorem cutPosteriorFactors_injective {D : Digraph V} {X : Finset V} {P : Finpartition X}
    (S : Fin (Fintype.card P.parts) ≃ P.parts)
    (huniq : let _ := Fintype.ofFinite V
      ∀ B : P.parts, ∃ θ ∈ uniqueParams D X P, θ ∈ moduleVertices D X B.1) :
    Function.Injective (cutPosteriorFactors D X P S) := by
  let _ : Fintype V := Fintype.ofFinite V
  intro 𝒟₁ 𝒟₂ heq
  have hnonempty : ∀ 𝒟 B, (moduleUpdateSet D X P S 𝒟 B).Nonempty := by
    intro 𝒟 B
    obtain ⟨θ, hθu, hθM⟩ := huniq B
    exact ⟨θ, mem_moduleUpdateSet_of_mem_uniqueParams hθu hθM⟩
  have hterm : ∀ B : P.parts,
      moduleUpdateSet D X P S 𝒟₁ B = moduleUpdateSet D X P S 𝒟₂ B ∧
      moduleTildeSet D X P S 𝒟₁ B = moduleTildeSet D X P S 𝒟₂ B ∧
      moduleCondParams D X P S 𝒟₁ B = moduleCondParams D X P S 𝒟₂ B ∧
      (∀ θ, (if h : θ ∈ moduleCondParams D X P S 𝒟₁ B then
          some (condSourceModule D X P S 𝒟₁ B h) else none) =
        (if h : θ ∈ moduleCondParams D X P S 𝒟₂ B then
          some (condSourceModule D X P S 𝒟₂ B h) else none)) := by
    intro B
    have hB := congrFun heq B
    dsimp only [cutPosteriorFactors, moduleUpdateTerm] at hB
    simp only [hnonempty 𝒟₁ B, hnonempty 𝒟₂ B, ↓reduceIte, Option.some.injEq] at hB
    have hU := congrArg ActiveUpdateTerm.updateParams hB
    have hT := congrArg ActiveUpdateTerm.tildeParams hB
    have hC := congrArg ActiveUpdateTerm.condVars hB
    have hS := congrArg ActiveUpdateTerm.condSource hB
    have hCP : moduleCondParams D X P S 𝒟₁ B = moduleCondParams D X P S 𝒟₂ B := by
      have h1 := congrArg (· ∩ paramNodes X) hC
      simpa only [moduleCondSet_inter_paramNodes] using h1
    exact ⟨hU, hT, hCP, fun θ ↦ congrFun hS θ⟩
  funext θ hθX hne
  have hupd : (𝒟₁ θ hθX).updateVerts = (𝒟₂ θ hθX).updateVerts := by
    ext k
    let B := paramModuleAt D X P S θ k
    have hθM : θ ∈ moduleVertices D X B.1 :=
      mem_moduleSetOfParam_iff.mp (paramModuleAt_mem D X P S θ k)
    have hrank : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) = k := by simp [B]
    have hiff : ∀ 𝒟 : DecisionSet D X P,
        k ∈ (𝒟 θ hθX).updateVerts ↔
          θ ∈ moduleUpdateSet D X P S 𝒟 B ∨ θ ∈ moduleTildeSet D X P S 𝒟 B := by
      intro 𝒟; simp only [mem_moduleUpdateSet_iff, mem_moduleTildeSet_iff]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · by_cases heqk : k = (𝒟 θ hθX).keepIdx
        · exact Or.inl ⟨hθM, hθX, hrank.trans heqk⟩
        · exact Or.inr ⟨hθM, hθX, by rw [hrank]; exact heqk, by rw [hrank]; exact hk⟩
      · rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩)
        · exact (hrank.symm.trans h) ▸ (𝒟 θ hθX).keepIdx_mem
        · rwa [hrank] at h
    rw [hiff 𝒟₁, (hterm B).1, (hterm B).2.1, ← hiff 𝒟₂]
  have hcond_eq : (𝒟₁ θ hθX).condVerts = (𝒟₂ θ hθX).condVerts := by
    rw [ParamDecision.condVerts_eq_compl, ParamDecision.condVerts_eq_compl, hupd]
  have hsrc_eq : ∀ {a : Fin (moduleSetOfParam D X P θ).card}
      (ha₁ : a ∈ (𝒟₁ θ hθX).condVerts) (ha₂ : a ∈ (𝒟₂ θ hθX).condVerts),
      ((𝒟₁ θ hθX).condSource ha₁).1.1 = ((𝒟₂ θ hθX).condSource ha₂).1.1 := by
    intro a ha₁ ha₂
    let B := paramModuleAt D X P S θ a
    have hθM : θ ∈ moduleVertices D X B.1 :=
      mem_moduleSetOfParam_iff.mp (paramModuleAt_mem D X P S θ a)
    have hrank : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) = a := by simp [B]
    have hθC₁ : θ ∈ moduleCondParams D X P S 𝒟₁ B :=
      mem_moduleCondParams_iff.mpr ⟨hθM, hθX, hrank.symm ▸ ha₁⟩
    have hθC₂ : θ ∈ moduleCondParams D X P S 𝒟₂ B := (hterm B).2.2.1 ▸ hθC₁
    have hcs := (hterm B).2.2.2 θ
    rw [dite_eq_left hθC₁, dite_eq_left hθC₂, Option.some.injEq] at hcs
    have hinj := paramModuleAt_injective D X P S θ hcs
    exact (condSource_val_eq_of_eq (𝒟₁ θ hθX) hrank
      (mem_moduleCondParams_iff.mp hθC₁).2.2 ha₁).symm.trans
      (hinj.trans (condSource_val_eq_of_eq (𝒟₂ θ hθX) hrank
        (mem_moduleCondParams_iff.mp hθC₂).2.2 ha₂))
  apply ParamDecision.ext
  · ext i j
    have hdir : ∀ (𝒟ₐ 𝒟_b : DecisionSet D X P),
        (𝒟ₐ θ hθX).condVerts = (𝒟_b θ hθX).condVerts →
        (∀ {a} (ha₁ : a ∈ (𝒟ₐ θ hθX).condVerts) (ha₂ : a ∈ (𝒟_b θ hθX).condVerts),
          ((𝒟ₐ θ hθX).condSource ha₁).1.1 = ((𝒟_b θ hθX).condSource ha₂).1.1) →
        (𝒟ₐ θ hθX).graph.Adj i j → (𝒟_b θ hθX).graph.Adj i j := by
      intro 𝒟ₐ 𝒟_b hce hs hadj
      rcases (𝒟ₐ θ hθX).isBipartiteWith.mem_of_adj hadj with ⟨hiT, hjC⟩ | ⟨hiC, hjT⟩
      · have hjC' : j ∈ (𝒟_b θ hθX).condVerts := hce ▸ hjC
        rw [(𝒟ₐ θ hθX).eq_condSource_of_adj hjC hadj.symm, hs hjC hjC']
        exact ((𝒟_b θ hθX).adj_condSource hjC').symm
      · have hiC' : i ∈ (𝒟_b θ hθX).condVerts := hce ▸ hiC
        rw [(𝒟ₐ θ hθX).eq_condSource_of_adj hiC hadj, hs hiC hiC']
        exact (𝒟_b θ hθX).adj_condSource hiC'
    exact ⟨hdir 𝒟₁ 𝒟₂ hcond_eq hsrc_eq,
      hdir 𝒟₂ 𝒟₁ hcond_eq.symm fun ha₂ ha₁ ↦ (hsrc_eq ha₁ ha₂).symm⟩
  · exact hupd
  · let B := paramModuleAt D X P S θ (𝒟₁ θ hθX).keepIdx
    have hθM : θ ∈ moduleVertices D X B.1 :=
      mem_moduleSetOfParam_iff.mp (paramModuleAt_mem D X P S θ _)
    have hrank : paramModuleRank D X P S θ (mem_moduleSetOfParam_iff.mpr hθM) =
        (𝒟₁ θ hθX).keepIdx := by simp [B]
    have hmem₂ : θ ∈ moduleUpdateSet D X P S 𝒟₂ B :=
      (hterm B).1 ▸ mem_moduleUpdateSet_iff.mpr ⟨hθM, hθX, hrank⟩
    rcases mem_moduleUpdateSet_iff.mp hmem₂ with ⟨_, _, h2⟩
    exact hrank.symm.trans h2

end OrderInvarianceAndUniqueness

end Papers.arxiv_2311_05248
