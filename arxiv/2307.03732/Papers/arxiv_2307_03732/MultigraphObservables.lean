module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2307_03732.SimpleGraphBounds
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Multigraph Observables, Single-Edge Insertion, Quotient Monotonicity, and Looped Trees

This module develops deterministic multigraph observables via underlying simplifications and
multigraph valencies, proves their extremal inequalities, subgraph and vertex-quotient (`G.map r`)
monotonicity laws, root-depth diameter bounds, looped-tree evaluations, and the single-edge
insertion constructor `addLink` under standard Lean axioms:

1. **Multigraph observables**: `multigraphCliqueNum`, `multigraphTriangleNum`,
   `multigraphCherryNum`, `multigraphGlobalClustering`, `simpleEdgeCount`, `multigraphMaxDegree`,
   and `multigraphDiam`, together with extremal bounds and subgraph monotonicities.
2. **Vertex-quotient (`G.map r`) & root-depth bounds**: `degree_map_eq_sum_filter`,
   `degree_le_degree_map`, `multigraphMaxDegree_le_map`, `connected_map`,
   `multigraphDiam_map_le`, `connected_and_multigraphDiam_le_two_mul_sSup`, and
   `looped_tree_observables`.
3. **Single-edge insertion (`addLink`)**: `addLink G e u v` adjoining a fresh edge `e ∉ E(G)` with
   endpoints `u, v`, its subgraph bound `le_addLink`, quotient naturality `map_addLink`, and exact
   valency update `degree_addLink`.

## Main declarations

- `Papers.«arxiv-2307.03732».multigraphCliqueNum`,
  `Papers.«arxiv-2307.03732».multigraphTriangleNum`,
  `Papers.«arxiv-2307.03732».multigraphCherryNum`,
  `Papers.«arxiv-2307.03732».multigraphGlobalClustering`,
  `Papers.«arxiv-2307.03732».simpleEdgeCount`,
  `Papers.«arxiv-2307.03732».multigraphMaxDegree`,
  `Papers.«arxiv-2307.03732».multigraphDiam`
- `Papers.«arxiv-2307.03732».degree_map_eq_sum_filter`,
  `Papers.«arxiv-2307.03732».multigraphMaxDegree_le_map`,
  `Papers.«arxiv-2307.03732».connected_map`,
  `Papers.«arxiv-2307.03732».multigraphDiam_map_le`,
  `Papers.«arxiv-2307.03732».connected_and_multigraphDiam_le_two_mul_sSup`,
  `Papers.«arxiv-2307.03732».looped_tree_observables`
- `Papers.«arxiv-2307.03732».addLink`, `Papers.«arxiv-2307.03732».le_addLink`,
  `Papers.«arxiv-2307.03732».map_addLink`, `Papers.«arxiv-2307.03732».degree_addLink`

## Source correspondence

Corresponds to deterministic multigraph observables, quotient monotonicity, and single-edge
insertion steps in `arXiv:2307.03732v1`:
- `intro.tex` & `proof_thm_2_3.tex` (`\label{def:gcc}`): `multigraphCliqueNum`,
  `multigraphTriangleNum`, `multigraphCherryNum`, `multigraphGlobalClustering`,
  `choose_three_multigraphCliqueNum_le_multigraphTriangleNum`, `addLink`, `degree_addLink`.
- `triangles.tex` (`\label{ss:triangles}`, `\label{ss:cherries}`): `simpleEdgeCount`,
  `multigraphCherryNum_le_simpleEdgeCount_sq`,
  `multigraphTriangleNum_le_simpleEdgeCount_rpow_three_halves`.
- `applications.tex` (`\label{def:graphobs}`, `\label{p:diammaxdegProp}`): `multigraphMaxDegree`,
  `multigraphDiam`, `multigraphCliqueNum_mono`, `multigraphTriangleNum_mono`,
  `multigraphCherryNum_mono`, `simpleEdgeCount_mono`, `degree_map_eq_sum_filter`,
  `degree_le_degree_map`, `multigraphMaxDegree_le_map`, `connected_map`,
  `multigraphDiam_map_le`, `connected_and_multigraphDiam_le_two_mul_sSup`,
  `simpleEdgeCount_and_isTree_of_connected_ncard_eq_of_isLoopAt`, `looped_tree_observables`,
  `le_addLink`, `map_addLink`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_03732

open Graph
open scoped Graph Sym2

/-! ### Multigraph Observables via Underlying Simple Graphs and Valency -/

section MultigraphObservables
variable {α α' β : Type*}

private lemma simpleGraph_card_edgeFinset_eq_fintypeEdgeSet {V : Type*} (H : SimpleGraph V)
    [Fintype V] [DecidableRel H.Adj] [Fintype H.edgeSet] :
    H.edgeFinset.card = (@SimpleGraph.edgeFinset V H H.fintypeEdgeSet).card :=
  congrArg (fun inst : Fintype H.edgeSet ↦ (@SimpleGraph.edgeFinset V H inst).card)
    (Subsingleton.elim _ _)

/-- The clique number $\omega(G)$ of a multigraph `G`, defined as `G.toSimpleGraph.cliqueNum`. -/
noncomputable def multigraphCliqueNum (G : Graph α β) : ℕ := G.toSimpleGraph.cliqueNum

/-- Definitional unfolding of `multigraphCliqueNum`. -/
theorem multigraphCliqueNum_def (G : Graph α β) :
    multigraphCliqueNum G = G.toSimpleGraph.cliqueNum := (rfl)

/-- The empty multigraph `⊥` has clique number `0`. -/
@[simp] theorem multigraphCliqueNum_bot : multigraphCliqueNum (⊥ : Graph α β) = 0 := by
  have : IsEmpty V((⊥ : Graph α β)) := by simp
  rw [multigraphCliqueNum_def]; exact SimpleGraph.cliqueNum_of_isEmpty _

/-- The number of triangles $\Delta(G) = \Delta(\widehat{G})$ in the simplification of `G`
(`0` if `V(G)` is infinite). -/
noncomputable def multigraphTriangleNum (G : Graph α β) : ℕ := by
  classical exact if hV : V(G).Finite then let _ := hV.fintype; triangleNum G.toSimpleGraph else 0

/-- Definitional unfolding of `multigraphTriangleNum`. -/
theorem multigraphTriangleNum_def (G : Graph α β) : multigraphTriangleNum G =
    by classical exact if hV : V(G).Finite then
        let _ := hV.fintype; triangleNum G.toSimpleGraph else 0 := (rfl)

/-- Under `[Fintype V(G)]`, `multigraphTriangleNum G` agrees with `triangleNum G.toSimpleGraph`. -/
theorem multigraphTriangleNum_eq_triangleNum (G : Graph α β) [Fintype V(G)] :
    multigraphTriangleNum G = triangleNum G.toSimpleGraph := by
  have hV : V(G).Finite := Set.toFinite V(G)
  rw [multigraphTriangleNum_def]; simp only [hV, ↓reduceDIte]
  exact congrArg (fun i : Fintype V(G) ↦ @triangleNum V(G) G.toSimpleGraph i)
    (Subsingleton.elim _ _)

/-- The empty multigraph `⊥` has zero triangles. -/
@[simp] theorem multigraphTriangleNum_bot : multigraphTriangleNum (⊥ : Graph α β) = 0 := by
  classical
  have : Fintype V((⊥ : Graph α β)) := inferInstanceAs (Fintype (∅ : Set α))
  rw [multigraphTriangleNum_eq_triangleNum, triangleNum_eq_card_cliqueFinset,
    Finset.card_eq_zero, SimpleGraph.cliqueFinset_eq_empty_iff]
  have hcard0 : Fintype.card V((⊥ : Graph α β)) = 0 := by rw [Set.fintypeCard_eq_ncard]; simp
  exact SimpleGraph.cliqueFree_of_card_lt (by rw [hcard0]; decide)

/-- The number of cherries $\Lambda(G) = \Lambda(\widehat{G})$ in the simplification of `G`
(`0` if `V(G)` is infinite). -/
noncomputable def multigraphCherryNum (G : Graph α β) : ℕ := by
  classical exact if hV : V(G).Finite then let _ := hV.fintype; cherryNum G.toSimpleGraph else 0

/-- Definitional unfolding of `multigraphCherryNum`. -/
theorem multigraphCherryNum_def (G : Graph α β) : multigraphCherryNum G =
    by classical exact if hV : V(G).Finite then
        let _ := hV.fintype; cherryNum G.toSimpleGraph else 0 := (rfl)

/-- Under `[Fintype V(G)]`, `multigraphCherryNum G` agrees with `cherryNum G.toSimpleGraph`. -/
theorem multigraphCherryNum_eq_cherryNum (G : Graph α β) [Fintype V(G)] :
    multigraphCherryNum G = cherryNum G.toSimpleGraph := by
  have hV : V(G).Finite := Set.toFinite V(G)
  rw [multigraphCherryNum_def]; simp only [hV, ↓reduceDIte]
  exact congrArg (fun i : Fintype V(G) ↦ @cherryNum V(G) G.toSimpleGraph i)
    (Subsingleton.elim _ _)

/-- The empty multigraph `⊥` has zero cherries. -/
@[simp] theorem multigraphCherryNum_bot : multigraphCherryNum (⊥ : Graph α β) = 0 := by
  classical
  have : Fintype V((⊥ : Graph α β)) := inferInstanceAs (Fintype (∅ : Set α))
  have : IsEmpty V((⊥ : Graph α β)) := by simp
  rw [multigraphCherryNum_eq_cherryNum, cherryNum_eq_sum_choose_two]; simp

/-- The global clustering coefficient $c^{\mathrm{glob}}(G) = 3 \Delta(G) / \Lambda(G)$ of `G`
via `G.toSimpleGraph` (`0` if `V(G)` is infinite or $\Lambda(G) = 0$). -/
noncomputable def multigraphGlobalClustering (G : Graph α β) : ℝ := by
  classical exact
    if hV : V(G).Finite then let _ := hV.fintype; G.toSimpleGraph.globalClusteringCoeff else 0

/-- Definitional unfolding of `multigraphGlobalClustering`. -/
theorem multigraphGlobalClustering_def (G : Graph α β) : multigraphGlobalClustering G =
    by classical exact if hV : V(G).Finite then
        let _ := hV.fintype; G.toSimpleGraph.globalClusteringCoeff else 0 := (rfl)

/-- Under `[Fintype V(G)]`, `multigraphGlobalClustering G` equals
`G.toSimpleGraph.globalClusteringCoeff`. -/
theorem multigraphGlobalClustering_eq_globalClusteringCoeff (G : Graph α β) [Fintype V(G)]
    [DecidableRel G.toSimpleGraph.Adj] :
    multigraphGlobalClustering G = G.toSimpleGraph.globalClusteringCoeff := by
  have hV : V(G).Finite := Set.toFinite V(G)
  rw [multigraphGlobalClustering_def]; simp only [hV, ↓reduceDIte]
  exact congrArg₂ (fun (i₁ : Fintype V(G)) (i₂ : DecidableRel G.toSimpleGraph.Adj) ↦
    @SimpleGraph.globalClusteringCoeff V(G) G.toSimpleGraph i₁ i₂)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- For every multigraph `G`, `multigraphGlobalClustering G = 3 * Δ(G) / Λ(G)`. -/
theorem multigraphGlobalClustering_eq_three_mul_div (G : Graph α β) :
    multigraphGlobalClustering G =
      3 * (multigraphTriangleNum G : ℝ) / (multigraphCherryNum G : ℝ) := by
  classical
  by_cases hV : V(G).Finite
  · let _ : Fintype V(G) := hV.fintype
    rw [multigraphGlobalClustering_eq_globalClusteringCoeff G,
      multigraphTriangleNum_eq_triangleNum G, multigraphCherryNum_eq_cherryNum G,
      globalClusteringCoeff_eq_three_mul_triangleNum_div_cherryNum G.toSimpleGraph]
  · simp [multigraphGlobalClustering_def, multigraphTriangleNum_def, multigraphCherryNum_def, hV]

/-- `multigraphGlobalClustering G` is nonnegative. -/
theorem multigraphGlobalClustering_nonneg (G : Graph α β) : 0 ≤ multigraphGlobalClustering G := by
  rw [multigraphGlobalClustering_eq_three_mul_div G]; positivity

/-- `multigraphGlobalClustering G` is at most `1`. -/
theorem multigraphGlobalClustering_le_one (G : Graph α β) : multigraphGlobalClustering G ≤ 1 := by
  classical
  by_cases hV : V(G).Finite
  · let _ : Fintype V(G) := hV.fintype
    rw [multigraphGlobalClustering_eq_globalClusteringCoeff G]
    exact G.toSimpleGraph.globalClusteringCoeff_le_one
  · simp [multigraphGlobalClustering_def, hV]

/-- The empty multigraph `⊥` has global clustering coefficient `0`. -/
@[simp] theorem multigraphGlobalClustering_bot :
    multigraphGlobalClustering (⊥ : Graph α β) = 0 := by
  rw [multigraphGlobalClustering_eq_three_mul_div, multigraphTriangleNum_bot]; simp

/-- The number of edges $|E(\widehat{G})|$ in the simplification `G.toSimpleGraph` of `G`. -/
noncomputable def simpleEdgeCount (G : Graph α β) : ℕ := G.toSimpleGraph.edgeSet.ncard

/-- Definitional unfolding of `simpleEdgeCount`. -/
theorem simpleEdgeCount_def (G : Graph α β) :
    simpleEdgeCount G = G.toSimpleGraph.edgeSet.ncard := (rfl)

/-- Under `[Fintype V(G)]`, `simpleEdgeCount G` equals `G.toSimpleGraph.edgeFinset.card`. -/
theorem simpleEdgeCount_eq_card_edgeFinset (G : Graph α β) [Fintype V(G)]
    [DecidableRel G.toSimpleGraph.Adj] : simpleEdgeCount G = G.toSimpleGraph.edgeFinset.card := by
  classical
  rw [simpleEdgeCount_def, simpleGraph_card_edgeFinset_eq_fintypeEdgeSet G.toSimpleGraph,
    ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- Ambient `Sym2 α` characterization of `simpleEdgeCount G` as non-diagonal adjacent pairs. -/
theorem simpleEdgeCount_eq_ncard_sym2 (G : Graph α β) :
    simpleEdgeCount G = {e : Sym2 α | ¬ e.IsDiag ∧ ∃ u v, e = s(u, v) ∧ G.Adj u v}.ncard := by
  rw [simpleEdgeCount_def,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine congrArg Set.ncard (Set.ext fun e ↦ ⟨?_, ?_⟩)
  · rintro ⟨p, hp, rfl⟩; refine Sym2.ind (fun x y hxy ↦ ?_) p hp
    rw [G.toSimpleGraph.mem_edgeSet, toSimpleGraph_adj] at hxy
    exact ⟨Sym2.mk_isDiag_iff.not.mpr fun h ↦ hxy.1 (Subtype.ext h), x.1, y.1, rfl, hxy.2⟩
  · rintro ⟨hnd, u, v, rfl, huv⟩
    refine ⟨s(⟨u, huv.left_mem⟩, ⟨v, huv.right_mem⟩), ?_, rfl⟩
    rw [G.toSimpleGraph.mem_edgeSet, toSimpleGraph_adj]
    exact ⟨fun h ↦ Sym2.mk_isDiag_iff.not.mp hnd (congrArg Subtype.val h), huv⟩

/-- The empty multigraph `⊥` has zero simple edges. -/
@[simp] theorem simpleEdgeCount_bot : simpleEdgeCount (⊥ : Graph α β) = 0 := by
  rw [simpleEdgeCount_eq_ncard_sym2]
  have hemp : {e : Sym2 α | ¬ e.IsDiag ∧ ∃ u v, e = s(u, v) ∧ (⊥ : Graph α β).Adj u v} = ∅ := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro _ _ _ _ ⟨_, hl⟩; exact (by simpa using hl.edge_mem : False)
  rw [hemp, Set.ncard_empty]

/-- The maximum multigraph valency $D_{\max}(G) = \sup_{x \in V(G)} \deg_G(x)$ of `G`. -/
noncomputable def multigraphMaxDegree (G : Graph α β) : ℕ := sSup (G.degree '' V(G))

/-- Definitional unfolding of `multigraphMaxDegree`. -/
theorem multigraphMaxDegree_def (G : Graph α β) :
    multigraphMaxDegree G = sSup (G.degree '' V(G)) := (rfl)

/-- The empty multigraph `⊥` has maximum degree `0`. -/
@[simp] theorem multigraphMaxDegree_bot : multigraphMaxDegree (⊥ : Graph α β) = 0 := by
  simp [multigraphMaxDegree_def]

/-- Every vertex of a finite-vertex multigraph has degree at most `multigraphMaxDegree G`. -/
theorem degree_le_multigraphMaxDegree {G : Graph α β} (hV : V(G).Finite) {x : α} (hx : x ∈ V(G)) :
    G.degree x ≤ multigraphMaxDegree G := by
  rw [multigraphMaxDegree_def]; exact le_csSup (hV.image G.degree).bddAbove ⟨x, hx, rfl⟩

/-- Order characterization of `multigraphMaxDegree G` on a finite nonempty multigraph. -/
theorem multigraphMaxDegree_le_iff {G : Graph α β} (hV : V(G).Finite) (hne : V(G).Nonempty)
    {k : ℕ} : multigraphMaxDegree G ≤ k ↔ ∀ x ∈ V(G), G.degree x ≤ k := by
  rw [multigraphMaxDegree_def, csSup_le_iff (hV.image G.degree).bddAbove (hne.image G.degree)]; simp

/-- On a finite nonempty multigraph, some vertex achieves `multigraphMaxDegree G`. -/
theorem exists_degree_eq_multigraphMaxDegree {G : Graph α β} (hV : V(G).Finite)
    (hne : V(G).Nonempty) : ∃ x ∈ V(G), G.degree x = multigraphMaxDegree G := by
  simpa [multigraphMaxDegree_def] using
    Nat.sSup_mem (hne.image G.degree) (hV.image G.degree).bddAbove

/-- The diameter $\mathrm{diam}(G)$ of `G`, defined as `G.toSimpleGraph.diam`. -/
noncomputable def multigraphDiam (G : Graph α β) : ℕ := G.toSimpleGraph.diam

/-- Definitional unfolding of `multigraphDiam`. -/
theorem multigraphDiam_def (G : Graph α β) : multigraphDiam G = G.toSimpleGraph.diam := (rfl)

/-- The empty multigraph `⊥` has diameter `0`. -/
@[simp] theorem multigraphDiam_bot : multigraphDiam (⊥ : Graph α β) = 0 := by
  have : Subsingleton V((⊥ : Graph α β)) := by simp
  rw [multigraphDiam_def, SimpleGraph.diam_eq_zero]; exact Or.inr inferInstance

/-! ### Multigraph Extremal Inequalities and Subgraph Monotonicity -/

/-- **Rivin's inequality for multigraphs (`ℕ` form)**: `2 * Δ(G)^2 ≤ |E(widehat G)|^3`. -/
theorem two_mul_multigraphTriangleNum_sq_le_simpleEdgeCount_cube {G : Graph α β}
    (hV : V(G).Finite) : 2 * multigraphTriangleNum G ^ 2 ≤ simpleEdgeCount G ^ 3 := by
  classical
  let _ : Fintype V(G) := hV.fintype
  simpa [multigraphTriangleNum_eq_triangleNum G, simpleEdgeCount_eq_card_edgeFinset G] using
    two_mul_triangleNum_sq_le_card_edgeFinset_cube G.toSimpleGraph

/-- **Rivin's inequality for multigraphs (`ℝ` form)**: `Δ(G) ≤ |E(widehat G)| ^ (3 / 2)`. -/
theorem multigraphTriangleNum_le_simpleEdgeCount_rpow_three_halves {G : Graph α β}
    (hV : V(G).Finite) :
    (multigraphTriangleNum G : ℝ) ≤ (simpleEdgeCount G : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  let _ : Fintype V(G) := hV.fintype
  simpa [multigraphTriangleNum_eq_triangleNum G, simpleEdgeCount_eq_card_edgeFinset G] using
    triangleNum_le_card_edgeFinset_rpow_three_halves G.toSimpleGraph

/-- For `V(G).Finite`, `multigraphCherryNum G ≤ (simpleEdgeCount G).choose 2`. -/
theorem multigraphCherryNum_le_choose_two_simpleEdgeCount {G : Graph α β} (hV : V(G).Finite) :
    multigraphCherryNum G ≤ (simpleEdgeCount G).choose 2 := by
  classical
  let _ : Fintype V(G) := hV.fintype
  simpa [multigraphCherryNum_eq_cherryNum G, simpleEdgeCount_eq_card_edgeFinset G] using
    cherryNum_le_choose_two_card_edgeFinset G.toSimpleGraph

/-- For `V(G).Finite`, `multigraphCherryNum G ≤ simpleEdgeCount G ^ 2`. -/
theorem multigraphCherryNum_le_simpleEdgeCount_sq {G : Graph α β} (hV : V(G).Finite) :
    multigraphCherryNum G ≤ simpleEdgeCount G ^ 2 := by
  classical
  let _ : Fintype V(G) := hV.fintype
  simpa [multigraphCherryNum_eq_cherryNum G, simpleEdgeCount_eq_card_edgeFinset G] using
    cherryNum_le_card_edgeFinset_sq G.toSimpleGraph

/-- For `V(G).Finite`, `(multigraphCliqueNum G).choose 3 ≤ multigraphTriangleNum G`. -/
theorem choose_three_multigraphCliqueNum_le_multigraphTriangleNum {G : Graph α β}
    (hV : V(G).Finite) : (multigraphCliqueNum G).choose 3 ≤ multigraphTriangleNum G := by
  let _ : Fintype V(G) := hV.fintype
  simpa [multigraphCliqueNum_def G, multigraphTriangleNum_eq_triangleNum G] using
    choose_three_cliqueNum_le_triangleNum G.toSimpleGraph

/-- Degree-to-cherry lower bound `(G.toSimpleGraph.degree v).choose 2 ≤ multigraphCherryNum G`. -/
theorem choose_two_toSimpleGraph_degree_le_multigraphCherryNum {G : Graph α β} (hV : V(G).Finite)
    (v : V(G)) [Fintype (G.toSimpleGraph.neighborSet v)] :
    (G.toSimpleGraph.degree v).choose 2 ≤ multigraphCherryNum G := by
  classical
  let _ : Fintype V(G) := hV.fintype
  rw [multigraphCherryNum_eq_cherryNum G]
  have hdeg (i : Fintype (G.toSimpleGraph.neighborSet v)) :
      @SimpleGraph.degree _ G.toSimpleGraph v i = (G.toSimpleGraph.neighborSet v).ncard :=
    (G.toSimpleGraph.card_neighborSet_eq_degree v).symm.trans (Set.fintypeCard_eq_ncard _)
  have h := choose_two_degree_le_cherryNum G.toSimpleGraph v
  rw [hdeg _] at h; rw [hdeg _]; exact h

private lemma toSimpleGraphHomOfLE_injective {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) :
    Function.Injective (toSimpleGraphHomOfLE hle) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)

/-- Subgraph monotonicity of `multigraphCliqueNum` when `V(G₂)` is finite. -/
theorem multigraphCliqueNum_mono {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) (hV₂ : V(G₂).Finite) :
    multigraphCliqueNum G₁ ≤ multigraphCliqueNum G₂ := by
  let _ := hV₂.to_subtype; rw [multigraphCliqueNum_def G₁, multigraphCliqueNum_def G₂]
  exact cliqueNum_le_of_injective (toSimpleGraphHomOfLE hle) (toSimpleGraphHomOfLE_injective hle)

/-- Subgraph monotonicity of `multigraphTriangleNum` when `V(G₂)` is finite. -/
theorem multigraphTriangleNum_mono {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) (hV₂ : V(G₂).Finite) :
    multigraphTriangleNum G₁ ≤ multigraphTriangleNum G₂ := by
  let _ : Fintype V(G₁) := (hV₂.subset hle.vertexSet_mono).fintype; let _ := hV₂.fintype
  rw [multigraphTriangleNum_eq_triangleNum G₁, multigraphTriangleNum_eq_triangleNum G₂]
  exact triangleNum_le_of_injective (toSimpleGraphHomOfLE hle) (toSimpleGraphHomOfLE_injective hle)

/-- Subgraph monotonicity of `multigraphCherryNum` when `V(G₂)` is finite. -/
theorem multigraphCherryNum_mono {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) (hV₂ : V(G₂).Finite) :
    multigraphCherryNum G₁ ≤ multigraphCherryNum G₂ := by
  let _ : Fintype V(G₁) := (hV₂.subset hle.vertexSet_mono).fintype; let _ := hV₂.fintype
  rw [multigraphCherryNum_eq_cherryNum G₁, multigraphCherryNum_eq_cherryNum G₂]
  exact cherryNum_le_of_injective (toSimpleGraphHomOfLE hle) (toSimpleGraphHomOfLE_injective hle)

/-- Subgraph monotonicity of `simpleEdgeCount` when `V(G₂)` is finite. -/
theorem simpleEdgeCount_mono {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) (hV₂ : V(G₂).Finite) :
    simpleEdgeCount G₁ ≤ simpleEdgeCount G₂ := by
  rw [simpleEdgeCount_eq_ncard_sym2 G₁, simpleEdgeCount_eq_ncard_sym2 G₂]
  have hfin : {e : Sym2 α | ¬ e.IsDiag ∧ ∃ u v, e = s(u, v) ∧ G₂.Adj u v}.Finite :=
    ((hV₂.prod hV₂).image fun p : α × α ↦ s(p.1, p.2)).subset fun _ ⟨_, u, v, he, huv⟩ ↦
      he ▸ ⟨(u, v), ⟨huv.left_mem, huv.right_mem⟩, rfl⟩
  exact Set.ncard_le_ncard (fun _ ⟨hnd, u, v, he, huv⟩ ↦ ⟨hnd, u, v, he, huv.mono hle⟩) hfin

/-! ### Vertex-Quotient (`G.map r`) Degree, Connectivity, and Diameter Monotonicity -/

/-- Under a vertex map `r : α → α'` on a finite multigraph `G`, the degree of `y` in `G.map r`
equals the sum of `G.degree x` over the fiber `{x ∈ V(G) | r x = y}`. -/
theorem degree_map_eq_sum_filter [DecidableEq α'] {G : Graph α β} (r : α → α') (hV : V(G).Finite)
    (hE : E(G).Finite) (y : α') :
    (G.map r).degree y = ∑ x ∈ hV.toFinset.filter (fun x ↦ r x = y), G.degree x := by
  let _ : Finite E(G) := hE.to_subtype
  let Sfin : Finset α := hV.toFinset.filter (fun x ↦ r x = y)
  have hSsub : (Sfin : Set α) ⊆ V(G) := fun _ hx ↦ hV.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have hmemS : ∀ {x : α}, x ∈ (Sfin : Set α) ↔ x ∈ V(G) ∧ r x = y := fun {x} ↦ by simp [Sfin]
  have hfin_inc : ((G.map r).incidenceSet y).Finite :=
    (by simpa using hE : E(G.map r).Finite).subset ((G.map r).incidenceSet_subset_edgeSet y)
  have hloop_eq : E(G.induce (Sfin : Set α)) = (G.map r).loopSet y := Set.ext fun e ↦ by
    simp only [edgeSet_induce, Set.mem_ofPred_eq, mem_loopSet, map_isLoopAt, hmemS]
    exact ⟨fun ⟨u, v, huv, ⟨_, hru⟩, ⟨_, hrv⟩⟩ ↦ ⟨u, v, huv, hru, hrv⟩,
      fun ⟨u, v, huv, hru, hrv⟩ ↦ ⟨u, v, huv, ⟨huv.left_mem, hru⟩, ⟨huv.right_mem, hrv⟩⟩⟩
  have hcut_eq : G.edgeCut (Sfin : Set α) = (G.map r).incidenceSet y \ (G.map r).loopSet y := by
    ext e; simp only [mem_edgeCut_iff, Set.mem_sdiff, mem_incidenceSet, map_inc, mem_loopSet,
      map_isLoopAt, hmemS]
    refine ⟨?_, fun ⟨⟨u, ⟨v, huv⟩, hyu⟩, hnloop⟩ ↦
      ⟨u, v, huv, ⟨huv.left_mem, hyu.symm⟩, fun ⟨_, hrv⟩ ↦ hnloop ⟨u, v, huv, hyu.symm, hrv⟩⟩⟩
    rintro ⟨u, v, huv, ⟨-, hru⟩, hnv⟩
    refine ⟨⟨u, huv.inc_left, hru.symm⟩, fun ⟨u', v', huv', hru', hrv'⟩ ↦ ?_⟩
    rcases huv.eq_and_eq_or_eq_and_eq huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hnv ⟨huv.right_mem, hrv'⟩, hnv ⟨huv.right_mem, hru'⟩]
  have hpart := Set.ncard_sdiff_add_ncard_of_subset ((G.map r).loopSet_subset_incidenceSet y)
    hfin_inc
  rw [G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hSsub, hloop_eq, hcut_eq,
    (G.map r).degree_eq_ncard_add_ncard hfin_inc]; omega

/-- Identifying vertices along `r : α → α'` does not decrease the degree of `x ∈ V(G)`. -/
theorem degree_le_degree_map {G : Graph α β} (r : α → α') (hV : V(G).Finite) (hE : E(G).Finite)
    {x : α} (hx : x ∈ V(G)) : G.degree x ≤ (G.map r).degree (r x) := by
  classical
  rw [degree_map_eq_sum_filter r hV hE (r x)]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp [hx])

/-- Identifying vertices along `r : α → α'` on a finite nonempty multigraph does not decrease
`multigraphMaxDegree`. -/
theorem multigraphMaxDegree_le_map {G : Graph α β} (r : α → α') (hV : V(G).Finite)
    (hE : E(G).Finite) (hne : V(G).Nonempty) :
    multigraphMaxDegree G ≤ multigraphMaxDegree (G.map r) := by
  rw [multigraphMaxDegree_le_iff hV hne]; intro x hx
  have hVr : V(G.map r).Finite := by simpa using hV.image r
  exact (degree_le_degree_map r hV hE hx).trans
    (degree_le_multigraphMaxDegree hVr (Set.mem_image_of_mem r hx))

/-- Every multigraph walk `q : G.Walk x y` between actual vertices induces a walk in
`G.toSimpleGraph` of length at most `q.length` by dropping self-loops. -/
theorem exists_toSimpleGraph_walk_length_le {G : Graph α β} {x y : α} (q : G.Walk x y)
    (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    ∃ q' : G.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩, q'.length ≤ q.length := by
  induction q with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x w y e hxw p ih =>
    obtain ⟨p', hp'⟩ := ih hxw.right_mem hy
    by_cases hxeqw : x = w
    · subst hxeqw; exact ⟨p', by simp; omega⟩
    · exact ⟨SimpleGraph.Walk.cons ⟨fun h ↦ hxeqw (congrArg Subtype.val h), hxw.adj⟩ p',
        by rw [Graph.Walk.length_cons]; exact Nat.succ_le_succ hp'⟩

/-- Every multigraph walk `q : G.Walk u.1 v.1` bounds `G.toSimpleGraph.edist u v` by `q.length`. -/
theorem toSimpleGraph_edist_le_walk_length {G : Graph α β} {u v : V(G)} (q : G.Walk u.1 v.1) :
    G.toSimpleGraph.edist u v ≤ q.length :=
  let ⟨q', hq'⟩ := exists_toSimpleGraph_walk_length_le q u.2 v.2
  (SimpleGraph.edist_le q').trans (Nat.cast_le.mpr hq')

/-- Extended distance in `G.toSimpleGraph` equals the infimum of walk lengths in `G`. -/
theorem toSimpleGraph_edist_eq_iInf_walk_length (G : Graph α β) (u v : V(G)) :
    G.toSimpleGraph.edist u v = ⨅ q : G.Walk u.1 v.1, (q.length : ℕ∞) :=
  le_antisymm (le_iInf fun q ↦ toSimpleGraph_edist_le_walk_length q)
    (le_iInf fun p ↦
      (iInf_le (fun q : G.Walk u.1 v.1 ↦ (q.length : ℕ∞)) p.liftToGraph).trans_eq (by simp))

/-- Vertex identification `G.map r` does not increase extended diameter. -/
theorem toSimpleGraph_ediam_map_le {G : Graph α β} (r : α → α') :
    (G.map r).toSimpleGraph.ediam ≤ G.toSimpleGraph.ediam := by
  rw [SimpleGraph.ediam_le_iff]; rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
  obtain ⟨x₁, hx₁, rfl⟩ := (by simpa using hy₁ : y₁ ∈ r '' V(G))
  obtain ⟨x₂, hx₂, rfl⟩ := (by simpa using hy₂ : y₂ ∈ r '' V(G))
  refine (le_iInf fun p : G.toSimpleGraph.Walk ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ?_).trans
    SimpleGraph.edist_le_ediam
  let φ := Hom.ofMap G r; let q := φ.mapWalk p.liftToGraph hx₁
  have hq := toSimpleGraph_edist_le_walk_length q
  have hlen : q.length = p.length := by simp [q]
  have hv₁ : φ.vertexFun ⟨x₁, hx₁⟩ = ⟨r x₁, hy₁⟩ := Subtype.ext (by simp [φ])
  have hv₂ : φ.vertexFun ⟨x₂, p.liftToGraph.end_mem_vertexSet hx₁⟩ = ⟨r x₂, hy₂⟩ :=
    Subtype.ext (by simp [φ])
  rw [hlen] at hq; rwa [hv₁, hv₂] at hq

/-- Vertex identification `G.map r` preserves connectedness of `G`. -/
theorem connected_map {G : Graph α β} (hG : G.Connected) (r : α → α') : (G.map r).Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨by simpa using hG.nonempty.image r, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := (by simpa using hy₁ : y₁ ∈ r '' V(G))
  obtain ⟨x₂, hx₂, rfl⟩ := (by simpa using hy₂ : y₂ ∈ r '' V(G))
  simpa using (Hom.ofMap G r).map_reachable (hG.reachable hx₁ hx₂)

/-- On a connected finite-vertex multigraph, `G.map r` does not increase `multigraphDiam`. -/
theorem multigraphDiam_map_le {G : Graph α β} (r : α → α') (hG : G.Connected) (hV : V(G).Finite) :
    multigraphDiam (G.map r) ≤ multigraphDiam G := by
  let _ : Finite V(G) := hV.to_subtype; let _ : Nonempty V(G) := hG.nonempty.to_subtype
  have hne_top : G.toSimpleGraph.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp (connected_iff_toSimpleGraph_connected.mp hG)
  rw [multigraphDiam_def, multigraphDiam_def, SimpleGraph.diam, SimpleGraph.diam]
  exact ENat.toNat_le_toNat (toSimpleGraph_ediam_map_le r) hne_top

/-! ### Root-Depth Diameter Bound and Looped-Tree Observables -/

/-- If every vertex of `G` is reachable by a walk from `x₀ ∈ V(G)`, then `G` is connected. -/
theorem connected_of_exists_walk_from_root {G : Graph α β} {x₀ : α} (hx₀ : x₀ ∈ V(G))
    (hwalk : ∀ x ∈ V(G), Nonempty (G.Walk x₀ x)) : G.Connected := by
  rw [connected_iff_forall_reachable]; refine ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ ?_⟩
  obtain ⟨⟨px⟩, ⟨py⟩⟩ := hwalk x hx, hwalk y hy; exact (px.reverse.append py).reachable hx

/-- Root-depth upper bound `multigraphDiam G ≤ 2 * sSup (d '' V(G))` on a finite multigraph. -/
theorem multigraphDiam_le_two_mul_sSup_of_walk_length_le {G : Graph α β} (hV : V(G).Finite)
    {x₀ : α} (hx₀ : x₀ ∈ V(G)) {d : α → ℕ}
    (hd : ∀ x ∈ V(G), ∃ p : G.Walk x₀ x, p.length ≤ d x) :
    multigraphDiam G ≤ 2 * sSup (d '' V(G)) := by
  let M : ℕ := sSup (d '' V(G)); let u₀ : V(G) := ⟨x₀, hx₀⟩
  have hbdd : BddAbove (d '' V(G)) := (hV.image d).bddAbove
  have hroot : ∀ u : V(G), G.toSimpleGraph.edist u₀ u ≤ (M : ℕ∞) := fun u ↦
    let ⟨pu, hpu⟩ := hd u.1 u.2
    (toSimpleGraph_edist_le_walk_length pu).trans
      (Nat.cast_le.mpr (hpu.trans (le_csSup hbdd ⟨u.1, u.2, rfl⟩)))
  have hediam : G.toSimpleGraph.ediam ≤ ((2 * M : ℕ) : ℕ∞) :=
    SimpleGraph.ediam_le_of_edist_le fun u v ↦ SimpleGraph.edist_triangle.trans <| by
      rw [SimpleGraph.edist_comm, two_mul, Nat.cast_add]; exact add_le_add (hroot u) (hroot v)
  simpa [multigraphDiam_def, SimpleGraph.diam] using
    ENat.toNat_le_toNat hediam (ENat.natCast_ne_top (2 * M))

/-- Combined connectivity and root-depth diameter bound for finite multigraphs. -/
theorem connected_and_multigraphDiam_le_two_mul_sSup {G : Graph α β} (hV : V(G).Finite) {x₀ : α}
    (hx₀ : x₀ ∈ V(G)) {d : α → ℕ} (hd : ∀ x ∈ V(G), ∃ p : G.Walk x₀ x, p.length ≤ d x) :
    G.Connected ∧ multigraphDiam G ≤ 2 * sSup (d '' V(G)) :=
  ⟨connected_of_exists_walk_from_root hx₀ fun x hx ↦ let ⟨p, _⟩ := hd x hx; ⟨p⟩,
    multigraphDiam_le_two_mul_sSup_of_walk_length_le hV hx₀ hd⟩

/-- On a connected finite multigraph with `E(G).ncard = V(G).ncard` carrying at least one
self-loop, `G.toSimpleGraph` is a tree with `V(G).ncard - 1` edges. -/
theorem simpleEdgeCount_and_isTree_of_connected_ncard_eq_of_isLoopAt {G : Graph α β}
    (hG : G.Connected) (hV : V(G).Finite) (hE : E(G).Finite) (hcard : E(G).ncard = V(G).ncard)
    {e₀ : β} {v₀ : α} (hloop : G.IsLoopAt e₀ v₀) :
    simpleEdgeCount G = V(G).ncard - 1 ∧ G.toSimpleGraph.IsTree := by
  classical
  let _ : Finite V(G) := hV.to_subtype
  have hSG_conn : G.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hG
  have hVpos : 1 ≤ V(G).ncard := Nat.succ_le_of_lt ((Set.ncard_pos hV).mpr ⟨v₀, hloop.left_mem⟩)
  let E' : Set β := E(G) \ {e₀}
  have hE'card : E'.ncard = V(G).ncard - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hloop.edge_mem, hcard]
  have hchoose_adj : ∀ p : G.toSimpleGraph.edgeSet, G.toSimpleGraph.Adj p.1.out.1 p.1.out.2 :=
    fun p ↦ G.toSimpleGraph.mem_edgeSet.mp (by rw [Sym2.mk_fst_out_snd_out]; exact p.2)
  let edgeLift : G.toSimpleGraph.edgeSet → β := fun p ↦ Classical.choose (hchoose_adj p).2
  have hedgeLift_spec : ∀ p : G.toSimpleGraph.edgeSet,
      G.IsLink (edgeLift p) (p.1.out.1 : α) (p.1.out.2 : α) :=
    fun p ↦ Classical.choose_spec (hchoose_adj p).2
  have hedgeLift_mem : ∀ p ∈ (Set.univ : Set G.toSimpleGraph.edgeSet), edgeLift p ∈ E' := by
    intro p _; refine ⟨(hedgeLift_spec p).edge_mem, fun heq ↦ ?_⟩
    rcases hloop.eq_and_eq_or_eq_and_eq (heq ▸ hedgeLift_spec p) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [(hchoose_adj p).1 (Subtype.ext (hx.symm.trans hy)),
      (hchoose_adj p).1 (Subtype.ext (hy.symm.trans hx))]
  have hedgeLift_inj : Set.InjOn edgeLift Set.univ := fun p₁ _ p₂ _ heq ↦ Subtype.ext <| by
    rw [← Sym2.mk_fst_out_snd_out p₁.1, ← Sym2.mk_fst_out_snd_out p₂.1, Sym2.eq_iff]
    rcases (hedgeLift_spec p₁).eq_and_eq_or_eq_and_eq (heq ▸ hedgeLift_spec p₂) with
      ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩, Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩]
  have hle_t1 : G.toSimpleGraph.edgeSet.ncard ≤ V(G).ncard - 1 := by
    rw [← Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact (Set.ncard_le_ncard_of_injOn edgeLift hedgeLift_mem hedgeLift_inj hE.sdiff).trans_eq
      hE'card
  have hge_t1 : V(G).ncard ≤ G.toSimpleGraph.edgeSet.ncard + 1 := by
    simpa [Nat.card_coe_set_eq] using hSG_conn.card_vert_le_card_edgeSet_add_one
  refine ⟨by rw [simpleEdgeCount_def]; omega, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact ⟨hSG_conn, by omega⟩

/-- **Looped-tree observables**: for any connected finite multigraph `G` on `t ≥ 3` vertices with
`t` edges and at least one self-loop, `simpleEdgeCount G = t - 1`, `G.toSimpleGraph` is acyclic,
`multigraphCliqueNum G = 2`, `multigraphTriangleNum G = 0`, `1 ≤ multigraphCherryNum G`, and
`multigraphGlobalClustering G = 0`. -/
theorem looped_tree_observables {G : Graph α β} {t : ℕ} (hG : G.Connected) (hV : V(G).Finite)
    (hE : E(G).Finite) (hVt : V(G).ncard = t) (hEt : E(G).ncard = t) (ht : 3 ≤ t)
    (hloop : ∃ e₀ v₀, G.IsLoopAt e₀ v₀) :
    simpleEdgeCount G = t - 1 ∧ G.toSimpleGraph.IsAcyclic ∧ multigraphCliqueNum G = 2 ∧
      multigraphTriangleNum G = 0 ∧ 1 ≤ multigraphCherryNum G ∧
      multigraphGlobalClustering G = 0 := by
  classical
  obtain ⟨e₀, v₀, hloop₀⟩ := hloop
  obtain ⟨hsec, htree⟩ := simpleEdgeCount_and_isTree_of_connected_ncard_eq_of_isLoopAt hG hV hE
    (hEt.trans hVt.symm) hloop₀
  rw [hVt] at hsec; let _ : Fintype V(G) := hV.fintype
  have hacyc : G.toSimpleGraph.IsAcyclic := htree.isAcyclic
  have htri : multigraphTriangleNum G = 0 := by
    rw [multigraphTriangleNum_eq_triangleNum G, triangleNum_eq_card_cliqueFinset,
      Finset.card_eq_zero, SimpleGraph.cliqueFinset_eq_empty_iff]
    exact hacyc.cliqueFree_three
  have hgcc : multigraphGlobalClustering G = 0 := by
    rw [multigraphGlobalClustering_eq_three_mul_div G, htri]; simp
  have hclique_le : multigraphCliqueNum G ≤ 2 := by
    by_contra! hgt
    have h1 : 1 ≤ (multigraphCliqueNum G).choose 3 := Nat.choose_le_choose 3 hgt
    have hle0 := (choose_three_multigraphCliqueNum_le_multigraphTriangleNum hV).trans_eq htri
    omega
  have hclique_ge : 2 ≤ multigraphCliqueNum G := by
    obtain ⟨e, he⟩ : G.toSimpleGraph.edgeSet.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), ← simpleEdgeCount_def G, hsec]; omega
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [G.toSimpleGraph.mem_edgeSet] at huv
    have hcl : G.toSimpleGraph.IsClique ({u, v} : Finset V(G)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ ↦ huv
    rw [multigraphCliqueNum_def G]
    exact (Finset.card_pair huv.ne).symm.trans_le hcl.card_le_cliqueNum
  have hcherry : 1 ≤ multigraphCherryNum G := by
    have hcard_V : Fintype.card V(G) = t := (Set.fintypeCard_eq_ncard _).trans hVt
    have hsum_deg : ∑ v : V(G), G.toSimpleGraph.degree v = 2 * (t - 1) := by
      rw [G.toSimpleGraph.sum_degrees_eq_twice_card_edges,
        ← simpleGraph_card_edgeFinset_eq_fintypeEdgeSet G.toSimpleGraph,
        ← simpleEdgeCount_eq_card_edgeFinset G, hsec]
    have hex_deg2 : ∃ v : V(G), 2 ≤ G.toSimpleGraph.degree v := by
      by_contra! hall1
      have hle_t : ∑ v : V(G), G.toSimpleGraph.degree v ≤ t :=
        (Finset.sum_le_sum fun v _ ↦ Nat.le_of_lt_succ (hall1 v)).trans_eq (by simp [hcard_V])
      omega
    obtain ⟨v, hv⟩ := hex_deg2
    exact (Nat.choose_le_choose 2 hv).trans
      (choose_two_toSimpleGraph_degree_le_multigraphCherryNum hV v)
  exact ⟨hsec, hacyc, le_antisymm hclique_le hclique_ge, htri, hcherry, hgcc⟩

/-! ### Single-Edge Insertion (`addLink`) for Preferential Attachment Processes -/

private def addLinkAux {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) : Graph α β where
  vertexSet := insert u (insert v V(G))
  edgeSet := insert e E(G)
  IsLink e' x y := (e' = e ∧ s(x, y) = s(u, v)) ∨ G.IsLink e' x y
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim
    (fun ⟨he', hs⟩ ↦ Or.inl ⟨he', by rwa [Sym2.eq_swap]⟩)
    (fun hl ↦ Or.inr hl.symm)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e' x y z w (⟨he₁, hs₁⟩ | hl₁) (⟨he₂, hs₂⟩ | hl₂)
    · rcases Sym2.eq_iff.mp (hs₁.trans hs₂.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl rfl, Or.inr rfl]
    · exact (he (he₁ ▸ hl₂.edge_mem)).elim
    · exact (he (he₂ ▸ hl₁.edge_mem)).elim
    · exact hl₁.left_eq_or_eq hl₂
  edge_mem_iff_exists_isLink e' := by
    refine ⟨fun he' ↦ ?_, ?_⟩
    · rcases Set.mem_insert_iff.mp he' with rfl | he'G
      · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he'G
        exact ⟨x, y, Or.inr hxy⟩
    · rintro ⟨x, y, ⟨he', -⟩ | hxy⟩
      exacts [he' ▸ Set.mem_insert e E(G), Set.mem_insert_of_mem e hxy.edge_mem]
  left_mem_of_isLink := by
    rintro e' x y (⟨-, hs⟩ | hxy)
    · rcases Sym2.eq_iff.mp hs with ⟨hxu, -⟩ | ⟨hxv, -⟩
      · rw [hxu]; exact Set.mem_insert u _
      · rw [hxv]; exact Set.mem_insert_of_mem u (Set.mem_insert v _)
    · exact Set.mem_insert_of_mem u (Set.mem_insert_of_mem v hxy.left_mem)

/-- Adjoins a link `e` with endpoints `u` and `v` to a multigraph `G` when `e ∉ E(G)`, and returns
`G` unchanged if `e ∈ E(G)`. -/
noncomputable def addLink (G : Graph α β) (e : β) (u v : α) : Graph α β := by
  classical exact if he : e ∈ E(G) then G else addLinkAux he u v

/-- If `e ∈ E(G)`, `addLink G e u v` leaves `G` unchanged. -/
theorem addLink_of_mem {G : Graph α β} {e : β} (he : e ∈ E(G)) (u v : α) :
    addLink G e u v = G := by
  simp only [addLink, he, ↓reduceDIte]

/-- Vertex set of `addLink G e u v` when `e ∉ E(G)`. -/
theorem vertexSet_addLink {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) :
    V(addLink G e u v) = insert u (insert v V(G)) := by
  simp only [addLink, he, ↓reduceDIte, addLinkAux]

/-- Edge set of `addLink G e u v` when `e ∉ E(G)`. -/
theorem edgeSet_addLink {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) :
    E(addLink G e u v) = insert e E(G) := by
  simp only [addLink, he, ↓reduceDIte, addLinkAux]

/-- Link relation of `addLink G e u v` when `e ∉ E(G)`. -/
theorem isLink_addLink {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) {e' : β} {x y : α} :
    (addLink G e u v).IsLink e' x y ↔ (e' = e ∧ s(x, y) = s(u, v)) ∨ G.IsLink e' x y := by
  simp only [addLink, he, ↓reduceDIte, addLinkAux]

/-- `G` is always a subgraph of `addLink G e u v`. -/
theorem le_addLink (G : Graph α β) (e : β) (u v : α) : G ≤ addLink G e u v := by
  by_cases he : e ∈ E(G)
  · rw [addLink_of_mem he]
  · refine ⟨?_, fun e' x y h ↦ (isLink_addLink he u v).mpr (Or.inr h)⟩
    rw [vertexSet_addLink he]
    exact fun x hx ↦ Set.mem_insert_of_mem u (Set.mem_insert_of_mem v hx)

/-- Vertex identification `map r` commutes with adjoining a fresh edge `e ∉ E(G)`. -/
theorem map_addLink {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) (r : α → α') :
    (addLink G e u v).map r = addLink (G.map r) e (r u) (r v) := by
  have he_map : e ∉ E(G.map r) := by simpa using he
  refine Graph.ext ?_ fun e' x' y' ↦ ?_
  · simp [vertexSet_addLink he, vertexSet_addLink he_map, Set.image_insert_eq]
  · simp only [map_isLink, Relation.map_apply, isLink_addLink he u v,
      isLink_addLink he_map (r u) (r v)]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, (⟨rfl, hs⟩ | hlink), rfl, rfl⟩
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, Sym2.eq_swap⟩]
      · exact Or.inr ⟨a, b, hlink, rfl, rfl⟩
    · rintro (⟨rfl, hs⟩ | ⟨a, b, hlink, rfl, rfl⟩)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨u, v, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩,
          ⟨v, u, Or.inl ⟨rfl, Sym2.eq_swap⟩, rfl, rfl⟩]
      · exact ⟨a, b, Or.inr hlink, rfl, rfl⟩

private lemma inc_addLink {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) {e' : β} {w : α} :
    (addLink G e u v).Inc e' w ↔ (e' = e ∧ (w = u ∨ w = v)) ∨ G.Inc e' w := by
  simp only [Graph.Inc, isLink_addLink he u v]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨rfl, hs⟩ | hlink⟩
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩]
    · exact Or.inr ⟨y, hlink⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨y, hlink⟩)
    exacts [⟨v, Or.inl ⟨rfl, rfl⟩⟩, ⟨u, Or.inl ⟨rfl, Sym2.eq_swap⟩⟩, ⟨y, Or.inr hlink⟩]

private lemma isLoopAt_addLink {G : Graph α β} {e : β} (he : e ∉ E(G)) (u v : α) {e' : β}
    {w : α} :
    (addLink G e u v).IsLoopAt e' w ↔ (e' = e ∧ w = u ∧ w = v) ∨ G.IsLoopAt e' w := by
  rw [← isLink_self_iff, isLink_addLink he u v, isLink_self_iff, Sym2.eq_iff]
  tauto

/-- Adjoining a fresh edge `e ∉ E(G)` with endpoints `u` and `v` increases the multigraph valency
of `w` by `(if w = u then 1 else 0) + (if w = v then 1 else 0)`, counting self-loops twice. -/
theorem degree_addLink [DecidableEq α] {G : Graph α β} (hE : E(G).Finite) {e : β}
    (he : e ∉ E(G)) (u v w : α) :
    (addLink G e u v).degree w =
      G.degree w + (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  have hfin_inc : (G.incidenceSet w).Finite := hE.subset (G.incidenceSet_subset_edgeSet w)
  have hfin_loop : (G.loopSet w).Finite := hfin_inc.subset (G.loopSet_subset_incidenceSet w)
  have he_inc : e ∉ G.incidenceSet w := fun h ↦ he (G.incidenceSet_subset_edgeSet w h)
  have he_loop : e ∉ G.loopSet w := fun h ↦ he_inc (G.loopSet_subset_incidenceSet w h)
  have hE' : E(addLink G e u v).Finite := by rw [edgeSet_addLink he]; exact hE.insert e
  have hfin_inc' : ((addLink G e u v).incidenceSet w).Finite :=
    hE'.subset ((addLink G e u v).incidenceSet_subset_edgeSet w)
  have hinc_card : ((addLink G e u v).incidenceSet w).ncard =
      (G.incidenceSet w).ncard + if w = u ∨ w = v then 1 else 0 := by
    by_cases h : w = u ∨ w = v
    · have hset : (addLink G e u v).incidenceSet w = insert e (G.incidenceSet w) := by
        ext e'; simp [mem_incidenceSet, inc_addLink he u v, h]
      rw [hset, Set.ncard_insert_of_notMem he_inc hfin_inc]; simp [h]
    · have hset : (addLink G e u v).incidenceSet w = G.incidenceSet w := by
        ext e'; simp [mem_incidenceSet, inc_addLink he u v, h]
      rw [hset]; simp [h]
  have hloop_card : ((addLink G e u v).loopSet w).ncard =
      (G.loopSet w).ncard + if w = u ∧ w = v then 1 else 0 := by
    by_cases h : w = u ∧ w = v
    · obtain ⟨rfl, rfl⟩ := h
      have hset : (addLink G e w w).loopSet w = insert e (G.loopSet w) := by
        ext e'; simp [mem_loopSet, isLoopAt_addLink he]
      rw [hset, Set.ncard_insert_of_notMem he_loop hfin_loop]; simp
    · have hset : (addLink G e u v).loopSet w = G.loopSet w := by
        ext e'; simp only [mem_loopSet, isLoopAt_addLink he u v]; tauto
      rw [hset]; simp [h]
  have hsplit : (if w = u ∨ w = v then 1 else 0) + (if w = u ∧ w = v then 1 else 0) =
      (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
    by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp_all
  rw [(addLink G e u v).degree_eq_ncard_add_ncard hfin_inc', G.degree_eq_ncard_add_ncard hfin_inc,
    hinc_card, hloop_card]
  omega

end MultigraphObservables

end Papers.arxiv_2307_03732
