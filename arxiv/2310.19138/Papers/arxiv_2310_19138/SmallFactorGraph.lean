module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.ClusterTreeExactness
public import Papers.arxiv_2310_19138.ExactMarginalization
public import Papers.arxiv_2310_19138.FactorKernels

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Clustered Factor-Graph Representation $G_\Gamma$ and Exact Forest Marginals

Formalizes the clustered factor-graph representation $G_\Gamma$ for small instances, its global
factorization for $\Gamma$, connectedness, running intersection, tree equivalence ($G_\Gamma$ is a
tree iff $G$ is acyclic), unnormalized two-message belief products, and exact finite-step forest
marginals (`eq:posteriorbeliefs`), under standard Lean axioms. Appendix C message update rules
live in `Papers.arxiv_2310_19138.SmallBPRules`.

## Main definitions and results
* `IsComponentEdgeChoice`, `HasNontrivialComponents.exists_isComponentEdgeChoice`,
  `edgeComponent`.
* `SmallCoord`, `smallCoordEquiv`, `SmallState`, `smallGlobalCfgEquiv`, `SmallVar`, `SmallFactor`,
  `smallClusterFG`, `compScopeEquiv`, `dartScopeEquiv`, `smallFactorPotential`,
  `globalFactorWeight_smallClusterFG_eq_globalGamma` (`eq:gbiggamma`, `eq:biggamma`,
  `eq:fiandfij`).
* `connected_smallClusterFG`, `hasRunningIntersection_smallClusterFG`,
  `varScope_cover_smallClusterFG`, `isTree_smallClusterFG_iff_isAcyclic`.
* `rawClusterBelief_smallClusterFG_comp_eq_mul`, `rawClusterBelief_smallClusterFG_dart_eq_mul`,
  `clusterBelief_smallClusterFG_comp_eq`, `clusterBelief_smallClusterFG_dart_eq`,
  `marginal_clusterBelief_smallClusterFG_init_eq`,
  `marginal_clusterBelief_smallClusterFG_nodeInit_eq`,
  `marginal_clusterBelief_smallClusterFG_dart_eq` (`eq:posteriorbeliefs`),
  `marginal_clusterBelief_smallClusterFG_init_eq_cond_diffusionMeasure`,
  `marginal_clusterBelief_smallClusterFG_nodeInit_eq_cond_diffusionMeasure`,
  `marginal_clusterBelief_smallClusterFG_dart_eq_cond_diffusionMeasure`,
  `algorithm1_argmax_eq_posterior_argmax` (`alg:sumproductbp`, `eq:argmaxpx0`).

## Source correspondence
* Section `sec:inference_1` (`subsec:fg`, `eq:gbiggamma`, `eq:biggamma`, `eq:fiandfij`,
  `eq:f2v_1`, `eq:v2f`, `eq:f2v_2`, `eq:qv`, `eq:posteriorbeliefs`, `alg:sumproductbp`);
  Appendix `app:messageupdaterules-1` is in `Papers.arxiv_2310_19138.SmallBPRules`.
-/

namespace Papers.arxiv_2310_19138

open ProbabilityTheory SimpleGraph

public section

/-! ### 1. Representative Component Edges and Atomic Coordinate Space -/

/-- Representative edge choice `eHat C ∈ E_C` inside each connected component `C` of `G`. -/
def IsComponentEdgeChoice {V : Type*} (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) : Prop :=
  ∀ C : G.ConnectedComponent, ∃ i j : V, ∃ hij : G.Adj i j,
    eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C

/-- Unapplied definitional equality for `IsComponentEdgeChoice`. -/
theorem isComponentEdgeChoice_def {V : Type*} (G : SimpleGraph V) :
    IsComponentEdgeChoice G = fun eHat ↦ ∀ C : G.ConnectedComponent,
      ∃ i j : V, ∃ hij : G.Adj i j,
        eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C := by rfl

/-- Pointwise characterization of `IsComponentEdgeChoice`. -/
@[simp] theorem isComponentEdgeChoice_iff {V : Type*} {G : SimpleGraph V}
    {eHat : G.ConnectedComponent → G.edgeSet} :
    IsComponentEdgeChoice G eHat ↔ ∀ C : G.ConnectedComponent, ∃ i j : V, ∃ hij : G.Adj i j,
      eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C := Iff.rfl

/-- Every finite graph with `HasNontrivialComponents` admits an edge choice `eHat`. -/
theorem HasNontrivialComponents.exists_isComponentEdgeChoice {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : HasNontrivialComponents G) :
    ∃ eHat : G.ConnectedComponent → G.edgeSet, IsComponentEdgeChoice G eHat := by
  have hex (C : G.ConnectedComponent) : ∃ u : G.edgeSet, ∃ i j : V, ∃ hij : G.Adj i j,
      u = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C := by
    obtain ⟨i, rfl⟩ := C.exists_rep; obtain ⟨j, hij⟩ := h.exists_adj i
    exact ⟨⟨s(i, j), G.mem_edgeSet.mpr hij⟩, i, j, hij, rfl, rfl⟩
  exact ⟨fun C ↦ (hex C).choose, fun C ↦ (hex C).choose_spec⟩

/-- Any representative component-edge choice `eHat` is injective. -/
theorem IsComponentEdgeChoice.injective {V : Type*} {G : SimpleGraph V}
    {eHat : G.ConnectedComponent → G.edgeSet} (h : IsComponentEdgeChoice G eHat) :
    Function.Injective eHat := by
  intro C₁ C₂ heq
  obtain ⟨i₁, j₁, hij₁, h₁, rfl⟩ := h C₁; obtain ⟨i₂, j₂, hij₂, h₂, rfl⟩ := h C₂
  rcases Sym2.eq_iff.mp (congrArg Subtype.val (h₁.symm.trans (heq.trans h₂))) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact ConnectedComponent.eq.mpr hij₁.reachable

/-- The connected component of `G` containing an undirected edge `u : G.edgeSet`. -/
def edgeComponent {V : Type*} (G : SimpleGraph V) (u : G.edgeSet) : G.ConnectedComponent :=
  (G.edgeSetEquivSigmaConnectedComponent u).1

/-- Unapplied definitional equality for `edgeComponent`. -/
theorem edgeComponent_def {V : Type*} (G : SimpleGraph V) :
    edgeComponent G = fun u ↦ (G.edgeSetEquivSigmaConnectedComponent u).1 := by rfl

@[simp] theorem edgeComponent_mk {V : Type*} (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    edgeComponent G ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = G.connectedComponentMk i := by rfl

@[simp] theorem edgeComponent_dart {V : Type*} (G : SimpleGraph V) : ∀ e : G.Dart,
    edgeComponent G ⟨e.edge, e.edge_mem⟩ = G.connectedComponentMk e.fst | ⟨⟨_, _⟩, _⟩ => rfl

theorem IsComponentEdgeChoice.eq_edgeComponent_of_eq {V : Type*} {G : SimpleGraph V}
    {eHat : G.ConnectedComponent → G.edgeSet} (h : IsComponentEdgeChoice G eHat)
    {C : G.ConnectedComponent} {u : G.edgeSet} (hu : eHat C = u) : C = edgeComponent G u := by
  obtain ⟨i, j, hij, heC, rfl⟩ := h C; rw [← hu, heC, edgeComponent_mk G hij]

/-- Atomic variable coordinates of $\Gamma$: observation time, node initial states, node-process
infection times, and directed-edge relative-timing signs. -/
inductive SmallCoord (V : Type*) (G : SimpleGraph V) : Type _
  | obsW | initNode (u : V) | infTime (i : V) (I : CascadeProcess)
  | relSign (e : G.Dart) (I : CascadeProcess)

/-- Canonical decomposition equivalence for `SmallCoord V G`. -/
def smallCoordEquiv (V : Type*) (G : SimpleGraph V) :
    SmallCoord V G ≃ Unit ⊕ V ⊕ (V × CascadeProcess) ⊕ (G.Dart × CascadeProcess) where
  toFun
    | .obsW => .inl () | .initNode u => .inr (.inl u)
    | .infTime i I => .inr (.inr (.inl (i, I))) | .relSign e I => .inr (.inr (.inr (e, I)))
  invFun
    | .inl () => .obsW | .inr (.inl u) => .initNode u
    | .inr (.inr (.inl (i, I))) => .infTime i I | .inr (.inr (.inr (e, I))) => .relSign e I
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨⟩ | u | ⟨i, I⟩ | ⟨e, I⟩ <;> rfl

instance instDecidableEqSmallCoord {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (SmallCoord V G) := (smallCoordEquiv V G).decidableEq

instance instFintypeSmallCoord {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (SmallCoord V G) := Fintype.ofEquiv _ (smallCoordEquiv V G).symm

/-- Coordinate state spaces for the global function $\Gamma$ at threshold $N = |V|$. -/
abbrev SmallState (V : Type*) [Fintype V] (G : SimpleGraph V) (wMin : ℕ) (wMax : ℕ∞) :
    SmallCoord V G → Type _
  | .obsW => SmallObsTime V wMin wMax | .initNode _ => Finset CascadeProcess
  | .infTime _ _ => SmallTime V | .relSign _ _ => Fin 2

theorem SmallState_obsW (V : Type*) [Fintype V] (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) : SmallState V G wMin wMax .obsW = SmallObsTime V wMin wMax := rfl
theorem SmallState_initNode (V : Type*) [Fintype V] (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (u : V) : SmallState V G wMin wMax (.initNode u) = Finset CascadeProcess := rfl
theorem SmallState_infTime (V : Type*) [Fintype V] (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (i : V) (I : CascadeProcess) :
    SmallState V G wMin wMax (.infTime i I) = SmallTime V := rfl
theorem SmallState_relSign (V : Type*) [Fintype V] (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (e : G.Dart) (I : CascadeProcess) :
    SmallState V G wMin wMax (.relSign e I) = Fin 2 := rfl

instance instFintypeSmallState {V : Type*} [Fintype V] (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) : ∀ c : SmallCoord V G, Fintype (SmallState V G wMin wMax c)
  | .obsW => inferInstanceAs (Fintype (SmallObsTime V wMin wMax))
  | .initNode _ => inferInstanceAs (Fintype (Finset CascadeProcess))
  | .infTime _ _ => inferInstanceAs (Fintype (SmallTime V))
  | .relSign _ _ => inferInstanceAs (Fintype (Fin 2))

instance instNonemptySmallState {V : Type*} [Fintype V] (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) : ∀ c : SmallCoord V G, Nonempty (SmallState V G wMin wMax c)
  | .obsW => ⟨none⟩ | .initNode _ => ⟨∅⟩ | .infTime _ _ => ⟨none⟩ | .relSign _ _ => ⟨0⟩

/-- Equivalence between global configurations and `(w, x0, t, s)` tuples of `globalGamma`. -/
def smallGlobalCfgEquiv (V : Type*) [Fintype V] (G : SimpleGraph V) (wMin : ℕ) (wMax : ℕ∞) :
    (∀ c : SmallCoord V G, SmallState V G wMin wMax c) ≃
      SmallObsTime V wMin wMax × (V → Finset CascadeProcess) ×
        (V → CascadeProcess → SmallTime V) × (G.Dart → CascadeProcess → Fin 2) where
  toFun z :=
    (z .obsW, fun u ↦ z (.initNode u), fun i I ↦ z (.infTime i I), fun e I ↦ z (.relSign e I))
  invFun
    | (w, _, _, _), .obsW => w | (_, x0, _, _), .initNode u => x0 u
    | (_, _, t, _), .infTime i I => t i I | (_, _, _, s), .relSign e I => s e I
  left_inv z := by ext c; cases c <;> rfl
  right_inv p := by rcases p with ⟨w, x0, t, s⟩; rfl

section GlobalCfgSimp
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {wMin : ℕ} {wMax : ℕ∞}
  (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
  (t : V → CascadeProcess → SmallTime V) (s : G.Dart → CascadeProcess → Fin 2)
@[simp] theorem smallGlobalCfgEquiv_apply (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    smallGlobalCfgEquiv V G wMin wMax z = (z .obsW, fun u ↦ z (.initNode u),
      fun i I ↦ z (.infTime i I), fun e I ↦ z (.relSign e I)) := by rfl
@[simp] theorem smallGlobalCfgEquiv_symm_obsW :
    (smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, t, s) .obsW = w := by rfl
@[simp] theorem smallGlobalCfgEquiv_symm_initNode (u : V) :
    (smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, t, s) (.initNode u) = x0 u := by rfl
@[simp] theorem smallGlobalCfgEquiv_symm_infTime (i : V) (I : CascadeProcess) :
    (smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, t, s) (.infTime i I) = t i I := by rfl
@[simp] theorem smallGlobalCfgEquiv_symm_relSign (e : G.Dart) (I : CascadeProcess) :
    (smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, t, s) (.relSign e I) = s e I := by rfl
end GlobalCfgSimp

/-! ### 2. Clustered Factor Graph $G_\Gamma$ and Global Potential Factorization -/

/-- Variable-cluster node index type $V_{\Gamma, 1}$ of $G_\Gamma$. -/
abbrev SmallVar (V : Type*) (G : SimpleGraph V) : Type _ := G.ConnectedComponent ⊕ G.Dart

/-- Factor-node index type $V_{\Gamma, 2}$ of $G_\Gamma$. -/
abbrev SmallFactor (V : Type*) (G : SimpleGraph V) : Type _ := Unit ⊕ V ⊕ G.edgeSet

/-- Scope membership predicate for component clusters $v_C$. -/
def inCompScope {V : Type*} {G : SimpleGraph V} : SmallCoord V G → Prop
  | .obsW | .initNode _ => True | .infTime _ _ | .relSign _ _ => False

/-- Scope membership predicate for dart clusters $v_{j \to i}$. -/
def inDartScope {V : Type*} {G : SimpleGraph V} (e : G.Dart) : SmallCoord V G → Prop
  | .obsW | .initNode _ => True | .infTime i _ => i = e.snd | .relSign d _ => d = e

/-- Clustered bipartite factor graph $G_\Gamma$ (`eq:gbiggamma`). -/
def smallClusterFG {V : Type*} (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) :
    ClusterFactorGraph (SmallCoord V G) (SmallVar V G) (SmallFactor V G) where
  adj
    | .inl (), .inl _ => True | .inl (), .inr _ | .inr (.inl _), .inl _ => False
    | .inr (.inl i), .inr e => e.snd = i | .inr (.inr u), .inl C => eHat C = u
    | .inr (.inr u), .inr e => (⟨e.edge, e.edge_mem⟩ : G.edgeSet) = u
  varScope | .inl _ => {c | inCompScope c} | .inr e => {c | inDartScope e c}

section ClusterFGSimp
variable {V : Type*} (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
@[simp] theorem smallClusterFG_adj_prior_inl (C : G.ConnectedComponent) :
    (smallClusterFG G eHat).adj (.inl ()) (.inl C) := trivial
@[simp] theorem not_smallClusterFG_adj_prior_inr (e : G.Dart) :
    ¬ (smallClusterFG G eHat).adj (.inl ()) (.inr e) := id
@[simp] theorem not_smallClusterFG_adj_node_inl (i : V) (C : G.ConnectedComponent) :
    ¬ (smallClusterFG G eHat).adj (.inr (.inl i)) (.inl C) := id
@[simp] theorem smallClusterFG_adj_node_inr (i : V) (e : G.Dart) :
    (smallClusterFG G eHat).adj (.inr (.inl i)) (.inr e) ↔ e.snd = i := Iff.rfl
@[simp] theorem smallClusterFG_adj_edge_inl (u : G.edgeSet) (C : G.ConnectedComponent) :
    (smallClusterFG G eHat).adj (.inr (.inr u)) (.inl C) ↔ eHat C = u := Iff.rfl
@[simp] theorem smallClusterFG_adj_edge_inr (u : G.edgeSet) (e : G.Dart) :
    (smallClusterFG G eHat).adj (.inr (.inr u)) (.inr e) ↔
      (⟨e.edge, e.edge_mem⟩ : G.edgeSet) = u := Iff.rfl
@[simp] theorem mem_varScope_smallClusterFG_obsW (v : SmallVar V G) :
    SmallCoord.obsW ∈ (smallClusterFG G eHat).varScope v := by cases v <;> trivial
@[simp] theorem mem_varScope_smallClusterFG_initNode (v : SmallVar V G) (u : V) :
    SmallCoord.initNode u ∈ (smallClusterFG G eHat).varScope v := by cases v <;> trivial
@[simp] theorem not_mem_varScope_smallClusterFG_inl_infTime (C : G.ConnectedComponent) (i : V)
    (I : CascadeProcess) :
    SmallCoord.infTime i I ∉ (smallClusterFG G eHat).varScope (.inl C) := id
@[simp] theorem not_mem_varScope_smallClusterFG_inl_relSign (C : G.ConnectedComponent)
    (d : G.Dart) (I : CascadeProcess) :
    SmallCoord.relSign d I ∉ (smallClusterFG G eHat).varScope (.inl C) := id
@[simp] theorem mem_varScope_smallClusterFG_inr_infTime (e : G.Dart) (i : V)
    (I : CascadeProcess) :
    SmallCoord.infTime i I ∈ (smallClusterFG G eHat).varScope (.inr e) ↔ i = e.snd := Iff.rfl
@[simp] theorem mem_varScope_smallClusterFG_inr_relSign (e d : G.Dart) (I : CascadeProcess) :
    SmallCoord.relSign d I ∈ (smallClusterFG G eHat).varScope (.inr e) ↔ d = e := Iff.rfl
end ClusterFGSimp

/-- Equivalence between `ScopedCfg` on a component cluster $v_C$ and `(w, x^{(0)})` pairs. -/
def compScopeEquiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (C : G.ConnectedComponent) :
    ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope (.inl C)) ≃
      SmallObsTime V wMin wMax × (V → Finset CascadeProcess) where
  toFun z := (z ⟨.obsW, mem_varScope_smallClusterFG_obsW G eHat (.inl C)⟩,
    fun u ↦ z ⟨.initNode u, mem_varScope_smallClusterFG_initNode G eHat (.inl C) u⟩)
  invFun
    | (w, _), ⟨.obsW, _⟩ => w | (_, x0), ⟨.initNode u, _⟩ => x0 u
    | _, ⟨.infTime _ _, h⟩ | _, ⟨.relSign _ _, h⟩ => False.elim h
  left_inv z := by ext ⟨c, hc⟩; cases c <;> first | rfl | exact False.elim hc
  right_inv p := by rcases p with ⟨w, x0⟩; rfl

section CompScopeSimp
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
  (wMin : ℕ) (wMax : ℕ∞) (C : G.ConnectedComponent)
  (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
theorem compScopeEquiv_apply
    (z : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope (.inl C))) :
    compScopeEquiv G eHat wMin wMax C z =
      (z ⟨.obsW, mem_varScope_smallClusterFG_obsW G eHat (.inl C)⟩,
       fun u ↦ z ⟨.initNode u, mem_varScope_smallClusterFG_initNode G eHat (.inl C) u⟩) := by rfl
@[simp] theorem compScopeEquiv_symm_obsW (hc : .obsW ∈ (smallClusterFG G eHat).varScope (.inl C))
    : (compScopeEquiv G eHat wMin wMax C).symm (w, x0) ⟨.obsW, hc⟩ = w := by rfl
@[simp] theorem compScopeEquiv_symm_initNode (u : V)
    (hc : .initNode u ∈ (smallClusterFG G eHat).varScope (.inl C)) :
    (compScopeEquiv G eHat wMin wMax C).symm (w, x0) ⟨.initNode u, hc⟩ = x0 u := by rfl
@[simp] theorem compScopeEquiv_restrictCfg
    (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    compScopeEquiv G eHat wMin wMax C (restrictCfg ((smallClusterFG G eHat).varScope (.inl C)) z)
      = (z .obsW, fun u ↦ z (.initNode u)) := by rw [compScopeEquiv_apply]; simp
end CompScopeSimp

/-- Equivalence between `ScopedCfg` on $v_{j \to i}$ and `(w, x^{(0)}, t_i, s_{j \to i})`. -/
def dartScopeEquiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (e : G.Dart) :
    ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope (.inr e)) ≃
      SmallObsTime V wMin wMax × (V → Finset CascadeProcess) ×
        (CascadeProcess → SmallTime V) × (CascadeProcess → Fin 2) where
  toFun z := (z ⟨.obsW, mem_varScope_smallClusterFG_obsW G eHat (.inr e)⟩,
    fun u ↦ z ⟨.initNode u, mem_varScope_smallClusterFG_initNode G eHat (.inr e) u⟩,
    fun I ↦ z ⟨.infTime e.snd I, (mem_varScope_smallClusterFG_inr_infTime G eHat e _ I).mpr rfl⟩,
    fun I ↦ z ⟨.relSign e I, (mem_varScope_smallClusterFG_inr_relSign G eHat e e I).mpr rfl⟩)
  invFun
    | (w, _, _, _), ⟨.obsW, _⟩ => w | (_, x0, _, _), ⟨.initNode u, _⟩ => x0 u
    | (_, _, ti, _), ⟨.infTime _ I, _⟩ => ti I | (_, _, _, se), ⟨.relSign _ I, _⟩ => se I
  left_inv z := by
    ext ⟨c, hc⟩; rcases c with _ | u | ⟨i, I⟩ | ⟨d, I⟩ <;> first | rfl | (subst hc; rfl)
  right_inv p := by rcases p with ⟨w, x0, ti, se⟩; rfl

section DartScopeSimp
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
  (wMin : ℕ) (wMax : ℕ∞) (e : G.Dart) (w : SmallObsTime V wMin wMax)
  (x0 : V → Finset CascadeProcess) (ti : CascadeProcess → SmallTime V)
  (se : CascadeProcess → Fin 2)
theorem dartScopeEquiv_apply
    (z : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope (.inr e))) :
    dartScopeEquiv G eHat wMin wMax e z =
      (z ⟨.obsW, mem_varScope_smallClusterFG_obsW G eHat (.inr e)⟩,
       fun u ↦ z ⟨.initNode u, mem_varScope_smallClusterFG_initNode G eHat (.inr e) u⟩,
       fun I ↦ z ⟨.infTime e.snd I,
         (mem_varScope_smallClusterFG_inr_infTime G eHat e _ I).mpr rfl⟩,
       fun I ↦ z ⟨.relSign e I,
         (mem_varScope_smallClusterFG_inr_relSign G eHat e e I).mpr rfl⟩) := by rfl
@[simp] theorem dartScopeEquiv_symm_obsW (hc : .obsW ∈ (smallClusterFG G eHat).varScope (.inr e))
    : (dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se) ⟨.obsW, hc⟩ = w := by rfl
@[simp] theorem dartScopeEquiv_symm_initNode (u : V)
    (hc : .initNode u ∈ (smallClusterFG G eHat).varScope (.inr e)) :
    (dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se) ⟨.initNode u, hc⟩ = x0 u := by rfl
@[simp] theorem dartScopeEquiv_symm_infTime (i : V) (I : CascadeProcess)
    (hc : .infTime i I ∈ (smallClusterFG G eHat).varScope (.inr e)) :
    (dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se) ⟨.infTime i I, hc⟩ = ti I := by rfl
@[simp] theorem dartScopeEquiv_symm_relSign (d : G.Dart) (I : CascadeProcess)
    (hc : .relSign d I ∈ (smallClusterFG G eHat).varScope (.inr e)) :
    (dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se) ⟨.relSign d I, hc⟩ = se I := by rfl
@[simp] theorem dartScopeEquiv_restrictCfg
    (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    dartScopeEquiv G eHat wMin wMax e
      (restrictCfg ((smallClusterFG G eHat).varScope (.inr e)) z) =
      (z .obsW, fun u ↦ z (.initNode u), fun I ↦ z (.infTime e.snd I),
        fun I ↦ z (.relSign e I)) := by rw [dartScopeEquiv_apply]; simp
end DartScopeSimp

/-- Raw global factor functions on `(∀ c, SmallState V G wMin wMax c)` for $G_\Gamma$. -/
noncomputable def smallRawFactor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) :
    SmallFactor V G → (∀ c : SmallCoord V G, SmallState V G wMin wMax c) → ℝ
  | .inl (), z =>
      reducedObsPrior fW wMin wMax (Fintype.card V) (z .obsW) * fX0 (fun u ↦ z (.initNode u))
  | .inr (.inl i), z =>
      smallNodeFactor G fObs xTilde i (z .obsW) (z (.initNode i))
        (fun I ↦ z (.infTime i I)) (fun e I ↦ z (.relSign e I))
  | .inr (.inr u), z =>
      psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (z (.infTime i I)))
        (fun e I ↦ z (.relSign e I)) u

/-- Local factor potential family `FactorPotential (smallClusterFG G eHat) (SmallState ...)`. -/
noncomputable def smallFactorPotential {V : Type*} [Fintype V] (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (fX0 : (V → Finset CascadeProcess) → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) :
    FactorPotential (smallClusterFG G eHat) (SmallState V G wMin wMax) :=
  fun f ↦ liftSupported ((smallClusterFG G eHat).factorScope f)
    (smallRawFactor G fW wMin wMax fX0 lam fObs xTilde f)

section SmallRawFactorSimp
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
  (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
  (lam : G.Dart → CascadeProcess → Bool → ℝ)
  (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
  (xTilde : V → Finset CascadeProcess)
@[simp] theorem smallRawFactor_prior (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    smallRawFactor G fW wMin wMax fX0 lam fObs xTilde (.inl ()) z =
      reducedObsPrior fW wMin wMax (Fintype.card V) (z .obsW) *
        fX0 (fun u ↦ z (.initNode u)) := by rfl
@[simp] theorem smallRawFactor_node (i : V)
    (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    smallRawFactor G fW wMin wMax fX0 lam fObs xTilde (.inr (.inl i)) z =
      smallNodeFactor G fObs xTilde i (z .obsW) (z (.initNode i))
        (fun I ↦ z (.infTime i I)) (fun e I ↦ z (.relSign e I)) := by rfl
@[simp] theorem smallRawFactor_edge (u : G.edgeSet)
    (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    smallRawFactor G fW wMin wMax fX0 lam fObs xTilde (.inr (.inr u)) z =
      psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (z (.infTime i I)))
        (fun e I ↦ z (.relSign e I)) u := by rfl
@[simp] theorem smallFactorPotential_apply (f : SmallFactor V G)
    (zf : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).factorScope f)) :
    smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde f zf =
      liftSupported ((smallClusterFG G eHat).factorScope f)
        (smallRawFactor G fW wMin wMax fX0 lam fObs xTilde f) zf := by rfl
end SmallRawFactorSimp

/-- Every factor function in `smallRawFactor` is supported on its factor scope in $G_\Gamma$. -/
theorem isSupportedOn_smallRawFactor {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet)
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (fX0 : (V → Finset CascadeProcess) → ℝ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (f : SmallFactor V G) :
    IsSupportedOn ((smallClusterFG G eHat).factorScope f)
      (smallRawFactor G fW wMin wMax fX0 lam fObs xTilde f) := by
  rw [isSupportedOn_iff]; intro z z' hz
  have hf (v : SmallVar V G) (h1 : (smallClusterFG G eHat).adj f v) {c}
      (h2 : c ∈ (smallClusterFG G eHat).varScope v) :=
    hz c (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨v, h1, h2⟩)
  rcases f with ⟨⟩ | i | u
  · let C₀ := G.connectedComponentMk (Classical.choice ‹Nonempty V›)
    dsimp only [smallRawFactor]; rw [hf (.inl C₀) trivial (c := .obsW) trivial,
      show (fun u ↦ z (.initNode u)) = fun u ↦ z' (.initNode u) from
        funext fun u ↦ hf (.inl C₀) trivial (c := .initNode u) trivial]
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i; dsimp only [smallRawFactor]
    rw [hf (.inr e₀) he₀ (c := .obsW) trivial, hf (.inr e₀) he₀ (c := .initNode i) trivial,
      show (fun I ↦ z (.infTime i I)) = fun I ↦ z' (.infTime i I) from
        funext fun I ↦ hf (.inr e₀) he₀ he₀.symm]
    exact smallNodeFactor_congr G fObs xTilde i _ _ _ fun e he ↦ funext fun I ↦ hf (.inr e) he rfl
  · rcases u with ⟨q, hq⟩; revert hq hz hf; refine Sym2.ind (fun a b hq hz hf ↦ ?_) q
    have hab : G.Adj a b := G.mem_edgeSet.mp hq; dsimp only [smallRawFactor]
    refine psiUndirEdge_congr G lam ⟨s(a, b), hq⟩ (fun v hv ↦ funext fun I ↦ ?_)
      (fun e he ↦ funext fun I ↦ hf (.inr e) (Subtype.ext he) rfl)
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact congrArg BoundedTime.toENat
        (hf (.inr ⟨(b, v), hab.symm⟩) (Subtype.ext Sym2.eq_swap) rfl)
    · exact congrArg BoundedTime.toENat (hf (.inr ⟨(a, v), hab⟩) rfl rfl)

/-- Pointwise nonnegativity of `smallFactorPotential` under nonnegative model kernels. -/
theorem smallFactorPotential_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ)
    (wMax : ℕ∞) {fX0 : (V → Finset CascadeProcess) → ℝ} (hfX0 : ∀ x0, 0 ≤ fX0 x0)
    {lam : G.Dart → CascadeProcess → Bool → ℝ} (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (xTilde : V → Finset CascadeProcess) (f : SmallFactor V G)
    (zf : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).factorScope f)) :
    0 ≤ smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde f zf := by
  classical
  dsimp only [smallFactorPotential]; rw [liftSupported_def]; rcases f with ⟨⟩ | i | u
  · exact mul_nonneg (reducedObsPrior_nonneg hfW wMin wMax (Fintype.card V) _) (hfX0 _)
  · exact smallNodeFactor_nonneg G hfObs xTilde i _ _ _ _
  · exact psiUndirEdge_nonneg G hlam _ _ u

/-- Global factor-graph weight of $G_\Gamma$ matches `globalGamma` (`eq:biggamma`,
`eq:fiandfij`). -/
theorem globalFactorWeight_smallClusterFG_eq_globalGamma {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (fX0 : (V → Finset CascadeProcess) → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (z : ∀ c : SmallCoord V G, SmallState V G wMin wMax c) :
    globalFactorWeight (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) z =
      globalGamma G fW wMin wMax fX0 lam fObs xTilde
        (z .obsW) (fun u ↦ z (.initNode u)) (fun i I ↦ z (.infTime i I))
        (fun e I ↦ z (.relSign e I)) := by
  classical
  rw [globalFactorWeight_apply, Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.univ_unique,
    Finset.prod_singleton]
  have hsupp := fun f ↦ liftSupported_restrictCfg
    (isSupportedOn_smallRawFactor hG eHat fW wMin wMax fX0 lam fObs xTilde f) z
  dsimp only [smallFactorPotential]; rw [hsupp (.inl ()),
    Finset.prod_congr rfl fun i _ ↦ hsupp (.inr (.inl i)),
    Finset.prod_congr rfl fun u _ ↦ hsupp (.inr (.inr u))]
  dsimp only [smallRawFactor]; rw [globalGamma_apply]; ring

/-! ### 3. Topological and Junction-Tree Exactness Theorems for $G_\Gamma$ -/

private lemma smallClusterFG_reach_from_prior {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsComponentEdgeChoice G eHat)
    (x : SmallVar V G ⊕ SmallFactor V G) :
    Nonempty ((smallClusterFG G eHat).toSimpleGraph.Walk (Sum.inr (.inl ())) x) := by
  let FG := smallClusterFG G eHat
  have rir : ∀ {f v}, FG.adj f v → FG.toSimpleGraph.Reachable (.inl v) (.inr f) := fun h ↦
    ((FG.toSimpleGraph_adj_inl_inr _ _).mpr h).reachable
  have rri : ∀ {f v}, FG.adj f v → FG.toSimpleGraph.Reachable (.inr f) (.inl v) := fun h ↦
    ((FG.toSimpleGraph_adj_inr_inl _ _).mpr h).reachable
  have hd_step : ∀ d : G.Dart, FG.toSimpleGraph.Reachable (.inl (.inr d)) (.inl (.inr d.symm)) :=
    fun d ↦ (rir (f := .inr (.inr ⟨d.edge, d.edge_mem⟩)) (v := .inr d) rfl).trans
      (rri (f := .inr (.inr ⟨d.edge, d.edge_mem⟩)) (v := .inr d.symm) (Subtype.ext d.edge_symm))
  have hd_snd : ∀ d₁ d₂ : G.Dart, d₁.snd = d₂.snd →
      FG.toSimpleGraph.Reachable (.inl (.inr d₁)) (.inl (.inr d₂)) := fun d₁ d₂ h ↦
    (rir (f := .inr (.inl d₁.snd)) (v := .inr d₁) rfl).trans
      (rri (f := .inr (.inl d₁.snd)) (v := .inr d₂) h.symm)
  have hwalk : ∀ {u v : V} (p : G.Walk u v) (du dv : G.Dart), du.fst = u → dv.fst = v →
      FG.toSimpleGraph.Reachable (.inl (.inr du)) (.inl (.inr dv)) := by
    intro u v p; induction p with
    | nil => intro du dv hdu hdv; exact (hd_step du).trans ((hd_snd du.symm dv.symm
        (by simpa [Dart.symm] using hdu.trans hdv.symm)).trans (hd_step dv).symm)
    | @cons x y _ hxy _ ih =>
      intro du dv hdu hdv; exact ((hd_step du).trans (hd_snd du.symm (⟨(x, y), hxy⟩ : G.Dart).symm
        (by simpa [Dart.symm] using hdu))).trans (ih (⟨(x, y), hxy⟩ : G.Dart).symm dv rfl hdv)
  have hdart : ∀ e : G.Dart, FG.toSimpleGraph.Reachable (.inr (.inl ())) (.inl (.inr e)) := by
    intro e; let C := G.connectedComponentMk e.fst
    obtain ⟨a, b, hab, heC, hCa⟩ := heHat C; obtain ⟨p⟩ := ConnectedComponent.eq.mp hCa
    exact ((rri (f := .inl ()) (v := .inl C) trivial).trans
      ((rir (f := .inr (.inr (eHat C))) (v := .inl C) rfl).trans
        (rri (f := .inr (.inr (eHat C))) (v := .inr ⟨(a, b), hab⟩) heC.symm))).trans
      (hwalk p ⟨(a, b), hab⟩ e rfl rfl)
  rcases x with (C | e) | (⟨⟩ | i | ⟨q, hq⟩)
  · exact rri (f := .inl ()) (v := .inl C) trivial
  · exact hdart e
  · exact Reachable.refl _
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i
    exact (hdart e₀).trans (rir (f := .inr (.inl i)) he₀)
  · revert hq; refine Sym2.ind (fun a b hq ↦ ?_) q
    exact (hdart ⟨(a, b), G.mem_edgeSet.mp hq⟩).trans (rir (f := .inr (.inr ⟨s(a, b), hq⟩)) rfl)

/-- Every cluster/factor node of $G_\Gamma$ is reachable from $\underline{f}_{W, X^{(0)}}$, so
$G_\Gamma$ is always connected (`Sections/inference_1.tex:71`). -/
theorem connected_smallClusterFG {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) {eHat : G.ConnectedComponent → G.edgeSet}
    (heHat : IsComponentEdgeChoice G eHat) : (smallClusterFG G eHat).toSimpleGraph.Connected :=
  ⟨fun u v ↦ (smallClusterFG_reach_from_prior hG heHat u).elim fun pu ↦
    (smallClusterFG_reach_from_prior hG heHat v).elim fun pv ↦ ⟨pu.reverse.append pv⟩⟩

private lemma nodeScope_shared {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet)
    {c : SmallCoord V G} (hc : ∀ v : SmallVar V G, c ∈ (smallClusterFG G eHat).varScope v) :
    ∀ x : SmallVar V G ⊕ SmallFactor V G, c ∈ (smallClusterFG G eHat).nodeScope x
  | .inl v => ClusterFactorGraph.nodeScope_inl _ _ ▸ hc v
  | .inr (.inl ()) => ClusterFactorGraph.nodeScope_inr _ _ ▸
      ClusterFactorGraph.mem_factorScope_iff.mpr
        ⟨.inl (G.connectedComponentMk (Classical.choice ‹Nonempty V›)), trivial, hc _⟩
  | .inr (.inr (.inl i)) => by
      obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i; exact ClusterFactorGraph.nodeScope_inr _ _ ▸
        ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr e₀, he₀, hc _⟩
  | .inr (.inr (.inr ⟨q, hq⟩)) => by
      revert hq; refine Sym2.ind (fun a b hq ↦ ?_) q
      exact ClusterFactorGraph.nodeScope_inr _ _ ▸ ClusterFactorGraph.mem_factorScope_iff.mpr
        ⟨.inr ⟨(a, b), G.mem_edgeSet.mp hq⟩, rfl, hc _⟩

private lemma walk_append_mem_scope {I V F : Type*} {FG : ClusterFactorGraph I V F} {c : I}
    {r u w : V ⊕ F} (hru : ∃ p : FG.toSimpleGraph.Walk r u, ∀ y ∈ p.support, c ∈ FG.nodeScope y)
    (hrw : ∃ p : FG.toSimpleGraph.Walk r w, ∀ y ∈ p.support, c ∈ FG.nodeScope y) :
    ∃ p : FG.toSimpleGraph.Walk u w, ∀ y ∈ p.support, c ∈ FG.nodeScope y := by
  obtain ⟨pu, hpu⟩ := hru; obtain ⟨pw, hpw⟩ := hrw
  exact ⟨pu.reverse.append pw, fun y hy ↦ (List.mem_append.mp (Walk.support_append _ _ ▸ hy)).elim
    (fun h₁ ↦ hpu y (List.mem_reverse.mp (Walk.support_reverse pu ▸ h₁)))
    (fun h₂ ↦ hpw y (List.tail_subset _ h₂))⟩

private lemma infTime_reach_nodeFactor {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (i : V) (I : CascadeProcess)
    (x : SmallVar V G ⊕ SmallFactor V G)
    (hx : SmallCoord.infTime i I ∈ (smallClusterFG G eHat).nodeScope x) :
    ∃ p : (smallClusterFG G eHat).toSimpleGraph.Walk (.inr (.inr (.inl i))) x,
      ∀ y ∈ p.support, SmallCoord.infTime i I ∈ (smallClusterFG G eHat).nodeScope y := by
  let FG := smallClusterFG G eHat
  have h1 : ∀ {d : G.Dart} (h : d.snd = i),
      ∃ p : FG.toSimpleGraph.Walk (.inr (.inr (.inl i))) (.inl (.inr d)),
        ∀ y ∈ p.support, SmallCoord.infTime i I ∈ FG.nodeScope y := fun {d} h ↦
    ⟨Walk.cons ((FG.toSimpleGraph_adj_inr_inl (.inr (.inl i)) (.inr d)).mpr h) .nil, fun y hy ↦ by
      rcases (by simpa using hy : y = _ ∨ y = _) with rfl | rfl
      · exact ClusterFactorGraph.nodeScope_inr _ _ ▸
          ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr d, h, h.symm⟩
      · exact ClusterFactorGraph.nodeScope_inl _ _ ▸ h.symm⟩
  rcases x with (C | d) | f
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact h1 hx.symm
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨C | d, hv, hvc⟩ := hx
    · exact False.elim hvc
    · rcases f with ⟨⟩ | j | u'
      · exact False.elim hv
      · have hdj : d.snd = j := hv; have hdi : i = d.snd := hvc; subst hdi hdj
        exact ⟨.nil, fun y hy ↦ (List.mem_singleton.mp hy) ▸
          (ClusterFactorGraph.nodeScope_inr _ _ ▸
            ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr d, rfl, hvc⟩)⟩
      · obtain ⟨p, hp⟩ := h1 hvc.symm
        exact ⟨p.concat ((FG.toSimpleGraph_adj_inl_inr (.inr d) (.inr (.inr u'))).mpr hv),
          fun y hy ↦ (List.mem_append.mp (Walk.support_concat p _ ▸ hy)).elim (hp y) fun hy' ↦
            (List.mem_singleton.mp hy') ▸ (ClusterFactorGraph.nodeScope_inr _ _ ▸
              ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr d, hv, hvc⟩)⟩

private lemma relSign_reach_dart {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (e : G.Dart) (I : CascadeProcess)
    (x : SmallVar V G ⊕ SmallFactor V G)
    (hx : SmallCoord.relSign e I ∈ (smallClusterFG G eHat).nodeScope x) :
    ∃ p : (smallClusterFG G eHat).toSimpleGraph.Walk (.inl (.inr e)) x,
      ∀ y ∈ p.support, SmallCoord.relSign e I ∈ (smallClusterFG G eHat).nodeScope y := by
  let FG := smallClusterFG G eHat
  have hstep : ∀ {f : SmallFactor V G} (hadj : FG.adj f (.inr e)),
      ∃ p : FG.toSimpleGraph.Walk (.inl (.inr e)) (.inr f),
        ∀ y ∈ p.support, SmallCoord.relSign e I ∈ FG.nodeScope y := fun {f} hadj ↦
    ⟨Walk.cons ((FG.toSimpleGraph_adj_inl_inr (.inr e) f).mpr hadj) .nil, fun y hy ↦ by
      rcases (by simpa using hy : y = _ ∨ y = _) with rfl | rfl
      · exact ClusterFactorGraph.nodeScope_inl _ _ ▸ rfl
      · exact ClusterFactorGraph.nodeScope_inr _ _ ▸
          ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr e, hadj, rfl⟩⟩
  rcases x with (C | d) | f
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; obtain rfl : e = d := hx
    exact ⟨.nil, fun y hy ↦
      (List.mem_singleton.mp hy) ▸ (ClusterFactorGraph.nodeScope_inl _ _ ▸ rfl)⟩
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨C | d, hv, hvc⟩ := hx
    · exact False.elim hvc
    · rcases f with ⟨⟩ | j | u' <;> first | exact False.elim hv |
        (obtain rfl : e = d := hvc; exact hstep hv)

/-- `smallClusterFG G eHat` satisfies the running intersection property
(`Sections/inference_1.tex:28`). -/
theorem hasRunningIntersection_smallClusterFG {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsComponentEdgeChoice G eHat) :
    (smallClusterFG G eHat).HasRunningIntersection := by
  rw [ClusterFactorGraph.hasRunningIntersection_iff]; intro c u w hu hw
  rcases c with _ | k | ⟨i, I⟩ | ⟨e, I⟩
  · exact (connected_smallClusterFG hG heHat u w).elim fun p ↦
      ⟨p, fun x _ ↦ nodeScope_shared hG eHat (mem_varScope_smallClusterFG_obsW G eHat) x⟩
  · exact (connected_smallClusterFG hG heHat u w).elim fun p ↦ ⟨p, fun x _ ↦
      nodeScope_shared hG eHat (fun v ↦ mem_varScope_smallClusterFG_initNode G eHat v k) x⟩
  · exact walk_append_mem_scope (infTime_reach_nodeFactor eHat i I u hu)
      (infTime_reach_nodeFactor eHat i I w hw)
  · exact walk_append_mem_scope (relSign_reach_dart eHat e I u hu)
      (relSign_reach_dart eHat e I w hw)

/-- The union of all variable-cluster scopes in $G_\Gamma$ covers `SmallCoord V G`. -/
theorem varScope_cover_smallClusterFG {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) :
    (⋃ v : SmallVar V G, (smallClusterFG G eHat).varScope v) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun c ↦ Set.mem_iUnion.mpr ?_
  rcases c with _ | u | ⟨i, I⟩ | ⟨e, I⟩
  · exact ⟨.inl (G.connectedComponentMk (Classical.choice ‹Nonempty V›)), trivial⟩
  · exact ⟨.inl (G.connectedComponentMk (Classical.choice ‹Nonempty V›)), trivial⟩
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i; exact ⟨.inr e₀, he₀.symm⟩
  · exact ⟨.inr e, rfl⟩

private lemma card_smallClusterFG_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (eHat : G.ConnectedComponent → G.edgeSet) :
    Nat.card (smallClusterFG G eHat).toSimpleGraph.edgeSet =
      2 * Fintype.card G.Dart + 2 * Fintype.card G.ConnectedComponent := by
  classical
  let FG := smallClusterFG G eHat
  let EType := G.ConnectedComponent ⊕ G.ConnectedComponent ⊕ G.Dart ⊕ G.Dart
  let toEdge : EType → FG.toSimpleGraph.edgeSet
    | .inl C => ⟨s(.inl (.inl C), .inr (.inl ())),
        (FG.toSimpleGraph_adj_inl_inr (.inl C) (.inl ())).mpr trivial⟩
    | .inr (.inl C) => ⟨s(.inl (.inl C), .inr (.inr (.inr (eHat C)))),
        (FG.toSimpleGraph_adj_inl_inr (.inl C) (.inr (.inr (eHat C)))).mpr rfl⟩
    | .inr (.inr (.inl d)) => ⟨s(.inl (.inr d), .inr (.inr (.inl d.snd))),
        (FG.toSimpleGraph_adj_inl_inr (.inr d) (.inr (.inl d.snd))).mpr rfl⟩
    | .inr (.inr (.inr d)) => ⟨s(.inl (.inr d), .inr (.inr (.inr ⟨d.edge, d.edge_mem⟩))),
        (FG.toSimpleGraph_adj_inl_inr (.inr d) (.inr (.inr ⟨d.edge, d.edge_mem⟩))).mpr rfl⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · rcases a with C₁ | C₁ | d₁ | d₁ <;> rcases b with C₂ | C₂ | d₂ | d₂ <;>
        rcases Sym2.eq_iff.mp (congrArg Subtype.val hab) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1 h2 <;> (subst h1; rfl)
    · revert hq; refine Sym2.ind (fun x y hq ↦ ?_) q
      have hxy := FG.toSimpleGraph.mem_edgeSet.mp hq
      have hdir : ∀ (v : SmallVar V G) (f : SmallFactor V G), FG.adj f v →
          ∃ a : EType, (toEdge a).1 = s(Sum.inl v, Sum.inr f) := by
        rintro (C | d) (⟨⟩ | i | u) hvf <;> try exact False.elim hvf
        · exact ⟨.inl C, rfl⟩
        · exact ⟨.inr (.inl C), by dsimp [toEdge]; rw [show eHat C = u from hvf]⟩
        · exact ⟨.inr (.inr (.inl d)), by dsimp [toEdge]; rw [show d.snd = i from hvf]⟩
        · exact ⟨.inr (.inr (.inr d)), by dsimp [toEdge]; cases hvf; rfl⟩
      rcases x with v | f <;> rcases y with v' | f'
      · exact absurd hxy (FG.not_toSimpleGraph_adj_inl_inl _ _)
      · exact (hdir v f' ((FG.toSimpleGraph_adj_inl_inr v f').mp hxy)).imp fun _ h ↦ Subtype.ext h
      · exact (hdir v' f ((FG.toSimpleGraph_adj_inr_inl f v').mp hxy)).imp fun _ h ↦
          Subtype.ext (h.trans Sym2.eq_swap)
      · exact absurd hxy (FG.not_toSimpleGraph_adj_inr_inr _ _)
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij]
  simp only [EType, Fintype.card_sum]; ring

/-- $G_\Gamma$ is a tree if and only if $G$ is acyclic (`Sections/inference_1.tex:129`). -/
theorem isTree_smallClusterFG_iff_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsComponentEdgeChoice G eHat) :
    (smallClusterFG G eHat).toSimpleGraph.IsTree ↔ G.IsAcyclic := by
  have := Fintype.ofFinite V; classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hCount : Nat.card (smallClusterFG G eHat).toSimpleGraph.edgeSet + 1 =
        Nat.card (SmallVar V G ⊕ SmallFactor V G) ↔
      Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent = Fintype.card V := by
    have hDart : Fintype.card G.Dart = 2 * Fintype.card G.edgeSet := by
      rw [SimpleGraph.dart_card_eq_sum_degrees, SimpleGraph.sum_degrees_eq_twice_card_edges]
      congr 1; simp [SimpleGraph.edgeFinset]
    rw [card_smallClusterFG_edgeSet]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, hDart]; omega
  refine ⟨?_, fun hAcyc ↦ ⟨connected_smallClusterFG hG heHat, hCount.mpr ?_⟩⟩
  · rintro ⟨_, hEq⟩
    have hsum_eq : ∑ c : G.ConnectedComponent, Nat.card c.supp =
        ∑ c : G.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        show ∑ c : G.ConnectedComponent, Nat.card c.supp = Fintype.card V by
          simpa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
            G.sum_connectedComponent_ncard_supp,
        show ∑ c : G.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet = Fintype.card G.edgeSet
          by simpa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
            G.sum_connectedComponent_ncard_edgeSet,
        hCount.mp hEq]
    have hcomp : ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsTree := fun c ↦
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,
        (Finset.sum_eq_sum_iff_of_le (fun d _ ↦
          d.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one) |>.mp hsum_eq c
          (Finset.mem_univ c)).symm⟩
    intro v p hp
    have hmem : ∀ x ∈ p.support, x ∈ (G.connectedComponentMk v).supp := fun x hx ↦
      (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (p.takeUntil x hx).reachable.symm)
    exact (hcomp _).isAcyclic _ ((by rw [Walk.map_induce]; exact hp :
      ((p.induce _ hmem).map (Embedding.induce _).toHom).IsCycle)).of_map
  · have hF := hAcyc.ncard_edgeSet_add_card_connectedComponent
    rw [← Nat.card_coe_set_eq] at hF; simpa [Nat.card_eq_fintype_card] using hF

private lemma sum_ite_wx0_collapse {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (a0 : α) (b0 : β) (P : α → β → γ → δ → Prop) [∀ a b c d, Decidable (P a b c d)]
    (Q : γ → δ → Prop) [∀ c d, Decidable (Q c d)]
    (hPQ : ∀ a b c d, P a b c d ↔ (a = a0 ∧ b = b0 ∧ Q c d)) (F : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, if P a b c d then F a b c d else 0) =
      ∑ c : γ, ∑ d : δ, if Q c d then F a0 b0 c d else 0 := by
  classical
  have h1 : ∀ a, (∑ b : β, ∑ c : γ, ∑ d : δ, if P a b c d then F a b c d else 0) =
      if a = a0 then ∑ c : γ, ∑ d : δ, if Q c d then F a0 b0 c d else 0 else 0 := fun a ↦ by
    by_cases ha : a = a0
    · subst ha; simp only [↓reduceIte]
      rw [Finset.sum_eq_single b0 (fun b _ hb ↦ by simp [hPQ, hb]) (by simp)]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
        by_cases hq : Q c d <;> simp [hPQ, hq]
    · simp [ha, hPQ]
  simp [h1]

private lemma sum_swap22 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (F : A → B → C → D → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ p : A × B, ∑ q : C × D, F p.1 p.2 q.1 q.2 := by simp_rw [Fintype.sum_prod_type]
  rw [h1, Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]

private lemma sum_ite_pair_collapse {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Prop) [Decidable P] (a₀ : α) (b₀ : β) (W : ℝ) :
    (∑ a : α, ∑ b : β, if P ∧ a = a₀ ∧ b = b₀ then W else 0) = if P then W else 0 := by
  by_cases hP : P <;> simp [hP, ite_and]

/-- Unnormalized belief at component cluster $v_C$ equals the product of the two incoming
messages from $\underline{f}_{W, X^{(0)}}$ and $f_{\hat{e}^{(C)}}$ (`eq:posteriorbeliefs`). -/
theorem rawClusterBelief_smallClusterFG_comp_eq_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (eHat : G.ConnectedComponent → G.edgeSet)
    (wMin : ℕ) (wMax : ℕ∞)
    (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax))
    (C : G.ConnectedComponent)
    (zv : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope (.inl C))) :
    rawClusterBelief (smallClusterFG G eHat) m (.inl C) zv =
      m (.inl ()) (.inl C) zv * m (.inr (.inr (eHat C))) (.inl C) zv := by
  classical
  have hfilt : (Finset.univ.filter fun f : SmallFactor V G ↦
      (smallClusterFG G eHat).adj f (.inl C)) = {.inl (), .inr (.inr (eHat C))} := by
    ext x; rcases x with ⟨⟨⟩⟩ | j | u <;> simp [eq_comm]
  rw [rawClusterBelief_apply, hfilt, Finset.prod_pair (by simp)]

/-- Unnormalized belief at dart cluster $v_{j \to i}$ equals the product of the two incoming
messages from $f_i$ and $f_{ij}$ (`eq:posteriorbeliefs`). -/
theorem rawClusterBelief_smallClusterFG_dart_eq_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (eHat : G.ConnectedComponent → G.edgeSet)
    (wMin : ℕ) (wMax : ℕ∞)
    (m : FactorMessage (smallClusterFG G eHat) (SmallState V G wMin wMax)) (e : G.Dart)
    (zv : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope (.inr e))) :
    rawClusterBelief (smallClusterFG G eHat) m (.inr e) zv =
      m (.inr (.inl e.snd)) (.inr e) zv * m (.inr (.inr ⟨e.edge, e.edge_mem⟩)) (.inr e) zv := by
  classical
  have hfilt : (Finset.univ.filter fun f : SmallFactor V G ↦
      (smallClusterFG G eHat).adj f (.inr e)) =
      {.inr (.inl e.snd), .inr (.inr ⟨e.edge, e.edge_mem⟩)} := by
    ext x; rcases x with ⟨⟨⟩⟩ | j | u <;> simp [eq_comm]
  rw [rawClusterBelief_apply, hfilt, Finset.prod_pair (by simp)]

section BeliefExactness
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {eHat : G.ConnectedComponent → G.edgeSet} {fW : ℕ → ℝ} (wMin : ℕ) (wMax : ℕ∞)
  {fX0 : (V → Finset CascadeProcess) → ℝ} {lam : G.Dart → CascadeProcess → Bool → ℝ}
  {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
  (xTilde : V → Finset CascadeProcess)

private lemma sum_globalFactorWeight_eq_sum_globalGamma (hG : HasNontrivialComponents G)
    [Fintype (∀ c : SmallCoord V G, SmallState V G wMin wMax c)]
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → SmallTime V)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)]
    (g : (∀ c : SmallCoord V G, SmallState V G wMin wMax c) → Prop) [DecidablePred g] :
    (∑ z : (∀ c : SmallCoord V G, SmallState V G wMin wMax c),
      if g z then globalFactorWeight (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) z else 0) =
      ∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if g ((smallGlobalCfgEquiv V G wMin wMax).symm (w, x0, t, s)) then
            globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0 := by
  classical
  rw [show (∑ z, if g z then globalFactorWeight (smallClusterFG G eHat)
        (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) z else 0) =
      ∑ p, if g ((smallGlobalCfgEquiv V G wMin wMax).symm p) then
        globalFactorWeight (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde)
          ((smallGlobalCfgEquiv V G wMin wMax).symm p) else 0 by
      convert ((smallGlobalCfgEquiv V G wMin wMax).symm.sum_comp _).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun x0 _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [globalFactorWeight_smallClusterFG_eq_globalGamma hG, smallGlobalCfgEquiv_symm_obsW,
    smallGlobalCfgEquiv_symm_initNode, smallGlobalCfgEquiv_symm_infTime,
    smallGlobalCfgEquiv_symm_relSign]

section ForestBeliefs
variable (hG : HasNontrivialComponents G) (hAcyc : G.IsAcyclic)
  (heHat : IsComponentEdgeChoice G eHat) (hfW : ∀ w, 0 ≤ fW w) (hfX0 : ∀ x0, 0 ≤ fX0 x0)
  (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1) (hfObs : ∀ i x y, 0 ≤ fObs i x y)
  [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → SmallTime V)]
  [Fintype (G.Dart → CascadeProcess → Fin 2)]
  (hZ : 0 < ∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
    ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
      globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s)
include hG hAcyc heHat hfW hfX0 hlam hfObs hZ

private lemma clusterBelief_smallClusterFG_aux
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k) (v : SmallVar V G)
    (zv : ScopedCfg (SmallState V G wMin wMax) ((smallClusterFG G eHat).varScope v))
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (Q : (V → CascadeProcess → SmallTime V) → (G.Dart → CascadeProcess → Fin 2) → Prop)
    [∀ t s, Decidable (Q t s)]
    (hcond : ∀ w' x0' t' s', (restrictCfg ((smallClusterFG G eHat).varScope v)
      ((smallGlobalCfgEquiv V G wMin wMax).symm (w', x0', t', s')) = zv) ↔
      (w' = w ∧ x0' = x0 ∧ Q t' s')) :
    clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        v zv =
      (∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
        if Q t s then globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0) /
      (∑ w' : SmallObsTime V wMin wMax, ∑ x0' : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t s) := by
  classical
  have hZeq : (∑ z, globalFactorWeight (smallClusterFG G eHat)
      (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde) z) =
      ∑ w', ∑ x0', ∑ t', ∑ s', globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t' s' := by
    simpa only [↓reduceIte] using sum_globalFactorWeight_eq_sum_globalGamma wMin wMax xTilde hG
      (eHat := eHat) (fW := fW) (fX0 := fX0) (lam := lam) (fObs := fObs) (fun _ ↦ True)
  rw [clusterBelief_iterate_sumProductFactorStep_eq
    ((isTree_smallClusterFG_iff_isAcyclic hG heHat).mpr hAcyc)
    (hasRunningIntersection_smallClusterFG hG heHat) (varScope_cover_smallClusterFG hG eHat)
    (smallFactorPotential_nonneg G eHat hfW wMin wMax hfX0 hlam hfObs xTilde) (hZeq ▸ hZ) hk v zv,
    hZeq, sum_globalFactorWeight_eq_sum_globalGamma wMin wMax xTilde hG (eHat := eHat)
      (fW := fW) (fX0 := fX0) (lam := lam) (fObs := fObs),
    sum_ite_wx0_collapse w x0 _ Q hcond]

/-- Exact finite-step recovery of the `(w, x^{(0)})` posterior belief at $v_C$ when $G$ is acyclic
(`Sections/inference_1.tex:129`, `eq:posteriorbeliefs`). -/
theorem clusterBelief_smallClusterFG_comp_eq
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (C : G.ConnectedComponent) (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess) :
    clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) =
      (∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
        globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s) /
      (∑ w' : SmallObsTime V wMin wMax, ∑ x0' : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t s) := by
  simpa only [↓reduceIte] using clusterBelief_smallClusterFG_aux wMin wMax xTilde hG hAcyc heHat
    hfW hfX0 hlam hfObs hZ hk (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) w x0
    (fun _ _ ↦ True) fun w' x0' t' s' ↦ by
      simp [(compScopeEquiv G eHat wMin wMax C).eq_symm_apply]

/-- Exact finite-step recovery of the `(w, x^{(0)}, t_i, s_{j \to i})` belief at $v_{j \to i}$
when $G$ is acyclic (`Sections/inference_1.tex:129`, `eq:posteriorbeliefs`). -/
theorem clusterBelief_smallClusterFG_dart_eq
    {k : ℕ} (hk : (smallClusterFG G eHat).toSimpleGraph.diam ≤ k) (e : G.Dart)
    (w : SmallObsTime V wMin wMax) (x0 : V → Finset CascadeProcess)
    (ti : CascadeProcess → SmallTime V) (se : CascadeProcess → Fin 2) :
    clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se)) =
      (∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
        if t e.snd = ti ∧ s e = se then
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0) /
      (∑ w' : SmallObsTime V wMin wMax, ∑ x0' : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t s) := by
  classical
  exact clusterBelief_smallClusterFG_aux wMin wMax xTilde hG hAcyc heHat hfW hfX0 hlam hfObs hZ
    (le_trans (by omega) hk) (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm (w, x0, ti, se))
    w x0 (fun t' s' ↦ t' e.snd = ti ∧ s' e = se) fun w' x0' t' s' ↦ by
      simp [(dartScopeEquiv G eHat wMin wMax e).eq_symm_apply]

/-- Exact finite-step recovery of the initial-state posterior marginal $q_{x^{(0)}}$ by
summing the component-cluster belief at $v_C$ over $w$ (`eq:posteriorbeliefs`). -/
theorem marginal_clusterBelief_smallClusterFG_init_eq
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (C : G.ConnectedComponent) (x0 : V → Finset CascadeProcess) :
    (∑ w : SmallObsTime V wMin wMax,
      clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0))) =
      (∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
        ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s) /
      (∑ w' : SmallObsTime V wMin wMax, ∑ x0' : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t s) := by
  simp_rw [clusterBelief_smallClusterFG_comp_eq wMin wMax xTilde hG hAcyc heHat hfW hfX0 hlam
    hfObs hZ hk C, ← Finset.sum_div]

/-- Exact finite-step recovery of the single-node initial-state marginal $q_{x_i^{(0)}}$ by
summing the component-cluster belief at $v_C$ over $w$ and $x^{(0)}$ with $x^{(0)}_i = x_i^{(0)}$
(`eq:posteriorbeliefs`). -/
theorem marginal_clusterBelief_smallClusterFG_nodeInit_eq
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (C : G.ConnectedComponent) (i : V) (x0i : Finset CascadeProcess) :
    (∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then ∑ w : SmallObsTime V wMin wMax,
      clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) else 0) =
      (∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then
        ∑ w : SmallObsTime V wMin wMax, ∑ t : V → CascadeProcess → SmallTime V,
          ∑ s : G.Dart → CascadeProcess → Fin 2,
            globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0) /
      (∑ w' : SmallObsTime V wMin wMax, ∑ x0' : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t s) := by
  simp_rw [marginal_clusterBelief_smallClusterFG_init_eq wMin wMax xTilde hG hAcyc heHat hfW hfX0
    hlam hfObs hZ hk C]
  refine (Finset.sum_congr rfl fun x0 _ ↦ ?_).trans (Finset.sum_div ..).symm
  split_ifs <;> simp

/-- Exact finite-step recovery of the single-process infection-time posterior marginal $q_{t_i^I}$
by marginalizing the dart-cluster belief at any incoming dart $e$ with $e.\mathrm{snd} = i$ over
`(w, x^{(0)}, t_i^{I.other}, s_{j \to i})` (`eq:posteriorbeliefs`). -/
theorem marginal_clusterBelief_smallClusterFG_dart_eq
    {k : ℕ} (hk : (smallClusterFG G eHat).toSimpleGraph.diam ≤ k)
    {i : V} {e : G.Dart} (he : e.snd = i) (I : CascadeProcess) (tau : SmallTime V) :
    (∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
      ∑ tOther : SmallTime V, ∑ se : CascadeProcess → Fin 2,
        clusterBelief (smallClusterFG G eHat)
          ((sumProductFactorStep (smallClusterFG G eHat)
            (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
          (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm
            (w, x0, (fun J ↦ if J = I then tau else tOther), se))) =
      (∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          if t i I = tau then globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0) /
      (∑ w' : SmallObsTime V wMin wMax, ∑ x0' : V → Finset CascadeProcess,
        ∑ t' : V → CascadeProcess → SmallTime V, ∑ s' : G.Dart → CascadeProcess → Fin 2,
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w' x0' t' s') := by
  classical
  simp_rw [clusterBelief_smallClusterFG_dart_eq wMin wMax xTilde hG hAcyc heHat hfW hfX0 hlam
    hfObs hZ hk e, ← Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x0 _ ↦ ?_
  have hin (tO : SmallTime V) (se : CascadeProcess → Fin 2) :
      (∑ t, ∑ s, if t e.snd = (fun J ↦ if J = I then tau else tO) ∧ s e = se then
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0) =
      ∑ t, ∑ s, if t i I = tau ∧ tO = t e.snd I.other ∧ se = s e then
          globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ if_congr ?_ rfl rfl
    subst he; refine ⟨fun ⟨ht, hs⟩ ↦ ⟨by simpa using congrFun ht I,
      by simpa using (congrFun ht I.other).symm, hs.symm⟩, fun ⟨hI, hO, hs⟩ ↦ ⟨funext fun J ↦ ?_,
      hs.symm⟩⟩
    by_cases hJI : J = I
    · subst hJI; simp [hI]
    · have hJO : I.other = J := by cases J <;> cases I <;> first | exact absurd rfl hJI | simp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hJI, ← hJO, hO]
  simp_rw [hin]; rw [sum_swap22]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦
    sum_ite_pair_collapse (t i I = tau) (t e.snd I.other) (s e) _

end ForestBeliefs
end BeliefExactness

section MeasureBridges
open MeasureTheory
variable {V : Type*} [Fintype V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (hG : HasNontrivialComponents G) (hAcyc : G.IsAcyclic)
  {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsComponentEdgeChoice G eHat)
  (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ) {wMin : ℕ} {wMax : ℕ∞}
  (hPW : ∀ w : ℕ, (w < wMin ∨ wMax < (w : ℕ∞)) → P_W w = 0)
  (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
  (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
  (fW : ℕ → ℝ) (hfW : ∀ u, fW u = (P_W u).toReal)
  (fX0 : (V → Finset CascadeProcess) → ℝ) (hfX0 : ∀ x0, fX0 x0 = (P_X0 x0).toReal)
  (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
  (hfObs : ∀ j y x, fObs j y x = (P_obs j x y).toReal)
  (xTilde : V → Finset CascadeProcess)
  (hobs : diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde) ≠ 0)

omit [Nonempty V] [DecidableRel G.Adj] in
include hG hPW hlam hfW hfX0 hfObs hobs in
private lemma obsEvent_globalGamma_pos
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → SmallTime V)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)] :
    0 < ∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
      ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
        globalGamma G fW wMin wMax fX0 lam fObs xTilde w x0 t s := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  have hfW_eq : fW = fun u ↦ (P_W u).toReal := funext hfW
  have hfX0_eq : fX0 = fun x0 ↦ (P_X0 x0).toReal := funext hfX0
  have hfObs_eq : fObs = fun j y x ↦ (P_obs j x y).toReal := by ext j y x; exact hfObs j y x
  subst hfW_eq hfX0_eq hfObs_eq
  have hsum : (diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent xTilde)).toReal =
      ∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal) lam
            (fun i y x ↦ (P_obs i x y).toReal) xTilde w x0 t s := by
    rw [toReal_diffusionMeasure_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs xTilde,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦
      Finset.sum_congr (congrArg (@Finset.univ (V → Finset CascadeProcess))
        (Subsingleton.elim _ _)) fun x0 _ ↦
          Finset.sum_congr (congrArg (@Finset.univ (V → CascadeProcess → SmallTime V))
            (Subsingleton.elim _ _)) fun t _ ↦
              Finset.sum_congr (congrArg (@Finset.univ (G.Dart → CascadeProcess → Fin 2))
                (Subsingleton.elim _ _)) fun s _ ↦ rfl
  rw [← hsum]; exact ENNReal.toReal_pos hobs (measure_ne_top _ _)

omit [Nonempty V] [DecidableRel G.Adj] in
include hG hPW hlam hfW hfX0 hfObs hobs in
private lemma obsEvent_globalGamma_pos_subst
    [Fintype (V → Finset CascadeProcess)] [Fintype (V → CascadeProcess → SmallTime V)]
    [Fintype (G.Dart → CascadeProcess → Fin 2)] :
    fW = (fun u ↦ (P_W u).toReal) ∧ fX0 = (fun x0 ↦ (P_X0 x0).toReal) ∧
      fObs = (fun j y x ↦ (P_obs j x y).toReal) ∧
      0 < ∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
        ∑ t : V → CascadeProcess → SmallTime V, ∑ s : G.Dart → CascadeProcess → Fin 2,
          globalGamma G (fun u ↦ (P_W u).toReal) wMin wMax (fun x ↦ (P_X0 x).toReal) lam
            (fun j y x ↦ (P_obs j x y).toReal) xTilde w x0 t s := by
  refine ⟨funext hfW, funext hfX0, funext fun j ↦ funext fun y ↦ funext (hfObs j y), ?_⟩
  exact obsEvent_globalGamma_pos hG P_X0 P_W hPW lam hlam P_obs
    (fun u ↦ (P_W u).toReal) (fun _ ↦ rfl) (fun x ↦ (P_X0 x).toReal) (fun _ ↦ rfl)
    (fun j y x ↦ (P_obs j x y).toReal) (fun _ _ _ ↦ rfl) xTilde hobs

include hG hAcyc heHat hPW hlam hfW hfX0 hfObs hobs in
/-- Direct measure-bridge theorem connecting the marginalized component-cluster belief at $v_C$
to the exact posterior $\mathbb{P}(X^{(0)} = x^{(0)} \mid \mathcal{O}_n)$
(`eq:posteriorbeliefs`, `eq:argmaxpx0`). -/
theorem marginal_clusterBelief_smallClusterFG_init_eq_cond_diffusionMeasure
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (C : G.ConnectedComponent) (x0 : V → Finset CascadeProcess) :
    (∑ w : SmallObsTime V wMin wMax,
      clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0))) =
      (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init = x0}).toReal := by
  classical
  obtain ⟨rfl, rfl, rfl, hZpos⟩ := obsEvent_globalGamma_pos_subst hG P_X0 P_W hPW lam hlam P_obs
    fW hfW fX0 hfX0 fObs hfObs xTilde hobs
  rw [marginal_clusterBelief_smallClusterFG_init_eq wMin wMax xTilde hG hAcyc heHat
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hlam
      (fun _ _ _ ↦ ENNReal.toReal_nonneg) hZpos hk C x0,
    cond_diffusionMeasure_init_eq_div_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs x0 xTilde,
    toReal_diffusionMeasure_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs xTilde]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (SmallObsTime V wMin wMax)))]

include hG hAcyc heHat hPW hlam hfW hfX0 hfObs hobs in
/-- Direct measure-bridge theorem connecting the marginalized component-cluster belief at $v_C$
to the single-node posterior $\mathbb{P}(X_i^{(0)} = x_i^{(0)} \mid \mathcal{O}_n)$
(`eq:posteriorbeliefs`, `eq:argmaxpxi0`). -/
theorem marginal_clusterBelief_smallClusterFG_nodeInit_eq_cond_diffusionMeasure
    [Fintype (V → Finset CascadeProcess)]
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (C : G.ConnectedComponent) (i : V) (x0i : Finset CascadeProcess) :
    (∑ x0 : V → Finset CascadeProcess, if x0 i = x0i then ∑ w : SmallObsTime V wMin wMax,
      clusterBelief (smallClusterFG G eHat)
        ((sumProductFactorStep (smallClusterFG G eHat)
          (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
        (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0)) else 0) =
      (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init i = x0i}).toReal := by
  classical
  obtain ⟨rfl, rfl, rfl, hZpos⟩ := obsEvent_globalGamma_pos_subst hG P_X0 P_W hPW lam hlam P_obs
    fW hfW fX0 hfX0 fObs hfObs xTilde hobs
  rw [marginal_clusterBelief_smallClusterFG_nodeInit_eq wMin wMax xTilde hG hAcyc heHat
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hlam
      (fun _ _ _ ↦ ENNReal.toReal_nonneg) hZpos hk C i x0i,
    cond_diffusionMeasure_nodeInit_eq_div_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs
      xTilde i x0i,
    toReal_diffusionMeasure_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs xTilde]
  congr 1
  · convert rfl
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (SmallObsTime V wMin wMax)))]
    convert rfl

include hG hAcyc heHat hPW hlam hfW hfX0 hfObs hobs in
/-- Direct measure-bridge theorem connecting the marginalized dart-cluster belief at $v_{j \to i}$
to the single-process infection-time posterior $\mathbb{P}(T_i^I = \tau \mid \mathcal{O}_n)$
(`eq:posteriorbeliefs`, `eq:argmaxptii`). -/
theorem marginal_clusterBelief_smallClusterFG_dart_eq_cond_diffusionMeasure
    [Fintype (V → Finset CascadeProcess)]
    {k : ℕ} (hk : (smallClusterFG G eHat).toSimpleGraph.diam ≤ k)
    {i : V} {e : G.Dart} (he : e.snd = i) (I : CascadeProcess) (tau : SmallTime V) :
    (∑ w : SmallObsTime V wMin wMax, ∑ x0 : V → Finset CascadeProcess,
      ∑ tOther : SmallTime V, ∑ se : CascadeProcess → Fin 2,
        clusterBelief (smallClusterFG G eHat)
          ((sumProductFactorStep (smallClusterFG G eHat)
            (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
          (.inr e) ((dartScopeEquiv G eHat wMin wMax e).symm
            (w, x0, (fun J ↦ if J = I then tau else tOther), se))) =
      (ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | infectionTime G ω.init ω.delays i I = tau.toENat}).toReal := by
  classical
  obtain ⟨rfl, rfl, rfl, hZpos⟩ := obsEvent_globalGamma_pos_subst hG P_X0 P_W hPW lam hlam P_obs
    fW hfW fX0 hfX0 fObs hfObs xTilde hobs
  rw [marginal_clusterBelief_smallClusterFG_dart_eq wMin wMax xTilde hG hAcyc heHat
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hlam
      (fun _ _ _ ↦ ENNReal.toReal_nonneg) hZpos hk he I tau,
    cond_diffusionMeasure_infectionTime_eq_div_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs
      xTilde i I tau,
    toReal_diffusionMeasure_obsEvent_eq_sum_globalGamma hG P_X0 P_W hPW lam hlam P_obs xTilde]
  congr 1
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (SmallObsTime V wMin wMax)))]
    convert rfl
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (SmallObsTime V wMin wMax)))]
    convert rfl

include hG hAcyc heHat hPW hlam hfW hfX0 hfObs hobs in
/-- **Algorithm 1 MAP optimality (`alg:sumproductbp`, `eq:argmaxpx0`)**: on an acyclic network `G`,
any maximizer `xHat0` of the Algorithm 1 marginal $q_{x^{(0)}}$ at step
`k ≥ (diam G_Γ + 1) / 2` maximizes the exact posterior $\mathbb{P}(X^{(0)} = x^{(0)} \mid
\mathcal{O}_n)$ over `V → Finset CascadeProcess` (and in particular over the prior support
`{x0 | 0 < P_X0 x0}`). -/
theorem algorithm1_argmax_eq_posterior_argmax
    {k : ℕ} (hk : ((smallClusterFG G eHat).toSimpleGraph.diam + 1) / 2 ≤ k)
    (C : G.ConnectedComponent) (xHat0 : V → Finset CascadeProcess)
    (hmax : ∀ x0 : V → Finset CascadeProcess,
      (∑ w : SmallObsTime V wMin wMax,
        clusterBelief (smallClusterFG G eHat)
          ((sumProductFactorStep (smallClusterFG G eHat)
            (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
          (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, x0))) ≤
      (∑ w : SmallObsTime V wMin wMax,
        clusterBelief (smallClusterFG G eHat)
          ((sumProductFactorStep (smallClusterFG G eHat)
            (smallFactorPotential G eHat fW wMin wMax fX0 lam fObs xTilde))^[k] unitFactorMessage)
          (.inl C) ((compScopeEquiv G eHat wMin wMax C).symm (w, xHat0))))
    (x0 : V → Finset CascadeProcess) :
    ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init = x0} ≤
      ProbabilityTheory.cond (diffusionMeasure G P_X0 P_W lam hlam P_obs)
        (obsEvent xTilde) {ω | ω.init = xHat0} := by
  have hle := hmax x0
  rw [marginal_clusterBelief_smallClusterFG_init_eq_cond_diffusionMeasure hG hAcyc heHat P_X0 P_W
      hPW lam hlam P_obs fW hfW fX0 hfX0 fObs hfObs xTilde hobs hk C x0,
    marginal_clusterBelief_smallClusterFG_init_eq_cond_diffusionMeasure hG hAcyc heHat P_X0 P_W
      hPW lam hlam P_obs fW hfW fX0 hfX0 fObs hfObs xTilde hobs hk C xHat0] at hle
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hle

end MeasureBridges

end

end Papers.arxiv_2310_19138
