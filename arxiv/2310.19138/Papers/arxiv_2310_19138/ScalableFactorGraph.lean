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
# Scalable Clustered Factor-Graph Representation $G_{\Gamma'}$ and Tree Equivalence

This module formalizes the clustered factor-graph architecture $G_{\Gamma'}$ from Section V-C/D
(`Sections/inference_2.tex`) of Khan, Mu, Moharrami, and Subramanian (`arXiv:2310.19138v1`)
under standard Lean axioms:

1. **Representative Component Edges & Atomic Space**: `IsScalableEdgeChoice`,
   `HasNontrivialComponents.exists_isScalableEdgeChoice`, `ScalableCoord`, `ScalableState`, and
   `scalableGlobalCfgEquiv`.
2. **Clustered Factor Graph $G_{\Gamma'}$ (`eq:gbiggamma_2`) & Potential (`eq:biggamma_2`,
   `eq:fiandfij_2`)**: `ScalableVar`, `ScalableFactor`, `scalableClusterFG`, scope equivalences
   (`scalableCompScopeEquiv`, `scalableInitScopeEquiv`, `scalableDartScopeEquiv`),
   `scalableRawFactor`, `scalableFactorPotential`, and
   `globalFactorWeight_scalableClusterFG_eq_globalGammaPrime`.
3. **Topological and Junction-Tree Theorems**: `connected_scalableClusterFG`,
   `hasRunningIntersection_scalableClusterFG`, `varScope_cover_scalableClusterFG`, and
   `isTree_scalableClusterFG_iff_isAcyclic`.
-/

namespace Papers.arxiv_2310_19138

open ProbabilityTheory SimpleGraph

public section

/-! ### 1. Representative Component Edges and Atomic Coordinate Space -/

/-- Choice of one representative undirected edge `eHat C ∈ E_C` in each connected component `C`. -/
def IsScalableEdgeChoice {V : Type*} (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) : Prop :=
  ∀ C : G.ConnectedComponent, ∃ i j : V, ∃ hij : G.Adj i j,
    eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C

/-- Unapplied definitional equality for `IsScalableEdgeChoice`. -/
theorem isScalableEdgeChoice_def {V : Type*} (G : SimpleGraph V) :
    IsScalableEdgeChoice G = fun eHat ↦ ∀ C : G.ConnectedComponent,
      ∃ i j : V, ∃ hij : G.Adj i j,
        eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C := by rfl

/-- Pointwise characterization of `IsScalableEdgeChoice`. -/
@[simp] theorem isScalableEdgeChoice_iff {V : Type*} {G : SimpleGraph V}
    {eHat : G.ConnectedComponent → G.edgeSet} :
    IsScalableEdgeChoice G eHat ↔ ∀ C : G.ConnectedComponent,
      ∃ i j : V, ∃ hij : G.Adj i j,
        eHat C = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C := Iff.rfl

/-- Every finite graph with `HasNontrivialComponents` admits a component-edge choice `eHat`. -/
theorem HasNontrivialComponents.exists_isScalableEdgeChoice {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : HasNontrivialComponents G) :
    ∃ eHat : G.ConnectedComponent → G.edgeSet, IsScalableEdgeChoice G eHat := by
  have hex : ∀ C : G.ConnectedComponent, ∃ u : G.edgeSet, ∃ i j : V, ∃ hij : G.Adj i j,
      u = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ ∧ G.connectedComponentMk i = C := fun C ↦ by
    obtain ⟨i, rfl⟩ := C.exists_rep; obtain ⟨j, hij⟩ := h.exists_adj i
    exact ⟨⟨s(i, j), G.mem_edgeSet.mpr hij⟩, i, j, hij, rfl, rfl⟩
  exact ⟨fun C ↦ Classical.choose (hex C), fun C ↦ Classical.choose_spec (hex C)⟩

/-- Any representative component-edge choice `eHat` is injective. -/
theorem IsScalableEdgeChoice.injective {V : Type*} {G : SimpleGraph V}
    {eHat : G.ConnectedComponent → G.edgeSet} (h : IsScalableEdgeChoice G eHat) :
    Function.Injective eHat := by
  intro C₁ C₂ heq
  obtain ⟨i₁, j₁, hij₁, h₁, rfl⟩ := h C₁; obtain ⟨i₂, j₂, hij₂, h₂, rfl⟩ := h C₂
  have hs : s(i₁, j₁) = s(i₂, j₂) := congrArg Subtype.val (h₁.symm.trans (heq.trans h₂))
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact ConnectedComponent.eq.mpr hij₁.reachable

/-- The connected component of `G` containing an undirected edge `u : G.edgeSet`. -/
def scalableEdgeComponent {V : Type*} (G : SimpleGraph V) (u : G.edgeSet) :
    G.ConnectedComponent := (G.edgeSetEquivSigmaConnectedComponent u).1

/-- Unapplied definitional equality for `scalableEdgeComponent`. -/
theorem scalableEdgeComponent_def {V : Type*} (G : SimpleGraph V) :
    scalableEdgeComponent G = fun u ↦ (G.edgeSetEquivSigmaConnectedComponent u).1 := by rfl

/-- Evaluation of `scalableEdgeComponent` on an explicit edge `s(i, j)`. -/
@[simp] theorem scalableEdgeComponent_mk {V : Type*} (G : SimpleGraph V) {i j : V}
    (hij : G.Adj i j) :
    scalableEdgeComponent G ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ = G.connectedComponentMk i := by rfl

/-- Evaluation of `scalableEdgeComponent` on the undirected edge of a dart `e : G.Dart`. -/
@[simp] theorem scalableEdgeComponent_dart {V : Type*} (G : SimpleGraph V) (e : G.Dart) :
    scalableEdgeComponent G ⟨e.edge, e.edge_mem⟩ = G.connectedComponentMk e.fst := by
  rcases e with ⟨⟨i, j⟩, hij⟩; rfl

/-- Under `IsScalableEdgeChoice G eHat`, `eHat C = u` implies `C = scalableEdgeComponent G u`. -/
theorem IsScalableEdgeChoice.eq_scalableEdgeComponent_of_eq {V : Type*} {G : SimpleGraph V}
    {eHat : G.ConnectedComponent → G.edgeSet} (h : IsScalableEdgeChoice G eHat)
    {C : G.ConnectedComponent} {u : G.edgeSet} (hu : eHat C = u) :
    C = scalableEdgeComponent G u := by
  obtain ⟨i, j, hij, heC, rfl⟩ := h C; rw [← hu, heC, scalableEdgeComponent_mk G hij]

/-- Atomic variable coordinates of $\Gamma'$: observation time `obsW`, node initial states
`initNode u`, node-process infection times `infTime i I`, and directed signs `relSign e I`. -/
inductive ScalableCoord (V : Type*) (G : SimpleGraph V) : Type _
  | obsW : ScalableCoord V G
  | initNode (u : V) : ScalableCoord V G
  | infTime (i : V) (I : CascadeProcess) : ScalableCoord V G
  | relSign (e : G.Dart) (I : CascadeProcess) : ScalableCoord V G

/-- Canonical decomposition equivalence for `ScalableCoord V G`. -/
def scalableCoordEquiv (V : Type*) (G : SimpleGraph V) :
    ScalableCoord V G ≃ Unit ⊕ V ⊕ (V × CascadeProcess) ⊕ (G.Dart × CascadeProcess) where
  toFun
    | .obsW => .inl () | .initNode u => .inr (.inl u)
    | .infTime i I => .inr (.inr (.inl (i, I))) | .relSign e I => .inr (.inr (.inr (e, I)))
  invFun
    | .inl () => .obsW | .inr (.inl u) => .initNode u
    | .inr (.inr (.inl (i, I))) => .infTime i I | .inr (.inr (.inr (e, I))) => .relSign e I
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with ⟨⟩ | u | ⟨i, I⟩ | ⟨e, I⟩ <;> rfl

instance instDecidableEqScalableCoord {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (ScalableCoord V G) := (scalableCoordEquiv V G).decidableEq

instance instFintypeScalableCoord {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (ScalableCoord V G) := Fintype.ofEquiv _ (scalableCoordEquiv V G).symm

/-- Coordinate state spaces for the scalable global function $\Gamma'$ at truncation `T_max`. -/
abbrev ScalableState (V : Type*) (G : SimpleGraph V) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) :
    ScalableCoord V G → Type _
  | .obsW => TruncObsTime wMin wMax T_max
  | .initNode _ => Finset CascadeProcess
  | .infTime _ _ => TruncTime T_max
  | .relSign _ _ => Fin 2

theorem ScalableState_obsW (V : Type*) (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) :
    ScalableState V G wMin wMax T_max .obsW = TruncObsTime wMin wMax T_max := rfl
theorem ScalableState_initNode (V : Type*) (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) (u : V) :
    ScalableState V G wMin wMax T_max (.initNode u) = Finset CascadeProcess := rfl
theorem ScalableState_infTime (V : Type*) (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) (i : V) (I : CascadeProcess) :
    ScalableState V G wMin wMax T_max (.infTime i I) = TruncTime T_max := rfl
theorem ScalableState_relSign (V : Type*) (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) (e : G.Dart) (I : CascadeProcess) :
    ScalableState V G wMin wMax T_max (.relSign e I) = Fin 2 := rfl

instance instFintypeScalableState {V : Type*} (G : SimpleGraph V) (wMin : ℕ) (wMax : ℕ∞)
    (T_max : ℕ) : ∀ c : ScalableCoord V G, Fintype (ScalableState V G wMin wMax T_max c)
  | .obsW => inferInstanceAs (Fintype (TruncObsTime wMin wMax T_max))
  | .initNode _ => inferInstanceAs (Fintype (Finset CascadeProcess))
  | .infTime _ _ => inferInstanceAs (Fintype (TruncTime T_max))
  | .relSign _ _ => inferInstanceAs (Fintype (Fin 2))

instance instNonemptyScalableState {V : Type*} (G : SimpleGraph V) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) :
    ∀ c : ScalableCoord V G, Nonempty (ScalableState V G wMin wMax T_max c)
  | .obsW => ⟨none⟩ | .initNode _ => ⟨∅⟩ | .infTime _ _ => ⟨none⟩ | .relSign _ _ => ⟨0⟩

/-- Equivalence between global configurations `(∀ c, ScalableState V G wMin wMax T_max c)` and
tuples `(w, x0, t, s)` of `globalGammaPrime`. -/
def scalableGlobalCfgEquiv (V : Type*) (G : SimpleGraph V) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) :
    (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) ≃
      TruncObsTime wMin wMax T_max × (V → Finset CascadeProcess) ×
        (V → CascadeProcess → TruncTime T_max) × (G.Dart → CascadeProcess → Fin 2) where
  toFun z :=
    (z .obsW, fun u ↦ z (.initNode u), fun i I ↦ z (.infTime i I), fun e I ↦ z (.relSign e I))
  invFun
    | (w, _, _, _), .obsW => w | (_, x0, _, _), .initNode u => x0 u
    | (_, _, t, _), .infTime i I => t i I | (_, _, _, s), .relSign e I => s e I
  left_inv z := by ext c; cases c <;> rfl
  right_inv p := by rcases p with ⟨w, x0, t, s⟩; rfl

section ScalableGlobalCfgSimp
variable {V : Type*} {G : SimpleGraph V} {wMin : ℕ} {wMax : ℕ∞} {T_max : ℕ}
  (w : TruncObsTime wMin wMax T_max) (x0 : V → Finset CascadeProcess)
  (t : V → CascadeProcess → TruncTime T_max) (s : G.Dart → CascadeProcess → Fin 2)
@[simp] theorem scalableGlobalCfgEquiv_apply
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableGlobalCfgEquiv V G wMin wMax T_max z = (z .obsW, fun u ↦ z (.initNode u),
      fun i I ↦ z (.infTime i I), fun e I ↦ z (.relSign e I)) := by
  dsimp only [scalableGlobalCfgEquiv]; rfl
@[simp] theorem scalableGlobalCfgEquiv_symm_obsW :
    (scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, x0, t, s) .obsW = w := by
  dsimp only [scalableGlobalCfgEquiv]; rfl
@[simp] theorem scalableGlobalCfgEquiv_symm_initNode (u : V) :
    (scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, x0, t, s) (.initNode u) = x0 u := by
  dsimp only [scalableGlobalCfgEquiv]; rfl
@[simp] theorem scalableGlobalCfgEquiv_symm_infTime (i : V) (I : CascadeProcess) :
    (scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, x0, t, s) (.infTime i I) = t i I := by
  dsimp only [scalableGlobalCfgEquiv]; rfl
@[simp] theorem scalableGlobalCfgEquiv_symm_relSign (e : G.Dart) (I : CascadeProcess) :
    (scalableGlobalCfgEquiv V G wMin wMax T_max).symm (w, x0, t, s) (.relSign e I) = s e I := by
  dsimp only [scalableGlobalCfgEquiv]; rfl
end ScalableGlobalCfgSimp

/-! ### 2. Clustered Factor Graph $G_{\Gamma'}$ and Global Potential Factorization -/

/-- Variable-cluster node index type $V_{\Gamma', 1} = \{v'_C\} \oplus \{v'_i\} \oplus
\{v'_{j \to i}\}$. -/
abbrev ScalableVar (V : Type*) (G : SimpleGraph V) : Type _ :=
  G.ConnectedComponent ⊕ V ⊕ G.Dart

/-- Factor-node index type $V_{\Gamma', 2} = \{f'_W\} \oplus \{f'_i\} \oplus \{f'_{ij}\}$. -/
abbrev ScalableFactor (V : Type*) (G : SimpleGraph V) : Type _ := Unit ⊕ V ⊕ G.edgeSet

/-- Scope membership for component clusters $v'_C$, carrying only `obsW`. -/
def inScalableCompScope {V : Type*} {G : SimpleGraph V} : ScalableCoord V G → Prop
  | .obsW => True | .initNode _ | .infTime _ _ | .relSign _ _ => False

/-- Scope membership for initial-state leaf clusters $v'_i$, carrying only `initNode i`. -/
def inScalableInitScope {V : Type*} {G : SimpleGraph V} (i : V) : ScalableCoord V G → Prop
  | .initNode u => u = i | .obsW | .infTime _ _ | .relSign _ _ => False

/-- Scope membership for dart clusters $v'_{j \to i}$ (`e.fst = j`, `e.snd = i`), carrying
`obsW`, `infTime e.snd I`, and `relSign e I`. -/
def inScalableDartScope {V : Type*} {G : SimpleGraph V} (e : G.Dart) : ScalableCoord V G → Prop
  | .obsW => True | .initNode _ => False | .infTime i _ => i = e.snd | .relSign d _ => d = e

/-- Clustered bipartite factor graph $G_{\Gamma'}$ (`eq:gbiggamma_2`). -/
def scalableClusterFG {V : Type*} (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet) :
    ClusterFactorGraph (ScalableCoord V G) (ScalableVar V G) (ScalableFactor V G) where
  adj
    | .inl (), .inl _ => True
    | .inl (), .inr _ | .inr (.inl _), .inl _ | .inr (.inr _), .inr (.inl _) => False
    | .inr (.inl i), .inr (.inl u) => u = i
    | .inr (.inl i), .inr (.inr e) => e.snd = i
    | .inr (.inr u), .inl C => eHat C = u
    | .inr (.inr u), .inr (.inr e) => (⟨e.edge, e.edge_mem⟩ : G.edgeSet) = u
  varScope
    | .inl _ => {c | inScalableCompScope c}
    | .inr (.inl i) => {c | inScalableInitScope i c}
    | .inr (.inr e) => {c | inScalableDartScope e c}

section ScalableClusterFGSimp
variable {V : Type*} (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
@[simp] theorem scalableClusterFG_adj_prior_inl (C : G.ConnectedComponent) :
    (scalableClusterFG G eHat).adj (.inl ()) (.inl C) := trivial
@[simp] theorem not_scalableClusterFG_adj_prior_inr (v : V ⊕ G.Dart) :
    ¬ (scalableClusterFG G eHat).adj (.inl ()) (.inr v) := id
@[simp] theorem not_scalableClusterFG_adj_node_inl (i : V) (C : G.ConnectedComponent) :
    ¬ (scalableClusterFG G eHat).adj (.inr (.inl i)) (.inl C) := id
@[simp] theorem scalableClusterFG_adj_node_init (i u : V) :
    (scalableClusterFG G eHat).adj (.inr (.inl i)) (.inr (.inl u)) ↔ u = i := Iff.rfl
@[simp] theorem scalableClusterFG_adj_node_dart (i : V) (e : G.Dart) :
    (scalableClusterFG G eHat).adj (.inr (.inl i)) (.inr (.inr e)) ↔ e.snd = i := Iff.rfl
@[simp] theorem scalableClusterFG_adj_edge_inl (u : G.edgeSet) (C : G.ConnectedComponent) :
    (scalableClusterFG G eHat).adj (.inr (.inr u)) (.inl C) ↔ eHat C = u := Iff.rfl
@[simp] theorem not_scalableClusterFG_adj_edge_init (u : G.edgeSet) (i : V) :
    ¬ (scalableClusterFG G eHat).adj (.inr (.inr u)) (.inr (.inl i)) := id
@[simp] theorem scalableClusterFG_adj_edge_dart (u : G.edgeSet) (e : G.Dart) :
    (scalableClusterFG G eHat).adj (.inr (.inr u)) (.inr (.inr e)) ↔
      (⟨e.edge, e.edge_mem⟩ : G.edgeSet) = u := Iff.rfl
@[simp] theorem mem_varScope_scalableClusterFG_comp_obsW (C : G.ConnectedComponent) :
    ScalableCoord.obsW ∈ (scalableClusterFG G eHat).varScope (.inl C) := trivial
@[simp] theorem not_mem_varScope_scalableClusterFG_comp_initNode (C : G.ConnectedComponent)
    (u : V) : ScalableCoord.initNode u ∉ (scalableClusterFG G eHat).varScope (.inl C) := id
@[simp] theorem not_mem_varScope_scalableClusterFG_comp_infTime (C : G.ConnectedComponent)
    (i : V) (I : CascadeProcess) :
    ScalableCoord.infTime i I ∉ (scalableClusterFG G eHat).varScope (.inl C) := id
@[simp] theorem not_mem_varScope_scalableClusterFG_comp_relSign (C : G.ConnectedComponent)
    (d : G.Dart) (I : CascadeProcess) :
    ScalableCoord.relSign d I ∉ (scalableClusterFG G eHat).varScope (.inl C) := id
@[simp] theorem not_mem_varScope_scalableClusterFG_init_obsW (i : V) :
    ScalableCoord.obsW ∉ (scalableClusterFG G eHat).varScope (.inr (.inl i)) := id
@[simp] theorem mem_varScope_scalableClusterFG_init_initNode (i u : V) :
    ScalableCoord.initNode u ∈ (scalableClusterFG G eHat).varScope (.inr (.inl i)) ↔ u = i :=
  Iff.rfl
@[simp] theorem not_mem_varScope_scalableClusterFG_init_infTime (i j : V) (I : CascadeProcess) :
    ScalableCoord.infTime j I ∉ (scalableClusterFG G eHat).varScope (.inr (.inl i)) := id
@[simp] theorem not_mem_varScope_scalableClusterFG_init_relSign (i : V) (d : G.Dart)
    (I : CascadeProcess) :
    ScalableCoord.relSign d I ∉ (scalableClusterFG G eHat).varScope (.inr (.inl i)) := id
@[simp] theorem mem_varScope_scalableClusterFG_dart_obsW (e : G.Dart) :
    ScalableCoord.obsW ∈ (scalableClusterFG G eHat).varScope (.inr (.inr e)) := trivial
@[simp] theorem not_mem_varScope_scalableClusterFG_dart_initNode (e : G.Dart) (u : V) :
    ScalableCoord.initNode u ∉ (scalableClusterFG G eHat).varScope (.inr (.inr e)) := id
@[simp] theorem mem_varScope_scalableClusterFG_dart_infTime (e : G.Dart) (i : V)
    (I : CascadeProcess) :
    ScalableCoord.infTime i I ∈ (scalableClusterFG G eHat).varScope (.inr (.inr e)) ↔ i = e.snd :=
  Iff.rfl
@[simp] theorem mem_varScope_scalableClusterFG_dart_relSign (e d : G.Dart) (I : CascadeProcess) :
    ScalableCoord.relSign d I ∈ (scalableClusterFG G eHat).varScope (.inr (.inr e)) ↔ d = e :=
  Iff.rfl
end ScalableClusterFGSimp

/-- Equivalence between `ScopedCfg` on a component cluster $v'_C$ and `TruncObsTime`. -/
def scalableCompScopeEquiv {V : Type*} (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (C : G.ConnectedComponent) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).varScope (.inl C)) ≃ TruncObsTime wMin wMax T_max where
  toFun z := z ⟨.obsW, mem_varScope_scalableClusterFG_comp_obsW G eHat C⟩
  invFun | w, ⟨.obsW, _⟩ => w
         | _, ⟨.initNode _, h⟩ | _, ⟨.infTime _ _, h⟩ | _, ⟨.relSign _ _, h⟩ => False.elim h
  left_inv z := by ext ⟨c, hc⟩; cases c <;> first | rfl | exact False.elim hc
  right_inv _ := rfl

/-- Equivalence between `ScopedCfg` on a leaf cluster $v'_i$ and `Finset CascadeProcess`. -/
def scalableInitScopeEquiv {V : Type*} (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (i : V) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).varScope (.inr (.inl i))) ≃ Finset CascadeProcess where
  toFun z := z ⟨.initNode i, (mem_varScope_scalableClusterFG_init_initNode G eHat i i).mpr rfl⟩
  invFun | x0i, ⟨.initNode _, _⟩ => x0i
         | _, ⟨.obsW, h⟩ | _, ⟨.infTime _ _, h⟩ | _, ⟨.relSign _ _, h⟩ => False.elim h
  left_inv z := by
    ext ⟨c, hc⟩; rcases c with _ | u | ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | exact False.elim hc | (subst hc; rfl)
  right_inv _ := rfl

/-- Equivalence between `ScopedCfg` on a dart cluster $v'_{j \to i}$ (`e.fst = j`, `e.snd = i`)
and `(w, t_i, s_{j → i})` triples. -/
def scalableDartScopeEquiv {V : Type*} (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (e : G.Dart) :
    ScopedCfg (ScalableState V G wMin wMax T_max)
        ((scalableClusterFG G eHat).varScope (.inr (.inr e))) ≃
      TruncObsTime wMin wMax T_max ×
        (CascadeProcess → TruncTime T_max) × (CascadeProcess → Fin 2) where
  toFun z :=
    (z ⟨.obsW, mem_varScope_scalableClusterFG_dart_obsW G eHat e⟩,
     fun I ↦ z ⟨.infTime e.snd I, (mem_varScope_scalableClusterFG_dart_infTime G eHat e _ I).mpr
       rfl⟩,
     fun I ↦ z ⟨.relSign e I, (mem_varScope_scalableClusterFG_dart_relSign G eHat e e I).mpr rfl⟩)
  invFun | (w, _, _), ⟨.obsW, _⟩ => w | (_, ti, _), ⟨.infTime _ I, _⟩ => ti I
         | (_, _, se), ⟨.relSign _ I, _⟩ => se I | _, ⟨.initNode _, h⟩ => False.elim h
  left_inv z := by
    ext ⟨c, hc⟩; rcases c with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | rfl | exact False.elim hc | (subst hc; rfl)
  right_inv p := by rcases p with ⟨w, ti, se⟩; rfl

section ScalableScopeSimp
variable {V : Type*} (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
  (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
@[simp] theorem scalableCompScopeEquiv_apply (C : G.ConnectedComponent)
    (z : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inl C))) :
    scalableCompScopeEquiv G eHat wMin wMax T_max C z =
      z ⟨.obsW, mem_varScope_scalableClusterFG_comp_obsW G eHat C⟩ := by
  dsimp only [scalableCompScopeEquiv]; rfl
@[simp] theorem scalableCompScopeEquiv_symm_obsW (C : G.ConnectedComponent)
    (w : TruncObsTime wMin wMax T_max)
    (hc : .obsW ∈ (scalableClusterFG G eHat).varScope (.inl C)) :
    (scalableCompScopeEquiv G eHat wMin wMax T_max C).symm w ⟨.obsW, hc⟩ = w := by
  dsimp only [scalableCompScopeEquiv]; rfl
theorem scalableCompScopeEquiv_restrictCfg (C : G.ConnectedComponent)
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableCompScopeEquiv G eHat wMin wMax T_max C
      (restrictCfg ((scalableClusterFG G eHat).varScope (.inl C)) z) = z .obsW := by
  rw [scalableCompScopeEquiv_apply, restrictCfg_apply]
@[simp] theorem scalableInitScopeEquiv_apply (i : V)
    (z : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inr (.inl i)))) :
    scalableInitScopeEquiv G eHat wMin wMax T_max i z =
      z ⟨.initNode i, (mem_varScope_scalableClusterFG_init_initNode G eHat i i).mpr rfl⟩ := by
  dsimp only [scalableInitScopeEquiv]; rfl
@[simp] theorem scalableInitScopeEquiv_symm_initNode (i u : V) (x0i : Finset CascadeProcess)
    (hc : .initNode u ∈ (scalableClusterFG G eHat).varScope (.inr (.inl i))) :
    (scalableInitScopeEquiv G eHat wMin wMax T_max i).symm x0i ⟨.initNode u, hc⟩ = x0i := by
  dsimp only [scalableInitScopeEquiv]; rfl
theorem scalableInitScopeEquiv_restrictCfg (i : V)
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableInitScopeEquiv G eHat wMin wMax T_max i
      (restrictCfg ((scalableClusterFG G eHat).varScope (.inr (.inl i))) z) = z (.initNode i) := by
  rw [scalableInitScopeEquiv_apply, restrictCfg_apply]
@[simp] theorem scalableDartScopeEquiv_apply (e : G.Dart)
    (z : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).varScope (.inr (.inr e)))) :
    scalableDartScopeEquiv G eHat wMin wMax T_max e z =
      (z ⟨.obsW, mem_varScope_scalableClusterFG_dart_obsW G eHat e⟩,
       fun I ↦ z ⟨.infTime e.snd I,
         (mem_varScope_scalableClusterFG_dart_infTime G eHat e _ I).mpr rfl⟩,
       fun I ↦ z ⟨.relSign e I,
         (mem_varScope_scalableClusterFG_dart_relSign G eHat e e I).mpr rfl⟩) := by
  dsimp only [scalableDartScopeEquiv]; rfl
@[simp] theorem scalableDartScopeEquiv_symm_obsW (e : G.Dart) (w : TruncObsTime wMin wMax T_max)
    (ti : CascadeProcess → TruncTime T_max) (se : CascadeProcess → Fin 2)
    (hc : .obsW ∈ (scalableClusterFG G eHat).varScope (.inr (.inr e))) :
    (scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se) ⟨.obsW, hc⟩ = w := by
  dsimp only [scalableDartScopeEquiv]; rfl
@[simp] theorem scalableDartScopeEquiv_symm_infTime (e : G.Dart) (w : TruncObsTime wMin wMax T_max)
    (ti : CascadeProcess → TruncTime T_max) (se : CascadeProcess → Fin 2)
    (i : V) (I : CascadeProcess)
    (hc : .infTime i I ∈ (scalableClusterFG G eHat).varScope (.inr (.inr e))) :
    (scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se) ⟨.infTime i I, hc⟩ =
      ti I := by dsimp only [scalableDartScopeEquiv]; rfl
@[simp] theorem scalableDartScopeEquiv_symm_relSign (e : G.Dart) (w : TruncObsTime wMin wMax T_max)
    (ti : CascadeProcess → TruncTime T_max) (se : CascadeProcess → Fin 2)
    (d : G.Dart) (I : CascadeProcess)
    (hc : .relSign d I ∈ (scalableClusterFG G eHat).varScope (.inr (.inr e))) :
    (scalableDartScopeEquiv G eHat wMin wMax T_max e).symm (w, ti, se) ⟨.relSign d I, hc⟩ =
      se I := by dsimp only [scalableDartScopeEquiv]; rfl
theorem scalableDartScopeEquiv_restrictCfg (e : G.Dart)
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableDartScopeEquiv G eHat wMin wMax T_max e
        (restrictCfg ((scalableClusterFG G eHat).varScope (.inr (.inr e))) z) =
      (z .obsW, fun I ↦ z (.infTime e.snd I), fun I ↦ z (.relSign e I)) := by simp
end ScalableScopeSimp

/-- Raw global factor functions on `(∀ c, ScalableState V G wMin wMax T_max c)` for $G_{\Gamma'}$:
prior $f'_W$, node factor $f'_i$, and edge factor $f'_{ij}$. -/
noncomputable def scalableRawFactor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) :
    ScalableFactor V G → (∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) → ℝ
  | .inl (), z => reducedObsPrior fW wMin wMax (T_max + 1) (z .obsW)
  | .inr (.inl i), z => truncNodeFactor G fX0_node fObs T_max xTilde i (z .obsW)
      (z (.initNode i)) (fun I ↦ z (.infTime i I)) (fun e I ↦ z (.relSign e I))
  | .inr (.inr u), z => psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (z (.infTime i I)))
      (fun e I ↦ z (.relSign e I)) u

/-- Local factor potential family `FactorPotential (scalableClusterFG G eHat) (ScalableState ...)`
obtained by descending `scalableRawFactor` via `liftSupported`. -/
noncomputable def scalableFactorPotential {V : Type*} [Fintype V] (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) :
    FactorPotential (scalableClusterFG G eHat) (ScalableState V G wMin wMax T_max) :=
  fun f ↦ liftSupported ((scalableClusterFG G eHat).factorScope f)
    (scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde f)

section ScalableRawFactorSimp
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (eHat : G.ConnectedComponent → G.edgeSet)
  (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ) (fX0_node : V → Finset CascadeProcess → ℝ)
  (lam : G.Dart → CascadeProcess → Bool → ℝ)
  (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
  (xTilde : V → Finset CascadeProcess)
/-- Evaluation of `scalableRawFactor` at the prior factor `f'_W`. -/
@[simp] theorem scalableRawFactor_prior
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde (.inl ()) z =
      reducedObsPrior fW wMin wMax (T_max + 1) (z .obsW) := by rfl
/-- Evaluation of `scalableRawFactor` at a node factor `f'_i`. -/
@[simp] theorem scalableRawFactor_node (i : V)
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde (.inr (.inl i)) z =
      truncNodeFactor G fX0_node fObs T_max xTilde i (z .obsW)
        (z (.initNode i)) (fun I ↦ z (.infTime i I)) (fun e I ↦ z (.relSign e I)) := by rfl
/-- Evaluation of `scalableRawFactor` at an undirected edge factor `f'_{ij}`. -/
@[simp] theorem scalableRawFactor_edge (u : G.edgeSet)
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde (.inr (.inr u)) z =
      psiUndirEdge G lam (fun i I ↦ BoundedTime.toENat (z (.infTime i I)))
        (fun e I ↦ z (.relSign e I)) u := by rfl
/-- Evaluation of `scalableFactorPotential` via `liftSupported` and `scalableRawFactor`. -/
@[simp] theorem scalableFactorPotential_apply (f : ScalableFactor V G)
    (zf : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).factorScope f)) :
    scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde f zf =
      liftSupported ((scalableClusterFG G eHat).factorScope f)
        (scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde f) zf := by rfl
end ScalableRawFactorSimp

/-- Every factor function in `scalableRawFactor` is supported on its factor scope in
`scalableClusterFG G eHat` when `V` is nonempty and `G` has nontrivial connected components. -/
theorem isSupportedOn_scalableRawFactor {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet)
    (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess) (f : ScalableFactor V G) :
    IsSupportedOn ((scalableClusterFG G eHat).factorScope f)
      (scalableRawFactor G fW wMin wMax T_max fX0_node lam fObs xTilde f) := by
  rw [isSupportedOn_iff]; intro z z' hz; rcases f with ⟨⟩ | i | u
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hw := hz .obsW (ClusterFactorGraph.mem_factorScope_iff.mpr
      ⟨.inl (G.connectedComponentMk v₀), trivial, trivial⟩)
    dsimp only [scalableRawFactor]; rw [hw]
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i
    have hw := hz .obsW (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e₀), he₀, trivial⟩)
    have hx0i := hz (.initNode i)
      (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inl i), rfl, rfl⟩)
    have hti : (fun I ↦ z (.infTime i I)) = (fun I ↦ z' (.infTime i I)) := funext fun I ↦
      hz (.infTime i I) (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e₀), he₀, he₀.symm⟩)
    dsimp only [scalableRawFactor]; rw [hw, hx0i, hti]
    exact truncNodeFactor_congr G fX0_node fObs T_max xTilde i _ _ _ fun e he ↦ funext fun I ↦
      hz (.relSign e I) (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e), he, rfl⟩)
  · rcases u with ⟨q, hq⟩; revert hq hz; refine Sym2.ind (fun a b hq hz ↦ ?_) q
    have hab : G.Adj a b := G.mem_edgeSet.mp hq; dsimp only [scalableRawFactor]
    refine psiUndirEdge_congr G lam ⟨s(a, b), hq⟩ (fun v hv ↦ funext fun I ↦ ?_)
      (fun e he ↦ funext fun I ↦ hz (.relSign e I)
        (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e), Subtype.ext he, rfl⟩))
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact congrArg BoundedTime.toENat (hz (.infTime v I)
        (ClusterFactorGraph.mem_factorScope_iff.mpr
          ⟨.inr (.inr ⟨(b, v), hab.symm⟩), Subtype.ext Sym2.eq_swap, rfl⟩))
    · exact congrArg BoundedTime.toENat (hz (.infTime v I)
        (ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr ⟨(a, v), hab⟩), rfl, rfl⟩))

/-- Pointwise nonnegativity of `scalableFactorPotential`. -/
theorem scalableFactorPotential_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (eHat : G.ConnectedComponent → G.edgeSet) {fW : ℕ → ℝ} (hfW : ∀ w, 0 ≤ fW w) (wMin : ℕ)
    (wMax : ℕ∞) (T_max : ℕ) {fX0_node : V → Finset CascadeProcess → ℝ}
    (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i) {lam : G.Dart → CascadeProcess → Bool → ℝ}
    (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (xTilde : V → Finset CascadeProcess) (f : ScalableFactor V G)
    (zf : ScopedCfg (ScalableState V G wMin wMax T_max)
      ((scalableClusterFG G eHat).factorScope f)) :
    0 ≤ scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde f zf := by
  classical dsimp only [scalableFactorPotential]; rw [liftSupported_def]
  rcases f with ⟨⟩ | i | u
  · exact reducedObsPrior_nonneg hfW wMin wMax (T_max + 1) _
  · exact truncNodeFactor_nonneg G hfX0 hfObs T_max xTilde i _ _ _ _
  · exact psiUndirEdge_nonneg G hlam _ _ u

/-- The global factor-graph weight of `scalableClusterFG G eHat` with `scalableFactorPotential`
equals `globalGammaPrime` (`eq:biggamma_2`, `eq:fiandfij_2`, `eq:gbiggamma_2`). -/
theorem globalFactorWeight_scalableClusterFG_eq_globalGammaPrime {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNontrivialComponents G)
    (eHat : G.ConnectedComponent → G.edgeSet) (fW : ℕ → ℝ) (wMin : ℕ) (wMax : ℕ∞) (T_max : ℕ)
    (fX0_node : V → Finset CascadeProcess → ℝ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde : V → Finset CascadeProcess)
    (z : ∀ c : ScalableCoord V G, ScalableState V G wMin wMax T_max c) :
    globalFactorWeight (scalableClusterFG G eHat)
        (scalableFactorPotential G eHat fW wMin wMax T_max fX0_node lam fObs xTilde) z =
      globalGammaPrime G fW wMin wMax T_max fX0_node lam fObs xTilde
        (z .obsW) (fun u ↦ z (.initNode u)) (fun i I ↦ z (.infTime i I))
        (fun e I ↦ z (.relSign e I)) := by
  classical
  rw [globalFactorWeight_apply, Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.univ_unique,
    Finset.prod_singleton]
  have hsupp := fun f ↦ liftSupported_restrictCfg
    (isSupportedOn_scalableRawFactor hG eHat fW wMin wMax T_max fX0_node lam fObs xTilde f) z
  dsimp only [scalableFactorPotential]
  rw [hsupp (.inl ()), Finset.prod_congr rfl fun i _ ↦ hsupp (.inr (.inl i)),
    Finset.prod_congr rfl fun u _ ↦ hsupp (.inr (.inr u))]
  dsimp only [scalableRawFactor]; rw [globalGammaPrime_apply]; ring

/-! ### 3. Topological, Junction-Tree, Marginal Recovery, and Mean-Field Theorems -/

private lemma walk_cons_scope {I V F : Type*} {FG : ClusterFactorGraph I V F} {c : I}
    {u v : V ⊕ F} (hadj : FG.toSimpleGraph.Adj u v) (hu : c ∈ FG.nodeScope u)
    (hv : c ∈ FG.nodeScope v) :
    ∃ p : FG.toSimpleGraph.Walk u v, ∀ y ∈ p.support, c ∈ FG.nodeScope y :=
  ⟨Walk.cons hadj .nil, fun y hy ↦ by
    rcases (by simpa using hy : y = u ∨ y = v) with rfl | rfl <;> assumption⟩

private lemma walk_trans_scope {I V F : Type*} {FG : ClusterFactorGraph I V F} {c : I}
    {a b d : V ⊕ F}
    (hab : ∃ p : FG.toSimpleGraph.Walk a b, ∀ y ∈ p.support, c ∈ FG.nodeScope y)
    (hbd : ∃ p : FG.toSimpleGraph.Walk b d, ∀ y ∈ p.support, c ∈ FG.nodeScope y) :
    ∃ p : FG.toSimpleGraph.Walk a d, ∀ y ∈ p.support, c ∈ FG.nodeScope y := by
  obtain ⟨p, hp⟩ := hab; obtain ⟨q, hq⟩ := hbd; refine ⟨p.append q, fun y hy ↦ ?_⟩
  rcases List.mem_append.mp (Walk.support_append p q ▸ hy) with h | h
  · exact hp y h
  · exact hq y (List.tail_subset _ h)

private lemma scalable_reach_obsW_core {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsScalableEdgeChoice G eHat) :
    ∀ x : ScalableVar V G ⊕ ScalableFactor V G, (∀ i : V, x ≠ .inl (.inr (.inl i))) →
      ∃ p : (scalableClusterFG G eHat).toSimpleGraph.Walk (.inr (.inl ())) x,
        ∀ y ∈ p.support, ScalableCoord.obsW ∈ (scalableClusterFG G eHat).nodeScope y := by
  let FG := scalableClusterFG G eHat
  have hC : ∀ C, ScalableCoord.obsW ∈ FG.nodeScope (.inl (.inl C)) := fun _ ↦
    ClusterFactorGraph.nodeScope_inl _ _ ▸ trivial
  have hD : ∀ d, ScalableCoord.obsW ∈ FG.nodeScope (.inl (.inr (.inr d))) := fun _ ↦
    ClusterFactorGraph.nodeScope_inl _ _ ▸ trivial
  have hP : ScalableCoord.obsW ∈ FG.nodeScope (.inr (.inl ())) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›; rw [ClusterFactorGraph.nodeScope_inr]
    exact ClusterFactorGraph.mem_factorScope_iff.mpr
      ⟨.inl (G.connectedComponentMk v₀), trivial, trivial⟩
  have hN : ∀ i, ScalableCoord.obsW ∈ FG.nodeScope (.inr (.inr (.inl i))) := fun i ↦ by
    obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i; rw [ClusterFactorGraph.nodeScope_inr]
    exact ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e₀), he₀, trivial⟩
  have hE : ∀ u : G.edgeSet, ScalableCoord.obsW ∈ FG.nodeScope (.inr (.inr (.inr u))) := by
    rintro ⟨q, hq⟩; revert hq; refine Sym2.ind (fun a b hq ↦ ?_) q
    rw [ClusterFactorGraph.nodeScope_inr]
    exact ClusterFactorGraph.mem_factorScope_iff.mpr
      ⟨.inr (.inr ⟨(a, b), G.mem_edgeSet.mp hq⟩), rfl, trivial⟩
  have hprior : ∀ C, ∃ p : FG.toSimpleGraph.Walk (.inr (.inl ())) (.inl (.inl C)),
      ∀ y ∈ p.support, ScalableCoord.obsW ∈ FG.nodeScope y := fun C ↦
    walk_cons_scope ((FG.toSimpleGraph_adj_inr_inl (.inl ()) (.inl C)).mpr trivial) hP (hC C)
  have hce : ∀ C, ∃ p : FG.toSimpleGraph.Walk (.inr (.inl ())) (.inr (.inr (.inr (eHat C)))),
      ∀ y ∈ p.support, ScalableCoord.obsW ∈ FG.nodeScope y := fun C ↦
    walk_trans_scope (hprior C)
      (walk_cons_scope ((FG.toSimpleGraph_adj_inl_inr (.inl C) (.inr (.inr (eHat C)))).mpr rfl)
        (hC C) (hE _))
  have hd_step : ∀ d : G.Dart,
      ∃ p : FG.toSimpleGraph.Walk (.inl (.inr (.inr d))) (.inl (.inr (.inr d.symm))),
        ∀ y ∈ p.support, ScalableCoord.obsW ∈ FG.nodeScope y := fun d ↦
    walk_trans_scope (walk_cons_scope ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr d))
        (.inr (.inr ⟨d.edge, d.edge_mem⟩))).mpr rfl) (hD d) (hE _))
      (walk_cons_scope ((FG.toSimpleGraph_adj_inr_inl (.inr (.inr ⟨d.edge, d.edge_mem⟩))
        (.inr (.inr d.symm))).mpr (Subtype.ext d.edge_symm)) (hE _) (hD d.symm))
  have hd_snd : ∀ d₁ d₂ : G.Dart, d₁.snd = d₂.snd →
      ∃ p : FG.toSimpleGraph.Walk (.inl (.inr (.inr d₁))) (.inl (.inr (.inr d₂))),
        ∀ y ∈ p.support, ScalableCoord.obsW ∈ FG.nodeScope y := fun d₁ d₂ h12 ↦
    walk_trans_scope (walk_cons_scope ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr d₁))
        (.inr (.inl d₁.snd))).mpr rfl) (hD d₁) (hN d₁.snd))
      (walk_cons_scope ((FG.toSimpleGraph_adj_inr_inl (.inr (.inl d₁.snd)) (.inr (.inr d₂))).mpr
        h12.symm) (hN d₁.snd) (hD d₂))
  have hw_reach : ∀ {u v : V} (p : G.Walk u v) (du dv : G.Dart),
      du.fst = u → dv.fst = v →
      ∃ q : FG.toSimpleGraph.Walk (.inl (.inr (.inr du))) (.inl (.inr (.inr dv))),
        ∀ y ∈ q.support, ScalableCoord.obsW ∈ FG.nodeScope y := by
    intro u v p; induction p with
    | nil => intro du dv hdu hdv
             refine walk_trans_scope (hd_step du) (walk_trans_scope (hd_snd du.symm dv.symm ?_) ?_)
             · simpa [Dart.symm] using hdu.trans hdv.symm
             · obtain ⟨q, hq⟩ := hd_step dv
               exact ⟨q.reverse, fun y hy ↦ hq y
                 (List.mem_reverse.mp (Walk.support_reverse q ▸ hy))⟩
    | @cons x y _ hxy _ ih =>
      intro du dv hdu hdv; let dxy : G.Dart := ⟨(x, y), hxy⟩
      exact walk_trans_scope (walk_trans_scope (hd_step du)
          (hd_snd du.symm dxy.symm (by simpa [Dart.symm, dxy] using hdu)))
        (ih dxy.symm dv rfl hdv)
  have hdart : ∀ e : G.Dart,
      ∃ p : FG.toSimpleGraph.Walk (.inr (.inl ())) (.inl (.inr (.inr e))),
        ∀ y ∈ p.support, ScalableCoord.obsW ∈ FG.nodeScope y := fun e ↦ by
    obtain ⟨a, b, hab, heC, hCa⟩ := heHat (G.connectedComponentMk e.fst)
    obtain ⟨p⟩ := ConnectedComponent.eq.mp hCa
    exact walk_trans_scope (hce _) (walk_trans_scope
      (walk_cons_scope ((FG.toSimpleGraph_adj_inr_inl (.inr (.inr (eHat _)))
        (.inr (.inr ⟨(a, b), hab⟩))).mpr heC.symm) (hE _) (hD _))
      (hw_reach p ⟨(a, b), hab⟩ e rfl rfl))
  rintro ((C | i | e) | (⟨⟩ | i | u)) hne
  · exact hprior C
  · exact absurd rfl (hne i)
  · exact hdart e
  · exact ⟨.nil, fun y hy ↦ by rw [Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ hP⟩
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i
    exact walk_trans_scope (hdart e₀) (walk_cons_scope
      ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr e₀)) (.inr (.inl i))).mpr he₀) (hD e₀) (hN i))
  · clear hne; rcases u with ⟨q, hq⟩; revert hq; refine Sym2.ind (fun a b hq ↦ ?_) q
    let d : G.Dart := ⟨(a, b), G.mem_edgeSet.mp hq⟩
    exact walk_trans_scope (hdart d) (walk_cons_scope
      ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr d)) (.inr (.inr ⟨s(a, b), hq⟩))).mpr rfl)
      (hD d) (hE _))

/-- Every node of $G_{\Gamma'}$ is reachable from `Sum.inr (.inl ())` ($f'_W$), so
`(scalableClusterFG G eHat).toSimpleGraph` is connected (`Sections/inference_2.tex:96`). -/
theorem connected_scalableClusterFG {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) {eHat : G.ConnectedComponent → G.edgeSet}
    (heHat : IsScalableEdgeChoice G eHat) :
    (scalableClusterFG G eHat).toSimpleGraph.Connected := by
  let FG := scalableClusterFG G eHat
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨Sum.inr (.inl ()), fun x ↦ ?_⟩
  rcases x with (C | i | d) | f
  · obtain ⟨p, _⟩ := scalable_reach_obsW_core hG heHat (.inl (.inl C)) (by simp); exact ⟨p⟩
  · obtain ⟨p, _⟩ := scalable_reach_obsW_core hG heHat (.inr (.inr (.inl i))) (by simp)
    exact p.reachable.trans ((FG.toSimpleGraph_adj_inr_inl (.inr (.inl i))
      (.inr (.inl i))).mpr rfl).reachable
  · obtain ⟨p, _⟩ := scalable_reach_obsW_core hG heHat (.inl (.inr (.inr d))) (by simp); exact ⟨p⟩
  · obtain ⟨p, _⟩ := scalable_reach_obsW_core hG heHat (.inr f) (by simp); exact ⟨p⟩

private lemma walk_append_mem_scalableScope {I V F : Type*} {FG : ClusterFactorGraph I V F}
    {c : I} {r u w : V ⊕ F}
    (hru : ∃ p : FG.toSimpleGraph.Walk r u, ∀ y ∈ p.support, c ∈ FG.nodeScope y)
    (hrw : ∃ p : FG.toSimpleGraph.Walk r w, ∀ y ∈ p.support, c ∈ FG.nodeScope y) :
    ∃ p : FG.toSimpleGraph.Walk u w, ∀ y ∈ p.support, c ∈ FG.nodeScope y := by
  obtain ⟨pu, hpu⟩ := hru; obtain ⟨pw, hpw⟩ := hrw; refine ⟨pu.reverse.append pw, fun y hy ↦ ?_⟩
  rcases List.mem_append.mp (Walk.support_append _ _ ▸ hy) with h₁ | h₂
  · exact hpu y (List.mem_reverse.mp (Walk.support_reverse pu ▸ h₁))
  · exact hpw y (List.tail_subset _ h₂)

private lemma scalable_initNode_reach {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (u : V)
    (x : ScalableVar V G ⊕ ScalableFactor V G)
    (hx : ScalableCoord.initNode u ∈ (scalableClusterFG G eHat).nodeScope x) :
    ∃ p : (scalableClusterFG G eHat).toSimpleGraph.Walk (.inr (.inr (.inl u))) x,
      ∀ y ∈ p.support, ScalableCoord.initNode u ∈ (scalableClusterFG G eHat).nodeScope y := by
  let FG := scalableClusterFG G eHat
  rcases x with (C | i | d) | (⟨⟩ | i | e)
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; have hui : u = i := hx; subst hui
    exact walk_cons_scope ((FG.toSimpleGraph_adj_inr_inl (.inr (.inl u)) (.inr (.inl u))).mpr rfl)
      (ClusterFactorGraph.nodeScope_inr _ _ ▸ ClusterFactorGraph.mem_factorScope_iff.mpr
        ⟨.inr (.inl u), rfl, rfl⟩) (ClusterFactorGraph.nodeScope_inl _ _ ▸ rfl)
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | i | d), hv, hvc⟩ := hx <;> exact False.elim (by first | exact hvc | exact hv)
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | j | d), hv, hvc⟩ := hx
    · exact False.elim hv
    · have hji : j = i := hv; have huj : u = j := hvc; subst hji huj
      exact ⟨.nil, fun y hy ↦ (List.mem_singleton.mp hy) ▸ (ClusterFactorGraph.nodeScope_inr _ _ ▸
        ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inl u), rfl, rfl⟩)⟩
    · exact False.elim hvc
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | j | d), hv, hvc⟩ := hx <;> exact False.elim (by first | exact hvc | exact hv)

private lemma scalable_infTime_reach {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (i : V) (I : CascadeProcess)
    (x : ScalableVar V G ⊕ ScalableFactor V G)
    (hx : ScalableCoord.infTime i I ∈ (scalableClusterFG G eHat).nodeScope x) :
    ∃ p : (scalableClusterFG G eHat).toSimpleGraph.Walk (.inr (.inr (.inl i))) x,
      ∀ y ∈ p.support, ScalableCoord.infTime i I ∈ (scalableClusterFG G eHat).nodeScope y := by
  let FG := scalableClusterFG G eHat
  rcases x with (C | j | d) | (⟨⟩ | j | u')
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; have hdi : d.snd = i := hx.symm
    exact walk_cons_scope ((FG.toSimpleGraph_adj_inr_inl (.inr (.inl i)) (.inr (.inr d))).mpr hdi)
      (ClusterFactorGraph.nodeScope_inr _ _ ▸ ClusterFactorGraph.mem_factorScope_iff.mpr
        ⟨.inr (.inr d), hdi, hx⟩) (ClusterFactorGraph.nodeScope_inl _ _ ▸ hx)
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | j | d), hv, hvc⟩ := hx <;> exact False.elim (by first | exact hvc | exact hv)
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | k | d), hv, hvc⟩ := hx
    · exact False.elim hv
    · exact False.elim hvc
    · have hdj : d.snd = j := hv; have hdi : i = d.snd := hvc; subst hdi hdj
      exact ⟨.nil, fun y hy ↦ (List.mem_singleton.mp hy) ▸ (ClusterFactorGraph.nodeScope_inr _ _ ▸
        ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr d), rfl, hvc⟩)⟩
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | k | d), hv, hvc⟩ := hx
    · exact False.elim hvc
    · exact False.elim hv
    · have hdu : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = u' := hv; have hdi : i = d.snd := hvc
      exact walk_trans_scope (walk_cons_scope
          ((FG.toSimpleGraph_adj_inr_inl (.inr (.inl i)) (.inr (.inr d))).mpr hdi.symm)
          (ClusterFactorGraph.nodeScope_inr _ _ ▸ ClusterFactorGraph.mem_factorScope_iff.mpr
            ⟨.inr (.inr d), hdi.symm, hvc⟩) (ClusterFactorGraph.nodeScope_inl _ _ ▸ hvc))
        (walk_cons_scope ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr d)) (.inr (.inr u'))).mpr hdu)
          (ClusterFactorGraph.nodeScope_inl _ _ ▸ hvc) (ClusterFactorGraph.nodeScope_inr _ _ ▸
            ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr d), hdu, hvc⟩))

private lemma scalable_relSign_reach {V : Type*} {G : SimpleGraph V}
    (eHat : G.ConnectedComponent → G.edgeSet) (e : G.Dart) (I : CascadeProcess)
    (x : ScalableVar V G ⊕ ScalableFactor V G)
    (hx : ScalableCoord.relSign e I ∈ (scalableClusterFG G eHat).nodeScope x) :
    ∃ p : (scalableClusterFG G eHat).toSimpleGraph.Walk (.inl (.inr (.inr e))) x,
      ∀ y ∈ p.support, ScalableCoord.relSign e I ∈ (scalableClusterFG G eHat).nodeScope y := by
  let FG := scalableClusterFG G eHat
  rcases x with (C | j | d) | (⟨⟩ | j | u')
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
  · rw [ClusterFactorGraph.nodeScope_inl] at hx; obtain rfl : e = d := hx
    exact ⟨.nil, fun y hy ↦ (List.mem_singleton.mp hy) ▸ (ClusterFactorGraph.nodeScope_inl _ _ ▸
      (mem_varScope_scalableClusterFG_dart_relSign G eHat e e I).mpr rfl)⟩
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | j | d), hv, hvc⟩ := hx <;> exact False.elim (by first | exact hvc | exact hv)
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | k | d), hv, hvc⟩ := hx
    · exact False.elim hv
    · exact False.elim hvc
    · obtain rfl : e = d := hvc; have hadj : FG.adj (.inr (.inl j)) (.inr (.inr e)) := hv
      exact walk_cons_scope
        ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr e)) (.inr (.inl j))).mpr hadj)
        (ClusterFactorGraph.nodeScope_inl _ _ ▸ rfl) (ClusterFactorGraph.nodeScope_inr _ _ ▸
          ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e), hadj, rfl⟩)
  · rw [ClusterFactorGraph.nodeScope_inr, ClusterFactorGraph.mem_factorScope_iff] at hx
    obtain ⟨(C | k | d), hv, hvc⟩ := hx
    · exact False.elim hvc
    · exact False.elim hv
    · obtain rfl : e = d := hvc; have hadj : FG.adj (.inr (.inr u')) (.inr (.inr e)) := hv
      exact walk_cons_scope
        ((FG.toSimpleGraph_adj_inl_inr (.inr (.inr e)) (.inr (.inr u'))).mpr hadj)
        (ClusterFactorGraph.nodeScope_inl _ _ ▸ rfl) (ClusterFactorGraph.nodeScope_inr _ _ ▸
          ClusterFactorGraph.mem_factorScope_iff.mpr ⟨.inr (.inr e), hadj, rfl⟩)

/-- Every coordinate in `ScalableCoord V G` satisfies the running intersection property in
`scalableClusterFG G eHat` (`Sections/inference_2.tex:116`). -/
theorem hasRunningIntersection_scalableClusterFG {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsScalableEdgeChoice G eHat) :
    (scalableClusterFG G eHat).HasRunningIntersection := by
  rw [ClusterFactorGraph.hasRunningIntersection_iff]; intro c u w hu hw
  rcases c with _ | k | ⟨i, I⟩ | ⟨e, I⟩
  · have hno : ∀ x, ScalableCoord.obsW ∈ (scalableClusterFG G eHat).nodeScope x →
        ∀ i : V, x ≠ .inl (.inr (.inl i)) := by
      rintro x hx i rfl; rw [ClusterFactorGraph.nodeScope_inl] at hx; exact False.elim hx
    exact walk_append_mem_scalableScope (scalable_reach_obsW_core hG heHat u (hno u hu))
      (scalable_reach_obsW_core hG heHat w (hno w hw))
  · exact walk_append_mem_scalableScope (scalable_initNode_reach eHat k u hu)
      (scalable_initNode_reach eHat k w hw)
  · exact walk_append_mem_scalableScope (scalable_infTime_reach eHat i I u hu)
      (scalable_infTime_reach eHat i I w hw)
  · exact walk_append_mem_scalableScope (scalable_relSign_reach eHat e I u hu)
      (scalable_relSign_reach eHat e I w hw)

/-- The union of all variable-cluster scopes in `scalableClusterFG G eHat` covers `ScalableCoord`
whenever `V` is nonempty and `G` has nontrivial components. -/
theorem varScope_cover_scalableClusterFG {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : HasNontrivialComponents G) (eHat : G.ConnectedComponent → G.edgeSet) :
    (⋃ v : ScalableVar V G, (scalableClusterFG G eHat).varScope v) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun c ↦ Set.mem_iUnion.mpr ?_
  rcases c with _ | u | ⟨i, I⟩ | ⟨e, I⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨.inl (G.connectedComponentMk v₀), mem_varScope_scalableClusterFG_comp_obsW G eHat _⟩
  · exact ⟨.inr (.inl u), (mem_varScope_scalableClusterFG_init_initNode G eHat u u).mpr rfl⟩
  · obtain ⟨e₀, he₀⟩ := hG.exists_dart_snd i
    exact ⟨.inr (.inr e₀), (mem_varScope_scalableClusterFG_dart_infTime G eHat e₀ i I).mpr he₀.symm⟩
  · exact ⟨.inr (.inr e), (mem_varScope_scalableClusterFG_dart_relSign G eHat e e I).mpr rfl⟩

private lemma card_dart_eq_two_mul_card_edgeSet_s {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fintype.card G.Dart = 2 * Fintype.card G.edgeSet := by
  classical rw [SimpleGraph.dart_card_eq_sum_degrees, SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 1; simp [SimpleGraph.edgeFinset]

private lemma card_scalableClusterFG_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (eHat : G.ConnectedComponent → G.edgeSet) :
    Nat.card (scalableClusterFG G eHat).toSimpleGraph.edgeSet =
      2 * Fintype.card G.Dart + 2 * Fintype.card G.ConnectedComponent + Fintype.card V := by
  classical
  let FG := scalableClusterFG G eHat
  let EType := G.ConnectedComponent ⊕ G.ConnectedComponent ⊕ V ⊕ G.Dart ⊕ G.Dart
  let toEdge : EType → FG.toSimpleGraph.edgeSet
    | .inl C => ⟨s(.inl (.inl C), .inr (.inl ())),
        (FG.toSimpleGraph_adj_inl_inr (.inl C) (.inl ())).mpr trivial⟩
    | .inr (.inl C) => ⟨s(.inl (.inl C), .inr (.inr (.inr (eHat C)))),
        (FG.toSimpleGraph_adj_inl_inr (.inl C) (.inr (.inr (eHat C)))).mpr rfl⟩
    | .inr (.inr (.inl i)) => ⟨s(.inl (.inr (.inl i)), .inr (.inr (.inl i))),
        (FG.toSimpleGraph_adj_inl_inr (.inr (.inl i)) (.inr (.inl i))).mpr rfl⟩
    | .inr (.inr (.inr (.inl d))) => ⟨s(.inl (.inr (.inr d)), .inr (.inr (.inl d.snd))),
        (FG.toSimpleGraph_adj_inl_inr (.inr (.inr d)) (.inr (.inl d.snd))).mpr rfl⟩
    | .inr (.inr (.inr (.inr d))) =>
        ⟨s(.inl (.inr (.inr d)), .inr (.inr (.inr ⟨d.edge, d.edge_mem⟩))),
         (FG.toSimpleGraph_adj_inl_inr (.inr (.inr d))
           (.inr (.inr ⟨d.edge, d.edge_mem⟩))).mpr rfl⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hs := congrArg Subtype.val hab
      rcases a with C₁ | C₁ | i₁ | d₁ | d₁ <;> rcases b with C₂ | C₂ | i₂ | d₂ | d₂ <;>
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1 h2 <;> (subst h1; rfl)
    · revert hq; refine Sym2.ind (fun x y hq ↦ ?_) q
      have hxy := FG.toSimpleGraph.mem_edgeSet.mp hq
      have hdir : ∀ (v : ScalableVar V G) (f : ScalableFactor V G), FG.adj f v →
          ∃ a : EType, (toEdge a).1 = s(Sum.inl v, Sum.inr f) := by
        rintro (C | i | d) (⟨⟩ | j | u) hvf
        · exact ⟨.inl C, rfl⟩
        · exact False.elim hvf
        · exact ⟨.inr (.inl C), by dsimp [toEdge]; rw [show eHat C = u from hvf]⟩
        · exact False.elim hvf
        · exact ⟨.inr (.inr (.inl j)), by dsimp [toEdge]; rw [show i = j from hvf]⟩
        · exact False.elim hvf
        · exact False.elim hvf
        · exact ⟨.inr (.inr (.inr (.inl d))), by dsimp [toEdge]; rw [show d.snd = j from hvf]⟩
        · exact ⟨.inr (.inr (.inr (.inr d))), by
            dsimp [toEdge]; rw [show (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = u from hvf]⟩
      rcases x with v | f <;> rcases y with v' | f'
      · exact absurd hxy (FG.not_toSimpleGraph_adj_inl_inl _ _)
      · obtain ⟨a, ha⟩ := hdir v f' ((FG.toSimpleGraph_adj_inl_inr v f').mp hxy)
        exact ⟨a, Subtype.ext ha⟩
      · obtain ⟨a, ha⟩ := hdir v' f ((FG.toSimpleGraph_adj_inr_inl f v').mp hxy)
        exact ⟨a, Subtype.ext (ha.trans Sym2.eq_swap)⟩
      · exact absurd hxy (FG.not_toSimpleGraph_adj_inr_inr _ _)
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij]
  simp only [EType, Fintype.card_sum]; ring

/-- On any finite graph `G` with nonempty vertex set and nontrivial connected components, the
scalable clustered factor graph $G_{\Gamma'}$ is a tree iff $G$ is acyclic
(`Sections/inference_2.tex:117`). -/
theorem isTree_scalableClusterFG_iff_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : HasNontrivialComponents G)
    {eHat : G.ConnectedComponent → G.edgeSet} (heHat : IsScalableEdgeChoice G eHat) :
    (scalableClusterFG G eHat).toSimpleGraph.IsTree ↔ G.IsAcyclic := by
  have := Fintype.ofFinite V; classical
  have hConn := connected_scalableClusterFG hG heHat
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hCardV : Nat.card (ScalableVar V G ⊕ ScalableFactor V G) =
      Fintype.card G.ConnectedComponent + Fintype.card V + Fintype.card G.Dart +
        (1 + Fintype.card V + Fintype.card G.edgeSet) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit]; ring
  have hCount : Nat.card (scalableClusterFG G eHat).toSimpleGraph.edgeSet + 1 =
        Nat.card (ScalableVar V G ⊕ ScalableFactor V G) ↔
      Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent = Fintype.card V := by
    rw [card_scalableClusterFG_edgeSet, hCardV, card_dart_eq_two_mul_card_edgeSet_s]; omega
  constructor
  · rintro ⟨_, hEq⟩; have hbal := hCount.mp hEq
    have hsum_v : ∑ c : G.ConnectedComponent, Nat.card c.supp = Fintype.card V := by
      have h := G.sum_connectedComponent_ncard_supp
      simp_rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
      simpa [Nat.card_eq_fintype_card] using h
    have hsum_e : ∑ c : G.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet =
        Fintype.card G.edgeSet := by
      have h := G.sum_connectedComponent_ncard_edgeSet; simp_rw [← Nat.card_coe_set_eq] at h
      simpa [Nat.card_eq_fintype_card] using h
    have hsum_eq : ∑ c : G.ConnectedComponent, Nat.card c.supp =
        ∑ c : G.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        hsum_v, hsum_e, hbal]
    have hcomp : ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsTree := fun c ↦
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,
        (Finset.sum_eq_sum_iff_of_le
          (fun d _ ↦ d.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one) |>.mp hsum_eq c
          (Finset.mem_univ c)).symm⟩
    intro v p hp
    have hmem : ∀ x ∈ p.support, x ∈ (G.connectedComponentMk v).supp := fun x hx ↦
      ConnectedComponent.eq.mpr (p.takeUntil x hx).reachable.symm
    exact (hcomp _).isAcyclic (p.induce _ hmem) (Walk.IsCycle.of_map
      (f := (Embedding.induce (G.connectedComponentMk v).supp).toHom)
      (by simpa [Walk.map_induce] using hp))
  · intro hAcyc; have hF := hAcyc.ncard_edgeSet_add_card_connectedComponent
    rw [← Nat.card_coe_set_eq] at hF; simp_rw [Nat.card_eq_fintype_card] at hF
    exact ⟨hConn, hCount.mpr hF⟩

end

end Papers.arxiv_2310_19138
