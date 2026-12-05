module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

/-!
# The $k$-Cluster Filtration on Weighted Graphs

This module formalizes general graph filtrations, the $k$-cluster filtration $\mathcal{G}^{(k)}_t$
of a weighted simple graph, monotonicity in the cluster threshold $k$, the canonical vertex total
ordering induced by $(\tau_k(v), v)$, invariance of minimum spanning trees across all cluster sizes
$k \ge 1$, and comparison against the $k$-degree filtration ($\tau_k(v) \le \delta_{k-1}(v)$ and
non-locality of $\tau_k$).

## Main declarations

- `Papers.arxiv_2310_00350.IsGraphFiltration`, `Papers.arxiv_2310_00350.filtrationSublevel`:
  compatibility condition $\max(\tau(u), \tau(v)) \le \tau(e)$ and sublevel graphs $\mathcal{G}_t$.
- `Papers.arxiv_2310_00350.standardSublevel`, `Papers.arxiv_2310_00350.standardFiltration`:
  standard edge-weight sublevel graph $\mathcal{G}^*_t$.
- `Papers.arxiv_2310_00350.clusterSize`: connected-component cardinality $N_t(v)$ in
  $\mathcal{G}^*_t$.
- `Papers.arxiv_2310_00350.kClusterVertexTime`, `Papers.arxiv_2310_00350.kClusterEdgeTime`,
  `Papers.arxiv_2310_00350.kClusterFiltration`: the $k$-cluster filtration $\tau_k$ and
  $\mathcal{G}^{(k)}_t$.
- `Papers.arxiv_2310_00350.kClusterFiltration_mono_k`: monotonicity
  $\tau_{k_1}(x) \le \tau_{k_2}(x)$ for $k_1 \le k_2$.
- `Papers.arxiv_2310_00350.filtrationVertexKey`,
  `Papers.arxiv_2310_00350.canonicalComponentRep`: total ordering on vertices induced by
  $(\tau(v), v)$ and unique canonical earliest representative of each nonempty component.
- `Papers.arxiv_2310_00350.isSpanningTree_kCluster_of_isSpanningTree_standard`: every minimum
  spanning tree for $k = 1$ is also a minimum spanning tree for $\tau_k$.
- `Papers.arxiv_2310_00350.kDegreeVertexTime`,
  `Papers.arxiv_2310_00350.kClusterVertexTime_le_kDegreeVertexTime`,
  `Papers.arxiv_2310_00350.exists_kCluster_nonlocal_same_incident_edges`: comparison with the
  $(k - 1)$-degree filtration and non-locality of $\tau_k$.

## Source correspondence

- `main.tex` Section 2 (`sec:prelim`, lines 84–93): `IsGraphFiltration`, `filtrationSublevel`.
- `main.tex` Section 3 (`sec:filt`, Equations (1)–(2), lines 118–153): `standardSublevel`,
  `clusterSize`, `kClusterVertexTime`, `kClusterEdgeTime`, `kClusterFiltration`,
  `kClusterFiltration_one_eq_standard`, `kClusterFiltration_mono_k`.
- `main.tex` Section 4 (`sec:alg`, Remark 4.1 & Lemma 4.2, lines 161–257): `filtrationVertexKey`,
  `canonicalComponentRep`, `isSpanningTree_kCluster_of_isSpanningTree_standard`.
- `main.tex` Section 5.1 (`sec:exp`, Observations 1–2, lines 348–363): `kDegreeVertexTime`,
  `kClusterVertexTime_le_kDegreeVertexTime`, `exists_kCluster_nonlocal_same_incident_edges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

section GraphFiltration

variable {V : Type*}

/-- A function `τ : V ⊕ Sym2 V → WithTop ℝ≥0` is a valid graph filtration on `G` if every edge
appears at or after both of its endpoints: `max (τ (.inl u)) (τ (.inl v)) ≤ τ (.inr s(u, v))`. -/
def IsGraphFiltration (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → max (τ (.inl u)) (τ (.inl v)) ≤ τ (.inr s(u, v))

/-- Definitional equality for `IsGraphFiltration`. -/
theorem isGraphFiltration_def (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) :
    IsGraphFiltration G τ =
      ∀ ⦃u v : V⦄, G.Adj u v → max (τ (.inl u)) (τ (.inl v)) ≤ τ (.inr s(u, v)) := by
  rfl

/-- Characterization of `IsGraphFiltration G τ`. -/
@[simp, grind =]
theorem isGraphFiltration_iff {G : SimpleGraph V} {τ : V ⊕ Sym2 V → WithTop ℝ≥0} :
    IsGraphFiltration G τ ↔
      ∀ ⦃u v : V⦄, G.Adj u v → max (τ (.inl u)) (τ (.inl v)) ≤ τ (.inr s(u, v)) := by
  rfl

/-- The sublevel subgraph $\mathcal{G}_t$ of `G` at threshold `t : ℝ≥0` induced by `τ`, on the
active vertex subtype `{v : V // τ (.inl v) ≤ t}`. -/
def filtrationSublevel (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (t : ℝ≥0) :
    SimpleGraph {v : V // τ (.inl v) ≤ (t : WithTop ℝ≥0)} where
  Adj u v := G.Adj u.1 v.1 ∧ τ (.inr s(u.1, v.1)) ≤ (t : WithTop ℝ≥0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency in `filtrationSublevel G τ t`. -/
@[simp, grind =]
theorem filtrationSublevel_adj (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (t : ℝ≥0)
    (u v : {v : V // τ (.inl v) ≤ (t : WithTop ℝ≥0)}) :
    (filtrationSublevel G τ t).Adj u v ↔
      G.Adj u.1 v.1 ∧ τ (.inr s(u.1, v.1)) ≤ (t : WithTop ℝ≥0) := by
  rfl

/-- Inclusion of `filtrationSublevel G τ t` as a graph homomorphism into `G`. -/
def filtrationSublevelHom (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (t : ℝ≥0) :
    filtrationSublevel G τ t →g G where
  toFun := Subtype.val
  map_rel' h := h.1

/-- Evaluation of `filtrationSublevelHom`. -/
theorem filtrationSublevelHom_apply (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) (t : ℝ≥0)
    (v : {v : V // τ (.inl v) ≤ (t : WithTop ℝ≥0)}) :
    filtrationSublevelHom G τ t v = v.1 := by
  rfl

/-- Monotonicity map $\mathcal{G}_r \to_g \mathcal{G}_s$ for $r \le s$. -/
def filtrationSublevelMonoHom (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0) {r s : ℝ≥0}
    (hrs : r ≤ s) : filtrationSublevel G τ r →g filtrationSublevel G τ s where
  toFun v := ⟨v.1, v.2.trans (WithTop.coe_le_coe.mpr hrs)⟩
  map_rel' h := ⟨h.1, h.2.trans (WithTop.coe_le_coe.mpr hrs)⟩

/-- Evaluation of `filtrationSublevelMonoHom`. -/
theorem filtrationSublevelMonoHom_apply (G : SimpleGraph V) (τ : V ⊕ Sym2 V → WithTop ℝ≥0)
    {r s : ℝ≥0} (hrs : r ≤ s) (v : {v : V // τ (.inl v) ≤ (r : WithTop ℝ≥0)}) :
    (filtrationSublevelMonoHom G τ hrs v).1 = v.1 := by
  rfl

/-- Monotonicity of `filtrationSublevel` in the filtration function `τ` (antitone in `τ`): if
`τ₂ ≤ τ₁`, then every vertex and edge active under `τ₁` is active under `τ₂`. -/
def filtrationSublevelAntiHom (G : SimpleGraph V) {τ₁ τ₂ : V ⊕ Sym2 V → WithTop ℝ≥0}
    (hτ : τ₂ ≤ τ₁) (t : ℝ≥0) : filtrationSublevel G τ₁ t →g filtrationSublevel G τ₂ t where
  toFun v := ⟨v.1, (hτ (.inl v.1)).trans v.2⟩
  map_rel' h := ⟨h.1, (hτ (.inr s(_, _))).trans h.2⟩

/-- Evaluation of `filtrationSublevelAntiHom`. -/
theorem filtrationSublevelAntiHom_apply (G : SimpleGraph V) {τ₁ τ₂ : V ⊕ Sym2 V → WithTop ℝ≥0}
    (hτ : τ₂ ≤ τ₁) (t : ℝ≥0) (v : {v : V // τ₁ (.inl v) ≤ (t : WithTop ℝ≥0)}) :
    (filtrationSublevelAntiHom G hτ t v).1 = v.1 := by
  rfl

/-- The standard sublevel graph $\mathcal{G}^*_t$ of a weighted graph `(G, W)` at threshold
`t : ℝ≥0`, where all vertices are present and edges have weight `W e ≤ t`. -/
def standardSublevel (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ W s(u, v) ≤ t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional equality for `standardSublevel`. -/
theorem standardSublevel_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) :
    standardSublevel G W t =
      { Adj := fun u v ↦ G.Adj u v ∧ W s(u, v) ≤ t
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := by
  rfl

/-- Adjacency in `standardSublevel G W t`. -/
@[simp, grind =]
theorem standardSublevel_adj (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) (u v : V) :
    (standardSublevel G W t).Adj u v ↔ G.Adj u v ∧ W s(u, v) ≤ t := by
  rfl

/-- `standardSublevel G W t` is a subgraph of `G`. -/
theorem standardSublevel_le (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) :
    standardSublevel G W t ≤ G :=
  fun _ _ h ↦ h.1

/-- Monotonicity of `standardSublevel G W` in the threshold `t`. -/
theorem standardSublevel_mono (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {r s : ℝ≥0} (hrs : r ≤ s) :
    standardSublevel G W r ≤ standardSublevel G W s :=
  fun _ _ h ↦ ⟨h.1, h.2.trans hrs⟩

/-- Antitonicity of `standardSublevel G` in the edge weight function `W`. -/
theorem standardSublevel_anti_weight (G : SimpleGraph V) {W₁ W₂ : Sym2 V → ℝ≥0} (hW : W₂ ≤ W₁)
    (t : ℝ≥0) : standardSublevel G W₁ t ≤ standardSublevel G W₂ t :=
  fun _ _ h ↦ ⟨h.1, (hW _).trans h.2⟩

/-- Monotonicity of `standardSublevel` in the ambient graph `G`. -/
theorem standardSublevel_mono_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (W : Sym2 V → ℝ≥0)
    (t : ℝ≥0) : standardSublevel G₁ W t ≤ standardSublevel G₂ W t :=
  fun _ _ h ↦ ⟨hG h.1, h.2⟩

/-- The standard filtration function assigning `0` to every vertex and `W e` to every edge. -/
def standardFiltration (W : Sym2 V → ℝ≥0) : V ⊕ Sym2 V → WithTop ℝ≥0 :=
  Sum.elim (fun _ ↦ 0) (fun e ↦ (W e : WithTop ℝ≥0))

/-- Definitional equality for `standardFiltration`. -/
theorem standardFiltration_def (W : Sym2 V → ℝ≥0) :
    standardFiltration W = Sum.elim (fun _ ↦ 0) (fun e ↦ (W e : WithTop ℝ≥0)) := by
  rfl

/-- Evaluation of `standardFiltration` on vertices. -/
@[simp, grind =]
theorem standardFiltration_inl (W : Sym2 V → ℝ≥0) (v : V) :
    standardFiltration W (.inl v) = 0 := by
  rfl

/-- Evaluation of `standardFiltration` on edges. -/
@[simp, grind =]
theorem standardFiltration_inr (W : Sym2 V → ℝ≥0) (e : Sym2 V) :
    standardFiltration W (.inr e) = (W e : WithTop ℝ≥0) := by
  rfl

/-- The standard filtration is a valid graph filtration. -/
theorem isGraphFiltration_standardFiltration (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    IsGraphFiltration G (standardFiltration W) := by
  intro u v _
  simp

end GraphFiltration

section KClusterFiltration

variable {V : Type*} [Fintype V]

/-- The cardinality $N_t(v)$ of the connected component of `v` in the standard sublevel graph
$\mathcal{G}^*_t$. -/
noncomputable def clusterSize (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) (v : V) : ℕ := by
  classical
  exact Fintype.card {u : V // (standardSublevel G W t).Reachable v u}

/-- Characterization of `clusterSize` via `Finset.filter`. -/
theorem clusterSize_eq_card_filter (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) (v : V)
    [DecidablePred fun u : V ↦ (standardSublevel G W t).Reachable v u] :
    clusterSize G W t v =
      (Finset.univ.filter fun u : V ↦ (standardSublevel G W t).Reachable v u).card := by
  classical
  unfold clusterSize
  convert Fintype.card_subtype (fun u : V ↦ (standardSublevel G W t).Reachable v u)

/-- Congruence of `clusterSize` when `standardSublevel` graphs coincide. -/
theorem clusterSize_congr_standardSublevel {G₁ G₂ : SimpleGraph V} {W₁ W₂ : Sym2 V → ℝ≥0}
    {t₁ t₂ : ℝ≥0} (h : standardSublevel G₁ W₁ t₁ = standardSublevel G₂ W₂ t₂) (v : V) :
    clusterSize G₁ W₁ t₁ v = clusterSize G₂ W₂ t₂ v := by
  classical
  unfold clusterSize
  simp [h]

/-- `clusterSize G W t v` is always at least `1` (since `v` reaches itself). -/
theorem one_le_clusterSize (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) (v : V) :
    1 ≤ clusterSize G W t v := by
  classical
  unfold clusterSize
  exact Fintype.card_pos_iff.mpr ⟨⟨v, Reachable.refl v⟩⟩

/-- `clusterSize G W t v` is at most `Fintype.card V`. -/
theorem clusterSize_le_card (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) (v : V) :
    clusterSize G W t v ≤ Fintype.card V := by
  classical
  unfold clusterSize
  exact Fintype.card_subtype_le _

/-- Two vertices in the same connected component of `standardSublevel G W t` have identical
`clusterSize`. -/
theorem clusterSize_eq_of_reachable {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {t : ℝ≥0} {u v : V}
    (huv : (standardSublevel G W t).Reachable u v) :
    clusterSize G W t u = clusterSize G W t v := by
  classical
  unfold clusterSize
  refine Fintype.card_congr ?_
  exact
    { toFun := fun w ↦ ⟨w.1, huv.symm.trans w.2⟩
      invFun := fun w ↦ ⟨w.1, huv.trans w.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Monotonicity of `clusterSize G W t v` in the threshold `t`. -/
theorem clusterSize_mono_time (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {r s : ℝ≥0} (hrs : r ≤ s)
    (v : V) : clusterSize G W r v ≤ clusterSize G W s v := by
  classical
  unfold clusterSize
  exact Fintype.card_le_of_injective
    (fun w : {u : V // (standardSublevel G W r).Reachable v u} ↦
      (⟨w.1, w.2.mono (standardSublevel_mono G W hrs)⟩ :
        {u : V // (standardSublevel G W s).Reachable v u}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- Monotonicity of `clusterSize` when adding edges or decreasing weights. -/
theorem clusterSize_mono_graph_weight {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    {W₁ W₂ : Sym2 V → ℝ≥0} (hW : W₂ ≤ W₁) (t : ℝ≥0) (v : V) :
    clusterSize G₁ W₁ t v ≤ clusterSize G₂ W₂ t v := by
  classical
  unfold clusterSize
  have hle : standardSublevel G₁ W₁ t ≤ standardSublevel G₂ W₂ t :=
    (standardSublevel_mono_graph hG W₁ t).trans (standardSublevel_anti_weight G₂ hW t)
  exact Fintype.card_le_of_injective
    (fun w : {u : V // (standardSublevel G₁ W₁ t).Reachable v u} ↦
      (⟨w.1, w.2.mono hle⟩ : {u : V // (standardSublevel G₂ W₂ t).Reachable v u}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- `clusterSize` equals the cardinality of the connected component of `v` as a `Set V`. -/
theorem clusterSize_eq_ncard_supp (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (t : ℝ≥0) (v : V) :
    clusterSize G W t v = ((standardSublevel G W t).connectedComponentMk v).supp.ncard := by
  classical
  rw [clusterSize_eq_card_filter]
  have hset :
      ((Finset.univ.filter fun u : V ↦ (standardSublevel G W t).Reachable v u : Finset V) :
        Set V) = ((standardSublevel G W t).connectedComponentMk v).supp := by
    ext u
    simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, SimpleGraph.reachable_comm]
  rw [← hset, Set.ncard_coe_finset]

/-- Candidate threshold set for `standardSublevel G W`: `{0}` together with all edge weights
`W e` for `e ∈ G.edgeFinset`. -/
private noncomputable def candidateThresholds (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    Finset ℝ≥0 := by
  classical
  exact insert 0 (G.edgeFinset.image W)

private lemma zero_mem_candidateThresholds (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    (0 : ℝ≥0) ∈ candidateThresholds G W := by
  classical
  simp [candidateThresholds]

private lemma weight_mem_candidateThresholds {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {u v : V}
    (huv : G.Adj u v) : W s(u, v) ∈ candidateThresholds G W := by
  classical
  simp only [candidateThresholds, Finset.mem_insert, Finset.mem_image, mem_edgeFinset]
  exact Or.inr ⟨s(u, v), huv, rfl⟩

/-- Every threshold `r : ℝ≥0` reduces to a canonical candidate threshold `r₀ ≤ r` with the exact
same sublevel graph `standardSublevel G W r₀ = standardSublevel G W r`. -/
private lemma exists_candidateThreshold_eq_standardSublevel (G : SimpleGraph V) (W : Sym2 V → ℝ≥0)
    (r : ℝ≥0) :
    ∃ r₀ ∈ candidateThresholds G W, r₀ ≤ r ∧ standardSublevel G W r₀ = standardSublevel G W r := by
  classical
  let S := (candidateThresholds G W).filter (· ≤ r)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_candidateThresholds G W, bot_le⟩⟩
  let r₀ := S.max' hS
  have hr₀_mem : r₀ ∈ S := Finset.max'_mem S hS
  rw [Finset.mem_filter] at hr₀_mem
  refine ⟨r₀, hr₀_mem.1, hr₀_mem.2, le_antisymm (standardSublevel_mono G W hr₀_mem.2) ?_⟩
  intro u v huv
  refine ⟨huv.1, Finset.le_max' S (W s(u, v)) ?_⟩
  exact Finset.mem_filter.mpr ⟨weight_mem_candidateThresholds huv.1, huv.2⟩

/-- The $k$-cluster vertex filtration value $\tau_k(v) := \inf \{t : N_t(v) \ge k\}$ in
`WithTop ℝ≥0` (`⊤` when `v` never belongs to a cluster of size at least `k`). -/
noncomputable def kClusterVertexTime (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (v : V) :
    WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, t = (r : WithTop ℝ≥0) ∧ k ≤ clusterSize G W r v}

/-- Definitional equality for `kClusterVertexTime`. -/
theorem kClusterVertexTime_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (v : V) :
    kClusterVertexTime G W k v =
      sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, t = (r : WithTop ℝ≥0) ∧ k ≤ clusterSize G W r v} := by
  rfl

/-- Right-continuous threshold characterization on finite graphs:
$\tau_k(v) \le r \iff k \le N_r(v)$. -/
theorem kClusterVertexTime_le_coe_iff (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (v : V)
    (r : ℝ≥0) :
    kClusterVertexTime G W k v ≤ (r : WithTop ℝ≥0) ↔ k ≤ clusterSize G W r v := by
  classical
  constructor
  · intro hle
    let C := (candidateThresholds G W).filter fun r₀ ↦ k ≤ clusterSize G W r₀ v
    have hC_ne : C.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hset_empty :
          {t : WithTop ℝ≥0 |
            ∃ r' : ℝ≥0, t = (r' : WithTop ℝ≥0) ∧ k ≤ clusterSize G W r' v} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro r' rfl hk
        obtain ⟨r₀, hr₀_mem, _, hsub⟩ := exists_candidateThreshold_eq_standardSublevel G W r'
        have hk₀ : k ≤ clusterSize G W r₀ v := by
          have hsz : clusterSize G W r₀ v = clusterSize G W r' v := by
            unfold clusterSize; simp [hsub]
          omega
        have : r₀ ∈ C := Finset.mem_filter.mpr ⟨hr₀_mem, hk₀⟩
        rw [hempty] at this
        exact Finset.notMem_empty r₀ this
      rw [kClusterVertexTime_def, hset_empty] at hle
      have htop : sInf (∅ : Set (WithTop ℝ≥0)) = ⊤ := eq_top_iff.mpr (le_sInf fun _ h ↦ h.elim)
      rw [htop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top r) hle
    let rmin := C.min' hC_ne
    have hrmin_mem : rmin ∈ C := Finset.min'_mem C hC_ne
    rw [Finset.mem_filter] at hrmin_mem
    have hlow : (rmin : WithTop ℝ≥0) ≤ kClusterVertexTime G W k v := by
      refine le_sInf ?_
      rintro t ⟨r', rfl, hk'⟩
      obtain ⟨r₀, hr₀_mem, hr₀_le, hsub⟩ := exists_candidateThreshold_eq_standardSublevel G W r'
      have hk₀ : k ≤ clusterSize G W r₀ v := by
        have hsz : clusterSize G W r₀ v = clusterSize G W r' v := by
          unfold clusterSize; simp [hsub]
        omega
      have hrmin_le : rmin ≤ r₀ := Finset.min'_le C r₀ (Finset.mem_filter.mpr ⟨hr₀_mem, hk₀⟩)
      exact WithTop.coe_le_coe.mpr (hrmin_le.trans hr₀_le)
    have hrmin_le_r : rmin ≤ r := WithTop.coe_le_coe.mp (hlow.trans hle)
    exact hrmin_mem.2.trans (clusterSize_mono_time G W hrmin_le_r v)
  · intro hk
    exact sInf_le ⟨r, rfl, hk⟩

/-- Characterization of `kClusterVertexTime G W k v = ⊤`: `v` never reaches cluster size `k`. -/
theorem kClusterVertexTime_eq_top_iff (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (v : V) :
    kClusterVertexTime G W k v = ⊤ ↔ ∀ r : ℝ≥0, clusterSize G W r v < k := by
  constructor
  · intro htop r
    by_contra hge
    push Not at hge
    have hle := (kClusterVertexTime_le_coe_iff G W k v r).mpr hge
    rw [htop] at hle
    exact not_le_of_gt (WithTop.coe_lt_top r) hle
  · intro hall
    refine eq_top_iff.mpr (le_sInf ?_)
    rintro _ ⟨r, rfl, hk⟩
    exact absurd hk (not_le_of_gt (hall r))

/-- For `k ≤ 1`, every vertex enters the $k$-cluster filtration at time `0`. -/
theorem kClusterVertexTime_eq_zero_of_le_one (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {k : ℕ}
    (hk : k ≤ 1) (v : V) : kClusterVertexTime G W k v = 0 := by
  refine le_antisymm ?_ bot_le
  exact (kClusterVertexTime_le_coe_iff G W k v 0).mpr (hk.trans (one_le_clusterSize G W 0 v))

/-- For `k = 1`, $\tau_1(v) = 0$ for every vertex `v`. -/
@[simp, grind =]
theorem kClusterVertexTime_one (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (v : V) :
    kClusterVertexTime G W 1 v = 0 :=
  kClusterVertexTime_eq_zero_of_le_one G W le_rfl v

/-- The $k$-cluster edge filtration value $\tau_k((u, v)) := \max(\tau_k(u), \tau_k(v), W((u, v)))$
in `WithTop ℝ≥0`. -/
noncomputable def kClusterEdgeTime (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (e : Sym2 V) :
    WithTop ℝ≥0 :=
  Sym2.lift
    ⟨fun u v ↦ max (max (kClusterVertexTime G W k u) (kClusterVertexTime G W k v)) (W e),
     fun u v ↦ by simp [max_comm]⟩ e

/-- Evaluation of `kClusterEdgeTime` on `s(u, v)`. -/
@[simp, grind =]
theorem kClusterEdgeTime_mk (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (u v : V) :
    kClusterEdgeTime G W k s(u, v) =
      max (max (kClusterVertexTime G W k u) (kClusterVertexTime G W k v)) (W s(u, v)) := by
  rfl

/-- Characterization of `kClusterEdgeTime G W k s(u, v) ≤ r` for `r : ℝ≥0`. -/
theorem kClusterEdgeTime_mk_le_coe_iff (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (u v : V)
    (r : ℝ≥0) :
    kClusterEdgeTime G W k s(u, v) ≤ (r : WithTop ℝ≥0) ↔
      k ≤ clusterSize G W r u ∧ k ≤ clusterSize G W r v ∧ W s(u, v) ≤ r := by
  simp [kClusterEdgeTime_mk, kClusterVertexTime_le_coe_iff, and_assoc]

/-- The combined $k$-cluster filtration function $\tau_k$ on `V ⊕ Sym2 V` combining vertex and
edge filtration values. -/
noncomputable def kClusterFiltration (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    V ⊕ Sym2 V → WithTop ℝ≥0 :=
  Sum.elim (kClusterVertexTime G W k) (kClusterEdgeTime G W k)

/-- Definitional equality for `kClusterFiltration`. -/
theorem kClusterFiltration_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    kClusterFiltration G W k = Sum.elim (kClusterVertexTime G W k) (kClusterEdgeTime G W k) := by
  rfl

/-- Vertex evaluation of `kClusterFiltration`. -/
@[simp, grind =]
theorem kClusterFiltration_inl (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (v : V) :
    kClusterFiltration G W k (.inl v) = kClusterVertexTime G W k v := by
  rfl

/-- Edge evaluation of `kClusterFiltration`. -/
@[simp, grind =]
theorem kClusterFiltration_inr (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (e : Sym2 V) :
    kClusterFiltration G W k (.inr e) = kClusterEdgeTime G W k e := by
  rfl

/-- The $k$-cluster filtration satisfies the graph filtration compatibility condition. -/
theorem isGraphFiltration_kClusterFiltration (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) :
    IsGraphFiltration G (kClusterFiltration G W k) := by
  intro u v _
  simp

/-- For $k = 1$, the $1$-cluster filtration coincides with the standard filtration
$\mathcal{G}^*$. -/
theorem kClusterFiltration_one_eq_standard (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    kClusterFiltration G W 1 = standardFiltration W := by
  ext x
  rcases x with v | e
  · simp
  · induction e using Sym2.ind with
    | _ u v => simp

/-- **Monotonicity in $k$ (Section 3 Lemma)**: for $k_1 \le k_2$, we have
$\tau_{k_1}(x) \le \tau_{k_2}(x)$ for all $x \in V \oplus \mathrm{Sym2}\, V$, so the sublevel
filtrations $\mathcal{G}^{(k)}_t$ are decreasing in $k$. -/
theorem kClusterFiltration_mono_k (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (x : V ⊕ Sym2 V) :
    kClusterFiltration G W k₁ x ≤ kClusterFiltration G W k₂ x := by
  have hv : ∀ v : V, kClusterVertexTime G W k₁ v ≤ kClusterVertexTime G W k₂ v := by
    intro v
    refine le_sInf ?_
    rintro t ⟨r, rfl, hkr⟩
    exact (kClusterVertexTime_le_coe_iff G W k₁ v r).mpr (hk.trans hkr)
  rcases x with v | e
  · exact hv v
  · induction e using Sym2.ind with
    | _ u v =>
      simp only [kClusterFiltration_inr, kClusterEdgeTime_mk]
      exact max_le_max_right _ (max_le_max (hv u) (hv v))

/-- Antitonicity of the $k$-cluster sublevel graphs in $k$: for $k_1 \le k_2$,
$\mathcal{G}^{(k_2)}_t$ embeds into $\mathcal{G}^{(k_1)}_t$. -/
noncomputable def kClusterSublevelAntiHom (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (t : ℝ≥0) :
    filtrationSublevel G (kClusterFiltration G W k₂) t →g
      filtrationSublevel G (kClusterFiltration G W k₁) t :=
  filtrationSublevelAntiHom G (kClusterFiltration_mono_k G W hk) t

/-- Adding edges or decreasing edge weights lowers (or preserves) $k$-cluster filtration times. -/
theorem kClusterFiltration_anti_graph_weight {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    {W₁ W₂ : Sym2 V → ℝ≥0} (hW : W₂ ≤ W₁) (k : ℕ) (x : V ⊕ Sym2 V) :
    kClusterFiltration G₂ W₂ k x ≤ kClusterFiltration G₁ W₁ k x := by
  have hv : ∀ v : V, kClusterVertexTime G₂ W₂ k v ≤ kClusterVertexTime G₁ W₁ k v := by
    intro v
    refine le_sInf ?_
    rintro t ⟨r, rfl, hk⟩
    exact (kClusterVertexTime_le_coe_iff G₂ W₂ k v r).mpr
      (hk.trans (clusterSize_mono_graph_weight hG hW r v))
  rcases x with v | e
  · exact hv v
  · induction e using Sym2.ind with
    | _ u v =>
      simp only [kClusterFiltration_inr, kClusterEdgeTime_mk]
      exact max_le_max (max_le_max (hv u) (hv v)) (WithTop.coe_le_coe.mpr (hW s(u, v)))

/-- When `G` is connected and `k ≤ Fintype.card V`, every vertex has finite $k$-cluster birth
time. -/
theorem kClusterVertexTime_ne_top_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (W : Sym2 V → ℝ≥0) {k : ℕ} (hk : k ≤ Fintype.card V) (v : V) :
    kClusterVertexTime G W k v ≠ ⊤ := by
  classical
  let t₀ : ℝ≥0 := G.edgeFinset.sup W
  have hsub : G ≤ standardSublevel G W t₀ := by
    intro a b hab
    exact ⟨hab, Finset.le_sup (f := W) (mem_edgeFinset.mpr hab)⟩
  have hsz : clusterSize G W t₀ v = Fintype.card V := by
    unfold clusterSize
    have hall : ∀ u : V, (standardSublevel G W t₀).Reachable v u :=
      fun u ↦ (hG.preconnected v u).mono hsub
    simp [hall]
  have hle : kClusterVertexTime G W k v ≤ (t₀ : WithTop ℝ≥0) :=
    (kClusterVertexTime_le_coe_iff G W k v t₀).mpr (hsz ▸ hk)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-- Real-valued $k$-cluster edge weight $\tau_k(e)$ (defaulting to `0` if `⊤`; when
`G` is connected and `k ≤ Fintype.card V`, every edge has finite `kClusterEdgeTime`). -/
noncomputable def kClusterEdgeWeight (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (e : Sym2 V) :
    ℝ≥0 :=
  (kClusterEdgeTime G W k e).untopD 0

/-- Definitional equality for `kClusterEdgeWeight`. -/
theorem kClusterEdgeWeight_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (k : ℕ) (e : Sym2 V) :
    kClusterEdgeWeight G W k e = (kClusterEdgeTime G W k e).untopD 0 := by
  rfl

/-- When `G` is connected and `k ≤ Fintype.card V`, every edge has finite $k$-cluster weight
`(kClusterEdgeWeight G W k e : WithTop ℝ≥0) = kClusterEdgeTime G W k e`. -/
theorem coe_kClusterEdgeWeight_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (W : Sym2 V → ℝ≥0) {k : ℕ} (hk : k ≤ Fintype.card V) (e : Sym2 V) :
    (kClusterEdgeWeight G W k e : WithTop ℝ≥0) = kClusterEdgeTime G W k e := by
  have hne : kClusterEdgeTime G W k e ≠ ⊤ := by
    induction e using Sym2.ind with
    | _ u v =>
      simp only [kClusterEdgeTime_mk]
      exact max_ne_top (max_ne_top (kClusterVertexTime_ne_top_of_connected hG W hk u)
        (kClusterVertexTime_ne_top_of_connected hG W hk v)) WithTop.coe_ne_top
  rw [kClusterEdgeWeight_def]
  cases h : kClusterEdgeTime G W k e with
  | top => exact absurd h hne
  | coe a => rfl

end KClusterFiltration

section VertexOrder

variable {V : Type*}

/-- **Section 4 Remark 4.1**: given a filtration function `τ : V → WithTop ℝ≥0` (treating undefined
filtration values as `⊤`), the key `v ↦ toLex (τ v, v)` injects `V` into `WithTop ℝ≥0 ×ₗ V`;
when `V` carries a linear order, this induces a canonical total order on `V`. -/
def filtrationVertexKey (τ : V → WithTop ℝ≥0) (v : V) : WithTop ℝ≥0 ×ₗ V :=
  toLex (τ v, v)

/-- Evaluation of `filtrationVertexKey`. -/
theorem filtrationVertexKey_def (τ : V → WithTop ℝ≥0) (v : V) :
    filtrationVertexKey τ v = toLex (τ v, v) := by
  rfl

/-- `filtrationVertexKey τ` is injective, so pullback along `filtrationVertexKey τ` defines a
total order on `V` whenever `V` is linearly ordered. -/
theorem filtrationVertexKey_injective (τ : V → WithTop ℝ≥0) :
    Function.Injective (filtrationVertexKey τ) :=
  fun _ _ h ↦ congrArg (fun x ↦ (ofLex x).2) h

/-- Lexicographical characterization of comparison under `filtrationVertexKey τ`. -/
theorem filtrationVertexKey_le_iff [LinearOrder V] (τ : V → WithTop ℝ≥0) (u v : V) :
    filtrationVertexKey τ u ≤ filtrationVertexKey τ v ↔
      τ u < τ v ∨ (τ u = τ v ∧ u ≤ v) := by
  exact Prod.Lex.toLex_le_toLex

/-- The canonical earliest vertex representative of any nonempty finite vertex set `C` under the
total order induced by `filtrationVertexKey τ`. -/
noncomputable def canonicalComponentRep [LinearOrder V] (τ : V → WithTop ℝ≥0)
    (C : Finset V) (hC : C.Nonempty) : V :=
  Classical.choose (Finset.exists_min_image C (filtrationVertexKey τ) hC)

/-- Every nonempty finite component `C` has a unique canonical representative attaining the minimum
of `filtrationVertexKey τ` (and in particular achieving `min_{x ∈ C} τ x`). -/
theorem canonicalComponentRep_spec [LinearOrder V] (τ : V → WithTop ℝ≥0)
    (C : Finset V) (hC : C.Nonempty) :
    canonicalComponentRep τ C hC ∈ C ∧
      (∀ x ∈ C, filtrationVertexKey τ (canonicalComponentRep τ C hC) ≤ filtrationVertexKey τ x) ∧
      (∀ x ∈ C, τ (canonicalComponentRep τ C hC) ≤ τ x) ∧
      ∀ y ∈ C, (∀ x ∈ C, filtrationVertexKey τ y ≤ filtrationVertexKey τ x) →
        y = canonicalComponentRep τ C hC := by
  have hspec := Classical.choose_spec (Finset.exists_min_image C (filtrationVertexKey τ) hC)
  refine ⟨hspec.1, hspec.2, fun x hx ↦ ?_, fun y hy hmin ↦ ?_⟩
  · rcases (filtrationVertexKey_le_iff τ _ _).mp (hspec.2 x hx) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  · exact filtrationVertexKey_injective τ
      (le_antisymm (hmin _ hspec.1) (hspec.2 y hy))

end VertexOrder

section SpanningTreeInvariance

variable {V : Type*}

/-- Walk lifting along an MST path: if every edge of a walk `p` in `fromEdgeSet T` has weight
`W f ≤ t` and `T ⊆ G.edgeSet`, then every vertex on `p.support` is reachable from the start
vertex in `standardSublevel G W t`. -/
private lemma reachable_of_mem_support_of_edges_le {G : SimpleGraph V} {W : Sym2 V → ℝ≥0}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {t : ℝ≥0}
    {u v : V} (p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v)
    (hp : ∀ f ∈ p.edges, W f ≤ t) {z : V} (hz : z ∈ p.support) :
    (standardSublevel G W t).Reachable u z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact Reachable.refl _
  | cons hab p' ih =>
    rename_i a b c
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Reachable.refl _
    · simp only [fromEdgeSet_adj] at hab
      have hab_G : G.Adj a b := G.mem_edgeSet.mp (hTG hab.1)
      have hab_W : W s(a, b) ≤ t := hp s(a, b) (by simp)
      have hab_sub : (standardSublevel G W t).Adj a b := ⟨hab_G, hab_W⟩
      have hp' : ∀ f ∈ p'.edges, W f ≤ t := fun f hf ↦ hp f (by simp [hf])
      exact hab_sub.reachable.trans (ih hp' hz')

/-- **Section 4 Lemma 4.2**: for any finite connected weighted graph `G` with `k ≤ Fintype.card V`,
every minimum spanning tree `T` of `G` with respect to `W` ($k = 1$) is also a minimum spanning
tree of `G` with respect to the $k$-cluster edge weights `kClusterEdgeWeight G W k`. -/
theorem isSpanningTree_kCluster_of_isSpanningTree_standard [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected)
    (W : Sym2 V → ℝ≥0) {k : ℕ} (hk : k ≤ Fintype.card V) {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree T)
    (hmst : ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
      ∑ e ∈ T, (W e : ℝ) ≤ ∑ e ∈ T', (W e : ℝ))
    (T' : Finset (Sym2 V)) (hT' : G.IsSpanningTree T') :
    ∑ e ∈ T, (kClusterEdgeWeight G W k e : ℝ) ≤
      ∑ e ∈ T', (kClusterEdgeWeight G W k e : ℝ) := by
  have hcyc : ∀ ⦃u v : V⦄, s(u, v) ∈ G.edgeSet \ (T : Set (Sym2 V)) →
      ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, (W f : ℝ) ≤ (W s(u, v) : ℝ) :=
    (spanning_tree_min_cost_iff_cycle_optimality (fun e ↦ (W e : ℝ)) hT.1 hT.2).mp hmst
  refine (spanning_tree_min_cost_iff_cycle_optimality
    (fun e ↦ (kClusterEdgeWeight G W k e : ℝ)) hT.1 hT.2).mpr (fun u v huv p hp f hf ↦ ?_) T' hT'
  let t : ℝ≥0 := kClusterEdgeWeight G W k s(u, v)
  have ht_eq : (t : WithTop ℝ≥0) = kClusterEdgeTime G W k s(u, v) :=
    coe_kClusterEdgeWeight_of_connected hG W hk s(u, v)
  have htau_uv : kClusterEdgeTime G W k s(u, v) ≤ (t : WithTop ℝ≥0) := ht_eq.symm.le
  rw [kClusterEdgeTime_mk_le_coe_iff] at htau_uv
  have hp_le : ∀ g ∈ p.edges, W g ≤ t := fun g hg ↦
    (NNReal.coe_le_coe.mp (hcyc huv p hp g hg)).trans htau_uv.2.2
  induction f using Sym2.ind with
  | _ x y =>
    have hx_mem : x ∈ p.support := Walk.fst_mem_support_of_mem_edges p hf
    have hy_mem : y ∈ p.support := Walk.snd_mem_support_of_mem_edges p hf
    have hux : (standardSublevel G W t).Reachable u x :=
      reachable_of_mem_support_of_edges_le hT.1 p hp_le hx_mem
    have huy : (standardSublevel G W t).Reachable u y :=
      reachable_of_mem_support_of_edges_le hT.1 p hp_le hy_mem
    have hxy_le : kClusterEdgeTime G W k s(x, y) ≤ (t : WithTop ℝ≥0) := by
      rw [kClusterEdgeTime_mk_le_coe_iff]
      refine ⟨?_, ?_, hp_le s(x, y) hf⟩
      · rw [← clusterSize_eq_of_reachable hux]; exact htau_uv.1
      · rw [← clusterSize_eq_of_reachable huy]; exact htau_uv.1
    rw [← coe_kClusterEdgeWeight_of_connected hG W hk s(x, y), WithTop.coe_le_coe] at hxy_le
    exact NNReal.coe_le_coe.mpr hxy_le

end SpanningTreeInvariance

section KDegreeComparison

variable {V : Type*} [Fintype V]

/-- The $m$-degree vertex filtration value $\delta_m(v)$, defined as the infimum threshold $t \ge 0$
at which vertex `v` has at least `m` neighbors in $\mathcal{G}^*_t$. -/
noncomputable def kDegreeVertexTime (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (m : ℕ) (v : V) :
    WithTop ℝ≥0 := by
  classical
  exact sInf {t : WithTop ℝ≥0 |
    ∃ r : ℝ≥0, t = (r : WithTop ℝ≥0) ∧ m ≤ (standardSublevel G W r).degree v}

/-- Definitional equality for `kDegreeVertexTime`. -/
theorem kDegreeVertexTime_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (m : ℕ) (v : V) :
    kDegreeVertexTime G W m v = by
      classical
      exact sInf {t : WithTop ℝ≥0 |
        ∃ r : ℝ≥0, t = (r : WithTop ℝ≥0) ∧ m ≤ (standardSublevel G W r).degree v} := by
  rfl

/-- **Section 5.1 Observation 2**: for every $k \ge 1$ and every vertex $v \in V$,
$\tau_k(v) \le \delta_{k-1}(v)$ (having $k - 1$ neighbors in $\mathcal{G}^*_r$ implies lying in a
connected component of at least $k$ vertices). -/
theorem kClusterVertexTime_le_kDegreeVertexTime (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) {k : ℕ}
    (hk : 1 ≤ k) (v : V) :
    kClusterVertexTime G W k v ≤ kDegreeVertexTime G W (k - 1) v := by
  classical
  refine le_sInf ?_
  rintro t ⟨r, rfl, hdeg⟩
  refine (kClusterVertexTime_le_coe_iff G W k v r).mpr ?_
  let N : Finset V := insert v ((standardSublevel G W r).neighborFinset v)
  have hv_not : v ∉ (standardSublevel G W r).neighborFinset v :=
    (standardSublevel G W r).notMem_neighborFinset_self v
  have hN_card : N.card = (standardSublevel G W r).degree v + 1 := by
    simp [N, Finset.card_insert_of_notMem hv_not]
  have hsub : ∀ u ∈ N, (standardSublevel G W r).Reachable v u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Reachable.refl _
    · exact Adj.reachable (((standardSublevel G W r).mem_neighborFinset v u).mp hu')
  have hN_le : N.card ≤ clusterSize G W r v := by
    unfold clusterSize
    have hcard : Fintype.card {u : V // u ∈ N} = N.card := Fintype.card_coe N
    rw [← hcard]
    refine Fintype.card_le_of_injective
      (fun u : {u : V // u ∈ N} ↦
        (⟨u.1, hsub u.1 u.2⟩ : {w : V // (standardSublevel G W r).Reachable v w}))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  omega

/-- **Section 5.1 Observation 1**: unlike the $k$-degree filtration, the $k$-cluster filtration
value $\tau_k(v)$ is non-local — two weighted graphs on `Fin 3` can have identical edges and edge
weights incident to vertex `0`, yet strictly different `kClusterVertexTime` at `k = 3`. -/
theorem exists_kCluster_nonlocal_same_incident_edges :
    ∃ (G₁ G₂ : SimpleGraph (Fin 3)) (W : Sym2 (Fin 3) → ℝ≥0),
      (∀ u : Fin 3, G₁.Adj 0 u ↔ G₂.Adj 0 u) ∧
      kClusterVertexTime G₁ W 3 0 ≠ kClusterVertexTime G₂ W 3 0 := by
  let G₁ : SimpleGraph (Fin 3) := SimpleGraph.edge (0 : Fin 3) 1
  let G₂ : SimpleGraph (Fin 3) := SimpleGraph.edge (0 : Fin 3) 1 ⊔ SimpleGraph.edge (1 : Fin 3) 2
  let W : Sym2 (Fin 3) → ℝ≥0 := fun _ ↦ 1
  refine ⟨G₁, G₂, W, ?_, ?_⟩
  · intro u
    fin_cases u <;> simp [G₁, G₂, SimpleGraph.edge_adj]
  · have h₂ : kClusterVertexTime G₂ W 3 0 ≤ (1 : ℝ≥0) := by
      rw [kClusterVertexTime_le_coe_iff]
      have h01 : (standardSublevel G₂ W 1).Adj 0 1 := by
        refine ⟨Or.inl ?_, le_rfl⟩
        simp [SimpleGraph.edge_adj]
      have h12 : (standardSublevel G₂ W 1).Adj 1 2 := by
        refine ⟨Or.inr ?_, le_rfl⟩
        simp [SimpleGraph.edge_adj]
      have hall : ∀ u : Fin 3, (standardSublevel G₂ W 1).Reachable 0 u := by
        intro u
        fin_cases u
        · exact Reachable.refl 0
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
      unfold clusterSize
      simp [hall]
    have h₁ : kClusterVertexTime G₁ W 3 0 = ⊤ := by
      rw [kClusterVertexTime_eq_top_iff]
      intro r
      have hnot2 : ¬ (standardSublevel G₁ W r).Reachable 0 2 := by
        intro hreach
        have hreach1 : G₁.Reachable 0 2 := hreach.mono (standardSublevel_le G₁ W r)
        obtain ⟨p⟩ := hreach1
        have hstep : ∀ v : Fin 3, G₁.Adj 2 v → False := by
          intro v hv
          fin_cases v <;> simp [G₁, SimpleGraph.edge_adj] at hv
        cases p.reverse with
        | cons hadj _ => exact hstep _ hadj
      have hle2 : clusterSize G₁ W r 0 ≤ 2 := by
        classical
        rw [clusterSize_eq_card_filter]
        have hsub : (Finset.univ.filter fun u : Fin 3 ↦ (standardSublevel G₁ W r).Reachable 0 u) ⊆
            ({0, 1} : Finset (Fin 3)) := by
          intro u hu
          rw [Finset.mem_filter] at hu
          fin_cases u
          · decide
          · decide
          · exact absurd hu.2 hnot2
        exact (Finset.card_le_card hsub).trans (by decide)
      omega
    rw [h₁]
    intro heq
    rw [← heq] at h₂
    exact not_le_of_gt (WithTop.coe_lt_top (1 : ℝ≥0)) h₂

end KDegreeComparison

end Papers.arxiv_2310_00350
