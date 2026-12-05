module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Definitions, Multigraph Fusion, and Deterministic Dynamics of $m$-ary Hooking Networks

This module formalizes the foundational objects, multigraph hooking (fusion) operation, and
deterministic evolution equations of random $m$-ary hooking networks from Bhutani, Kalpathy, and
Mahmoud (`arXiv:2308.03857v1`, Sections 1 and 3--4) under standard Lean axioms. A finite connected
seed multigraph `G₀` (represented via `Graph V E` to support self-loops and parallel edges as in
the seed examples of the paper) has `k` distinct vertex degrees `d₁ < d₂ < ⋯ < dₖ` with positive
multiplicities `n₁, …, nₖ` summing to `τ₀` and a designated hook vertex `hook` of degree `h = dᵢ`.
At each discrete step, a fresh copy of the seed is adjoined by fusing its hook into an active
latch vertex that has recruited strictly fewer than `m` times.

## Main declarations

* `Papers.arxiv_2308_03857.HookingSeed`: finite connected seed multigraph equipped with its
  sorted distinct degree spectrum, multiplicities, and designated hook vertex.
* `Papers.arxiv_2308_03857.HookingSeed.hookGraph`: explicit multigraph fusion adjoining a fresh
  copy of the seed at a chosen latch vertex, proved to preserve connectivity, add `τ₀ - 1`
  vertices, and update vertex degrees additively at the latch while preserving all other degrees.
* `Papers.arxiv_2308_03857.HookingState`, `initialState`, `hookingStep`,
  `ValidHookingTrajectory`: exact active/inactive degree counts `Dₙ`, active virtual node counts
  `Xₙ`, and cumulative draw counts `Yₙ` along any sequence of `n` hooking operations.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 1.1 (`The m-ary hooking network`, lines 320--366) and Section 1.3: `HookingSeed`,
  `HookingSeed.tau0`, `HookingSeed.hookDegree`,
  `HookingSeed.admissibleDegree`, `HookingSeed.vertexCount`, `HookingSeed.activeVirtualCount`,
  `HookingSeed.hookGraph`.
* Section 3 (`\label{Sec:urnunderlying}`, lines 835--997): `HookingState`, `initialState`,
  `hookingStep`, `HookingState.virtualVec`, `HookingState.drawVec`, `HookingState.degreeVec`.
* Section 4 (`\label{Sec:Gaussian}`, lines 1246--1345):
  `ValidHookingTrajectory.totalVertices_eq`, `ValidHookingTrajectory.inactiveCount_eq_drawCount`.

## Formalization Notes

In the proof of the strong law (`\label{Thm:strong}`, line 1343 of `main.tex`), the source prose
writes `Y_{n,j+mk} = D_{n, d_j + mh}`; because `Yₙ` has `mk` components indexed by `j + sk`
(`j ∈ [k]`, `0 ≤ s ≤ m - 1`), the saturated count corresponds to `Y_{n, j + (m - 1)k}`, formalized
here as `ValidHookingTrajectory.inactiveCount_eq_drawCount`.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2308_03857

/-! ### Seed Multigraph and Combinatorial Invariants -/

/-- A finite connected seed multigraph `G₀` for an `m`-ary hooking network, carrying its sorted
distinct vertex degrees `d₁ < d₂ < ⋯ < dₖ`, positive multiplicities `n₁, …, nₖ`, and designated
hook vertex `hook` of degree `dᵢ`. -/
structure HookingSeed (V : Type*) (E : Type*) where
  /-- Underlying multigraph (allowing self-loops and parallel edges). -/
  G : Graph V E
  /-- Every element of `V` is a vertex of `G`. -/
  vertexSet_eq_univ : G.vertexSet = Set.univ
  /-- The seed multigraph is connected. -/
  connected : G.Connected
  /-- Number `k ≥ 1` of distinct vertex degrees in the seed. -/
  numDistinctDegrees : ℕ
  /-- Positivity `k > 0`. -/
  numDistinctDegrees_pos : 0 < numDistinctDegrees
  /-- Sorted distinct degrees `d₁ < d₂ < ⋯ < dₖ` occurring in the seed. -/
  deg : Fin numDistinctDegrees → ℕ
  /-- Strict monotonicity of the distinct degree list. -/
  deg_strictMono : StrictMono deg
  /-- Number `nⱼ` of vertices of degree `dⱼ` in the seed. -/
  mult : Fin numDistinctDegrees → ℕ
  /-- Every listed degree occurs at least once in the seed. -/
  mult_pos : ∀ j, 0 < mult j
  /-- Index `i` of the hook vertex's degree `h = dᵢ`. -/
  hookIdx : Fin numDistinctDegrees
  /-- Designated hook vertex in `V`. -/
  hook : V
  /-- Compatibility of `hook` and `hookIdx`: `G.degree hook = deg hookIdx`. -/
  degree_hook : G.degree hook = deg hookIdx
  /-- Compatibility of `deg` and `mult` with the actual multigraph degrees of `G`. -/
  degree_card_eq : ∀ (d : ℕ) [Fintype V],
    (Finset.univ.filter fun x : V ↦ G.degree x = d).card =
      ∑ j : Fin numDistinctDegrees, if deg j = d then mult j else 0

namespace HookingSeed

variable {V E : Type*}

/-- Total number of vertices `τ₀ = ∑_{j=1}^k nⱼ` in the seed multigraph. -/
def tau0 (S : HookingSeed V E) : ℕ :=
  ∑ j : Fin S.numDistinctDegrees, S.mult j

theorem tau0_def (S : HookingSeed V E) :
    S.tau0 = ∑ j : Fin S.numDistinctDegrees, S.mult j := by rfl

/-- The seed has at least one vertex (`0 < τ₀`). -/
theorem tau0_pos (S : HookingSeed V E) : 0 < S.tau0 := by
  let j₀ : Fin S.numDistinctDegrees := ⟨0, S.numDistinctDegrees_pos⟩
  rw [S.tau0_def]
  exact lt_of_lt_of_le (S.mult_pos j₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀))

/-- When `V` is finite, `τ₀` equals `Fintype.card V`. -/
theorem tau0_eq_card (S : HookingSeed V E) [Fintype V] :
    S.tau0 = Fintype.card V := by
  classical
  rw [S.tau0_def]
  have hpart :
      (Finset.univ : Finset V).card =
        ∑ d ∈ Finset.image S.deg Finset.univ,
          (Finset.univ.filter fun x : V ↦ S.G.degree x = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and,
        Finset.mem_filter, true_iff]
      by_contra! hne
      have hcard0 :
          (Finset.univ.filter fun y : V ↦ S.G.degree y = S.G.degree x).card = 0 := by
        rw [S.degree_card_eq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right_iff]
        intro hjd
        exact absurd hjd.symm (hne (S.deg j) ⟨j, rfl⟩)
      rw [Finset.card_eq_zero] at hcard0
      have hx : x ∈ Finset.univ.filter fun y : V ↦ S.G.degree y = S.G.degree x := by simp
      rw [hcard0] at hx
      exact Finset.notMem_empty x hx
    · intro d₁ _ d₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [Finset.card_univ] at hpart
  rw [hpart, Finset.sum_image (fun a _ b _ hab ↦ S.deg_strictMono.injective hab)]
  simp_rw [S.degree_card_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (S.deg_strictMono.injective.ne hlj.symm)
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Every vertex `x : V` of a finite seed has degree equal to `S.deg j` for some index `j`. -/
theorem exists_deg_eq (S : HookingSeed V E) [Finite V] (x : V) :
    ∃ j : Fin S.numDistinctDegrees, S.deg j = S.G.degree x := by
  classical
  cases nonempty_fintype V
  by_contra! hne
  have hcard0 : (Finset.univ.filter fun y : V ↦ S.G.degree y = S.G.degree x).card = 0 := by
    rw [S.degree_card_eq]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    exact fun h ↦ absurd h (hne j)
  rw [Finset.card_eq_zero] at hcard0
  have hx : x ∈ Finset.univ.filter fun y : V ↦ S.G.degree y = S.G.degree x := by simp
  rw [hcard0] at hx
  exact Finset.notMem_empty x hx

/-- Degree `h = dᵢ` of the designated hook vertex in the seed. -/
def hookDegree (S : HookingSeed V E) : ℕ :=
  S.deg S.hookIdx

theorem hookDegree_def (S : HookingSeed V E) : S.hookDegree = S.deg S.hookIdx := by rfl

/-- Admissible vertex degree `dⱼ + s h` of a node originating with degree `dⱼ` after recruiting
`s` times. -/
def admissibleDegree (S : HookingSeed V E) (j : Fin S.numDistinctDegrees) (s : ℕ) : ℕ :=
  S.deg j + s * S.hookDegree

theorem admissibleDegree_def (S : HookingSeed V E) (j : Fin S.numDistinctDegrees) (s : ℕ) :
    S.admissibleDegree j s = S.deg j + s * S.hookDegree := by rfl

@[simp]
theorem admissibleDegree_apply (S : HookingSeed V E) (j : Fin S.numDistinctDegrees) (s : ℕ) :
    S.admissibleDegree j s = S.deg j + s * S.hookDegree := by rfl

/-- Total number of vertices `τₙ = (τ₀ - 1)n + τ₀` in the hooking network at age `n`. -/
def vertexCount (S : HookingSeed V E) (n : ℕ) : ℕ :=
  (S.tau0 - 1) * n + S.tau0

theorem vertexCount_def (S : HookingSeed V E) (n : ℕ) :
    S.vertexCount n = (S.tau0 - 1) * n + S.tau0 := by rfl

@[simp]
theorem vertexCount_zero (S : HookingSeed V E) : S.vertexCount 0 = S.tau0 := by
  simp [vertexCount_def]

/-- Each hooking step adds `τ₀ - 1` new vertices (fusing the new copy's hook into the latch). -/
theorem vertexCount_succ (S : HookingSeed V E) (n : ℕ) :
    S.vertexCount (n + 1) = S.vertexCount n + (S.tau0 - 1) := by
  simp only [vertexCount_def]
  ring

/-- Total number of active virtual insertion positions `(m τ₀ - m - 1) n + m τ₀` at age `n`. -/
def activeVirtualCount (S : HookingSeed V E) (m n : ℕ) : ℕ :=
  (m * S.tau0 - m - 1) * n + m * S.tau0

theorem activeVirtualCount_def (S : HookingSeed V E) (m n : ℕ) :
    S.activeVirtualCount m n = (m * S.tau0 - m - 1) * n + m * S.tau0 := by rfl

@[simp]
theorem activeVirtualCount_zero (S : HookingSeed V E) (m : ℕ) :
    S.activeVirtualCount m 0 = m * S.tau0 := by
  simp [activeVirtualCount_def]

/-- Each step increases the active virtual node count by the balance factor `m τ₀ - m - 1`. -/
theorem activeVirtualCount_succ (S : HookingSeed V E) (m n : ℕ) :
    S.activeVirtualCount m (n + 1) = S.activeVirtualCount m n + (m * S.tau0 - m - 1) := by
  simp only [activeVirtualCount_def]
  ring

/-! ### Explicit Multigraph Fusion (`hookGraph`) -/

/-- Vertex embedding of the incoming seed copy into `V₁ ⊕ {w : V // w ≠ S.hook}`, identifying
`S.hook` with the chosen latch vertex `v : V₁` and adjoining all non-hook seed vertices. -/
noncomputable def embedSeed (S : HookingSeed V E) {V₁ : Type*} (v : V₁) (w : V) :
    V₁ ⊕ {u : V // u ≠ S.hook} := by
  classical
  exact if hw : w = S.hook then Sum.inl v else Sum.inr ⟨w, hw⟩

@[simp]
theorem embedSeed_hook (S : HookingSeed V E) {V₁ : Type*} (v : V₁) :
    S.embedSeed v S.hook = Sum.inl v := by
  simp [embedSeed]

theorem embedSeed_of_ne (S : HookingSeed V E) {V₁ : Type*} (v : V₁) {w : V} (hw : w ≠ S.hook) :
    S.embedSeed v w = Sum.inr ⟨w, hw⟩ := by
  simp [embedSeed, hw]

theorem embedSeed_injective (S : HookingSeed V E) {V₁ : Type*} (v : V₁) :
    Function.Injective (S.embedSeed v) := by
  classical
  intro a b hab
  dsimp [embedSeed] at hab
  by_cases ha : a = S.hook <;> by_cases hb : b = S.hook
  · exact ha.trans hb.symm
  · simp [ha, hb] at hab
  · simp [ha, hb] at hab
  · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq] at hab
    exact congrArg Subtype.val hab

/-- Multigraph obtained by fusing `S.hook` of a fresh copy of `S.G` into vertex `v` of `H`. -/
noncomputable def hookGraph (S : HookingSeed V E) {V₁ E₁ : Type*} (H : Graph V₁ E₁) (v : V₁) :
    Graph (V₁ ⊕ {u : V // u ≠ S.hook}) (E₁ ⊕ E) where
  vertexSet := (Sum.inl '' V(H)) ∪ Set.range (S.embedSeed v)
  edgeSet := (Sum.inl '' E(H)) ∪ (Sum.inr '' E(S.G))
  IsLink e x y :=
    match e with
    | Sum.inl e₁ => (H.map Sum.inl).IsLink e₁ x y
    | Sum.inr e₀ => (S.G.map (S.embedSeed v)).IsLink e₀ x y
  isLink_symm := by
    rintro (e₁ | e₀) _
    · exact ⟨fun _ _ h ↦ h.symm⟩
    · exact ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e₁ | e₀) _ _ _ _ h1 h2
    · exact (H.map Sum.inl).eq_or_eq_of_isLink_of_isLink h1 h2
    · exact (S.G.map (S.embedSeed v)).eq_or_eq_of_isLink_of_isLink h1 h2
  edge_mem_iff_exists_isLink := by
    rintro (e₁ | e₀)
    · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
        and_false, exists_false, or_false]
      rw [H.edge_mem_iff_exists_isLink]
      exact ⟨fun ⟨x, y, h⟩ ↦ ⟨Sum.inl x, Sum.inl y, h.map Sum.inl⟩,
        fun ⟨_, _, a, b, h, _, _⟩ ↦ ⟨a, b, h⟩⟩
    · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or]
      rw [S.G.edge_mem_iff_exists_isLink]
      exact ⟨fun ⟨x, y, h⟩ ↦ ⟨S.embedSeed v x, S.embedSeed v y, h.map (S.embedSeed v)⟩,
        fun ⟨_, _, a, b, h, _, _⟩ ↦ ⟨a, b, h⟩⟩
  left_mem_of_isLink := by
    rintro (e₁ | e₀) x y h
    · exact Or.inl (by simpa using h.left_mem)
    · rcases h with ⟨a, _, _, rfl, _⟩
      exact Or.inr ⟨a, rfl⟩

@[simp]
theorem hookGraph_vertexSet_of_univ (S : HookingSeed V E) {V₁ E₁ : Type*}
    (H : Graph V₁ E₁) (hH : V(H) = Set.univ) (v : V₁) :
    V(S.hookGraph H v) = Set.univ := by
  ext (x | ⟨w, hw⟩)
  · simp [hookGraph, hH]
  · simp only [hookGraph, Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_univ, iff_true]
    exact Or.inr ⟨w, S.embedSeed_of_ne v hw⟩

/-- Fusing a connected seed into a connected network preserves multigraph connectedness. -/
theorem hookGraph_connected (S : HookingSeed V E) {V₁ E₁ : Type*}
    (H : Graph V₁ E₁) (hH_univ : V(H) = Set.univ) (hH_conn : H.Connected) (v : V₁) :
    (S.hookGraph H v).Connected := by
  have huniv : V(S.hookGraph H v) = Set.univ := S.hookGraph_vertexSet_of_univ H hH_univ v
  rw [Graph.connected_iff_forall_closed ⟨Sum.inl v, by simp [huniv]⟩]
  intro K hK ⟨z₀, hz₀⟩
  refine le_antisymm hK.le (hK.isInducedSubgraph.le_of_le_subset le_rfl ?_)
  let φH : H.Hom (S.hookGraph H v) :=
    { vertexFun := fun x ↦ ⟨Sum.inl x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
      edgeFun := fun e ↦ ⟨Sum.inl e.1, Or.inl ⟨e.1, e.2, rfl⟩⟩
      map_isLink := fun _ _ _ h ↦ h.map Sum.inl }
  let φS : S.G.Hom (S.hookGraph H v) :=
    { vertexFun := fun u ↦ ⟨S.embedSeed v u.1, Or.inr ⟨u.1, rfl⟩⟩
      edgeFun := fun e ↦ ⟨Sum.inr e.1, Or.inr ⟨e.1, e.2, rfl⟩⟩
      map_isLink := fun _ _ _ h ↦ h.map (S.embedSeed v) }
  have hreach_inl : ∀ x y : V₁, (S.hookGraph H v).Reachable (Sum.inl x) (Sum.inl y) := by
    intro x y
    have hxy : H.Reachable x y :=
      hH_conn.reachable (by simp [hH_univ]) (by simp [hH_univ])
    exact φH.map_reachable hxy
  have hreach_seed : ∀ w : V,
      (S.hookGraph H v).Reachable (Sum.inl v) (S.embedSeed v w) := by
    intro w
    have hw : S.G.Reachable S.hook w :=
      S.connected.reachable (by simp [S.vertexSet_eq_univ]) (by simp [S.vertexSet_eq_univ])
    simpa [φS] using φS.map_reachable hw
  have hreach_v : ∀ z : V₁ ⊕ {u : V // u ≠ S.hook},
      (S.hookGraph H v).Reachable (Sum.inl v) z := by
    rintro (x | ⟨w, hw⟩)
    · exact hreach_inl v x
    · simpa [S.embedSeed_of_ne v hw] using hreach_seed w
  intro z _
  exact hK.mem_vertexSet_of_reachable hz₀ ((hreach_v z₀).symm.trans (hreach_v z))

/-- Vertex cardinality increases by `τ₀ - 1` upon fusing a copy of `S`. -/
theorem card_hookGraph_vertices (S : HookingSeed V E) [Fintype V] (V₁ : Type*) [Fintype V₁] :
    by classical exact
      Fintype.card (V₁ ⊕ {u : V // u ≠ S.hook}) = Fintype.card V₁ + (S.tau0 - 1) := by
  classical
  rw [Fintype.card_sum, S.tau0_eq_card]
  have hcard : Fintype.card {u : V // u ≠ S.hook} = Fintype.card V - 1 := by
    simp
  rw [hcard]

/-- Degree of the latch vertex `Sum.inl v` increases by `S.hookDegree` upon fusing `S`. -/
theorem hookGraph_degree_latch (S : HookingSeed V E) {V₁ E₁ : Type*}
    [Finite E] [Finite E₁] (H : Graph V₁ E₁) (v : V₁) :
    (S.hookGraph H v).degree (Sum.inl v) = H.degree v + S.hookDegree := by
  have hinc : (S.hookGraph H v).incidenceSet (Sum.inl v) =
      (Sum.inl '' H.incidenceSet v) ∪ (Sum.inr '' S.G.incidenceSet S.hook) := by
    ext (e₁ | e₀)
    · simp only [hookGraph, Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc,
        Set.mem_union, Set.mem_image, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false, exists_eq_right]
      constructor
      · rintro ⟨_, a, b, hab, ha, rfl⟩
        rw [Sum.inl.inj ha] at hab
        exact ⟨b, hab⟩
      · rintro ⟨y, hy⟩
        exact ⟨Sum.inl y, hy.map Sum.inl⟩
    · simp only [hookGraph, Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc,
        Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        false_or, exists_eq_right]
      constructor
      · rintro ⟨_, a, b, hab, ha, rfl⟩
        have ha' : a = S.hook := S.embedSeed_injective v (ha.trans (S.embedSeed_hook v).symm)
        rw [ha'] at hab
        exact ⟨b, hab⟩
      · rintro ⟨y, hy⟩
        exact ⟨S.embedSeed v y, S.embedSeed_hook v ▸ hy.map (S.embedSeed v)⟩
  have hloop : (S.hookGraph H v).loopSet (Sum.inl v) =
      (Sum.inl '' H.loopSet v) ∪ (Sum.inr '' S.G.loopSet S.hook) := by
    ext (e₁ | e₀)
    · simp only [hookGraph, Graph.loopSet, Set.mem_ofPred_eq, Graph.IsLoopAt,
        Set.mem_union, Set.mem_image, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false, exists_eq_right]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rw [Sum.inl.inj ha, Sum.inl.inj hb] at hab
        exact hab
      · intro h
        exact h.map Sum.inl
    · simp only [hookGraph, Graph.loopSet, Set.mem_ofPred_eq, Graph.IsLoopAt,
        Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        false_or, exists_eq_right]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        have ha' : a = S.hook := S.embedSeed_injective v (ha.trans (S.embedSeed_hook v).symm)
        have hb' : b = S.hook := S.embedSeed_injective v (hb.trans (S.embedSeed_hook v).symm)
        rw [ha', hb'] at hab
        exact hab
      · intro h
        simpa [S.embedSeed_hook] using h.map (S.embedSeed v)
  have hfinH : (H.incidenceSet v).Finite := Set.toFinite _
  have hfinS : (S.G.incidenceSet S.hook).Finite := Set.toFinite _
  have hfin : ((S.hookGraph H v).incidenceSet (Sum.inl v)).Finite := by
    rw [hinc]
    exact (hfinH.image _).union (hfinS.image _)
  have hhook_deg : S.hookDegree = S.G.degree S.hook := by
    rw [S.hookDegree_def, S.degree_hook]
  rw [Graph.degree_eq_ncard_add_ncard hfin, Graph.degree_eq_ncard_add_ncard hfinH,
    hhook_deg, Graph.degree_eq_ncard_add_ncard hfinS, hinc, hloop]
  have hdisj1 : Disjoint (Sum.inl '' H.incidenceSet v : Set (E₁ ⊕ E))
      (Sum.inr '' S.G.incidenceSet S.hook) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by cases h1.trans h2.symm
  have hdisj2 : Disjoint (Sum.inl '' H.loopSet v : Set (E₁ ⊕ E))
      (Sum.inr '' S.G.loopSet S.hook) :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by cases h1.trans h2.symm
  rw [Set.ncard_union_eq hdisj1 (hfinH.image _) (hfinS.image _),
    Set.ncard_union_eq hdisj2 ((Set.toFinite _).image _) ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  omega

/-- Degree of every non-latch vertex `Sum.inl x` (`x ≠ v`) is unchanged under `hookGraph`. -/
theorem hookGraph_degree_inl_of_ne (S : HookingSeed V E) {V₁ E₁ : Type*}
    [Finite E₁] (H : Graph V₁ E₁) {v x : V₁} (hxv : x ≠ v) :
    (S.hookGraph H v).degree (Sum.inl x) = H.degree x := by
  have hnot_seed : ∀ w : V, S.embedSeed v w ≠ Sum.inl x := by
    classical
    intro w hw
    dsimp [embedSeed] at hw
    by_cases hwh : w = S.hook
    · simp only [hwh, ↓reduceDIte, Sum.inl.injEq] at hw
      exact hxv hw.symm
    · simp [hwh] at hw
  have hinc : (S.hookGraph H v).incidenceSet (Sum.inl x) = Sum.inl '' H.incidenceSet x := by
    ext (e₁ | e₀)
    · simp only [hookGraph, Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc,
        Set.mem_image, Sum.inl.injEq, exists_eq_right]
      constructor
      · rintro ⟨_, a, b, hab, ha, rfl⟩
        rw [Sum.inl.inj ha] at hab
        exact ⟨b, hab⟩
      · rintro ⟨y, hy⟩
        exact ⟨Sum.inl y, hy.map Sum.inl⟩
    · simp only [hookGraph, Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc,
        Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨_, a, _, _, ha, _⟩
      exact hnot_seed a ha
  have hloop : (S.hookGraph H v).loopSet (Sum.inl x) = Sum.inl '' H.loopSet x := by
    ext (e₁ | e₀)
    · simp only [hookGraph, Graph.loopSet, Set.mem_ofPred_eq, Graph.IsLoopAt,
        Set.mem_image, Sum.inl.injEq, exists_eq_right]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        rw [Sum.inl.inj ha, Sum.inl.inj hb] at hab
        exact hab
      · intro h
        exact h.map Sum.inl
    · simp only [hookGraph, Graph.loopSet, Set.mem_ofPred_eq, Graph.IsLoopAt,
        Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨a, _, _, ha, _⟩
      exact hnot_seed a ha
  have hfinH : (H.incidenceSet x).Finite := Set.toFinite _
  have hfin : ((S.hookGraph H v).incidenceSet (Sum.inl x)).Finite := by
    rw [hinc]
    exact hfinH.image _
  rw [Graph.degree_eq_ncard_add_ncard hfin,
    Graph.degree_eq_ncard_add_ncard hfinH, hinc, hloop,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Degree of every newly adjoined non-hook seed vertex `Sum.inr w` equals its seed degree
`S.G.degree w.1`. -/
theorem hookGraph_degree_inr (S : HookingSeed V E) {V₁ E₁ : Type*}
    [Finite E] (H : Graph V₁ E₁) (v : V₁) (w : {u : V // u ≠ S.hook}) :
    (S.hookGraph H v).degree (Sum.inr w) = S.G.degree w.1 := by
  have hinc : (S.hookGraph H v).incidenceSet (Sum.inr w) = Sum.inr '' S.G.incidenceSet w.1 := by
    ext (e₁ | e₀)
    · simp only [hookGraph, Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc,
        Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨_, _, _, _, ha, _⟩
      cases ha
    · simp only [hookGraph, Graph.incidenceSet, Set.mem_ofPred_eq, Graph.Inc,
        Set.mem_image, Sum.inr.injEq, exists_eq_right]
      constructor
      · rintro ⟨_, a, b, hab, ha, rfl⟩
        have ha' : a = w.1 :=
          S.embedSeed_injective v (ha.trans (S.embedSeed_of_ne v w.2).symm)
        rw [ha'] at hab
        exact ⟨b, hab⟩
      · rintro ⟨y, hy⟩
        exact ⟨S.embedSeed v y, S.embedSeed_of_ne v w.2 ▸ hy.map (S.embedSeed v)⟩
  have hloop : (S.hookGraph H v).loopSet (Sum.inr w) = Sum.inr '' S.G.loopSet w.1 := by
    ext (e₁ | e₀)
    · simp only [hookGraph, Graph.loopSet, Set.mem_ofPred_eq, Graph.IsLoopAt,
        Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨_, _, _, ha, _⟩
      cases ha
    · simp only [hookGraph, Graph.loopSet, Set.mem_ofPred_eq, Graph.IsLoopAt,
        Set.mem_image, Sum.inr.injEq, exists_eq_right]
      constructor
      · rintro ⟨a, b, hab, ha, hb⟩
        have ha' : a = w.1 :=
          S.embedSeed_injective v (ha.trans (S.embedSeed_of_ne v w.2).symm)
        have hb' : b = w.1 :=
          S.embedSeed_injective v (hb.trans (S.embedSeed_of_ne v w.2).symm)
        rw [ha', hb'] at hab
        exact hab
      · intro h
        simpa [S.embedSeed_of_ne v w.2] using h.map (S.embedSeed v)
  have hfinS : (S.G.incidenceSet w.1).Finite := Set.toFinite _
  have hfin : ((S.hookGraph H v).incidenceSet (Sum.inr w)).Finite := by
    rw [hinc]
    exact hfinS.image _
  rw [Graph.degree_eq_ncard_add_ncard hfin,
    Graph.degree_eq_ncard_add_ncard hfinS, hinc, hloop,
    Set.ncard_image_of_injective _ Sum.inr_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

end HookingSeed

/-! ### Deterministic Hooking Network and Pólya Urn State Dynamics -/

section Trajectory

variable {m k n : ℕ}

/-- Exact vertex-type and urn-ball state of an `m`-ary hooking network with `k` initial degree
classes at age `n`. -/
structure HookingState (m k : ℕ) where
  /-- Number `Dₙ(dⱼ + s h)` of active vertices of initial degree `dⱼ` having recruited `s < m`
  times. -/
  activeCount : Fin m → Fin k → ℕ
  /-- Number `Dₙ(dⱼ + m h)` of saturated (inactive) vertices of initial degree `dⱼ`. -/
  inactiveCount : Fin k → ℕ
  /-- Cumulative number `Yₙ(j + s k)` of draws of color `(s, j)` in steps `1, …, n`. -/
  drawCount : Fin m → Fin k → ℕ

namespace HookingState

/-- Real-valued vector `Xₙ ∈ ℝ^{mk}` of virtual nodes (balls in the Pólya urn), satisfying
`Xₙ(s, j) = (m - s) Dₙ(dⱼ + s h)`. -/
def virtualVec (st : HookingState m k) : Fin m × Fin k → ℝ :=
  fun p ↦ ((m - p.1.val : ℕ) : ℝ) * (st.activeCount p.1 p.2 : ℝ)

theorem virtualVec_def (st : HookingState m k) :
    st.virtualVec = fun p ↦ ((m - p.1.val : ℕ) : ℝ) * (st.activeCount p.1 p.2 : ℝ) := by rfl

@[simp]
theorem virtualVec_apply (st : HookingState m k) (p : Fin m × Fin k) :
    st.virtualVec p = ((m - p.1.val : ℕ) : ℝ) * (st.activeCount p.1 p.2 : ℝ) := by rfl

/-- Real-valued vector `Yₙ ∈ ℝ^{mk}` of cumulative color draws in the Pólya urn. -/
def drawVec (st : HookingState m k) : Fin m × Fin k → ℝ :=
  fun p ↦ (st.drawCount p.1 p.2 : ℝ)

theorem drawVec_def (st : HookingState m k) :
    st.drawVec = fun p ↦ (st.drawCount p.1 p.2 : ℝ) := by rfl

@[simp]
theorem drawVec_apply (st : HookingState m k) (p : Fin m × Fin k) :
    st.drawVec p = (st.drawCount p.1 p.2 : ℝ) := by rfl

/-- Real-valued vector `Dₙ ∈ ℝ^{(m+1)k}` of node counts stratified by initial degree class `j`
and recruitment count `s ∈ {0, …, m}`. -/
def degreeVec (st : HookingState m k) : Fin (m + 1) × Fin k → ℝ :=
  fun p ↦
    if h : p.1.val < m then (st.activeCount ⟨p.1.val, h⟩ p.2 : ℝ)
    else (st.inactiveCount p.2 : ℝ)

theorem degreeVec_def (st : HookingState m k) :
    st.degreeVec = fun p ↦
      if h : p.1.val < m then (st.activeCount ⟨p.1.val, h⟩ p.2 : ℝ)
      else (st.inactiveCount p.2 : ℝ) := by rfl

@[simp]
theorem degreeVec_active (st : HookingState m k) (s : Fin m) (j : Fin k) :
    st.degreeVec (s.castSucc, j) = (st.activeCount s j : ℝ) := by
  simp [degreeVec]

@[simp]
theorem degreeVec_inactive (st : HookingState m k) (j : Fin k) :
    st.degreeVec (Fin.last m, j) = (st.inactiveCount j : ℝ) := by
  simp [degreeVec]

/-- Total number of vertices (active plus inactive) recorded in `st`. -/
def totalVertices (st : HookingState m k) : ℕ :=
  (∑ s : Fin m, ∑ j : Fin k, st.activeCount s j) + ∑ j : Fin k, st.inactiveCount j

theorem totalVertices_def (st : HookingState m k) :
    st.totalVertices =
      (∑ s : Fin m, ∑ j : Fin k, st.activeCount s j) + ∑ j : Fin k, st.inactiveCount j := by rfl

end HookingState

/-- Initial state `G₀` at age `0`: `mult j` active vertices of recruitment count `0` in each
degree class `j`, zero active vertices with `s ≥ 1`, zero inactive vertices, and zero draws. -/
def initialState (mult : Fin k → ℕ) (m : ℕ) : HookingState m k where
  activeCount s j := if s.val = 0 then mult j else 0
  inactiveCount _ := 0
  drawCount _ _ := 0

@[simp]
theorem initialState_activeCount (mult : Fin k → ℕ) (m : ℕ) (s : Fin m) (j : Fin k) :
    (initialState mult m).activeCount s j = if s.val = 0 then mult j else 0 := by rfl

@[simp]
theorem initialState_inactiveCount (mult : Fin k → ℕ) (m : ℕ) (j : Fin k) :
    (initialState mult m).inactiveCount j = 0 := by rfl

@[simp]
theorem initialState_drawCount (mult : Fin k → ℕ) (m : ℕ) (s : Fin m) (j : Fin k) :
    (initialState mult m).drawCount s j = 0 := by rfl

/-- Initial virtual node vector `X₀`: `m * mult j` in block `s = 0` and `0` in blocks `s ≥ 1`. -/
theorem initialState_virtualVec (mult : Fin k → ℕ) (m : ℕ) (p : Fin m × Fin k) :
    (initialState mult m).virtualVec p = if p.1.val = 0 then (m : ℝ) * (mult p.2 : ℝ) else 0 := by
  rcases p with ⟨s, j⟩
  simp only [HookingState.virtualVec_apply, initialState_activeCount]
  split_ifs with hs
  · simp [hs]
  · simp

/-- Total vertices in `initialState mult m` when `0 < m` equals `∑ j, mult j`. -/
theorem initialState_totalVertices (mult : Fin k → ℕ) {m : ℕ} (hm : 0 < m) :
    (initialState mult m).totalVertices = ∑ j : Fin k, mult j := by
  simp only [HookingState.totalVertices_def, initialState_activeCount, initialState_inactiveCount,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro s _ hs
    have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
    simp [hs0]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Deterministic state update when an active virtual node of color `c = (s, j)` is chosen as
latch, fusing a new copy of the seed at its hook of degree index `i`. -/
def hookingStep (mult : Fin k → ℕ) (i : Fin k) (st : HookingState m k)
    (c : Fin m × Fin k) : HookingState m k where
  activeCount s l :=
    let base := st.activeCount s l
    let decLatch := if s = c.1 ∧ l = c.2 then 1 else 0
    let incLatch := if s.val = c.1.val + 1 ∧ l = c.2 then 1 else 0
    let newSeed := if s.val = 0 then (if l = i then mult l - 1 else mult l) else 0
    base - decLatch + incLatch + newSeed
  inactiveCount l :=
    st.inactiveCount l + if c.1.val + 1 = m ∧ l = c.2 then 1 else 0
  drawCount s l :=
    st.drawCount s l + if s = c.1 ∧ l = c.2 then 1 else 0

@[simp]
theorem hookingStep_activeCount (mult : Fin k → ℕ) (i : Fin k) (st : HookingState m k)
    (c : Fin m × Fin k) (s : Fin m) (l : Fin k) :
    (hookingStep mult i st c).activeCount s l =
      st.activeCount s l - (if s = c.1 ∧ l = c.2 then 1 else 0) +
        (if s.val = c.1.val + 1 ∧ l = c.2 then 1 else 0) +
        (if s.val = 0 then (if l = i then mult l - 1 else mult l) else 0) := by rfl

@[simp]
theorem hookingStep_inactiveCount (mult : Fin k → ℕ) (i : Fin k) (st : HookingState m k)
    (c : Fin m × Fin k) (l : Fin k) :
    (hookingStep mult i st c).inactiveCount l =
      st.inactiveCount l + if c.1.val + 1 = m ∧ l = c.2 then 1 else 0 := by rfl

@[simp]
theorem hookingStep_drawCount (mult : Fin k → ℕ) (i : Fin k) (st : HookingState m k)
    (c : Fin m × Fin k) (s : Fin m) (l : Fin k) :
    (hookingStep mult i st c).drawCount s l =
      st.drawCount s l + if s = c.1 ∧ l = c.2 then 1 else 0 := by rfl

/-- An `n`-step valid trajectory of hooking choices starting from `initialState mult m`, where at
each step the chosen color `c t` has at least one active latch vertex available. -/
structure ValidHookingTrajectory (mult : Fin k → ℕ) (i : Fin k) (m n : ℕ) where
  /-- Sequence of chosen colors `c₀, c₁, …, c_{n-1}`. -/
  choice : Fin n → Fin m × Fin k
  /-- States `S₀, S₁, …, Sₙ` along the trajectory. -/
  state : Fin (n + 1) → HookingState m k
  /-- Initial state condition `S₀ = initialState mult m`. -/
  init_eq : state 0 = initialState mult m
  /-- Each step selects an available active color (`0 < activeCount`). -/
  valid_choice : ∀ t : Fin n, 0 < (state t.castSucc).activeCount (choice t).1 (choice t).2
  /-- Each transition follows `hookingStep`. -/
  step_eq : ∀ t : Fin n, state t.succ = hookingStep mult i (state t.castSucc) (choice t)

namespace ValidHookingTrajectory

/-- One valid `hookingStep` increases `totalVertices` by `(∑ j, mult j) - 1`. -/
theorem totalVertices_hookingStep {mult : Fin k → ℕ} {i : Fin k}
    (hmult : ∀ j, 0 < mult j) (hm : 0 < m)
    {st : HookingState m k} {c : Fin m × Fin k} (hc : 0 < st.activeCount c.1 c.2) :
    (hookingStep mult i st c).totalVertices = st.totalVertices + ((∑ j, mult j) - 1) := by
  classical
  have hsum_new :
      (∑ s : Fin m, ∑ l : Fin k,
        if s.val = 0 then (if l = i then mult l - 1 else mult l) else 0) =
      (∑ j, mult j) - 1 := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [↓reduceIte]
      have hsplit : ∑ l : Fin k, (if l = i then mult l - 1 else mult l) =
          (mult i - 1) + ∑ l ∈ Finset.univ.erase i, mult l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp [Finset.ne_of_mem_erase hl]
      have htot : ∑ j : Fin k, mult j = mult i + ∑ l ∈ Finset.univ.erase i, mult l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [hsplit, htot]
      have hi1 : 1 ≤ mult i := hmult i
      omega
    · intro s _ hs
      have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
      simp [hs0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum_dec :
      (∑ s : Fin m, ∑ l : Fin k,
        (st.activeCount s l - if s = c.1 ∧ l = c.2 then 1 else 0)) + 1 =
      ∑ s : Fin m, ∑ l : Fin k, st.activeCount s l := by
    have h1 :
        (∑ s : Fin m, ∑ l : Fin k,
          (st.activeCount s l - if s = c.1 ∧ l = c.2 then 1 else 0)) +
        (∑ s : Fin m, ∑ l : Fin k, if s = c.1 ∧ l = c.2 then 1 else 0) =
        ∑ s : Fin m, ∑ l : Fin k, st.activeCount s l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        omega
      · simp
    have h2 : (∑ s : Fin m, ∑ l : Fin k, if s = c.1 ∧ l = c.2 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single c.1]
      · simp
      · intro s _ hs
        simp [hs]
      · intro h
        exact absurd (Finset.mem_univ _) h
    omega
  have hsum_inc :
      (∑ s : Fin m, ∑ l : Fin k,
        if s.val = c.1.val + 1 ∧ l = c.2 then 1 else 0) +
      (∑ l : Fin k, if c.1.val + 1 = m ∧ l = c.2 then 1 else 0) = 1 := by
    by_cases hlast : c.1.val + 1 = m
    · have ha : (∑ s : Fin m, ∑ l : Fin k,
          if s.val = c.1.val + 1 ∧ l = c.2 then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have : s.val ≠ c.1.val + 1 := by omega
        simp [this]
      have hb : (∑ l : Fin k, if c.1.val + 1 = m ∧ l = c.2 then 1 else 0) = 1 := by
        simp [hlast]
      omega
    · have hlt : c.1.val + 1 < m := by omega
      have ha : (∑ s : Fin m, ∑ l : Fin k,
          if s.val = c.1.val + 1 ∧ l = c.2 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨c.1.val + 1, hlt⟩]
        · simp
        · intro s _ hs
          have : s.val ≠ c.1.val + 1 := fun h ↦ hs (Fin.ext h)
          simp [this]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hb : (∑ l : Fin k, if c.1.val + 1 = m ∧ l = c.2 then 1 else 0) = 0 := by
        simp [hlast]
      omega
  simp only [HookingState.totalVertices_def, hookingStep_activeCount, hookingStep_inactiveCount]
  simp_rw [Finset.sum_add_distrib]
  omega

/-- Along any valid trajectory, the total number of vertices at step `t` is
`((∑ j, mult j) - 1) * t + ∑ j, mult j`. -/
theorem totalVertices_eq {mult : Fin k → ℕ} {i : Fin k}
    (T : ValidHookingTrajectory mult i m n)
    (hmult : ∀ j, 0 < mult j) (hm : 0 < m) (t : Fin (n + 1)) :
    (T.state t).totalVertices = ((∑ j, mult j) - 1) * t.val + ∑ j, mult j := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    have h0 : (⟨0, ht⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, T.init_eq, initialState_totalVertices mult hm]
    simp
  | succ t ih =>
    have hts : t < n := Nat.lt_of_succ_lt_succ ht
    let idx : Fin n := ⟨t, hts⟩
    have hsucc : (⟨t + 1, ht⟩ : Fin (n + 1)) = idx.succ := rfl
    have hprev := ih (Nat.lt_succ_of_lt hts)
    dsimp [idx] at hprev ⊢
    rw [hsucc, T.step_eq idx, totalVertices_hookingStep hmult hm (T.valid_choice idx)]
    dsimp [idx]
    rw [hprev]
    ring

/-- Sum of all `(m + 1)k` components of `degreeVec` equals `totalVertices` as a real number. -/
theorem sum_degreeVec_eq_totalVertices (st : HookingState m k) :
    ∑ p : Fin (m + 1) × Fin k, st.degreeVec p = (st.totalVertices : ℝ) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp [HookingState.totalVertices_def, Nat.cast_add]

/-- Saturated vertex counts equal cumulative draws of the penultimate active color `(m - 1, j)`
along every valid trajectory. -/
theorem inactiveCount_eq_drawCount {mult : Fin k → ℕ} {i : Fin k}
    (T : ValidHookingTrajectory mult i m n) (hm : 0 < m)
    (t : Fin (n + 1)) (j : Fin k) :
    (T.state t).inactiveCount j = (T.state t).drawCount ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j := by
  rcases t with ⟨t, ht⟩
  induction t with
  | zero =>
    have h0 : (⟨0, ht⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, T.init_eq]
    simp
  | succ t ih =>
    have hts : t < n := Nat.lt_of_succ_lt_succ ht
    let idx : Fin n := ⟨t, hts⟩
    have hsucc : (⟨t + 1, ht⟩ : Fin (n + 1)) = idx.succ := rfl
    have hprev := ih (Nat.lt_succ_of_lt hts)
    rw [hsucc, T.step_eq idx]
    simp only [hookingStep_inactiveCount, hookingStep_drawCount]
    dsimp [idx]
    rw [hprev]
    congr 1
    have hcond : ((T.choice idx).1.val + 1 = m ∧ j = (T.choice idx).2) ↔
        ((⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) = (T.choice idx).1 ∧
          j = (T.choice idx).2) := by
      have hlt := (T.choice idx).1.isLt
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Fin.ext (by dsimp; omega), h2⟩
      · rintro ⟨h1, h2⟩
        have h1' : m - 1 = (T.choice idx).1.val := congrArg Fin.val h1
        exact ⟨by omega, h2⟩
    exact if_congr hcond rfl rfl

end ValidHookingTrajectory

end Trajectory

end Papers.arxiv_2308_03857
