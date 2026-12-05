module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine W. Bang, Vanessa Didelez, "Do we
   become wiser with time? On causal equivalence with tiered background knowledge",
   arXiv:2306.01638 (v1), https://arxiv.org/abs/2306.01638. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01638.Properties

/-!
# Adjustment Criteria, Chain-Component Decomposition, and IDA (`arXiv:2306.01638v1`)

Formalizes Sections 3.2–3.3 and Supplement Sections D.4–D.5 of Bang and Didelez, *Do we become
wiser with time? On causal equivalence with tiered background knowledge* (`arXiv:2306.01638v1`),
under standard Lean axioms:

- **Corollary D.1 (`\label{corollary:possibly}` helper, Supplement D.4)**:
  `isBPossiblyCausal_iff_isPossiblyCausal` and `essentialMPDAG_tiered_isBPossiblyCausal_iff`.
- **Corollary 2 (`\label{corollary:possibly}`, Section 3.2)**:
  `possiblyCausalForb_eq_bPossiblyCausalForb`, `isGeneralizedAdjustmentSet_iff_isBAdjustmentSet`,
  and `essentialMPDAG_tiered_isGeneralizedAdjustmentSet_iff_isBAdjustmentSet`.
- **Lemma D.1 (`\label{suppl:lemma1}`, Supplement D.5) & chain-component decomposition**:
  `no_new_vstructure_or_cycle_of_isOrientationOf`,
  `essentialMPDAG_tiered_no_new_vstructure_or_cycle_of_isOrientationOf`,
  `no_new_vstructure_or_cycle_of_isMoralOrientation`,
  `essentialMPDAG_tiered_no_new_vstructure_or_cycle`, `combineComponentMorals`,
  `represents_combineComponentMorals`, `isMoralOrientation_induce_of_represents`,
  `combineComponentMorals_induce_eq`, `induce_combineComponentMorals`, and
  `representsEquivComponentMorals`.
- **Corollary 3 (`\label{corollary:ida}`, Section 3.3 & Supplement D.5)**:
  - Local IDA: `mem_localIdaParentSets_iff_mem_validParentSets`,
    `localIdaParentSets_toFinset_eq_validParentSets`, and
    `essentialMPDAG_tiered_localIda_eq_validParentSets`.
  - Joint IDA: `count_validJointParentSets_eq_mul_count_jointIda`,
    `card_untouchedMoralChoices_pos`, `mem_jointIdaParentSets_iff_mem_validJointParentSets`,
    `count_jointIda_mul_eq_count_validJoint_mul`, `essentialMPDAG_tiered_jointIda_toFinset_eq`,
    and `essentialMPDAG_tiered_jointIda_ratio_eq`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 3.2: Corollary 2
- Section 3.3: Corollary 3
- Supplement Section D.4: Corollary D.1 (proof of Corollary `\ref{corollary:possibly}`)
- Supplement Section D.5: Lemma D.1, proof of Corollary
  `\ref{corollary:ida}`
-/

public section

open Function Relation

namespace Papers.arxiv_2306_01638

section AdjustmentAndPossiblyCausal
variable {V : Type*}

private lemma toDigraph_reflTransGen_of_isPossiblyCausal {G : MixedGraph V} {π : List V}
    (hπ : IsPossiblyCausal G π) {i j : ℕ} (hij : i ≤ j) (hj : j < π.length) :
    ReflTransGen G.toDigraph.Adj (π[i]'(by omega)) (π[j]'hj) := by
  rw [isPossiblyCausal_iff, isSimplePath_iff] at hπ
  rcases hπ with ⟨⟨_, _, hstep⟩, hnoback⟩
  suffices key : ∀ d : ℕ, (hd : i + d < π.length) →
      ReflTransGen G.toDigraph.Adj (π[i]'(by omega)) (π[i + d]'hd) by
    simpa only [show i + (j - i) = j by omega] using key (j - i) (by omega)
  intro d hd
  induction d with
  | zero => exact .refl
  | succ d ih =>
    have hadj : G.toDigraph.Adj (π[i + d]'(by omega)) (π[i + d + 1]'hd) := by
      rcases (G.underlyingGraph_adj _ _).mp (hstep (i + d) hd) with hdig | harc | hrev
      · exact (G.toDigraph_adj _ _).mpr (.inl hdig)
      · exact (G.toDigraph_adj _ _).mpr (.inr harc)
      · exact absurd hrev (hnoback (i + d) hd)
    exact (ih (by omega)).tail hadj

/-- **Corollary D.1 (Supplement Section D.4)**: in any chain graph `G` (in particular, any tiered
MPDAG), a path `π` is b-possibly causal if and only if it is possibly causal. -/
theorem isBPossiblyCausal_iff_isPossiblyCausal {G : MixedGraph V} (hchain : G.IsChainGraph)
    {π : List V} :
    IsBPossiblyCausal G π ↔ IsPossiblyCausal G π := by
  rw [isBPossiblyCausal_iff, isPossiblyCausal_iff]
  refine and_congr_right fun hsimp ↦ ⟨fun hno i hi ↦ hno i (i + 1) (by omega) hi, ?_⟩
  intro hnoback i j hij hj harc
  have hpc : IsPossiblyCausal G π := isPossiblyCausal_iff.mpr ⟨hsimp, hnoback⟩
  have hreach := toDigraph_reflTransGen_of_isPossiblyCausal hpc hij.le hj
  exact hchain.not_hasPartiallyDirectedCycle
    ((MixedGraph.hasPartiallyDirectedCycle_iff).mpr ⟨π[j]'hj, π[i]'(by omega), harc, hreach⟩)

/-- **Corollary D.1** specialized to `essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_isBPossiblyCausal_iff [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {π : List V} :
    IsBPossiblyCausal (essentialMPDAG C (tieredKnowledge τ)) π ↔
      IsPossiblyCausal (essentialMPDAG C (tieredKnowledge τ)) π :=
  isBPossiblyCausal_iff_isPossiblyCausal (essentialMPDAG_tiered_isChainGraph hC hc)

/-- In any chain graph `G`, the forbidden descendant sets for the generalized adjustment criterion
and the b-adjustment criterion coincide. -/
theorem possiblyCausalForb_eq_bPossiblyCausalForb {G : MixedGraph V} (hchain : G.IsChainGraph)
    (X Y : Set V) :
    possiblyCausalForb G X Y = bPossiblyCausalForb G X Y := by
  ext d
  simp only [mem_possiblyCausalForb_iff, mem_bPossiblyCausalForb_iff,
    isBPossiblyCausal_iff_isPossiblyCausal hchain]

/-- **Corollary 2**: in any chain graph `G`, a set `Z` satisfies
the generalized adjustment criterion relative to `(X, Y)` if and only if it satisfies the
b-adjustment criterion relative to `(X, Y)`. -/
theorem isGeneralizedAdjustmentSet_iff_isBAdjustmentSet {G : MixedGraph V}
    (hchain : G.IsChainGraph) (X Y Z : Set V) :
    IsGeneralizedAdjustmentSet G X Y Z ↔ IsBAdjustmentSet G X Y Z := by
  simp only [isGeneralizedAdjustmentSet_iff, isBAdjustmentSet_iff,
    possiblyCausalForb_eq_bPossiblyCausalForb hchain,
    isBPossiblyCausal_iff_isPossiblyCausal hchain]

/-- **Corollary 2** specialized to
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_isGeneralizedAdjustmentSet_iff_isBAdjustmentSet [Finite V]
    {C : MixedGraph V} (hC : C.IsCPDAG) {τ : TieredOrdering V}
    (hc : ConsistentWith C (tieredKnowledge τ)) (X Y Z : Set V) :
    IsGeneralizedAdjustmentSet (essentialMPDAG C (tieredKnowledge τ)) X Y Z ↔
      IsBAdjustmentSet (essentialMPDAG C (tieredKnowledge τ)) X Y Z :=
  isGeneralizedAdjustmentSet_iff_isBAdjustmentSet (essentialMPDAG_tiered_isChainGraph hC hc) X Y Z

end AdjustmentAndPossiblyCausal

section ComponentDecomposition
variable {V : Type*}

/-- **Lemma D.1 (`\label{suppl:lemma1}`, Supplement Section D.5)**: extending a Meek-1-closed
chain graph `G` by an arbitrary orientation `D₀` of `G.digon` cannot create (i) any v-structure
containing an arc of `G_d`, or (ii) any directed cycle containing an arc of `G_d`. -/
theorem no_new_vstructure_or_cycle_of_isOrientationOf {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) {D₀ : Digraph V}
    (hD₀ : D₀.IsOrientationOf G.digon) :
    let D : Digraph V := ⟨fun u v ↦ G.arc u v ∨ D₀.Adj u v⟩
    (∀ u w v : V, D.IsImmorality u w v → (G.arc u w ∨ G.arc v w) → G.IsVStructure u w v) ∧
      (∀ u v : V, G.arc u v → ¬ ReflTransGen D.Adj v u) := by
  intro D
  have hsk : D.toSimpleGraphInclusive = G.underlyingGraph := by
    ext a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G.underlyingGraph_adj, D]
    constructor
    · rintro ⟨_, (ha | hd) | (ha | hd)⟩
      · exact .inr (.inl ha)
      · exact .inl (hD₀.adj_of_adj hd)
      · exact .inr (.inr ha)
      · exact .inl (hD₀.adj_of_adj hd).symm
    · rintro (hd | ha | ha)
      · rcases hD₀.adj_or_adj_of_adj hd with h1 | h2
        exacts [⟨hd.ne, .inl (.inr h1)⟩, ⟨hd.ne, .inr (.inr h2)⟩]
      · exact ⟨G.ne_of_arc ha, .inl (.inl ha)⟩
      · exact ⟨(G.ne_of_arc ha).symm, .inr (.inl ha)⟩
  refine ⟨fun u w v ⟨hne, huw, hvw, hnuv, hnvu⟩ harc ↦ ?_, fun u v huv hvu ↦ ?_⟩
  · have hnund : ¬ G.underlyingGraph.Adj u v := by
      rw [← hsk, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      push Not
      exact fun _ ↦ ⟨hnuv, hnvu⟩
    refine MixedGraph.isVStructure_iff.mpr ⟨hne, ?_, ?_, hnund⟩
    · rcases huw with ha | hd
      · exact ha
      · rcases harc with huw_arc | hvw_arc
        · exact (G.disjoint_digon_arc (hD₀.adj_of_adj hd) huw_arc).elim
        · exact (MixedGraph.isMeek1Closed_iff.mp hm1 w u (MixedGraph.meekRule1_iff.mpr
            ⟨(hD₀.adj_of_adj hd).symm, v, hvw_arc, fun hadj ↦ hnund hadj.symm⟩)).elim
    · rcases hvw with ha | hd
      · exact ha
      · rcases harc with huw_arc | hvw_arc
        · exact (MixedGraph.isMeek1Closed_iff.mp hm1 w v (MixedGraph.meekRule1_iff.mpr
            ⟨(hD₀.adj_of_adj hd).symm, u, huw_arc, hnund⟩)).elim
        · exact (G.disjoint_digon_arc (hD₀.adj_of_adj hd) hvw_arc).elim
  · have hD_to : ∀ a b : V, D.Adj a b → G.toDigraph.Adj a b := fun a b hab ↦
      hab.elim (fun ha ↦ (G.toDigraph_adj a b).mpr (.inr ha))
        (fun hd ↦ (G.toDigraph_adj a b).mpr (.inl (hD₀.adj_of_adj hd)))
    exact hchain.not_hasPartiallyDirectedCycle
      (MixedGraph.hasPartiallyDirectedCycle_iff.mpr
        ⟨u, v, huv, ReflTransGen.mono hD_to v u hvu⟩)

/-- **Lemma D.1 (`\label{suppl:lemma1}`, Supplement Section D.5)** specialized to
`essentialMPDAG C (tieredKnowledge τ)` for any orientation `D₀` of its undirected subgraph. -/
theorem essentialMPDAG_tiered_no_new_vstructure_or_cycle_of_isOrientationOf [Finite V]
    {C : MixedGraph V} (hC : C.IsCPDAG) {τ : TieredOrdering V}
    (hc : ConsistentWith C (tieredKnowledge τ)) {D₀ : Digraph V}
    (hD₀ : D₀.IsOrientationOf (essentialMPDAG C (tieredKnowledge τ)).digon) :
    let G := essentialMPDAG C (tieredKnowledge τ)
    let D : Digraph V := ⟨fun u v ↦ G.arc u v ∨ D₀.Adj u v⟩
    (∀ u w v : V, D.IsImmorality u w v → (G.arc u w ∨ G.arc v w) → G.IsVStructure u w v) ∧
      (∀ u v : V, G.arc u v → ¬ ReflTransGen D.Adj v u) :=
  no_new_vstructure_or_cycle_of_isOrientationOf
    (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isMeek1Closed hC hc) hD₀

/-- Moral-orientation specialization of **Lemma D.1**: extending a
Meek-1-closed chain graph `G` by any moral orientation `D₀` of `G.digon` yields an acyclic
consistent DAG extension whose immoralities are precisely the existing v-structures of `G`. -/
theorem no_new_vstructure_or_cycle_of_isMoralOrientation {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) {D₀ : Digraph V}
    (hD₀ : G.digon.IsMoralOrientation D₀) :
    let D : Digraph V := ⟨fun u v ↦ G.arc u v ∨ D₀.Adj u v⟩
    G.Represents D ∧ D.IsAcyclic ∧ (∀ u w v : V, D.IsImmorality u w v ↔ G.IsVStructure u w v) :=
  let hrep := hchain.represents_of_isMoralOrientation_of_isMeek1Closed hm1 hD₀
  ⟨hrep, hrep.isAcyclic, fun _ _ _ ↦ hrep.isImmorality_iff⟩

/-- Moral-orientation specialization of **Lemma D.1** on
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_no_new_vstructure_or_cycle [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {D₀ : Digraph V}
    (hD₀ : (essentialMPDAG C (tieredKnowledge τ)).digon.IsMoralOrientation D₀) :
    let G := essentialMPDAG C (tieredKnowledge τ)
    let D : Digraph V := ⟨fun u v ↦ G.arc u v ∨ D₀.Adj u v⟩
    G.Represents D ∧ D.IsAcyclic ∧ (∀ u w v : V, D.IsImmorality u w v ↔ G.IsVStructure u w v) :=
  no_new_vstructure_or_cycle_of_isMoralOrientation
    (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isMeek1Closed hC hc) hD₀

/-- Combine per-component orientations `g c` of each connected component `c` of `G.digon` together
with all directed arcs `G.arc` of `G` into a global digraph on `V`. -/
def combineComponentMorals (G : MixedGraph V)
    (g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c)) : Digraph V where
  Adj u v := G.arc u v ∨
    ∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
      (g (G.digon.connectedComponentMk u)).Adj
        ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩

/-- Definitional unfolding of `combineComponentMorals`. -/
lemma combineComponentMorals_def (G : MixedGraph V)
    (g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c)) :
    combineComponentMorals G g = ⟨fun u v ↦ G.arc u v ∨
      ∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
        (g (G.digon.connectedComponentMk u)).Adj
          ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩⟩ := by
  with_unfolding_all rfl

/-- Adjacency characterization for `combineComponentMorals`. -/
@[simp, grind =] theorem combineComponentMorals_adj (G : MixedGraph V)
    (g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c)) (u v : V) :
    (combineComponentMorals G g).Adj u v ↔
      G.arc u v ∨
        ∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
          (g (G.digon.connectedComponentMk u)).Adj
            ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩ := by
  rw [combineComponentMorals_def]

private lemma component_adj_congr {G : MixedGraph V}
    {g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c)}
    {c : G.digon.ConnectedComponent} {u v : V}
    (hu : u ∈ compVertexSet G c) (hv : v ∈ compVertexSet G c) :
    (∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
      (g (G.digon.connectedComponentMk u)).Adj
        ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩) ↔
      (g c).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have huc : G.digon.connectedComponentMk u = c := mem_compVertexSet_iff.mp hu
  have hvc : G.digon.connectedComponentMk v = c := mem_compVertexSet_iff.mp hv
  cases huc
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hvc.symm, h⟩⟩

private lemma isMoralOrientation_componentUnion {G : MixedGraph V}
    {g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c)}
    (hg : ∀ c, (G.digon.induce (compVertexSet G c)).IsMoralOrientation (g c)) :
    G.digon.IsMoralOrientation
      ⟨fun u v ↦ ∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
        (g (G.digon.connectedComponentMk u)).Adj
          ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩⟩ := by
  let D₀ : Digraph V :=
    ⟨fun u v ↦ ∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
      (g (G.digon.connectedComponentMk u)).Adj
        ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩⟩
  have hor : D₀.IsOrientationOf G.digon := by
    refine ⟨fun u v ⟨hc, huv⟩ ⟨_, hvu⟩ ↦ ?_, ?_⟩
    · have hvu' : (g (G.digon.connectedComponentMk u)).Adj
          ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩ ⟨u, mem_compVertexSet_iff.mpr rfl⟩ :=
        (component_adj_congr (mem_compVertexSet_iff.mpr hc.symm)
          (mem_compVertexSet_iff.mpr rfl)).mp ⟨hc.symm, hvu⟩
      exact (hg (G.digon.connectedComponentMk u)).isOriented huv hvu'
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D₀]
      constructor
      · rintro ⟨_, ⟨hc, huv⟩ | ⟨hc, hvu⟩⟩
        · have hadj := (hg (G.digon.connectedComponentMk u)).isOrientationOf.adj_of_adj huv
          exact SimpleGraph.induce_adj.mp hadj
        · have hadj := (hg (G.digon.connectedComponentMk v)).isOrientationOf.adj_of_adj hvu
          exact (SimpleGraph.induce_adj.mp hadj).symm
      · intro huv
        refine ⟨huv.ne, ?_⟩
        have hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
        let c := G.digon.connectedComponentMk u
        have hu : u ∈ compVertexSet G c := mem_compVertexSet_iff.mpr rfl
        have hv : v ∈ compVertexSet G c := mem_compVertexSet_iff.mpr hc.symm
        rcases (hg c).isOrientationOf.adj_or_adj_of_adj
            (SimpleGraph.induce_adj.mpr huv : (G.digon.induce _).Adj ⟨u, hu⟩ ⟨v, hv⟩)
          with h | h
        · exact .inl ⟨hc, h⟩
        · exact .inr ((component_adj_congr hv hu).mpr h)
  have htr : ∀ {a b : V}, TransGen D₀.Adj a b →
      ∃ hc : G.digon.connectedComponentMk a = G.digon.connectedComponentMk b,
        TransGen (g (G.digon.connectedComponentMk a)).Adj
          ⟨a, mem_compVertexSet_iff.mpr rfl⟩ ⟨b, mem_compVertexSet_iff.mpr hc.symm⟩ := by
    intro a b h
    induction h with
    | @single b hab =>
      rcases hab with ⟨hc, hadj⟩
      exact ⟨hc, .single hadj⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hab_c, htr_ab⟩
      rcases hbc with ⟨hbc_c, hadj_bc⟩
      have hadj' : (g (G.digon.connectedComponentMk a)).Adj
          ⟨b, mem_compVertexSet_iff.mpr hab_c.symm⟩
          ⟨c, mem_compVertexSet_iff.mpr (hab_c.trans hbc_c).symm⟩ :=
        (component_adj_congr (mem_compVertexSet_iff.mpr hab_c.symm)
          (mem_compVertexSet_iff.mpr (hab_c.trans hbc_c).symm)).mp ⟨hbc_c, hadj_bc⟩
      exact ⟨hab_c.trans hbc_c, htr_ab.tail hadj'⟩
  have hacyc : D₀.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    obtain ⟨_, htr_vv⟩ := htr hvv
    exact (hg (G.digon.connectedComponentMk v)).isAcyclic.not_transGen_self
      ⟨v, mem_compVertexSet_iff.mpr rfl⟩ htr_vv
  refine SimpleGraph.isMoralOrientation_iff.mpr ⟨hor, hacyc, fun u w v himm ↦ ?_⟩
  rcases himm with ⟨hne, ⟨huw_c, huw⟩, ⟨hvw_c, hvw⟩, hnuv, hnvu⟩
  let c := G.digon.connectedComponentMk w
  have hu : u ∈ compVertexSet G c := mem_compVertexSet_iff.mpr huw_c
  have hw : w ∈ compVertexSet G c := mem_compVertexSet_iff.mpr rfl
  have hv : v ∈ compVertexSet G c := mem_compVertexSet_iff.mpr hvw_c
  have huw' : (g c).Adj ⟨u, hu⟩ ⟨w, hw⟩ := (component_adj_congr hu hw).mp ⟨huw_c, huw⟩
  have hvw' : (g c).Adj ⟨v, hv⟩ ⟨w, hw⟩ := (component_adj_congr hv hw).mp ⟨hvw_c, hvw⟩
  have hnuv' : ¬ (g c).Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun h ↦ hnuv ((component_adj_congr hu hv).mpr h)
  have hnvu' : ¬ (g c).Adj ⟨v, hv⟩ ⟨u, hu⟩ := fun h ↦ hnvu ((component_adj_congr hv hu).mpr h)
  exact (hg c).not_isImmorality ⟨u, hu⟩ ⟨w, hw⟩ ⟨v, hv⟩
    ⟨Subtype.coe_ne_coe.mp hne, huw', hvw', hnuv', hnvu'⟩

/-- Combining moral orientations on every connected component of `G.digon` yields a consistent DAG
extension of any Meek-1-closed chain graph `G`. -/
theorem represents_combineComponentMorals {G : MixedGraph V} (hchain : G.IsChainGraph)
    (hm1 : G.IsMeek1Closed) {g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c)}
    (hg : ∀ c, (G.digon.induce (compVertexSet G c)).IsMoralOrientation (g c)) :
    G.Represents (combineComponentMorals G g) := by
  have hrep := hchain.represents_of_isMoralOrientation_of_isMeek1Closed hm1
    (isMoralOrientation_componentUnion hg)
  have heq : (⟨fun u v ↦ G.arc u v ∨
      ∃ hc : G.digon.connectedComponentMk u = G.digon.connectedComponentMk v,
        (g (G.digon.connectedComponentMk u)).Adj
          ⟨u, mem_compVertexSet_iff.mpr rfl⟩ ⟨v, mem_compVertexSet_iff.mpr hc.symm⟩⟩ :
      Digraph V) = combineComponentMorals G g := by
    ext u v
    exact (combineComponentMorals_adj G g u v).symm
  exact heq ▸ hrep

/-- In any chain graph `G`, inducing a consistent DAG extension `D` on a connected component
`c` of `G.digon` yields a moral orientation of `G.digon.induce (compVertexSet G c)`. -/
theorem isMoralOrientation_induce_of_represents {G : MixedGraph V} (hchain : G.IsChainGraph)
    {D : Digraph V} (hrep : G.Represents D) (c : G.digon.ConnectedComponent) :
    (G.digon.induce (compVertexSet G c)).IsMoralOrientation (D.induce (compVertexSet G c)) := by
  have hnoarc : ∀ u v : compVertexSet G c, ¬ G.arc u.1 v.1 := fun u v ↦
    hchain.not_arc_of_digon_reachable (SimpleGraph.ConnectedComponent.eq.mp
      ((mem_compVertexSet_iff.mp u.2).trans (mem_compVertexSet_iff.mp v.2).symm))
  have hor :
      (D.induce (compVertexSet G c)).IsOrientationOf (G.digon.induce (compVertexSet G c)) := by
    refine ⟨hrep.isAcyclic.isOriented.induce _, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.induce_adj,
      SimpleGraph.induce_adj]
    have hsk : D.toSimpleGraphInclusive.Adj u.1 v.1 ↔ G.underlyingGraph.Adj u.1 v.1 := by
      rw [hrep.toSimpleGraphInclusive_eq]
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, G.underlyingGraph_adj]
      at hsk
    rw [← Subtype.coe_ne_coe.symm] at *
    constructor
    · intro h
      rcases hsk.mp h with hd | ha | ha
      · exact hd
      · exact (hnoarc u v ha).elim
      · exact (hnoarc v u ha).elim
    · intro hd
      exact hsk.mpr (.inl hd)
  refine SimpleGraph.isMoralOrientation_iff.mpr
    ⟨hor, hrep.isAcyclic.induce _, fun u w v ⟨hne, huw, hvw, hnuv, hnvu⟩ ↦ ?_⟩
  rw [Digraph.induce_adj] at huw hvw hnuv hnvu
  have hvs := hrep.isVStructure_of_isImmorality
    ⟨Subtype.coe_ne_coe.mpr hne, huw, hvw, hnuv, hnvu⟩
  exact hnoarc u w hvs.arc_left

/-- Recombining the componentwise induced digraphs of any consistent DAG extension `D` of `G`
recovers `D`. -/
theorem combineComponentMorals_induce_eq {G : MixedGraph V} {D : Digraph V}
    (hrep : G.Represents D) :
    combineComponentMorals G (fun c ↦ D.induce (compVertexSet G c)) = D := by
  ext u v
  rw [combineComponentMorals_adj]
  simp only [Digraph.induce_adj]
  constructor
  · rintro (ha | ⟨_, hD⟩)
    exacts [hrep.adj_of_arc ha, hD]
  · intro hD
    have hund : G.underlyingGraph.Adj u v := by
      rw [← hrep.toSimpleGraphInclusive_eq]
      exact ⟨hrep.isAcyclic.isLoopless.ne_of_adj hD, .inl hD⟩
    rcases (G.underlyingGraph_adj u v).mp hund with hd | ha | ha
    · exact .inr ⟨SimpleGraph.ConnectedComponent.eq.mpr hd.reachable, hD⟩
    · exact .inl ha
    · exact (hrep.not_adj_symm_of_arc ha hD).elim

/-- In any chain graph `G`, inducing `combineComponentMorals G g` on a connected component `c`
recovers `g c`. -/
theorem induce_combineComponentMorals {G : MixedGraph V} (hchain : G.IsChainGraph)
    (g : ∀ c : G.digon.ConnectedComponent, Digraph (compVertexSet G c))
    (c : G.digon.ConnectedComponent) :
    (combineComponentMorals G g).induce (compVertexSet G c) = g c := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [Digraph.induce_adj, combineComponentMorals_adj]
  have hnoarc : ¬ G.arc u v :=
    hchain.not_arc_of_digon_reachable (SimpleGraph.ConnectedComponent.eq.mp
      ((mem_compVertexSet_iff.mp hu).trans (mem_compVertexSet_iff.mp hv).symm))
  simp only [hnoarc, false_or]
  exact component_adj_congr hu hv

/-- Canonical product bijection between consistent DAG extensions of a finite Meek-1-closed
chain graph `G` and independent tuples of moral orientations across the connected components of
`G.digon`. -/
noncomputable def representsEquivComponentMorals [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) :
    {D : Digraph V // G.Represents D} ≃
      ∀ c : G.digon.ConnectedComponent,
        {D₀ : Digraph (compVertexSet G c) // D₀ ∈ compMoralDags G c} where
  toFun D c := ⟨D.1.induce (compVertexSet G c),
    mem_compMoralDags.mpr (isMoralOrientation_induce_of_represents hchain D.2 c)⟩
  invFun g := ⟨combineComponentMorals G (fun c ↦ (g c).1),
    represents_combineComponentMorals hchain hm1 fun c ↦ mem_compMoralDags.mp (g c).2⟩
  left_inv D := Subtype.ext (combineComponentMorals_induce_eq D.2)
  right_inv g := funext fun c ↦
    Subtype.ext (induce_combineComponentMorals hchain (fun c ↦ (g c).1) c)

/-- Forward evaluation of `representsEquivComponentMorals` on a component `c`. -/
@[simp] theorem coe_representsEquivComponentMorals_apply [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) (D : {D : Digraph V // G.Represents D})
    (c : G.digon.ConnectedComponent) :
    (representsEquivComponentMorals hchain hm1 D c : Digraph (compVertexSet G c)) =
      D.1.induce (compVertexSet G c) := by
  with_unfolding_all rfl

/-- Backward evaluation of `representsEquivComponentMorals`. -/
@[simp] theorem coe_representsEquivComponentMorals_symm_apply [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed)
    (g : ∀ c : G.digon.ConnectedComponent,
      {D₀ : Digraph (compVertexSet G c) // D₀ ∈ compMoralDags G c}) :
    ((representsEquivComponentMorals hchain hm1).symm g : Digraph V) =
      combineComponentMorals G (fun c ↦ (g c).1) := by
  with_unfolding_all rfl

/-- Chain-component product bijection specialized to `essentialMPDAG C (tieredKnowledge τ)`. -/
noncomputable def essentialMPDAG_tiered_representsEquivComponentMorals [Finite V]
    {C : MixedGraph V} (hC : C.IsCPDAG) {τ : TieredOrdering V}
    (hc : ConsistentWith C (tieredKnowledge τ)) :
    {D : Digraph V // C.Represents D ∧ DigraphEncodes D (tieredKnowledge τ)} ≃
      ∀ c : (essentialMPDAG C (tieredKnowledge τ)).digon.ConnectedComponent,
        {D₀ : Digraph (compVertexSet (essentialMPDAG C (tieredKnowledge τ)) c) //
          D₀ ∈ compMoralDags (essentialMPDAG C (tieredKnowledge τ)) c} :=
  (Equiv.subtypeEquivRight fun _ ↦ (essentialMPDAG_tiered_represents_iff hC hc).symm).trans
    (representsEquivComponentMorals
      (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isMeek1Closed hC hc))

end ComponentDecomposition

section LocalAndJointIDA
variable {V : Type*}

/-- **Corollary 3 (`\label{corollary:ida}`, Local IDA)**: in any finite Meek-1-closed chain graph
`G` with chordal `G.digon`, the distinct elements of `localIdaParentSets G x` coincide with the
distinct elements of `validParentSets G x`. -/
theorem mem_localIdaParentSets_iff_mem_validParentSets [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal) (hm1 : G.IsMeek1Closed) (x : V)
    (P : Finset V) :
    P ∈ localIdaParentSets G x ↔ P ∈ validParentSets G x := by
  rw [mem_localIdaParentSets_iff, mem_validParentSets_iff]
  constructor
  · rintro ⟨S, hS_sub, hno, hP⟩
    have hS_cl : G.digon.IsClique S := by
      intro u hu v hv hne
      have hund : G.underlyingGraph.Adj u v := by
        by_contra hn_und
        have hvs_or : (orientInto G x S).IsVStructure u x v := by
          rw [MixedGraph.isVStructure_iff, orientInto_underlyingGraph]
          refine ⟨hne, ?_, ?_, hn_und⟩
          · exact (orientInto_arc G x S u x).mpr (.inr (.inl ⟨rfl, (hS_sub hu).symm, hu⟩))
          · exact (orientInto_arc G x S v x).mpr (.inr (.inl ⟨rfl, (hS_sub hv).symm, hv⟩))
        have hvs_G : G.IsVStructure u x v := by
          by_contra hnG
          exact hno ⟨u, v, hvs_or, hnG⟩
        exact G.disjoint_digon_arc (hS_sub hu).symm hvs_G.arc_left
      have hreach : G.digon.Reachable u v :=
        (hS_sub hu).symm.reachable.trans (hS_sub hv).reachable
      rcases (G.underlyingGraph_adj u v).mp hund with hd | ha | ha
      · exact hd
      · exact (hchain.not_arc_of_digon_reachable hreach ha).elim
      · exact (hchain.not_arc_of_digon_reachable hreach.symm ha).elim
    obtain ⟨D, hrep, hin⟩ :=
      hchain.exists_dagExtension_inNeighborSet_eq_of_isChordal_isMeek1Closed
        hchord hm1 x hS_sub hS_cl
    refine ⟨D, hrep, ?_⟩
    ext p
    rw [mem_dagParentFinset, hP p, ← Digraph.mem_inNeighborSet_iff, hin]
    rfl
  · rintro ⟨D, hrep, rfl⟩
    refine ⟨{p : V | G.digon.Adj p x ∧ D.Adj p x}, fun p ⟨hd, _⟩ ↦ hd.symm, ?_, fun p ↦ ?_⟩
    · rintro ⟨u, v, hvs, hnG⟩
      rw [MixedGraph.isVStructure_iff, orientInto_underlyingGraph, orientInto_arc,
        orientInto_arc] at hvs
      rcases hvs with ⟨hne, hux, hvx, hnuv⟩
      have hDux : D.Adj u x := by
        rcases hux with ha | ⟨_, _, _, hD⟩ | ⟨rfl, hd, _⟩
        · exact hrep.adj_of_arc ha
        · exact hD
        · exact (G.digon.loopless.irrefl _ hd).elim
      have hDvx : D.Adj v x := by
        rcases hvx with ha | ⟨_, _, _, hD⟩ | ⟨rfl, hd, _⟩
        · exact hrep.adj_of_arc ha
        · exact hD
        · exact (G.digon.loopless.irrefl _ hd).elim
      have hD_no : ¬ D.Adj u v ∧ ¬ D.Adj v u := by
        rw [← hrep.toSimpleGraphInclusive_eq, Digraph.toSimpleGraphInclusive,
          SimpleGraph.fromRel_adj] at hnuv
        push Not at hnuv
        exact hnuv hne
      exact hnG (hrep.isVStructure_of_isImmorality ⟨hne, hDux, hDvx, hD_no.1, hD_no.2⟩)
    · rw [mem_dagParentFinset]
      constructor
      · intro hD
        have hund : G.underlyingGraph.Adj p x := by
          rw [← hrep.toSimpleGraphInclusive_eq]
          exact ⟨hrep.isAcyclic.isLoopless.ne_of_adj hD, .inl hD⟩
        rcases (G.underlyingGraph_adj p x).mp hund with hd | ha | ha
        · exact .inr ⟨hd, hD⟩
        · exact .inl ha
        · exact (hrep.not_adj_symm_of_arc ha hD).elim
      · rintro (ha | ⟨_, hD⟩)
        exacts [hrep.adj_of_arc ha, hD]

/-- Distinct-element equality for `localIdaParentSets` and `validParentSets` in any finite
Meek-1-closed chain graph with chordal undirected part. -/
theorem localIdaParentSets_toFinset_eq_validParentSets [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal) (hm1 : G.IsMeek1Closed) (x : V)
    [DecidableEq (Finset V)] :
    (localIdaParentSets G x).toFinset = (validParentSets G x).toFinset := by
  ext P
  simp only [Multiset.mem_toFinset]
  exact mem_localIdaParentSets_iff_mem_validParentSets hchain hchord hm1 x P

/-- **Corollary 3 (`\label{corollary:ida}`, Local IDA)** specialized to
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_localIda_eq_validParentSets [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) (x : V)
    [DecidableEq (Finset V)] :
    (localIdaParentSets (essentialMPDAG C (tieredKnowledge τ)) x).toFinset =
      (validParentSets (essentialMPDAG C (tieredKnowledge τ)) x).toFinset :=
  localIdaParentSets_toFinset_eq_validParentSets
    (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isChordal_digon hC hc)
    (essentialMPDAG_tiered_isMeek1Closed hC hc) x

private lemma jointParentOfChoices_eq_of_represents [Finite V] {G : MixedGraph V}
    (X : Finset V) {D : Digraph V} (hrep : G.Represents D)
    {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1)}
    (hf : ∀ c, f c = D.induce (compVertexSet G c.1)) :
    jointParentOfChoices G X f = fun x : X ↦ dagParentFinset D x.1 := by
  ext x p
  rw [mem_jointParentOfChoices, mem_dagParentFinset, hf]
  simp only [Digraph.induce_adj]
  constructor
  · rintro (ha | ⟨_, hD⟩)
    exacts [hrep.adj_of_arc ha, hD]
  · intro hD
    have hund : G.underlyingGraph.Adj p x.1 := by
      rw [← hrep.toSimpleGraphInclusive_eq]
      exact ⟨hrep.isAcyclic.isLoopless.ne_of_adj hD, .inl hD⟩
    rcases (G.underlyingGraph_adj p x.1).mp hund with hd | ha | ha
    · exact .inr ⟨SimpleGraph.ConnectedComponent.eq.mpr hd.reachable, hD⟩
    · exact .inl ha
    · exact (hrep.not_adj_symm_of_arc ha hD).elim

private lemma jointParentOfChoices_eq_combine [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) (X : Finset V)
    (g : ∀ c : G.digon.ConnectedComponent,
      {D₀ : Digraph (compVertexSet G c) // D₀ ∈ compMoralDags G c}) :
    jointParentOfChoices G X (fun c ↦ (g c.1).1) =
      fun x : X ↦ dagParentFinset ((representsEquivComponentMorals hchain hm1).symm g).1 x.1 := by
  refine jointParentOfChoices_eq_of_represents X
    ((representsEquivComponentMorals hchain hm1).symm g).2 fun c ↦ ?_
  rw [coe_representsEquivComponentMorals_symm_apply]
  exact (induce_combineComponentMorals hchain (fun c' ↦ (g c').1) c.1).symm

private noncomputable def validJointParentEquivChoices [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed) (X : Finset V) (P : X → Finset V) :
    {D : Digraph V // G.Represents D ∧ (fun x : X ↦ dagParentFinset D x.1) = P} ≃
      {f : ∀ c : touchedComponents G X, Digraph (compVertexSet G c.1) //
          f ∈ touchedMoralChoices G X ∧ jointParentOfChoices G X f = P} ×
        ∀ c : {c : G.digon.ConnectedComponent // c ∉ touchedComponents G X},
          {D₀ : Digraph (compVertexSet G c.1) // D₀ ∈ compMoralDags G c.1} := by
  classical
  let e := representsEquivComponentMorals hchain hm1
  refine
    { toFun := fun D ↦
        let g := e ⟨D.1, D.2.1⟩
        (⟨fun c ↦ (g c.1).1,
            mem_touchedMoralChoices.mpr fun c ↦ (g c.1).2,
            (jointParentOfChoices_eq_of_represents X D.2.1 fun c ↦ rfl).trans D.2.2⟩,
          fun c ↦ g c.1)
      invFun := fun fg ↦
        let g : ∀ c : G.digon.ConnectedComponent,
            {D₀ : Digraph (compVertexSet G c) // D₀ ∈ compMoralDags G c} := fun c ↦
          if hc : c ∈ touchedComponents G X then
            ⟨fg.1.1 ⟨c, hc⟩, mem_touchedMoralChoices.mp fg.1.2.1 ⟨c, hc⟩⟩
          else fg.2 ⟨c, hc⟩
        let D := e.symm g
        ⟨D.1, D.2, by
          have hfg : (fun c : touchedComponents G X ↦ (g c.1).1) = fg.1.1 :=
            funext fun c ↦ congrArg Subtype.val (dite_eq_left c.2)
          rw [← fg.1.2.2, ← hfg]
          exact (jointParentOfChoices_eq_combine hchain hm1 X g).symm⟩
      left_inv := fun D ↦ by
        refine Subtype.ext ?_
        dsimp only
        have hg : (fun c : G.digon.ConnectedComponent ↦
            if hc : c ∈ touchedComponents G X then
              ⟨(e ⟨D.1, D.2.1⟩ c).1, (e ⟨D.1, D.2.1⟩ c).2⟩
            else e ⟨D.1, D.2.1⟩ c) = e ⟨D.1, D.2.1⟩ := by
          ext1 c
          by_cases hc : c ∈ touchedComponents G X <;> simp [hc]
        rw [hg, e.symm_apply_apply]
      right_inv := fun fg ↦ by
        let g : ∀ c : G.digon.ConnectedComponent,
            {D₀ : Digraph (compVertexSet G c) // D₀ ∈ compMoralDags G c} := fun c ↦
          if hc : c ∈ touchedComponents G X then
            ⟨fg.1.1 ⟨c, hc⟩, mem_touchedMoralChoices.mp fg.1.2.1 ⟨c, hc⟩⟩
          else fg.2 ⟨c, hc⟩
        have hstep : e ⟨(e.symm g).1, (e.symm g).2⟩ = g := e.apply_symm_apply g
        refine Prod.ext (Subtype.ext (funext fun c ↦ ?_)) (funext fun c ↦ ?_)
        · exact (congrArg (fun h ↦ (h c.1).1) hstep).trans
            (congrArg Subtype.val (dite_eq_left c.2))
        · exact (congrArg (fun h ↦ h c.1) hstep).trans (dite_eq_right c.2) }

/-- **Corollary 3 (`\label{corollary:ida}`, Joint IDA multiplicity identity)**: in any finite
Meek-1-closed chain graph `G`, every joint parent-set tuple `P` on `X` appears in
`validJointParentSets G X` with multiplicity equal to its multiplicity in `jointIdaParentSets G X`
multiplied by the number of moral orientations of the untouched components of `G.digon`. -/
theorem count_validJointParentSets_eq_mul_count_jointIda [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed)
    (X : Finset V) [DecidableEq (X → Finset V)] (P : X → Finset V) :
    (validJointParentSets G X).count P =
      (jointIdaParentSets G X).count P *
        Nat.card (∀ c : {c : G.digon.ConnectedComponent // c ∉ touchedComponents G X},
          {D₀ : Digraph (compVertexSet G c.1) // D₀ ∈ compMoralDags G c.1}) := by
  rw [count_validJointParentSets, count_jointIdaParentSets, ← Nat.card_prod]
  exact Nat.card_congr (validJointParentEquivChoices hchain hm1 X P)

/-- In any finite graph `G` with chordal `G.digon`, there is at least one valid choice of moral
orientations on the components of `G.digon` disjoint from `X`. -/
theorem card_untouchedMoralChoices_pos [Finite V] {G : MixedGraph V}
    (hchord : G.digon.IsChordal) (X : Finset V) :
    0 < Nat.card (∀ c : {c : G.digon.ConnectedComponent // c ∉ touchedComponents G X},
      {D₀ : Digraph (compVertexSet G c.1) // D₀ ∈ compMoralDags G c.1}) := by
  have hfin_comp : Finite G.digon.ConnectedComponent :=
    Finite.of_surjective G.digon.connectedComponentMk Quot.mk_surjective
  have hfin_sub : Finite {c : G.digon.ConnectedComponent // c ∉ touchedComponents G X} :=
    Subtype.finite
  have hfin_val : ∀ c : G.digon.ConnectedComponent,
      Finite {D₀ : Digraph (compVertexSet G c) // D₀ ∈ compMoralDags G c} := fun c ↦
    Finset.finite_toSet (compMoralDags G c)
  have hne : Nonempty (∀ c : {c : G.digon.ConnectedComponent // c ∉ touchedComponents G X},
      {D₀ : Digraph (compVertexSet G c.1) // D₀ ∈ compMoralDags G c.1}) := by
    refine ⟨fun c ↦ ?_⟩
    have hex := (hchord.induce (compVertexSet G c.1)).exists_isMoralOrientation
    exact ⟨Classical.choose hex, mem_compMoralDags.mpr (Classical.choose_spec hex)⟩
  exact Nat.card_pos

/-- **Corollary 3 (`\label{corollary:ida}`, Joint IDA distinct elements)**:
`jointIdaParentSets G X` and `validJointParentSets G X` contain the exact same distinct elements.
-/
theorem mem_jointIdaParentSets_iff_mem_validJointParentSets [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hchord : G.digon.IsChordal) (hm1 : G.IsMeek1Closed)
    (X : Finset V) (P : X → Finset V) :
    P ∈ jointIdaParentSets G X ↔ P ∈ validJointParentSets G X := by
  classical
  rw [← Multiset.count_pos, ← Multiset.count_pos,
    count_validJointParentSets_eq_mul_count_jointIda hchain hm1 X P]
  exact (Nat.mul_pos_iff_of_pos_right (card_untouchedMoralChoices_pos hchord X)).symm

/-- **Corollary 3 (`\label{corollary:ida}`, Joint IDA multiplicity ratio)**: the ratio of
multiplicities of any two joint parent-set tuples `P₁, P₂` in `validJointParentSets G X` equals
their ratio of multiplicities in `jointIdaParentSets G X`. -/
theorem count_jointIda_mul_eq_count_validJoint_mul [Finite V] {G : MixedGraph V}
    (hchain : G.IsChainGraph) (hm1 : G.IsMeek1Closed)
    (X : Finset V) [DecidableEq (X → Finset V)] (P₁ P₂ : X → Finset V) :
    (validJointParentSets G X).count P₁ * (jointIdaParentSets G X).count P₂ =
      (validJointParentSets G X).count P₂ * (jointIdaParentSets G X).count P₁ := by
  rw [count_validJointParentSets_eq_mul_count_jointIda hchain hm1 X P₁,
    count_validJointParentSets_eq_mul_count_jointIda hchain hm1 X P₂]
  ac_rfl

/-- Multiplicity identity for `jointIdaParentSets` specialized to
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_count_validJoint_eq_mul_count_jointIda [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    (X : Finset V) [DecidableEq (X → Finset V)] (P : X → Finset V) :
    (validJointParentSets (essentialMPDAG C (tieredKnowledge τ)) X).count P =
      (jointIdaParentSets (essentialMPDAG C (tieredKnowledge τ)) X).count P *
        Nat.card (∀ c : {c : (essentialMPDAG C (tieredKnowledge τ)).digon.ConnectedComponent //
            c ∉ touchedComponents (essentialMPDAG C (tieredKnowledge τ)) X},
          {D₀ : Digraph (compVertexSet (essentialMPDAG C (tieredKnowledge τ)) c.1) //
            D₀ ∈ compMoralDags (essentialMPDAG C (tieredKnowledge τ)) c.1}) :=
  count_validJointParentSets_eq_mul_count_jointIda
    (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isMeek1Closed hC hc) X P

/-- **Corollary 3 (`\label{corollary:ida}`, Joint IDA distinct elements)** specialized to
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_jointIda_toFinset_eq [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) (X : Finset V)
    [DecidableEq (X → Finset V)] :
    (jointIdaParentSets (essentialMPDAG C (tieredKnowledge τ)) X).toFinset =
      (validJointParentSets (essentialMPDAG C (tieredKnowledge τ)) X).toFinset := by
  ext P
  simp only [Multiset.mem_toFinset]
  exact mem_jointIdaParentSets_iff_mem_validJointParentSets
    (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isChordal_digon hC hc)
    (essentialMPDAG_tiered_isMeek1Closed hC hc) X P

/-- **Corollary 3 (`\label{corollary:ida}`, Joint IDA multiplicity ratio)** specialized to
`essentialMPDAG C (tieredKnowledge τ)`. -/
theorem essentialMPDAG_tiered_jointIda_ratio_eq [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) (X : Finset V)
    [DecidableEq (X → Finset V)] (P₁ P₂ : X → Finset V) :
    (validJointParentSets (essentialMPDAG C (tieredKnowledge τ)) X).count P₁ *
        (jointIdaParentSets (essentialMPDAG C (tieredKnowledge τ)) X).count P₂ =
      (validJointParentSets (essentialMPDAG C (tieredKnowledge τ)) X).count P₂ *
        (jointIdaParentSets (essentialMPDAG C (tieredKnowledge τ)) X).count P₁ :=
  count_jointIda_mul_eq_count_validJoint_mul
    (essentialMPDAG_tiered_isChainGraph hC hc) (essentialMPDAG_tiered_isMeek1Closed hC hc) X P₁ P₂

end LocalAndJointIDA

end Papers.arxiv_2306_01638
