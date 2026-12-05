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

public import Papers.arxiv_2306_01638.Errata

/-!
# Case-2 Refutations and Joint Non-Vacuity Witnesses (`arXiv:2306.01638v1`)

Provides public joint single-DAG consistency witnesses, a standing-hypothesis non-vacuity theorem,
and universe-polymorphic formal refutations (`0`-`sorry`, standard Lean axioms) of the literal
sufficiency (`⇐`) direction of Theorem 2 and Corollary 4
(`\label{corollary:informative}`, both cases `(iv)` and `(iii)`).

## Main declarations

- Joint single-DAG witnesses: `errata4_joint_witness`, `errata5a_joint_witness`,
  `errata5b_joint_witness`
- Standing-hypothesis non-vacuity: `theorem2_standing_hypotheses_nonvacuous`
- Universe-polymorphic formal Case-2 refutations: `theorem2_sufficiency_false`,
  `corollary4_literal_false_iv`, `corollary4_literal_false_iii`

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 4.1, Theorem 2 (`\label{mainthm}`, lines 363–370; proof lines 1057–1062)
- Section 4.2, Corollary 4 (`\label{corollary:informative}`, lines 418–429; proof lines 1066–1074)
- See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01638

section Case2Refutations

private lemma toSimpleGraphInclusive_adj_iff {V : Type*} (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma getElem_eq_of_eq {V : Type*} {π : List V} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < π.length) (hk₂ : k₂ < π.length) (h : k₁ = k₂) :
    π[k₁]'hk₁ = π[k₂]'hk₂ := by subst h; rfl

private lemma isFullyShieldedEdge_iff_forall {V : Type*} {G : MixedGraph V} {u v : V} :
    IsFullyShieldedEdge G u v ↔ G.underlyingGraph.Adj u v ∧
      ∀ w : V, (G.underlyingGraph.Adj u w ∧ w ≠ v) ↔ (G.underlyingGraph.Adj v w ∧ w ≠ u) := by
  simp only [isFullyShieldedEdge_iff, Set.ext_iff, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
    Set.mem_singleton_iff]

private lemma essentialGraph_eq_ofSimpleGraph_of_no_immorality {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsAcyclic) (himm : ∀ a b c : V, ¬ D.IsImmorality a b c) :
    D.essentialGraph = MixedGraph.ofSimpleGraph D.toSimpleGraphInclusive := by
  have hpat_noarc : ∀ u v : V, ¬ D.patternGraph.arc u v := fun u v h ↦ by
    obtain ⟨_, w, hw⟩ := (hD.patternGraph_arc_iff u v).mp h; exact himm u v w hw
  have hpat_eq : D.patternGraph = MixedGraph.ofSimpleGraph D.toSimpleGraphInclusive := by
    ext u v
    · simp only [Digraph.patternGraph_digon_adj, MixedGraph.ofSimpleGraph_digon,
        toSimpleGraphInclusive_adj_iff, hpat_noarc, not_false_eq_true, and_true]
    · simp only [MixedGraph.ofSimpleGraph_arc, iff_false]; exact hpat_noarc u v
  have h13 : D.patternGraph.IsMeek13Closed := by
    rw [hpat_eq, MixedGraph.isMeek13Closed_iff, MixedGraph.isMeek1Closed_iff,
      MixedGraph.isMeek2Closed_iff, MixedGraph.isMeek3Closed_iff]
    refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
    · obtain ⟨_, _, ha, _⟩ := MixedGraph.meekRule1_iff.mp h; simp at ha
    · obtain ⟨_, _, ha, _⟩ := MixedGraph.meekRule2_iff.mp h; simp at ha
    · obtain ⟨_, _, _, _, _, _, _, ha, _⟩ := MixedGraph.meekRule3_iff.mp h; simp at ha
  exact (hD.eq_essentialGraph_of_meek13Reach_patternGraph
    (MixedGraph.meek13Reach_iff.mpr .refl) h13).symm.trans hpat_eq

private def digraphComap {V W : Type*} (e : W → V) (D : Digraph V) : Digraph W :=
  ⟨fun u v ↦ D.Adj (e u) (e v)⟩

private lemma digraphComap_adj {V W : Type*} (e : W → V) (D : Digraph V) (u v : W) :
    (digraphComap e D).Adj u v ↔ D.Adj (e u) (e v) := Iff.rfl

private def mixedComap {V W : Type*} (e : W ≃ V) (G : MixedGraph V) : MixedGraph W where
  digon := G.digon.comap e
  arc u v := G.arc (e u) (e v)
  arc_asymm := fun _ _ h1 h2 ↦ G.arc_asymm h1 h2
  disjoint_digon_arc := fun _ _ h1 h2 ↦ G.disjoint_digon_arc h1 h2

private lemma mixedComap_digon {V W : Type*} (e : W ≃ V) (G : MixedGraph V) :
    (mixedComap e G).digon = G.digon.comap e := rfl

private lemma mixedComap_arc {V W : Type*} (e : W ≃ V) (G : MixedGraph V) (u v : W) :
    (mixedComap e G).arc u v ↔ G.arc (e u) (e v) := Iff.rfl

private lemma mixedComap_underlyingGraph {V W : Type*} (e : W ≃ V) (G : MixedGraph V) :
    (mixedComap e G).underlyingGraph = G.underlyingGraph.comap e := by
  ext u v; simp [MixedGraph.underlyingGraph_adj, mixedComap_digon, mixedComap_arc]

private lemma mixedComap_ofSimpleGraph {V W : Type*} (e : W ≃ V) (H : SimpleGraph V) :
    mixedComap e (MixedGraph.ofSimpleGraph H) = MixedGraph.ofSimpleGraph (H.comap e) := by
  ext u v <;> simp [mixedComap_digon, mixedComap_arc]

private lemma transGen_digraphComap {V W : Type*} (e : W → V) (D : Digraph V)
    {a b : W} (h : Relation.TransGen (digraphComap e D).Adj a b) :
    Relation.TransGen D.Adj (e a) (e b) := by
  induction h with
  | single hadj => exact .single hadj
  | tail _ hadj ih => exact .tail ih hadj

private lemma isAcyclic_digraphComap {V W : Type*} (e : W ≃ V) {D : Digraph V}
    (hD : D.IsAcyclic) : (digraphComap e D).IsAcyclic := by
  rw [Digraph.isAcyclic_iff] at hD ⊢
  exact fun w hw ↦ hD (e w) (transGen_digraphComap e D hw)

private lemma isImmorality_digraphComap_iff {V W : Type*} (e : W ≃ V) (D : Digraph V)
    (a b c : W) : (digraphComap e D).IsImmorality a b c ↔ D.IsImmorality (e a) (e b) (e c) := by
  simp only [Digraph.isImmorality_iff, digraphComap_adj, ne_eq, e.injective.eq_iff]

private lemma toSimpleGraphInclusive_digraphComap {V W : Type*} (e : W ≃ V) (D : Digraph V) :
    (digraphComap e D).toSimpleGraphInclusive = D.toSimpleGraphInclusive.comap e := by
  ext u v
  simp only [SimpleGraph.comap_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    digraphComap_adj, ne_eq, e.injective.eq_iff]

private lemma represents_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (D : Digraph W) :
    (mixedComap e G).Represents D ↔ G.Represents (digraphComap e.symm D) := by
  simp only [MixedGraph.represents_iff, toSimpleGraphInclusive_digraphComap,
    mixedComap_underlyingGraph, mixedComap_arc, MixedGraph.isVStructure_iff,
    Digraph.isImmorality_iff, digraphComap_adj, ne_eq]
  have h1 : D.IsAcyclic ↔ (digraphComap e.symm D).IsAcyclic := by
    refine ⟨fun h ↦ isAcyclic_digraphComap e.symm h, fun h ↦ ?_⟩
    have h' := isAcyclic_digraphComap e h
    convert h' using 1; ext a b; simp [digraphComap_adj]
  have h2 : D.toSimpleGraphInclusive = G.underlyingGraph.comap e ↔
      D.toSimpleGraphInclusive.comap e.symm = G.underlyingGraph := by
    simp only [SimpleGraph.ext_iff, funext_iff, SimpleGraph.comap_adj, eq_iff_iff]
    exact ⟨fun h a b ↦ by simpa using h (e.symm a) (e.symm b),
      fun h a b ↦ by simpa using h (e a) (e b)⟩
  have h3 : (∀ u v : W, G.arc (e u) (e v) → D.Adj u v) ↔
      ∀ u v : V, G.arc u v → D.Adj (e.symm u) (e.symm v) :=
    ⟨fun h u v ha ↦ h (e.symm u) (e.symm v) (by simpa),
      fun h u v ha ↦ by simpa using h (e u) (e v) ha⟩
  have h4 : (∀ u w v : W,
        u ≠ v ∧ D.Adj u w ∧ D.Adj v w ∧ ¬ D.Adj u v ∧ ¬ D.Adj v u →
        u ≠ v ∧ G.arc (e u) (e w) ∧ G.arc (e v) (e w) ∧
          ¬ G.underlyingGraph.Adj (e u) (e v)) ↔
      (∀ u w v : V,
        u ≠ v ∧ D.Adj (e.symm u) (e.symm w) ∧ D.Adj (e.symm v) (e.symm w) ∧
          ¬ D.Adj (e.symm u) (e.symm v) ∧ ¬ D.Adj (e.symm v) (e.symm u) →
        u ≠ v ∧ G.arc u w ∧ G.arc v w ∧ ¬ G.underlyingGraph.Adj u v) := by
    constructor
    · intro h u w v hx
      simpa using h (e.symm u) (e.symm w) (e.symm v)
        ⟨fun heq ↦ hx.1 (by simpa using congrArg e heq), by simpa using hx.2⟩
    · intro h u w v hx
      have h' := h (e u) (e w) (e v)
        ⟨fun heq ↦ hx.1 (e.injective heq), by simpa using hx.2⟩
      simpa [e.injective.eq_iff] using h'
  exact and_congr h1 (and_congr h2 (and_congr h3 h4))

private lemma digraphEncodes_comp_iff {V W : Type*} (e : W ≃ V) (D : Digraph W)
    (τ : TieredOrdering V) :
    DigraphEncodes D (tieredKnowledge (τ ∘ e)) ↔
      DigraphEncodes (digraphComap e.symm D) (tieredKnowledge τ) := by
  simp only [digraphEncodes_tieredKnowledge_iff, digraphComap_adj, Function.comp_apply]
  exact ⟨fun h u v hadj ↦ by simpa using h hadj,
    fun h u v hadj ↦ by simpa using h (u := e u) (v := e v) (by simpa using hadj)⟩

private lemma consistentWith_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) :
    ConsistentWith (mixedComap e G) (tieredKnowledge (τ ∘ e)) ↔
      ConsistentWith G (tieredKnowledge τ) := by
  simp only [consistentWith_iff]
  constructor
  · rintro ⟨D, hrep, henc⟩
    exact ⟨digraphComap e.symm D, (represents_mixedComap_iff e G D).mp hrep,
      (digraphEncodes_comp_iff e D τ).mp henc⟩
  · rintro ⟨D, hrep, henc⟩
    have hsub : digraphComap e.symm (digraphComap e D) = D := by
      ext a b; simp [digraphComap_adj]
    exact ⟨digraphComap e D, (represents_mixedComap_iff e G _).mpr (hsub.symm ▸ hrep),
      (digraphEncodes_comp_iff e _ τ).mpr (hsub.symm ▸ henc)⟩

private lemma essentialMPDAG_mixedComap {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) :
    essentialMPDAG (mixedComap e G) (tieredKnowledge (τ ∘ e)) =
      mixedComap e (essentialMPDAG G (tieredKnowledge τ)) := by
  have harc : ∀ u v : W,
      (essentialMPDAG (mixedComap e G) (tieredKnowledge (τ ∘ e))).arc u v ↔
        (mixedComap e (essentialMPDAG G (tieredKnowledge τ))).arc u v := fun u v ↦ by
    simp only [mixedComap_arc, essentialMPDAG_arc, mixedComap_underlyingGraph,
      SimpleGraph.comap_adj, consistentWith_mixedComap_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h D hrep henc ↦ ?_,
        fun h D hrep henc ↦ ?_⟩
    · have hsub : digraphComap e.symm (digraphComap e D) = D := by
        ext a b; simp [digraphComap_adj]
      have := h (digraphComap e D) ((represents_mixedComap_iff e G _).mpr (hsub.symm ▸ hrep))
        ((digraphEncodes_comp_iff e _ τ).mpr (hsub.symm ▸ henc))
      simpa [digraphComap_adj] using this
    · have := h (digraphComap e.symm D) ((represents_mixedComap_iff e G D).mp hrep)
        ((digraphEncodes_comp_iff e D τ).mp henc)
      simpa [digraphComap_adj] using this
  ext u v
  · simp only [mixedComap_digon, SimpleGraph.comap_adj, essentialMPDAG_digon_adj,
      mixedComap_underlyingGraph]
    exact and_congr_right fun _ ↦ and_congr (not_congr (harc u v)) (not_congr (harc v u))
  · exact harc u v

private lemma connected_comap {V W : Type*} (e : W ≃ V) {H : SimpleGraph V}
    (h : H.Connected) : (H.comap e).Connected where
  preconnected u v := by
    obtain ⟨w⟩ := h.preconnected (e u) (e v)
    exact ⟨(w.map ⟨e.symm, fun hadj ↦ by simpa [SimpleGraph.comap_adj] using hadj⟩).copy
      (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
  nonempty := h.nonempty.map e.symm

private lemma isNormalizedTiered_comp {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V)
    {τ : TieredOrdering V} {T : ℕ} (h : IsNormalizedTiered τ T) :
    IsNormalizedTiered (τ ∘ e) T := by
  rw [isNormalizedTiered_iff] at h ⊢
  refine ⟨Fintype.card_congr e ▸ h.1, fun w ↦ h.2.1 (e w), fun t ht1 htT ↦ ?_⟩
  obtain ⟨v, hv⟩ := h.2.2 t ht1 htT
  exact ⟨e.symm v, by simp [hv]⟩

private lemma isSimplePath_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    {π : List W} : IsSimplePath (mixedComap e G) π ↔ IsSimplePath G (π.map e) := by
  simp only [isSimplePath_iff, ne_eq, List.map_eq_nil_iff, List.nodup_map_iff e.injective,
    List.length_map, mixedComap_underlyingGraph, SimpleGraph.comap_adj, List.getElem_map]

private lemma isUnshieldedPath_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    {π : List W} : IsUnshieldedPath (mixedComap e G) π ↔ IsUnshieldedPath G (π.map e) := by
  simp only [isUnshieldedPath_iff, isSimplePath_mixedComap_iff, List.length_map,
    mixedComap_underlyingGraph, SimpleGraph.comap_adj, List.getElem_map]

private lemma isEarlierPath_comp_iff {V W : Type*} (e : W ≃ V) (τ : TieredOrdering V)
    {π₁ π₂ : List W} :
    IsEarlierPath (τ ∘ e) π₁ π₂ ↔ IsEarlierPath τ (π₁.map e) (π₂.map e) := by
  simp only [isEarlierPath_iff, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨v, hv, h⟩; exact ⟨e v, ⟨v, hv, rfl⟩, fun w ⟨w', hw', hwe⟩ ↦ hwe ▸ h w' hw'⟩
  · rintro ⟨v, ⟨v', hv', rfl⟩, h⟩; exact ⟨v', hv', fun w hw ↦ h (e w) ⟨w, hw, rfl⟩⟩

private lemma isInfix_map_iff {V W : Type*} (e : W ≃ V) {s π : List W} :
    (s.map e).IsInfix (π.map e) ↔ s.IsInfix π := by
  constructor
  · rintro ⟨l, r, h⟩
    have h' := congrArg (List.map e.symm) h
    simp only [List.map_append, List.map_map, Function.comp_def, Equiv.symm_apply_apply,
      List.map_id'] at h'
    exact ⟨l.map e.symm, r.map e.symm, h'⟩
  · rintro ⟨l, r, h⟩
    exact ⟨l.map e, r.map e, by simpa only [List.map_append] using congrArg (List.map e) h⟩

private lemma isEarliestPath_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) {π : List W} :
    IsEarliestPath (mixedComap e G) (τ ∘ e) π ↔ IsEarliestPath G τ (π.map e) := by
  rw [isEarliestPath_iff, isEarliestPath_iff, isSimplePath_mixedComap_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨π₁, sub, hsp, hearl, hlen, h1, h2⟩
    exact ⟨π₁.map e, sub.map e, (isSimplePath_mixedComap_iff e G).mp hsp,
      (isEarlierPath_comp_iff e τ).mp hearl, by simpa using hlen,
      (isInfix_map_iff e).mpr h1, (isInfix_map_iff e).mpr h2⟩
  · rintro ⟨π₁, sub, hsp, hearl, hlen, h1, h2⟩
    have hπ₁ : (π₁.map e.symm).map e = π₁ := by simp [List.map_map, Function.comp_def]
    have hsub : (sub.map e.symm).map e = sub := by simp [List.map_map, Function.comp_def]
    have hsp' : IsSimplePath (mixedComap e G) (π₁.map e.symm) := by
      rw [isSimplePath_mixedComap_iff, hπ₁]; exact hsp
    have hearl' : IsEarlierPath (τ ∘ e) (π₁.map e.symm) π := by
      rw [isEarlierPath_comp_iff, hπ₁]; exact hearl
    have h1' : (sub.map e.symm).IsInfix (π₁.map e.symm) := by
      rw [← isInfix_map_iff e, hsub, hπ₁]; exact h1
    have h2' : (sub.map e.symm).IsInfix π := by
      rw [← isInfix_map_iff e, hsub]; exact h2
    exact ⟨π₁.map e.symm, sub.map e.symm, hsp', hearl', by simpa using hlen, h1', h2'⟩

private lemma tieredUndirected_mixedComap {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) :
    tieredUndirected (mixedComap e G) (τ ∘ e) = mixedComap e (tieredUndirected G τ) := by
  ext u v <;> simp [mixedComap_digon, mixedComap_arc]

private lemma isFirstCrossTierForward_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) {π : List W} {u v : W} :
    IsFirstCrossTierForward (mixedComap e G) (τ ∘ e) π u v ↔
      IsFirstCrossTierForward G τ (π.map e) (e u) (e v) := by
  simp only [isFirstCrossTierForward_iff, List.length_map, List.getElem_map,
    tieredUndirected_mixedComap, mixedComap_arc, e.injective.eq_iff]

private lemma isFirstCrossTierOnPath_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) {π : List W} {u v : W} :
    IsFirstCrossTierOnPath (mixedComap e G) (τ ∘ e) π u v ↔
      IsFirstCrossTierOnPath G τ (π.map e) (e u) (e v) := by
  simp only [isFirstCrossTierOnPath_iff, isFirstCrossTierForward_mixedComap_iff, List.map_reverse]

private lemma isFullyShieldedEdge_mixedComap_iff {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    {u v : W} :
    IsFullyShieldedEdge (mixedComap e G) u v ↔ IsFullyShieldedEdge G (e u) (e v) := by
  simp only [isFullyShieldedEdge_iff_forall, mixedComap_underlyingGraph, SimpleGraph.comap_adj]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · have h' := h (e.symm w)
    simpa only [Equiv.apply_symm_apply, ne_eq, Equiv.symm_apply_eq] using h'
  · have h' := h (e w)
    simpa only [ne_eq, e.injective.eq_iff] using h'

private lemma ncard_fullyShielded_mixedComap {V W : Type*} (e : W ≃ V) (G : MixedGraph V)
    (τ : TieredOrdering V) :
    Set.ncard {p : W × W | IsFullyShieldedEdge (mixedComap e G) p.1 p.2 ∧
        (tieredUndirected (mixedComap e G) (τ ∘ e)).arc p.1 p.2} =
      Set.ncard {p : V × V |
        IsFullyShieldedEdge G p.1 p.2 ∧ (tieredUndirected G τ).arc p.1 p.2} := by
  let f : W × W → V × V := fun p ↦ (e p.1, e p.2)
  have hf : Function.Injective f := fun p q hpq ↦
    Prod.ext (e.injective (congrArg Prod.fst hpq)) (e.injective (congrArg Prod.snd hpq))
  have him : f '' {p : W × W | IsFullyShieldedEdge (mixedComap e G) p.1 p.2 ∧
        (tieredUndirected (mixedComap e G) (τ ∘ e)).arc p.1 p.2} =
      {p : V × V | IsFullyShieldedEdge G p.1 p.2 ∧ (tieredUndirected G τ).arc p.1 p.2} := by
    ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hfs, harc⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨(isFullyShieldedEdge_mixedComap_iff e G).mp hfs,
        by simpa [tieredUndirected_mixedComap, mixedComap_arc] using harc⟩
    · rintro ⟨hfs, harc⟩
      exact ⟨(e.symm a, e.symm b),
        ⟨(isFullyShieldedEdge_mixedComap_iff e G).mpr
            (by simpa only [Equiv.apply_symm_apply] using hfs),
          by simpa [tieredUndirected_mixedComap, mixedComap_arc] using harc⟩,
        by simp⟩
  rw [← him, Set.ncard_image_of_injective _ hf]

private lemma firstCrossTierOnPath_iff_of_all_steps {V : Type*} {C : MixedGraph V}
    {τ₁ τ₂ : TieredOrdering V} {π : List V}
    (h1 : ∀ (i : ℕ) (hi : i + 1 < π.length),
      (tieredUndirected C τ₁).arc (π[i]'(by omega)) (π[i + 1]'hi) ↔
      (tieredUndirected C τ₂).arc (π[i]'(by omega)) (π[i + 1]'hi))
    (h2 : ∀ (i : ℕ) (hi : i + 1 < π.length),
      (tieredUndirected C τ₁).arc (π[i + 1]'hi) (π[i]'(by omega)) ↔
      (tieredUndirected C τ₂).arc (π[i + 1]'hi) (π[i]'(by omega)))
    (u v : V) :
    IsFirstCrossTierOnPath C τ₁ π u v ↔ IsFirstCrossTierOnPath C τ₂ π u v := by
  have fwd : ∀ (τₐ τ_b : TieredOrdering V) (ρ : List V),
      (∀ (i : ℕ) (hi : i + 1 < ρ.length),
        (tieredUndirected C τₐ).arc (ρ[i]'(by omega)) (ρ[i + 1]'hi) ↔
        (tieredUndirected C τ_b).arc (ρ[i]'(by omega)) (ρ[i + 1]'hi)) →
      IsFirstCrossTierForward C τₐ ρ u v → IsFirstCrossTierForward C τ_b ρ u v := by
    intro τₐ τ_b ρ hstep hf
    obtain ⟨i, hi, hu, hv, harc, hmin⟩ := isFirstCrossTierForward_iff.mp hf
    refine isFirstCrossTierForward_iff.mpr ⟨i, hi, hu, hv, ?_, fun k hk harc' ↦ ?_⟩
    · rw [← hu, ← hv] at harc ⊢; exact (hstep i hi).mp harc
    · exact hmin k hk ((hstep k (by omega)).mpr harc')
  have hrev1 : ∀ (i : ℕ) (hi : i + 1 < π.reverse.length),
      (tieredUndirected C τ₁).arc (π.reverse[i]'(by omega)) (π.reverse[i + 1]'hi) ↔
      (tieredUndirected C τ₂).arc (π.reverse[i]'(by omega)) (π.reverse[i + 1]'hi) := by
    intro i hi; simp only [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hi₁ : π.length - 1 - (i + 1) = π.length - 2 - i := by omega
    have hi₂ : π.length - 1 - i = π.length - 2 - i + 1 := by omega
    have h' := h2 (π.length - 2 - i) (by omega)
    rwa [← getElem_eq_of_eq (by omega) (by omega) hi₁,
      ← getElem_eq_of_eq (by omega) (by omega) hi₂] at h'
  simp only [isFirstCrossTierOnPath_iff]
  exact or_congr ⟨fwd τ₁ τ₂ π h1, fwd τ₂ τ₁ π fun i hi ↦ (h1 i hi).symm⟩
    ⟨fwd τ₁ τ₂ π.reverse hrev1, fwd τ₂ τ₁ π.reverse fun i hi ↦ (hrev1 i hi).symm⟩

private lemma tieredUndirected_of_firstCrossTierOnPath_steps {V : Type*} {C : MixedGraph V}
    {τ₁ τ₂ : TieredOrdering V} {π : List V}
    (h1 : ∀ (i : ℕ) (hi : i + 1 < π.length),
      IsCrossTierEdge (tieredUndirected C τ₂) τ₂ (π[i]'(by omega)) (π[i + 1]'hi) →
      IsCrossTierEdge (tieredUndirected C τ₁) τ₁ (π[i]'(by omega)) (π[i + 1]'hi))
    (h2 : ∀ (i : ℕ) (hi : i + 1 < π.length),
      IsCrossTierEdge (tieredUndirected C τ₂) τ₂ (π[i + 1]'hi) (π[i]'(by omega)) →
      IsCrossTierEdge (tieredUndirected C τ₁) τ₁ (π[i + 1]'hi) (π[i]'(by omega)))
    (u v : V) (hf : IsFirstCrossTierOnPath C τ₂ π u v) : (tieredUndirected C τ₁).arc u v := by
  have fwd : ∀ {ρ : List V},
      (∀ (i : ℕ) (hi : i + 1 < ρ.length),
        IsCrossTierEdge (tieredUndirected C τ₂) τ₂ (ρ[i]'(by omega)) (ρ[i + 1]'hi) →
        IsCrossTierEdge (tieredUndirected C τ₁) τ₁ (ρ[i]'(by omega)) (ρ[i + 1]'hi)) →
      IsFirstCrossTierForward C τ₂ ρ u v → (tieredUndirected C τ₁).arc u v := by
    intro ρ hstep h
    obtain ⟨i, hi, hu, hv, harc, _⟩ := isFirstCrossTierForward_iff.mp h
    rw [← hu, ← hv] at harc ⊢
    exact (isCrossTierEdge_iff.mp (hstep i hi (isCrossTierEdge_iff.mpr
      ⟨harc, ((tieredUndirected_arc C τ₂ _ _).mp harc).2⟩))).1
  rcases isFirstCrossTierOnPath_iff.mp hf with hf_fwd | hf_rev
  · exact fwd h1 hf_fwd
  · refine fwd (fun i hi ↦ ?_) hf_rev
    simp only [List.length_reverse] at hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have hi₁ : π.length - 1 - (i + 1) = π.length - 2 - i := by omega
    have hi₂ : π.length - 1 - i = π.length - 2 - i + 1 := by omega
    have h' := h2 (π.length - 2 - i) (by omega)
    rwa [← getElem_eq_of_eq (by omega) (by omega) hi₁,
      ← getElem_eq_of_eq (by omega) (by omega) hi₂] at h'

/-- Joint single-DAG consistency witness for the Theorem 2 counterexample (`errataCpdag4`). -/
theorem errata4_joint_witness :
    errataCpdag4.IsCPDAG ∧ errataCpdag4.digon.Connected ∧ errataCpdag4.digon.IsChordal ∧
    errataCpdag4.Represents errataDag4 ∧
    DigraphEncodes errataDag4 (tieredKnowledge tau4_1) ∧
    DigraphEncodes errataDag4 (tieredKnowledge tau4_2) := by
  refine ⟨isCPDAG_errataCpdag4, connected_errataCpdag4_digon, isCPDAG_errataCpdag4.isChordal_digon,
    ?_, ?_, ?_⟩
  · rw [errataCpdag4_def]; exact isAcyclic_errataDag4.essentialGraph_represents_self
  · rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag4_adj, tau4_1_apply]; decide
  · rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag4_adj, tau4_2_apply]; decide

/-- Joint single-DAG consistency witness for the Corollary 4 `(i) ∧ (ii) ∧ (iv)` counterexample
(`errataCpdag5a`). -/
theorem errata5a_joint_witness :
    errataCpdag5a.IsCPDAG ∧ errataCpdag5a.digon.Connected ∧ errataCpdag5a.digon.IsChordal ∧
    errataCpdag5a.Represents errataDag5a ∧
    DigraphEncodes errataDag5a (tieredKnowledge tau5a_1) ∧
    DigraphEncodes errataDag5a (tieredKnowledge tau5a_2) := by
  refine ⟨isCPDAG_errataCpdag5a, connected_errataCpdag5a_digon,
    isCPDAG_errataCpdag5a.isChordal_digon, ?_, ?_, ?_⟩
  · rw [errataCpdag5a_def]; exact isAcyclic_errataDag5a.essentialGraph_represents_self
  · rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag5a_adj, tau5a_1_apply]; decide
  · rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag5a_adj, tau5a_2_apply]; decide

/-- Joint single-DAG consistency witness for the Corollary 4 `(i) ∧ (ii) ∧ (iii)` counterexample
(`errataCpdag5b`). -/
theorem errata5b_joint_witness :
    errataCpdag5b.IsCPDAG ∧ errataCpdag5b.digon.Connected ∧ errataCpdag5b.digon.IsChordal ∧
    errataCpdag5b.Represents errataDag5b ∧
    DigraphEncodes errataDag5b (tieredKnowledge tau5b_1) ∧
    DigraphEncodes errataDag5b (tieredKnowledge tau5b_2) := by
  refine ⟨isCPDAG_errataCpdag5b, connected_errataCpdag5b_digon,
    isCPDAG_errataCpdag5b.isChordal_digon, ?_, ?_, ?_⟩
  · rw [errataCpdag5b_def]; exact isAcyclic_errataDag5b.essentialGraph_represents_self
  · rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag5b_adj, tau5b_1_apply]; decide
  · rw [digraphEncodes_tieredKnowledge_iff]; simp only [errataDag5b_adj, tau5b_2_apply]; decide

/-- Standing-hypothesis non-vacuity for Theorem 2 and Corollary 4: a non-complete connected
chordal CPDAG (`errataCpdag4` on `Fin 4`) and two distinct surjective compatible tiered orderings
(`tau4_1`, `tau4_2` with `tau4_2` refining `tau4_1`) jointly encode a common true DAG
`errataDag4 ∈ [errataCpdag4]` and satisfy both graphical hypotheses (i) and (ii). -/
theorem theorem2_standing_hypotheses_nonvacuous :
    errataCpdag4.IsCPDAG ∧ errataCpdag4.digon.Connected ∧ errataCpdag4.digon.IsChordal ∧
    ¬ (∀ u v : Fin 4, u ≠ v → errataCpdag4.digon.Adj u v) ∧
    tau4_1 ≠ tau4_2 ∧ IsNormalizedTiered tau4_1 2 ∧ IsNormalizedTiered tau4_2 3 ∧
    IsCompatibleTiered tau4_1 tau4_2 ∧ IsFinerTiered tau4_2 tau4_1 ∧
    (∃ D : Digraph (Fin 4), errataCpdag4.Represents D ∧
      DigraphEncodes D (tieredKnowledge tau4_1) ∧ DigraphEncodes D (tieredKnowledge tau4_2)) ∧
    (∀ π : List (Fin 4), IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) π →
      (IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_1 π ↔
        IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_2 π) ∧
      (IsEarliestPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) tau4_1 π →
        ∀ u v : Fin 4,
          IsFirstCrossTierOnPath errataCpdag4 tau4_1 π u v ↔
            IsFirstCrossTierOnPath errataCpdag4 tau4_2 π u v)) ∧
    (∀ u v : Fin 4, IsFullyShieldedEdge errataCpdag4 u v →
      ((tieredUndirected errataCpdag4 tau4_1).arc u v ↔
        (tieredUndirected errataCpdag4 tau4_2).arc u v)) := by
  have hce := theorem_2_sufficiency_counterexample
  have hj := errata4_joint_witness
  refine ⟨hj.1, hj.2.1, hj.2.2.1, fun hcomp ↦ ?_, hce.2.2.2.1, hce.2.2.2.2.1,
    hce.2.2.2.2.2.1, hce.2.2.2.2.2.2.1, hce.2.2.2.2.2.2.2.1, ⟨errataDag4, hj.2.2.2⟩,
    fun π hU ↦ ⟨(hce.2.2.2.2.2.2.2.2.2.2.1 π).1, fun hE u v ↦ ?_⟩,
    fun u v hfs ↦ (hce.2.2.2.2.2.2.2.2.2.2.2.1 u v hfs).2⟩
  · have h03 := hcomp 0 3 (by decide)
    rw [errataCpdag4_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon,
      toSimpleGraphInclusive_adj_iff] at h03
    simp only [errataDag4_adj] at h03
    revert h03; decide
  · exact firstCrossTierOnPath_iff_of_all_steps
      (fun i hi ↦ ((hce.2.2.2.2.2.2.2.2.2.2.1 π).2 hU hE i hi).1)
      (fun i hi ↦ ((hce.2.2.2.2.2.2.2.2.2.2.1 π).2 hU hE i hi).2) u v

/-- **Formal Case-2 refutation of Theorem 2 sufficiency (`\label{mainthm}`, `main.tex` lines
363–370)**: under all §2/§4 standing assumptions (finite nonempty `V`, connected chordal CPDAG,
distinct normalized compatible tiered orderings jointly encoding a common DAG `D ∈ [C]`),
conditions `(i)` and `(ii)` do not imply
`KnowledgeEquiv C (tieredKnowledge τ₁) (tieredKnowledge τ₂)`. -/
theorem theorem2_sufficiency_false.{u} :
    ¬ (∀ {V : Type u} [Fintype V] [Nonempty V] {C : MixedGraph V},
      C.IsCPDAG → C.digon.Connected → C.digon.IsChordal →
      ∀ {τ₁ τ₂ : TieredOrdering V} {T₁ T₂ : ℕ},
        τ₁ ≠ τ₂ → IsNormalizedTiered τ₁ T₁ → IsNormalizedTiered τ₂ T₂ →
        IsCompatibleTiered τ₁ τ₂ →
        (∃ D : Digraph V, C.Represents D ∧
          DigraphEncodes D (tieredKnowledge τ₁) ∧
          DigraphEncodes D (tieredKnowledge τ₂)) →
        (∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
          (IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π ↔
            IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π) ∧
          (IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π →
            ∀ u v : V,
              IsFirstCrossTierOnPath C τ₁ π u v ↔
                IsFirstCrossTierOnPath C τ₂ π u v)) →
        (∀ u v : V, IsFullyShieldedEdge C u v →
          ((tieredUndirected C τ₁).arc u v ↔ (tieredUndirected C τ₂).arc u v)) →
        KnowledgeEquiv C (tieredKnowledge τ₁) (tieredKnowledge τ₂)) := by
  intro hclaim
  let e : ULift.{u} (Fin 4) ≃ Fin 4 := Equiv.ulift
  have hnv := theorem2_standing_hypotheses_nonvacuous
  have hce := theorem_2_sufficiency_counterexample
  have hC_eq : mixedComap e errataCpdag4 = (digraphComap e errataDag4).essentialGraph := by
    rw [essentialGraph_eq_ofSimpleGraph_of_no_immorality
      (isAcyclic_digraphComap e isAcyclic_errataDag4)]
    · rw [toSimpleGraphInclusive_digraphComap, ← mixedComap_ofSimpleGraph,
        errataCpdag4_eq_ofSimpleGraph]
    · exact fun a b c h ↦
        errataDag4_no_immorality _ _ _ ((isImmorality_digraphComap_iff e errataDag4 a b c).mp h)
  have hCP : (mixedComap e errataCpdag4).IsCPDAG :=
    MixedGraph.isCPDAG_iff.mpr
      ⟨digraphComap e errataDag4, isAcyclic_digraphComap e isAcyclic_errataDag4, hC_eq⟩
  have hkeq : KnowledgeEquiv (mixedComap e errataCpdag4)
      (tieredKnowledge (tau4_1 ∘ e)) (tieredKnowledge (tau4_2 ∘ e)) := by
    refine hclaim (V := ULift.{u} (Fin 4)) (C := mixedComap e errataCpdag4)
      hCP (connected_comap e hnv.2.1) hCP.isChordal_digon
      (τ₁ := tau4_1 ∘ e) (τ₂ := tau4_2 ∘ e) (T₁ := 2) (T₂ := 3)
      (fun h ↦ hnv.2.2.2.2.1 (funext fun x ↦ by simpa using congrFun h (e.symm x)))
      (isNormalizedTiered_comp e hnv.2.2.2.2.2.1)
      (isNormalizedTiered_comp e hnv.2.2.2.2.2.2.1)
      (isCompatibleTiered_iff.mpr fun a b h ↦
        (isCompatibleTiered_iff.mp hnv.2.2.2.2.2.2.2.1) (e a) (e b) h)
      ⟨digraphComap e errataDag4,
        (represents_mixedComap_iff e errataCpdag4 _).mpr (by
          convert errata4_joint_witness.2.2.2.1 using 1; ext a b; simp [digraphComap_adj]),
        (digraphEncodes_comp_iff e _ tau4_1).mpr (by
          convert errata4_joint_witness.2.2.2.2.1 using 1; ext a b; simp [digraphComap_adj]),
        (digraphEncodes_comp_iff e _ tau4_2).mpr (by
          convert errata4_joint_witness.2.2.2.2.2 using 1; ext a b; simp [digraphComap_adj])⟩
      (fun π hU ↦ ?_) (fun a b hfs ↦ ?_)
    · have hU' : IsUnshieldedPath (MixedGraph.ofSimpleGraph errataCpdag4.digon) (π.map e) := by
        rw [mixedComap_digon, ← mixedComap_ofSimpleGraph] at hU
        exact (isUnshieldedPath_mixedComap_iff e _).mp hU
      have hsub := hnv.2.2.2.2.2.2.2.2.2.2.1 (π.map e) hU'
      rw [mixedComap_digon, ← mixedComap_ofSimpleGraph, isEarliestPath_mixedComap_iff,
        isEarliestPath_mixedComap_iff]
      refine ⟨hsub.1, fun hE a b ↦ ?_⟩
      simpa only [isFirstCrossTierOnPath_mixedComap_iff] using hsub.2 hE (e a) (e b)
    · rw [isFullyShieldedEdge_mixedComap_iff] at hfs
      simpa only [tieredUndirected_mixedComap, mixedComap_arc] using
        hnv.2.2.2.2.2.2.2.2.2.2.2 (e a) (e b) hfs
  rw [knowledgeEquiv_iff, essentialMPDAG_mixedComap, essentialMPDAG_mixedComap] at hkeq
  have harc : (essentialMPDAG errataCpdag4 (tieredKnowledge tau4_1)).arc 1 2 ↔
      (essentialMPDAG errataCpdag4 (tieredKnowledge tau4_2)).arc 1 2 := by
    have := congrArg (fun G : MixedGraph (ULift.{u} (Fin 4)) ↦ G.arc (e.symm 1) (e.symm 2)) hkeq
    simpa only [mixedComap_arc, Equiv.apply_symm_apply, eq_iff_iff] using this
  exact hce.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 (harc.mpr hce.2.2.2.2.2.2.2.2.2.2.2.2.1.1)

/-- **Formal Case-2 refutation of Corollary 4, case `(iv)` (`\label{corollary:informative}`,
`main.tex` lines 418–429)**: under all §2/§4 standing assumptions, conditions `(i)`, `(ii)`, and
`(iv)` do not imply `IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂)`. -/
theorem corollary4_literal_false_iv.{u} :
    ¬ (∀ {V : Type u} [Fintype V] [Nonempty V] {C : MixedGraph V},
      C.IsCPDAG → C.digon.Connected → C.digon.IsChordal →
      ∀ {τ₁ τ₂ : TieredOrdering V} {T₁ T₂ : ℕ},
        τ₁ ≠ τ₂ → IsNormalizedTiered τ₁ T₁ → IsNormalizedTiered τ₂ T₂ →
        IsCompatibleTiered τ₁ τ₂ →
        (∃ D : Digraph V, C.Represents D ∧
          DigraphEncodes D (tieredKnowledge τ₁) ∧
          DigraphEncodes D (tieredKnowledge τ₂)) →
        (∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
          IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π →
          ∀ u v : V, IsFirstCrossTierOnPath C τ₂ π u v → (tieredUndirected C τ₁).arc u v) →
        (∀ u v : V, IsFullyShieldedEdge C u v →
          (tieredUndirected C τ₂).arc u v → (tieredUndirected C τ₁).arc u v) →
        (Set.ncard {p : V × V | IsFullyShieldedEdge C p.1 p.2 ∧
            (tieredUndirected C τ₂).arc p.1 p.2} <
          Set.ncard {p : V × V | IsFullyShieldedEdge C p.1 p.2 ∧
            (tieredUndirected C τ₁).arc p.1 p.2}) →
        IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂)) := by
  intro hclaim
  let e : ULift.{u} (Fin 5) ≃ Fin 5 := Equiv.ulift
  have hj := errata5a_joint_witness
  have hce := corollary_4_case_iv_counterexample
  have hC_eq : mixedComap e errataCpdag5a = (digraphComap e errataDag5a).essentialGraph := by
    rw [essentialGraph_eq_ofSimpleGraph_of_no_immorality
      (isAcyclic_digraphComap e isAcyclic_errataDag5a)]
    · rw [toSimpleGraphInclusive_digraphComap, ← mixedComap_ofSimpleGraph,
        errataCpdag5a_eq_ofSimpleGraph]
    · exact fun a b c h ↦
        errataDag5a_no_immorality _ _ _ ((isImmorality_digraphComap_iff e errataDag5a a b c).mp h)
  have hCP : (mixedComap e errataCpdag5a).IsCPDAG :=
    MixedGraph.isCPDAG_iff.mpr
      ⟨digraphComap e errataDag5a, isAcyclic_digraphComap e isAcyclic_errataDag5a, hC_eq⟩
  have hmore : IsMoreInformative (mixedComap e errataCpdag5a)
      (tieredKnowledge (tau5a_1 ∘ e)) (tieredKnowledge (tau5a_2 ∘ e)) := by
    refine hclaim (V := ULift.{u} (Fin 5)) (C := mixedComap e errataCpdag5a)
      hCP (connected_comap e hj.2.1) hCP.isChordal_digon
      (τ₁ := tau5a_1 ∘ e) (τ₂ := tau5a_2 ∘ e) (T₁ := 3) (T₂ := 3)
      (fun h ↦ hce.2.2.2.1 (funext fun x ↦ by simpa using congrFun h (e.symm x)))
      (isNormalizedTiered_comp e hce.2.2.2.2.1)
      (isNormalizedTiered_comp e hce.2.2.2.2.2.1)
      (isCompatibleTiered_iff.mpr fun a b h ↦
        (isCompatibleTiered_iff.mp hce.2.2.2.2.2.2.1) (e a) (e b) h)
      ⟨digraphComap e errataDag5a,
        (represents_mixedComap_iff e errataCpdag5a _).mpr (by
          convert hj.2.2.2.1 using 1; ext a b; simp [digraphComap_adj]),
        (digraphEncodes_comp_iff e _ tau5a_1).mpr (by
          convert hj.2.2.2.2.1 using 1; ext a b; simp [digraphComap_adj]),
        (digraphEncodes_comp_iff e _ tau5a_2).mpr (by
          convert hj.2.2.2.2.2 using 1; ext a b; simp [digraphComap_adj])⟩
      (fun π hU hE a b hf ↦ ?_) (fun a b hfs harc ↦ ?_) ?_
    · rw [mixedComap_digon, ← mixedComap_ofSimpleGraph] at hU hE
      have hU' := (isUnshieldedPath_mixedComap_iff e _).mp hU
      have hE' := (isEarliestPath_mixedComap_iff e _ tau5a_2).mp hE
      rw [isFirstCrossTierOnPath_mixedComap_iff] at hf
      rw [tieredUndirected_mixedComap, mixedComap_arc]
      exact tieredUndirected_of_firstCrossTierOnPath_steps
        (fun i hi ↦ (hce.2.2.2.2.2.2.2.2.2.1 (π.map e) hU' hE' i hi).1)
        (fun i hi ↦ (hce.2.2.2.2.2.2.2.2.2.1 (π.map e) hU' hE' i hi).2) (e a) (e b) hf
    · rw [isFullyShieldedEdge_mixedComap_iff] at hfs
      rw [tieredUndirected_mixedComap, mixedComap_arc] at harc ⊢
      exact (isCrossTierEdge_iff.mp (hce.2.2.2.2.2.2.2.2.2.2.1 (e a) (e b) hfs
        (isCrossTierEdge_iff.mpr ⟨harc, ((tieredUndirected_arc _ _ _ _).mp harc).2⟩))).1
    · rw [ncard_fullyShielded_mixedComap, ncard_fullyShielded_mixedComap]
      have hs2 : {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
          (tieredUndirected errataCpdag5a tau5a_2).arc p.1 p.2} =
          {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
            IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_2) tau5a_2 p.1 p.2} := by
        ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, isCrossTierEdge_iff, tieredUndirected_arc]
        tauto
      have hs1 : {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
          (tieredUndirected errataCpdag5a tau5a_1).arc p.1 p.2} =
          {p : Fin 5 × Fin 5 | IsFullyShieldedEdge errataCpdag5a p.1 p.2 ∧
            IsCrossTierEdge (tieredUndirected errataCpdag5a tau5a_1) tau5a_1 p.1 p.2} := by
        ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, isCrossTierEdge_iff, tieredUndirected_arc]
        tauto
      rw [hs2, hs1, hce.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1, hce.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2]
      decide
  rw [isMoreInformative_iff, isContainedIn_iff, essentialMPDAG_mixedComap,
    essentialMPDAG_mixedComap] at hmore
  have harc := hmore.2 (e.symm 1) (e.symm 2)
    (by simpa [mixedComap_arc] using hce.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
  simp only [mixedComap_arc, Equiv.apply_symm_apply] at harc
  exact hce.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 harc

/-- **Formal Case-2 refutation of Corollary 4, case `(iii)` (`\label{corollary:informative}`,
`main.tex` lines 418–429)**: under all §2/§4 standing assumptions, conditions `(i)`, `(ii)`, and
`(iii)` do not imply `IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂)`. -/
theorem corollary4_literal_false_iii.{u} :
    ¬ (∀ {V : Type u} [Fintype V] [Nonempty V] {C : MixedGraph V},
      C.IsCPDAG → C.digon.Connected → C.digon.IsChordal →
      ∀ {τ₁ τ₂ : TieredOrdering V} {T₁ T₂ : ℕ},
        τ₁ ≠ τ₂ → IsNormalizedTiered τ₁ T₁ → IsNormalizedTiered τ₂ T₂ →
        IsCompatibleTiered τ₁ τ₂ →
        (∃ D : Digraph V, C.Represents D ∧
          DigraphEncodes D (tieredKnowledge τ₁) ∧
          DigraphEncodes D (tieredKnowledge τ₂)) →
        (∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
          IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π →
          ∀ u v : V, IsFirstCrossTierOnPath C τ₂ π u v → (tieredUndirected C τ₁).arc u v) →
        (∀ u v : V, IsFullyShieldedEdge C u v →
          (tieredUndirected C τ₂).arc u v → (tieredUndirected C τ₁).arc u v) →
        (∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
          IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π ∧
          ∃ u v : V, IsFirstCrossTierOnPath C τ₁ π u v ∧
            ¬ (tieredUndirected C τ₂).arc u v) →
        IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂)) := by
  intro hclaim
  let e : ULift.{u} (Fin 5) ≃ Fin 5 := Equiv.ulift
  have hj := errata5b_joint_witness
  have hce := corollary_4_case_iii_counterexample
  have hC_eq : mixedComap e errataCpdag5b = (digraphComap e errataDag5b).essentialGraph := by
    rw [essentialGraph_eq_ofSimpleGraph_of_no_immorality
      (isAcyclic_digraphComap e isAcyclic_errataDag5b)]
    · rw [toSimpleGraphInclusive_digraphComap, ← mixedComap_ofSimpleGraph,
        errataCpdag5b_eq_ofSimpleGraph]
    · exact fun a b c h ↦
        errataDag5b_no_immorality _ _ _ ((isImmorality_digraphComap_iff e errataDag5b a b c).mp h)
  have hCP : (mixedComap e errataCpdag5b).IsCPDAG :=
    MixedGraph.isCPDAG_iff.mpr
      ⟨digraphComap e errataDag5b, isAcyclic_digraphComap e isAcyclic_errataDag5b, hC_eq⟩
  have hmore : IsMoreInformative (mixedComap e errataCpdag5b)
      (tieredKnowledge (tau5b_1 ∘ e)) (tieredKnowledge (tau5b_2 ∘ e)) := by
    refine hclaim (V := ULift.{u} (Fin 5)) (C := mixedComap e errataCpdag5b)
      hCP (connected_comap e hj.2.1) hCP.isChordal_digon
      (τ₁ := tau5b_1 ∘ e) (τ₂ := tau5b_2 ∘ e) (T₁ := 3) (T₂ := 3)
      (fun h ↦ hce.2.2.2.1 (funext fun x ↦ by simpa using congrFun h (e.symm x)))
      (isNormalizedTiered_comp e hce.2.2.2.2.1)
      (isNormalizedTiered_comp e hce.2.2.2.2.2.1)
      (isCompatibleTiered_iff.mpr fun a b h ↦
        (isCompatibleTiered_iff.mp hce.2.2.2.2.2.2.1) (e a) (e b) h)
      ⟨digraphComap e errataDag5b,
        (represents_mixedComap_iff e errataCpdag5b _).mpr (by
          convert hj.2.2.2.1 using 1; ext a b; simp [digraphComap_adj]),
        (digraphEncodes_comp_iff e _ tau5b_1).mpr (by
          convert hj.2.2.2.2.1 using 1; ext a b; simp [digraphComap_adj]),
        (digraphEncodes_comp_iff e _ tau5b_2).mpr (by
          convert hj.2.2.2.2.2 using 1; ext a b; simp [digraphComap_adj])⟩
      (fun π hU hE a b hf ↦ ?_) (fun a b hfs _ ↦ ?_) ?_
    · rw [mixedComap_digon, ← mixedComap_ofSimpleGraph] at hU hE
      have hU' := (isUnshieldedPath_mixedComap_iff e _).mp hU
      have hE' := (isEarliestPath_mixedComap_iff e _ tau5b_2).mp hE
      rw [isFirstCrossTierOnPath_mixedComap_iff] at hf
      rw [tieredUndirected_mixedComap, mixedComap_arc]
      exact tieredUndirected_of_firstCrossTierOnPath_steps
        (fun i hi ↦ (hce.2.2.2.2.2.2.2.2.2.1 (π.map e) hU' hE' i hi).1)
        (fun i hi ↦ (hce.2.2.2.2.2.2.2.2.2.1 (π.map e) hU' hE' i hi).2) (e a) (e b) hf
    · rw [isFullyShieldedEdge_mixedComap_iff] at hfs
      exact False.elim (errataCpdag5b_no_fullyShielded (e a) (e b) hfs)
    · refine ⟨([4, 0, 2, 3] : List (Fin 5)).map e.symm, ?_, ?_, e.symm 4, e.symm 0, ?_, ?_⟩
      · rw [mixedComap_digon, ← mixedComap_ofSimpleGraph, isUnshieldedPath_mixedComap_iff]
        simpa [List.map_map, Function.comp_def] using hce.2.2.2.2.2.2.2.2.2.2.2.1.1
      · rw [mixedComap_digon, ← mixedComap_ofSimpleGraph, isEarliestPath_mixedComap_iff]
        simpa [List.map_map, Function.comp_def] using hce.2.2.2.2.2.2.2.2.2.2.2.1.2.1
      · rw [isFirstCrossTierOnPath_mixedComap_iff, isFirstCrossTierOnPath_iff]
        refine .inl (isFirstCrossTierForward_iff.mpr ⟨0, by simp, by simp, by simp, ?_,
          fun k hk ↦ by omega⟩)
        simpa only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id',
          tieredUndirected_arc, errataCpdag5b_eq_ofSimpleGraph, MixedGraph.ofSimpleGraph_digon,
          toSimpleGraphInclusive_adj_iff, errataDag5b_adj, tau5b_1_apply] using by decide
      · simp only [tieredUndirected_mixedComap, mixedComap_arc, Equiv.apply_symm_apply]
        exact fun h ↦ hce.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
          (isCrossTierEdge_iff.mpr ⟨h, ((tieredUndirected_arc _ _ _ _).mp h).2⟩)
  rw [isMoreInformative_iff, isContainedIn_iff, essentialMPDAG_mixedComap,
    essentialMPDAG_mixedComap] at hmore
  have harc := hmore.2 (e.symm 1) (e.symm 2)
    (by simpa [mixedComap_arc] using hce.2.2.2.2.2.2.2.2.2.2.2.2.1.1)
  simp only [mixedComap_arc, Equiv.apply_symm_apply] at harc
  exact hce.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 harc

end Case2Refutations

end Papers.arxiv_2306_01638
