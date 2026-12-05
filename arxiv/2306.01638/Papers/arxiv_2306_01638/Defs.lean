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

public import PaperLib.Probability.GraphicalModel.EssentialGraph

/-!
# Definitions for Causal Equivalence with Tiered Background Knowledge

Formalizes the foundational definitions from Bang and Didelez, *Do we become wiser with time? On
causal equivalence with tiered background knowledge* (`arXiv:2306.01638v1`, Section 2):

- Background knowledge `BackgroundKnowledge`, encoding (`DigraphEncodes`, `MixedEncodes`),
  consistency (`ConsistentWith`, `IsConsistentKnowledge`), Algorithm 1 (`applyKnowledge`),
  operational and semantic MPDAGs (`IsMeek1ClosureOf`, `IsMeekClosureOf`, `essentialMPDAG`), and
  informativeness relations (`IsContainedIn`, `KnowledgeEquiv`, `IsMoreInformative`,
  `IsStrictlyMoreInformative`, `IsRedundantKnowledge`).
- Tiered orderings (`TieredOrdering`, `IsNormalizedTiered`), cross-tier edges (`IsCrossTierEdge`),
  tiered knowledge (`tieredKnowledge`, `applyTiered`, `tieredUndirected`), compatibility
  (`IsCompatibleTiered`), and refinement (`IsFinerTiered`).

## Main declarations

- `BackgroundKnowledge`, `BackgroundKnowledge.SubKnowledge`, `DigraphEncodes`, `MixedEncodes`,
  `ConsistentWith`, `IsConsistentKnowledge`, `applyKnowledge`, `IsMeek1ClosureOf`,
  `IsMeekClosureOf`, `essentialMPDAG`
- `IsContainedIn`, `KnowledgeEquiv`, `IsMoreInformative`, `IsStrictlyMoreInformative`,
  `IsRedundantKnowledge`
- `TieredOrdering`, `IsNormalizedTiered`, `IsCrossTierEdge`, `tieredKnowledge`, `applyTiered`,
  `tieredUndirected`, `IsFinerTiered`, `IsCompatibleTiered`

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 2.1, Definition 1, Definition 2, Assumptions 1–2
- Section 2.2 (Definitions 3–4) and Section 4 (`IsFinerTiered`, `IsCompatibleTiered`)

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Function Relation

namespace Papers.arxiv_2306_01638

section BackgroundKnowledge
variable {V : Type*}

/-- Background knowledge `K = (R, F)` specifying required directed edges `K.req` and forbidden
directed edges `K.forb` on vertex set `V`. -/
@[ext]
structure BackgroundKnowledge (V : Type*) where
  /-- Required directed edges `R`. -/
  req : V → V → Prop
  /-- Forbidden directed edges `F`. -/
  forb : V → V → Prop

/-- Subset inclusion on background knowledge: `K₁.SubKnowledge K₂` iff `R₁ ⊆ R₂` and `F₁ ⊆ F₂`. -/
def BackgroundKnowledge.SubKnowledge (K₁ K₂ : BackgroundKnowledge V) : Prop :=
  (∀ u v : V, K₁.req u v → K₂.req u v) ∧ (∀ u v : V, K₁.forb u v → K₂.forb u v)

/-- Definitional unfolding of `BackgroundKnowledge.SubKnowledge`. -/
lemma BackgroundKnowledge.subKnowledge_def (K₁ K₂ : BackgroundKnowledge V) :
    K₁.SubKnowledge K₂ =
      ((∀ u v : V, K₁.req u v → K₂.req u v) ∧ (∀ u v : V, K₁.forb u v → K₂.forb u v)) := by
  with_unfolding_all rfl

/-- Characterization of `BackgroundKnowledge.SubKnowledge`. -/
@[simp, grind =] theorem BackgroundKnowledge.subKnowledge_iff {K₁ K₂ : BackgroundKnowledge V} :
    K₁.SubKnowledge K₂ ↔
      (∀ u v : V, K₁.req u v → K₂.req u v) ∧ (∀ u v : V, K₁.forb u v → K₂.forb u v) := by
  rw [BackgroundKnowledge.subKnowledge_def]

/-- Definition 1 (for digraphs): a digraph `D` encodes background knowledge `K = (R, F)` iff every
edge in `R` and no edge in `F` is present in `D`. -/
def DigraphEncodes (D : Digraph V) (K : BackgroundKnowledge V) : Prop :=
  (∀ u v : V, K.req u v → D.Adj u v) ∧ (∀ u v : V, K.forb u v → ¬ D.Adj u v)

/-- Definitional unfolding of `DigraphEncodes`. -/
lemma digraphEncodes_def (D : Digraph V) (K : BackgroundKnowledge V) :
    DigraphEncodes D K =
      ((∀ u v : V, K.req u v → D.Adj u v) ∧ (∀ u v : V, K.forb u v → ¬ D.Adj u v)) := by
  with_unfolding_all rfl

/-- Characterization of `DigraphEncodes`. -/
@[simp, grind =] theorem digraphEncodes_iff {D : Digraph V} {K : BackgroundKnowledge V} :
    DigraphEncodes D K ↔
      (∀ u v : V, K.req u v → D.Adj u v) ∧ (∀ u v : V, K.forb u v → ¬ D.Adj u v) := by
  rw [digraphEncodes_def]

/-- Definition 1 (for mixed graphs): a mixed graph `G` encodes `K = (R, F)` iff every required arc
lies in `G.arc` and every forbidden arc is absent from `G.toDigraph`. -/
def MixedEncodes (G : MixedGraph V) (K : BackgroundKnowledge V) : Prop :=
  (∀ u v : V, K.req u v → G.arc u v) ∧ (∀ u v : V, K.forb u v → ¬ G.toDigraph.Adj u v)

/-- Definitional unfolding of `MixedEncodes`. -/
lemma mixedEncodes_def (G : MixedGraph V) (K : BackgroundKnowledge V) :
    MixedEncodes G K =
      ((∀ u v : V, K.req u v → G.arc u v) ∧ (∀ u v : V, K.forb u v → ¬ G.toDigraph.Adj u v)) := by
  with_unfolding_all rfl

/-- Characterization of `MixedEncodes`. -/
@[simp, grind =] theorem mixedEncodes_iff {G : MixedGraph V} {K : BackgroundKnowledge V} :
    MixedEncodes G K ↔
      (∀ u v : V, K.req u v → G.arc u v) ∧ (∀ u v : V, K.forb u v → ¬ G.toDigraph.Adj u v) := by
  rw [mixedEncodes_def]

/-- Consistency of a mixed graph `G` with background knowledge `K`: there exists a consistent DAG
extension `D` of `G` encoding `K`. -/
def ConsistentWith (G : MixedGraph V) (K : BackgroundKnowledge V) : Prop :=
  ∃ D : Digraph V, G.Represents D ∧ DigraphEncodes D K

/-- Definitional unfolding of `ConsistentWith`. -/
lemma consistentWith_def (G : MixedGraph V) (K : BackgroundKnowledge V) :
    ConsistentWith G K = (∃ D : Digraph V, G.Represents D ∧ DigraphEncodes D K) := by
  with_unfolding_all rfl

/-- Characterization of `ConsistentWith`. -/
@[simp, grind =] theorem consistentWith_iff {G : MixedGraph V} {K : BackgroundKnowledge V} :
    ConsistentWith G K ↔ ∃ D : Digraph V, G.Represents D ∧ DigraphEncodes D K := by
  rw [consistentWith_def]

/-- Definition 2 (Meek 1995): a CPDAG `C` and background knowledge `K` are consistent iff `C` is a
CPDAG and `ConsistentWith C K` holds. -/
def IsConsistentKnowledge (C : MixedGraph V) (K : BackgroundKnowledge V) : Prop :=
  C.IsCPDAG ∧ ConsistentWith C K

/-- Definitional unfolding of `IsConsistentKnowledge`. -/
lemma isConsistentKnowledge_def (C : MixedGraph V) (K : BackgroundKnowledge V) :
    IsConsistentKnowledge C K = (C.IsCPDAG ∧ ConsistentWith C K) := by
  with_unfolding_all rfl

/-- Characterization of `IsConsistentKnowledge`. -/
@[simp, grind =] theorem isConsistentKnowledge_iff {C : MixedGraph V} {K : BackgroundKnowledge V} :
    IsConsistentKnowledge C K ↔ C.IsCPDAG ∧ ConsistentWith C K := by
  rw [isConsistentKnowledge_def]

/-- Algorithm 1: orient every undirected edge `{u, v}` of `G` forced into `u → v`
by `K` (either `u → v ∈ R` or `v → u ∈ F`, unambiguously) while preserving existing arcs. -/
def applyKnowledge (G : MixedGraph V) (K : BackgroundKnowledge V) : MixedGraph V where
  digon :=
    ⟨fun u v ↦ G.digon.Adj u v ∧
        ¬ ((K.req u v ∨ K.forb v u) ∧ ¬ (K.req v u ∨ K.forb u v)) ∧
        ¬ ((K.req v u ∨ K.forb u v) ∧ ¬ (K.req u v ∨ K.forb v u)),
      ⟨fun _ _ ⟨hd, h1, h2⟩ ↦ ⟨hd.symm, h2, h1⟩⟩,
      ⟨fun a ⟨hd, _⟩ ↦ G.digon.loopless.irrefl a hd⟩⟩
  arc u v := G.arc u v ∨ (G.digon.Adj u v ∧ (K.req u v ∨ K.forb v u) ∧ ¬ (K.req v u ∨ K.forb u v))
  arc_asymm := by
    rintro u v (huv | ⟨hd, _, h2⟩) (hvu | ⟨hd', h3, _⟩)
    · exact G.arc_asymm huv hvu
    · exact G.disjoint_digon_arc_symm hd' huv
    · exact G.disjoint_digon_arc_symm hd hvu
    · exact h2 h3
  disjoint_digon_arc := by
    rintro u v ⟨hd, hnf, _⟩ (ha | ⟨_, hf⟩)
    · exact G.disjoint_digon_arc hd ha
    · exact hnf hf

/-- Definitional unfolding of `applyKnowledge`. -/
lemma applyKnowledge_def (G : MixedGraph V) (K : BackgroundKnowledge V) :
    applyKnowledge G K =
      ⟨⟨fun u v ↦ G.digon.Adj u v ∧
          ¬ ((K.req u v ∨ K.forb v u) ∧ ¬ (K.req v u ∨ K.forb u v)) ∧
          ¬ ((K.req v u ∨ K.forb u v) ∧ ¬ (K.req u v ∨ K.forb v u)),
        ⟨fun _ _ ⟨hd, h1, h2⟩ ↦ ⟨hd.symm, h2, h1⟩⟩,
        ⟨fun a ⟨hd, _⟩ ↦ G.digon.loopless.irrefl a hd⟩⟩,
        fun u v ↦ G.arc u v ∨
          (G.digon.Adj u v ∧ (K.req u v ∨ K.forb v u) ∧ ¬ (K.req v u ∨ K.forb u v)),
        by
          rintro u v (huv | ⟨hd, _, h2⟩) (hvu | ⟨hd', h3, _⟩)
          · exact G.arc_asymm huv hvu
          · exact G.disjoint_digon_arc_symm hd' huv
          · exact G.disjoint_digon_arc_symm hd hvu
          · exact h2 h3,
        by
          rintro u v ⟨hd, hnf, _⟩ (ha | ⟨_, hf⟩)
          · exact G.disjoint_digon_arc hd ha
          · exact hnf hf⟩ := by
  with_unfolding_all rfl

/-- Oriented arcs in `applyKnowledge G K`. -/
@[simp, grind =] theorem applyKnowledge_arc (G : MixedGraph V) (K : BackgroundKnowledge V)
    (u v : V) :
    (applyKnowledge G K).arc u v ↔
      G.arc u v ∨ (G.digon.Adj u v ∧ (K.req u v ∨ K.forb v u) ∧ ¬ (K.req v u ∨ K.forb u v)) := by
  with_unfolding_all exact Iff.rfl

/-- Digon adjacency in `applyKnowledge G K`. -/
@[simp, grind =] theorem applyKnowledge_digon_adj (G : MixedGraph V) (K : BackgroundKnowledge V)
    (u v : V) :
    (applyKnowledge G K).digon.Adj u v ↔
      G.digon.Adj u v ∧ ¬ (applyKnowledge G K).arc u v ∧ ¬ (applyKnowledge G K).arc v u := by
  rw [applyKnowledge_arc, applyKnowledge_arc]
  with_unfolding_all
    constructor
    · rintro ⟨hd, h1, h2⟩
      refine ⟨hd, ?_, ?_⟩
      · rintro (ha | ⟨_, hf⟩)
        exacts [G.disjoint_digon_arc hd ha, h1 hf]
      · rintro (ha | ⟨_, hf⟩)
        exacts [G.disjoint_digon_arc_symm hd ha, h2 hf]
    · rintro ⟨hd, ha1, ha2⟩
      refine ⟨hd, fun hf ↦ ha1 (.inr ⟨hd, hf⟩), fun hf ↦ ha2 (.inr ⟨hd.symm, hf⟩)⟩

/-- `applyKnowledge G K` preserves `G.underlyingGraph`. -/
@[simp] theorem applyKnowledge_underlyingGraph (G : MixedGraph V) (K : BackgroundKnowledge V) :
    (applyKnowledge G K).underlyingGraph = G.underlyingGraph := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, applyKnowledge_digon_adj, applyKnowledge_arc]
  constructor
  · rintro (⟨hd, _⟩ | (ha | ⟨hd, _⟩) | (ha | ⟨hd, _⟩))
    exacts [.inl hd, .inr (.inl ha), .inl hd, .inr (.inr ha), .inl hd.symm]
  · rintro (hd | ha | ha)
    · by_cases h1 : (K.req u v ∨ K.forb v u) ∧ ¬ (K.req v u ∨ K.forb u v)
      · exact .inr (.inl (.inr ⟨hd, h1⟩))
      · by_cases h2 : (K.req v u ∨ K.forb u v) ∧ ¬ (K.req u v ∨ K.forb v u)
        · exact .inr (.inr (.inr ⟨hd.symm, h2⟩))
        · exact .inl ⟨hd,
            fun h ↦ h.elim (G.disjoint_digon_arc hd) (fun ⟨_, hf⟩ ↦ h1 hf),
            fun h ↦ h.elim (G.disjoint_digon_arc_symm hd) (fun ⟨_, hf⟩ ↦ h2 hf)⟩
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inr (.inl ha))

/-- A mixed graph `G'` is obtained from `G` by closing under Meek's Rule 1. -/
def IsMeek1ClosureOf (G G' : MixedGraph V) : Prop := G.Meek1Reach G' ∧ G'.IsMeek1Closed

/-- Definitional unfolding of `IsMeek1ClosureOf`. -/
lemma isMeek1ClosureOf_def (G G' : MixedGraph V) :
    IsMeek1ClosureOf G G' = (G.Meek1Reach G' ∧ G'.IsMeek1Closed) := by
  with_unfolding_all rfl

/-- Characterization of `IsMeek1ClosureOf`. -/
@[simp, grind =] theorem isMeek1ClosureOf_iff {G G' : MixedGraph V} :
    IsMeek1ClosureOf G G' ↔ G.Meek1Reach G' ∧ G'.IsMeek1Closed := by
  rw [isMeek1ClosureOf_def]

/-- A mixed graph `G'` is an operational MPDAG closure of `G` under Meek's Rules 1–4. -/
def IsMeekClosureOf (G G' : MixedGraph V) : Prop := G.MeekReach G' ∧ G'.IsMeekClosed

/-- Definitional unfolding of `IsMeekClosureOf`. -/
lemma isMeekClosureOf_def (G G' : MixedGraph V) :
    IsMeekClosureOf G G' = (G.MeekReach G' ∧ G'.IsMeekClosed) := by
  with_unfolding_all rfl

/-- Characterization of `IsMeekClosureOf`. -/
@[simp, grind =] theorem isMeekClosureOf_iff {G G' : MixedGraph V} :
    IsMeekClosureOf G G' ↔ G.MeekReach G' ∧ G'.IsMeekClosed := by
  rw [isMeekClosureOf_def]

/-- The semantic MPDAG representing the restricted equivalence class `[G, K]`: it shares `G`'s
skeleton and directs `u → v` iff `ConsistentWith G K` and every `D ∈ [G, K]` has `D.Adj u v`. -/
def essentialMPDAG (G : MixedGraph V) (K : BackgroundKnowledge V) : MixedGraph V where
  digon :=
    ⟨fun u v ↦ G.underlyingGraph.Adj u v ∧
        ¬ (ConsistentWith G K ∧ ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj u v) ∧
        ¬ (ConsistentWith G K ∧ ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj v u),
      ⟨fun _ _ ⟨hadj, h1, h2⟩ ↦ ⟨hadj.symm, h2, h1⟩⟩,
      ⟨fun a ⟨hadj, _⟩ ↦ G.underlyingGraph.loopless.irrefl a hadj⟩⟩
  arc u v := G.underlyingGraph.Adj u v ∧ ConsistentWith G K ∧
    ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj u v
  arc_asymm := by
    rintro u v ⟨_, ⟨D, hrep, henc⟩, hu⟩ ⟨_, _, hv⟩
    exact hrep.isAcyclic.not_transGen_self u (.head (hu D hrep henc) (.single (hv D hrep henc)))
  disjoint_digon_arc := by
    rintro u v ⟨_, hna, _⟩ ⟨_, hc, hall⟩
    exact hna ⟨hc, hall⟩

/-- Definitional unfolding of `essentialMPDAG`. -/
lemma essentialMPDAG_def (G : MixedGraph V) (K : BackgroundKnowledge V) :
    essentialMPDAG G K =
      ⟨⟨fun u v ↦ G.underlyingGraph.Adj u v ∧
          ¬ (ConsistentWith G K ∧
            ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj u v) ∧
          ¬ (ConsistentWith G K ∧
            ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj v u),
        ⟨fun _ _ ⟨hadj, h1, h2⟩ ↦ ⟨hadj.symm, h2, h1⟩⟩,
        ⟨fun a ⟨hadj, _⟩ ↦ G.underlyingGraph.loopless.irrefl a hadj⟩⟩,
        fun u v ↦ G.underlyingGraph.Adj u v ∧ ConsistentWith G K ∧
          ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj u v,
        by
          rintro u v ⟨_, ⟨D, hrep, henc⟩, hu⟩ ⟨_, _, hv⟩
          exact hrep.isAcyclic.not_transGen_self u
            (.head (hu D hrep henc) (.single (hv D hrep henc))),
        by
          rintro u v ⟨_, hna, _⟩ ⟨_, hc, hall⟩
          exact hna ⟨hc, hall⟩⟩ := by
  with_unfolding_all rfl

/-- Oriented arcs in `essentialMPDAG G K`. -/
@[simp, grind =] theorem essentialMPDAG_arc (G : MixedGraph V) (K : BackgroundKnowledge V)
    (u v : V) :
    (essentialMPDAG G K).arc u v ↔
      G.underlyingGraph.Adj u v ∧ ConsistentWith G K ∧
        ∀ D : Digraph V, G.Represents D → DigraphEncodes D K → D.Adj u v := by
  rw [essentialMPDAG_def]

/-- Digon adjacency in `essentialMPDAG G K`. -/
@[simp, grind =] theorem essentialMPDAG_digon_adj (G : MixedGraph V) (K : BackgroundKnowledge V)
    (u v : V) :
    (essentialMPDAG G K).digon.Adj u v ↔
      G.underlyingGraph.Adj u v ∧
        ¬ (essentialMPDAG G K).arc u v ∧ ¬ (essentialMPDAG G K).arc v u := by
  rw [essentialMPDAG_def]
  simp only [SimpleGraph.adj_comm]
  tauto

/-- `essentialMPDAG G K` preserves `G.underlyingGraph`. -/
@[simp] theorem essentialMPDAG_underlyingGraph (G : MixedGraph V) (K : BackgroundKnowledge V) :
    (essentialMPDAG G K).underlyingGraph = G.underlyingGraph := by
  ext u v
  simp only [MixedGraph.underlyingGraph_adj, essentialMPDAG_digon_adj, essentialMPDAG_arc]
  tauto

/-- PDAG containment (Section 2.1): `G₁` is contained in `G₂` iff they have the same skeleton and
every directed arc of `G₂` is also directed in `G₁`. -/
def IsContainedIn (G₁ G₂ : MixedGraph V) : Prop :=
  G₁.underlyingGraph = G₂.underlyingGraph ∧ ∀ u v : V, G₂.arc u v → G₁.arc u v

/-- Definitional unfolding of `IsContainedIn`. -/
lemma isContainedIn_def (G₁ G₂ : MixedGraph V) :
    IsContainedIn G₁ G₂ =
      (G₁.underlyingGraph = G₂.underlyingGraph ∧ ∀ u v : V, G₂.arc u v → G₁.arc u v) := by
  with_unfolding_all rfl

/-- Characterization of `IsContainedIn`. -/
@[simp, grind =] theorem isContainedIn_iff {G₁ G₂ : MixedGraph V} :
    IsContainedIn G₁ G₂ ↔
      G₁.underlyingGraph = G₂.underlyingGraph ∧ ∀ u v : V, G₂.arc u v → G₁.arc u v := by
  rw [isContainedIn_def]

/-- Equivalence of background knowledge `K₁` and `K₂` given `C`: their semantic MPDAGs agree. -/
def KnowledgeEquiv (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) : Prop :=
  essentialMPDAG C K₁ = essentialMPDAG C K₂

/-- Definitional unfolding of `KnowledgeEquiv`. -/
lemma knowledgeEquiv_def (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) :
    KnowledgeEquiv C K₁ K₂ = (essentialMPDAG C K₁ = essentialMPDAG C K₂) := by
  with_unfolding_all rfl

/-- Characterization of `KnowledgeEquiv`. -/
@[simp, grind =] theorem knowledgeEquiv_iff {C : MixedGraph V} {K₁ K₂ : BackgroundKnowledge V} :
    KnowledgeEquiv C K₁ K₂ ↔ essentialMPDAG C K₁ = essentialMPDAG C K₂ := by
  rw [knowledgeEquiv_def]

/-- Weak informativeness (Section 2.1): `K₁` is (weakly) more informative than `K₂` given `C` iff
the MPDAG relative to `K₁` is contained in the MPDAG relative to `K₂`. -/
def IsMoreInformative (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) : Prop :=
  IsContainedIn (essentialMPDAG C K₁) (essentialMPDAG C K₂)

/-- Strict informativeness: `K₁` is more informative than `K₂` given `C` and yields a strictly
smaller restricted equivalence class (`essentialMPDAG C K₁ ≠ essentialMPDAG C K₂`). -/
def IsStrictlyMoreInformative (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) : Prop :=
  IsMoreInformative C K₁ K₂ ∧ essentialMPDAG C K₁ ≠ essentialMPDAG C K₂

/-- Redundancy (Section 2.1): `K₂` is redundant relative to `K₁` given `C` iff `K₁ ⊆ K₂` and
`K₁` and `K₂` are equivalent given `C`. -/
def IsRedundantKnowledge (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) : Prop :=
  K₁.SubKnowledge K₂ ∧ KnowledgeEquiv C K₁ K₂

/-- Definitional unfolding of `IsMoreInformative`. -/
lemma isMoreInformative_def (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) :
    IsMoreInformative C K₁ K₂ = IsContainedIn (essentialMPDAG C K₁) (essentialMPDAG C K₂) := by
  with_unfolding_all rfl

/-- Characterization of `IsMoreInformative`. -/
@[simp, grind =] theorem isMoreInformative_iff {C : MixedGraph V} {K₁ K₂ : BackgroundKnowledge V} :
    IsMoreInformative C K₁ K₂ ↔ IsContainedIn (essentialMPDAG C K₁) (essentialMPDAG C K₂) := by
  rw [isMoreInformative_def]

/-- Definitional unfolding of `IsStrictlyMoreInformative`. -/
lemma isStrictlyMoreInformative_def (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) :
    IsStrictlyMoreInformative C K₁ K₂ =
      (IsMoreInformative C K₁ K₂ ∧ essentialMPDAG C K₁ ≠ essentialMPDAG C K₂) := by
  with_unfolding_all rfl

/-- Characterization of `IsStrictlyMoreInformative`. -/
@[simp, grind =] theorem isStrictlyMoreInformative_iff {C : MixedGraph V}
    {K₁ K₂ : BackgroundKnowledge V} :
    IsStrictlyMoreInformative C K₁ K₂ ↔
      IsMoreInformative C K₁ K₂ ∧ essentialMPDAG C K₁ ≠ essentialMPDAG C K₂ := by
  rw [isStrictlyMoreInformative_def]

/-- Definitional unfolding of `IsRedundantKnowledge`. -/
lemma isRedundantKnowledge_def (C : MixedGraph V) (K₁ K₂ : BackgroundKnowledge V) :
    IsRedundantKnowledge C K₁ K₂ = (K₁.SubKnowledge K₂ ∧ KnowledgeEquiv C K₁ K₂) := by
  with_unfolding_all rfl

/-- Characterization of `IsRedundantKnowledge`. -/
@[simp, grind =] theorem isRedundantKnowledge_iff {C : MixedGraph V}
    {K₁ K₂ : BackgroundKnowledge V} :
    IsRedundantKnowledge C K₁ K₂ ↔ K₁.SubKnowledge K₂ ∧ KnowledgeEquiv C K₁ K₂ := by
  rw [isRedundantKnowledge_def]

end BackgroundKnowledge

section TieredOrderings
variable {V : Type*}

/-- Definition 3 (Partial tiered ordering): an assignment `τ : V → ℕ` assigning each node a unique
tier index. -/
abbrev TieredOrdering (V : Type*) : Type _ := V → ℕ

/-- Surjective `{1, ..., T}`-boundedness condition of Definition 3 with `T ≤ |V|`. -/
def IsNormalizedTiered [Fintype V] (τ : TieredOrdering V) (T : ℕ) : Prop :=
  T ≤ Fintype.card V ∧ (∀ v : V, 1 ≤ τ v ∧ τ v ≤ T) ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ T → ∃ v : V, τ v = t

/-- Definitional unfolding of `IsNormalizedTiered`. -/
lemma isNormalizedTiered_def [Fintype V] (τ : TieredOrdering V) (T : ℕ) :
    IsNormalizedTiered τ T = (T ≤ Fintype.card V ∧ (∀ v : V, 1 ≤ τ v ∧ τ v ≤ T) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ T → ∃ v : V, τ v = t) := by
  with_unfolding_all rfl

/-- Characterization of `IsNormalizedTiered`. -/
@[simp, grind =] theorem isNormalizedTiered_iff [Fintype V] {τ : TieredOrdering V} {T : ℕ} :
    IsNormalizedTiered τ T ↔ T ≤ Fintype.card V ∧ (∀ v : V, 1 ≤ τ v ∧ τ v ≤ T) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ T → ∃ v : V, τ v = t := by
  rw [isNormalizedTiered_def]

/-- Background knowledge induced by a tiered ordering `τ`: `R = ∅` and
`F = { (B, A) | τ A < τ B }`. -/
def tieredKnowledge (τ : TieredOrdering V) : BackgroundKnowledge V where
  req _ _ := False
  forb u v := τ v < τ u

/-- Definitional unfolding of `tieredKnowledge`. -/
lemma tieredKnowledge_def (τ : TieredOrdering V) :
    tieredKnowledge τ = ⟨fun _ _ ↦ False, fun u v ↦ τ v < τ u⟩ := by
  with_unfolding_all rfl

/-- Required edges of `tieredKnowledge τ` are empty. -/
@[simp, grind =] theorem tieredKnowledge_req (τ : TieredOrdering V) (u v : V) :
    (tieredKnowledge τ).req u v ↔ False := by
  rw [tieredKnowledge_def]

/-- Forbidden edges of `tieredKnowledge τ`. -/
@[simp, grind =] theorem tieredKnowledge_forb (τ : TieredOrdering V) (u v : V) :
    (tieredKnowledge τ).forb u v ↔ τ v < τ u := by
  rw [tieredKnowledge_def]

/-- A digraph `D` encodes `tieredKnowledge τ` iff `D.Adj u v → τ u ≤ τ v` for all `u, v`. -/
theorem digraphEncodes_tieredKnowledge_iff (D : Digraph V) (τ : TieredOrdering V) :
    DigraphEncodes D (tieredKnowledge τ) ↔ ∀ ⦃u v : V⦄, D.Adj u v → τ u ≤ τ v := by
  simp only [digraphEncodes_iff, tieredKnowledge_req, IsEmpty.forall_iff, implies_true,
    tieredKnowledge_forb, true_and]
  exact ⟨fun h u v huv ↦ not_lt.mp fun hlt ↦ h u v hlt huv,
    fun h u v hlt huv ↦ absurd (h huv) (not_le_of_gt hlt)⟩

/-- Definition 4: `u → v` is a cross-tier edge in `G` relative to `τ` iff `G.arc u v` and
`τ u < τ v`. -/
def IsCrossTierEdge (G : MixedGraph V) (τ : TieredOrdering V) (u v : V) : Prop :=
  G.arc u v ∧ τ u < τ v

/-- Definitional unfolding of `IsCrossTierEdge`. -/
lemma isCrossTierEdge_def (G : MixedGraph V) (τ : TieredOrdering V) (u v : V) :
    IsCrossTierEdge G τ u v = (G.arc u v ∧ τ u < τ v) := by
  with_unfolding_all rfl

/-- Characterization of `IsCrossTierEdge`. -/
@[simp, grind =] theorem isCrossTierEdge_iff {G : MixedGraph V} {τ : TieredOrdering V}
    {u v : V} : IsCrossTierEdge G τ u v ↔ G.arc u v ∧ τ u < τ v := by
  rw [isCrossTierEdge_def]

/-- Algorithm 1 specialized to a tiered ordering `τ` (`C^τ = applyKnowledge C (tieredKnowledge τ)`).
-/
def applyTiered (G : MixedGraph V) (τ : TieredOrdering V) : MixedGraph V :=
  applyKnowledge G (tieredKnowledge τ)

/-- Definitional unfolding of `applyTiered`. -/
lemma applyTiered_def (G : MixedGraph V) (τ : TieredOrdering V) :
    applyTiered G τ = applyKnowledge G (tieredKnowledge τ) := by
  with_unfolding_all rfl

/-- Oriented arcs in `applyTiered G τ`. -/
@[simp, grind =] theorem applyTiered_arc (G : MixedGraph V) (τ : TieredOrdering V) (u v : V) :
    (applyTiered G τ).arc u v ↔ G.arc u v ∨ (G.digon.Adj u v ∧ τ u < τ v) := by
  rw [applyTiered_def, applyKnowledge_arc]
  simp only [tieredKnowledge_req, tieredKnowledge_forb, false_or, not_lt]
  exact or_congr_right ⟨fun ⟨hd, hlt, _⟩ ↦ ⟨hd, hlt⟩, fun ⟨hd, hlt⟩ ↦ ⟨hd, hlt, hlt.le⟩⟩

/-- Digon adjacency in `applyTiered G τ`. -/
@[simp, grind =] theorem applyTiered_digon_adj (G : MixedGraph V) (τ : TieredOrdering V)
    (u v : V) : (applyTiered G τ).digon.Adj u v ↔ G.digon.Adj u v ∧ τ u = τ v := by
  rw [applyTiered_def, applyKnowledge_digon_adj, ← applyTiered_def,
    applyTiered_arc, applyTiered_arc]
  constructor
  · rintro ⟨hd, hna1, hna2⟩
    exact ⟨hd, le_antisymm (not_lt.mp fun hlt ↦ hna2 (.inr ⟨hd.symm, hlt⟩))
      (not_lt.mp fun hlt ↦ hna1 (.inr ⟨hd, hlt⟩))⟩
  · rintro ⟨hd, heq⟩
    refine ⟨hd, ?_, ?_⟩
    · rintro (ha | ⟨_, hlt⟩)
      exacts [G.disjoint_digon_arc hd ha, (ne_of_lt hlt) heq]
    · rintro (ha | ⟨_, hlt⟩)
      exacts [G.disjoint_digon_arc_symm hd ha, (ne_of_gt hlt) heq]

/-- `applyTiered G τ` preserves `G.underlyingGraph`. -/
@[simp] theorem applyTiered_underlyingGraph (G : MixedGraph V) (τ : TieredOrdering V) :
    (applyTiered G τ).underlyingGraph = G.underlyingGraph := by
  rw [applyTiered_def, applyKnowledge_underlyingGraph]

/-- `C_u^τ`: the graph obtained by omitting directed edges of `C` and orienting `C.digon`
according to `τ`. -/
def tieredUndirected (C : MixedGraph V) (τ : TieredOrdering V) : MixedGraph V :=
  applyTiered (MixedGraph.ofSimpleGraph C.digon) τ

/-- Definitional unfolding of `tieredUndirected`. -/
lemma tieredUndirected_def (C : MixedGraph V) (τ : TieredOrdering V) :
    tieredUndirected C τ = applyTiered (MixedGraph.ofSimpleGraph C.digon) τ := by
  with_unfolding_all rfl

/-- Oriented arcs in `tieredUndirected C τ`. -/
@[simp, grind =] theorem tieredUndirected_arc (C : MixedGraph V) (τ : TieredOrdering V)
    (u v : V) : (tieredUndirected C τ).arc u v ↔ C.digon.Adj u v ∧ τ u < τ v := by
  simp [tieredUndirected_def]

/-- Digon adjacency in `tieredUndirected C τ`. -/
@[simp, grind =] theorem tieredUndirected_digon_adj (C : MixedGraph V) (τ : TieredOrdering V)
    (u v : V) : (tieredUndirected C τ).digon.Adj u v ↔ C.digon.Adj u v ∧ τ u = τ v := by
  simp [tieredUndirected_def]

/-- `tieredUndirected C τ` has underlying graph `C.digon`. -/
@[simp] theorem tieredUndirected_underlyingGraph (C : MixedGraph V) (τ : TieredOrdering V) :
    (tieredUndirected C τ).underlyingGraph = C.digon := by
  simp [tieredUndirected_def]

/-- Finer / coarser relation (Section 4): `τ₂` is finer than `τ₁` iff
`∀ u v, τ₁ u < τ₁ v → τ₂ u < τ₂ v`. -/
def IsFinerTiered (τ₂ τ₁ : TieredOrdering V) : Prop :=
  ∀ u v : V, τ₁ u < τ₁ v → τ₂ u < τ₂ v

/-- Compatibility of tiered orderings (Section 4, Assumption 1): `τ₁` and `τ₂` never strictly
order a pair of nodes in opposite directions. -/
def IsCompatibleTiered (τ₁ τ₂ : TieredOrdering V) : Prop :=
  ∀ u v : V, τ₁ u < τ₁ v → τ₂ u ≤ τ₂ v

/-- Definitional unfolding of `IsFinerTiered`. -/
lemma isFinerTiered_def (τ₂ τ₁ : TieredOrdering V) :
    IsFinerTiered τ₂ τ₁ = ∀ u v : V, τ₁ u < τ₁ v → τ₂ u < τ₂ v := by
  with_unfolding_all rfl

/-- Characterization of `IsFinerTiered`. -/
@[simp, grind =] theorem isFinerTiered_iff {τ₂ τ₁ : TieredOrdering V} :
    IsFinerTiered τ₂ τ₁ ↔ ∀ u v : V, τ₁ u < τ₁ v → τ₂ u < τ₂ v := by
  rw [isFinerTiered_def]

/-- Definitional unfolding of `IsCompatibleTiered`. -/
lemma isCompatibleTiered_def (τ₁ τ₂ : TieredOrdering V) :
    IsCompatibleTiered τ₁ τ₂ = ∀ u v : V, τ₁ u < τ₁ v → τ₂ u ≤ τ₂ v := by
  with_unfolding_all rfl

/-- Characterization of `IsCompatibleTiered`. -/
@[simp, grind =] theorem isCompatibleTiered_iff {τ₁ τ₂ : TieredOrdering V} :
    IsCompatibleTiered τ₁ τ₂ ↔ ∀ u v : V, τ₁ u < τ₁ v → τ₂ u ≤ τ₂ v := by
  rw [isCompatibleTiered_def]

end TieredOrderings

end Papers.arxiv_2306_01638
