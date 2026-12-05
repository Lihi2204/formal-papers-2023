module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kajal Das, "On Ahn-Hendrey-Kim-Oum question
   for twin-width of graphs with 6 vertices", arXiv:2309.05297,
   https://arxiv.org/abs/2309.05297. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Pseudoforest
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Caterpillar
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.EquivFin

/-!
# Twin-Width Preliminaries, Worked Examples, and Structural Ingredients

Formalizes Sections 1–3 of Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs
with 6 vertices* (`arXiv:2309.05297`), under standard Lean axioms:

* **Ahn-Hendrey-Kim-Oum question and small-order prior bound**: `ahkoQuestionAt`, exact arithmetic
  equivalence `(n : ℝ) / 2 ≤ (G.trigraphTww : ℝ) ↔ n ≤ 2 * G.trigraphTww` (`ahkoQuestionAt_iff`),
  `das_le_five_vertices`, and `not_ahkoQuestionAt_of_le_five`.
* **Worked 7-vertex contraction sequence**: `exampleGraph7`, `exampleGraph7Steps`, and
  `exampleGraph7_twinWidth_le_two`, verified along the exact 6-step contraction sequence of the
  source.
* **Structural ingredients for 6-vertex graphs**:
  - Complete and complete bipartite graphs (`completeGraph_twinWidth_zero`,
    `completeBipartiteGraph_twinWidth_zero`).
  - Universal-vertex invariance (`twinWidth_eq_induce_compl_of_universal`,
    `twinWidth_eq_induce_ne_of_universal`) and the bounded-order consequence
    `universal_twinWidth_le_two_of_card_le_six` for `Fintype.card V ≤ 6`.
  - Graphs with at most one cycle per component (`onecycle_twinWidth_le_two`,
    `onecycle_hasBoundedTwinWidth_two`) and cycle graphs (`cyclicgraph_twinWidth_le_two`,
    `cyclicgraph_hasBoundedTwinWidth_two`).
  - Worked 11-vertex caterpillar example (`exampleCaterpillar11`, `exampleCaterpillar11_isTree`,
    `exampleCaterpillar11_isCaterpillar`, `exampleCaterpillar11_twinWidth_le_one`), tree
    characterization (`caterpillar_twinWidth_le_one_iff`,
    `caterpillar_hasBoundedTwinWidth_one_iff`), and path graphs (`pathgraph_twinWidth_le_one`,
    `pathgraph_hasBoundedTwinWidth_one`).
  - Four- and five-vertex upper bounds (`four_vertices_twinWidth_le_one`,
    `twinWidth_le_one_of_card_le_four`, `five_vertices_twinWidth_le_two`,
    `twinWidth_le_two_of_card_le_five`).
  - Complementation invariance (`complement_twinWidth_eq`, `complement_hasBoundedTwinWidth_iff`,
    `complement_twinWidthInf_eq`).

## Source correspondence

* Section 1 (`arXiv:2309.05297`, lines 118–122): `ahkoQuestionAt`, `das_le_five_vertices`,
  `not_ahkoQuestionAt_of_le_five`.
* Section 2 (`arXiv:2309.05297`, lines 151–272): `exampleGraph7`, `exampleGraph7Steps`,
  `exampleGraph7_hasTwinWidthLe_two`, `exampleGraph7_twinWidth_le_two`.
* Section 3 (`arXiv:2309.05297`, lines 276–401):
  - Theorem 3.1 (line 282): `completeGraph_twinWidth_zero`,
    `completeBipartiteGraph_twinWidth_zero`.
  - Proposition 3.2 (line 286): `twinWidth_eq_induce_compl_of_universal`,
    `twinWidth_eq_induce_ne_of_universal`, `universal_twinWidth_le_two_of_card_le_six`.
  - Theorem 3.3 (line 298) and Corollary 3.4 (line 304):
    `onecycle_twinWidth_le_two`, `onecycle_hasBoundedTwinWidth_two`,
    `cyclicgraph_twinWidth_le_two`, `cyclicgraph_hasBoundedTwinWidth_two`.
  - Caterpillar example (lines 314–340), Theorem 3.5 (line 344), and
    Corollary 3.6 (line 348): `exampleCaterpillar11`, `exampleCaterpillar11_isCaterpillar`,
    `exampleCaterpillar11_twinWidth_le_one`, `caterpillar_twinWidth_le_one_iff`,
    `caterpillar_hasBoundedTwinWidth_one_iff`, `pathgraph_twinWidth_le_one`,
    `pathgraph_hasBoundedTwinWidth_one`.
  - Theorem 3.7 (line 383) and Theorem 3.8 (line 388):
    `four_vertices_twinWidth_le_one`, `twinWidth_le_one_of_card_le_four`,
    `five_vertices_twinWidth_le_two`, `twinWidth_le_two_of_card_le_five`.
  - Theorem 3.9 (line 398): `complement_twinWidth_eq`,
    `complement_hasBoundedTwinWidth_iff`, `complement_twinWidthInf_eq`.

## Remarks

* In the worked 7-vertex contraction sequence of Section 2 (line 234), contracting `b` and `ef`
  yields a red edge between `bef` and `g` because `b` is non-adjacent to `g` while `ef` is
  black-adjacent to `g`; every vertex still has red degree at most `2`, so the 6-step sequence
  remains a valid 2-contraction sequence (`exampleGraph7_twinWidth_le_two`).
* Removing a universal vertex `v` preserves exact twin-width,
  `G.trigraphTww = (G.induce {v}ᶜ).trigraphTww` (`twinWidth_eq_induce_compl_of_universal`).
  Consequently, the `≤ 2` bound of Proposition 3.2 holds whenever `Fintype.card V ≤ 6`
  (`universal_twinWidth_le_two_of_card_le_six`, covering all applications in Section 4), whereas
  larger graphs with a universal vertex such as `K₁ + (K₃ □ K₃)` can have twin-width `4`.
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-! ### Ahn-Hendrey-Kim-Oum Question and Small-Order Bounds -/

/-- Exact arithmetic equivalence avoiding natural-number floor division: for a finite nonempty
simple graph `G`, `(n : ℝ) / 2 ≤ (G.trigraphTww : ℝ)` holds iff `n ≤ 2 * G.trigraphTww`. -/
theorem half_natCast_le_twinWidth_iff {V : Type*} [Finite V] [Nonempty V] {n : ℕ}
    {G : SimpleGraph V} :
    (n : ℝ) / 2 ≤ (G.trigraphTww : ℝ) ↔ n ≤ 2 * G.trigraphTww := by
  rw [div_le_iff₀ (zero_lt_two : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast Iff.rfl

/-- The Ahn-Hendrey-Kim-Oum question at order `n`: whether there exists a finite nonempty `n`-vertex
simple graph `G` with twin-width at least `(n : ℝ) / 2`. -/
def ahkoQuestionAt (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V),
    Fintype.card V = n ∧ ∃ G : SimpleGraph V, (n : ℝ) / 2 ≤ (G.trigraphTww : ℝ)

lemma ahkoQuestionAt_def (n : ℕ) :
    ahkoQuestionAt n =
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V),
        Fintype.card V = n ∧ ∃ G : SimpleGraph V, (n : ℝ) / 2 ≤ (G.trigraphTww : ℝ) :=
  rfl

/-- Equivalent natural-number formulation of `ahkoQuestionAt n` via `n ≤ 2 * G.trigraphTww`. -/
@[simp, grind =]
theorem ahkoQuestionAt_iff {n : ℕ} :
    ahkoQuestionAt n ↔
      ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V),
        Fintype.card V = n ∧ ∃ G : SimpleGraph V, n ≤ 2 * G.trigraphTww := by
  simp only [ahkoQuestionAt_def, half_natCast_le_twinWidth_iff]

/-- No nonempty finite graph has `0` vertices, so `ahkoQuestionAt 0` is false. -/
theorem not_ahkoQuestionAt_zero : ¬ ahkoQuestionAt 0 := by
  rintro ⟨V, _, _, hcard, _⟩
  exact Nat.ne_of_gt Fintype.card_pos hcard

/-- For positive `n`, `ahkoQuestionAt n` is equivalent to the existence of a simple graph on
`Fin n` satisfying `n ≤ 2 * G.trigraphTww`. -/
theorem ahkoQuestionAt_iff_fin {n : ℕ} [NeZero n] :
    ahkoQuestionAt n ↔ ∃ G : SimpleGraph (Fin n), n ≤ 2 * G.trigraphTww := by
  rw [ahkoQuestionAt_iff]
  refine ⟨fun ⟨V, _, _, hcard, G, hle⟩ ↦ ?_,
    fun ⟨G, hle⟩ ↦ ⟨Fin n, inferInstance, inferInstance, Fintype.card_fin n, G, hle⟩⟩
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g G.comap e.symm := ⟨e, fun {_ _} ↦ by simp⟩
  exact ⟨G.comap e.symm, iso.trigraphTww_eq ▸ hle⟩

/-- Universe-polymorphic introduction rule for `ahkoQuestionAt`. -/
theorem ahkoQuestionAt_of_card_eq {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V)
    (hle : (n : ℝ) / 2 ≤ (G.trigraphTww : ℝ)) : ahkoQuestionAt n := by
  have : NeZero n := ⟨by have := Fintype.card_pos (α := V); omega⟩
  rw [ahkoQuestionAt_iff_fin]
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g G.comap e.symm := ⟨e, fun {_ _} ↦ by simp⟩
  exact ⟨G.comap e.symm, iso.trigraphTww_eq ▸ half_natCast_le_twinWidth_iff.mp hle⟩

/-- Every nonempty simple graph on at most `2` vertices has twin-width `0`. -/
theorem twinWidth_eq_zero_of_card_le_two {V : Type*} [Fintype V] [Nonempty V]
    (h : Fintype.card V ≤ 2) (G : SimpleGraph V) : G.trigraphTww = 0 :=
  Nat.le_zero.mp <| SimpleGraph.trigraphTww_le_iff.mpr <|
    Trigraph.hasContractionSeq_of_isRedDegBounded_of_card_le_add_two
      (Trigraph.isRedDegBounded_toTrigraph G 0) (by rw [Nat.card_eq_fintype_card]; omega)

/-- Every nonempty simple graph on at most `5` vertices has twin-width at most `2`. -/
theorem das_le_five_vertices {V : Type*} [Fintype V] [Nonempty V]
    (h : Fintype.card V ≤ 5) (G : SimpleGraph V) : G.trigraphTww ≤ 2 :=
  SimpleGraph.trigraphTww_le_iff.mpr <|
    SimpleGraph.hasTrigraphTwwLe_two_of_card_le_five (by rwa [Nat.card_eq_fintype_card]) G

/-- For every `1 ≤ n ≤ 5`, no `n`-vertex simple graph has twin-width at least `n / 2`. -/
theorem not_ahkoQuestionAt_of_le_five {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5) :
    ¬ ahkoQuestionAt n := by
  rw [ahkoQuestionAt_iff]
  rintro ⟨V, _, _, hcard, G, hle⟩
  rcases (by omega : n ≤ 2 ∨ (3 ≤ n ∧ n ≤ 4) ∨ n = 5) with h2 | ⟨_, h4⟩ | rfl
  · have h0 := twinWidth_eq_zero_of_card_le_two (hcard ▸ h2) G
    omega
  · have h1 : G.trigraphTww ≤ 1 := SimpleGraph.trigraphTww_le_iff.mpr <|
      SimpleGraph.hasTrigraphTwwLe_one_of_card_le_four
        (by rw [Nat.card_eq_fintype_card, hcard]; exact h4) G
    omega
  · have h2 := das_le_five_vertices (by omega) G
    omega

/-! ### Finite Edge-List Graph Helper and Worked 7-Vertex Contraction Example -/

/-- Symmetric irreflexive boolean adjacency predicate on `Fin n` from an undirected edge list. -/
def edgeListAdj {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  u != v && es.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private lemma edgeListAdj_symm {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) :
    edgeListAdj es u v = edgeListAdj es v u := by
  rw [Bool.eq_iff_iff]
  simp only [edgeListAdj, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  rw [ne_comm]
  simp only [or_comm]

/-- Undirected edge list for the worked `7`-vertex example graph on `Fin 7` (`a..g` mapped to
`0..6`). -/
def exampleGraph7Edges : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4),
   (1, 5), (2, 4), (2, 5), (3, 4), (4, 6), (5, 6)]

/-- The worked `7`-vertex simple graph on `Fin 7` (`a..g` mapped to `0..6`). -/
def exampleGraph7 : SimpleGraph (Fin 7) where
  Adj u v := edgeListAdj exampleGraph7Edges u v = true
  symm := ⟨fun _ _ h ↦ by rwa [edgeListAdj_symm]⟩
  loopless := ⟨fun _ h ↦ by simp [edgeListAdj] at h⟩

lemma exampleGraph7_adj_def (u v : Fin 7) :
    exampleGraph7.Adj u v = (edgeListAdj exampleGraph7Edges u v = true) := rfl

/-- Decidable adjacency instance for `exampleGraph7`. -/
instance instDecidableRelExampleGraph7Adj : DecidableRel exampleGraph7.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (edgeListAdj exampleGraph7Edges u v = true))

/-- The `6`-step contraction trace `[(e, f), (a, d), (b, ef), (ad, g), (bef, c), (adg, bcef)]`
encoded in `Fin`-reindexed coordinates for `Trigraph.checkFinSeq`. -/
def exampleGraph7Steps : List (ℕ × ℕ) :=
  [(4, 5), (0, 3), (1, 3), (0, 3), (1, 2), (0, 1)]

/-- Boolean trace verification that `exampleGraph7Steps` is a valid `2`-contraction sequence for
`exampleGraph7`. -/
theorem checkFinSeq_exampleGraph7 :
    Trigraph.checkFinSeq exampleGraph7.toTrigraph 2 exampleGraph7Steps = true := by
  decide

/-- The worked `7`-vertex example graph admits a `2`-contraction sequence. -/
theorem exampleGraph7_hasTwinWidthLe_two : exampleGraph7.HasTrigraphTwwLe 2 :=
  Trigraph.hasContractionSeq_of_checkFinSeq checkFinSeq_exampleGraph7

/-- The worked `7`-vertex example graph has twin-width at most `2`. -/
theorem exampleGraph7_twinWidth_le_two : exampleGraph7.trigraphTww ≤ 2 :=
  SimpleGraph.trigraphTww_le_iff.mpr exampleGraph7_hasTwinWidthLe_two

/-! ### Complete Graphs, Complete Bipartite Graphs, and Universal Vertices -/

/-- Every finite nonempty complete graph has twin-width `0`. -/
theorem completeGraph_twinWidth_zero {V : Type*} [Finite V] [Nonempty V] :
    (SimpleGraph.completeGraph V).trigraphTww = 0 :=
  SimpleGraph.trigraphTww_completeGraph

/-- Every finite nonempty complete bipartite graph has twin-width `0`. -/
theorem completeBipartiteGraph_twinWidth_zero {V W : Type*} [Finite V] [Finite W]
    [Nonempty (V ⊕ W)] :
    (completeBipartiteGraph V W).trigraphTww = 0 :=
  SimpleGraph.trigraphTww_completeBipartiteGraph

/-- Removing a universal vertex `v` (`G.IsUniversal v`) from a finite graph with at least one other
vertex preserves exact twin-width. -/
theorem twinWidth_eq_induce_compl_of_universal {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {v : V} (hv : G.IsUniversal v) [Nonempty ↥({v}ᶜ : Set V)] :
    G.trigraphTww = (G.induce ({v}ᶜ : Set V)).trigraphTww :=
  SimpleGraph.trigraphTww_eq_induce_compl_of_universal hv

/-- Explicit adjacency-binder form of universal-vertex twin-width invariance on
`{x : V | x ≠ v}`. -/
theorem twinWidth_eq_induce_ne_of_universal {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {v : V} (hv : ∀ x, x ≠ v → G.Adj v x) [hne : Nonempty {x : V // x ≠ v}] :
    G.trigraphTww = (G.induce {x : V | x ≠ v}).trigraphTww := by
  obtain ⟨⟨w, hwv⟩⟩ := hne
  have hne' : Nonempty ↥({v}ᶜ : Set V) := ⟨⟨w, hwv⟩⟩
  have hv' : G.IsUniversal v := fun _ hvw ↦ hv _ hvw.symm
  exact SimpleGraph.trigraphTww_eq_induce_compl_of_universal hv'

/-- Every finite nonempty graph on at most `6` vertices admitting a universal vertex has twin-width
at most `2`. -/
theorem universal_twinWidth_le_two_of_card_le_six {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {v : V} (hv : ∀ x, x ≠ v → G.Adj v x) (hcard : Fintype.card V ≤ 6) :
    G.trigraphTww ≤ 2 := by
  classical
  by_cases hsub : Subsingleton V
  · exact SimpleGraph.trigraphTww_le_iff.mpr (.single G.toTrigraph 2)
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨w, hwv⟩ := exists_ne v
    have hne : Nonempty ↥({v}ᶜ : Set V) := ⟨⟨w, hwv⟩⟩
    have hv' : G.IsUniversal v := fun _ hvw ↦ hv _ hvw.symm
    rw [SimpleGraph.trigraphTww_eq_induce_compl_of_universal hv']
    have hcard_compl : Fintype.card ↥({v}ᶜ : Set V) ≤ 5 := by
      have hc : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card {x : V // x ≠ v} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)
      rw [hc, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    exact das_le_five_vertices hcard_compl (G.induce ({v}ᶜ : Set V))

/-! ### Pseudoforests (At Most One Cycle per Component) and Cycle Graphs -/

/-- Every finite nonempty graph in which each connected component has at most one cycle
(`SimpleGraph.IsPseudoforest`) has twin-width at most `2`. -/
theorem onecycle_twinWidth_le_two {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) : G.trigraphTww ≤ 2 :=
  hG.trigraphTww_le_two

/-- Every (finite or infinite) pseudoforest has bounded twin-width `≤ 2`. -/
theorem onecycle_hasBoundedTwinWidth_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsPseudoforest) : G.HasBoundedTwinWidth 2 :=
  hG.hasBoundedTwinWidth_two

/-- Every nonempty finite cycle graph `cycleGraph n` has twin-width at most `2`. -/
theorem cyclicgraph_twinWidth_le_two (n : ℕ) [NeZero n] :
    (SimpleGraph.cycleGraph n).trigraphTww ≤ 2 :=
  SimpleGraph.trigraphTww_cycleGraph_le_two n

/-- Every cycle graph `cycleGraph n` has bounded twin-width `≤ 2`. -/
theorem cyclicgraph_hasBoundedTwinWidth_two (n : ℕ) :
    (SimpleGraph.cycleGraph n).HasBoundedTwinWidth 2 :=
  SimpleGraph.hasBoundedTwinWidth_two_cycleGraph n

/-! ### Caterpillars, Worked 11-Vertex Caterpillar Example, and Path Graphs -/

/-- Undirected edge list for the `11`-vertex caterpillar tree example on `Fin 11` (`a..k` mapped to
`0..10`). -/
def exampleCaterpillar11Edges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (2, 4), (4, 5),
   (4, 6), (4, 7), (4, 8), (4, 9), (4, 10)]

/-- The `11`-vertex caterpillar tree example on `Fin 11` (`a..k` mapped to `0..10`). -/
def exampleCaterpillar11 : SimpleGraph (Fin 11) where
  Adj u v := edgeListAdj exampleCaterpillar11Edges u v = true
  symm := ⟨fun _ _ h ↦ by rwa [edgeListAdj_symm]⟩
  loopless := ⟨fun _ h ↦ by simp [edgeListAdj] at h⟩

lemma exampleCaterpillar11_adj_def (u v : Fin 11) :
    exampleCaterpillar11.Adj u v = (edgeListAdj exampleCaterpillar11Edges u v = true) := rfl

/-- Decidable adjacency instance for `exampleCaterpillar11`. -/
instance instDecidableRelExampleCaterpillar11Adj : DecidableRel exampleCaterpillar11.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (edgeListAdj exampleCaterpillar11Edges u v = true))

/-- The `11`-vertex example graph `exampleCaterpillar11` is a tree. -/
theorem exampleCaterpillar11_isTree : exampleCaterpillar11.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have r : ∀ a b : Fin 11, exampleCaterpillar11.Adj a b → exampleCaterpillar11.Reachable a b :=
      fun _ _ h ↦ h.reachable
    have h2 : ∀ w : Fin 11, exampleCaterpillar11.Reachable 2 w
      | 0 => (r 2 1 (by decide)).trans (r 1 0 (by decide))
      | 1 => r 2 1 (by decide)
      | 2 => .refl 2
      | 3 => r 2 3 (by decide)
      | 4 => r 2 4 (by decide)
      | 5 => (r 2 4 (by decide)).trans (r 4 5 (by decide))
      | 6 => (r 2 4 (by decide)).trans (r 4 6 (by decide))
      | 7 => (r 2 4 (by decide)).trans (r 4 7 (by decide))
      | 8 => (r 2 4 (by decide)).trans (r 4 8 (by decide))
      | 9 => (r 2 4 (by decide)).trans (r 4 9 (by decide))
      | 10 => (r 2 4 (by decide)).trans (r 4 10 (by decide))
    exact (h2 u).symm.trans (h2 v)
  · have hedge : exampleCaterpillar11.edgeFinset.card = 10 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card, hedge]
    rfl

private def leafParent11 : Fin 11 → Fin 11
  | 0 => 1
  | 3 => 2
  | _ => 4

private lemma exampleCaterpillar11_nonleaf_mem {u : Fin 11}
    (hu : (exampleCaterpillar11.neighborSet u).Nontrivial) :
    u = 1 ∨ u = 2 ∨ u = 4 := by
  obtain ⟨a, ha, b, hb, hab⟩ := hu
  have huniq : ∀ w z : Fin 11, w ≠ 1 → w ≠ 2 → w ≠ 4 →
      exampleCaterpillar11.Adj w z → z = leafParent11 w := by
    decide
  by_contra hnot
  push Not at hnot
  exact hab ((huniq u a hnot.1 hnot.2.1 hnot.2.2 ha).trans
    (huniq u b hnot.1 hnot.2.1 hnot.2.2 hb).symm)

/-- The `11`-vertex example graph `exampleCaterpillar11` is a caterpillar tree. -/
theorem exampleCaterpillar11_isCaterpillar : exampleCaterpillar11.IsCaterpillar := by
  refine ⟨exampleCaterpillar11_isTree, exampleCaterpillar11_isTree.isAcyclic, ?_⟩
  have hno3 : ∀ v : Fin 11,
      ¬ (exampleCaterpillar11.Adj v 1 ∧ exampleCaterpillar11.Adj v 2 ∧
        exampleCaterpillar11.Adj v 4) := by
    decide
  intro v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3
  rcases exampleCaterpillar11_nonleaf_mem hn1 with rfl | rfl | rfl <;>
    rcases exampleCaterpillar11_nonleaf_mem hn2 with rfl | rfl | rfl <;>
    rcases exampleCaterpillar11_nonleaf_mem hn3 with rfl | rfl | rfl <;>
    first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact False.elim (hno3 v
          ⟨‹exampleCaterpillar11.Adj v 1›, ‹exampleCaterpillar11.Adj v 2›,
           ‹exampleCaterpillar11.Adj v 4›⟩)

/-- A finite tree `T` has twin-width at most `1` if and only if `T` is a caterpillar. -/
theorem caterpillar_twinWidth_le_one_iff {V : Type*} [Finite V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.trigraphTww ≤ 1 ↔ T.IsCaterpillar :=
  hT.trigraphTww_le_one_iff_isCaterpillar

/-- An arbitrary (finite or infinite) tree `T` has bounded twin-width `≤ 1` if and only if `T` is a
caterpillar. -/
theorem caterpillar_hasBoundedTwinWidth_one_iff {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.HasBoundedTwinWidth 1 ↔ T.IsCaterpillar :=
  hT.hasBoundedTwinWidth_one_iff_isCaterpillar

/-- The `11`-vertex caterpillar tree `exampleCaterpillar11` has twin-width at most `1`. -/
theorem exampleCaterpillar11_twinWidth_le_one : exampleCaterpillar11.trigraphTww ≤ 1 :=
  (caterpillar_twinWidth_le_one_iff exampleCaterpillar11_isTree).mpr
    exampleCaterpillar11_isCaterpillar

/-- Every nonempty finite path graph `pathGraph n` has twin-width at most `1`. -/
theorem pathgraph_twinWidth_le_one (n : ℕ) [NeZero n] :
    (SimpleGraph.pathGraph n).trigraphTww ≤ 1 :=
  SimpleGraph.trigraphTww_pathGraph_le_one n

/-- Every path graph `pathGraph n` has bounded twin-width `≤ 1`. -/
theorem pathgraph_hasBoundedTwinWidth_one (n : ℕ) :
    (SimpleGraph.pathGraph n).HasBoundedTwinWidth 1 :=
  SimpleGraph.hasBoundedTwinWidth_one_pathGraph n

/-! ### Four- and Five-Vertex Upper Bounds -/

/-- Every nonempty simple graph on at most `4` vertices has twin-width at most `1`. -/
theorem twinWidth_le_one_of_card_le_four {V : Type*} [Fintype V] [Nonempty V]
    (h : Fintype.card V ≤ 4) (G : SimpleGraph V) : G.trigraphTww ≤ 1 :=
  SimpleGraph.trigraphTww_le_iff.mpr <|
    SimpleGraph.hasTrigraphTwwLe_one_of_card_le_four (by rwa [Nat.card_eq_fintype_card]) G

/-- Every simple graph on `4` vertices has twin-width at most `1`. -/
theorem four_vertices_twinWidth_le_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 4) : G.trigraphTww ≤ 1 :=
  twinWidth_le_one_of_card_le_four hcard.le G

/-- Every nonempty simple graph on at most `5` vertices has twin-width at most `2`. -/
theorem twinWidth_le_two_of_card_le_five {V : Type*} [Fintype V] [Nonempty V]
    (h : Fintype.card V ≤ 5) (G : SimpleGraph V) : G.trigraphTww ≤ 2 :=
  das_le_five_vertices h G

/-- Every simple graph on `5` vertices has twin-width at most `2`. -/
theorem five_vertices_twinWidth_le_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 5) : G.trigraphTww ≤ 2 :=
  das_le_five_vertices hcard.le G

/-! ### Complementation Invariance -/

/-- Twin-width of a finite nonempty simple graph is invariant under complementation. -/
theorem complement_twinWidth_eq {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Gᶜ.trigraphTww = G.trigraphTww :=
  G.trigraphTww_compl

/-- Bounded twin-width of an arbitrary simple graph is invariant under complementation. -/
theorem complement_hasBoundedTwinWidth_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    Gᶜ.HasBoundedTwinWidth d ↔ G.HasBoundedTwinWidth d :=
  SimpleGraph.hasBoundedTwinWidth_compl_iff

/-- Extended twin-width `twinWidthInf` of an arbitrary simple graph is invariant under
complementation. -/
theorem complement_twinWidthInf_eq {V : Type*} (G : SimpleGraph V) :
    Gᶜ.twinWidthInf = G.twinWidthInf :=
  G.twinWidthInf_compl

end Papers.arxiv_2309_05297
