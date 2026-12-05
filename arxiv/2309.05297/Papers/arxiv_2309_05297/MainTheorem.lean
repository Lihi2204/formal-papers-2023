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

public import Papers.arxiv_2309_05297.Ingredients
public import Papers.arxiv_2309_05297.Section4.ClassificationFin6
public import Papers.arxiv_2309_05297.Section4.CasesPart1
public import Papers.arxiv_2309_05297.Section4.CasesPart2

import Mathlib.Data.Fintype.EquivFin

/-!
# Main Theorem: Twin-Width of Six-Vertex Graphs

Combines the structural ingredients (`Ingredients.lean`), the exhaustive isomorphism classification
of connected `6`-vertex graphs (`Section4/ClassificationFin6.lean`), and the case-by-case twin-width
bounds for all `112` connected `6`-vertex graphs (`Section4/CasesPart1.lean` and
`Section4/CasesPart2.lean`) to prove Theorem 1.2 (Main Theorem, lines 126–128) of
Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with 6 vertices*
(`arXiv:2309.05297v1`, `arXiv:2309.05297`), under standard Lean axioms.

## Main declarations

* `paperGraph_twinWidth_le_two`: every enumerated connected `6`-vertex graph `paperGraph k`
  (`k : Fin 112`) satisfies `(paperGraph k).trigraphTww ≤ 2`.
* `twinWidth_le_two_of_card_eq_six_connected`: every connected simple graph on a `6`-element type
  has twin-width at most `2`, transporting to `Fin 6` and invoking `connected_fin6_iso_paperGraph`.
* `twinWidth_le_two_of_card_eq_six_disconnected`: every disconnected simple graph on a `6`-element
  type has twin-width at most `2`, since every connected component has at most `5` vertices
  (`das_le_five_vertices` and `SimpleGraph.HasTrigraphTwwLe.of_forall_connectedComponent`).
* `hasTwinWidthLe_two_of_card_eq_six`: every simple graph `G` on a finite type `V` with
  `Nat.card V = 6` admits a `2`-contraction sequence (`G.HasTrigraphTwwLe 2`).
* `mainTheorem_twinWidth_le_two` & `mainTheorem_twinWidth_le_two_of_natCard`: every `6`-vertex
  simple graph `G` satisfies `G.trigraphTww ≤ 2`.
* `mainTheorem_twinWidth_lt_half_card` & `mainTheorem_twinWidth_lt_half_fintypeCard`: every
  `6`-vertex simple graph `G` satisfies `(G.trigraphTww : ℝ) < (Nat.card V : ℝ) / 2`.
* `not_ahkoQuestionAt_six` & `not_ahkoQuestionAt_of_le_six`: the Ahn–Hendrey–Kim–Oum question has
  a negative answer at `n = 6` and for every `1 ≤ n ≤ 6`.
* `prism6_witness_twinWidth_eq_two`: sharpness witness showing `paperGraph 50` (the triangular
  prism `K₃ □ K₂`, connected, twin-free, and non-unicyclic) attains exact twin-width `2`.

## Source correspondence

* Section 1 (Theorem 1.2, `arXiv:2309.05297v1`, lines 126–128) and Section 4 (lines
  402–8072): `paperGraph_twinWidth_le_two`, `mainTheorem_twinWidth_le_two`,
  `mainTheorem_twinWidth_lt_half_card`, `not_ahkoQuestionAt_six`, `not_ahkoQuestionAt_of_le_six`.

Concrete counterexample and diagram-verification witnesses for Proposition 3.2 and Section 2 are
provided in `Papers/arxiv_2309_05297/ErrataCounterexamples.lean` and summarized in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-! ### Combined Bound for All 112 Connected Six-Vertex Graphs -/

/-- Every one of the `112` enumerated connected `6`-vertex graphs `paperGraph k` (`k : Fin 112`)
has twin-width at most `2`. -/
theorem paperGraph_twinWidth_le_two (k : Fin 112) : (paperGraph k).trigraphTww ≤ 2 := by
  by_cases hk : k.val < 56
  · exact paperGraph_twinWidth_le_two_part1 k hk
  · exact paperGraph_twinWidth_le_two_part2 k (Nat.le_of_not_lt hk)

/-! ### Connected and Disconnected Six-Vertex Graphs -/

/-- Every connected simple graph on a `6`-element vertex type has twin-width at most `2`. -/
theorem twinWidth_le_two_of_card_eq_six_connected {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 6) (hconn : G.Connected) :
    G.trigraphTww ≤ 2 := by
  let e : V ≃ Fin 6 := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin 6) := G.comap e.symm
  let iso : G ≃g G' := ⟨e, fun {_ _} ↦ by simp [G']⟩
  have hconn' : G'.Connected := iso.connected_iff.mp hconn
  obtain ⟨k, ⟨ek⟩⟩ := connected_fin6_iso_paperGraph G' hconn'
  rw [iso.trigraphTww_eq, ek.trigraphTww_eq]
  exact paperGraph_twinWidth_le_two k

/-- In any disconnected finite graph `G`, every connected component has strictly fewer vertices
than `G`. -/
private lemma card_component_lt_of_not_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdisc : ¬ G.Connected) (C : G.ConnectedComponent) :
    Nat.card C < Fintype.card V := by
  classical
  have hnot_univ : ∃ x : V, x ∉ C.supp := by
    by_contra hall
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
    have : Nonempty V := ⟨v₀⟩
    apply hdisc
    refine ⟨fun u v ↦ ?_⟩
    exact (C.reachable_of_mem_supp (hall u) hv₀).trans (C.reachable_of_mem_supp (hall v) hv₀).symm
  obtain ⟨x, hx⟩ := hnot_univ
  have hlt : (C.supp.toFinset).card < (Finset.univ : Finset V).card :=
    Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq ↦
          hx (Set.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ x))⟩)
  change Nat.card C.supp < Fintype.card V
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  simpa [Finset.card_univ] using hlt

/-- Every disconnected simple graph on a `6`-element vertex type has twin-width at most `2`: each
connected component has at most `5` vertices and therefore twin-width at most `2`. -/
theorem twinWidth_le_two_of_card_eq_six_disconnected {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 6) (hdisc : ¬ G.Connected) :
    G.trigraphTww ≤ 2 := by
  rw [SimpleGraph.trigraphTww_le_iff]
  refine SimpleGraph.HasTrigraphTwwLe.of_forall_connectedComponent fun C ↦ ?_
  have hlt : Nat.card C < Fintype.card V := card_component_lt_of_not_connected hdisc C
  have hneC : Nonempty C := C.nonempty_supp.to_subtype
  exact SimpleGraph.hasTrigraphTwwLe_two_of_card_le_five (by omega) C.toSimpleGraph

/-! ### Main Theorem and Ahn–Hendrey–Kim–Oum Question -/

/-- Every simple graph on a finite `6`-element vertex type admits a `2`-contraction sequence
(stated without a `[Nonempty V]` typeclass binder). -/
theorem hasTwinWidthLe_two_of_card_eq_six {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V = 6) : G.HasTrigraphTwwLe 2 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcard' : Fintype.card V = 6 := by rwa [← Nat.card_eq_fintype_card]
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [← SimpleGraph.trigraphTww_le_iff]
  by_cases hconn : G.Connected
  · exact twinWidth_le_two_of_card_eq_six_connected G hcard' hconn
  · exact twinWidth_le_two_of_card_eq_six_disconnected G hcard' hconn

/-- **Main Theorem**: every simple graph on `6` vertices has twin-width at
most `2`. -/
theorem mainTheorem_twinWidth_le_two {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 6) : G.trigraphTww ≤ 2 :=
  SimpleGraph.trigraphTww_le_iff.mpr
    (hasTwinWidthLe_two_of_card_eq_six G (by rwa [Nat.card_eq_fintype_card]))

/-- `Nat.card` variant of the Main Theorem: every finite simple graph `G` with `Nat.card V = 6`
has twin-width at most `2`. -/
theorem mainTheorem_twinWidth_le_two_of_natCard {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Nat.card V = 6) : G.trigraphTww ≤ 2 :=
  SimpleGraph.trigraphTww_le_iff.mpr (hasTwinWidthLe_two_of_card_eq_six G hcard)

/-- Every `6`-vertex simple graph satisfies `tww(G) < |V(G)| / 2` over `ℝ` (`Nat.card` form). -/
theorem mainTheorem_twinWidth_lt_half_card {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hcard : Nat.card V = 6) : (G.trigraphTww : ℝ) < (Nat.card V : ℝ) / 2 := by
  have hle : G.trigraphTww ≤ 2 := mainTheorem_twinWidth_le_two_of_natCard G hcard
  have hleR : (G.trigraphTww : ℝ) ≤ 2 := by exact_mod_cast hle
  rw [hcard]
  norm_num
  linarith

/-- Every `6`-vertex simple graph satisfies `tww(G) < |V(G)| / 2` over `ℝ` (`Fintype.card` form). -/
theorem mainTheorem_twinWidth_lt_half_fintypeCard {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 6) :
    (G.trigraphTww : ℝ) < (Fintype.card V : ℝ) / 2 := by
  simpa [Nat.card_eq_fintype_card] using
    mainTheorem_twinWidth_lt_half_card G (by rwa [Nat.card_eq_fintype_card])

/-- **Main Theorem, second part**: the Ahn–Hendrey–Kim–Oum question has a
negative answer for `6`-vertex graphs (`¬ ahkoQuestionAt 6`). -/
theorem not_ahkoQuestionAt_six : ¬ ahkoQuestionAt 6 := by
  rw [ahkoQuestionAt_iff]
  rintro ⟨V, _, _, hcard, G, hle⟩
  have htww : G.trigraphTww ≤ 2 := mainTheorem_twinWidth_le_two G hcard
  omega

/-- Combined small-order negative answer: for every `1 ≤ n ≤ 6`, no `n`-vertex simple graph has
twin-width at least `n / 2`. -/
theorem not_ahkoQuestionAt_of_le_six {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
    ¬ ahkoQuestionAt n := by
  rcases Nat.lt_or_eq_of_le hn6 with hlt | rfl
  · exact not_ahkoQuestionAt_of_le_five hn1 (Nat.lt_succ_iff.mp hlt)
  · exact not_ahkoQuestionAt_six

/-! ### Non-Vacuity and Sharpness Witness on Six Vertices -/

/-- Any first contraction of two distinct vertices in a nontrivial finite simple graph `G` with
`HasTrigraphTwwLe d` creates at most `d` red edges at the merged vertex. -/
private lemma exists_pair_differ_le_of_hasTwinWidthLe {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.HasTrigraphTwwLe d) :
    ∃ u v : V, u ≠ v ∧
      (Finset.univ.filter fun w : V ↦ w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)).card ≤ d := by
  classical
  cases h with
  | single =>
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    exact (hab (Subsingleton.elim a b)).elim
  | @step _ _ _ _ u v huv hnext =>
    refine ⟨u, v, huv, le_trans ?_ (hnext.isRedDegBounded ⟨u, huv⟩).2⟩
    let S := Finset.univ.filter fun w : V ↦ w ≠ u ∧ w ≠ v ∧ ¬ (G.Adj u w ↔ G.Adj v w)
    let T := ((G.toTrigraph.contract huv).redNeighborSet ⟨u, huv⟩).toFinset
    have hsub : S ⊆ T.image Subtype.val := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine Finset.mem_image.mpr ⟨⟨w, hw.2.1⟩, Set.mem_toFinset.mpr ?_, rfl⟩
      rw [Trigraph.mem_redNeighborSet, Trigraph.contract_red_left huv rfl hw.1]
      simp only [Trigraph.union_iff, SimpleGraph.toTrigraph_adj, SimpleGraph.toTrigraph_red,
        or_false]
      have hnot := hw.2.2
      tauto
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]))

/-- The triangular prism `paperGraph 50` (graph 51 in Section 4) does not admit a `1`-contraction
sequence: every pair of distinct vertices differs on at least `2` outside vertices. -/
theorem paperGraph_50_not_hasTwinWidthLe_one : ¬ (paperGraph 50).HasTrigraphTwwLe 1 := by
  intro h
  obtain ⟨u, v, huv, hc⟩ := exists_pair_differ_le_of_hasTwinWidthLe h
  revert u v huv hc
  decide

/-- Sharpness and non-vacuity witness on `Fin 6`: the triangular prism `paperGraph 50` is a
connected, twin-free, non-unicyclic (`9`-edge) `6`-vertex simple graph attaining exact twin-width
`2`. -/
theorem prism6_witness_twinWidth_eq_two :
    Nat.card (Fin 6) = 6 ∧
      (paperGraph 50).Connected ∧
      (paperGraph 50).edgeFinset.card = 9 ∧
      (∀ u v : Fin 6, u ≠ v → ∃ w : Fin 6, w ≠ u ∧ w ≠ v ∧
        ¬ ((paperGraph 50).Adj u w ↔ (paperGraph 50).Adj v w)) ∧
      (paperGraph 50).trigraphTww = 2 := by
  have hle : (paperGraph 50).trigraphTww ≤ 2 :=
    mainTheorem_twinWidth_le_two (paperGraph 50) (Fintype.card_fin 6)
  have hgt : ¬ (paperGraph 50).trigraphTww ≤ 1 := fun h ↦
    paperGraph_50_not_hasTwinWidthLe_one (SimpleGraph.trigraphTww_le_iff.mp h)
  refine ⟨Nat.card_fin 6, paperGraph_connected 50, by decide, by decide, by omega⟩

end Papers.arxiv_2309_05297
