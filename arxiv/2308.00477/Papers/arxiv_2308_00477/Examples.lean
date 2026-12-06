module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Papers.arxiv_2308_00477.SimplicialModels
public import Papers.arxiv_2308_00477.Syntax
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases

/-!
# Concrete Models and Examples from Sections 1 and 2

This module formalizes all concrete examples of Sections 1 and 2.3 of Éric Goubault, Roman
Kniazev, and Jérémy Ledent, *A many-sorted epistemic logic for chromatic hypergraphs*
(`arXiv:2308.00477v1`), on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms:
1. **The 3-agent 4-card deal (Section 1)**: `ThreeAgent`, `CardDeal`, `card_cardDeal` (24 worlds),
   indistinguishability `cardIndist` with 4 equivalence classes of cardinality 6 per agent
   (`card_cardDeal_agent_card`), Kripke model `cardDealKripkeModel`, pure simplicial torus model
   `cardDealSimplicialModel` (`card_cardDealSimplicialModel_facets`), and full semantic
   equivalence `cardDealKripkeModel_satisfies_iff_cardDealSimplicialModel`.
2. **Simplex vs. hypergraph downward closure (Section 1, Figure 1)**: `fig1Hypergraph` on
   `Mathlib`'s `Hypergraph (Fin 3)`, proofs that its edges are not downward-closed even on
   nonempty subsets (`not_hypergraphIsDownwardClosed_fig1`,
   `not_hypergraphIsDownwardClosedNonempty_fig1`), and witness `{1, 2}` in the downward closure
   complex (`pair_one_two_mem_fig1SimplicialComplex`).
3. **Three 3-agent chromatic hypergraphs (Section 2.2–2.3, Example 8 & Example 10)**: `exampleH1`
   (7 edges), `exampleH2` (1 edge), `exampleH3` (3 edges), models `exampleM1..3`, and all claims
   of Example 10.
4. **Binary input model with solo executions (Section 2.3, Example 11)**: `TwoAgent`,
   `BinarySoloEdge` (8 edges), `binarySoloHypergraph`, `binarySoloModel`, and all claims of
   Example 11 together with `binarySoloModel_satisfies_neg_boxWorld_not_solo`.

## Main declarations
- `Papers.arxiv_2308_00477.ThreeAgent`, `CardDeal`, `cardDealKripkeModel`,
  `cardDealSimplicialModel`, `cardDealKripkeModel_satisfies_iff_cardDealSimplicialModel`
- `Papers.arxiv_2308_00477.fig1Hypergraph`, `not_hypergraphIsDownwardClosed_fig1`
- `Papers.arxiv_2308_00477.exampleH1`, `exampleH2`, `exampleH3`, `exampleM1`, `exampleM2`,
  `exampleM3`
- `Papers.arxiv_2308_00477.TwoAgent`, `BinarySoloEdge`, `binarySoloHypergraph`,
  `binarySoloModel`

## Source correspondence
- Section 1, 3-agent 4-card deal ↔ `ThreeAgent`, `CardDeal`, `card_cardDeal`, `cardIndist`,
  `card_cardDeal_agent_card`, `cardDealKripkeModel`, `cardDealKripkeModel_knows_own_card`,
  `cardDealSimplicialModel`, `card_cardDealSimplicialModel_facets`,
  `cardDealKripkeModel_satisfies_iff_cardDealSimplicialModel`
- Section 1, Figure 1 (`arxiv.tex:280–285`) ↔ `fig1Hypergraph`,
  `not_hypergraphIsDownwardClosed_fig1`, `not_hypergraphIsDownwardClosedNonempty_fig1`,
  `pair_one_two_mem_fig1SimplicialComplex`
- Section 2.2, Example 8, Figure 2 (`arxiv.tex:495–524`) ↔ `exampleH1`,
  `exampleH2`, `exampleH3`
- Section 2.3, Example 10 ↔ `exampleM1_ab_satisfies_alive_a`, `exampleM1_ab_satisfies_alive_b`,
  `exampleM1_ab_not_satisfies_alive_c`, `exampleM1_satisfies_neg_boxWorld_alive_b`,
  `exampleM2_satisfies_boxWorld_alive_b_and_c`, `exampleM3_satisfies_ring_knowledge`
- Section 2.3, Example 11 ↔ `TwoAgent`, `BinarySoloEdge`, `binarySoloHypergraph`,
  `binarySoloModel`, and the satisfaction claims at `false` ($0_a$)

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_00477

/-! ### Section 1: The Three-Agent Four-Card Deal (Kripke and Simplicial Models) -/

/-- The three agents $a, b, c$ used in the card-deal and 3-agent hypergraph examples. -/
inductive ThreeAgent : Type
  | a | b | c
  deriving DecidableEq, Repr

instance : Fintype ThreeAgent where
  elems := {.a, .b, .c}
  complete x := by cases x <;> decide

@[simp, grind =] theorem card_threeAgent : Fintype.card ThreeAgent = 3 := by decide

/-- A card deal of 4 distinct cards (`Fin 4`) to the three agents `ThreeAgent`. -/
abbrev CardDeal : Type := ThreeAgent ↪ Fin 4

/-- There are exactly 24 possible card distributions of 4 cards to 3 agents. -/
theorem card_cardDeal : Fintype.card CardDeal = 24 := by
  rw [Fintype.card_embedding_eq, card_threeAgent, Fintype.card_fin]
  rfl

/-- Two card deals are indistinguishable for agent $a$ iff $a$ holds the same card in both. -/
def cardIndist (ag : ThreeAgent) (w w' : CardDeal) : Prop := w ag = w' ag

@[simp, grind =] theorem cardIndist_iff (ag : ThreeAgent) (w w' : CardDeal) :
    cardIndist ag w w' ↔ w ag = w' ag := Iff.rfl

/-- Indistinguishability of card deals for agent $a$ is an equivalence relation. -/
theorem cardIndist_equivalence (ag : ThreeAgent) : Equivalence (cardIndist ag) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The canonical distribution sending `(a, b, c)` to `(0, 1, 2)` (matching `123` in Section 1). -/
@[expose] def cardDeal123 : CardDeal where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
  inj' x y h := by cases x <;> cases y <;> revert h <;> decide

/-- The distribution sending `(a, b, c)` to `(0, 2, 1)` (matching `132` in Section 1). -/
@[expose] def cardDeal132 : CardDeal where
  toFun
    | .a => 0
    | .b => 2
    | .c => 1
  inj' x y h := by cases x <;> cases y <;> revert h <;> decide

/-- In Section 1, worlds `123` and `132` are indistinguishable for agent `a`, but distinct. -/
theorem cardIndist_a_123_132 :
    cardIndist .a cardDeal123 cardDeal132 ∧ cardDeal123 ≠ cardDeal132 := by
  refine ⟨rfl, fun h => ?_⟩
  have hb := congrArg (fun w => w .b) h
  revert hb; decide

private noncomputable def cardDealFiberEquiv (ag : ThreeAgent) (c : Fin 4) :
    {w : CardDeal // w ag = c} ≃
      ({x : ThreeAgent // x ≠ ag} ↪ {y : Fin 4 // y ≠ c}) where
  toFun w :=
    { toFun x := ⟨w.1 x.1, fun h => x.2 (w.1.injective (h.trans w.2.symm))⟩
      inj' _ _ h := Subtype.ext (w.1.injective (congrArg Subtype.val h)) }
  invFun g :=
    ⟨{ toFun x := if hx : x = ag then c else (g ⟨x, hx⟩).1
       inj' x y h := by
         dsimp only at h
         by_cases hx : x = ag <;> by_cases hy : y = ag
         · exact hx.trans hy.symm
         · simp only [hx, hy, ↓reduceDIte] at h
           exact False.elim ((g ⟨y, hy⟩).2 h.symm)
         · simp only [hx, hy, ↓reduceDIte] at h
           exact False.elim ((g ⟨x, hx⟩).2 h)
         · simp only [hx, hy, ↓reduceDIte] at h
           exact congrArg Subtype.val (g.injective (Subtype.ext h)) }, by simp⟩
  left_inv w := by
    ext x
    dsimp only
    by_cases hx : x = ag
    · simp [hx, w.2]
    · simp only [ne_eq, Function.Embedding.coeFn_mk, hx, ↓reduceDIte]
      rfl
  right_inv g := by
    ext ⟨x, hx⟩
    dsimp only
    simp [hx]

/-- Each equivalence class of `cardIndist ag` (the deals giving agent `ag` card `c`) has
cardinality 6. -/
theorem card_cardDeal_agent_card (ag : ThreeAgent) (c : Fin 4) :
    Fintype.card {w : CardDeal // w ag = c} = 6 := by
  classical
  rw [Fintype.card_congr (cardDealFiberEquiv ag c), Fintype.card_embedding_eq,
    Fintype.card_subtype_compl, Fintype.card_subtype_compl, card_threeAgent, Fintype.card_fin]
  rfl

/-- The multi-agent $\mathsf{S5}$ Kripke model for the 3-agent 4-card deal. -/
@[expose, reducible] def cardDealKripkeModel :
    S5KripkeModel.{0, 0, 0} ThreeAgent (ThreeAgent × Fin 4) where
  World := CardDeal
  setRel ag := {p | cardIndist ag p.1 p.2}
  equiv := cardIndist_equivalence
  val w := {p | w p.1 = p.2}

/-- In the 4-card deal Kripke model, agent $a$ knows at deal $w$ that $a$ holds card $w(a)$. -/
theorem cardDealKripkeModel_knows_own_card (w : CardDeal) (ag : ThreeAgent) :
    cardDealKripkeModel.satisfies w (.box ag (.var (ag, w ag))) := by
  rw [S5KripkeModel.satisfies_box_iff]
  intro w' hw'
  rw [S5KripkeModel.satisfies_var_iff]
  exact Eq.symm hw'

/-- Extend any single local view `(ag, c)` to a valid card deal assigning distinct cards to the
other two agents. -/
private def cardDealOfView : ThreeAgent × Fin 4 → CardDeal
  | (.a, c) =>
    ⟨fun | .a => c | .b => c + 1 | .c => c + 2, by
      intro x y h; cases x <;> cases y <;> revert h <;> fin_cases c <;> decide⟩
  | (.b, c) =>
    ⟨fun | .a => c + 1 | .b => c | .c => c + 2, by
      intro x y h; cases x <;> cases y <;> revert h <;> fin_cases c <;> decide⟩
  | (.c, c) =>
    ⟨fun | .a => c + 1 | .b => c + 2 | .c => c, by
      intro x y h; cases x <;> cases y <;> revert h <;> fin_cases c <;> decide⟩

private theorem cardDealOfView_apply (x : ThreeAgent × Fin 4) : (cardDealOfView x) x.1 = x.2 := by
  rcases x with ⟨ag, c⟩
  cases ag <;> rfl

/-- The facet (triangle of 3 compatible local views) associated to a 4-card deal `w : CardDeal`. -/
@[expose] def cardDealFacet (w : CardDeal) : Finset (ThreeAgent × Fin 4) :=
  Finset.univ.image fun ag => (ag, w ag)

@[simp, grind =] theorem mem_cardDealFacet_iff (w : CardDeal) (x : ThreeAgent × Fin 4) :
    x ∈ cardDealFacet w ↔ w x.1 = x.2 := by
  simp only [cardDealFacet, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨x.1, Prod.ext rfl h⟩⟩

/-- Each triangle `cardDealFacet w` has cardinality 3. -/
theorem card_cardDealFacet (w : CardDeal) : (cardDealFacet w).card = 3 := by
  rw [cardDealFacet, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  exact card_threeAgent

/-- Injectivity of `cardDealFacet`: distinct card deals yield distinct triangular facets. -/
theorem cardDealFacet_injective : Function.Injective cardDealFacet := by
  intro w₁ w₂ h
  ext ag
  have hmem : (ag, w₁ ag) ∈ cardDealFacet w₂ := h ▸ (mem_cardDealFacet_iff w₁ (ag, w₁ ag)).2 rfl
  exact congrArg Fin.val ((mem_cardDealFacet_iff w₂ (ag, w₁ ag)).1 hmem).symm

/-- Every local view `(ag, c)` belongs to at least one valid 4-card deal. -/
theorem cardDeal_exists_with_view (x : ThreeAgent × Fin 4) : ∃ w : CardDeal, w x.1 = x.2 :=
  ⟨cardDealOfView x, cardDealOfView_apply x⟩

/-- The underlying `AbstractSimplicialComplex` of the 3-agent 4-card deal (a triangulated torus
with 12 vertices and 24 triangles). -/
@[expose] def cardDealComplex : AbstractSimplicialComplex (ThreeAgent × Fin 4) where
  faces := {σ | σ.Nonempty ∧ ∃ w : CardDeal, σ ⊆ cardDealFacet w}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, w, hσw⟩
    exact ⟨hσ, fun τ hτσ hτ => ⟨hτ, w, hτσ.trans hσw⟩⟩
  singleton_mem x :=
    let ⟨w, hw⟩ := cardDeal_exists_with_view x
    ⟨Finset.singleton_nonempty x, w,
      Finset.singleton_subset_iff.2 ((mem_cardDealFacet_iff w x).2 hw)⟩

/-- The pure 2-dimensional chromatic simplicial model of the 3-agent 4-card deal. -/
@[expose, reducible] def cardDealSimplicialModel :
    PureSimplicialModel.{0, 0, 0} ThreeAgent (ThreeAgent × Fin 4) 2 where
  V := ThreeAgent × Fin 4
  complex := cardDealComplex
  nonempty_complex := by
    refine ⟨cardDealFacet cardDeal123, ?_, cardDeal123, Finset.Subset.refl _⟩
    rw [← Finset.card_pos, card_cardDealFacet]
    omega
  card_le := by
    rintro σ ⟨_, w, hσw⟩
    exact (Finset.card_le_card hσw).trans (by rw [card_cardDealFacet])
  pure_sub_facet := by
    rintro σ ⟨_, w, hσw⟩
    refine ⟨cardDealFacet w, ⟨?_, w, Finset.Subset.refl _⟩, hσw, card_cardDealFacet w⟩
    rw [← Finset.card_pos, card_cardDealFacet]
    omega
  χ := Prod.fst
  chromatic := by
    rintro σ ⟨_, w, hσw⟩ x hx y hy hxy
    have hxw : w x.1 = x.2 := (mem_cardDealFacet_iff w x).1 (hσw hx)
    have hyw : w y.1 = y.2 := (mem_cardDealFacet_iff w y).1 (hσw hy)
    exact Prod.ext hxy (hxw.symm.trans ((congrArg w hxy).trans hyw))
  ℓ v := {v}

private theorem isFacet_cardDealFacet (w : CardDeal) :
    cardDealSimplicialModel.IsFacet (cardDealFacet w) := by
  rw [PureSimplicialModel.isFacet_iff_card]
  exact ⟨⟨Finset.card_pos.1 (by rw [card_cardDealFacet]; omega), w, Finset.Subset.refl _⟩,
    card_cardDealFacet w⟩

private theorem eq_cardDealFacet_of_isFacet {σ : Finset (ThreeAgent × Fin 4)}
    (h : cardDealSimplicialModel.IsFacet σ) : ∃ w : CardDeal, σ = cardDealFacet w := by
  rw [PureSimplicialModel.isFacet_iff_card] at h
  rcases h with ⟨⟨_, w, hσw⟩, hcard⟩
  exact ⟨w, Finset.eq_of_subset_of_card_le hσw (by rw [card_cardDealFacet, hcard])⟩

/-- Bijection between the 24 card deals and the facets of `cardDealSimplicialModel`. -/
noncomputable def cardDealEquivFacet : CardDeal ≃ cardDealSimplicialModel.Facet where
  toFun w := ⟨cardDealFacet w, isFacet_cardDealFacet w⟩
  invFun f := (eq_cardDealFacet_of_isFacet f.2).choose
  left_inv w :=
    cardDealFacet_injective
      ((eq_cardDealFacet_of_isFacet (isFacet_cardDealFacet w)).choose_spec.symm)
  right_inv f := Subtype.ext (eq_cardDealFacet_of_isFacet f.2).choose_spec.symm

@[simp, grind =] theorem cardDealEquivFacet_coe (w : CardDeal) :
    (cardDealEquivFacet w).1 = cardDealFacet w := by
  rw [cardDealEquivFacet.eq_def]
  rfl

/-- The simplicial model `cardDealSimplicialModel` has 24 facets. -/
theorem card_cardDealSimplicialModel_facets :
    Nat.card cardDealSimplicialModel.Facet = 24 := by
  rw [Nat.card_congr cardDealEquivFacet.symm, Nat.card_eq_fintype_card, card_cardDeal]

/-- Two facets share an `ag`-colored view iff the corresponding deals give `ag` the same card. -/
theorem cardDeal_sharesAgentView_iff (ag : ThreeAgent) (w w' : CardDeal) :
    cardDealSimplicialModel.SharesAgentView ag
        (cardDealEquivFacet w) (cardDealEquivFacet w') ↔
      cardIndist ag w w' := by
  rw [PureSimplicialModel.sharesAgentView_def, cardDealEquivFacet_coe, cardDealEquivFacet_coe]
  constructor
  · rintro ⟨⟨ag', c⟩, hmem, hmem', hfst⟩
    have hag : ag' = ag := hfst
    subst hag
    have hw : w ag' = c := (mem_cardDealFacet_iff w (ag', c)).1 hmem
    have hw' : w' ag' = c := (mem_cardDealFacet_iff w' (ag', c)).1 hmem'
    exact hw.trans hw'.symm
  · intro h
    refine ⟨(ag, w ag), ?_, ?_, rfl⟩
    · exact (mem_cardDealFacet_iff w (ag, w ag)).2 rfl
    · exact (mem_cardDealFacet_iff w' (ag, w ag)).2 h.symm

/-- Full semantic equivalence between the 4-card deal Kripke model and the simplicial torus model
for all formulas of `MultiModal.Formula ThreeAgent (ThreeAgent × Fin 4)`. -/
theorem cardDealKripkeModel_satisfies_iff_cardDealSimplicialModel (w : CardDeal)
    (φ : MultiModal.Formula ThreeAgent (ThreeAgent × Fin 4)) :
    cardDealKripkeModel.satisfies w φ ↔
      cardDealSimplicialModel.satisfies (cardDealEquivFacet w) φ := by
  induction φ generalizing w with
  | bot =>
    rw [S5KripkeModel.satisfies_bot_iff, PureSimplicialModel.satisfies_bot_iff]
  | var p =>
    rw [S5KripkeModel.satisfies_var_iff, PureSimplicialModel.satisfies_var_iff,
      cardDealEquivFacet_coe]
    dsimp only [cardDealKripkeModel, cardDealSimplicialModel]
    constructor
    · intro h
      exact ⟨p, (mem_cardDealFacet_iff w p).2 h, rfl⟩
    · rintro ⟨v, hv, hpv⟩
      have heq : p = v := hpv
      subst heq
      exact (mem_cardDealFacet_iff w p).1 hv
  | neg φ ih =>
    rw [S5KripkeModel.satisfies_neg_iff, PureSimplicialModel.satisfies_neg_iff, ih w]
  | and φ ψ ih₁ ih₂ =>
    rw [S5KripkeModel.satisfies_and_iff, PureSimplicialModel.satisfies_and_iff, ih₁ w, ih₂ w]
  | box ag φ ih =>
    rw [S5KripkeModel.satisfies_box_iff, PureSimplicialModel.satisfies_box_iff_sharesAgentView]
    constructor
    · intro h f hsh
      have hf : f = cardDealEquivFacet (cardDealEquivFacet.symm f) := by simp
      rw [hf] at hsh ⊢
      exact (ih (cardDealEquivFacet.symm f)).1
        (h (cardDealEquivFacet.symm f) ((cardDeal_sharesAgentView_iff ag w _).1 hsh))
    · intro h w' hrel
      exact (ih w').2 (h (cardDealEquivFacet w') ((cardDeal_sharesAgentView_iff ag w w').2 hrel))

/-! ### Section 1: Figure 1 Non-Downward-Closed Hypergraph -/

/-- The 3-vertex Mathlib `Hypergraph (Fin 3)` from Figure 1 (`smpx_vs_hyp.tikz`) with
`vertexSet = Set.univ` and hyperedges `{{0}, {0, 1}, {0, 1, 2}}`. -/
@[expose, reducible] def fig1Hypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0}, {0, 1}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

theorem mem_fig1Hypergraph_singleton : ({0} : Set (Fin 3)) ∈ fig1Hypergraph.edgeSet := Or.inl rfl
theorem mem_fig1Hypergraph_pair : ({0, 1} : Set (Fin 3)) ∈ fig1Hypergraph.edgeSet :=
  Or.inr (Or.inl rfl)
theorem mem_fig1Hypergraph_triple : ({0, 1, 2} : Set (Fin 3)) ∈ fig1Hypergraph.edgeSet :=
  Or.inr (Or.inr rfl)

/-- The hyperedge set of `fig1Hypergraph` is not downward-closed (`{1, 2} ∉ edgeSet`). -/
theorem not_hypergraphIsDownwardClosed_fig1 :
    ¬ hypergraphIsDownwardClosed fig1Hypergraph.edgeSet := by
  intro h
  rw [hypergraphIsDownwardClosed_def] at h
  have h12 : ({1, 2} : Set (Fin 3)) ∈ fig1Hypergraph.edgeSet := by
    apply h {0, 1, 2} mem_fig1Hypergraph_triple
    rintro x (rfl | rfl) <;> simp
  rcases h12 with hEq | hEq | hEq
  · have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hEq ▸ Set.mem_insert (1 : Fin 3) {2}
    simp at hmem
  · have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      hEq ▸ Set.mem_insert_of_mem (1 : Fin 3) (Set.mem_singleton (2 : Fin 3))
    simp at hmem
  · have hmem : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
      hEq.symm ▸ Set.mem_insert (0 : Fin 3) {1, 2}
    simp at hmem

/-- Even restricting to nonempty subsets, `fig1Hypergraph.edgeSet` is not downward-closed. -/
theorem not_hypergraphIsDownwardClosedNonempty_fig1 :
    ¬ hypergraphIsDownwardClosedNonempty fig1Hypergraph.edgeSet := by
  intro h
  rw [hypergraphIsDownwardClosedNonempty_def] at h
  have h12 : ({1, 2} : Set (Fin 3)) ∈ fig1Hypergraph.edgeSet := by
    refine h {0, 1, 2} mem_fig1Hypergraph_triple {1, 2} ?_ ⟨1, Set.mem_insert 1 {2}⟩
    rintro x (rfl | rfl) <;> simp
  rcases h12 with hEq | hEq | hEq
  · have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hEq ▸ Set.mem_insert (1 : Fin 3) {2}
    simp at hmem
  · have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      hEq ▸ Set.mem_insert_of_mem (1 : Fin 3) (Set.mem_singleton (2 : Fin 3))
    simp at hmem
  · have hmem : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
      hEq.symm ▸ Set.mem_insert (0 : Fin 3) {1, 2}
    simp at hmem

/-- In the downward-closure simplicial complex of `fig1Hypergraph`, `{1, 2}` is a simplex. -/
theorem pair_one_two_mem_fig1SimplicialComplex :
    ({1, 2} : Finset (Fin 3)) ∈ hypergraphSimplicialComplex fig1Hypergraph := by
  rw [mem_hypergraphSimplicialComplex_iff]
  refine ⟨⟨1, by simp⟩, {0, 1, 2}, mem_fig1Hypergraph_triple, ?_⟩
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

/-! ### Section 2.2–2.3: Examples 7 and 9 ($H_1, H_2, H_3$) -/

/-- The type of hyperedges of $H_1$: all nonempty subsets of $\{a, b, c\}$. -/
abbrev ExampleH1Edge : Type := {s : Finset ThreeAgent // s.Nonempty}

/-- The first 3-agent chromatic hypergraph $H_1$ from Figure 2 (`hyp_full_simplex.tikz`): one view
per agent and all 7 nonempty subsets of $\{a, b, c\}$ as hyperedges. -/
@[expose, reducible] def exampleH1 : ChromaticHypergraph.{0, 0} ThreeAgent where
  Edge := ExampleH1Edge
  View _ := Unit
  proj ag e := if ag ∈ e.1 then some () else none
  proj_surj ag := fun () => ⟨⟨{ag}, Finset.singleton_nonempty ag⟩, by simp⟩
  exists_proj_isSome e := by
    rcases e.2 with ⟨ag, ha⟩
    exact ⟨ag, by simp [ha]⟩

/-- The hypergraph $H_1$ has 7 hyperedges. -/
theorem card_exampleH1_edge : Fintype.card exampleH1.Edge = 7 := by decide

/-- The hyperedge $e = \{a, b\}$ of $H_1$. -/
@[expose, reducible] def exampleH1Ab : exampleH1.Edge := ⟨{.a, .b}, by decide⟩

/-- The second 3-agent chromatic hypergraph $H_2$ from Figure 2 (`hyp_three.tikz`): one view per
agent and a single hyperedge containing all three views. -/
@[expose, reducible] def exampleH2 : ChromaticHypergraph.{0, 0} ThreeAgent where
  Edge := Unit
  View _ := Unit
  proj _ _ := some ()
  proj_surj _ := fun () => ⟨(), rfl⟩
  exists_proj_isSome _ := ⟨.a, rfl⟩

/-- The type of hyperedges of $H_3$: all 2-element subsets of $\{a, b, c\}$. -/
abbrev ExampleH3Edge : Type := {s : Finset ThreeAgent // s.card = 2}

/-- The third 3-agent chromatic hypergraph $H_3$ from Figure 2 (`hyp_ring.tikz`): one view per
agent and 3 hyperedges corresponding to $\{a, b\}$, $\{a, c\}$, and $\{b, c\}$. -/
@[expose, reducible] def exampleH3 : ChromaticHypergraph.{0, 0} ThreeAgent where
  Edge := ExampleH3Edge
  View _ := Unit
  proj ag e := if ag ∈ e.1 then some () else none
  proj_surj ag := fun () => by
    cases ag with
    | a => exact ⟨⟨{.a, .b}, by decide⟩, by decide⟩
    | b => exact ⟨⟨{.a, .b}, by decide⟩, by decide⟩
    | c => exact ⟨⟨{.a, .c}, by decide⟩, by decide⟩
  exists_proj_isSome e := by
    have hpos : 0 < e.1.card := by omega
    rcases Finset.card_pos.1 hpos with ⟨ag, ha⟩
    exact ⟨ag, by simp [ha]⟩

/-- The hypergraph $H_3$ has 3 hyperedges. -/
theorem card_exampleH3_edge : Fintype.card exampleH3.Edge = 3 := by decide

/-- Chromatic hypergraph model on $H_1$. -/
@[expose, reducible] def exampleM1 :
    ChromaticHypergraphModel.{0, 0, 0, 0} ThreeAgent (fun _ => Unit) Unit where
  toChromaticHypergraph := exampleH1
  valAgent _ _ := ∅
  valWorld _ := ∅

/-- Chromatic hypergraph model on $H_2$. -/
@[expose, reducible] def exampleM2 :
    ChromaticHypergraphModel.{0, 0, 0, 0} ThreeAgent (fun _ => Unit) Unit where
  toChromaticHypergraph := exampleH2
  valAgent _ _ := ∅
  valWorld _ := ∅

/-- Chromatic hypergraph model on $H_3$. -/
@[expose, reducible] def exampleM3 :
    ChromaticHypergraphModel.{0, 0, 0, 0} ThreeAgent (fun _ => Unit) Unit where
  toChromaticHypergraph := exampleH3
  valAgent _ _ := ∅
  valWorld _ := ∅

section Examples

open ChromaticHypergraphModel

/-- In $H_1$ at hyperedge $e = \{a, b\}$, agent $a$ is alive. -/
theorem exampleM1_ab_satisfies_alive_a :
    exampleM1.satisfiesWorld exampleH1Ab (.alive ThreeAgent.a) := by
  rw [satisfiesWorld_alive_iff]
  decide

/-- In $H_1$ at hyperedge $e = \{a, b\}$, agent $b$ is alive. -/
theorem exampleM1_ab_satisfies_alive_b :
    exampleM1.satisfiesWorld exampleH1Ab (.alive ThreeAgent.b) := by
  rw [satisfiesWorld_alive_iff]
  decide

/-- In $H_1$ at hyperedge $e = \{a, b\}$, agent $c$ is not alive. -/
theorem exampleM1_ab_not_satisfies_alive_c :
    ¬ exampleM1.satisfiesWorld exampleH1Ab (.alive ThreeAgent.c) := by
  rw [satisfiesWorld_alive_iff]
  decide

/-- In $H_1$ at view $v$ of agent $a$, $H_1, v \models_a \neg \mathsf{K}_a \mathsf{alive}(b)$. -/
theorem exampleM1_satisfies_neg_boxWorld_alive_b :
    exampleM1.satisfiesAgent (a := ThreeAgent.a) ()
      (.neg (.boxWorld ThreeAgent.a (.alive ThreeAgent.b))) := by
  simp only [satisfiesAgent_neg, satisfiesAgent_boxWorld, satisfiesWorld_alive_iff, not_forall]
  exact ⟨⟨{ThreeAgent.a}, Finset.singleton_nonempty ThreeAgent.a⟩, by decide, by decide⟩

/-- In $H_2$ at view $v$ of agent $a$,
$H_2, v \models_a \mathsf{K}_a(\mathsf{alive}(b) \land \mathsf{alive}(c))$. -/
theorem exampleM2_satisfies_boxWorld_alive_b_and_c :
    exampleM2.satisfiesAgent (a := ThreeAgent.a) ()
      (.boxWorld ThreeAgent.a (.conj (.alive ThreeAgent.b) (.alive ThreeAgent.c))) := by
  rw [satisfiesAgent_boxWorld]
  intro _ _
  simp

/-- In $H_3$ at view $v$ of agent $a$,
$H_3, v \models_a \mathsf{K}_a(\mathsf{alive}(b) \lor \mathsf{alive}(c)) \land
\neg \mathsf{K}_a \mathsf{alive}(b) \land \neg \mathsf{K}_a \mathsf{alive}(c)$. -/
theorem exampleM3_satisfies_ring_knowledge :
    exampleM3.satisfiesAgent (a := ThreeAgent.a) ()
      (.conj (.boxWorld ThreeAgent.a (.disj (.alive ThreeAgent.b) (.alive ThreeAgent.c)))
        (.conj (.neg (.boxWorld ThreeAgent.a (.alive ThreeAgent.b)))
          (.neg (.boxWorld ThreeAgent.a (.alive ThreeAgent.c))))) := by
  rw [satisfiesAgent_conj, satisfiesAgent_conj]
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesAgent_boxWorld]
    intro e he
    rw [satisfiesWorld_disj, satisfiesWorld_alive_iff, satisfiesWorld_alive_iff]
    revert e he
    decide
  · simp only [satisfiesAgent_neg, satisfiesAgent_boxWorld, satisfiesWorld_alive_iff, not_forall]
    exact ⟨⟨{.a, .c}, by decide⟩, by decide, by decide⟩
  · simp only [satisfiesAgent_neg, satisfiesAgent_boxWorld, satisfiesWorld_alive_iff, not_forall]
    exact ⟨⟨{.a, .b}, by decide⟩, by decide, by decide⟩

end Examples

/-! ### Section 2.3: Example 11 (2-Agent Binary Input Model with Solo Executions) -/

/-- The two agents $a$ and $b$ in the binary input model with solo executions. -/
inductive TwoAgent : Type
  | a | b
  deriving DecidableEq, Repr

instance : Fintype TwoAgent where
  elems := {.a, .b}
  complete x := by cases x <;> decide

/-- The 8 hyperedges of the 2-agent binary input model with solo executions (`hyp_ex_bin.tikz`):
4 solo executions and 4 joint executions. -/
inductive BinarySoloEdge : Type
  | soloA (vA : Bool)
  | soloB (vB : Bool)
  | joint (vA vB : Bool)
  deriving DecidableEq, Repr

instance : Fintype BinarySoloEdge where
  elems :=
    {.soloA false, .soloA true, .soloB false, .soloB true,
     .joint false false, .joint false true, .joint true false, .joint true true}
  complete e := by
    cases e with
    | soloA vA => cases vA <;> decide
    | soloB vB => cases vB <;> decide
    | joint vA vB => cases vA <;> cases vB <;> decide

@[simp, grind =] theorem card_binarySoloEdge : Fintype.card BinarySoloEdge = 8 := by decide

/-- Whether a hyperedge in the binary input model is a solo execution (singleton hyperedge). -/
@[expose] def BinarySoloEdge.isSolo : BinarySoloEdge → Bool
  | .soloA _ | .soloB _ => true
  | .joint _ _ => false

/-- The 2-agent chromatic hypergraph for the binary input model with solo executions. -/
@[expose, reducible] def binarySoloHypergraph : ChromaticHypergraph.{0, 0} TwoAgent where
  Edge := BinarySoloEdge
  View _ := Bool
  proj ag e :=
    match ag, e with
    | .a, .soloA vA | .a, .joint vA _ => some vA
    | .a, .soloB _ | .b, .soloA _ => none
    | .b, .soloB vB | .b, .joint _ vB => some vB
  proj_surj ag v := by cases ag; exacts [⟨.soloA v, rfl⟩, ⟨.soloB v, rfl⟩]
  exists_proj_isSome e := by cases e; exacts [⟨.a, rfl⟩, ⟨.b, rfl⟩, ⟨.a, rfl⟩]

/-- The chromatic hypergraph model for the 2-agent binary input model with solo executions:
$\mathrm{Ap}_a = \{0_a, 1_a\}$, $\mathrm{Ap}_b = \{0_b, 1_b\}$, and
$\mathrm{Ap}_e = \{\mathsf{solo}\}$. -/
@[expose, reducible] def binarySoloModel :
    ChromaticHypergraphModel.{0, 0, 0, 0} TwoAgent (fun _ => Bool) Unit where
  toChromaticHypergraph := binarySoloHypergraph
  valAgent _ b := {v : Bool | v = b}
  valWorld _ := {e : BinarySoloEdge | e.isSolo = true}

section BinarySoloClaims

open ChromaticHypergraphModel

/-- Claim 1 of Example 11: at the top-left vertex $v = 0_a$ (`false`), $H, v \models_a 0_a$. -/
theorem binarySoloModel_satisfies_zero_a :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false (.var false) := by
  rw [satisfiesAgent_var]
  rfl

/-- Claim 2 of Example 11: $H, v \models_a \neg \mathsf{K}_a \mathsf{E}_b \mathsf{true}$. -/
theorem binarySoloModel_satisfies_neg_boxWorld_alive_b :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false
      (.neg (.boxWorld TwoAgent.a (.existsAgent TwoAgent.b .top))) := by
  simp only [satisfiesAgent_neg, satisfiesAgent_boxWorld, satisfiesWorld_existsAgent,
    satisfiesAgent_top, and_true, not_forall]
  exact ⟨.soloA false, rfl, by decide⟩

/-- Claim 3 of Example 11: $H, v \models_a \neg \mathsf{K}_a \mathsf{solo}$. -/
theorem binarySoloModel_satisfies_neg_boxWorld_solo :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false
      (.neg (.boxWorld TwoAgent.a (.var ()))) := by
  simp only [satisfiesAgent_neg, satisfiesAgent_boxWorld, satisfiesWorld_var, not_forall]
  exact ⟨.joint false false, rfl, by decide⟩

/-- Complement to Claim 3 of Example 11 ("does not know whether solo"):
$H, v \models_a \neg \mathsf{K}_a \neg \mathsf{solo}$. -/
theorem binarySoloModel_satisfies_neg_boxWorld_not_solo :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false
      (.neg (.boxWorld TwoAgent.a (.neg (.var ())))) := by
  simp only [satisfiesAgent_neg, satisfiesAgent_boxWorld, satisfiesWorld_neg,
    satisfiesWorld_var, not_forall, not_not]
  exact ⟨.soloA false, rfl, rfl⟩

/-- Claim 4 of Example 11: $H, v \models_a \widehat{\mathsf{K}}_a \mathsf{E}_b 1_b$. -/
theorem binarySoloModel_satisfies_diaWorld_existsAgent_one_b :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false
      (.diaWorld TwoAgent.a (.existsAgent TwoAgent.b (.var true))) := by
  simp only [satisfiesAgent_diaWorld, satisfiesWorld_existsAgent, satisfiesAgent_var]
  exact ⟨.joint false true, rfl, true, rfl, rfl⟩

/-- Claim 5 of Example 11:
$H, v \models_a \mathsf{K}_a(\neg \mathsf{solo} \Rightarrow \mathsf{E}_b(0_b \lor 1_b))$. -/
theorem binarySoloModel_satisfies_boxWorld_not_solo_imp_existsAgent_zero_or_one_b :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false
      (.boxWorld TwoAgent.a (.imp (.neg (.var ()))
        (.existsAgent TwoAgent.b (.disj (.var false) (.var true))))) := by
  rw [satisfiesAgent_boxWorld]
  intro e he
  simp only [satisfiesWorld_imp, satisfiesWorld_neg, satisfiesWorld_var,
    satisfiesWorld_existsAgent, satisfiesAgent_disj, satisfiesAgent_var]
  intro hnotSolo
  cases e with
  | soloA _ => exact False.elim (hnotSolo rfl)
  | soloB _ => cases he
  | joint _ vB =>
    refine ⟨vB, rfl, ?_⟩
    cases vB <;> decide

/-- Claim 6 of Example 11: $H, v \models_a \mathsf{K}_a \mathsf{A}_b(0_b \lor 1_b)$. -/
theorem binarySoloModel_satisfies_boxWorld_forallAgent_zero_or_one_b :
    binarySoloModel.satisfiesAgent (a := TwoAgent.a) false
      (.boxWorld TwoAgent.a (.forallAgent TwoAgent.b (.disj (.var false) (.var true)))) := by
  rw [satisfiesAgent_boxWorld]
  intro e _
  rw [satisfiesWorld_forallAgent]
  intro vB _
  rw [satisfiesAgent_disj, satisfiesAgent_var, satisfiesAgent_var]
  cases vB <;> decide

end BinarySoloClaims

end Papers.arxiv_2308_00477
