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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2309_05297.Ingredients

/-!
# Source Discrepancy Witnesses and Sharp Counterexamples

Formalizes concrete witnesses on canonical `SimpleGraph` and `Trigraph` carriers for the two
source discrepancies in Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with
6 vertices* (`arXiv:2309.05297`), under standard Lean axioms:

1. **Unbounded-order universal-vertex statement (`\label{ovcta}`, Section 3, lines 286–288)**:
   Proposition 3.2 states without an order restriction that every graph admitting a vertex adjacent
   to all other vertices has twin-width at most `2`. While removing a universal vertex `v` preserves
   exact twin-width (`twinWidth_eq_induce_compl_of_universal` in `Ingredients.lean`) — so the `≤ 2`
   bound holds whenever `Fintype.card V ≤ 6` (`universal_twinWidth_le_two_of_card_le_six`), covering
   every application in Section 4 — the unrestricted statement does not hold on larger graphs:
   `ovctaCounterexample` (`K₁` joined with the `3 × 3` rook graph `K₃ □ K₃`, on `10` vertices)
   is a finite connected simple graph with universal vertex `Sum.inl ()` and exact twin-width `4`
   (`ovctaCounterexample_twinWidth_eq_four`, `ovctaCounterexample_not_twinWidth_le_two`).

2. **Fourth diagram edge color in the worked 7-vertex contraction sequence (Section 2, line 234)**:
   After the first three contractions `(e, f)`, `(a, d)`, and `(b, ef)` of `exampleGraph7`, the
   fourth diagram draws the edge between `bef` and `g` in black (`\draw (a2) -- (a7);`). Because `b`
   is non-adjacent to `g` while `ef` is black-adjacent to `g` (`exampleGraph7Step2_adj_b_ef_g`), the
   contracted trigraph `exampleGraph7Step3` has a **red** edge and not a black edge between `bef`
   (index `1`) and `g` (index `3`) (`exampleGraph7Step3_red_bef_g`). Every vertex of
   `exampleGraph7Step3` nevertheless has red degree at most `2`
   (`exampleGraph7Step3_isRedDegBounded_two`), so the 6-step sequence remains a valid
   `2`-contraction sequence (`exampleGraph7_twinWidth_le_two`).
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

open SimpleGraph

/-! ### 1. Counterexample to the Unrestricted Universal-Vertex Bound -/

/-- The `10`-vertex simple graph obtained as the complete join of `completeGraph Unit` with the
`3 × 3` rook graph `completeGraph (Fin 3) □ completeGraph (Fin 3)`. -/
def ovctaCounterexample : SimpleGraph (Unit ⊕ (Fin 3 × Fin 3)) :=
  (SimpleGraph.completeGraph Unit).join
    (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 3))

/-- Definitional unfolding of `ovctaCounterexample`. -/
lemma ovctaCounterexample_def :
    ovctaCounterexample =
      (SimpleGraph.completeGraph Unit).join
        (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 3)) :=
  rfl

/-- The apex vertex `Sum.inl ()` is universal in `ovctaCounterexample`. -/
theorem ovctaCounterexample_isUniversal : ovctaCounterexample.IsUniversal (.inl ()) := by
  rintro (⟨⟩ | w) hne
  · exact absurd rfl hne
  · exact SimpleGraph.join_adj_inl_inr () w

/-- `ovctaCounterexample` admits a universal vertex in the `SimpleGraph.IsUniversal` sense. -/
theorem ovctaCounterexample_exists_isUniversal :
    ∃ v : Unit ⊕ (Fin 3 × Fin 3), ovctaCounterexample.IsUniversal v :=
  ⟨.inl (), ovctaCounterexample_isUniversal⟩

/-- Explicit adjacency-quantified witness that `ovctaCounterexample` has a vertex adjacent to every
other vertex. -/
theorem ovctaCounterexample_has_universal_vertex :
    ∃ v : Unit ⊕ (Fin 3 × Fin 3), ∀ x, x ≠ v → ovctaCounterexample.Adj v x :=
  ⟨.inl (), fun _ hx ↦ ovctaCounterexample_isUniversal hx.symm⟩

/-- `ovctaCounterexample` is a connected finite simple graph. -/
theorem ovctaCounterexample_connected : ovctaCounterexample.Connected :=
  SimpleGraph.Connected.of_isUniversal ovctaCounterexample_isUniversal

/-- Deleting the universal apex `Sum.inl ()` from `ovctaCounterexample` yields an induced subgraph
canonically isomorphic to `completeGraph (Fin 3) □ completeGraph (Fin 3)`. -/
def ovctaCounterexampleInduceComplIso :
    ovctaCounterexample.induce ({.inl ()}ᶜ : Set (Unit ⊕ (Fin 3 × Fin 3))) ≃g
      (SimpleGraph.completeGraph (Fin 3) □ SimpleGraph.completeGraph (Fin 3)) where
  toFun
    | ⟨.inl (), h⟩ => False.elim (h rfl)
    | ⟨.inr p, _⟩ => p
  invFun p := ⟨.inr p, Sum.inr_ne_inl⟩
  left_inv
    | ⟨.inl (), h⟩ => False.elim (h rfl)
    | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨⟩ | p, hp⟩
    · exact False.elim (hp rfl)
    · rcases y with ⟨⟨⟩ | q, hq⟩
      · exact False.elim (hq rfl)
      · exact Iff.rfl

@[simp]
theorem ovctaCounterexampleInduceComplIso_apply_inr (p : Fin 3 × Fin 3)
    (hp : (.inr p : Unit ⊕ (Fin 3 × Fin 3)) ∈ ({.inl ()}ᶜ : Set (Unit ⊕ (Fin 3 × Fin 3)))) :
    ovctaCounterexampleInduceComplIso ⟨.inr p, hp⟩ = p :=
  rfl

@[simp]
theorem ovctaCounterexampleInduceComplIso_symm_apply (p : Fin 3 × Fin 3) :
    ovctaCounterexampleInduceComplIso.symm p = ⟨.inr p, Sum.inr_ne_inl⟩ :=
  rfl

/-- Exact twin-width calculation: `ovctaCounterexample` has twin-width `4`. -/
theorem ovctaCounterexample_twinWidth_eq_four : ovctaCounterexample.trigraphTww = 4 := by
  have : Nonempty ↥({.inl ()}ᶜ : Set (Unit ⊕ (Fin 3 × Fin 3))) :=
    ⟨⟨.inr (0, 0), Sum.inr_ne_inl⟩⟩
  rw [twinWidth_eq_induce_compl_of_universal ovctaCounterexample_isUniversal,
    ovctaCounterexampleInduceComplIso.trigraphTww_eq]
  exact SimpleGraph.trigraphTww_boxProd_completeGraph_fin_three

/-- The twin-width of `ovctaCounterexample` strictly exceeds `2`. -/
theorem ovctaCounterexample_twinWidth_gt_two : 2 < ovctaCounterexample.trigraphTww := by
  rw [ovctaCounterexample_twinWidth_eq_four]
  omega

/-- `ovctaCounterexample` refutes the unrestricted upper bound `twinWidth ≤ 2` for graphs with a
universal vertex. -/
theorem ovctaCounterexample_not_twinWidth_le_two : ¬ ovctaCounterexample.trigraphTww ≤ 2 := by
  rw [ovctaCounterexample_twinWidth_eq_four]
  omega

/-- `ovctaCounterexample` does not admit a `2`-contraction sequence. -/
theorem ovctaCounterexample_not_hasTwinWidthLe_two : ¬ ovctaCounterexample.HasTrigraphTwwLe 2 := by
  rw [← SimpleGraph.trigraphTww_le_iff]
  exact ovctaCounterexample_not_twinWidth_le_two

/-- `ovctaCounterexample` does not even admit a `3`-contraction sequence. -/
theorem ovctaCounterexample_not_hasTwinWidthLe_three :
    ¬ ovctaCounterexample.HasTrigraphTwwLe 3 := by
  rw [← SimpleGraph.trigraphTww_le_iff, ovctaCounterexample_twinWidth_eq_four]
  omega

/-- Packaged refutation of the unrestricted universal-vertex twin-width bound across finite
nonempty simple graphs. -/
theorem not_forall_twinWidth_le_two_of_exists_isUniversal :
    ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (∃ v : V, G.IsUniversal v) → G.trigraphTww ≤ 2 := fun h ↦
  ovctaCounterexample_not_twinWidth_le_two
    (h (Unit ⊕ (Fin 3 × Fin 3)) ovctaCounterexample ovctaCounterexample_exists_isUniversal)

/-- Combined witness: `ovctaCounterexample` is a connected `10`-vertex simple graph admitting
universal vertex `Sum.inl ()` and having exact twin-width `4`. -/
theorem ovctaCounterexample_summary :
    Fintype.card (Unit ⊕ (Fin 3 × Fin 3)) = 10 ∧
      ovctaCounterexample.Connected ∧
      ovctaCounterexample.IsUniversal (.inl ()) ∧
      ovctaCounterexample.trigraphTww = 4 :=
  ⟨by decide, ovctaCounterexample_connected, ovctaCounterexample_isUniversal,
    ovctaCounterexample_twinWidth_eq_four⟩

/-! ### 2. Worked 7-Vertex Contraction Example: Third-Contraction Edge Color -/

/-- Trigraph on `Fin 6` (vertices `[a, b, c, d, ef, g]` at indices `0..5`) obtained from
`exampleGraph7.toTrigraph` by the first contraction `(4, 5)` = `(e, f)` of `exampleGraph7Steps`. -/
def exampleGraph7Step1 : Trigraph (Fin 6) :=
  exampleGraph7.toTrigraph.contractFin 4 5 (by decide)

lemma exampleGraph7Step1_def :
    exampleGraph7Step1 = exampleGraph7.toTrigraph.contractFin 4 5 (by decide) :=
  rfl

/-- Decidable black adjacency for `exampleGraph7Step1`. -/
instance instDecidableRelExampleGraph7Step1Adj : DecidableRel exampleGraph7Step1.Adj :=
  Trigraph.instDecidableRelContractFinAdj _ 4 5 _

/-- Decidable red adjacency for `exampleGraph7Step1`. -/
instance instDecidableRelExampleGraph7Step1Red : DecidableRel exampleGraph7Step1.Red :=
  Trigraph.instDecidableRelContractFinRed _ 4 5 _

/-- Trigraph on `Fin 5` (vertices `[ad, b, c, ef, g]` at indices `0..4`) obtained from
`exampleGraph7Step1` by the second contraction `(0, 3)` = `(a, d)` of `exampleGraph7Steps`. -/
def exampleGraph7Step2 : Trigraph (Fin 5) :=
  exampleGraph7Step1.contractFin 0 3 (by decide)

lemma exampleGraph7Step2_def :
    exampleGraph7Step2 = exampleGraph7Step1.contractFin 0 3 (by decide) :=
  rfl

/-- Decidable black adjacency for `exampleGraph7Step2`. -/
instance instDecidableRelExampleGraph7Step2Adj : DecidableRel exampleGraph7Step2.Adj :=
  Trigraph.instDecidableRelContractFinAdj _ 0 3 _

/-- Decidable red adjacency for `exampleGraph7Step2`. -/
instance instDecidableRelExampleGraph7Step2Red : DecidableRel exampleGraph7Step2.Red :=
  Trigraph.instDecidableRelContractFinRed _ 0 3 _

/-- Trigraph on `Fin 4` (vertices `[ad, bef, c, g]` at indices `0..3`) obtained from
`exampleGraph7Step2` by the third contraction `(1, 3)` = `(b, ef)` of `exampleGraph7Steps`. -/
def exampleGraph7Step3 : Trigraph (Fin 4) :=
  exampleGraph7Step2.contractFin 1 3 (by decide)

lemma exampleGraph7Step3_def :
    exampleGraph7Step3 = exampleGraph7Step2.contractFin 1 3 (by decide) :=
  rfl

/-- Decidable black adjacency for `exampleGraph7Step3`. -/
instance instDecidableRelExampleGraph7Step3Adj : DecidableRel exampleGraph7Step3.Adj :=
  Trigraph.instDecidableRelContractFinAdj _ 1 3 _

/-- Decidable red adjacency for `exampleGraph7Step3`. -/
instance instDecidableRelExampleGraph7Step3Red : DecidableRel exampleGraph7Step3.Red :=
  Trigraph.instDecidableRelContractFinRed _ 1 3 _

/-- Immediately prior to contracting `b` (index `1`) and `ef` (index `3`) in `exampleGraph7Step2`,
`b` has neither a black nor a red edge to `g` (index `4`), whereas `ef` has a black edge to `g`. -/
theorem exampleGraph7Step2_adj_b_ef_g :
    ¬ exampleGraph7Step2.Union 1 4 ∧ exampleGraph7Step2.Adj 3 4 := by
  decide

/-- After contracting `b` and `ef` into `bef` (index `1`) in `exampleGraph7Step3` (vertices
`[ad, bef, c, g]` at `0, 1, 2, 3`), the edge between `bef` (`1`) and `g` (`3`) is red and not
black. -/
theorem exampleGraph7Step3_red_bef_g :
    exampleGraph7Step3.Red 1 3 ∧ ¬ exampleGraph7Step3.Adj 1 3 := by
  decide

/-- Complete edge classification of `exampleGraph7Step3` on `[ad, bef, c, g]`: `(ad, bef)` and
`(bef, g)` are red, `(bef, c)` is black, and `(ad, c)`, `(ad, g)`, `(c, g)` are non-edges. -/
theorem exampleGraph7Step3_edges :
    exampleGraph7Step3.Red 0 1 ∧ exampleGraph7Step3.Adj 1 2 ∧ exampleGraph7Step3.Red 1 3 ∧
      ¬ exampleGraph7Step3.Union 0 2 ∧ ¬ exampleGraph7Step3.Union 0 3 ∧
      ¬ exampleGraph7Step3.Union 2 3 := by
  decide

/-- Even with `(bef, g)` colored red, every vertex of `exampleGraph7Step3` has red degree at most
`2` (`bef` is incident to the two red edges `(ad, bef)` and `(bef, g)`). -/
theorem exampleGraph7Step3_isRedDegBounded_two : exampleGraph7Step3.IsRedDegBounded 2 := by
  decide

/-- The remaining three steps `[(0, 3), (1, 2), (0, 1)]` of `exampleGraph7Steps` complete a valid
`2`-contraction sequence from `exampleGraph7Step3`, confirming `exampleGraph7.trigraphTww ≤ 2`. -/
theorem exampleGraph7Step3_hasContractionSeq_two : exampleGraph7Step3.HasContractionSeq 2 :=
  Trigraph.hasContractionSeq_of_checkFinSeq
    (by decide : Trigraph.checkFinSeq exampleGraph7Step3 2 [(0, 3), (1, 2), (0, 1)] = true)

end Papers.arxiv_2309_05297
