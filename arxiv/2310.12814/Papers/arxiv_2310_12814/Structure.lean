module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Satyam Guragain, Ravi
   Srivastava, "On Spectrum of Neighbourhood Corona Product of Signed Graphs", arXiv:2310.12814v1,
   https://arxiv.org/abs/2310.12814v1, DOI: https://doi.org/10.1007/978-981-97-6798-4_7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12814.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Structural Properties, Edge/Triad Counts, and Balancedness of Neighbourhood Corona Products

This module formalizes Section 2 and Subsection 2.1 of Bishal Sonar, Satyam Guragain, and Ravi
Srivastava, *On Spectrum of Neighbourhood Corona Product of Signed Graphs* (`arXiv:2310.12814v1`).

## Main declarations

* Node, mark, and edge counts: `card_nbhdCorona_vertex`, `posMarkCount`, `negMarkCount`,
  `posMarkDegSum`, `negMarkDegSum`, `posEdgeCount`, `card_edgeFinset_nbhdCorona`,
  `posEdgeCount_nbhdCorona`, `negEdgeCount_nbhdCorona`
* Triads and common-neighbor weights: `triadNegCount`, `triadCount`, `totalTriads`,
  `markedEdgeCount`, `markedEdgeCommonWeight`, `totalEdgeCommonWeight`,
  `triadCount_nbhdCorona_zero`, `triadCount_nbhdCorona_one`, `triadCount_nbhdCorona_two`,
  `triadCount_nbhdCorona_three`, `totalTriads_nbhdCorona`
* Balancedness and counterexample: `not_isBalanced_nbhdCorona_of_left`,
  `not_isBalanced_nbhdCorona_of_right`, `HasForbiddenBalancedEdge`,
  `isMarkConsistent_iff_not_hasForbiddenBalancedEdge`, `isBalanced_nbhdCorona_of_isMarkConsistent`,
  `isBalanced_nbhdCorona_iff`, `allNegSig`, `cycleFourCounterexample_isBalanced_nbhdCorona`

## Source correspondence

Section 2 and Subsection 2.1 of `arXiv:2310.12814v1`.

## Formalization Notes

In Subsection 2.1 of `arXiv:2310.12814v1`, the sufficiency claim for unbalance via forbidden edges
of types (i)–(iii) fails as stated: (1) if $G_1 = \bot$, no cross edges exist regardless of
forbidden edges in $\Gamma_2$; (2) even for connected regular balanced graphs with canonical
markings, $(C_4, -, +1) * (K_2, +, +1)$ is balanced despite type-(ii) edges in $C_4$
(`cycleFourCounterexample_isBalanced_nbhdCorona`). The sharp criteria are in
`isBalanced_nbhdCorona_iff`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2310_12814

/-! ### 1. Node, Marking, and Signed Edge Statistics -/

section NodeAndEdgeStats

/-- Number of vertices in the neighbourhood corona product `G₁ * G₂` on `V₁ ⊕ (V₂ × V₁)`. -/
theorem card_nbhdCorona_vertex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] :
    Fintype.card (V₁ ⊕ (V₂ × V₁)) = Fintype.card V₁ * (1 + Fintype.card V₂) := by
  simp only [Fintype.card_sum, Fintype.card_prod]; ring

/-- Count `N⁺` of positively marked vertices under `μ : V → ℤˣ`. -/
def posMarkCount {V : Type*} [Fintype V] (μ : V → ℤˣ) : ℕ :=
  (Finset.univ.filter fun v ↦ μ v = 1).card

/-- Definitional expansion of `posMarkCount`. -/
theorem posMarkCount_def {V : Type*} [Fintype V] (μ : V → ℤˣ) :
    posMarkCount μ = (Finset.univ.filter fun v ↦ μ v = 1).card := rfl

/-- Count `N⁻` of negatively marked vertices under `μ : V → ℤˣ`. -/
def negMarkCount {V : Type*} [Fintype V] (μ : V → ℤˣ) : ℕ :=
  (Finset.univ.filter fun v ↦ μ v = -1).card

/-- Definitional expansion of `negMarkCount`. -/
theorem negMarkCount_def {V : Type*} [Fintype V] (μ : V → ℤˣ) :
    negMarkCount μ = (Finset.univ.filter fun v ↦ μ v = -1).card := rfl

private lemma filter_ne_one_eq_neg_one {α : Type*} (s : Finset α) (f : α → ℤˣ) :
    (s.filter fun x ↦ ¬ f x = 1) = s.filter fun x ↦ f x = -1 := by
  ext x; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
  · rcases Int.units_eq_one_or (f x) with h1 | h1
    · exact absurd h1 h
    · exact h1
  · simp [h]

/-- The positive and negative vertex-mark counts sum to `Fintype.card V`. -/
theorem posMarkCount_add_negMarkCount {V : Type*} [Fintype V] (μ : V → ℤˣ) :
    posMarkCount μ + negMarkCount μ = Fintype.card V := by
  rw [posMarkCount_def, negMarkCount_def, ← filter_ne_one_eq_neg_one,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Degree sum `B⁺` of positively marked vertices in `G` under `μ : V → ℤˣ`. -/
def posMarkDegSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℤˣ) : ℕ := ∑ v ∈ Finset.univ.filter (fun v ↦ μ v = 1), G.degree v

/-- Definitional expansion of `posMarkDegSum`. -/
theorem posMarkDegSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℤˣ) :
    posMarkDegSum G μ = ∑ v ∈ Finset.univ.filter (fun v ↦ μ v = 1), G.degree v := rfl

/-- Degree sum `B⁻` of negatively marked vertices in `G` under `μ : V → ℤˣ`. -/
def negMarkDegSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℤˣ) : ℕ := ∑ v ∈ Finset.univ.filter (fun v ↦ μ v = -1), G.degree v

/-- Definitional expansion of `negMarkDegSum`. -/
theorem negMarkDegSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : V → ℤˣ) :
    negMarkDegSum G μ = ∑ v ∈ Finset.univ.filter (fun v ↦ μ v = -1), G.degree v := rfl

/-- The positive and negative mark degree sums add up to `2 * G.edgeFinset.card`. -/
theorem posMarkDegSum_add_negMarkDegSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V → ℤˣ) :
    posMarkDegSum G μ + negMarkDegSum G μ = 2 * G.edgeFinset.card := by
  rw [posMarkDegSum_def, negMarkDegSum_def, ← filter_ne_one_eq_neg_one,
    Finset.sum_filter_add_sum_filter_not, G.sum_degrees_eq_twice_card_edges]

/-- The finset of positive edges of a finite signed graph `(G, σ)`. -/
def posEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = 1).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `posEdgeFinset`. -/
theorem posEdgeFinset_def {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : posEdgeFinset σ =
      (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = 1).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Membership characterization for `posEdgeFinset`. -/
@[simp, grind =]
theorem mem_posEdgeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {e : Sym2 V} :
    e ∈ posEdgeFinset σ ↔ ∃ h : e ∈ G.edgeSet, σ ⟨e, h⟩ = 1 := by
  simp only [posEdgeFinset_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, SimpleGraph.mem_edgeFinset]
  exact ⟨fun ⟨a, ha, hσ, hae⟩ ↦ hae ▸ ⟨ha, hσ⟩, fun ⟨he, hσ⟩ ↦ ⟨e, he, hσ, rfl⟩⟩

/-- Displayed-pair membership in `posEdgeFinset`. -/
theorem sym2_mem_posEdgeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {u v : V} :
    s(u, v) ∈ posEdgeFinset σ ↔ ∃ h : G.Adj u v, σ.get u v h = 1 := by
  simp only [mem_posEdgeFinset_iff, SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.get_eq]

/-- The number of positive edges in a finite signed graph `(G, σ)`. -/
def posEdgeCount {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : ℕ := (posEdgeFinset σ).card

/-- Definitional expansion of `posEdgeCount`. -/
theorem posEdgeCount_def {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : posEdgeCount σ = (posEdgeFinset σ).card := rfl

/-- The positive and negative edge counts of `(G, σ)` sum to `G.edgeFinset.card`. -/
theorem posEdgeCount_add_negEdgeCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    posEdgeCount σ + SimpleGraph.negEdgeCount σ = G.edgeFinset.card := by
  rw [posEdgeCount_def, posEdgeFinset_def, SimpleGraph.negEdgeCount_def,
    SimpleGraph.negEdgeFinset_def, Finset.card_map, Finset.card_map,
    ← filter_ne_one_eq_neg_one, Finset.card_filter_add_card_filter_not, Finset.card_attach]

end NodeAndEdgeStats

/-! ### 2. Edge-Count Formulas for `nbhdCoronaGraph` -/

section EdgeStatsNbhdCorona

private def signEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (p : ℤˣ) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = p).map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_signEdgeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {p : ℤˣ} {e : Sym2 V} :
    e ∈ signEdgeFinset σ p ↔ ∃ h : e ∈ G.edgeSet, σ ⟨e, h⟩ = p := by
  simp only [signEdgeFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, SimpleGraph.mem_edgeFinset]
  exact ⟨fun ⟨a, ha, hσ, hae⟩ ↦ hae ▸ ⟨ha, hσ⟩, fun ⟨he, hσ⟩ ↦ ⟨e, he, hσ, rfl⟩⟩

private lemma sym2_mem_signEdgeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {p : ℤˣ} {u v : V} :
    s(u, v) ∈ signEdgeFinset σ p ↔ ∃ h : G.Adj u v, σ.get u v h = p := by
  simp only [mem_signEdgeFinset_iff, SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.get_eq]

private lemma card_signEdgeFinset_neg {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    (signEdgeFinset σ (-1)).card = SimpleGraph.negEdgeCount σ := rfl

private lemma inrEdge_injective (V₁ V₂ : Type*) : Function.Injective
    (fun p : V₁ × Sym2 V₂ ↦ p.2.map fun v ↦ (Sum.inr (v, p.1) : V₁ ⊕ (V₂ × V₁))) := by
  rintro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ h; induction e₁ using Sym2.ind; induction e₂ using Sym2.ind
  simp only [Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ <;> [rfl; rw [Sym2.eq_swap]]

private lemma crossEdge_injective (V₁ V₂ : Type*) : Function.Injective
    (fun p : (V₁ × V₁) × V₂ ↦ s((Sum.inl p.1.1 : V₁ ⊕ V₂ × V₁), Sum.inr (p.2, p.1.2))) := by
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; simp only [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> [cases h1; cases h1]; cases h2; rfl

private lemma card_filter_adj_mark {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : V → ℤˣ) (q : ℤˣ) :
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ μ p.1 = q).card =
      ∑ u ∈ Finset.univ.filter (fun u ↦ μ u = q), G.degree u := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with hu
  · rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]; congr 1; ext i; simp [hu]
  · simp [hu]

private lemma card_adj_pairs {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).card = 2 * G.edgeFinset.card := by
  classical
  have h := card_filter_adj_mark G (fun _ ↦ 1) 1
  simp only [and_true, Finset.filter_true] at h; rw [h, G.sum_degrees_eq_twice_card_edges]

private lemma card_filter_nbhdCorona_edgeFinset {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (P : Sym2 (V₁ ⊕ (V₂ × V₁)) → Prop) [DecidablePred P] :
    ((nbhdCoronaGraph G₁ G₂).edgeFinset.filter P).card =
      (G₁.edgeFinset.filter fun e ↦ P (e.map Sum.inl)).card +
      ((Finset.univ ×ˢ G₂.edgeFinset).filter fun q : V₁ × Sym2 V₂ ↦
        P (q.2.map fun v ↦ Sum.inr (v, q.1))).card +
      (((Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2) ×ˢ (Finset.univ : Finset V₂)).filter
        fun q : (V₁ × V₁) × V₂ ↦ P s(Sum.inl q.1.1, Sum.inr (q.2, q.1.2))).card := by
  classical
  let inlE : Sym2 V₁ ↪ Sym2 (V₁ ⊕ (V₂ × V₁)) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let inrE : V₁ × Sym2 V₂ ↪ Sym2 (V₁ ⊕ (V₂ × V₁)) :=
    ⟨fun q ↦ q.2.map fun v ↦ Sum.inr (v, q.1), inrEdge_injective V₁ V₂⟩
  let crossE : (V₁ × V₁) × V₂ ↪ Sym2 (V₁ ⊕ (V₂ × V₁)) :=
    ⟨fun q ↦ s(Sum.inl q.1.1, Sum.inr (q.2, q.1.2)), crossEdge_injective V₁ V₂⟩
  let E₁ := G₁.edgeFinset.map inlE; let E₂ := (Finset.univ ×ˢ G₂.edgeFinset).map inrE
  let E₃ := ((Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2) ×ˢ Finset.univ).map crossE
  have hpart : (nbhdCoronaGraph G₁ G₂).edgeFinset = E₁ ∪ E₂ ∪ E₃ := by
    ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, Finset.mem_map,
      Finset.mem_product, Finset.mem_univ, Finset.mem_filter, and_true, true_and,
      inlE, inrE, crossE, Function.Embedding.coeFn_mk, E₁, E₂, E₃]
    constructor
    · induction e using Sym2.ind with | _ x y =>
      intro h; rw [SimpleGraph.mem_edgeSet] at h
      rcases x with u₁ | ⟨v₁, i₁⟩ <;> rcases y with u₂ | ⟨v₂, i₂⟩
      · exact Or.inl (Or.inl ⟨s(u₁, u₂), h, rfl⟩)
      · exact Or.inr ⟨((u₁, i₂), v₂), h, rfl⟩
      · exact Or.inr ⟨((u₂, i₁), v₁), h.symm, Sym2.eq_swap⟩
      · obtain ⟨hi, hv⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp h; dsimp only at hi hv
        exact Or.inl (Or.inr ⟨(i₁, s(v₁, v₂)), hv, by simp [hi]⟩)
    · rintro ((⟨e', he', rfl⟩ | ⟨⟨i, e'⟩, he', rfl⟩) | ⟨⟨⟨u, i⟩, v⟩, h, rfl⟩)
      · induction e' using Sym2.ind; exact he'
      · induction e' using Sym2.ind; exact ⟨rfl, he'⟩
      · exact h
  have hd₁₂ : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_map.mp h1 with ⟨e₁, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨⟨_, e₂⟩, _, h⟩
    induction e₁ using Sym2.ind; induction e₂ using Sym2.ind; simp [inlE, inrE] at h
  have hd₁₃ : Disjoint E₁ E₃ := Finset.disjoint_left.mpr fun _ h1 h3 ↦ by
    rcases Finset.mem_map.mp h1 with ⟨e₁, _, rfl⟩; rcases Finset.mem_map.mp h3 with ⟨_, _, h⟩
    induction e₁ using Sym2.ind; simp [inlE, crossE] at h
  have hd₂₃ : Disjoint E₂ E₃ := Finset.disjoint_left.mpr fun _ h2 h3 ↦ by
    rcases Finset.mem_map.mp h2 with ⟨⟨_, e₂⟩, _, rfl⟩; rcases Finset.mem_map.mp h3 with ⟨_, _, h⟩
    induction e₂ using Sym2.ind; simp [inrE, crossE] at h
  rw [hpart, Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hd₁₃.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _), hd₂₃.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)⟩),
    Finset.card_union_of_disjoint (hd₁₂.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
  simp only [E₁, E₂, E₃, Finset.filter_map, Finset.card_map]; rfl

/-- Total number of edges in `nbhdCoronaGraph G₁ G₂`. -/
theorem card_edgeFinset_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj] :
    (nbhdCoronaGraph G₁ G₂).edgeFinset.card =
      G₁.edgeFinset.card + Fintype.card V₁ * G₂.edgeFinset.card +
        2 * Fintype.card V₂ * G₁.edgeFinset.card := by
  classical
  have h := card_filter_nbhdCorona_edgeFinset G₁ G₂ (fun _ ↦ True)
  simp only [Finset.filter_true, Finset.card_product, Finset.card_univ, card_adj_pairs] at h
  linarith

private lemma card_signEdgeFinset_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (p : ℤˣ) :
    (signEdgeFinset (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) p).card =
      (signEdgeFinset σ₁ p).card + Fintype.card V₁ * (signEdgeFinset σ₂ p).card +
        posMarkDegSum G₁ μ₁ * (Finset.univ.filter fun v ↦ μ₂ v = p).card +
        negMarkDegSum G₁ μ₁ * (Finset.univ.filter fun v ↦ μ₂ v = -p).card := by
  classical
  let σ := nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂
  rw [show signEdgeFinset σ p = (nbhdCoronaGraph G₁ G₂).edgeFinset.filter (· ∈ signEdgeFinset σ p)
      from by ext e; simp only [Finset.mem_filter, mem_signEdgeFinset_iff,
        SimpleGraph.mem_edgeFinset]; exact ⟨fun ⟨h, hp⟩ ↦ ⟨h, h, hp⟩, fun ⟨_, h, hp⟩ ↦ ⟨h, hp⟩⟩,
    card_filter_nbhdCorona_edgeFinset,
    show (G₁.edgeFinset.filter fun e ↦ e.map Sum.inl ∈ signEdgeFinset σ p) = signEdgeFinset σ₁ p
      from by
        ext e; induction e using Sym2.ind
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.map_mk, sym2_mem_signEdgeFinset_iff]
        exact ⟨fun ⟨_, h, hp⟩ ↦ ⟨(nbhdCoronaGraph_adj_inl_inl G₁ G₂ _ _).mp h, by
          rwa [← nbhdCoronaSig_get_inl_inl G₁ G₂ σ₁ σ₂ μ₁ μ₂ h]⟩, fun ⟨h, hp⟩ ↦ ⟨h, h, by
          rwa [nbhdCoronaSig_get_inl_inl G₁ G₂ σ₁ σ₂ μ₁ μ₂ h]⟩⟩,
    show ((Finset.univ ×ˢ G₂.edgeFinset).filter fun q : V₁ × Sym2 V₂ ↦
          q.2.map (fun v ↦ Sum.inr (v, q.1)) ∈ signEdgeFinset σ p) =
        Finset.univ ×ˢ signEdgeFinset σ₂ p from by
      ext ⟨i, e⟩; induction e using Sym2.ind with | _ v₁ v₂ =>
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.map_mk,
        sym2_mem_signEdgeFinset_iff]
      refine ⟨fun ⟨_, h, hp⟩ ↦ ⟨((nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp h).2, by
        rwa [← nbhdCoronaSig_get_inr_inr G₁ G₂ σ₁ σ₂ μ₁ μ₂ h]⟩, fun ⟨h, hp⟩ ↦ ?_⟩
      have hadj : (nbhdCoronaGraph G₁ G₂).Adj (.inr (v₁, i)) (.inr (v₂, i)) := ⟨rfl, h⟩
      exact ⟨h, hadj, by rwa [nbhdCoronaSig_get_inr_inr G₁ G₂ σ₁ σ₂ μ₁ μ₂ hadj]⟩,
    show (((Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2) ×ˢ
          (Finset.univ : Finset V₂)).filter fun q : (V₁ × V₁) × V₂ ↦
          s(Sum.inl q.1.1, Sum.inr (q.2, q.1.2)) ∈ signEdgeFinset σ p) =
        ((Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2 ∧ μ₁ q.1 = 1) ×ˢ
          (Finset.univ.filter fun v ↦ μ₂ v = p)) ∪
        ((Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2 ∧ μ₁ q.1 = -1) ×ˢ
          (Finset.univ.filter fun v ↦ μ₂ v = -p)) from by
      ext ⟨⟨u, i⟩, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        and_true, Finset.mem_union, sym2_mem_signEdgeFinset_iff, nbhdCoronaGraph_adj_inl_inr]
      constructor
      · rintro ⟨hui, _, hp⟩; rw [nbhdCoronaSig_get_inl_inr] at hp
        rcases Int.units_eq_one_or (μ₁ u) with hu | hu
        · exact Or.inl ⟨⟨hui, hu⟩, by simpa [hu] using hp⟩
        · refine Or.inr ⟨⟨hui, hu⟩, ?_⟩
          have hp' : -μ₂ v = p := by simpa [hu] using hp
          rw [← neg_neg (μ₂ v), hp']
      · rintro (⟨⟨hui, hu⟩, hv⟩ | ⟨⟨hui, hu⟩, hv⟩)
        · exact ⟨hui, hui, by rw [nbhdCoronaSig_get_inl_inr, hu, one_mul, hv]⟩
        · exact ⟨hui, hui, by rw [nbhdCoronaSig_get_inl_inr, hu, hv]; simp⟩,
    Finset.card_product, Finset.card_univ, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      fun _ h₁' h₂' ↦ by simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at h₁' h₂'; exact absurd (h₁'.1.2.symm.trans h₂'.1.2) (by decide)),
    Finset.card_product, Finset.card_product, card_filter_adj_mark, card_filter_adj_mark,
    ← posMarkDegSum_def, ← negMarkDegSum_def]; ring

/-- Positive edge count of the neighbourhood corona product `Γ₁ * Γ₂`. -/
theorem posEdgeCount_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    posEdgeCount (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) =
      posEdgeCount σ₁ + Fintype.card V₁ * posEdgeCount σ₂ +
        posMarkDegSum G₁ μ₁ * posMarkCount μ₂ + negMarkDegSum G₁ μ₁ * negMarkCount μ₂ :=
  card_signEdgeFinset_nbhdCorona G₁ G₂ σ₁ σ₂ μ₁ μ₂ 1

/-- Negative edge count of the neighbourhood corona product `Γ₁ * Γ₂`. -/
theorem negEdgeCount_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    SimpleGraph.negEdgeCount (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) =
      SimpleGraph.negEdgeCount σ₁ + Fintype.card V₁ * SimpleGraph.negEdgeCount σ₂ +
        posMarkDegSum G₁ μ₁ * negMarkCount μ₂ + negMarkDegSum G₁ μ₁ * posMarkCount μ₂ := by
  have h := card_signEdgeFinset_nbhdCorona G₁ G₂ σ₁ σ₂ μ₁ μ₂ (-1)
  simp only [neg_neg] at h
  rw [card_signEdgeFinset_neg (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂),
    card_signEdgeFinset_neg σ₁, card_signEdgeFinset_neg σ₂] at h; exact h

end EdgeStatsNbhdCorona

/-! ### 3. Triad Statistics and Marked Edge Common-Neighbor Weights -/

section TriadStats

/-- Number of negative edges of `(G, σ)` whose endpoints both belong to `t : Finset V`. -/
def triadNegCount {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (t : Finset V) : ℕ :=
  (SimpleGraph.negEdgeFinset σ ∩ t.sym2).card

/-- Definitional expansion of `triadNegCount`. -/
theorem triadNegCount_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (t : Finset V) :
    triadNegCount σ t = (SimpleGraph.negEdgeFinset σ ∩ t.sym2).card := rfl

/-- Number `T_k` of 3-cliques (triads) in `(G, σ)` containing exactly `k` negative edges. -/
def triadCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (k : ℕ) : ℕ :=
  ((G.cliqueFinset 3).filter fun t ↦ triadNegCount σ t = k).card

/-- Definitional expansion of `triadCount`. -/
theorem triadCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (k : ℕ) :
    triadCount G σ k = ((G.cliqueFinset 3).filter fun t ↦ triadNegCount σ t = k).card := rfl

/-- Total number `T(G)` of 3-cliques (triads) in `G`. -/
def totalTriads {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ := (G.cliqueFinset 3).card

/-- Definitional expansion of `totalTriads`. -/
theorem totalTriads_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : totalTriads G = (G.cliqueFinset 3).card := rfl

private lemma card_filter_triple {α : Type*} [DecidableEq α] (x y z : α) (P : α → Prop)
    [DecidablePred P] (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (({x, y, z} : Finset α).filter P).card =
      (if P x then 1 else 0) + (if P y then 1 else 0) + (if P z then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases px : P x <;> by_cases py : P y <;> by_cases pz : P z <;> simp [px, py, pz, hxy, hxz, hyz]

private lemma triadNegCount_triple {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    triadNegCount σ {a, b, c} =
      (if σ.get a b hab = -1 then 1 else 0) + (if σ.get a c hac = -1 then 1 else 0) +
      (if σ.get b c hbc = -1 then 1 else 0) := by
  classical
  have hs1 : s(a, b) ≠ s(a, c) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hbc.ne rfl; exact hab.ne rfl]
  have hs2 : s(a, b) ≠ s(b, c) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> [exact hab.ne rfl; exact hac.ne rfl]
  have hs3 : s(a, c) ≠ s(b, c) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> [exact hab.ne rfl; exact hbc.ne rfl]
  have hinter : SimpleGraph.negEdgeFinset σ ∩ ({a, b, c} : Finset V).sym2 =
      ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).filter (· ∈ SimpleGraph.negEdgeFinset σ) := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_inter, SimpleGraph.sym2_mem_negEdgeFinset_iff, Finset.mk_mem_sym2_iff,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Sym2.eq_iff]
    refine ⟨fun ⟨⟨hxy, hσ⟩, hx, hy⟩ ↦ ⟨?_, hxy, hσ⟩, fun ⟨hm, hxy, hσ⟩ ↦ ⟨⟨hxy, hσ⟩, ?_⟩⟩
    · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy.ne rfl).elim | simp
    · rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hmem (u v : V) (huv : G.Adj u v) : (s(u, v) ∈ SimpleGraph.negEdgeFinset σ) ↔
      σ.get u v huv = -1 := (SimpleGraph.sym2_mem_negEdgeFinset_iff).trans
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨huv, h⟩⟩
  rw [triadNegCount_def, hinter, card_filter_triple _ _ _ _ hs1 hs2 hs3]
  simp only [hmem a b hab, hmem a c hac, hmem b c hbc]

/-- Every 3-clique has at most 3 negative edges. -/
theorem triadNegCount_le_three {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) {t : Finset V} (ht : G.IsNClique 3 t) :
    triadNegCount σ t ≤ 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  rw [triadNegCount_triple σ hab hac hbc]; split_ifs <;> omega

/-- The triad counts `T₀ + T₁ + T₂ + T₃` sum to the total number of triads `T(G)`. -/
theorem sum_triadCount_eq_totalTriads {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    triadCount G σ 0 + triadCount G σ 1 + triadCount G σ 2 + triadCount G σ 3 =
      totalTriads G := by
  rw [triadCount_def, triadCount_def, triadCount_def, triadCount_def, totalTriads_def]
  let F (k : ℕ) := (G.cliqueFinset 3).filter fun t ↦ triadNegCount σ t = k
  have hd {i j : ℕ} (hij : i ≠ j) : Disjoint (F i) (F j) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_rhs => rw [show G.cliqueFinset 3 = F 0 ∪ F 1 ∪ F 2 ∪ F 3 from by
    ext t; simp only [F, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨fun ht ↦ ?_, fun h ↦ by rcases h with ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) | ⟨ht, _⟩ <;>
      exact ht⟩
    have hle := triadNegCount_le_three σ ht
    rcases (by omega : triadNegCount σ t = 0 ∨ triadNegCount σ t = 1 ∨
        triadNegCount σ t = 2 ∨ triadNegCount σ t = 3) with h | h | h | h <;>
      [exact .inl (.inl (.inl ⟨ht, h⟩)); exact .inl (.inl (.inr ⟨ht, h⟩));
       exact .inl (.inr ⟨ht, h⟩); exact .inr ⟨ht, h⟩]]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd (by decide), hd (by decide)⟩, hd (by decide)⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd (by decide), hd (by decide)⟩),
    Finset.card_union_of_disjoint (hd (by decide))]

/-- Finset of edges of `G` with sign `p` whose unordered endpoint marks equal `s(q₁, q₂)`. -/
def markedEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e ↦
      σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = p ∧ e.1.map μ = s(q₁, q₂)).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `markedEdgeFinset`. -/
theorem markedEdgeFinset_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) :
    markedEdgeFinset G σ μ p q₁ q₂ =
      (G.edgeFinset.attach.filter fun e ↦
          σ ⟨e.1, G.mem_edgeFinset.mp e.2⟩ = p ∧ e.1.map μ = s(q₁, q₂)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Membership characterization for `markedEdgeFinset`. -/
@[simp, grind =]
theorem mem_markedEdgeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {μ : V → ℤˣ} {p q₁ q₂ : ℤˣ} {e : Sym2 V} :
    e ∈ markedEdgeFinset G σ μ p q₁ q₂ ↔
      ∃ h : e ∈ G.edgeSet, σ ⟨e, h⟩ = p ∧ e.map μ = s(q₁, q₂) := by
  simp only [markedEdgeFinset_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
    true_and, Function.Embedding.coeFn_mk, Subtype.exists, SimpleGraph.mem_edgeFinset]
  exact ⟨fun ⟨a, ha, hσ, hae⟩ ↦ hae ▸ ⟨ha, hσ⟩, fun ⟨he, hσ⟩ ↦ ⟨e, he, hσ, rfl⟩⟩

/-- Displayed-pair membership in `markedEdgeFinset`. -/
theorem sym2_mem_markedEdgeFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {μ : V → ℤˣ} {p q₁ q₂ : ℤˣ} {u v : V} :
    s(u, v) ∈ markedEdgeFinset G σ μ p q₁ q₂ ↔
      ∃ h : G.Adj u v, σ.get u v h = p ∧ s(μ u, μ v) = s(q₁, q₂) := by
  simp only [mem_markedEdgeFinset_iff, SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.get_eq,
    Sym2.map_mk]

/-- Symmetry of `markedEdgeFinset` in the endpoint mark pair `q₁, q₂`. -/
theorem markedEdgeFinset_comm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) :
    markedEdgeFinset G σ μ p q₁ q₂ = markedEdgeFinset G σ μ p q₂ q₁ := by
  simp only [markedEdgeFinset_def, Sym2.eq_swap]

/-- Count `|E^p|^{q₁, q₂}` of edges of `G` with sign `p` and endpoint marks `s(q₁, q₂)`. -/
def markedEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) : ℕ :=
  (markedEdgeFinset G σ μ p q₁ q₂).card

/-- Definitional expansion of `markedEdgeCount`. -/
theorem markedEdgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) :
    markedEdgeCount G σ μ p q₁ q₂ = (markedEdgeFinset G σ μ p q₁ q₂).card := rfl

/-- Symmetry of `markedEdgeCount` in the endpoint mark pair `q₁, q₂`. -/
theorem markedEdgeCount_comm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) :
    markedEdgeCount G σ μ p q₁ q₂ = markedEdgeCount G σ μ p q₂ q₁ := by
  rw [markedEdgeCount_def, markedEdgeCount_def, markedEdgeFinset_comm]

private lemma markedEdgeFinset_partition_aux {V : Type*} [Fintype V] [DecidableEq (Sym2 V)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p : ℤˣ) :
    signEdgeFinset σ p = markedEdgeFinset G σ μ p 1 1 ∪ markedEdgeFinset G σ μ p 1 (-1) ∪
        markedEdgeFinset G σ μ p (-1) (-1) ∧
    Disjoint (markedEdgeFinset G σ μ p 1 1) (markedEdgeFinset G σ μ p 1 (-1)) ∧
    Disjoint (markedEdgeFinset G σ μ p 1 1 ∪ markedEdgeFinset G σ μ p 1 (-1))
      (markedEdgeFinset G σ μ p (-1) (-1)) := by
  have hunion : signEdgeFinset σ p = markedEdgeFinset G σ μ p 1 1 ∪
      markedEdgeFinset G σ μ p 1 (-1) ∪ markedEdgeFinset G σ μ p (-1) (-1) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, sym2_mem_signEdgeFinset_iff, sym2_mem_markedEdgeFinset_iff]
    refine ⟨fun ⟨h, hp⟩ ↦ ?_, fun h ↦ by rcases h with (⟨h, hp, _⟩ | ⟨h, hp, _⟩) | ⟨h, hp, _⟩ <;>
      exact ⟨h, hp⟩⟩
    rcases Int.units_eq_one_or (μ u) with hu | hu <;>
      rcases Int.units_eq_one_or (μ v) with hv | hv
    · exact .inl (.inl ⟨h, hp, by simp [hu, hv]⟩)
    · exact .inl (.inr ⟨h, hp, by simp [hu, hv]⟩)
    · exact .inl (.inr ⟨h, hp, by simp [hu, hv, Sym2.eq_swap]⟩)
    · exact .inr ⟨h, hp, by simp [hu, hv]⟩
  have hd {a₁ b₁ a₂ b₂ : ℤˣ} (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
      Disjoint (markedEdgeFinset G σ μ p a₁ b₁) (markedEdgeFinset G σ μ p a₂ b₂) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne
      ((mem_markedEdgeFinset_iff.mp h1).choose_spec.2.symm.trans
        (mem_markedEdgeFinset_iff.mp h2).choose_spec.2)
  exact ⟨hunion, hd (by decide), Finset.disjoint_union_left.mpr ⟨hd (by decide), hd (by decide)⟩⟩

/-- Partition of positive edges by unordered endpoint mark pairs `++`, `+-`, `--`. -/
theorem markedEdgeCount_sum_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) :
    markedEdgeCount G σ μ 1 1 1 + markedEdgeCount G σ μ 1 1 (-1) +
        markedEdgeCount G σ μ 1 (-1) (-1) = posEdgeCount σ := by
  classical
  obtain ⟨hunion, hd12, hd12_3⟩ := markedEdgeFinset_partition_aux G σ μ 1
  rw [posEdgeCount_def, show posEdgeFinset σ = signEdgeFinset σ 1 from rfl, hunion,
    Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]; rfl

/-- Partition of negative edges by unordered endpoint mark pairs `++`, `+-`, `--`. -/
theorem markedEdgeCount_sum_neg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) :
    markedEdgeCount G σ μ (-1) 1 1 + markedEdgeCount G σ μ (-1) 1 (-1) +
        markedEdgeCount G σ μ (-1) (-1) (-1) = SimpleGraph.negEdgeCount σ := by
  classical
  obtain ⟨hunion, hd12, hd12_3⟩ := markedEdgeFinset_partition_aux G σ μ (-1)
  rw [SimpleGraph.negEdgeCount_def, show SimpleGraph.negEdgeFinset σ = signEdgeFinset σ (-1) from by
      ext e; rw [mem_signEdgeFinset_iff, SimpleGraph.mem_negEdgeFinset_iff],
    hunion, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]; rfl

/-- Partition of edges of sign `p : ℤˣ` by unordered endpoint mark pairs `++`, `+-`, `--`. -/
theorem markedEdgeCount_sum_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p : ℤˣ) :
    markedEdgeCount G σ μ p 1 1 + markedEdgeCount G σ μ p 1 (-1) +
        markedEdgeCount G σ μ p (-1) (-1) =
      if p = 1 then posEdgeCount σ else SimpleGraph.negEdgeCount σ := by
  rcases Int.units_eq_one_or p with rfl | rfl <;>
    simp [markedEdgeCount_sum_pos, markedEdgeCount_sum_neg]

/-- Common-neighbor-weighted count `|E^p|_c^{q₁, q₂}` of edges of `G` with sign `p` and unordered
endpoint marks `s(q₁, q₂)`. -/
def markedEdgeCommonWeight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) : ℕ :=
  ∑ e ∈ markedEdgeFinset G σ μ p q₁ q₂,
    e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
      fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩

/-- Definitional expansion of `markedEdgeCommonWeight`. -/
theorem markedEdgeCommonWeight_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) :
    markedEdgeCommonWeight G σ μ p q₁ q₂ =
      ∑ e ∈ markedEdgeFinset G σ μ p q₁ q₂,
        e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
          fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ := rfl

/-- Symmetry of `markedEdgeCommonWeight` in the endpoint mark pair `q₁, q₂`. -/
theorem markedEdgeCommonWeight_comm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p q₁ q₂ : ℤˣ) :
    markedEdgeCommonWeight G σ μ p q₁ q₂ = markedEdgeCommonWeight G σ μ p q₂ q₁ := by
  rw [markedEdgeCommonWeight_def, markedEdgeCommonWeight_def, markedEdgeFinset_comm]

/-- Total common-neighbor weight `|E|_c` summed over all edges `e ∈ G.edgeFinset`. -/
def totalEdgeCommonWeight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  ∑ e ∈ G.edgeFinset,
    e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
      fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩

/-- Definitional expansion of `totalEdgeCommonWeight`. -/
theorem totalEdgeCommonWeight_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    totalEdgeCommonWeight G =
      ∑ e ∈ G.edgeFinset,
        e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
          fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ := rfl

/-- Cardinality of `G.neighborFinset u ∩ G.neighborFinset w` equals `Fintype.card` of
`G.commonNeighbors u w`. -/
theorem card_neighborFinset_inter_eq_card_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    (G.neighborFinset u ∩ G.neighborFinset w).card = Fintype.card (G.commonNeighbors u w) := by
  rw [← Set.toFinset_card]; congr 1; ext x
  simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.mem_neighborFinset]

private lemma markedEdgeCommonWeight_sum_sign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (p : ℤˣ) :
    markedEdgeCommonWeight G σ μ p 1 1 + markedEdgeCommonWeight G σ μ p 1 (-1) +
        markedEdgeCommonWeight G σ μ p (-1) (-1) =
      ∑ e ∈ signEdgeFinset σ p,
        e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
          fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ := by
  obtain ⟨hunion, hd12, hd12_3⟩ := markedEdgeFinset_partition_aux G σ μ p
  rw [hunion, Finset.sum_union hd12_3, Finset.sum_union hd12]; rfl

/-- Sum of `markedEdgeCommonWeight G σ μ 1 q₁ q₂` over `++`, `+-`, `--` equals the common-neighbor
weight over positive edges. -/
theorem markedEdgeCommonWeight_sum_pos {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) :
    markedEdgeCommonWeight G σ μ 1 1 1 + markedEdgeCommonWeight G σ μ 1 1 (-1) +
        markedEdgeCommonWeight G σ μ 1 (-1) (-1) =
      ∑ e ∈ posEdgeFinset σ,
        e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
          fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ :=
  markedEdgeCommonWeight_sum_sign G σ μ 1

/-- Sum of `markedEdgeCommonWeight G σ μ (-1) q₁ q₂` over `++`, `+-`, `--` equals the
common-neighbor weight over negative edges. -/
theorem markedEdgeCommonWeight_sum_neg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) :
    markedEdgeCommonWeight G σ μ (-1) 1 1 + markedEdgeCommonWeight G σ μ (-1) 1 (-1) +
        markedEdgeCommonWeight G σ μ (-1) (-1) (-1) =
      ∑ e ∈ SimpleGraph.negEdgeFinset σ,
        e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
          fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ := by
  rw [show SimpleGraph.negEdgeFinset σ = signEdgeFinset σ (-1) from by
    ext e; rw [mem_signEdgeFinset_iff, SimpleGraph.mem_negEdgeFinset_iff]]
  exact markedEdgeCommonWeight_sum_sign G σ μ (-1)

/-- The positive and negative `markedEdgeCommonWeight` totals sum to `totalEdgeCommonWeight G`. -/
theorem markedEdgeCommonWeight_pos_add_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) :
    (markedEdgeCommonWeight G σ μ 1 1 1 + markedEdgeCommonWeight G σ μ 1 1 (-1) +
        markedEdgeCommonWeight G σ μ 1 (-1) (-1)) +
      (markedEdgeCommonWeight G σ μ (-1) 1 1 + markedEdgeCommonWeight G σ μ (-1) 1 (-1) +
        markedEdgeCommonWeight G σ μ (-1) (-1) (-1)) = totalEdgeCommonWeight G := by
  rw [markedEdgeCommonWeight_sum_pos, markedEdgeCommonWeight_sum_neg, totalEdgeCommonWeight_def,
    show G.edgeFinset = posEdgeFinset σ ∪ SimpleGraph.negEdgeFinset σ from by
      ext e; simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, mem_posEdgeFinset_iff,
        SimpleGraph.mem_negEdgeFinset_iff]
      refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with ⟨he, _⟩ | ⟨he, _⟩ <;> exact he⟩
      rcases Int.units_eq_one_or (σ ⟨e, he⟩) with h | h <;>
        [exact Or.inl ⟨he, h⟩; exact Or.inr ⟨he, h⟩],
    Finset.sum_union (Finset.disjoint_left.mpr fun _ hp hn ↦ by
      have heq := (mem_posEdgeFinset_iff.mp hp).choose_spec.symm.trans
        (SimpleGraph.mem_negEdgeFinset_iff.mp hn).choose_spec; simp at heq)]

private lemma card_filter_image_of_injOn {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (hf : Set.InjOn f s) (P : β → Prop) [DecidablePred P] :
    ((s.image f).filter P).card = (s.filter fun x ↦ P (f x)).card := by
  rw [show (s.image f).filter P = (s.filter fun x ↦ P (f x)).image f from by
      ext y; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨x, hx, hxy⟩, hP⟩ ↦ ⟨x, ⟨hx, hxy ▸ hP⟩, hxy⟩,
        fun ⟨x, ⟨hx, hP⟩, hxy⟩ ↦ ⟨⟨x, hx, hxy⟩, hxy ▸ hP⟩⟩]
  exact Finset.card_image_of_injOn (hf.mono (Finset.filter_subset _ s))

private lemma sym2_toFinset_eq_iff_of_not_isDiag {α : Type*} [DecidableEq α] {e₁ e₂ : Sym2 α}
    (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) : e₁.toFinset = e₂.toFinset ↔ e₁ = e₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  rw [Sym2.mk_isDiag_iff] at h₁ h₂; simp only [Sym2.toFinset_mk_eq] at heq
  have ha : a = c ∨ a = d := by simpa [heq] using Finset.mem_insert_self a {b}
  have hb : b = c ∨ b = d := by
    rw [Finset.pair_comm] at heq; simpa [heq] using Finset.mem_insert_self b {a}
  simp only [Sym2.eq_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact (h₁ rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

private lemma card_filter_nbhdCorona_cliqueFinset_three {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (P : Finset (V₁ ⊕ (V₂ × V₁)) → Prop) [DecidablePred P] :
    (((nbhdCoronaGraph G₁ G₂).cliqueFinset 3).filter P).card =
      ((G₁.cliqueFinset 3).filter fun t₁ ↦ P (t₁.image Sum.inl)).card +
      (((Finset.univ : Finset V₁) ×ˢ G₂.cliqueFinset 3).filter fun q : V₁ × Finset V₂ ↦
        P (q.2.image fun v ↦ Sum.inr (v, q.1))).card +
      (((Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2) ×ˢ G₂.edgeFinset).filter
        fun q : (V₁ × V₁) × Sym2 V₂ ↦
          P (insert (Sum.inl q.1.1) (q.2.toFinset.image fun v ↦ Sum.inr (v, q.1.2)))).card +
      ((((G₁.edgeFinset ×ˢ (Finset.univ : Finset V₁)).filter fun q : Sym2 V₁ × V₁ ↦
          ∀ u ∈ q.1, G₁.Adj u q.2) ×ˢ (Finset.univ : Finset V₂)).filter
        fun q : (Sym2 V₁ × V₁) × V₂ ↦
          P (insert (Sum.inr (q.2, q.1.2)) (q.1.1.toFinset.image Sum.inl))).card := by
  let f30 : Finset V₁ → Finset (V₁ ⊕ (V₂ × V₁)) := fun t₁ ↦ t₁.image Sum.inl
  let f03 : V₁ × Finset V₂ → Finset (V₁ ⊕ (V₂ × V₁)) := fun q ↦ q.2.image fun v ↦ Sum.inr (v, q.1)
  let f12 : (V₁ × V₁) × Sym2 V₂ → Finset (V₁ ⊕ (V₂ × V₁)) :=
    fun q ↦ insert (Sum.inl q.1.1) (q.2.toFinset.image fun v ↦ Sum.inr (v, q.1.2))
  let f21 : (Sym2 V₁ × V₁) × V₂ → Finset (V₁ ⊕ (V₂ × V₁)) :=
    fun q ↦ insert (Sum.inr (q.2, q.1.2)) (q.1.1.toFinset.image Sum.inl)
  let S30 := G₁.cliqueFinset 3
  let S03 : Finset (V₁ × Finset V₂) := Finset.univ ×ˢ G₂.cliqueFinset 3
  let S12 := (Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2) ×ˢ G₂.edgeFinset
  let S21 := ((G₁.edgeFinset ×ˢ (Finset.univ : Finset V₁)).filter fun q : Sym2 V₁ × V₁ ↦
    ∀ u ∈ q.1, G₁.Adj u q.2) ×ˢ (Finset.univ : Finset V₂)
  have hinj30 : Set.InjOn f30 S30 := (Finset.image_injective Sum.inl_injective).injOn
  have hinj03 : Set.InjOn f03 S03 := fun ⟨i₁, t₁⟩ h₁ ⟨i₂, t₂⟩ _ heq ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
      rw [(SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_product.mp h₁).2).card_eq]; omega)
    have hm : Sum.inr (v, i₁) ∈ f03 (i₂, t₂) := heq ▸ Finset.mem_image_of_mem _ hv
    simp only [f03, Finset.mem_image, Sum.inr.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, _, rfl⟩
    exact Prod.ext rfl (Finset.image_injective (fun _ _ hw ↦ by simpa using hw) heq)
  have hinj12 : Set.InjOn f12 S12 := fun ⟨⟨u₁, i₁⟩, e₁⟩ h₁ ⟨⟨u₂, i₂⟩, e₂⟩ h₂ heq ↦ by
    simp only [S12, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, SimpleGraph.mem_edgeFinset] at h₁ h₂
    have hu1 : Sum.inl u₁ ∈ f12 ((u₂, i₂), e₂) := heq ▸ Finset.mem_insert_self _ _
    simp only [f12, Finset.mem_insert, Finset.mem_image, Sum.inl.injEq] at hu1
    rcases hu1 with rfl | ⟨_, _, h⟩; swap; · cases h
    have hset : e₁.toFinset.image (fun v ↦ (Sum.inr (v, i₁) : V₁ ⊕ (V₂ × V₁))) =
        e₂.toFinset.image (fun v ↦ (Sum.inr (v, i₂) : V₁ ⊕ (V₂ × V₁))) := by
      simpa [f12] using congrArg (fun s ↦ s.erase (Sum.inl u₁)) heq
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e₁)
    have hm : (Sum.inr (v, i₁) : V₁ ⊕ (V₂ × V₁)) ∈ e₂.toFinset.image (fun w ↦ Sum.inr (w, i₂)) :=
      hset ▸ Finset.mem_image_of_mem _ hv
    simp only [Finset.mem_image, Sum.inr.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨_, _, _, rfl⟩
    have hed := (sym2_toFinset_eq_iff_of_not_isDiag (G₂.not_isDiag_of_mem_edgeSet h₁.2)
      (G₂.not_isDiag_of_mem_edgeSet h₂.2)).mp
      (Finset.image_injective (fun _ _ hw ↦ by simpa using hw) hset); subst hed; rfl
  have hinj21 : Set.InjOn f21 S21 := fun ⟨⟨e₁, i₁⟩, v₁⟩ h₁ ⟨⟨e₂, i₂⟩, v₂⟩ h₂ heq ↦ by
    simp only [S21, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      SimpleGraph.mem_edgeFinset] at h₁ h₂
    have hv1 : Sum.inr (v₁, i₁) ∈ f21 ((e₂, i₂), v₂) := heq ▸ Finset.mem_insert_self _ _
    simp only [f21, Finset.mem_insert, Finset.mem_image, Sum.inr.injEq, Prod.mk.injEq] at hv1
    rcases hv1 with ⟨rfl, rfl⟩ | ⟨_, _, h⟩; swap; · cases h
    have hset : e₁.toFinset.image (Sum.inl : V₁ → V₁ ⊕ (V₂ × V₁)) = e₂.toFinset.image Sum.inl := by
      simpa [f21] using congrArg (fun s ↦ s.erase (Sum.inr (v₁, i₁))) heq
    have hed := (sym2_toFinset_eq_iff_of_not_isDiag (G₁.not_isDiag_of_mem_edgeSet h₁.1.1.1)
      (G₁.not_isDiag_of_mem_edgeSet h₂.1.1.1)).mp (Finset.image_injective Sum.inl_injective hset)
    subst hed; rfl
  have hpart : (nbhdCoronaGraph G₁ G₂).cliqueFinset 3 =
      S30.image f30 ∪ S03.image f03 ∪ S12.image f12 ∪ S21.image f21 := by
    ext t; simp only [S30, S03, S12, S21, SimpleGraph.mem_cliqueFinset_iff, Finset.mem_union,
      Finset.mem_image]; constructor
    · intro ht; obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
      have mk21 (u₁ u₂ i : V₁) (v : V₂) (h12 : G₁.Adj u₁ u₂) (h1i : G₁.Adj u₁ i)
          (h2i : G₁.Adj u₂ i) : ∃ q ∈ S21, f21 q = {Sum.inr (v, i), Sum.inl u₁, Sum.inl u₂} :=
        ⟨((s(u₁, u₂), i), v), by
          simp only [S21, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
          exact ⟨⟨⟨h12, trivial⟩, fun u hu ↦ by rcases hu with rfl | rfl <;> assumption⟩, trivial⟩,
          by simp [f21, Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton]⟩
      have mk12 (u i : V₁) (v₁ v₂ : V₂) (hui : G₁.Adj u i) (hv : G₂.Adj v₁ v₂) :
          ∃ q ∈ S12, f12 q = {Sum.inl u, Sum.inr (v₁, i), Sum.inr (v₂, i)} :=
        ⟨((u, i), s(v₁, v₂)), by simp [S12, hui, hv],
          by simp [f12, Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton]⟩
      rcases a with u₁ | ⟨v₁, i₁⟩ <;> rcases b with u₂ | ⟨v₂, i₂⟩ <;> rcases c with u₃ | ⟨v₃, i₃⟩
      · exact .inl (.inl (.inl ⟨{u₁, u₂, u₃}, SimpleGraph.is3Clique_triple_iff.mpr
          ⟨hab, hac, hbc⟩, by simp [f30, Finset.image_insert, Finset.image_singleton]⟩))
      · rw [Finset.pair_comm (Sum.inl u₂) (Sum.inr (v₃, i₃)), Finset.insert_comm]
        exact .inr (mk21 u₁ u₂ i₃ v₃ hab hac hbc)
      · rw [Finset.insert_comm]; exact .inr (mk21 u₁ u₃ i₂ v₂ hac hab hbc.symm)
      · obtain ⟨hi, hv⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp hbc
        dsimp only at hi hv; subst hi; exact .inl (.inr (mk12 u₁ i₂ v₂ v₃ hab hv))
      · exact .inr (mk21 u₂ u₃ i₁ v₁ hbc hab.symm hac.symm)
      · obtain ⟨hi, hv⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp hac
        dsimp only at hi hv; subst hi; rw [Finset.insert_comm]
        exact .inl (.inr (mk12 u₂ i₁ v₁ v₃ hab.symm hv))
      · obtain ⟨hi, hv⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp hab
        dsimp only at hi hv; subst hi; rw [Finset.pair_comm (Sum.inr (v₂, i₁)) (Sum.inl u₃),
          Finset.insert_comm]; exact .inl (.inr (mk12 u₃ i₁ v₁ v₂ hac.symm hv))
      · obtain ⟨hi12, h12⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp hab
        obtain ⟨hi13, h13⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp hac
        obtain ⟨_, h23⟩ := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp hbc
        dsimp only at hi12 hi13 h12 h13 h23; subst hi12; subst hi13
        exact .inl (.inl (.inr ⟨(i₁, {v₁, v₂, v₃}), by
          simpa [Finset.mem_product, SimpleGraph.mem_cliqueFinset_iff] using
            SimpleGraph.is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩,
          by simp [f03, Finset.image_insert, Finset.image_singleton]⟩))
    · have mkC (x y z : V₁ ⊕ (V₂ × V₁)) (h1 : (nbhdCoronaGraph G₁ G₂).Adj x y)
          (h2 : (nbhdCoronaGraph G₁ G₂).Adj x z) (h3 : (nbhdCoronaGraph G₁ G₂).Adj y z) :
          (nbhdCoronaGraph G₁ G₂).IsNClique 3 {x, y, z} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩
      rintro (((⟨t₁, ht₁, rfl⟩ | ⟨⟨i, t₂⟩, ht₂, rfl⟩) | ⟨⟨⟨u, i⟩, e₂⟩, he₂, rfl⟩) |
          ⟨⟨⟨e₁, i⟩, v⟩, he₁, rfl⟩)
      · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht₁
        simpa [f30, Finset.image_insert, Finset.image_singleton] using
          mkC (.inl a) (.inl b) (.inl c) hab hac hbc
      · simp only [Finset.mem_product, Finset.mem_univ, true_and,
          SimpleGraph.mem_cliqueFinset_iff] at ht₂
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht₂
        simpa [f03, Finset.image_insert, Finset.image_singleton] using
          mkC (.inr (a, i)) (.inr (b, i)) (.inr (c, i)) ⟨rfl, hab⟩ ⟨rfl, hac⟩ ⟨rfl, hbc⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_edgeFinset] at he₂; induction e₂ using Sym2.ind with | _ v₁ v₂ =>
        simpa [f12, Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton] using
          mkC (.inl u) (.inr (v₁, i)) (.inr (v₂, i)) he₂.1 he₂.1 ⟨rfl, he₂.2⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          SimpleGraph.mem_edgeFinset] at he₁; induction e₁ using Sym2.ind with | _ u₁ u₂ =>
        simpa [f21, Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton] using
          mkC (.inr (v, i)) (.inl u₁) (.inl u₂) (he₁.1.2 u₁ (by simp)).symm
            (he₁.1.2 u₂ (by simp)).symm he₁.1.1.1
  let inlC (t : Finset (V₁ ⊕ (V₂ × V₁))) : ℕ := (t.filter fun x ↦ x.isLeft).card
  have hd {A B : Finset (Finset (V₁ ⊕ (V₂ × V₁)))} {m n : ℕ} (hmn : m ≠ n)
      (hA : ∀ t ∈ A, inlC t = m) (hB : ∀ t ∈ B, inlC t = n) : Disjoint (A.filter P) (B.filter P) :=
    Finset.disjoint_left.mpr fun t h1 h2 ↦ hmn
      ((hA t (Finset.filter_subset _ _ h1)).symm.trans (hB t (Finset.filter_subset _ _ h2)))
  have hc30 : ∀ t ∈ S30.image f30, inlC t = 3 := fun _ ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨_, h, rfl⟩; simpa [inlC, f30, Finset.filter_image,
      Finset.card_image_of_injective _ Sum.inl_injective] using
      (SimpleGraph.mem_cliqueFinset_iff.mp h).card_eq
  have hc21 : ∀ t ∈ S21.image f21, inlC t = 2 := fun _ ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨⟨⟨e₁, _⟩, _⟩, he₁, rfl⟩
    simp only [S21, Finset.mem_product, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁
    simpa [inlC, f21, Finset.filter_insert, Finset.filter_image, Finset.card_image_of_injective _
      Sum.inl_injective] using Sym2.card_toFinset_of_not_isDiag e₁
      (G₁.not_isDiag_of_mem_edgeSet he₁.1.1.1)
  have hc03 : ∀ t ∈ S03.image f03, inlC t = 0 := fun _ ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨_, _, rfl⟩; simp [inlC, f03, Finset.filter_image]
  have hc12 : ∀ t ∈ S12.image f12, inlC t = 1 := fun _ ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨_, _, rfl⟩
    simp [inlC, f12, Finset.filter_insert, Finset.filter_image]
  rw [hpart, Finset.filter_union, Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hd (by decide) hc30 hc21, hd (by decide) hc03 hc21⟩, hd (by decide) hc12 hc21⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hd (by decide) hc30 hc12, hd (by decide) hc03 hc12⟩),
    Finset.card_union_of_disjoint (hd (by decide) hc30 hc03),
    card_filter_image_of_injOn S30 f30 hinj30 P, card_filter_image_of_injOn S03 f03 hinj03 P,
    card_filter_image_of_injOn S12 f12 hinj12 P, card_filter_image_of_injOn S21 f21 hinj21 P]

private lemma triadNegCount_nbhdCorona_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {t₁ : Finset V₁} (ht₁ : G₁.IsNClique 3 t₁) :
    triadNegCount (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) (t₁.image Sum.inl) = triadNegCount σ₁ t₁ := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht₁
  rw [show ({a, b, c} : Finset V₁).image (Sum.inl : V₁ → V₁ ⊕ (V₂ × V₁)) = {.inl a, .inl b, .inl c}
      by simp [Finset.image_insert, Finset.image_singleton],
    triadNegCount_triple _ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl a) (.inl b) from hab)
      (show (nbhdCoronaGraph G₁ G₂).Adj (.inl a) (.inl c) from hac)
      (show (nbhdCoronaGraph G₁ G₂).Adj (.inl b) (.inl c) from hbc),
    triadNegCount_triple _ hab hac hbc]; rfl

private lemma triadNegCount_nbhdCorona_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (i : V₁) {t₂ : Finset V₂} (ht₂ : G₂.IsNClique 3 t₂) :
    triadNegCount (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) (t₂.image fun v ↦ Sum.inr (v, i)) =
      triadNegCount σ₂ t₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht₂
  rw [show ({a, b, c} : Finset V₂).image (fun v ↦ (Sum.inr (v, i) : V₁ ⊕ (V₂ × V₁))) =
      {.inr (a, i), .inr (b, i), .inr (c, i)} by simp [Finset.image_insert, Finset.image_singleton],
    triadNegCount_triple _ (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (a, i)) (.inr (b, i)) from
      ⟨rfl, hab⟩) (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (a, i)) (.inr (c, i)) from ⟨rfl, hac⟩)
      (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (b, i)) (.inr (c, i)) from ⟨rfl, hbc⟩),
    triadNegCount_triple _ hab hac hbc]; rfl

private lemma sum_commonNeighbors_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V)) :
    ((S ×ˢ (Finset.univ : Finset V)).filter fun q : Sym2 V × V ↦ ∀ u ∈ q.1, G.Adj u q.2).card =
      ∑ e ∈ S, e.lift ⟨fun u w ↦ (G.neighborFinset u ∩ G.neighborFinset w).card,
        fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ := by
  classical
  rw [show ((S ×ˢ (Finset.univ : Finset V)).filter fun q : Sym2 V × V ↦
        ∀ u ∈ q.1, G.Adj u q.2).card =
      (S.sigma fun e ↦ Finset.univ.filter fun i : V ↦ ∀ u ∈ e, G.Adj u i).card from
    Finset.card_bij (fun q _ ↦ ⟨q.1, q.2⟩) (fun _ h ↦ by simpa using h)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) (fun ⟨e, i⟩ h ↦ ⟨(e, i), by simpa using h, rfl⟩),
    Finset.card_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; induction e using Sym2.ind with | _ u w =>
  simp only [Sym2.lift_mk]; congr 1; ext i; simp [SimpleGraph.mem_neighborFinset, Sym2.mem_iff]

private def edgeSignVal {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Sym2 V → ℤˣ :=
  Sym2.lift ⟨fun u v ↦ if h : G.Adj u v then σ.get u v h else 1, fun u v ↦ by
    dsimp only; by_cases h : G.Adj u v
    · rw [dite_eq_left h, dite_eq_left h.symm, SimpleGraph.EdgeLabeling.get_comm]
    · rw [dite_eq_right h, dite_eq_right (fun hvu ↦ h hvu.symm)]⟩

private lemma edgeSignVal_mk {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) {u v : V} (h : G.Adj u v) : edgeSignVal σ s(u, v) = σ.get u v h := by
  simp [edgeSignVal, dite_eq_left h]

private def markPairNegCnt (a : ℤˣ) : Sym2 ℤˣ → ℕ :=
  Sym2.lift ⟨fun b₁ b₂ ↦ (if a * b₁ = -1 then 1 else 0) + (if a * b₂ = -1 then 1 else 0),
    fun _ _ ↦ add_comm _ _⟩

private lemma markPairNegCnt_mk (a b₁ b₂ : ℤˣ) : markPairNegCnt a s(b₁, b₂) =
    (if a * b₁ = -1 then 1 else 0) + (if a * b₂ = -1 then 1 else 0) := rfl

private lemma triadNegCount_S12_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {u i : V₁} (hui : G₁.Adj u i) {e₂ : Sym2 V₂} (he₂ : e₂ ∈ G₂.edgeFinset) :
    triadNegCount (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂)
        (insert (Sum.inl u) (e₂.toFinset.image fun v ↦ Sum.inr (v, i))) =
      markPairNegCnt (μ₁ u) (e₂.map μ₂) + (if edgeSignVal σ₂ e₂ = -1 then 1 else 0) := by
  induction e₂ using Sym2.ind with | _ v₁ v₂ =>
  have hv : G₂.Adj v₁ v₂ := SimpleGraph.mem_edgeFinset.mp he₂
  rw [show insert (Sum.inl u : V₁ ⊕ (V₂ × V₁))
      (s(v₁, v₂).toFinset.image fun v ↦ (Sum.inr (v, i) : V₁ ⊕ (V₂ × V₁))) =
      {.inl u, .inr (v₁, i), .inr (v₂, i)} by
      simp [Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton],
    triadNegCount_triple _ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u) (.inr (v₁, i)) from hui)
      (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u) (.inr (v₂, i)) from hui)
      (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (v₁, i)) (.inr (v₂, i)) from ⟨rfl, hv⟩),
    edgeSignVal_mk σ₂ hv, Sym2.map_mk, markPairNegCnt_mk]; rfl

private lemma triadNegCount_S21_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {e₁ : Sym2 V₁} (he₁ : e₁ ∈ G₁.edgeFinset) {i : V₁} (hi : ∀ u ∈ e₁, G₁.Adj u i) (v : V₂) :
    triadNegCount (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂)
        (insert (Sum.inr (v, i)) (e₁.toFinset.image Sum.inl)) =
      markPairNegCnt (μ₂ v) (e₁.map μ₁) + (if edgeSignVal σ₁ e₁ = -1 then 1 else 0) := by
  induction e₁ using Sym2.ind with | _ u₁ u₂ =>
  have hu : G₁.Adj u₁ u₂ := SimpleGraph.mem_edgeFinset.mp he₁
  rw [show insert (Sum.inr (v, i) : V₁ ⊕ (V₂ × V₁))
      (s(u₁, u₂).toFinset.image (Sum.inl : V₁ → V₁ ⊕ (V₂ × V₁))) =
      {.inr (v, i), .inl u₁, .inl u₂} by
      simp [Sym2.toFinset_mk_eq, Finset.image_insert, Finset.image_singleton],
    triadNegCount_triple _ (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (v, i)) (.inl u₁) from
      (hi u₁ (by simp)).symm) (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (v, i)) (.inl u₂) from
      (hi u₂ (by simp)).symm) (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u₁) (.inl u₂) from hu),
    edgeSignVal_mk σ₁ hu, Sym2.map_mk, markPairNegCnt_mk]
  simp only [nbhdCoronaSig_get_inr_inl, nbhdCoronaSig_get_inl_inl, mul_comm (μ₂ v)]; rfl

private lemma triadCount_nbhdCorona_k {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (k : ℕ) :
    let F₂ (a : ℤˣ) : Finset (Sym2 V₂) := G₂.edgeFinset.filter fun e ↦
      markPairNegCnt a (e.map μ₂) + (if edgeSignVal σ₂ e = -1 then 1 else 0) = k
    let F₁ (a : ℤˣ) : Finset (Sym2 V₁) := G₁.edgeFinset.filter fun e ↦
      markPairNegCnt a (e.map μ₁) + (if edgeSignVal σ₁ e = -1 then 1 else 0) = k
    triadCount (nbhdCoronaGraph G₁ G₂) (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) k =
      triadCount G₁ σ₁ k + Fintype.card V₁ * triadCount G₂ σ₂ k +
      (posMarkDegSum G₁ μ₁ * (F₂ 1).card + negMarkDegSum G₁ μ₁ * (F₂ (-1)).card) +
      (posMarkCount μ₂ * ∑ e ∈ F₁ 1,
          e.lift ⟨fun u w ↦ (G₁.neighborFinset u ∩ G₁.neighborFinset w).card,
            fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ +
        negMarkCount μ₂ * ∑ e ∈ F₁ (-1),
          e.lift ⟨fun u w ↦ (G₁.neighborFinset u ∩ G₁.neighborFinset w).card,
            fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩) := by
  classical
  intro F₂ F₁; let σ := nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂
  let A₁ := Finset.univ.filter fun q : V₁ × V₁ ↦ G₁.Adj q.1 q.2
  let B₁ := (G₁.edgeFinset ×ˢ (Finset.univ : Finset V₁)).filter fun q : Sym2 V₁ × V₁ ↦
    ∀ u ∈ q.1, G₁.Adj u q.2
  rw [triadCount_def, card_filter_nbhdCorona_cliqueFinset_three G₁ G₂
    (fun t ↦ triadNegCount σ t = k),
    show ((G₁.cliqueFinset 3).filter fun t₁ ↦ triadNegCount σ (t₁.image Sum.inl) = k).card =
        triadCount G₁ σ₁ k from by
      rw [triadCount_def]; congr 1; ext t₁; simp only [Finset.mem_filter,
        SimpleGraph.mem_cliqueFinset_iff]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by rwa [← triadNegCount_nbhdCorona_inl G₁ G₂ σ₁ σ₂ μ₁ μ₂ ht]⟩,
        fun ⟨ht, h⟩ ↦ ⟨ht, by rwa [triadNegCount_nbhdCorona_inl G₁ G₂ σ₁ σ₂ μ₁ μ₂ ht]⟩⟩,
    show (((Finset.univ : Finset V₁) ×ˢ G₂.cliqueFinset 3).filter fun q : V₁ × Finset V₂ ↦
          triadNegCount σ (q.2.image fun v ↦ Sum.inr (v, q.1)) = k).card =
        Fintype.card V₁ * triadCount G₂ σ₂ k from by
      rw [show (((Finset.univ : Finset V₁) ×ˢ G₂.cliqueFinset 3).filter fun q : V₁ × Finset V₂ ↦
            triadNegCount σ (q.2.image fun v ↦ Sum.inr (v, q.1)) = k) = Finset.univ ×ˢ
          ((G₂.cliqueFinset 3).filter fun t₂ ↦ triadNegCount σ₂ t₂ = k) from by
        ext ⟨i, t₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          SimpleGraph.mem_cliqueFinset_iff]
        exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by rwa [← triadNegCount_nbhdCorona_inr G₁ G₂ σ₁ σ₂ μ₁ μ₂ i ht]⟩,
          fun ⟨ht, h⟩ ↦ ⟨ht, by rwa [triadNegCount_nbhdCorona_inr G₁ G₂ σ₁ σ₂ μ₁ μ₂ i ht]⟩⟩,
        Finset.card_product, Finset.card_univ, triadCount_def],
    show ((A₁ ×ˢ G₂.edgeFinset).filter fun q : (V₁ × V₁) × Sym2 V₂ ↦
          triadNegCount σ (insert (.inl q.1.1) (q.2.toFinset.image fun v ↦ .inr (v, q.1.2))) =
            k).card = posMarkDegSum G₁ μ₁ * (F₂ 1).card + negMarkDegSum G₁ μ₁ * (F₂ (-1)).card
      from by
      rw [show ((A₁ ×ˢ G₂.edgeFinset).filter fun q : (V₁ × V₁) × Sym2 V₂ ↦ triadNegCount σ
            (insert (.inl q.1.1) (q.2.toFinset.image fun v ↦ .inr (v, q.1.2))) = k) =
          ((A₁.filter fun q ↦ μ₁ q.1 = 1) ×ˢ F₂ 1) ∪
          ((A₁.filter fun q ↦ μ₁ q.1 = -1) ×ˢ F₂ (-1)) from by
        ext ⟨⟨u, i⟩, e₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, A₁,
          F₂, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨hui, he₂⟩, h⟩ ↦ ?_, ?_⟩
        · rw [triadNegCount_S12_eq G₁ G₂ σ₁ σ₂ μ₁ μ₂ hui he₂] at h
          rcases Int.units_eq_one_or (μ₁ u) with hu | hu <;> [exact .inl ⟨⟨hui, hu⟩, he₂, by
            simpa [hu] using h⟩; exact .inr ⟨⟨hui, hu⟩, he₂, by simpa [hu] using h⟩]
        · rintro (⟨⟨hui, hu⟩, he₂, h⟩ | ⟨⟨hui, hu⟩, he₂, h⟩) <;> exact ⟨⟨hui, he₂⟩, by
            rw [triadNegCount_S12_eq G₁ G₂ σ₁ σ₂ μ₁ μ₂ hui he₂, hu]; exact h⟩,
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
          exact absurd (h1.1.2.symm.trans h2.1.2) (by decide)), Finset.card_product,
        Finset.card_product, Finset.filter_filter, Finset.filter_filter, card_filter_adj_mark,
        card_filter_adj_mark, ← posMarkDegSum_def, ← negMarkDegSum_def],
    show ((B₁ ×ˢ (Finset.univ : Finset V₂)).filter fun q : (Sym2 V₁ × V₁) × V₂ ↦
          triadNegCount σ (insert (.inr (q.2, q.1.2)) (q.1.1.toFinset.image Sum.inl)) = k).card =
        posMarkCount μ₂ * ∑ e ∈ F₁ 1, e.lift ⟨fun u w ↦ (G₁.neighborFinset u ∩
            G₁.neighborFinset w).card, fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩ +
          negMarkCount μ₂ * ∑ e ∈ F₁ (-1), e.lift ⟨fun u w ↦ (G₁.neighborFinset u ∩
            G₁.neighborFinset w).card, fun _ _ ↦ congrArg Finset.card (Finset.inter_comm _ _)⟩
      from by
      rw [show ((B₁ ×ˢ (Finset.univ : Finset V₂)).filter fun q : (Sym2 V₁ × V₁) × V₂ ↦
            triadNegCount σ (insert (.inr (q.2, q.1.2)) (q.1.1.toFinset.image Sum.inl)) = k) =
          ((B₁.filter fun q ↦ q.1 ∈ F₁ 1) ×ˢ (Finset.univ.filter fun v ↦ μ₂ v = 1)) ∪
          ((B₁.filter fun q ↦ q.1 ∈ F₁ (-1)) ×ˢ (Finset.univ.filter fun v ↦ μ₂ v = -1)) from by
        ext ⟨⟨e₁, i⟩, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, B₁,
          F₁, Finset.mem_univ, true_and, and_true]; refine ⟨fun ⟨⟨he₁, hadj⟩, h⟩ ↦ ?_, ?_⟩
        · rw [triadNegCount_S21_eq G₁ G₂ σ₁ σ₂ μ₁ μ₂ he₁ hadj v] at h
          rcases Int.units_eq_one_or (μ₂ v) with hv | hv <;> [exact .inl ⟨⟨⟨he₁, hadj⟩, he₁, by
            simpa [hv] using h⟩, hv⟩; exact .inr ⟨⟨⟨he₁, hadj⟩, he₁, by simpa [hv] using h⟩, hv⟩]
        · rintro (⟨⟨⟨he₁, hadj⟩, _, h⟩, hv⟩ | ⟨⟨⟨he₁, hadj⟩, _, h⟩, hv⟩) <;>
            exact ⟨⟨he₁, hadj⟩, by
              rw [triadNegCount_S21_eq G₁ G₂ σ₁ σ₂ μ₁ μ₂ he₁ hadj v, hv]; exact h⟩,
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
          exact absurd (h1.2.2.symm.trans h2.2.2) (by decide)), Finset.card_product,
        Finset.card_product, show B₁.filter (fun p ↦ p.1 ∈ F₁ 1) =
          ((F₁ 1) ×ˢ Finset.univ).filter fun p ↦ ∀ u ∈ p.1, G₁.Adj u p.2 from by
            ext ⟨_, _⟩; simp [B₁, F₁]; tauto, show B₁.filter (fun p ↦ p.1 ∈ F₁ (-1)) =
          ((F₁ (-1)) ×ˢ Finset.univ).filter fun p ↦ ∀ u ∈ p.1, G₁.Adj u p.2 from by
            ext ⟨_, _⟩; simp [B₁, F₁]; tauto, sum_commonNeighbors_filter,
        sum_commonNeighbors_filter, ← posMarkCount_def, ← negMarkCount_def,
        mul_comm _ (posMarkCount μ₂), mul_comm _ (negMarkCount μ₂)]]

private lemma units_three_forall {P : ℤˣ → ℤˣ → ℤˣ → Prop}
    (h : P 1 1 1 ∧ P 1 1 (-1) ∧ P 1 (-1) 1 ∧ P 1 (-1) (-1) ∧
      P (-1) 1 1 ∧ P (-1) 1 (-1) ∧ P (-1) (-1) 1 ∧ P (-1) (-1) (-1)) : ∀ a b c, P a b c :=
  fun a b c ↦ by rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> rcases Int.units_eq_one_or c with rfl | rfl <;>
    tauto

private lemma filter_edgeFinset_pairNeg_single {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (a : ℤˣ) (k : ℕ) (p q : ℤˣ)
    (hiff : ∀ b₁ b₂ s : ℤˣ, ((if a * b₁ = -1 then 1 else 0) + (if a * b₂ = -1 then 1 else 0) +
      (if s = -1 then 1 else 0) = k) ↔ (s = p ∧ s(b₁, b₂) = s(q, q)) :=
      by exact units_three_forall (by decide)) :
    (G.edgeFinset.filter fun e ↦
        markPairNegCnt a (e.map μ) + (if edgeSignVal σ e = -1 then 1 else 0) = k) =
      markedEdgeFinset G σ μ p q q := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, sym2_mem_markedEdgeFinset_iff]
  refine ⟨fun ⟨h, hc⟩ ↦ ⟨h, (hiff (μ u) (μ v) (σ.get u v h)).mp
    (by simpa [markPairNegCnt_mk, edgeSignVal_mk σ h] using hc)⟩, fun ⟨h, hs, hm⟩ ↦ ⟨h, ?_⟩⟩
  simpa [markPairNegCnt_mk, edgeSignVal_mk σ h] using (hiff (μ u) (μ v) (σ.get u v h)).mpr ⟨hs, hm⟩

private lemma filter_edgeFinset_pairNeg_union {V : Type*} [Fintype V] [DecidableEq (Sym2 V)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ)
    (a : ℤˣ) (k : ℕ) (p₁ q₁₁ q₁₂ p₂ q₂₁ q₂₂ : ℤˣ) (hp : p₁ ≠ p₂ := by decide)
    (hiff : ∀ b₁ b₂ s : ℤˣ, ((if a * b₁ = -1 then 1 else 0) + (if a * b₂ = -1 then 1 else 0) +
      (if s = -1 then 1 else 0) = k) ↔
      ((s = p₁ ∧ s(b₁, b₂) = s(q₁₁, q₁₂)) ∨ (s = p₂ ∧ s(b₁, b₂) = s(q₂₁, q₂₂))) :=
      by exact units_three_forall (by decide)) :
    (G.edgeFinset.filter fun e ↦
        markPairNegCnt a (e.map μ) + (if edgeSignVal σ e = -1 then 1 else 0) = k) =
      markedEdgeFinset G σ μ p₁ q₁₁ q₁₂ ∪ markedEdgeFinset G σ μ p₂ q₂₁ q₂₂ ∧
    Disjoint (markedEdgeFinset G σ μ p₁ q₁₁ q₁₂) (markedEdgeFinset G σ μ p₂ q₂₁ q₂₂) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun _ h1 h2 ↦ hp ((mem_markedEdgeFinset_iff.mp
    h1).choose_spec.1.symm.trans (mem_markedEdgeFinset_iff.mp h2).choose_spec.1)⟩
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_union,
    sym2_mem_markedEdgeFinset_iff]
  constructor
  · rintro ⟨h, hc⟩; rw [Sym2.map_mk, markPairNegCnt_mk, edgeSignVal_mk σ h] at hc
    rcases (hiff (μ u) (μ v) (σ.get u v h)).mp hc with h' | h' <;>
      [exact Or.inl ⟨h, h'⟩; exact Or.inr ⟨h, h'⟩]
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> refine ⟨h, ?_⟩ <;>
      simpa [markPairNegCnt_mk, edgeSignVal_mk σ h] using
        (hiff (μ u) (μ v) (σ.get u v h)).mpr (by tauto)

/-- Count `T₀` of all-positive triads in `Γ₁ * Γ₂`. -/
theorem triadCount_nbhdCorona_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    triadCount (nbhdCoronaGraph G₁ G₂) (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) 0 =
      triadCount G₁ σ₁ 0 + Fintype.card V₁ * triadCount G₂ σ₂ 0 +
        posMarkDegSum G₁ μ₁ * markedEdgeCount G₂ σ₂ μ₂ 1 1 1 +
        negMarkDegSum G₁ μ₁ * markedEdgeCount G₂ σ₂ μ₂ 1 (-1) (-1) +
        posMarkCount μ₂ * markedEdgeCommonWeight G₁ σ₁ μ₁ 1 1 1 +
        negMarkCount μ₂ * markedEdgeCommonWeight G₁ σ₁ μ₁ 1 (-1) (-1) := by
  have h := triadCount_nbhdCorona_k G₁ G₂ σ₁ σ₂ μ₁ μ₂ 0; dsimp only at h
  rw [filter_edgeFinset_pairNeg_single G₂ σ₂ μ₂ 1 0 1 1,
    filter_edgeFinset_pairNeg_single G₂ σ₂ μ₂ (-1) 0 1 (-1),
    filter_edgeFinset_pairNeg_single G₁ σ₁ μ₁ 1 0 1 1,
    filter_edgeFinset_pairNeg_single G₁ σ₁ μ₁ (-1) 0 1 (-1)] at h
  simp_rw [← markedEdgeCount_def, ← markedEdgeCommonWeight_def] at h; linarith

/-- Count `T₁` of triads with exactly one negative edge in `Γ₁ * Γ₂`. -/
theorem triadCount_nbhdCorona_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    triadCount (nbhdCoronaGraph G₁ G₂) (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) 1 =
      triadCount G₁ σ₁ 1 + Fintype.card V₁ * triadCount G₂ σ₂ 1 +
        posMarkDegSum G₁ μ₁ *
          (markedEdgeCount G₂ σ₂ μ₂ 1 1 (-1) + markedEdgeCount G₂ σ₂ μ₂ (-1) 1 1) +
        negMarkDegSum G₁ μ₁ *
          (markedEdgeCount G₂ σ₂ μ₂ 1 1 (-1) + markedEdgeCount G₂ σ₂ μ₂ (-1) (-1) (-1)) +
        posMarkCount μ₂ *
          (markedEdgeCommonWeight G₁ σ₁ μ₁ 1 1 (-1) +
            markedEdgeCommonWeight G₁ σ₁ μ₁ (-1) 1 1) +
        negMarkCount μ₂ *
          (markedEdgeCommonWeight G₁ σ₁ μ₁ 1 1 (-1) +
            markedEdgeCommonWeight G₁ σ₁ μ₁ (-1) (-1) (-1)) := by
  classical
  have h := triadCount_nbhdCorona_k G₁ G₂ σ₁ σ₂ μ₁ μ₂ 1; dsimp only at h
  have u₁ := filter_edgeFinset_pairNeg_union G₂ σ₂ μ₂ 1 1 1 1 (-1) (-1) 1 1
  have u₂ := filter_edgeFinset_pairNeg_union G₂ σ₂ μ₂ (-1) 1 1 1 (-1) (-1) (-1) (-1)
  have u₃ := filter_edgeFinset_pairNeg_union G₁ σ₁ μ₁ 1 1 1 1 (-1) (-1) 1 1
  have u₄ := filter_edgeFinset_pairNeg_union G₁ σ₁ μ₁ (-1) 1 1 1 (-1) (-1) (-1) (-1)
  rw [u₁.1, u₂.1, u₃.1, u₄.1, Finset.card_union_of_disjoint u₁.2,
    Finset.card_union_of_disjoint u₂.2, Finset.sum_union u₃.2, Finset.sum_union u₄.2] at h
  simp_rw [← markedEdgeCount_def, ← markedEdgeCommonWeight_def] at h; linarith

/-- Count `T₂` of triads with exactly two negative edges in `Γ₁ * Γ₂`. -/
theorem triadCount_nbhdCorona_two {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    triadCount (nbhdCoronaGraph G₁ G₂) (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) 2 =
      triadCount G₁ σ₁ 2 + Fintype.card V₁ * triadCount G₂ σ₂ 2 +
        posMarkDegSum G₁ μ₁ *
          (markedEdgeCount G₂ σ₂ μ₂ 1 (-1) (-1) + markedEdgeCount G₂ σ₂ μ₂ (-1) 1 (-1)) +
        negMarkDegSum G₁ μ₁ *
          (markedEdgeCount G₂ σ₂ μ₂ 1 1 1 + markedEdgeCount G₂ σ₂ μ₂ (-1) 1 (-1)) +
        posMarkCount μ₂ *
          (markedEdgeCommonWeight G₁ σ₁ μ₁ 1 (-1) (-1) +
            markedEdgeCommonWeight G₁ σ₁ μ₁ (-1) 1 (-1)) +
        negMarkCount μ₂ *
          (markedEdgeCommonWeight G₁ σ₁ μ₁ 1 1 1 +
            markedEdgeCommonWeight G₁ σ₁ μ₁ (-1) 1 (-1)) := by
  classical
  have h := triadCount_nbhdCorona_k G₁ G₂ σ₁ σ₂ μ₁ μ₂ 2; dsimp only at h
  have u₁ := filter_edgeFinset_pairNeg_union G₂ σ₂ μ₂ 1 2 1 (-1) (-1) (-1) 1 (-1)
  have u₂ := filter_edgeFinset_pairNeg_union G₂ σ₂ μ₂ (-1) 2 1 1 1 (-1) 1 (-1)
  have u₃ := filter_edgeFinset_pairNeg_union G₁ σ₁ μ₁ 1 2 1 (-1) (-1) (-1) 1 (-1)
  have u₄ := filter_edgeFinset_pairNeg_union G₁ σ₁ μ₁ (-1) 2 1 1 1 (-1) 1 (-1)
  rw [u₁.1, u₂.1, u₃.1, u₄.1, Finset.card_union_of_disjoint u₁.2,
    Finset.card_union_of_disjoint u₂.2, Finset.sum_union u₃.2, Finset.sum_union u₄.2] at h
  simp_rw [← markedEdgeCount_def, ← markedEdgeCommonWeight_def] at h; linarith

/-- Count `T₃` of all-negative triads in `Γ₁ * Γ₂`. -/
theorem triadCount_nbhdCorona_three {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    triadCount (nbhdCoronaGraph G₁ G₂) (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) 3 =
      triadCount G₁ σ₁ 3 + Fintype.card V₁ * triadCount G₂ σ₂ 3 +
        posMarkDegSum G₁ μ₁ * markedEdgeCount G₂ σ₂ μ₂ (-1) (-1) (-1) +
        negMarkDegSum G₁ μ₁ * markedEdgeCount G₂ σ₂ μ₂ (-1) 1 1 +
        posMarkCount μ₂ * markedEdgeCommonWeight G₁ σ₁ μ₁ (-1) (-1) (-1) +
        negMarkCount μ₂ * markedEdgeCommonWeight G₁ σ₁ μ₁ (-1) 1 1 := by
  have h := triadCount_nbhdCorona_k G₁ G₂ σ₁ σ₂ μ₁ μ₂ 3; dsimp only at h
  rw [filter_edgeFinset_pairNeg_single G₂ σ₂ μ₂ 1 3 (-1) (-1),
    filter_edgeFinset_pairNeg_single G₂ σ₂ μ₂ (-1) 3 (-1) 1,
    filter_edgeFinset_pairNeg_single G₁ σ₁ μ₁ 1 3 (-1) (-1),
    filter_edgeFinset_pairNeg_single G₁ σ₁ μ₁ (-1) 3 (-1) 1] at h
  simp_rw [← markedEdgeCount_def, ← markedEdgeCommonWeight_def] at h; linarith

/-- Total triad count `T(G₁ * G₂)` expressed via `2 * |E₁| * |E₂|`. -/
theorem totalTriads_nbhdCorona_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj] :
    totalTriads (nbhdCoronaGraph G₁ G₂) =
      totalTriads G₁ + Fintype.card V₁ * totalTriads G₂ +
        2 * G₁.edgeFinset.card * G₂.edgeFinset.card +
        Fintype.card V₂ * totalEdgeCommonWeight G₁ := by
  classical
  rw [totalTriads_def]
  have h := card_filter_nbhdCorona_cliqueFinset_three G₁ G₂ (fun _ ↦ True)
  simp only [Finset.filter_true] at h
  rw [h, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    Finset.card_univ, card_adj_pairs, sum_commonNeighbors_filter G₁ G₁.edgeFinset,
    ← totalTriads_def, ← totalTriads_def, ← totalEdgeCommonWeight_def]; ring

/-- Total triad count `T(G₁ * G₂)` expressed via `B₁⁺ + B₁⁻`. -/
theorem totalTriads_nbhdCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (nbhdCoronaGraph G₁ G₂).Adj]
    (μ₁ : V₁ → ℤˣ) :
    totalTriads (nbhdCoronaGraph G₁ G₂) =
      totalTriads G₁ + Fintype.card V₁ * totalTriads G₂ +
        (posMarkDegSum G₁ μ₁ + negMarkDegSum G₁ μ₁) * G₂.edgeFinset.card +
        Fintype.card V₂ * totalEdgeCommonWeight G₁ := by
  rw [totalTriads_nbhdCorona_eq G₁ G₂, posMarkDegSum_add_negMarkDegSum]

end TriadStats

/-! ### 4. Balancedness Criteria and Counterexample -/

section Balancedness

private lemma units_int_mul_self (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

private lemma walk_sign_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (σG : G.EdgeLabeling ℤˣ) (σH : H.EdgeLabeling ℤˣ) (f : G ↪g H)
    (hsign : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      σH.get (f.toHom u) (f.toHom v) (f.map_rel_iff.mpr h) = σG.get u v h) :
    ∀ {u v : V} (p : G.Walk u v), (p.map f.toHom).sign σH = p.sign σG
  | _, _, .nil => rfl
  | _, _, .cons h q => by
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons,
      hsign h, walk_sign_map_embedding σG σH f hsign q]

/-- If `(G₁, σ₁)` is unbalanced, then `Γ₁ * Γ₂` is unbalanced. -/
theorem not_isBalanced_nbhdCorona_of_left {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (h₁ : ¬ SimpleGraph.IsBalanced σ₁) :
    ¬ SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) := fun hbal ↦ h₁ fun _ c hc ↦
  let f : G₁ ↪g nbhdCoronaGraph G₁ G₂ :=
    ⟨⟨Sum.inl, Sum.inl_injective⟩, nbhdCoronaGraph_adj_inl_inl G₁ G₂ _ _⟩
  (walk_sign_map_embedding σ₁ _ f (fun _ _ _ ↦ rfl) c).symm.trans
    (hbal (c.map f.toHom) (hc.map f.injective))

/-- If `V₁` is nonempty and `(G₂, σ₂)` is unbalanced, then `Γ₁ * Γ₂` is unbalanced. -/
theorem not_isBalanced_nbhdCorona_of_right {V₁ V₂ : Type*} [Nonempty V₁] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (h₂ : ¬ SimpleGraph.IsBalanced σ₂) :
    ¬ SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) := fun hbal ↦ h₂ fun _ c hc ↦
  let ⟨i⟩ := ‹Nonempty V₁›
  let f : G₂ ↪g nbhdCoronaGraph G₁ G₂ :=
    ⟨⟨fun w ↦ .inr (w, i), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).1⟩,
      fun {_ _} ↦ ⟨fun h ↦ ((nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp h).2, fun h ↦ ⟨rfl, h⟩⟩⟩
  (walk_sign_map_embedding σ₂ _ f (fun _ _ _ ↦ rfl) c).symm.trans
    (hbal (c.map f.toHom) (hc.map f.injective))

/-- An edge of `(G, σ, μ)` violates mark consistency iff it has type (i) positive between opposite
marks, (ii) negative between positive marks, or (iii) negative between negative marks. -/
def HasForbiddenBalancedEdge {V : Type*} (G : SimpleGraph V) (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) : Prop :=
  ∃ (u v : V) (h : G.Adj u v), (σ.get u v h = 1 ∧ μ u ≠ μ v) ∨
    (σ.get u v h = -1 ∧ μ u = 1 ∧ μ v = 1) ∨ (σ.get u v h = -1 ∧ μ u = -1 ∧ μ v = -1)

/-- Definitional expansion of `HasForbiddenBalancedEdge`. -/
theorem hasForbiddenBalancedEdge_def {V : Type*} (G : SimpleGraph V) (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) : HasForbiddenBalancedEdge G σ μ = ∃ (u v : V) (h : G.Adj u v),
      (σ.get u v h = 1 ∧ μ u ≠ μ v) ∨ (σ.get u v h = -1 ∧ μ u = 1 ∧ μ v = 1) ∨
      (σ.get u v h = -1 ∧ μ u = -1 ∧ μ v = -1) := rfl

/-- `IsMarkConsistent G σ μ` holds if and only if `(G, σ, μ)` has no forbidden edge of types
(i)–(iii). -/
theorem isMarkConsistent_iff_not_hasForbiddenBalancedEdge {V : Type*} (G : SimpleGraph V)
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) :
    IsMarkConsistent G σ μ ↔ ¬ HasForbiddenBalancedEdge G σ μ := by
  rw [isMarkConsistent_iff, hasForbiddenBalancedEdge_def]; push Not
  refine ⟨fun hμ u v h ↦ ?_, fun hf u v h ↦ ?_⟩
  · have heq := hμ h; rcases Int.units_eq_one_or (μ u) with hu | hu <;>
      rcases Int.units_eq_one_or (μ v) with hv | hv <;> simp [hu, hv] at heq ⊢ <;> simp [heq]
  · have hc := hf u v h; rcases Int.units_eq_one_or (σ.get u v h) with hs | hs <;>
      rcases Int.units_eq_one_or (μ u) with hu | hu <;>
      rcases Int.units_eq_one_or (μ v) with hv | hv <;> simp [hs, hu, hv] at hc ⊢

/-- If both `(G₁, σ₁, μ₁)` and `(G₂, σ₂, μ₂)` are mark-consistent, then `Γ₁ * Γ₂` is balanced. -/
theorem isBalanced_nbhdCorona_of_isMarkConsistent {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (h₁ : IsMarkConsistent G₁ σ₁ μ₁)
    (h₂ : IsMarkConsistent G₂ σ₂ μ₂) :
    SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) := by
  rw [SimpleGraph.isBalanced_iff_exists_potential]
  refine ⟨fun x ↦ match x with | .inl u => μ₁ u | .inr p => μ₂ p.1, fun x y h ↦ ?_⟩
  cases x <;> cases y <;>
    [exact h₁.get_eq ((nbhdCoronaGraph_adj_inl_inl G₁ G₂ _ _).mp h); rfl;
      (rw [nbhdCoronaSig_get_inr_inl, mul_comm]);
      exact h₂.get_eq ((nbhdCoronaGraph_adj_inr_inr G₁ G₂ _ _).mp h).2]

/-- If neither `(G₁, σ₁, μ₁)` nor `(G₂, σ₂, μ₂)` has a forbidden edge of types (i)–(iii), then
`Γ₁ * Γ₂` is balanced. -/
theorem isBalanced_nbhdCorona_of_not_hasForbiddenBalancedEdge {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ)
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (h₁ : ¬ HasForbiddenBalancedEdge G₁ σ₁ μ₁) (h₂ : ¬ HasForbiddenBalancedEdge G₂ σ₂ μ₂) :
    SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) :=
  isBalanced_nbhdCorona_of_isMarkConsistent G₁ G₂ σ₁ σ₂ μ₁ μ₂
    ((isMarkConsistent_iff_not_hasForbiddenBalancedEdge G₁ σ₁ μ₁).mpr h₁)
    ((isMarkConsistent_iff_not_hasForbiddenBalancedEdge G₂ σ₂ μ₂).mpr h₂)

/-- Balancedness of `Γ₁ * Γ₂` when `V₂` is empty reduces to balancedness of `(G₁, σ₁)`. -/
theorem isBalanced_nbhdCorona_iff_of_isEmpty_right {V₁ V₂ : Type*} [IsEmpty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ)
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ↔ SimpleGraph.IsBalanced σ₁ := by
  refine ⟨fun hb ↦ by_contra fun h1 ↦ not_isBalanced_nbhdCorona_of_left G₁ G₂ σ₁ σ₂ μ₁ μ₂ h1 hb,
    fun hb ↦ ?_⟩
  obtain ⟨π₁, hπ₁⟩ := (SimpleGraph.isBalanced_iff_exists_potential σ₁).mp hb
  rw [SimpleGraph.isBalanced_iff_exists_potential]
  refine ⟨fun x ↦ match x with | .inl u => π₁ u | .inr p => isEmptyElim p.1, fun x y h ↦ ?_⟩
  rcases x with u₁ | p₁
  · rcases y with u₂ | p₂ <;>
      [exact hπ₁ ((nbhdCoronaGraph_adj_inl_inl G₁ G₂ u₁ u₂).mp h); exact isEmptyElim p₂.1]
  · exact isEmptyElim p₁.1

/-- Balancedness of `Γ₁ * Γ₂` when `G₁ = ⊥`. -/
theorem isBalanced_nbhdCorona_iff_of_bot_left {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (hbot : G₁ = ⊥) :
    SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ↔
      (Nonempty V₁ → Nonempty V₂ → SimpleGraph.IsBalanced σ₂) := by
  subst hbot; refine ⟨fun hb ⟨i⟩ ⟨_⟩ ↦ by_contra fun h2 ↦
    have : Nonempty V₁ := ⟨i⟩; not_isBalanced_nbhdCorona_of_right ⊥ G₂ σ₁ σ₂ μ₁ μ₂ h2 hb,
    fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · intro x _ _; rcases x with u | p <;> [exact (hV₁.false u).elim; exact (hV₁.false p.2).elim]
  rcases isEmpty_or_nonempty V₂ with hV₂ | hV₂
  · rw [isBalanced_nbhdCorona_iff_of_isEmpty_right]
    intro _ c _; cases c with | nil => rfl | cons hadj _ => exact False.elim hadj
  obtain ⟨π₂, hπ₂⟩ := (SimpleGraph.isBalanced_iff_exists_potential σ₂).mp (h hV₁ hV₂)
  rw [SimpleGraph.isBalanced_iff_exists_potential]
  refine ⟨fun x ↦ match x with | .inl _ => 1 | .inr p => π₂ p.1, fun x y hadj ↦ ?_⟩
  cases x <;> cases y <;> try exact False.elim hadj
  exact hπ₂ ((nbhdCoronaGraph_adj_inr_inr ⊥ G₂ _ _).mp hadj).2

/-- Sharp characterization of balancedness of `Γ₁ * Γ₂` in the general case `Nonempty V₂ ∧ G₁ ≠ ⊥`.
-/
theorem isBalanced_nbhdCorona_iff_of_nonempty_of_ne_bot {V₁ V₂ : Type*} [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ)
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (hne : G₁ ≠ ⊥) :
    SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ↔
      IsMarkConsistent G₂ σ₂ μ₂ ∧ ∃ π₁ : V₁ → ℤˣ,
        (∀ ⦃u v : V₁⦄ (h : G₁.Adj u v), σ₁.get u v h = π₁ u * π₁ v) ∧
        ∀ i u w : V₁, G₁.Adj i u → G₁.Adj i w → π₁ u * μ₁ u = π₁ w * μ₁ w := by
  classical
  have hadj0 : ∃ u₀ i₀ : V₁, G₁.Adj u₀ i₀ := by
    by_contra hno; push Not at hno; apply hne; ext u v; simp [hno u v]
  constructor
  · intro hbal; obtain ⟨π, hπ⟩ := (SimpleGraph.isBalanced_iff_exists_potential _).mp hbal
    obtain ⟨v₀⟩ := ‹Nonempty V₂›; obtain ⟨u₀, i₀, h₀⟩ := hadj0
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun u ↦ π (.inl u),
      fun u v h ↦ hπ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u) (.inl v) from h),
      fun i u w hiu hiw ↦ ?_⟩
    · have h1 := hπ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u₀) (.inr (v₁, i₀)) from h₀)
      have h2 := hπ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u₀) (.inr (v₂, i₀)) from h₀)
      have h12 := hπ (show (nbhdCoronaGraph G₁ G₂).Adj (.inr (v₁, i₀)) (.inr (v₂, i₀)) from
        ⟨rfl, hv⟩)
      rw [nbhdCoronaSig_get_inl_inr] at h1 h2; rw [nbhdCoronaSig_get_inr_inr] at h12
      have hp (v : V₂) (he : μ₁ u₀ * μ₂ v = π (.inl u₀) * π (.inr (v, i₀))) :
          π (.inr (v, i₀)) = π (.inl u₀) * μ₁ u₀ * μ₂ v := by
        simpa only [← mul_assoc, units_int_mul_self, one_mul] using
          congrArg (π (.inl u₀) * ·) he.symm
      rw [h12, hp v₁ h1, hp v₂ h2]
      calc (π (.inl u₀) * μ₁ u₀ * μ₂ v₁) * (π (.inl u₀) * μ₁ u₀ * μ₂ v₂) =
            (π (.inl u₀) * μ₁ u₀) * (π (.inl u₀) * μ₁ u₀) * (μ₂ v₁ * μ₂ v₂) := by ac_rfl
        _ = μ₂ v₁ * μ₂ v₂ := by rw [units_int_mul_self, one_mul]
    · have h1 := hπ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl u) (.inr (v₀, i)) from hiu.symm)
      have h2 := hπ (show (nbhdCoronaGraph G₁ G₂).Adj (.inl w) (.inr (v₀, i)) from hiw.symm)
      rw [nbhdCoronaSig_get_inl_inr] at h1 h2
      have hp (x : V₁) (hx : μ₁ x * μ₂ v₀ = π (.inl x) * π (.inr (v₀, i))) :
          π (.inl x) * μ₁ x = π (.inr (v₀, i)) * μ₂ v₀ := by
        calc π (.inl x) * μ₁ x = π (.inl x) * ((μ₁ x * μ₂ v₀) * μ₂ v₀) := by
              rw [mul_assoc, units_int_mul_self, mul_one]
          _ = (π (.inl x) * π (.inl x)) * (π (.inr (v₀, i)) * μ₂ v₀) := by rw [hx]; ac_rfl
          _ = π (.inr (v₀, i)) * μ₂ v₀ := by rw [units_int_mul_self, one_mul]
      exact (hp u h1).trans (hp w h2).symm
  · rintro ⟨hμ₂, π₁, hπ₁, hcompat⟩; rw [SimpleGraph.isBalanced_iff_exists_potential]
    let shift : V₁ → ℤˣ := fun i ↦
      if hex : ∃ u, G₁.Adj i u then π₁ hex.choose * μ₁ hex.choose else 1
    let π : V₁ ⊕ (V₂ × V₁) → ℤˣ := fun x ↦ match x with
      | .inl u => π₁ u | .inr p => shift p.2 * μ₂ p.1
    have hcross (u : V₁) (p : V₂ × V₁) (hui : G₁.Adj p.2 u) :
        μ₁ u * μ₂ p.1 = π₁ u * (shift p.2 * μ₂ p.1) := by
      have hex : ∃ w, G₁.Adj p.2 w := ⟨u, hui⟩
      rw [show shift p.2 = π₁ u * μ₁ u from by
        simp only [shift, hex, ↓reduceDIte]
        exact (hcompat p.2 u hex.choose hui hex.choose_spec).symm,
        ← mul_assoc, ← mul_assoc (π₁ u) (π₁ u), units_int_mul_self, one_mul]
    refine ⟨π, fun x y h ↦ ?_⟩; cases x <;> cases y
    · exact hπ₁ ((nbhdCoronaGraph_adj_inl_inl G₁ G₂ _ _).mp h)
    · rw [nbhdCoronaSig_get_inl_inr]
      exact hcross _ _ ((nbhdCoronaGraph_adj_inl_inr G₁ G₂ _ _).mp h).symm
    · rw [nbhdCoronaSig_get_inr_inl]
      exact (hcross _ _ ((nbhdCoronaGraph_adj_inr_inl G₁ G₂ _ _).mp h)).trans (mul_comm _ _)
    · rename_i p₁ p₂; have hp := (nbhdCoronaGraph_adj_inr_inr G₁ G₂ p₁ p₂).mp h
      rw [nbhdCoronaSig_get_inr_inr, hμ₂.get_eq hp.2]
      change μ₂ p₁.1 * μ₂ p₂.1 = (shift p₁.2 * μ₂ p₁.1) * (shift p₂.2 * μ₂ p₂.1)
      rw [hp.1]
      calc μ₂ p₁.1 * μ₂ p₂.1 = (shift p₂.2 * shift p₂.2) * (μ₂ p₁.1 * μ₂ p₂.1) := by
            rw [units_int_mul_self, one_mul]
        _ = (shift p₂.2 * μ₂ p₁.1) * (shift p₂.2 * μ₂ p₂.1) := by ac_rfl

/-- Sharp full characterization of balancedness of `nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂` across all
vertex-set and edge-set regimes. -/
theorem isBalanced_nbhdCorona_iff {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (σ₁ : G₁.EdgeLabeling ℤˣ) (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) :
    SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) ↔
      (IsEmpty V₂ → SimpleGraph.IsBalanced σ₁) ∧
      (G₁ = ⊥ → Nonempty V₁ → Nonempty V₂ → SimpleGraph.IsBalanced σ₂) ∧
      (Nonempty V₂ → G₁ ≠ ⊥ → IsMarkConsistent G₂ σ₂ μ₂ ∧ ∃ π₁ : V₁ → ℤˣ,
        (∀ ⦃u v : V₁⦄ (h : G₁.Adj u v), σ₁.get u v h = π₁ u * π₁ v) ∧
        ∀ i u w : V₁, G₁.Adj i u → G₁.Adj i w → π₁ u * μ₁ u = π₁ w * μ₁ w) := by
  refine ⟨fun hb ↦ ⟨fun _ ↦ (isBalanced_nbhdCorona_iff_of_isEmpty_right G₁ G₂ σ₁ σ₂ μ₁ μ₂).mp hb,
      fun hbot hV₁ hV₂ ↦ (isBalanced_nbhdCorona_iff_of_bot_left G₁ G₂ σ₁ σ₂ μ₁ μ₂ hbot).mp
        hb hV₁ hV₂,
      fun _ hne ↦ (isBalanced_nbhdCorona_iff_of_nonempty_of_ne_bot G₁ G₂ σ₁ σ₂ μ₁ μ₂ hne).mp hb⟩,
    fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  rcases isEmpty_or_nonempty V₂ with hV₂ | hV₂
  · exact (isBalanced_nbhdCorona_iff_of_isEmpty_right G₁ G₂ σ₁ σ₂ μ₁ μ₂).mpr (h1 hV₂)
  · by_cases hbot : G₁ = ⊥
    · exact (isBalanced_nbhdCorona_iff_of_bot_left G₁ G₂ σ₁ σ₂ μ₁ μ₂ hbot).mpr (h2 hbot)
    · exact (isBalanced_nbhdCorona_iff_of_nonempty_of_ne_bot G₁ G₂ σ₁ σ₂ μ₁ μ₂ hbot).mpr
        (h3 hV₂ hbot)

end Balancedness

/-! ### 5. Concrete `C₄ * K₂` Counterexample to the Unconditional Unbalancedness Converse -/

section Counterexample

/-- All-negative edge signature assigning `-1` to every edge of `G`. -/
def allNegSig {V : Type*} (G : SimpleGraph V) : G.EdgeLabeling ℤˣ := fun _ ↦ -1

/-- Definitional expansion of `allNegSig`. -/
theorem allNegSig_def {V : Type*} (G : SimpleGraph V) : allNegSig G = fun _ ↦ -1 := rfl

/-- Evaluation of `allNegSig` on adjacent vertices. -/
@[simp, grind =] theorem allNegSig_get {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (allNegSig G).get u v h = -1 := rfl

/-- `(SimpleGraph.cycleGraph 4, allNegSig _)` is `2`-regular. -/
theorem cycleFour_isRegularOfDegree_two : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 :=
  fun v ↦ by fin_cases v <;> decide

/-- `(SimpleGraph.cycleGraph 4, allNegSig _)` is balanced. -/
theorem cycleFour_allNegSig_isBalanced :
    SimpleGraph.IsBalanced (allNegSig (SimpleGraph.cycleGraph 4)) :=
  (SimpleGraph.isBalanced_iff_exists_potential _).mpr
    ⟨fun u ↦ if u.val % 2 = 0 then 1 else -1, fun {u v} h ↦ by
      fin_cases u <;> fin_cases v <;> revert h <;> decide⟩

/-- Every vertex of `(SimpleGraph.cycleGraph 4, allNegSig _)` has canonical mark `+1`. -/
theorem canonicalMark_cycleFour_allNegSig (u : Fin 4) :
    SimpleGraph.canonicalMark (allNegSig (SimpleGraph.cycleGraph 4)) u = 1 := by
  rw [SimpleGraph.canonicalMark_eq_neg_one_pow_negDegree,
    show SimpleGraph.negDegree (allNegSig (SimpleGraph.cycleGraph 4)) u = 2 from by
      fin_cases u <;> decide]; decide

/-- `(SimpleGraph.cycleGraph 4, allNegSig _, canonicalMark _)` has a type-(ii) forbidden edge. -/
theorem cycleFour_allNegSig_hasForbiddenBalancedEdge :
    HasForbiddenBalancedEdge (SimpleGraph.cycleGraph 4) (allNegSig (SimpleGraph.cycleGraph 4))
      (SimpleGraph.canonicalMark (allNegSig (SimpleGraph.cycleGraph 4))) :=
  ⟨0, 1, by decide, .inr (.inl ⟨rfl, canonicalMark_cycleFour_allNegSig 0,
    canonicalMark_cycleFour_allNegSig 1⟩)⟩

/-- Counterexample showing `(C₄, -, +1) * (K₂, +, +1)` is balanced despite connected, regular,
balanced factors and type-(ii) forbidden edges in `C₄`. -/
theorem cycleFourCounterexample_isBalanced_nbhdCorona :
    SimpleGraph.IsBalanced (nbhdCoronaSig (SimpleGraph.cycleGraph 4) (⊤ : SimpleGraph (Fin 2))
      (allNegSig (SimpleGraph.cycleGraph 4))
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2)))
      (SimpleGraph.canonicalMark (allNegSig (SimpleGraph.cycleGraph 4)))
      (SimpleGraph.canonicalMark
        (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))))) := by
  rw [isBalanced_nbhdCorona_iff_of_nonempty_of_ne_bot _ _ _ _ _ _ fun h ↦
    absurd (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1) (by rw [h]; simp)]
  refine ⟨fun u v h ↦ by simp [SimpleGraph.canonicalMark_allPositive],
    fun u ↦ if u.val % 2 = 0 then 1 else -1,
    fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide, fun i u w hiu hiw ↦ ?_⟩
  rw [canonicalMark_cycleFour_allNegSig u, canonicalMark_cycleFour_allNegSig w, mul_one, mul_one]
  fin_cases i <;> fin_cases u <;> fin_cases w <;> revert hiu hiw <;> decide

end Counterexample

end Papers.arxiv_2310_12814
