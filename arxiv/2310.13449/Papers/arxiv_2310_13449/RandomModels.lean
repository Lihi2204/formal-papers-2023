module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v2), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2310_13449.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure Benchmarks, Hyperedge Densities, Complements, and Random Hypergraph Laws

Concrete evaluations of associated and lower-associated simplicial/independence closures on finite
and infinite vertex sets (`Fin 3` and `$\mathbb{Z}$`), hyperedge dimension densities, external and
co-external faces, De Morgan complement dualities, and probability mass function pushforward
identities for random hypergraphs, random simplicial complexes, and random independence hypergraphs
from `arXiv:2310.13449v2` under standard Lean axioms.

## Main declarations

- **Concrete closure evaluations**: `exampleFin3First`, `exampleFin3First_closures`,
  `exampleFin3Second`, `exampleFin3Second_closures`, `consecutiveTripleHypergraph`,
  `consecutiveTripleHypergraph_lowerSimplicial`, `consecutiveTripleHypergraph_upperSimplicial`,
  `consecutiveTripleHypergraph_lowerIndependence`, `consecutiveTripleHypergraph_upperIndependence`,
  `cardIntervalHypergraph`, `cardIntervalHypergraph_lowerSimplicial_int`,
  `cardIntervalHypergraph_upperSimplicial_int`, `cardIntervalHypergraph_lowerIndependence_int`,
  `cardIntervalHypergraph_upperIndependence_int`.
- **Hyperedge densities**: `dimDensity`, `hypergraphDensity`, `sum_ncard_finEdgesOfDim`,
  `sum_choose_succ_eq_two_pow_sub_one`.
- **External/co-external faces and complement dualities**: `externalFaces`, `simplicialCompl`,
  `IndependenceHypergraph.coexternalFaces`, `IndependenceHypergraph.compl`, `finCompl`,
  `lowerSimplicial_eq_iff`, `lowerIndependence_eq_iff`,
  `upperSimplicial_compl_eq_lowerIndependence_finCompl`,
  `upperIndependence_compl_eq_lowerSimplicial_finCompl`.
- **Random hypergraph and complex probability models**: `FinsetHypergraph`,
  `randomHypergraphProb`, `randomSimplicialProb`, `randomIndependenceProb`,
  `randomHypergraphPMF`, `randomSimplicialPMF`, `randomIndependencePMF`,
  `map_lowerSimplicial_randomHypergraphPMF`, `map_lowerIndependence_randomHypergraphPMF`,
  `map_finCompl_randomHypergraphPMF`, `map_upperSimplicial_compl_randomHypergraphPMF`,
  `map_upperIndependence_compl_randomHypergraphPMF`.

## Source correspondence

- Section 4.3 (`main.tex`, lines 1889–1970):
  `exampleFin3First_closures`, `exampleFin3Second_closures`,
  `consecutiveTripleHypergraph_lowerSimplicial`, `consecutiveTripleHypergraph_upperSimplicial`,
  `consecutiveTripleHypergraph_lowerIndependence`, `consecutiveTripleHypergraph_upperIndependence`,
  `cardIntervalHypergraph_lowerSimplicial_int`, `cardIntervalHypergraph_upperSimplicial_int`,
  `cardIntervalHypergraph_lowerIndependence_int`, `cardIntervalHypergraph_upperIndependence_int`.
- Section 6.1 (`\label{s5}`, lines 2159–2233): `dimDensity`, `hypergraphDensity`,
  `sum_ncard_finEdgesOfDim`, `sum_choose_succ_eq_two_pow_sub_one`, `externalFaces`,
  `IndependenceHypergraph.coexternalFaces`, `lowerSimplicial_eq_iff`, `lowerIndependence_eq_iff`,
  `finCompl`, `upperSimplicial_compl_eq_lowerIndependence_finCompl`,
  `upperIndependence_compl_eq_lowerSimplicial_finCompl`,
  `sum_randomHypergraphProb_lowerSimplicial`, `sum_randomHypergraphProb_lowerIndependence`,
  `randomHypergraphProb_finCompl`, `sum_randomHypergraphProb_upperSimplicial_compl`,
  `sum_randomHypergraphProb_upperIndependence_compl`, `map_lowerSimplicial_randomHypergraphPMF`,
  `map_lowerIndependence_randomHypergraphPMF`, `map_finCompl_randomHypergraphPMF`,
  `map_upperSimplicial_compl_randomHypergraphPMF`,
  `map_upperIndependence_compl_randomHypergraphPMF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13449

open scoped BigOperators ENNReal Hypergraph PreAbstractSimplicialComplex

private lemma preSimplicial_mem_faces {V : Type*} {K : PreAbstractSimplicialComplex V}
    {σ : Finset V} : σ ∈ K.faces ↔ σ ∈ K := Iff.rfl
private lemma preSimplicial_faces_bot {V : Type*} :
    (⊥ : PreAbstractSimplicialComplex V).faces = ∅ := rfl
private lemma preSimplicial_faces_top {V : Type*} :
    (⊤ : PreAbstractSimplicialComplex V).faces = {σ : Finset V | σ.Nonempty} := rfl

/-! ### 1. Concrete closure evaluations on `Fin 3` and `$\mathbb{Z}$` -/

section Examples
/-- First concrete hypergraph `$H_1 = \{\{0,1\}, \{0,2\}, \{0\}, \{1\}\}$` on `Fin 3`. -/
def exampleFin3First : Hypergraph (Fin 3) :=
  ofFinsets (({{0, 1}, {0, 2}, {0}, {1}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))
lemma exampleFin3First_def : exampleFin3First =
    ofFinsets (({{0, 1}, {0, 2}, {0}, {1}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := rfl
/-- Second concrete hypergraph `$H_2 = \{\{0,1,2\}, \{0,1\}, \{2\}\}$` on `Fin 3`. -/
def exampleFin3Second : Hypergraph (Fin 3) :=
  ofFinsets (({{0, 1, 2}, {0, 1}, {2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3)))
lemma exampleFin3Second_def : exampleFin3Second =
    ofFinsets (({{0, 1, 2}, {0, 1}, {2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := rfl
private lemma set_eq_of_finset_filter {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    {S : Set α} {T : Finset α} (hP : ∀ x, x ∈ S ↔ P x) (hT : Finset.univ.filter P = T) :
    S = (T : Set α) := by ext x; rw [hP, Finset.mem_coe, ← hT, Finset.mem_filter]; simp

/-- Explicit evaluation of `$\Delta H_1, \delta H_1, \bar\Delta H_1, \bar\delta H_1$` on `Fin 3`. -/
theorem exampleFin3First_closures :
    (upperSimplicial exampleFin3First).faces = {{0, 1}, {0, 2}, {0}, {1}, {2}} ∧
      (lowerSimplicial exampleFin3First).faces = {{0, 1}, {0}, {1}} ∧
      (upperIndependence exampleFin3First).faces =
        {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {1}} ∧
      (lowerIndependence exampleFin3First).faces = ∅ := by
  let S : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {0}, {1}}
  have hfin : ∀ σ, σ ∈ finEdges exampleFin3First ↔ σ ∈ S ∧ σ.Nonempty := fun σ ↦ by
    simp [exampleFin3First_def, S]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (set_eq_of_finset_filter (T := {{0, 1}, {0, 2}, {0}, {1}, {2}})
      (P := fun σ ↦ σ.Nonempty ∧ ∃ τ, (τ ∈ S ∧ τ.Nonempty) ∧ σ ⊆ τ)
      (fun σ ↦ by rw [preSimplicial_mem_faces, mem_upperSimplicial_iff]; simp [hfin])
      (by decide)).trans (by ext σ; simp)
  · exact (set_eq_of_finset_filter (T := {{0, 1}, {0}, {1}})
      (P := fun σ ↦ (σ ∈ S ∧ σ.Nonempty) ∧ ∀ τ, τ.Nonempty → τ ⊆ σ → τ ∈ S ∧ τ.Nonempty)
      (fun σ ↦ by rw [preSimplicial_mem_faces, mem_lowerSimplicial_iff]; simp [hfin])
      (by decide)).trans (by ext σ; simp)
  · exact (set_eq_of_finset_filter (T := {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {1}})
      (P := fun σ ↦ ∃ τ, (τ ∈ S ∧ τ.Nonempty) ∧ τ ⊆ σ)
      (fun σ ↦ by simp [hfin]) (by decide)).trans (by ext σ; simp)
  · exact (set_eq_of_finset_filter (T := ∅)
      (P := fun σ ↦ (σ ∈ S ∧ σ.Nonempty) ∧ ∀ τ, σ ⊆ τ → τ ∈ S ∧ τ.Nonempty)
      (fun σ ↦ by simp [hfin]) (by decide)).trans (by ext σ; simp)
/-- Explicit evaluation of `$\Delta H_2, \delta H_2, \bar\Delta H_2, \bar\delta H_2$` on `Fin 3`. -/
theorem exampleFin3Second_closures :
    upperSimplicial exampleFin3Second = ⊤ ∧
      (lowerSimplicial exampleFin3Second).faces = {{2}} ∧
      (upperIndependence exampleFin3Second).faces = {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {2}} ∧
      (lowerIndependence exampleFin3Second).faces = {{0, 1, 2}, {0, 1}} := by
  let S : Finset (Finset (Fin 3)) := {{0, 1, 2}, {0, 1}, {2}}
  have hfin : ∀ σ, σ ∈ finEdges exampleFin3Second ↔ σ ∈ S ∧ σ.Nonempty := fun σ ↦ by
    simp [exampleFin3Second_def, S]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply PreAbstractSimplicialComplex.ext; rw [preSimplicial_faces_top]
    exact (set_eq_of_finset_filter (T := Finset.univ.filter Finset.Nonempty)
      (P := fun σ ↦ σ.Nonempty ∧ ∃ τ, (τ ∈ S ∧ τ.Nonempty) ∧ σ ⊆ τ)
      (fun σ ↦ by rw [preSimplicial_mem_faces, mem_upperSimplicial_iff]; simp [hfin])
      (by decide)).trans (by ext σ; simp)
  · exact (set_eq_of_finset_filter (T := {{2}})
      (P := fun σ ↦ (σ ∈ S ∧ σ.Nonempty) ∧ ∀ τ, τ.Nonempty → τ ⊆ σ → τ ∈ S ∧ τ.Nonempty)
      (fun σ ↦ by rw [preSimplicial_mem_faces, mem_lowerSimplicial_iff]; simp [hfin])
      (by decide)).trans (by ext σ; simp)
  · exact (set_eq_of_finset_filter (T := {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {2}})
      (P := fun σ ↦ ∃ τ, (τ ∈ S ∧ τ.Nonempty) ∧ τ ⊆ σ)
      (fun σ ↦ by simp [hfin]) (by decide)).trans (by ext σ; simp)
  · exact (set_eq_of_finset_filter (T := {{0, 1, 2}, {0, 1}})
      (P := fun σ ↦ (σ ∈ S ∧ σ.Nonempty) ∧ ∀ τ, σ ⊆ τ → τ ∈ S ∧ τ.Nonempty)
      (fun σ ↦ by simp [hfin]) (by decide)).trans (by ext σ; simp)

/-- Infinite hypergraph `$\{\{i\} \mid i \in \mathbb{Z}\} \cup \{\{i, i+1, i+2\} \mid i \in
\mathbb{Z}\}$` on `$\mathbb{Z}$`. -/
def consecutiveTripleHypergraph : Hypergraph ℤ :=
  ofFinsets ({σ | ∃ i : ℤ, σ = {i}} ∪ {σ | ∃ i : ℤ, σ = {i, i + 1, i + 2}})
lemma consecutiveTripleHypergraph_def : consecutiveTripleHypergraph =
    ofFinsets ({σ | ∃ i : ℤ, σ = {i}} ∪ {σ | ∃ i : ℤ, σ = {i, i + 1, i + 2}}) := rfl
@[simp] theorem finEdges_consecutiveTripleHypergraph :
    finEdges consecutiveTripleHypergraph =
      {σ | ∃ i : ℤ, σ = {i}} ∪ {σ | ∃ i : ℤ, σ = {i, i + 1, i + 2}} := by
  apply finEdges_ofFinsets_of_nonempty
  rintro σ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨i, by simp⟩
private lemma card_pair_succ_int (i : ℤ) : ({i, i + 1} : Finset ℤ).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
private lemma card_consecutive_triple_int (i : ℤ) : ({i, i + 1, i + 2} : Finset ℤ).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
/-- Lower-associated simplicial complex of `consecutiveTripleHypergraph`: only singletons
`$\{i\}$` survive downward closure. -/
theorem consecutiveTripleHypergraph_lowerSimplicial :
    (lowerSimplicial consecutiveTripleHypergraph).faces = {σ : Finset ℤ | ∃ i : ℤ, σ = {i}} := by
  ext σ; rw [preSimplicial_mem_faces, mem_lowerSimplicial_iff, finEdges_consecutiveTripleHypergraph]
  refine ⟨?_, ?_⟩
  · rintro ⟨hmem | ⟨i, rfl⟩, hdown⟩
    · exact hmem
    · have hp := hdown {i, i + 1} ⟨i, by simp⟩ (by intro x; simp; omega)
      rcases hp with ⟨j, hEq⟩ | ⟨j, hEq⟩ <;> have hc := congrArg Finset.card hEq
      · rw [card_pair_succ_int, Finset.card_singleton] at hc; omega
      · rw [card_pair_succ_int, card_consecutive_triple_int] at hc; omega
  · rintro ⟨i, rfl⟩; refine ⟨Or.inl ⟨i, rfl⟩, fun τ hτ hτi ↦ Or.inl ⟨i, ?_⟩⟩
    obtain ⟨x, hx⟩ := hτ; ext y; simp only [Finset.mem_singleton]
    exact ⟨fun hy ↦ Finset.mem_singleton.mp (hτi hy),
      fun hy ↦ hy ▸ (Finset.mem_singleton.mp (hτi hx) ▸ hx)⟩
/-- Associated simplicial complex of `consecutiveTripleHypergraph`: singletons, pairs of distance
`$1$` or `$2$`, and consecutive triples. -/
theorem consecutiveTripleHypergraph_upperSimplicial :
    (upperSimplicial consecutiveTripleHypergraph).faces =
      {σ : Finset ℤ | (∃ i : ℤ, σ = {i}) ∨ (∃ i : ℤ, σ = {i, i + 1} ∨ σ = {i, i + 2}) ∨
        (∃ i : ℤ, σ = {i, i + 1, i + 2})} := by
  ext σ; rw [preSimplicial_mem_faces, mem_upperSimplicial_iff, finEdges_consecutiveTripleHypergraph]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, τ, ⟨i, rfl⟩ | ⟨i, rfl⟩, hστ⟩
    · obtain ⟨x, hx⟩ := hne; refine Or.inl ⟨i, ?_⟩; ext y; simp only [Finset.mem_singleton]
      exact ⟨fun hy ↦ Finset.mem_singleton.mp (hστ hy),
        fun hy ↦ hy ▸ (Finset.mem_singleton.mp (hστ hx) ▸ hx)⟩
    · have hmem : ∀ y ∈ σ, y = i ∨ y = i + 1 ∨ y = i + 2 := fun y hy ↦ by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hστ hy
      by_cases h0 : i ∈ σ <;> by_cases h1 : i + 1 ∈ σ <;> by_cases h2 : i + 2 ∈ σ
      · exact Or.inr (Or.inr ⟨i, Finset.ext fun y ↦ by have := @hmem y; simp; grind⟩)
      · exact Or.inr (Or.inl ⟨i, Or.inl (Finset.ext fun y ↦ by have := @hmem y; simp; grind)⟩)
      · exact Or.inr (Or.inl ⟨i, Or.inr (Finset.ext fun y ↦ by have := @hmem y; simp; grind)⟩)
      · exact Or.inl ⟨i, Finset.ext fun y ↦ by have := @hmem y; simp; grind⟩
      · exact Or.inr (Or.inl ⟨i + 1, Or.inl (Finset.ext fun y ↦ by have := @hmem y; simp; grind)⟩)
      · exact Or.inl ⟨i + 1, Finset.ext fun y ↦ by have := @hmem y; simp; grind⟩
      · exact Or.inl ⟨i + 2, Finset.ext fun y ↦ by have := @hmem y; simp; grind⟩
      · obtain ⟨y, hy⟩ := hne; have := hmem y hy; grind
  · rintro (⟨i, rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨i, by simp⟩, {i}, Or.inl ⟨i, rfl⟩, Finset.Subset.rfl⟩
    · exact ⟨⟨i, by simp⟩, {i, i + 1, i + 2}, Or.inr ⟨i, rfl⟩, by intro x; simp; omega⟩
    · exact ⟨⟨i, by simp⟩, {i, i + 1, i + 2}, Or.inr ⟨i, rfl⟩, by intro x; simp; omega⟩
    · exact ⟨⟨i, by simp⟩, {i, i + 1, i + 2}, Or.inr ⟨i, rfl⟩, Finset.Subset.rfl⟩
/-- Lower-associated independence hypergraph of `consecutiveTripleHypergraph` is empty. -/
theorem consecutiveTripleHypergraph_lowerIndependence :
    lowerIndependence consecutiveTripleHypergraph = ⊥ := by
  ext σ; rw [IndependenceHypergraph.mem_faces, IndependenceHypergraph.faces_bot]
  simp only [Set.mem_empty_iff_false, iff_false, mem_lowerIndependence_iff, not_and]
  intro _ hup; obtain ⟨τ, hστ, hτcard⟩ :=
    Infinite.exists_superset_card_eq σ (max σ.card 4) (le_max_left _ _)
  have hmem := hup τ hστ; rw [finEdges_consecutiveTripleHypergraph] at hmem
  rcases hmem with ⟨i, hEq⟩ | ⟨i, hEq⟩
  · subst hEq; rw [Finset.card_singleton] at hτcard; omega
  · subst hEq; rw [card_consecutive_triple_int] at hτcard; omega
/-- Associated independence hypergraph of `consecutiveTripleHypergraph` is the full independence
hypergraph `$\Delta[\mathbb{Z}]$`. -/
theorem consecutiveTripleHypergraph_upperIndependence :
    upperIndependence consecutiveTripleHypergraph = ⊤ := by
  ext σ; rw [IndependenceHypergraph.mem_faces, IndependenceHypergraph.mem_faces,
    IndependenceHypergraph.mem_top_iff, mem_upperIndependence_iff,
    finEdges_consecutiveTripleHypergraph]
  refine ⟨fun ⟨τ, hτ, hτσ⟩ ↦ ?_,
    fun ⟨i, hi⟩ ↦ ⟨{i}, Or.inl ⟨i, rfl⟩, Finset.singleton_subset_iff.mpr hi⟩⟩
  rcases hτ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨i, hτσ (by simp)⟩

/-- Cardinality-interval hypergraph `$\{\sigma \subset V \mid a \le |\sigma| \le b\}$`. -/
def cardIntervalHypergraph (V : Type*) (a : ℕ) (b : ℕ∞) : Hypergraph V :=
  ofFinsets {σ : Finset V | a ≤ σ.card ∧ (σ.card : ℕ∞) ≤ b}
lemma cardIntervalHypergraph_def (V : Type*) (a : ℕ) (b : ℕ∞) :
    cardIntervalHypergraph V a b = ofFinsets {σ : Finset V | a ≤ σ.card ∧ (σ.card : ℕ∞) ≤ b} := rfl
@[simp] theorem finEdges_cardIntervalHypergraph {V : Type*} {a : ℕ} {b : ℕ∞} (ha : 1 ≤ a) :
    finEdges (cardIntervalHypergraph V a b) =
      {σ : Finset V | a ≤ σ.card ∧ (σ.card : ℕ∞) ≤ b} :=
  finEdges_ofFinsets_of_nonempty fun _ hσ ↦
    Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (ha.trans hσ.1))
/-- Lower-associated simplicial complex of `cardIntervalHypergraph ℤ a b`. -/
theorem cardIntervalHypergraph_lowerSimplicial_int {a : ℕ} {b : ℕ∞} (ha : 1 ≤ a) :
    (1 < a → lowerSimplicial (cardIntervalHypergraph ℤ a b) = ⊥) ∧
      (a = 1 → (lowerSimplicial (cardIntervalHypergraph ℤ a b)).faces =
        finEdges (cardIntervalHypergraph ℤ a b)) := by
  refine ⟨fun ha1 ↦ ?_, fun ha1 ↦ ?_⟩
  · apply PreAbstractSimplicialComplex.ext
    ext σ; rw [preSimplicial_mem_faces, preSimplicial_faces_bot]
    simp only [Set.mem_empty_iff_false, iff_false, mem_lowerSimplicial_iff, not_and]
    intro hσ hdown; obtain ⟨x, hx⟩ := hσ.1
    have hmem := hdown {x} (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx)
    rw [finEdges_cardIntervalHypergraph ha] at hmem
    have hcard : ({x} : Finset ℤ).card = 1 := Finset.card_singleton x
    have hle : a ≤ ({x} : Finset ℤ).card := hmem.1; omega
  · subst ha1; ext σ
    rw [preSimplicial_mem_faces, mem_lowerSimplicial_iff, finEdges_cardIntervalHypergraph le_rfl]
    exact ⟨fun h ↦ h.1, fun ⟨h1, hsb⟩ ↦ ⟨⟨h1, hsb⟩, fun τ hτ hτσ ↦
      ⟨Finset.card_pos.mpr hτ, (Nat.cast_le.mpr (Finset.card_le_card hτσ)).trans hsb⟩⟩⟩
/-- Associated simplicial complex of `cardIntervalHypergraph ℤ a b` for `$1 \le a \le b$`. -/
theorem cardIntervalHypergraph_upperSimplicial_int {a : ℕ} {b : ℕ∞}
    (ha : 1 ≤ a) (hab : (a : ℕ∞) ≤ b) :
    (upperSimplicial (cardIntervalHypergraph ℤ a b)).faces =
      {σ : Finset ℤ | σ.Nonempty ∧ (σ.card : ℕ∞) ≤ b} := by
  ext τ; rw [preSimplicial_mem_faces, mem_upperSimplicial_iff, finEdges_cardIntervalHypergraph ha]
  refine ⟨fun ⟨hτ, σ, ⟨_, hσb⟩, hτσ⟩ ↦ ⟨hτ, (Nat.cast_le.mpr (Finset.card_le_card hτσ)).trans hσb⟩,
    fun ⟨hτ, hτb⟩ ↦ ⟨hτ, ?_⟩⟩
  by_cases hcard : a ≤ τ.card
  · exact ⟨τ, ⟨hcard, hτb⟩, Finset.Subset.rfl⟩
  · obtain ⟨σ, hτσ, hσcard⟩ := Infinite.exists_superset_card_eq τ a (by omega)
    exact ⟨σ, ⟨by omega, by simpa [hσcard] using hab⟩, hτσ⟩
/-- Lower-associated independence hypergraph of `cardIntervalHypergraph ℤ a b`. -/
theorem cardIntervalHypergraph_lowerIndependence_int {a : ℕ} {b : ℕ∞} (ha : 1 ≤ a) :
    (b ≠ ⊤ → lowerIndependence (cardIntervalHypergraph ℤ a b) = ⊥) ∧
      (b = ⊤ → (lowerIndependence (cardIntervalHypergraph ℤ a b)).faces =
        {σ : Finset ℤ | a ≤ σ.card}) := by
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    ext σ; rw [IndependenceHypergraph.mem_faces, IndependenceHypergraph.faces_bot]
    simp only [Set.mem_empty_iff_false, iff_false, mem_lowerIndependence_iff, not_and]
    intro _ hup; obtain ⟨τ, hστ, hτcard⟩ :=
      Infinite.exists_superset_card_eq σ (max σ.card (m + 1)) (le_max_left _ _)
    have hmem := hup τ hστ; rw [finEdges_cardIntervalHypergraph ha] at hmem
    have hle : τ.card ≤ m := Nat.cast_le.mp hmem.2; omega
  · subst hb; ext σ; rw [IndependenceHypergraph.mem_faces, mem_lowerIndependence_iff,
      finEdges_cardIntervalHypergraph ha]
    exact ⟨fun h ↦ h.1.1,
      fun h ↦ ⟨⟨h, le_top⟩, fun τ hστ ↦ ⟨h.trans (Finset.card_le_card hστ), le_top⟩⟩⟩
/-- Associated independence hypergraph of `cardIntervalHypergraph ℤ a b`. -/
theorem cardIntervalHypergraph_upperIndependence_int {a : ℕ} {b : ℕ∞}
    (ha : 1 ≤ a) (hab : (a : ℕ∞) ≤ b) :
    (upperIndependence (cardIntervalHypergraph ℤ a b)).faces = {σ : Finset ℤ | a ≤ σ.card} := by
  ext τ; rw [IndependenceHypergraph.mem_faces, mem_upperIndependence_iff,
    finEdges_cardIntervalHypergraph ha]
  refine ⟨fun ⟨σ, ⟨haσ, _⟩, hστ⟩ ↦ haσ.trans (Finset.card_le_card hστ), fun haτ ↦ ?_⟩
  obtain ⟨σ, hστ, hσcard⟩ := Finset.exists_subset_card_eq haτ
  exact ⟨σ, ⟨by omega, by simpa [hσcard] using hab⟩, hστ⟩
end Examples

/-! ### 2. Hyperedge densities and cardinality partitions on finite vertex sets -/

section Densities
variable {V : Type*} [Fintype V]
/-- The `$n$`-hyperedge density `$m_n(H) = |H_n| / \binom{|V|}{n+1}$` of `$H$` on finite `$V$`. -/
noncomputable def dimDensity (H : Hypergraph V) (n : ℕ) : ℝ :=
  ((finEdgesOfDim H n).ncard : ℝ) / ((Fintype.card V).choose (n + 1) : ℝ)
lemma dimDensity_def (H : Hypergraph V) (n : ℕ) :
    dimDensity H n = ((finEdgesOfDim H n).ncard : ℝ) / ((Fintype.card V).choose (n + 1) : ℝ) := rfl
/-- The total hyperedge density `$m(H) = |\mathrm{finEdges}\,H| / (2^{|V|} - 1)$` of `$H$` on
finite `$V$`. -/
noncomputable def hypergraphDensity (H : Hypergraph V) : ℝ :=
  ((finEdges H).ncard : ℝ) / ((2 : ℝ) ^ Fintype.card V - 1)
lemma hypergraphDensity_def (H : Hypergraph V) :
    hypergraphDensity H = ((finEdges H).ncard : ℝ) / ((2 : ℝ) ^ Fintype.card V - 1) := rfl
private lemma ncard_finEdgesOfDim_le (H : Hypergraph V) (n : ℕ) :
    (finEdgesOfDim H n).ncard ≤ (Fintype.card V).choose (n + 1) := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_le_card fun σ hσ ↦ ?_
  rw [Set.Finite.mem_toFinset, mem_finEdgesOfDim_iff] at hσ
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ, hσ.2⟩
/-- The `$n$`-hyperedge density `dimDensity H n` is always nonnegative. -/
theorem dimDensity_nonneg (H : Hypergraph V) (n : ℕ) : 0 ≤ dimDensity H n := by
  rw [dimDensity_def]; positivity
/-- When `$n + 1 \le |V|$` (so `$\binom{|V|}{n+1} > 0$`), `dimDensity H n ≤ 1`. -/
theorem dimDensity_le_one (H : Hypergraph V) {n : ℕ} (hn : n + 1 ≤ Fintype.card V) :
    dimDensity H n ≤ 1 := by
  rw [dimDensity_def]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos hn))).mpr
    (Nat.cast_le.mpr (ncard_finEdgesOfDim_le H n))
/-- Partition of finite hyperedge count by dimension:
`$\sum_{n < |V|} |H_n| = |\mathrm{finEdges}\,H|$`. -/
theorem sum_ncard_finEdgesOfDim (H : Hypergraph V) :
    ∑ n ∈ Finset.range (Fintype.card V), (finEdgesOfDim H n).ncard = (finEdges H).ncard := by
  classical
  set S := (finEdges H).toFinite.toFinset
  rw [Set.ncard_eq_toFinset_card (finEdges H) (Set.toFinite _)]
  have hmaps : ∀ σ ∈ S, σ.card - 1 ∈ Finset.range (Fintype.card V) := fun σ hσ ↦ by
    have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (((Set.Finite.mem_toFinset _).mp hσ).1)
    have hle : σ.card ≤ Fintype.card V := Finset.card_le_univ σ
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card (finEdgesOfDim H n) (Set.toFinite _)]; congr 1; ext σ
  simp only [Set.Finite.mem_toFinset, mem_finEdgesOfDim_iff, Finset.mem_filter, S, mem_finEdges_iff]
  refine ⟨fun ⟨he, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), he⟩, by omega⟩, ?_⟩
  rintro ⟨⟨hne, he⟩, hsub⟩; have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hne; exact ⟨he, by omega⟩
/-- Binomial sum `$\sum_{n < |V|} \binom{|V|}{n+1} = 2^{|V|} - 1$`. -/
theorem sum_choose_succ_eq_two_pow_sub_one :
    ∑ n ∈ Finset.range (Fintype.card V), (Fintype.card V).choose (n + 1) =
      2 ^ Fintype.card V - 1 := by
  have h := Nat.sum_range_choose (Fintype.card V)
  rw [Finset.sum_range_succ', Nat.choose_zero_right] at h; omega
private lemma ncard_finEdges_le_two_pow_sub_one (H : Hypergraph V) :
    (finEdges H).ncard ≤ 2 ^ Fintype.card V - 1 := by
  rw [← sum_ncard_finEdgesOfDim H, ← sum_choose_succ_eq_two_pow_sub_one (V := V)]
  exact Finset.sum_le_sum fun n _ ↦ ncard_finEdgesOfDim_le H n
/-- The total hyperedge density `hypergraphDensity H` is always nonnegative. -/
theorem hypergraphDensity_nonneg (H : Hypergraph V) : 0 ≤ hypergraphDensity H := by
  rw [hypergraphDensity_def]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := one_le_pow₀ (by norm_num)
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)
/-- On a nonempty finite vertex set `$V$` (so `$2^{|V|} - 1 > 0$`), `hypergraphDensity H ≤ 1`. -/
theorem hypergraphDensity_le_one [Nonempty V] (H : Hypergraph V) : hypergraphDensity H ≤ 1 := by
  rw [hypergraphDensity_def]
  have h2real : (2 : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) Fintype.card_pos
  rw [div_le_one (by linarith)]
  have hcast : ((2 ^ Fintype.card V - 1 : ℕ) : ℝ) = (2 : ℝ) ^ Fintype.card V - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact hcast ▸ Nat.cast_le.mpr (ncard_finEdges_le_two_pow_sub_one H)
end Densities

/-! ### 3. External faces, co-external faces, fiber characterizations, and complement dualities -/

section ExternalAndCompl
variable {V : Type*}
/-- The *external faces* `$E(K)$` of `$K$`: nonempty `$\sigma \notin K$` whose proper nonempty
subsets all lie in `$K$`. -/
def externalFaces (K : PreAbstractSimplicialComplex V) : Set (Finset V) :=
  {σ : Finset V | σ.Nonempty ∧ σ ∉ K ∧ ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K}
lemma externalFaces_def (K : PreAbstractSimplicialComplex V) : externalFaces K =
    {σ : Finset V | σ.Nonempty ∧ σ ∉ K ∧ ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K} := rfl
@[simp, grind =] theorem mem_externalFaces_iff {K : PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ externalFaces K ↔
      σ.Nonempty ∧ σ ∉ K ∧ ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K := Iff.rfl
/-- Faces of `$K$` and external faces of `$K$` are disjoint. -/
theorem disjoint_faces_externalFaces (K : PreAbstractSimplicialComplex V) :
    Disjoint K.faces (externalFaces K) := Set.disjoint_left.mpr fun _ hK hext ↦ hext.2.1 hK
/-- The finitary complement `$\gamma K$` of `$K$` as an independence hypergraph. -/
def simplicialCompl (K : PreAbstractSimplicialComplex V) : IndependenceHypergraph V :=
  ⟨{σ : Finset V | σ.Nonempty ∧ σ ∉ K}, fun _ h ↦ h.1, fun _ _ ⟨hne, hnot⟩ hsub ↦
    ⟨hne.mono hsub, fun hmem ↦ hnot ((K.isRelLowerSet_faces hmem).2 hsub hne)⟩⟩
lemma simplicialCompl_def (K : PreAbstractSimplicialComplex V) :
    (simplicialCompl K).faces = {σ : Finset V | σ.Nonempty ∧ σ ∉ K} := rfl
@[simp, grind =] theorem mem_simplicialCompl_iff {K : PreAbstractSimplicialComplex V}
    {σ : Finset V} : σ ∈ simplicialCompl K ↔ σ.Nonempty ∧ σ ∉ K := Iff.rfl
end ExternalAndCompl

namespace IndependenceHypergraph
section CoexternalAndCompl
variable {V : Type*}
/-- The *co-external faces* `$\bar E(L)$` of `$L$`: nonempty `$\sigma \notin L$` whose proper
finite supersets in `$V$` all lie in `$L$`. -/
def coexternalFaces (L : IndependenceHypergraph V) : Set (Finset V) :=
  {σ : Finset V | σ.Nonempty ∧ σ ∉ L ∧ ∀ τ : Finset V, σ ⊂ τ → τ ∈ L}
lemma coexternalFaces_def (L : IndependenceHypergraph V) :
    L.coexternalFaces = {σ : Finset V | σ.Nonempty ∧ σ ∉ L ∧ ∀ τ : Finset V, σ ⊂ τ → τ ∈ L} := rfl
@[simp, grind =] theorem mem_coexternalFaces_iff {L : IndependenceHypergraph V} {σ : Finset V} :
    σ ∈ L.coexternalFaces ↔ σ.Nonempty ∧ σ ∉ L ∧ ∀ τ : Finset V, σ ⊂ τ → τ ∈ L := Iff.rfl
/-- Faces of `$L$` and co-external faces of `$L$` are disjoint. -/
theorem disjoint_faces_coexternalFaces (L : IndependenceHypergraph V) :
    Disjoint L.faces L.coexternalFaces := Set.disjoint_left.mpr fun _ hL hco ↦ hco.2.1 hL
/-- The finitary complement `$\gamma L$` of `$L$` as a simplicial complex. -/
def compl (L : IndependenceHypergraph V) : PreAbstractSimplicialComplex V :=
  ⟨{σ : Finset V | σ.Nonempty ∧ σ ∉ L}, fun {_} ⟨hne, hnot⟩ ↦
    ⟨hne, fun _ hsub hτne ↦ ⟨hτne, fun hmem ↦ hnot (L.upper_closed hmem hsub)⟩⟩⟩
lemma compl_def (L : IndependenceHypergraph V) :
    L.compl.faces = {σ : Finset V | σ.Nonempty ∧ σ ∉ L} := rfl
@[simp, grind =] theorem mem_compl_iff {L : IndependenceHypergraph V} {σ : Finset V} :
    σ ∈ L.compl ↔ σ.Nonempty ∧ σ ∉ L := Iff.rfl
end CoexternalAndCompl
end IndependenceHypergraph

section FibersAndComplement
variable {V : Type*}
/-- Exact fiber characterization of `$\delta\mathcal{H}$` via faces and external faces. -/
theorem lowerSimplicial_eq_iff {H : Hypergraph V} {K : PreAbstractSimplicialComplex V} :
    lowerSimplicial H = K ↔
      (∀ σ ∈ K, σ ∈ finEdges H) ∧ (∀ σ ∈ externalFaces K, σ ∉ finEdges H) := by
  refine ⟨?_, fun ⟨hK, hext⟩ ↦ le_antisymm ?_ (le_lowerSimplicial_iff.mpr hK)⟩
  · rintro rfl
    exact ⟨fun _ hσ ↦ hσ.1, fun σ ⟨_, hnot, hprop⟩ hmem ↦ hnot ⟨hmem, fun τ hτne hτσ ↦
      (eq_or_ssubset_of_subset hτσ).elim (fun h ↦ h ▸ hmem) (fun h ↦ (hprop τ hτne h).1)⟩⟩
  · suffices ∀ n : ℕ, ∀ σ ∈ lowerSimplicial H, σ.card = n → σ ∈ K from
      fun σ hσ ↦ this σ.card σ hσ rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro σ hσ hcard; by_contra hnot
      exact hext σ ⟨hσ.1.1, hnot, fun τ hτne hτσ ↦ ih τ.card (hcard ▸ Finset.card_lt_card hτσ) τ
        (((lowerSimplicial H).isRelLowerSet_faces hσ).2 hτσ.subset hτne) rfl⟩ hσ.1
/-- Exact fiber characterization of `$\bar\delta\mathcal{H}$` on a finite vertex type. -/
theorem lowerIndependence_eq_iff [Finite V] {H : Hypergraph V} {L : IndependenceHypergraph V} :
    lowerIndependence H = L ↔
      (∀ σ ∈ L, σ ∈ finEdges H) ∧ (∀ σ ∈ L.coexternalFaces, σ ∉ finEdges H) := by
  let _ := Fintype.ofFinite V
  refine ⟨?_, fun ⟨hL, hco⟩ ↦ le_antisymm ?_ (le_lowerIndependence_iff.mpr hL)⟩
  · rintro rfl
    exact ⟨fun _ hσ ↦ hσ.1, fun σ ⟨_, hnot, hprop⟩ hmem ↦ hnot ⟨hmem, fun τ hστ ↦
      (eq_or_ssubset_of_subset hστ).elim (fun h ↦ h ▸ hmem) (fun h ↦ (hprop τ h).1)⟩⟩
  · suffices ∀ k : ℕ, ∀ σ ∈ lowerIndependence H, Fintype.card V - σ.card = k → σ ∈ L from
      fun σ hσ ↦ this (Fintype.card V - σ.card) σ hσ rfl
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro σ hσ hk; by_contra hnot; refine hco σ ⟨hσ.1.1, hnot, fun τ hστ ↦ ?_⟩ hσ.1
      have hlt : σ.card < τ.card := Finset.card_lt_card hστ
      have hle : τ.card ≤ Fintype.card V := Finset.card_le_univ τ
      exact ih (Fintype.card V - τ.card) (by omega) τ
        ((lowerIndependence H).upper_closed hσ hστ.subset) rfl

/-- The finitary complement `$\gamma\mathcal{H}$` of `$H$` inside `$\Delta[V]$`. -/
def finCompl (H : Hypergraph V) : Hypergraph V :=
  ofFinsets {σ : Finset V | σ.Nonempty ∧ σ ∉ finEdges H}
lemma finCompl_def (H : Hypergraph V) :
    finCompl H = ofFinsets {σ : Finset V | σ.Nonempty ∧ σ ∉ finEdges H} := rfl
@[simp] theorem isFinsetHypergraph_finCompl (H : Hypergraph V) :
    IsFinsetHypergraph (finCompl H) := isFinsetHypergraph_ofFinsets _
@[grind =] theorem mem_finEdges_finCompl_iff {H : Hypergraph V} {σ : Finset V} :
    σ ∈ finEdges (finCompl H) ↔ σ.Nonempty ∧ σ ∉ finEdges H := by
  simp only [finCompl_def, finEdges_ofFinsets, Set.mem_sep_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
@[simp] theorem finEdges_finCompl_finCompl (H : Hypergraph V) :
    finEdges (finCompl (finCompl H)) = finEdges H := by
  ext σ; simp only [mem_finEdges_finCompl_iff, not_and, Classical.not_not]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun h ↦ ⟨h.1, fun _ ↦ h⟩⟩
/-- Involutivity of `$\gamma$` on finset hypergraphs: `$\gamma(\gamma H) = H$`. -/
@[simp] theorem finCompl_finCompl {H : Hypergraph V} (hH : IsFinsetHypergraph H) :
    finCompl (finCompl H) = H :=
  IsFinsetHypergraph.ext (isFinsetHypergraph_finCompl _) hH (finEdges_finCompl_finCompl H)
@[simp] theorem simplicialCompl_toHypergraph_eq_finCompl (K : PreAbstractSimplicialComplex V) :
    (simplicialCompl K).toHypergraph = finCompl (simplicialToHypergraph K) := by
  apply IsFinsetHypergraph.ext (simplicialCompl K).isFinsetHypergraph_toHypergraph
    (isFinsetHypergraph_finCompl _)
  ext σ; rw [IndependenceHypergraph.finEdges_toHypergraph, mem_finEdges_finCompl_iff,
    finEdges_simplicialToHypergraph]; rfl
@[simp] theorem independence_compl_toHypergraph_eq_finCompl (L : IndependenceHypergraph V) :
    simplicialToHypergraph L.compl = finCompl L.toHypergraph := by
  apply IsFinsetHypergraph.ext (isFinsetHypergraph_simplicialToHypergraph _)
    (isFinsetHypergraph_finCompl _)
  ext σ; rw [finEdges_simplicialToHypergraph, mem_finEdges_finCompl_iff,
    IndependenceHypergraph.finEdges_toHypergraph]; rfl
@[simp] theorem compl_simplicialCompl (K : PreAbstractSimplicialComplex V) :
    (simplicialCompl K).compl = K := by
  apply PreAbstractSimplicialComplex.ext
  ext σ; rw [preSimplicial_mem_faces, preSimplicial_mem_faces,
    IndependenceHypergraph.mem_compl_iff, mem_simplicialCompl_iff]
  simp only [not_and, Classical.not_not]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun h ↦ ⟨(K.isRelLowerSet_faces h).1, fun _ ↦ h⟩⟩
@[simp] theorem simplicialCompl_compl (L : IndependenceHypergraph V) :
    simplicialCompl L.compl = L := by
  ext σ; simp only [IndependenceHypergraph.mem_faces, mem_simplicialCompl_iff,
    IndependenceHypergraph.mem_compl_iff, not_and, Classical.not_not]
  exact ⟨fun ⟨hne, h⟩ ↦ h hne, fun h ↦ ⟨L.nonempty_of_mem h, fun _ ↦ h⟩⟩
/-- First De Morgan closure duality `$\gamma\Delta\mathcal{H} = \bar\delta\gamma\mathcal{H}$`. -/
theorem upperSimplicial_compl_eq_lowerIndependence_finCompl (H : Hypergraph V) :
    simplicialCompl (upperSimplicial H) = lowerIndependence (finCompl H) := by
  ext σ; simp only [IndependenceHypergraph.mem_faces, mem_simplicialCompl_iff,
    mem_upperSimplicial_iff, mem_lowerIndependence_iff, mem_finEdges_finCompl_iff]
  refine ⟨fun ⟨hne, hnot⟩ ↦ ⟨⟨hne, fun hσ ↦ hnot ⟨hne, σ, hσ, Finset.Subset.rfl⟩⟩,
    fun τ hστ ↦ ⟨hne.mono hστ, fun hτ ↦ hnot ⟨hne, τ, hτ, hστ⟩⟩⟩, ?_⟩
  rintro ⟨⟨hne, _⟩, hup⟩; exact ⟨hne, fun ⟨_, τ, hτ, hστ⟩ ↦ (hup τ hστ).2 hτ⟩
/-- Hypergraph-level form of `$\gamma\Delta\mathcal{H} = \bar\delta\gamma\mathcal{H}$`. -/
theorem finEdges_finCompl_upperSimplicial (H : Hypergraph V) :
    finEdges (finCompl (simplicialToHypergraph (upperSimplicial H))) =
      (lowerIndependence (finCompl H)).faces := by
  rw [← simplicialCompl_toHypergraph_eq_finCompl, IndependenceHypergraph.finEdges_toHypergraph,
    upperSimplicial_compl_eq_lowerIndependence_finCompl]
/-- Second De Morgan closure duality `$\gamma\bar\Delta\mathcal{H} = \delta\gamma\mathcal{H}$`. -/
theorem upperIndependence_compl_eq_lowerSimplicial_finCompl (H : Hypergraph V) :
    (upperIndependence H).compl = lowerSimplicial (finCompl H) := by
  apply PreAbstractSimplicialComplex.ext
  ext σ; rw [preSimplicial_mem_faces, preSimplicial_mem_faces]
  simp only [IndependenceHypergraph.mem_compl_iff, mem_upperIndependence_iff,
    mem_lowerSimplicial_iff, mem_finEdges_finCompl_iff]
  refine ⟨fun ⟨hne, hnot⟩ ↦ ⟨⟨hne, fun hσ ↦ hnot ⟨σ, hσ, Finset.Subset.rfl⟩⟩,
    fun τ hτne hτσ ↦ ⟨hτne, fun hτ ↦ hnot ⟨τ, hτ, hτσ⟩⟩⟩, ?_⟩
  rintro ⟨⟨hne, _⟩, hdown⟩; exact ⟨hne, fun ⟨τ, hτ, hτσ⟩ ↦ (hdown τ hτ.1 hτσ).2 hτ⟩
/-- Hypergraph-level form of `$\gamma\bar\Delta\mathcal{H} = \delta\gamma\mathcal{H}$`. -/
theorem finEdges_finCompl_upperIndependence (H : Hypergraph V) :
    finEdges (finCompl (upperIndependence H).toHypergraph) =
      (lowerSimplicial (finCompl H)).faces := by
  rw [← independence_compl_toHypergraph_eq_finCompl, finEdges_simplicialToHypergraph,
    upperIndependence_compl_eq_lowerSimplicial_finCompl]
end FibersAndComplement

/-! ### 4. Random hypergraph, simplicial complex, and independence hypergraph laws -/

section RandomModels
variable {V : Type*}
/-- Scoped classical decidable equality on `PreAbstractSimplicialComplex V` for fiber sums. -/
noncomputable scoped instance instDecidableEqPreAbstractSimplicialComplex :
    DecidableEq (PreAbstractSimplicialComplex V) := Classical.decEq _
/-- Scoped finite sample-space instance on `PreAbstractSimplicialComplex V` when `$V$` is
finite. -/
noncomputable scoped instance instFintypePreAbstractSimplicialComplex [Fintype V] :
    Fintype (PreAbstractSimplicialComplex V) :=
  have : Finite (PreAbstractSimplicialComplex V) :=
    Finite.of_injective (SetLike.coe : PreAbstractSimplicialComplex V → Set (Finset V))
      SetLike.coe_injective
  Fintype.ofFinite _
/-- Probability weight `$\mathrm{P}_p(K)$` of a simplicial complex `$K$` on finite `$V$`. -/
noncomputable def randomSimplicialProb [Fintype V] (p : Finset V → ℝ)
    (K : PreAbstractSimplicialComplex V) : ℝ :=
  (∏ σ ∈ K.faces.toFinite.toFinset, p σ) *
    (∏ σ ∈ (externalFaces K).toFinite.toFinset, (1 - p σ))
lemma randomSimplicialProb_def [Fintype V] (p : Finset V → ℝ)
    (K : PreAbstractSimplicialComplex V) : randomSimplicialProb p K =
    (∏ σ ∈ K.faces.toFinite.toFinset, p σ) *
      (∏ σ ∈ (externalFaces K).toFinite.toFinset, (1 - p σ)) := rfl

namespace IndependenceHypergraph
/-- Classical decidable equality on `IndependenceHypergraph V` for fiber sums. -/
noncomputable instance instDecidableEq : DecidableEq (IndependenceHypergraph V) := Classical.decEq _
/-- Finite sample-space instance on `IndependenceHypergraph V` when `$V$` is finite. -/
noncomputable instance instFintype [Fintype V] : Fintype (IndependenceHypergraph V) :=
  have : Finite (IndependenceHypergraph V) :=
    Finite.of_injective (SetLike.coe : IndependenceHypergraph V → Set (Finset V))
      SetLike.coe_injective
  Fintype.ofFinite _
end IndependenceHypergraph

/-- Probability weight `$\mathrm{Q}_p(L)$` of an independence hypergraph `$L$` on finite `$V$`. -/
noncomputable def randomIndependenceProb [Fintype V] (p : Finset V → ℝ)
    (L : IndependenceHypergraph V) : ℝ :=
  (∏ σ ∈ L.faces.toFinite.toFinset, p σ) * (∏ σ ∈ L.coexternalFaces.toFinite.toFinset, (1 - p σ))
lemma randomIndependenceProb_def [Fintype V] (p : Finset V → ℝ) (L : IndependenceHypergraph V) :
    randomIndependenceProb p L = (∏ σ ∈ L.faces.toFinite.toFinset, p σ) *
      (∏ σ ∈ L.coexternalFaces.toFinite.toFinset, (1 - p σ)) := rfl
/-- Scoped classical decidable equality on `Hypergraph V` for fiber sums. -/
noncomputable scoped instance instDecidableEqHypergraph : DecidableEq (Hypergraph V) :=
  Classical.decEq _
/-- Sample space of finset hypergraphs `{H : Hypergraph V // IsFinsetHypergraph H}`. -/
abbrev FinsetHypergraph (V : Type*) := {H : Hypergraph V // IsFinsetHypergraph H}
/-- Equivalence between `FinsetHypergraph V` and sets of nonempty finite subsets of `$V$`. -/
def finsetHypergraphEquivSet (V : Type*) :
    FinsetHypergraph V ≃ Set {σ : Finset V // σ.Nonempty} where
  toFun H := {σ | σ.val ∈ finEdges H.val}
  invFun S := ⟨ofFinsets (Subtype.val '' S), isFinsetHypergraph_ofFinsets _⟩
  left_inv H := by
    apply Subtype.ext; dsimp only
    have hset : Subtype.val '' ({σ : {σ : Finset V // σ.Nonempty} | σ.val ∈ finEdges H.val}) =
        finEdges H.val := by
      ext σ; simp only [Set.mem_image, Subtype.exists]
      exact ⟨fun ⟨_, _, hmem, hEq⟩ ↦ hEq ▸ hmem, fun hmem ↦ ⟨σ, hmem.1, hmem, rfl⟩⟩
    rw [hset, ofFinsets_finEdges H.2]
  right_inv S := by ext ⟨σ, hne⟩; simp [hne]
/-- Scoped finite sample-space instance on `FinsetHypergraph V` when `$V$` is finite. -/
noncomputable scoped instance instFintypeFinsetHypergraph [Fintype V] :
    Fintype (FinsetHypergraph V) :=
  have : Finite (FinsetHypergraph V) := Finite.of_equiv _ (finsetHypergraphEquivSet V).symm
  Fintype.ofFinite _
/-- Complement involution `$\gamma$` restricted to `FinsetHypergraph V`. -/
def FinsetHypergraph.finCompl (H : FinsetHypergraph V) : FinsetHypergraph V :=
  ⟨Papers.arxiv_2310_13449.finCompl H.val, isFinsetHypergraph_finCompl H.val⟩
@[simp] theorem FinsetHypergraph.val_finCompl (H : FinsetHypergraph V) :
    (FinsetHypergraph.finCompl H).val = Papers.arxiv_2310_13449.finCompl H.val := rfl
@[simp] theorem FinsetHypergraph.finCompl_finCompl (H : FinsetHypergraph V) :
    FinsetHypergraph.finCompl (FinsetHypergraph.finCompl H) = H :=
  Subtype.ext (Papers.arxiv_2310_13449.finCompl_finCompl H.2)
private def finsetHypergraphComplEquiv (V : Type*) : FinsetHypergraph V ≃ FinsetHypergraph V :=
  ⟨FinsetHypergraph.finCompl, FinsetHypergraph.finCompl,
    FinsetHypergraph.finCompl_finCompl, FinsetHypergraph.finCompl_finCompl⟩
/-- Probability weight `$\bar{\mathrm{P}}_p(H)$` of a finset hypergraph `$H$` on finite `$V$`. -/
noncomputable def randomHypergraphProb [Fintype V] (p : Finset V → ℝ) (H : FinsetHypergraph V) :
    ℝ := (∏ σ ∈ (finEdges H.val).toFinite.toFinset, p σ) *
  (∏ σ ∈ (finEdges (finCompl H.val)).toFinite.toFinset, (1 - p σ))
lemma randomHypergraphProb_def [Fintype V] (p : Finset V → ℝ) (H : FinsetHypergraph V) :
    randomHypergraphProb p H = (∏ σ ∈ (finEdges H.val).toFinite.toFinset, p σ) *
      (∏ σ ∈ (finEdges (finCompl H.val)).toFinite.toFinset, (1 - p σ)) := rfl
/-- If `$0 \le p(\sigma) \le 1$` on nonempty finsets, then `$0 \le 1 - p(\sigma) \le 1$` on
nonempty finsets. -/
theorem prob_bounds_one_sub {p : Finset V → ℝ}
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ 1 - p σ ∧ 1 - p σ ≤ 1 :=
  fun _ hσ ↦ ⟨by linarith [(hp hσ).2], by linarith [(hp hσ).1]⟩

section AlgebraicIdentities
private lemma sum_powerset_interval_prod {α : Type*} [DecidableEq α] {U A B : Finset α}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : Disjoint A B) (p : α → ℝ) :
    ∑ S ∈ U.powerset with A ⊆ S ∧ Disjoint B S, (∏ x ∈ S, p x) * (∏ x ∈ U \ S, (1 - p x)) =
      (∏ x ∈ A, p x) * (∏ x ∈ B, (1 - p x)) := by
  let R := U \ (A ∪ B)
  have hbij : ∑ T ∈ R.powerset, (∏ x ∈ A ∪ T, p x) * (∏ x ∈ U \ (A ∪ T), (1 - p x)) =
      ∑ S ∈ U.powerset with A ⊆ S ∧ Disjoint B S, (∏ x ∈ S, p x) * (∏ x ∈ U \ S, (1 - p x)) := by
    refine Finset.sum_bij (fun T _ ↦ A ∪ T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T hT; have hTR : T ⊆ R := Finset.mem_powerset.mp hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset hAU (hTR.trans Finset.sdiff_subset), Finset.subset_union_left,
        Finset.disjoint_union_right.mpr ⟨hAB.symm, Finset.disjoint_left.mpr fun x hxB hxT ↦ ?_⟩⟩
      exact (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_right A hxB)
    · intro T₁ hT₁ T₂ hT₂ hEq
      have h₁ : T₁ ⊆ R := Finset.mem_powerset.mp hT₁
      have h₂ : T₂ ⊆ R := Finset.mem_powerset.mp hT₂
      ext x; have hx := Finset.ext_iff.mp hEq x; simp only [Finset.mem_union] at hx
      exact ⟨fun hm ↦ (hx.mp (.inr hm)).resolve_left
          (fun hA ↦ (Finset.mem_sdiff.mp (h₁ hm)).2 (Finset.mem_union_left B hA)),
        fun hm ↦ (hx.mpr (.inr hm)).resolve_left
          (fun hA ↦ (Finset.mem_sdiff.mp (h₂ hm)).2 (Finset.mem_union_left B hA))⟩
    · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S \ A, Finset.mem_powerset.mpr fun x hx ↦ ?_, Finset.union_sdiff_of_subset hS.2.1⟩
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_sdiff.mpr ⟨hS.1 hx.1, fun hxAB ↦
        (Finset.mem_union.mp hxAB).elim hx.2 (Finset.disjoint_right.mp hS.2.2 hx.1)⟩
  rw [← hbij]
  have hterm : ∀ T ∈ R.powerset, (∏ x ∈ A ∪ T, p x) * (∏ x ∈ U \ (A ∪ T), (1 - p x)) =
      ((∏ x ∈ A, p x) * (∏ x ∈ B, (1 - p x))) * ((∏ x ∈ T, p x) * (∏ x ∈ R \ T, (1 - p x))) := by
    intro T hT; have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    have hdisjAT : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
      (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_left B hxA)
    have hsdiff : U \ (A ∪ T) = B ∪ (R \ T) := by
      ext x; have hT' := @hTR x; have hB' := @hBU x; have hAB' := Finset.disjoint_left.mp hAB
      simp only [R, Finset.mem_sdiff, Finset.mem_union] at *; grind
    have hdisjBR : Disjoint B (R \ T) := Finset.disjoint_left.mpr fun x hxB hxRT ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxRT).1).2 (Finset.mem_union_right A hxB)
    rw [Finset.prod_union hdisjAT, hsdiff, Finset.prod_union hdisjBR]; ring
  have hbern : ∑ T ∈ R.powerset, (∏ x ∈ T, p x) * (∏ x ∈ R \ T, (1 - p x)) = 1 := by
    rw [← Finset.prod_add p (fun x ↦ 1 - p x) R]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hbern, mul_one]

variable [Fintype V]
private lemma sum_finsetHypergraph_filter_interval (p : Finset V → ℝ) {A B : Set (Finset V)}
    [DecidablePred fun H : FinsetHypergraph V ↦ A ⊆ finEdges H.val ∧ Disjoint B (finEdges H.val)]
    (hA : ∀ σ ∈ A, σ.Nonempty) (hB : ∀ σ ∈ B, σ.Nonempty) (hAB : Disjoint A B) :
    ∑ H : FinsetHypergraph V with A ⊆ finEdges H.val ∧ Disjoint B (finEdges H.val),
        randomHypergraphProb p H =
      (∏ σ ∈ A.toFinite.toFinset, p σ) * (∏ σ ∈ B.toFinite.toFinset, (1 - p σ)) := by
  classical
  let U : Finset (Finset V) := {σ : Finset V | σ.Nonempty}.toFinite.toFinset
  have hA₀U : A.toFinite.toFinset ⊆ U := fun σ hσ ↦ by
    rw [Set.Finite.mem_toFinset] at hσ ⊢; exact hA σ hσ
  have hB₀U : B.toFinite.toFinset ⊆ U := fun σ hσ ↦ by
    rw [Set.Finite.mem_toFinset] at hσ ⊢; exact hB σ hσ
  have hA₀B₀ : Disjoint A.toFinite.toFinset B.toFinite.toFinset :=
    Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ Set.disjoint_left.mp hAB
      ((Set.Finite.mem_toFinset _).mp h₁) ((Set.Finite.mem_toFinset _).mp h₂)
  rw [← sum_powerset_interval_prod hA₀U hB₀U hA₀B₀ p]
  refine Finset.sum_bij (fun H _ ↦ (finEdges H.val).toFinite.toFinset) ?_ ?_ ?_ ?_
  · intro H hH; rw [Finset.mem_filter] at hH ⊢
    refine ⟨Finset.mem_powerset.mpr fun σ hσ ↦ ?_, fun σ hσ ↦ ?_,
      Finset.disjoint_left.mpr fun σ hσB hσH ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset] at hσ ⊢; exact hσ.1
    · rw [Set.Finite.mem_toFinset]; exact hH.2.1 ((Set.Finite.mem_toFinset _).mp hσ)
    · exact Set.disjoint_left.mp hH.2.2 ((Set.Finite.mem_toFinset _).mp hσB)
        ((Set.Finite.mem_toFinset _).mp hσH)
  · intro H₁ _ H₂ _ hEq; apply Subtype.ext; apply IsFinsetHypergraph.ext H₁.2 H₂.2
    ext σ; simpa using Finset.ext_iff.mp hEq σ
  · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hSne : ∀ σ ∈ (S : Set (Finset V)), σ.Nonempty := fun σ hσ ↦ by
      have hmem := hS.1 hσ; rwa [Set.Finite.mem_toFinset] at hmem
    let H : FinsetHypergraph V := ⟨ofFinsets (S : Set (Finset V)), isFinsetHypergraph_ofFinsets _⟩
    have hHfin : finEdges H.val = (S : Set (Finset V)) := finEdges_ofFinsets_of_nonempty hSne
    refine ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by ext σ; simp [hHfin]⟩
    · rw [hHfin]; exact fun σ hσ ↦ hS.2.1 ((Set.Finite.mem_toFinset _).mpr hσ)
    · rw [hHfin]; exact Set.disjoint_left.mpr fun σ hσB hσS ↦
        Finset.disjoint_left.mp hS.2.2 ((Set.Finite.mem_toFinset _).mpr hσB) hσS
  · intro H _; rw [randomHypergraphProb_def]; congr 2; ext σ
    simp only [Set.Finite.mem_toFinset, mem_finEdges_finCompl_iff, Finset.mem_sdiff, U,
      Set.mem_ofPred]

/-- Total-mass normalization `$\sum_H \bar{\mathrm{P}}_p(H) = 1$`. -/
theorem sum_randomHypergraphProb (p : Finset V → ℝ) :
    ∑ H : FinsetHypergraph V, randomHypergraphProb p H = 1 := by
  classical
  simpa using sum_finsetHypergraph_filter_interval (V := V) p (A := ∅) (B := ∅)
    (by simp) (by simp) disjoint_bot_left
/-- Fiber-sum pushforward identity for lower-associated simplicial complexes:
`$\sum_{\delta H = K} \bar{\mathrm{P}}_p(H) = \mathrm{P}_p(K)$`. -/
theorem sum_randomHypergraphProb_lowerSimplicial (p : Finset V → ℝ)
    (K : PreAbstractSimplicialComplex V) :
    (∑ H : FinsetHypergraph V with lowerSimplicial H.val = K, randomHypergraphProb p H) =
      randomSimplicialProb p K := by
  classical
  have hcongr : (Finset.univ.filter fun H : FinsetHypergraph V ↦ lowerSimplicial H.val = K) =
      Finset.univ.filter fun H : FinsetHypergraph V ↦
        K.faces ⊆ finEdges H.val ∧ Disjoint (externalFaces K) (finEdges H.val) := by
    ext H; simp [lowerSimplicial_eq_iff, Set.subset_def, Set.disjoint_left, preSimplicial_mem_faces]
  rw [hcongr, sum_finsetHypergraph_filter_interval p (A := K.faces) (B := externalFaces K)
    (fun _ hσ ↦ (K.isRelLowerSet_faces hσ).1) (fun _ hσ ↦ hσ.1) (disjoint_faces_externalFaces K),
    randomSimplicialProb_def]
/-- Total-mass normalization `$\sum_K \mathrm{P}_p(K) = 1$`. -/
theorem sum_randomSimplicialProb (p : Finset V → ℝ) :
    (∑ K : PreAbstractSimplicialComplex V, randomSimplicialProb p K) = 1 := by
  simp_rw [← sum_randomHypergraphProb_lowerSimplicial p]
  rw [Finset.sum_fiberwise (s := Finset.univ)
    (g := fun H : FinsetHypergraph V ↦ lowerSimplicial H.val) (f := randomHypergraphProb p),
    sum_randomHypergraphProb]
/-- Fiber-sum pushforward identity for lower-associated independence hypergraphs:
`$\sum_{\bar\delta H = L} \bar{\mathrm{P}}_p(H) = \mathrm{Q}_p(L)$`. -/
theorem sum_randomHypergraphProb_lowerIndependence (p : Finset V → ℝ)
    (L : IndependenceHypergraph V) :
    (∑ H : FinsetHypergraph V with lowerIndependence H.val = L, randomHypergraphProb p H) =
      randomIndependenceProb p L := by
  classical
  have hcongr : (Finset.univ.filter fun H : FinsetHypergraph V ↦ lowerIndependence H.val = L) =
      Finset.univ.filter fun H : FinsetHypergraph V ↦
        L.faces ⊆ finEdges H.val ∧ Disjoint L.coexternalFaces (finEdges H.val) := by
    ext H; simp [lowerIndependence_eq_iff, Set.subset_def, Set.disjoint_left]
  rw [hcongr, sum_finsetHypergraph_filter_interval p (A := L.faces) (B := L.coexternalFaces)
    (fun _ hσ ↦ L.nonempty_of_mem hσ) (fun _ hσ ↦ hσ.1) L.disjoint_faces_coexternalFaces,
    randomIndependenceProb_def]
/-- Total-mass normalization `$\sum_L \mathrm{Q}_p(L) = 1$`. -/
theorem sum_randomIndependenceProb (p : Finset V → ℝ) :
    (∑ L : IndependenceHypergraph V, randomIndependenceProb p L) = 1 := by
  simp_rw [← sum_randomHypergraphProb_lowerIndependence p]
  rw [Finset.sum_fiberwise (s := Finset.univ)
    (g := fun H : FinsetHypergraph V ↦ lowerIndependence H.val) (f := randomHypergraphProb p),
    sum_randomHypergraphProb]
/-- Pointwise complement duality for random hypergraph weights:
`$\bar{\mathrm{P}}_p(\gamma H) = \bar{\mathrm{P}}_{1-p}(H)$`. -/
theorem randomHypergraphProb_finCompl (p : Finset V → ℝ) (H : FinsetHypergraph V) :
    randomHypergraphProb p (FinsetHypergraph.finCompl H) =
      randomHypergraphProb (fun σ ↦ 1 - p σ) H := by
  rw [randomHypergraphProb_def, randomHypergraphProb_def]
  have hcc : (finEdges (finCompl (finCompl H.val))).toFinite.toFinset =
      (finEdges H.val).toFinite.toFinset := by ext σ; simp
  simp only [FinsetHypergraph.val_finCompl, hcc, sub_sub_cancel]; ring
/-- Fiber-sum complement pushforward identity:
`$\sum_{\gamma H' = H} \bar{\mathrm{P}}_p(H') = \bar{\mathrm{P}}_{1-p}(H)$`. -/
theorem sum_randomHypergraphProb_finCompl (p : Finset V → ℝ) (H : FinsetHypergraph V) :
    (∑ H' : FinsetHypergraph V with FinsetHypergraph.finCompl H' = H, randomHypergraphProb p H') =
      randomHypergraphProb (fun σ ↦ 1 - p σ) H := by
  have hfilter :
      (Finset.univ.filter fun H' : FinsetHypergraph V ↦ FinsetHypergraph.finCompl H' = H) =
        {FinsetHypergraph.finCompl H} := by
    ext H'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by rw [← h, FinsetHypergraph.finCompl_finCompl],
      fun h ↦ by rw [h, FinsetHypergraph.finCompl_finCompl]⟩
  rw [hfilter, Finset.sum_singleton, randomHypergraphProb_finCompl]
/-- Fiber-sum pushforward identity for complemented associated simplicial complexes:
`$\sum_{\gamma\Delta H = L} \bar{\mathrm{P}}_p(H) = \mathrm{Q}_{1-p}(L)$`. -/
theorem sum_randomHypergraphProb_upperSimplicial_compl (p : Finset V → ℝ)
    (L : IndependenceHypergraph V) :
    (∑ H : FinsetHypergraph V with simplicialCompl (upperSimplicial H.val) = L,
        randomHypergraphProb p H) =
      randomIndependenceProb (fun σ ↦ 1 - p σ) L := by
  rw [← sum_randomHypergraphProb_lowerIndependence (fun σ ↦ 1 - p σ) L]
  refine Finset.sum_equiv (finsetHypergraphComplEquiv V) (fun H ↦ ?_) (fun H _ ↦ ?_)
  · change H ∈ Finset.univ.filter _ ↔ FinsetHypergraph.finCompl H ∈ Finset.univ.filter _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinsetHypergraph.val_finCompl,
      upperSimplicial_compl_eq_lowerIndependence_finCompl]
  · change randomHypergraphProb p H =
      randomHypergraphProb (fun σ ↦ 1 - p σ) (FinsetHypergraph.finCompl H)
    rw [← randomHypergraphProb_finCompl, FinsetHypergraph.finCompl_finCompl]
/-- Fiber-sum pushforward identity for complemented associated independence hypergraphs:
`$\sum_{\gamma\bar\Delta H = K} \bar{\mathrm{P}}_p(H) = \mathrm{P}_{1-p}(K)$`. -/
theorem sum_randomHypergraphProb_upperIndependence_compl (p : Finset V → ℝ)
    (K : PreAbstractSimplicialComplex V) :
    (∑ H : FinsetHypergraph V with (upperIndependence H.val).compl = K,
        randomHypergraphProb p H) =
      randomSimplicialProb (fun σ ↦ 1 - p σ) K := by
  rw [← sum_randomHypergraphProb_lowerSimplicial (fun σ ↦ 1 - p σ) K]
  refine Finset.sum_equiv (finsetHypergraphComplEquiv V) (fun H ↦ ?_) (fun H _ ↦ ?_)
  · change H ∈ Finset.univ.filter _ ↔ FinsetHypergraph.finCompl H ∈ Finset.univ.filter _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinsetHypergraph.val_finCompl,
      upperIndependence_compl_eq_lowerSimplicial_finCompl]
  · change randomHypergraphProb p H =
      randomHypergraphProb (fun σ ↦ 1 - p σ) (FinsetHypergraph.finCompl H)
    rw [← randomHypergraphProb_finCompl, FinsetHypergraph.finCompl_finCompl]
end AlgebraicIdentities

/-! ### 5. Bundled `PMF` models and `PMF.map` pushforward laws -/

section PMFModels
variable [Fintype V]
/-- Nonnegativity of `$\mathrm{P}_p(K)$` when `$0 \le p(\sigma) \le 1$` on nonempty finsets. -/
theorem randomSimplicialProb_nonneg {p : Finset V → ℝ}
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1)
    (K : PreAbstractSimplicialComplex V) : 0 ≤ randomSimplicialProb p K := by
  rw [randomSimplicialProb_def]
  refine mul_nonneg (Finset.prod_nonneg fun σ hσ ↦
    (hp (K.isRelLowerSet_faces ((Set.Finite.mem_toFinset _).mp hσ)).1).1)
    (Finset.prod_nonneg fun σ hσ ↦ ?_)
  linarith [(hp (((Set.Finite.mem_toFinset _).mp hσ).1)).2]
/-- The probability mass function `$\mathrm{P}_p$` on `PreAbstractSimplicialComplex V`. -/
noncomputable def randomSimplicialPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    PMF (PreAbstractSimplicialComplex V) :=
  PMF.ofFintype (fun K ↦ ENNReal.ofReal (randomSimplicialProb p K)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun K _ ↦ randomSimplicialProb_nonneg hp K,
      sum_randomSimplicialProb, ENNReal.ofReal_one])
@[simp] theorem randomSimplicialPMF_apply (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1)
    (K : PreAbstractSimplicialComplex V) :
    randomSimplicialPMF p hp K = ENNReal.ofReal (randomSimplicialProb p K) := rfl
/-- Nonnegativity of `$\mathrm{Q}_p(L)$` when `$0 \le p(\sigma) \le 1$` on nonempty finsets. -/
theorem randomIndependenceProb_nonneg {p : Finset V → ℝ}
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) (L : IndependenceHypergraph V) :
    0 ≤ randomIndependenceProb p L := by
  rw [randomIndependenceProb_def]
  refine mul_nonneg (Finset.prod_nonneg fun σ hσ ↦
    (hp (L.nonempty_of_mem ((Set.Finite.mem_toFinset _).mp hσ))).1)
    (Finset.prod_nonneg fun σ hσ ↦ ?_)
  linarith [(hp (((Set.Finite.mem_toFinset _).mp hσ).1)).2]
/-- The probability mass function `$\mathrm{Q}_p$` on `IndependenceHypergraph V`. -/
noncomputable def randomIndependencePMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) : PMF (IndependenceHypergraph V) :=
  PMF.ofFintype (fun L ↦ ENNReal.ofReal (randomIndependenceProb p L)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun L _ ↦ randomIndependenceProb_nonneg hp L,
      sum_randomIndependenceProb, ENNReal.ofReal_one])
@[simp] theorem randomIndependencePMF_apply (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) (L : IndependenceHypergraph V) :
    randomIndependencePMF p hp L = ENNReal.ofReal (randomIndependenceProb p L) := rfl
/-- Nonnegativity of `$\bar{\mathrm{P}}_p(H)$` when `$0 \le p(\sigma) \le 1$` on nonempty
finsets. -/
theorem randomHypergraphProb_nonneg {p : Finset V → ℝ}
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) (H : FinsetHypergraph V) :
    0 ≤ randomHypergraphProb p H := by
  rw [randomHypergraphProb_def]
  refine mul_nonneg (Finset.prod_nonneg fun σ hσ ↦ (hp (((Set.Finite.mem_toFinset _).mp hσ).1)).1)
    (Finset.prod_nonneg fun σ hσ ↦ ?_)
  linarith [(hp (((Set.Finite.mem_toFinset _).mp hσ).1)).2]
/-- The probability mass function `$\bar{\mathrm{P}}_p$` on `FinsetHypergraph V`. -/
noncomputable def randomHypergraphPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) : PMF (FinsetHypergraph V) :=
  PMF.ofFintype (fun H ↦ ENNReal.ofReal (randomHypergraphProb p H)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun H _ ↦ randomHypergraphProb_nonneg hp H,
      sum_randomHypergraphProb, ENNReal.ofReal_one])
private lemma randomHypergraphPMF_eq (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) : randomHypergraphPMF p hp =
    PMF.ofFintype (fun H ↦ ENNReal.ofReal (randomHypergraphProb p H)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun H _ ↦ randomHypergraphProb_nonneg hp H,
        sum_randomHypergraphProb, ENNReal.ofReal_one]) := rfl
@[simp] theorem randomHypergraphPMF_apply (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) (H : FinsetHypergraph V) :
    randomHypergraphPMF p hp H = ENNReal.ofReal (randomHypergraphProb p H) := rfl
/-- Pushforward of `$\bar{\mathrm{P}}_p$` along `lowerSimplicial` equals `$\mathrm{P}_p$`. -/
theorem map_lowerSimplicial_randomHypergraphPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    (randomHypergraphPMF p hp).map (fun H ↦ lowerSimplicial H.val) =
      randomSimplicialPMF p hp := by
  rw [randomHypergraphPMF_eq, PMF.map_ofFintype]; ext K
  rw [PMF.ofFintype_apply, randomSimplicialPMF_apply,
    ← ENNReal.ofReal_sum_of_nonneg fun H _ ↦ randomHypergraphProb_nonneg hp H,
    ← sum_randomHypergraphProb_lowerSimplicial]
/-- Pushforward of `$\bar{\mathrm{P}}_p$` along `lowerIndependence` equals `$\mathrm{Q}_p$`. -/
theorem map_lowerIndependence_randomHypergraphPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    (randomHypergraphPMF p hp).map (fun H ↦ lowerIndependence H.val) =
      randomIndependencePMF p hp := by
  rw [randomHypergraphPMF_eq, PMF.map_ofFintype]; ext L
  rw [PMF.ofFintype_apply, randomIndependencePMF_apply,
    ← ENNReal.ofReal_sum_of_nonneg fun H _ ↦ randomHypergraphProb_nonneg hp H,
    ← sum_randomHypergraphProb_lowerIndependence]
/-- Pushforward of `$\bar{\mathrm{P}}_p$` along `FinsetHypergraph.finCompl` equals
`$\bar{\mathrm{P}}_{1-p}$`. -/
theorem map_finCompl_randomHypergraphPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    (randomHypergraphPMF p hp).map FinsetHypergraph.finCompl =
      randomHypergraphPMF (fun σ ↦ 1 - p σ) (prob_bounds_one_sub hp) := by
  rw [randomHypergraphPMF_eq, PMF.map_ofFintype]; ext H
  rw [PMF.ofFintype_apply, randomHypergraphPMF_apply,
    ← ENNReal.ofReal_sum_of_nonneg fun H' _ ↦ randomHypergraphProb_nonneg hp H',
    ← sum_randomHypergraphProb_finCompl]
  exact congrArg ENNReal.ofReal (Finset.sum_congr (by congr) fun _ _ ↦ rfl)
/-- Pushforward of `$\bar{\mathrm{P}}_p$` along `simplicialCompl ∘ upperSimplicial` equals
`$\mathrm{Q}_{1-p}$`. -/
theorem map_upperSimplicial_compl_randomHypergraphPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    (randomHypergraphPMF p hp).map (fun H ↦ simplicialCompl (upperSimplicial H.val)) =
      randomIndependencePMF (fun σ ↦ 1 - p σ) (prob_bounds_one_sub hp) := by
  rw [randomHypergraphPMF_eq, PMF.map_ofFintype]; ext L
  rw [PMF.ofFintype_apply, randomIndependencePMF_apply,
    ← ENNReal.ofReal_sum_of_nonneg fun H _ ↦ randomHypergraphProb_nonneg hp H,
    ← sum_randomHypergraphProb_upperSimplicial_compl]
/-- Pushforward of `$\bar{\mathrm{P}}_p$` along `IndependenceHypergraph.compl ∘ upperIndependence`
equals `$\mathrm{P}_{1-p}$`. -/
theorem map_upperIndependence_compl_randomHypergraphPMF (p : Finset V → ℝ)
    (hp : ∀ ⦃σ : Finset V⦄, σ.Nonempty → 0 ≤ p σ ∧ p σ ≤ 1) :
    (randomHypergraphPMF p hp).map (fun H ↦ (upperIndependence H.val).compl) =
      randomSimplicialPMF (fun σ ↦ 1 - p σ) (prob_bounds_one_sub hp) := by
  rw [randomHypergraphPMF_eq, PMF.map_ofFintype]; ext K
  rw [PMF.ofFintype_apply, randomSimplicialPMF_apply,
    ← ENNReal.ofReal_sum_of_nonneg fun H _ ↦ randomHypergraphProb_nonneg hp H,
    ← sum_randomHypergraphProb_upperIndependence_compl]
end PMFModels
end RandomModels

end Papers.arxiv_2310_13449
