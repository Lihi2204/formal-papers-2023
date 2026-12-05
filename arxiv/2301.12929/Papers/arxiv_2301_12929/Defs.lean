module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anson Bastos, Kuldeep Singh, Abhishek
   Nadgeri, Johannes Hoffart, Toyotaro Suzumura, Manish Singh, "Can Persistent Homology provide
   an efficient alternative for Evaluation of Knowledge Graph Completion Methods?",
   arXiv:2301.12929 (v1), https://arxiv.org/abs/2301.12929. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Knowledge Graphs, Ranking Metrics, Graph Filtrations, and Knowledge Persistence

Core carriers, discrete ranking metrics, sublevel and superlevel graph filtrations, 0-dimensional
persistent-homology component death counts, clique-complex filtration functors, and Knowledge
Persistence (`KP`) via Sliced Wasserstein and 2-Wasserstein distances for Bastos et al.,
`arXiv:2301.12929v1`.

## Main declarations

- **Knowledge graphs and triple samples**: `KnowledgeGraph`, `KnowledgeGraph.IsPositive`,
  `KnowledgeGraph.IsNegative`, `KnowledgeGraph.negativeTriples`,
  `KnowledgeGraph.IsPositiveSample`, `KnowledgeGraph.IsNegativeSample`,
  `KnowledgeGraph.samplePair_disjoint`, `finFourKG`, `finFourPosSample`, `finFourNegSample`.
- **Discrete KGE ranking metrics**: `tripleRank`, `meanRank`, `meanReciprocalRank`, `hitsAt`,
  their monotonicity and range bounds, `KnowledgeGraph.not_mem_neg_of_isPositiveSample`, and
  `finFourKG_ranking_eval`.
- **Weighted graph filtrations and 0D persistence**: `weightedSublevelGraph`,
  `weightedSuperlevelGraph`, `tripleSublevelGraph`, `tripleSuperlevelGraph`,
  `sublevelCliqueComplex`, `cliqueFaceWeight`, `isFaceMonotone_cliqueFaceWeight`,
  `sublevelCliqueComplex_eq_weightSublevel`, `sublevelCliqueComplex_persistentHomology_obj`,
  `acyclic_sublevel_deaths_eq_edge_count`, `acyclic_superlevel_deaths_eq_edge_count`,
  `acyclic_tripleSublevelGraph_deaths_eq_edge_count`, `triangle_sublevel_deaths_lt_edges`,
  `finFourKG_sublevel_deaths_eval`, `concatPersistenceFamily`.
- **Sliced Wasserstein and Knowledge Persistence (`KP`)**: `knowledgePersistenceSW`,
  `knowledgePersistence`, `planarDiagramPoint`, `concatPersistenceMeasure`, `planarLineEmbed`,
  `planarVerticalLine`, `euclideanFinOneEquivReal`,
  `sphericalSlicedWassersteinEDist_fin_one_eq_wassersteinEDist`,
  `knowledgePersistenceSW_fin_one_eq_knowledgePersistence`,
  `knowledgePersistenceSW_map_planarLineEmbed`, `knowledgePersistenceSW_map_planarVerticalLine`,
  `knowledgePersistenceSW_concatPersistenceMeasure_vertical`.

## Source correspondence

- `main.tex` (`arXiv:2301.12929v1`):
  - `\label{sec:preliminaries}` (line 347): discrete ranking metrics (`MR`, `MRR`, `Hits@N`).
  - `\label{ref:problem}` (lines 365–369): knowledge graph multigraph `KG = (E, R, T⁺)`.
  - `\label{sec:method}` (lines 384–431, eq. (1)): positive/negative triple graphs, sublevel and
    superlevel filtrations `(G_sub)_a` and `(G_super)_a`, concatenated persistence diagrams, and
    `KP(G⁺, G⁻) = SW(D⁺, D⁻)` together with its 1D score-distribution specialization.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for theoretical statement notes on
Section 4.2.4 and Appendix 7.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12929

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace Sym2

/-! ### 1. Knowledge Graphs and Triple Scoring -/

section KnowledgeGraph

/-- A knowledge graph `KG = (E, R, T⁺)` over entity type `E` and relation type `R`, represented by
its set of positive `(head, relation, tail)` triples `T⁺ ⊆ E × R × E`. Both self-loops (`e_h = e_t`)
and multiple relations between the same entity pair are permitted. -/
@[ext]
structure KnowledgeGraph (E R : Type*) where
  /-- The set `T⁺` of positive `(head, relation, tail)` triples in the knowledge graph. -/
  triples : Set (E × R × E)

variable {E R : Type*}

/-- Predicate asserting that `τ = (e_h, r, e_t)` is a positive triple in `KG`. -/
def KnowledgeGraph.IsPositive (KG : KnowledgeGraph E R) (τ : E × R × E) : Prop :=
  τ ∈ KG.triples

theorem KnowledgeGraph.isPositive_def (KG : KnowledgeGraph E R) (τ : E × R × E) :
    KG.IsPositive τ = (τ ∈ KG.triples) := by rfl

@[simp]
theorem KnowledgeGraph.isPositive_iff (KG : KnowledgeGraph E R) (τ : E × R × E) :
    KG.IsPositive τ ↔ τ ∈ KG.triples := by rfl

/-- The set of unlabeled / negative triples `(E × R × E) \ T⁺` of `KG`. -/
def KnowledgeGraph.negativeTriples (KG : KnowledgeGraph E R) : Set (E × R × E) :=
  KG.triplesᶜ

theorem KnowledgeGraph.negativeTriples_def (KG : KnowledgeGraph E R) :
    KG.negativeTriples = KG.triplesᶜ := by rfl

@[simp]
theorem KnowledgeGraph.mem_negativeTriples_iff (KG : KnowledgeGraph E R) (τ : E × R × E) :
    τ ∈ KG.negativeTriples ↔ τ ∉ KG.triples := by rfl

/-- Predicate asserting that `τ` is a negative (unlabeled) triple for `KG`. -/
def KnowledgeGraph.IsNegative (KG : KnowledgeGraph E R) (τ : E × R × E) : Prop :=
  τ ∈ KG.negativeTriples

theorem KnowledgeGraph.isNegative_def (KG : KnowledgeGraph E R) (τ : E × R × E) :
    KG.IsNegative τ = (τ ∈ KG.negativeTriples) := by rfl

@[simp]
theorem KnowledgeGraph.isNegative_iff (KG : KnowledgeGraph E R) (τ : E × R × E) :
    KG.IsNegative τ ↔ τ ∉ KG.triples := by rfl

/-- Positive and negative triples form a disjoint partition of `E × R × E`. -/
theorem KnowledgeGraph.disjoint_triples_negativeTriples (KG : KnowledgeGraph E R) :
    Disjoint KG.triples KG.negativeTriples :=
  disjoint_compl_right

/-- Every triple in `E × R × E` is either positive or negative in `KG`. -/
theorem KnowledgeGraph.triples_union_negativeTriples (KG : KnowledgeGraph E R) :
    KG.triples ∪ KG.negativeTriples = Set.univ :=
  union_compl_self KG.triples

/-- Concrete non-degenerate knowledge graph on `Fin 4` entities and `Fin 2` relations exhibiting
both a self-loop `(0, 0, 0)` and multi-relational edges `(0, 0, 1)` and `(0, 1, 1)`. -/
def finFourKG : KnowledgeGraph (Fin 4) (Fin 2) where
  triples := {(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 2), (2, 1, 3)}

/-- `finFourKG` contains a self-loop, distinct parallel relations between `0` and `1`, and a
nonempty complement of negative triples. -/
theorem finFourKG_nondegenerate :
    finFourKG.IsPositive (0, 0, 0) ∧
      finFourKG.IsPositive (0, 0, 1) ∧
      finFourKG.IsPositive (0, 1, 1) ∧
      finFourKG.IsNegative (0, 0, 3) := by
  simp [finFourKG]

/-- Predicate asserting that every triple in finite sample `S` is positive in `KG`. -/
def KnowledgeGraph.IsPositiveSample (KG : KnowledgeGraph E R)
    (S : Finset (E × R × E)) : Prop :=
  ∀ τ ∈ S, KG.IsPositive τ

theorem KnowledgeGraph.isPositiveSample_def (KG : KnowledgeGraph E R)
    (S : Finset (E × R × E)) :
    KG.IsPositiveSample S = ∀ τ ∈ S, KG.IsPositive τ := by rfl

@[simp]
theorem KnowledgeGraph.isPositiveSample_iff (KG : KnowledgeGraph E R)
    (S : Finset (E × R × E)) :
    KG.IsPositiveSample S ↔ ∀ τ ∈ S, KG.IsPositive τ := by rfl

/-- Predicate asserting that every triple in finite sample `S` is negative in `KG`. -/
def KnowledgeGraph.IsNegativeSample (KG : KnowledgeGraph E R)
    (S : Finset (E × R × E)) : Prop :=
  ∀ τ ∈ S, KG.IsNegative τ

theorem KnowledgeGraph.isNegativeSample_def (KG : KnowledgeGraph E R)
    (S : Finset (E × R × E)) :
    KG.IsNegativeSample S = ∀ τ ∈ S, KG.IsNegative τ := by rfl

@[simp]
theorem KnowledgeGraph.isNegativeSample_iff (KG : KnowledgeGraph E R)
    (S : Finset (E × R × E)) :
    KG.IsNegativeSample S ↔ ∀ τ ∈ S, KG.IsNegative τ := by rfl

/-- Any positive triple sample and negative triple sample of `KG` are disjoint. -/
theorem KnowledgeGraph.samplePair_disjoint (KG : KnowledgeGraph E R)
    {SPos SNeg : Finset (E × R × E)} (hPos : KG.IsPositiveSample SPos)
    (hNeg : KG.IsNegativeSample SNeg) : Disjoint SPos SNeg :=
  Finset.disjoint_left.mpr fun τ hτPos hτNeg ↦ (hNeg τ hτNeg) (hPos τ hτPos)

/-- Sampled positive path triples `{(0, 0, 1), (1, 0, 2), (2, 1, 3)}` from `finFourKG`. -/
def finFourPosSample : Finset (Fin 4 × Fin 2 × Fin 4) :=
  {(0, 0, 1), (1, 0, 2), (2, 1, 3)}

/-- Sampled negative triples `{(0, 0, 3), (1, 1, 0)}` for `finFourKG`. -/
def finFourNegSample : Finset (Fin 4 × Fin 2 × Fin 4) :=
  {(0, 0, 3), (1, 1, 0)}

/-- `finFourPosSample` and `finFourNegSample` form a valid disjoint sample pair in `finFourKG`. -/
theorem finFourKG_samples :
    finFourKG.IsPositiveSample finFourPosSample ∧
      finFourKG.IsNegativeSample finFourNegSample ∧
      Disjoint finFourPosSample finFourNegSample := by
  have hPos : finFourKG.IsPositiveSample finFourPosSample := by
    intro τ hτ
    simp only [finFourPosSample, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl <;> simp [finFourKG]
  have hNeg : finFourKG.IsNegativeSample finFourNegSample := by
    intro τ hτ
    simp only [finFourNegSample, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl <;> simp [finFourKG]
  exact ⟨hPos, hNeg, finFourKG.samplePair_disjoint hPos hNeg⟩

end KnowledgeGraph

/-! ### 2. Discrete KGE Ranking Metrics (`MR`, `MRR`, `Hits@N`) -/

section DiscreteRankingMetrics

variable {E R : Type*}

/-- Predicted pessimistically-tied rank `1 + |{τ' ∈ neg | s τ ≤ s τ'}|` of a triple `τ` against a
finite negative candidate pool `neg` under scoring function `s`. -/
def tripleRank (s : (E × R × E) → ℝ) (neg : Finset (E × R × E)) (τ : E × R × E) : ℕ :=
  1 + ((↑neg : Set (E × R × E)) ∩ {τ' | s τ ≤ s τ'}).ncard

theorem tripleRank_def (s : (E × R × E) → ℝ) (neg : Finset (E × R × E)) (τ : E × R × E) :
    tripleRank s neg τ = 1 + ((↑neg : Set (E × R × E)) ∩ {τ' | s τ ≤ s τ'}).ncard := by
  rfl

/-- Every predicted rank is at least `1`. -/
theorem one_le_tripleRank (s : (E × R × E) → ℝ) (neg : Finset (E × R × E)) (τ : E × R × E) :
    1 ≤ tripleRank s neg τ := by
  rw [tripleRank_def]
  omega

/-- Every predicted rank is at most `neg.card + 1`. -/
theorem tripleRank_le_succ_card (s : (E × R × E) → ℝ) (neg : Finset (E × R × E))
    (τ : E × R × E) : tripleRank s neg τ ≤ neg.card + 1 := by
  rw [tripleRank_def]
  have hle : ((↑neg : Set (E × R × E)) ∩ {τ' | s τ ≤ s τ'}).ncard ≤ neg.card := by
    calc ((↑neg : Set (E × R × E)) ∩ {τ' | s τ ≤ s τ'}).ncard
        ≤ (↑neg : Set (E × R × E)).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left neg.finite_toSet
      _ = neg.card := Set.ncard_coe_finset neg
  omega

/-- Increasing a positive triple's score can only decrease (improve) its rank against fixed
negative candidates. -/
theorem tripleRank_anti_score (s : (E × R × E) → ℝ) (neg : Finset (E × R × E))
    {τ₁ τ₂ : E × R × E} (h : s τ₁ ≤ s τ₂) :
    tripleRank s neg τ₂ ≤ tripleRank s neg τ₁ := by
  rw [tripleRank_def, tripleRank_def]
  have hfin : ((↑neg : Set (E × R × E)) ∩ {τ' | s τ₁ ≤ s τ'}).Finite :=
    neg.finite_toSet.subset Set.inter_subset_left
  have hsub : (↑neg : Set (E × R × E)) ∩ {τ' | s τ₂ ≤ s τ'} ⊆
      (↑neg : Set (E × R × E)) ∩ {τ' | s τ₁ ≤ s τ'} :=
    fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, h.trans h₂⟩
  have hcard := Set.ncard_le_ncard hsub hfin
  omega

/-- Discrete Mean Rank (`MR`) averaged over a finite test set `test`. -/
def meanRank (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) : ℝ :=
  (∑ τ ∈ test, (tripleRank s neg τ : ℝ)) / (test.card : ℝ)

theorem meanRank_def (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) :
    meanRank s neg test = (∑ τ ∈ test, (tripleRank s neg τ : ℝ)) / (test.card : ℝ) := by rfl

/-- On any nonempty test set, `1 ≤ MR ≤ |neg| + 1`. -/
theorem meanRank_mem_Icc (s : (E × R × E) → ℝ) (neg : Finset (E × R × E))
    {test : Finset (E × R × E)} (htest : test.Nonempty) :
    meanRank s neg test ∈ Set.Icc (1 : ℝ) ((neg.card : ℝ) + 1) := by
  have hcard : (0 : ℝ) < (test.card : ℝ) := Nat.cast_pos.mpr htest.card_pos
  rw [meanRank_def, Set.mem_Icc, le_div_iff₀ hcard, div_le_iff₀ hcard]
  constructor
  · calc (1 : ℝ) * (test.card : ℝ) = ∑ _τ ∈ test, (1 : ℝ) := by simp
      _ ≤ ∑ τ ∈ test, (tripleRank s neg τ : ℝ) := by
        gcongr with τ
        exact_mod_cast one_le_tripleRank s neg τ
  · calc ∑ τ ∈ test, (tripleRank s neg τ : ℝ)
        ≤ ∑ _τ ∈ test, ((neg.card : ℝ) + 1) := by
          gcongr with τ
          exact_mod_cast tripleRank_le_succ_card s neg τ
      _ = ((neg.card : ℝ) + 1) * (test.card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Discrete Mean Reciprocal Rank (`MRR`) averaged over a finite test set `test`. -/
def meanReciprocalRank (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) : ℝ :=
  (∑ τ ∈ test, ((tripleRank s neg τ : ℝ))⁻¹) / (test.card : ℝ)

theorem meanReciprocalRank_def (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) :
    meanReciprocalRank s neg test =
      (∑ τ ∈ test, ((tripleRank s neg τ : ℝ))⁻¹) / (test.card : ℝ) := by rfl

/-- On any nonempty test set, `0 < MRR ≤ 1`. -/
theorem meanReciprocalRank_mem_Ioc (s : (E × R × E) → ℝ) (neg : Finset (E × R × E))
    {test : Finset (E × R × E)} (htest : test.Nonempty) :
    meanReciprocalRank s neg test ∈ Set.Ioc (0 : ℝ) 1 := by
  have hcard : (0 : ℝ) < (test.card : ℝ) := Nat.cast_pos.mpr htest.card_pos
  rw [meanReciprocalRank_def, Set.mem_Ioc, div_le_iff₀ hcard]
  refine ⟨div_pos (Finset.sum_pos (fun τ _ ↦ inv_pos.mpr ?_) htest) hcard, ?_⟩
  · exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_tripleRank s neg τ)
  · calc ∑ τ ∈ test, ((tripleRank s neg τ : ℝ))⁻¹
        ≤ ∑ _τ ∈ test, (1 : ℝ) := by
          gcongr with τ
          exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_tripleRank s neg τ)
      _ = 1 * (test.card : ℝ) := by simp

/-- Discrete cut-off hit ratio `Hits@n` over a finite test set `test`. -/
def hitsAt (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) (n : ℕ) : ℝ :=
  (((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).ncard : ℝ) / (test.card : ℝ)

theorem hitsAt_def (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) (n : ℕ) :
    hitsAt s neg test n =
      (((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).ncard : ℝ) /
        (test.card : ℝ) := by
  rfl

/-- `Hits@n` lies in `[0, 1]`. -/
theorem hitsAt_mem_Icc (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E)) (n : ℕ) :
    hitsAt s neg test n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hitsAt_def]
  have hle_nat : ((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).ncard ≤ test.card := by
    calc ((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).ncard
        ≤ (↑test : Set (E × R × E)).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left test.finite_toSet
      _ = test.card := Set.ncard_coe_finset test
  have hle : (((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).ncard : ℝ) ≤
      (test.card : ℝ) := by exact_mod_cast hle_nat
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases eq_or_ne test.card 0 with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).mpr hle

/-- `Hits@n` is monotone nondecreasing in the cutoff `n`. -/
theorem hitsAt_mono_cutoff (s : (E × R × E) → ℝ) (neg test : Finset (E × R × E))
    {m n : ℕ} (hmn : m ≤ n) : hitsAt s neg test m ≤ hitsAt s neg test n := by
  rw [hitsAt_def, hitsAt_def]
  have hfin : ((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).Finite :=
    test.finite_toSet.subset Set.inter_subset_left
  have hsub : (↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ m} ⊆
      (↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n} :=
    fun _ ⟨h₁, hm⟩ ↦ ⟨h₁, hm.trans hmn⟩
  have hcard : (((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ m}).ncard : ℝ) ≤
      (((↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ n}).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- Test triples drawn from a positive sample never belong to a negative candidate pool of the same
knowledge graph `KG`. -/
theorem KnowledgeGraph.not_mem_neg_of_isPositiveSample (KG : KnowledgeGraph E R)
    {test neg : Finset (E × R × E)} (htest : KG.IsPositiveSample test)
    (hneg : KG.IsNegativeSample neg) {τ : E × R × E} (hτ : τ ∈ test) : τ ∉ neg :=
  Finset.disjoint_left.mp (KG.samplePair_disjoint htest hneg) hτ

/-- Translation-style scoring function `s(h, r, t) = -h - 5 (h + 1 - t)²` on `finFourKG`,
scoring consecutive path triples `(0, 0, 1)`, `(1, 0, 2)`, `(2, 1, 3)` strictly above the negative
samples `(0, 0, 3)` and `(1, 1, 0)`. -/
def finFourScore (τ : Fin 4 × Fin 2 × Fin 4) : ℝ :=
  -(τ.1 : ℝ) - 5 * (((τ.1 : ℝ) + 1 - (τ.2.2 : ℝ)) ^ 2)

theorem finFourScore_def (τ : Fin 4 × Fin 2 × Fin 4) :
    finFourScore τ = -(τ.1 : ℝ) - 5 * (((τ.1 : ℝ) + 1 - (τ.2.2 : ℝ)) ^ 2) := by rfl

/-- End-to-end discrete ranking evaluation on `finFourKG`: every triple in `finFourPosSample`
achieves rank `1` against `finFourNegSample` under `finFourScore`, yielding `MR = 1`, `MRR = 1`,
and `Hits@1 = 1`. -/
theorem finFourKG_ranking_eval :
    meanRank finFourScore finFourNegSample finFourPosSample = 1 ∧
      meanReciprocalRank finFourScore finFourNegSample finFourPosSample = 1 ∧
      hitsAt finFourScore finFourNegSample finFourPosSample 1 = 1 := by
  have hrank : ∀ τ ∈ finFourPosSample, tripleRank finFourScore finFourNegSample τ = 1 := by
    intro τ hτ
    rw [tripleRank_def]
    suffices ((↑finFourNegSample : Set (Fin 4 × Fin 2 × Fin 4)) ∩
        {τ' | finFourScore τ ≤ finFourScore τ'}) = ∅ by
      rw [this, Set.ncard_empty]
    ext τ'
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_le]
    intro hτ'
    simp only [finFourPosSample, Finset.mem_insert, Finset.mem_singleton] at hτ
    simp only [finFourNegSample, Finset.mem_insert, Finset.mem_singleton] at hτ'
    rcases hτ with rfl | rfl | rfl <;> rcases hτ' with rfl | rfl <;>
      · simp only [finFourScore_def]; norm_num
  have hcard : (finFourPosSample.card : ℝ) = 3 := by
    rw [show finFourPosSample.card = 3 by decide]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [meanRank_def]
    have hsum : ∑ τ ∈ finFourPosSample, (tripleRank finFourScore finFourNegSample τ : ℝ) =
        finFourPosSample.card := by
      calc ∑ τ ∈ finFourPosSample, (tripleRank finFourScore finFourNegSample τ : ℝ)
          = ∑ _τ ∈ finFourPosSample, (1 : ℝ) :=
            Finset.sum_congr rfl fun τ hτ ↦ by rw [hrank τ hτ]; norm_num
        _ = finFourPosSample.card := by simp
    rw [hsum, div_self (by linarith)]
  · rw [meanReciprocalRank_def]
    have hsum : ∑ τ ∈ finFourPosSample, ((tripleRank finFourScore finFourNegSample τ : ℝ))⁻¹ =
        finFourPosSample.card := by
      calc ∑ τ ∈ finFourPosSample, ((tripleRank finFourScore finFourNegSample τ : ℝ))⁻¹
          = ∑ _τ ∈ finFourPosSample, (1 : ℝ) :=
            Finset.sum_congr rfl fun τ hτ ↦ by rw [hrank τ hτ]; norm_num
        _ = finFourPosSample.card := by simp
    rw [hsum, div_self (by linarith)]
  · rw [hitsAt_def]
    have hset : (↑finFourPosSample : Set (Fin 4 × Fin 2 × Fin 4)) ∩
        {τ | tripleRank finFourScore finFourNegSample τ ≤ 1} = ↑finFourPosSample := by
      ext τ
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hτ
      rw [hrank τ hτ]
    rw [hset, Set.ncard_coe_finset, div_self (by linarith)]

end DiscreteRankingMetrics

/-! ### 3. Sublevel and Superlevel Weighted Graph Filtrations and 0D Persistence -/

section Filtrations

variable {V E R : Type*}

/-- Sublevel filtration `(G_sub)_a` of a simple graph `G` weighted on undirected edges by `w`:
retains edges `e` of `G` satisfying `w e ≤ a`. -/
def weightedSublevelGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ w s(u, v) ≤ a
  symm := ⟨fun _ _ h ↦ ⟨G.adj_symm h.1, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

@[simp]
theorem weightedSublevelGraph_adj (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) (u v : V) :
    (weightedSublevelGraph G w a).Adj u v ↔ G.Adj u v ∧ w s(u, v) ≤ a := by rfl

/-- Superlevel filtration `(G_super)_a` of a simple graph `G` weighted on undirected edges by `w`:
retains edges `e` of `G` satisfying `a ≤ w e`. -/
def weightedSuperlevelGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ a ≤ w s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨G.adj_symm h.1, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

@[simp]
theorem weightedSuperlevelGraph_adj (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) (u v : V) :
    (weightedSuperlevelGraph G w a).Adj u v ↔ G.Adj u v ∧ a ≤ w s(u, v) := by rfl

/-- Every sublevel graph is a subgraph of `G`. -/
theorem weightedSublevelGraph_le (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) :
    weightedSublevelGraph G w a ≤ G := by
  intro u v h
  exact (weightedSublevelGraph_adj G w a u v).mp h |>.1

/-- Every superlevel graph is a subgraph of `G`. -/
theorem weightedSuperlevelGraph_le (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) :
    weightedSuperlevelGraph G w a ≤ G := by
  intro u v h
  exact (weightedSuperlevelGraph_adj G w a u v).mp h |>.1

/-- Sublevel filtration is monotone nondecreasing in the scale parameter `a`. -/
theorem weightedSublevelGraph_mono (G : SimpleGraph V) (w : Sym2 V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    weightedSublevelGraph G w a ≤ weightedSublevelGraph G w b := by
  intro u v h
  rw [weightedSublevelGraph_adj] at h ⊢
  exact ⟨h.1, h.2.trans hab⟩

/-- Superlevel filtration is antitone in the scale parameter `a`. -/
theorem weightedSuperlevelGraph_anti (G : SimpleGraph V) (w : Sym2 V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    weightedSuperlevelGraph G w b ≤ weightedSuperlevelGraph G w a := by
  intro u v h
  rw [weightedSuperlevelGraph_adj] at h ⊢
  exact ⟨h.1, hab.trans h.2⟩

/-- Superlevel filtration at threshold `a` equals sublevel filtration of `-w` at `-a`. -/
theorem weightedSuperlevelGraph_eq_sublevel_neg (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) :
    weightedSuperlevelGraph G w a = weightedSublevelGraph G (fun e ↦ -w e) (-a) := by
  ext u v
  simp [neg_le_neg_iff]

/-- Below all edge weights of `G`, the sublevel graph has no edges (`⊥`, nodes only). -/
theorem weightedSublevelGraph_eq_bot_of_lt (G : SimpleGraph V) (w : Sym2 V → ℝ) {a : ℝ}
    (ha : ∀ u v, G.Adj u v → a < w s(u, v)) :
    weightedSublevelGraph G w a = ⊥ := by
  ext u v
  simp only [weightedSublevelGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  exact fun hadj hle ↦ (ha u v hadj).not_ge hle

/-- Above all edge weights of `G`, the sublevel graph recovers `G`. -/
theorem weightedSublevelGraph_eq_self_of_le (G : SimpleGraph V) (w : Sym2 V → ℝ) {a : ℝ}
    (ha : ∀ u v, G.Adj u v → w s(u, v) ≤ a) :
    weightedSublevelGraph G w a = G := by
  ext u v
  simp only [weightedSublevelGraph_adj, and_iff_left_iff_imp]
  exact ha u v

/-- Sublevel graph `(G_sub)_a` induced on entities `E` by a sampled triple set `S` and KGE score
map `s`: two distinct entities are adjacent at scale `a` iff some sampled triple between them has
score `≤ a`. -/
def tripleSublevelGraph (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) (a : ℝ) : SimpleGraph E where
  Adj u v := u ≠ v ∧ ∃ τ ∈ S, ((τ.1 = u ∧ τ.2.2 = v) ∨ (τ.1 = v ∧ τ.2.2 = u)) ∧ s τ ≤ a
  symm := ⟨fun _ _ ⟨hne, τ, hτ, hend, hs⟩ ↦ ⟨hne.symm, τ, hτ, hend.symm, hs⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem tripleSublevelGraph_adj (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) (a : ℝ) (u v : E) :
    (tripleSublevelGraph S s a).Adj u v ↔
      u ≠ v ∧ ∃ τ ∈ S, ((τ.1 = u ∧ τ.2.2 = v) ∨ (τ.1 = v ∧ τ.2.2 = u)) ∧ s τ ≤ a := by rfl

/-- Superlevel graph `(G_super)_a` induced on entities `E` by a sampled triple set `S` and KGE
score map `s`: retains sampled triples with score `≥ a`. -/
def tripleSuperlevelGraph (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) (a : ℝ) :
    SimpleGraph E where
  Adj u v := u ≠ v ∧ ∃ τ ∈ S, ((τ.1 = u ∧ τ.2.2 = v) ∨ (τ.1 = v ∧ τ.2.2 = u)) ∧ a ≤ s τ
  symm := ⟨fun _ _ ⟨hne, τ, hτ, hend, hs⟩ ↦ ⟨hne.symm, τ, hτ, hend.symm, hs⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem tripleSuperlevelGraph_adj (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) (a : ℝ) (u v : E) :
    (tripleSuperlevelGraph S s a).Adj u v ↔
      u ≠ v ∧ ∃ τ ∈ S, ((τ.1 = u ∧ τ.2.2 = v) ∨ (τ.1 = v ∧ τ.2.2 = u)) ∧ a ≤ s τ := by rfl

/-- `tripleSublevelGraph` is monotone in the filtration threshold `a`. -/
theorem tripleSublevelGraph_mono (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) {a b : ℝ}
    (hab : a ≤ b) : tripleSublevelGraph S s a ≤ tripleSublevelGraph S s b := by
  intro u v h
  rw [tripleSublevelGraph_adj] at h ⊢
  obtain ⟨hne, τ, hτ, hend, hs⟩ := h
  exact ⟨hne, τ, hτ, hend, hs.trans hab⟩

/-- `tripleSuperlevelGraph` is antitone in the filtration threshold `a`. -/
theorem tripleSuperlevelGraph_anti (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) {a b : ℝ}
    (hab : a ≤ b) : tripleSuperlevelGraph S s b ≤ tripleSuperlevelGraph S s a := by
  intro u v h
  rw [tripleSuperlevelGraph_adj] at h ⊢
  obtain ⟨hne, τ, hτ, hend, hs⟩ := h
  exact ⟨hne, τ, hτ, hend, hab.trans hs⟩

/-- Superlevel triple filtration at `a` equals sublevel triple filtration of `-s` at `-a`. -/
theorem tripleSuperlevelGraph_eq_sublevel_neg (S : Finset (E × R × E)) (s : (E × R × E) → ℝ)
    (a : ℝ) : tripleSuperlevelGraph S s a = tripleSublevelGraph S (fun τ ↦ -s τ) (-a) := by
  ext u v
  simp [neg_le_neg_iff]

/-- Every edge of `tripleSublevelGraph S s a` on a positive sample `S` of `KG` is witnessed by a
positive triple in `KG`. -/
theorem KnowledgeGraph.tripleSublevelGraph_adj_witness (KG : KnowledgeGraph E R)
    {S : Finset (E × R × E)} (hS : KG.IsPositiveSample S) (s : (E × R × E) → ℝ) (a : ℝ)
    {u v : E} (huv : (tripleSublevelGraph S s a).Adj u v) :
    ∃ r : R, KG.IsPositive (u, r, v) ∨ KG.IsPositive (v, r, u) := by
  obtain ⟨_, τ, hτ, hend, _⟩ := huv
  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨τ.2.1, Or.inl (hS τ hτ)⟩
  · exact ⟨τ.2.1, Or.inr (hS τ hτ)⟩

/-- Every edge of `tripleSuperlevelGraph S s a` on a negative sample `S` of `KG` is witnessed by a
negative triple in `KG`. -/
theorem KnowledgeGraph.tripleSuperlevelGraph_adj_witness (KG : KnowledgeGraph E R)
    {S : Finset (E × R × E)} (hS : KG.IsNegativeSample S) (s : (E × R × E) → ℝ) (a : ℝ)
    {u v : E} (huv : (tripleSuperlevelGraph S s a).Adj u v) :
    ∃ r : R, KG.IsNegative (u, r, v) ∨ KG.IsNegative (v, r, u) := by
  obtain ⟨_, τ, hτ, hend, _⟩ := huv
  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨τ.2.1, Or.inl (hS τ hτ)⟩
  · exact ⟨τ.2.1, Or.inr (hS τ hτ)⟩

/-- Clique simplicial complex filtration associated with `weightedSublevelGraph G w a`, realizing
the `weightSublevel` filtration of `G.cliqueComplex` and connecting edge-weighted graph filtrations
to `PreAbstractSimplicialComplex.zmodTwoHomologyFunctor`. -/
def sublevelCliqueComplex (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) :
    PreAbstractSimplicialComplex V :=
  (weightedSublevelGraph G w a).cliqueComplex.toPreAbstractSimplicialComplex

theorem sublevelCliqueComplex_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) :
    sublevelCliqueComplex G w a =
      (weightedSublevelGraph G w a).cliqueComplex.toPreAbstractSimplicialComplex := by rfl

/-- `sublevelCliqueComplex` is monotone in the scale parameter `a`. -/
theorem sublevelCliqueComplex_mono (G : SimpleGraph V) (w : Sym2 V → ℝ) {a b : ℝ} (hab : a ≤ b) :
    sublevelCliqueComplex G w a ≤ sublevelCliqueComplex G w b := by
  rw [sublevelCliqueComplex_def, sublevelCliqueComplex_def]
  exact SimpleGraph.cliqueComplex_mono (weightedSublevelGraph_mono G w hab)

/-- Every singleton vertex complex `{v}` embeds into `sublevelCliqueComplex G w a` at every scale
`a : ℝ`. -/
theorem ofVertex_le_sublevelCliqueComplex (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) (v : V) :
    PreAbstractSimplicialComplex.ofVertex v ≤ sublevelCliqueComplex G w a := by
  intro σ hσ
  rw [PreAbstractSimplicialComplex.mem_ofVertex_iff.mp hσ]
  change ({v} : Finset V) ∈ (weightedSublevelGraph G w a).cliqueComplex
  exact (weightedSublevelGraph G w a).cliqueComplex.singleton_mem v

/-- Edge-maximum simplex weight `sup_{u ≠ v ∈ σ} w s(u, v) : WithBot ℝ` on finite vertex sets
`σ : Finset V`, assigning `⊥` to singletons/empty sets and the largest edge weight to higher
cliques. -/
def cliqueFaceWeight (w : Sym2 V → ℝ) (σ : Finset V) : WithBot ℝ :=
  σ.offDiag.sup fun p : V × V ↦ (w s(p.1, p.2) : WithBot ℝ)

theorem cliqueFaceWeight_def (w : Sym2 V → ℝ) (σ : Finset V) :
    cliqueFaceWeight w σ = σ.offDiag.sup fun p : V × V ↦ (w s(p.1, p.2) : WithBot ℝ) := by
  rfl

@[simp]
theorem cliqueFaceWeight_le_coe_iff (w : Sym2 V → ℝ) (σ : Finset V) (a : ℝ) :
    cliqueFaceWeight w σ ≤ (a : WithBot ℝ) ↔
      ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → w s(u, v) ≤ a := by
  rw [cliqueFaceWeight_def, Finset.sup_le_iff]
  simp only [Finset.mem_offDiag, WithBot.coe_le_coe, Prod.forall, and_imp]
  exact ⟨fun h u hu v hv hne ↦ h u v hu hv hne, fun h u v hu hv hne ↦ h u hu v hv hne⟩

/-- `cliqueFaceWeight w` is face-monotone on `G.cliqueComplex.toPreAbstractSimplicialComplex`. -/
theorem isFaceMonotone_cliqueFaceWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    G.cliqueComplex.toPreAbstractSimplicialComplex.IsFaceMonotone (cliqueFaceWeight w) :=
  fun _ _ _ _ hτσ ↦ Finset.sup_mono (Finset.offDiag_mono hτσ)

/-- Exact identification of `sublevelCliqueComplex G w a` with the `weightSublevel` filtration
of `G.cliqueComplex` under `cliqueFaceWeight w`. -/
theorem sublevelCliqueComplex_eq_weightSublevel (G : SimpleGraph V) (w : Sym2 V → ℝ) (a : ℝ) :
    sublevelCliqueComplex G w a =
      G.cliqueComplex.toPreAbstractSimplicialComplex.weightSublevel
        (isFaceMonotone_cliqueFaceWeight G w) (a : WithBot ℝ) := by
  ext σ
  change σ ∈ (weightedSublevelGraph G w a).cliqueComplex ↔
    σ ∈ G.cliqueComplex ∧ cliqueFaceWeight w σ ≤ (a : WithBot ℝ)
  simp only [SimpleGraph.mem_cliqueComplex_iff, SimpleGraph.isClique_iff, Set.Pairwise,
    Finset.mem_coe, weightedSublevelGraph_adj, cliqueFaceWeight_le_coe_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨⟨hne, fun u hu v hv huv ↦ (h hu hv huv).1⟩,
      fun u hu v hv huv ↦ (h hu hv huv).2⟩,
    fun ⟨⟨hne, hG⟩, hw⟩ ↦ ⟨hne, fun u hu v hv huv ↦ ⟨hG hu hv huv, hw u hu v hv huv⟩⟩⟩

/-- Degree-`k` `ZMod 2` simplicial homology of `sublevelCliqueComplex G w a` agrees identically
with the persistent homology diagram fiber of `G.cliqueComplex` at `(a : WithBot ℝ)`. -/
theorem sublevelCliqueComplex_persistentHomology_obj (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (a : ℝ) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).obj
        (sublevelCliqueComplex G w a) =
      (G.cliqueComplex.toPreAbstractSimplicialComplex.persistentHomologyDiagram
        (isFaceMonotone_cliqueFaceWeight G w) k).obj (a : WithBot ℝ) := by
  rw [sublevelCliqueComplex_eq_weightSublevel,
    PreAbstractSimplicialComplex.persistentHomologyDiagram_obj]

section
open CategoryTheory

private lemma zmodTwoHomology_map_homOfLE_congr
    {A A' B B' : PreAbstractSimplicialComplex V}
    (hA : A = A') (hB : B = B') (h : A ≤ B) (h' : A' ≤ B') (k : ℕ) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).map (homOfLE h) =
      eqToHom (congrArg
        (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).obj hA) ≫
        (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).map (homOfLE h') ≫
        eqToHom (congrArg
          (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).obj hB).symm := by
  subst hA hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Functoriality conjugation linking inclusion morphisms on `sublevelCliqueComplex G w` to
structure maps in `PreAbstractSimplicialComplex.persistentHomologyDiagram`. -/
theorem sublevelCliqueComplex_persistentHomology_map (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).map
        (homOfLE (sublevelCliqueComplex_mono G w hab)) =
      eqToHom (sublevelCliqueComplex_persistentHomology_obj G w k a) ≫
        (G.cliqueComplex.toPreAbstractSimplicialComplex.persistentHomologyDiagram
          (isFaceMonotone_cliqueFaceWeight G w) k).map
            (homOfLE (WithBot.coe_le_coe.mpr hab)) ≫
        eqToHom (sublevelCliqueComplex_persistentHomology_obj G w k b).symm := by
  rw [PreAbstractSimplicialComplex.persistentHomologyDiagram_map]
  exact zmodTwoHomology_map_homOfLE_congr
    (sublevelCliqueComplex_eq_weightSublevel G w a)
    (sublevelCliqueComplex_eq_weightSublevel G w b)
    (sublevelCliqueComplex_mono G w hab) _ k

end

/-- On any finite vertex type `V`, the `ZMod 2` simplicial homology of `sublevelCliqueComplex G w a`
is finite-dimensional in every degree `k : ℕ`. -/
theorem finiteDimensional_sublevelCliqueComplex_homology [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ) (a : ℝ) :
    FiniteDimensional (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V k).obj
        (sublevelCliqueComplex G w a)) :=
  PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite (Set.toFinite _) k

/-- **Acyclic 0-dimensional sublevel persistence bridge**: when the sampled graph `G` on a finite
vertex type `V` is a forest (`G.IsAcyclic`), every edge entering `(G_sub)_a` merges two distinct
connected components, so the cumulative count of 0D component deaths `|V| - c((G_sub)_a)` equals the
number of edges with weight `≤ a`. -/
theorem acyclic_sublevel_deaths_eq_edge_count [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (w : Sym2 V → ℝ) (a : ℝ) :
    Nat.card V - Nat.card (weightedSublevelGraph G w a).ConnectedComponent =
      (weightedSublevelGraph G w a).edgeSet.ncard := by
  have hsub : (weightedSublevelGraph G w a).IsAcyclic :=
    fun _ c hc ↦ hG (c.mapLe (weightedSublevelGraph_le G w a)) (hc.mapLe _)
  have hcard := hsub.ncard_edgeSet_add_card_connectedComponent
  omega

/-- **Acyclic 0-dimensional triple-filtration persistence bridge**: whenever the undirected
entity skeleton at threshold `a` is acyclic, 0-dimensional component deaths `|E| - c` equal the
edge count of `tripleSublevelGraph S s a`. -/
theorem acyclic_tripleSublevelGraph_deaths_eq_edge_count [Finite E]
    (S : Finset (E × R × E)) (s : (E × R × E) → ℝ) (a : ℝ)
    (hG : (tripleSublevelGraph S s a).IsAcyclic) :
    Nat.card E - Nat.card (tripleSublevelGraph S s a).ConnectedComponent =
      (tripleSublevelGraph S s a).edgeSet.ncard := by
  have hcard := hG.ncard_edgeSet_add_card_connectedComponent
  omega

/-- **Acyclic 0-dimensional superlevel persistence bridge**: for any finite forest `G`, the
cumulative count of 0D component merges in `(G_super)_a` equals the number of edges of `G` with
weight `≥ a`. -/
theorem acyclic_superlevel_deaths_eq_edge_count [Finite V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (w : Sym2 V → ℝ) (a : ℝ) :
    Nat.card V - Nat.card (weightedSuperlevelGraph G w a).ConnectedComponent =
      (weightedSuperlevelGraph G w a).edgeSet.ncard := by
  rw [weightedSuperlevelGraph_eq_sublevel_neg]
  exact acyclic_sublevel_deaths_eq_edge_count hG (fun e ↦ -w e) (-a)

/-- **Cycle sharpness for 0D persistence**: on the complete graph `⊤` on `Fin 3` (a triangle cycle)
with all edge weights `≤ 1`, `(G_sub)_1` has `3` edges but only `3 - 1 = 2` component merges because
the third edge closes a 1-cycle instead of merging 0-dimensional components. -/
theorem triangle_sublevel_deaths_lt_edges :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Sym2 (Fin 3) → ℝ := fun _ ↦ 0
    Nat.card (Fin 3) - Nat.card (weightedSublevelGraph G w 1).ConnectedComponent <
      (weightedSublevelGraph G w 1).edgeSet.ncard := by
  dsimp only
  have htop : weightedSublevelGraph (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ (0 : ℝ)) 1 = ⊤ :=
    weightedSublevelGraph_eq_self_of_le ⊤ _ fun _ _ _ ↦ zero_le_one
  rw [htop]
  have hpre : (⊤ : SimpleGraph (Fin 3)).Preconnected := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simpa using huv)
  have hcc : Nat.card (⊤ : SimpleGraph (Fin 3)).ConnectedComponent = 1 := by
    have : Subsingleton (⊤ : SimpleGraph (Fin 3)).ConnectedComponent :=
      SimpleGraph.Preconnected.subsingleton_connectedComponent hpre
    have : Nonempty (⊤ : SimpleGraph (Fin 3)).ConnectedComponent :=
      ⟨SimpleGraph.connectedComponentMk ⊤ 0⟩
    exact Nat.card_unique
  have hedges : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  rw [Nat.card_fin, hcc, hedges]
  omega

private lemma isAcyclic_of_adj_fin_succ {n : ℕ} {G : SimpleGraph (Fin n)}
    (hstep : ∀ a b : Fin n, G.Adj a b → a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    G.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff]
  have hwalk_le : ∀ (a b : Fin n), a.val + 1 = b.val →
      ∀ {u₀ x : Fin n}, (G.deleteEdges {s(a, b)}).Walk u₀ x → u₀.val ≤ a.val → x.val ≤ a.val := by
    intro a b hab u₀ x p
    induction p with
    | nil => exact fun h ↦ h
    | @cons y z w hadj _ ih =>
      intro hy
      apply ih
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
      rcases hstep y z hadj.1 with hup | hdn
      · have hy_ne : y ≠ a := by
          intro hya
          apply hadj.2
          subst hya
          have hzb : z = b := Fin.ext (by omega)
          rw [hzb]
        omega
      · omega
  rcases hstep u v huv with huv' | hvu'
  · intro hreach
    obtain ⟨p⟩ := hreach
    have hle := hwalk_le u v huv' p le_rfl
    omega
  · intro hreach
    obtain ⟨p⟩ := hreach.symm
    have heq : s(v, u) = s(u, v) := Sym2.eq_swap
    rw [← heq] at p
    have hle := hwalk_le v u hvu' p le_rfl
    omega

/-- **End-to-end 0D death evaluation on `finFourKG`**: at threshold `a = 0`,
`tripleSublevelGraph finFourPosSample finFourScore 0` forms the acyclic path graph `0 - 1 - 2 - 3`
with `4 - 1 = 3` component deaths and `3` active edges. -/
theorem finFourKG_sublevel_deaths_eval :
    let G := tripleSublevelGraph finFourPosSample finFourScore 0
    G.IsAcyclic ∧
      Nat.card (Fin 4) - Nat.card G.ConnectedComponent = 3 ∧
      G.edgeSet.ncard = 3 := by
  intro G
  have hadj_iff : ∀ u v : Fin 4, G.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [G, tripleSublevelGraph_adj, finFourPosSample, finFourScore_def] <;> norm_num
  have hacyc : G.IsAcyclic := isAcyclic_of_adj_fin_succ fun u v h ↦ (hadj_iff u v).mp h
  have hpre : G.Preconnected := by
    have h01 : G.Adj 0 1 := (hadj_iff 0 1).mpr (by decide)
    have h12 : G.Adj 1 2 := (hadj_iff 1 2).mpr (by decide)
    have h23 : G.Adj 2 3 := (hadj_iff 2 3).mpr (by decide)
    have hr : ∀ v : Fin 4, G.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    intro u v
    exact (hr u).symm.trans (hr v)
  have hcc : Nat.card G.ConnectedComponent = 1 := by
    have : Subsingleton G.ConnectedComponent :=
      SimpleGraph.Preconnected.subsingleton_connectedComponent hpre
    have : Nonempty G.ConnectedComponent := ⟨SimpleGraph.connectedComponentMk G 0⟩
    exact Nat.card_unique
  have hdeaths : Nat.card (Fin 4) - Nat.card G.ConnectedComponent = 3 := by
    rw [Nat.card_fin, hcc]
  have hedges : G.edgeSet.ncard = 3 := by
    rw [← acyclic_tripleSublevelGraph_deaths_eq_edge_count finFourPosSample finFourScore 0 hacyc]
    exact hdeaths
  exact ⟨hacyc, hdeaths, hedges⟩

/-- Concatenation `D_sub ⊕ D_super` of sublevel and superlevel persistence point families in `ℝ × ℝ`
(`main.tex`, line 414). -/
def concatPersistenceFamily {ι₁ ι₂ : Type*} (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ) :
    ι₁ ⊕ ι₂ → ℝ × ℝ :=
  Sum.elim dSub dSuper

theorem concatPersistenceFamily_def {ι₁ ι₂ : Type*} (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ) :
    concatPersistenceFamily dSub dSuper = Sum.elim dSub dSuper := by rfl

@[simp]
theorem concatPersistenceFamily_inl {ι₁ ι₂ : Type*} (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ)
    (i : ι₁) : concatPersistenceFamily dSub dSuper (Sum.inl i) = dSub i := by rfl

@[simp]
theorem concatPersistenceFamily_inr {ι₁ ι₂ : Type*} (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ)
    (j : ι₂) : concatPersistenceFamily dSub dSuper (Sum.inr j) = dSuper j := by rfl

end Filtrations

/-! ### 4. Sliced Wasserstein Distance and Knowledge Persistence (`KP`) -/

section KnowledgePersistence

/-- **Planar Knowledge Persistence (`KP`) via Sliced Wasserstein distance** (`main.tex`, lines
423–430, eq. (1)): the real-valued `p`-Sliced Wasserstein distance on `EuclideanSpace ℝ (Fin 2)`
between the persistence-diagram measures `μPos` and `μNeg`. -/
def knowledgePersistenceSW (p : ℝ≥0∞)
    (μPos μNeg : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (MeasureTheory.sphericalSlicedWassersteinEDist p μPos μNeg).toReal

theorem knowledgePersistenceSW_def (p : ℝ≥0∞)
    (μPos μNeg : Measure (EuclideanSpace ℝ (Fin 2))) :
    knowledgePersistenceSW p μPos μNeg =
      (MeasureTheory.sphericalSlicedWassersteinEDist p μPos μNeg).toReal := by rfl

/-- Symmetry of planar Sliced Wasserstein Knowledge Persistence. -/
theorem knowledgePersistenceSW_comm (p : ℝ≥0∞)
    (μPos μNeg : Measure (EuclideanSpace ℝ (Fin 2))) :
    knowledgePersistenceSW p μPos μNeg = knowledgePersistenceSW p μNeg μPos := by
  rw [knowledgePersistenceSW_def, knowledgePersistenceSW_def,
    MeasureTheory.sphericalSlicedWassersteinEDist_comm]

/-- Planar Sliced Wasserstein Knowledge Persistence vanishes on identical diagram measures. -/
@[simp]
theorem knowledgePersistenceSW_self (p : ℝ≥0∞)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    knowledgePersistenceSW p μ μ = 0 := by
  simp [knowledgePersistenceSW_def]

/-- **Score-distribution Knowledge Persistence (`KP`)** (`main.tex`, Section 4.2.4 & Appendix 7.2,
eq. (2)): the real-valued quadratic (`p = 2`) Wasserstein distance between positive and negative
univariate score distributions `μPos, μNeg : Measure ℝ`. -/
def knowledgePersistence (μPos μNeg : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 μPos μNeg).toReal

theorem knowledgePersistence_def (μPos μNeg : Measure ℝ) :
    knowledgePersistence μPos μNeg = (TauCeti.wassersteinEDist 2 μPos μNeg).toReal := by rfl

/-- `knowledgePersistence` is nonnegative for all measures `μPos, μNeg`. -/
theorem knowledgePersistence_nonneg (μPos μNeg : Measure ℝ) :
    0 ≤ knowledgePersistence μPos μNeg := by
  rw [knowledgePersistence_def]
  exact ENNReal.toReal_nonneg

/-- `knowledgePersistence` is symmetric. -/
theorem knowledgePersistence_comm (μPos μNeg : Measure ℝ) :
    knowledgePersistence μPos μNeg = knowledgePersistence μNeg μPos := by
  rw [knowledgePersistence_def, knowledgePersistence_def,
    TauCeti.wassersteinEDist_comm measurable_edist]

/-- `knowledgePersistence` vanishes on identical distributions. -/
@[simp]
theorem knowledgePersistence_self (μ : Measure ℝ) :
    knowledgePersistence μ μ = 0 := by
  simp [knowledgePersistence_def]

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` given by evaluating
at coordinate `0`. -/
def euclideanFinOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)).isometryOfInner
    fun x y ↦ by simp [PiLp.inner_apply]

@[simp]
theorem euclideanFinOneEquivReal_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquivReal x = x 0 := by rfl

@[simp]
theorem norm_euclideanFinOne (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  rw [← euclideanFinOneEquivReal.norm_map, euclideanFinOneEquivReal_apply, Real.norm_eq_abs]

private lemma isometry_inner_unit_fin_one (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    Isometry (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu0 : |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
    rwa [norm_euclideanFinOne] at hu
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have hx : ⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ = x 0 * (u : EuclideanSpace ℝ (Fin 1)) 0 := by
    simp [PiLp.inner_apply]
  have hy : ⟪(u : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ = y 0 * (u : EuclideanSpace ℝ (Fin 1)) 0 := by
    simp [PiLp.inner_apply]
  rw [hx, hy, Real.dist_eq, ← sub_mul, abs_mul, hu0, mul_one, dist_eq_norm,
    norm_euclideanFinOne, PiLp.sub_apply]

private lemma measurableEmbedding_inner_unit_fin_one
    (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    MeasurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ) := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu0 : (u : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := by
    intro h0
    rw [norm_euclideanFinOne, h0, abs_zero] at hu
    exact zero_ne_one hu
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    euclideanFinOneEquivReal.toHomeomorph.trans (Homeomorph.mulRight₀ _ hu0)
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ) = e := by
    ext x
    simp [e, PiLp.inner_apply]
  rw [heq]
  exact e.measurableEmbedding

/-- **1D Sliced Wasserstein equals Wasserstein**: on `EuclideanSpace ℝ (Fin 1)`, every unit-sphere
projection `x ↦ ⟪u, x⟫` (`u ∈ S⁰ = {±1}`) is a measurable isometric equivalence onto `ℝ`, so for
every finite nonzero exponent `p`, `sphericalSlicedWassersteinEDist p μ ν` coincides identically
with `TauCeti.wassersteinEDist p μ ν`. See `knowledgePersistenceSW_fin_one_eq_knowledgePersistence`
and `knowledgePersistenceSW_map_planarVerticalLine` for the planar `(√2)⁻¹` scaling on 0D vertical
persistence lines `{b₀} × ℝ`. -/
theorem sphericalSlicedWassersteinEDist_fin_one_eq_wassersteinEDist {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (μ ν : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.sphericalSlicedWassersteinEDist p μ ν =
      TauCeti.wassersteinEDist p μ ν := by
  rw [MeasureTheory.sphericalSlicedWassersteinEDist_eq_lintegral_rpow hp0 hp_top μ ν]
  have hproj : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      MeasureTheory.projectedWassersteinEDist p
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪(u : EuclideanSpace ℝ (Fin 1)), x⟫_ℝ) μ ν =
        TauCeti.wassersteinEDist p μ ν := fun u ↦ by
    rw [MeasureTheory.projectedWassersteinEDist_def]
    exact TauCeti.wassersteinEDist_map_eq (measurableEmbedding_inner_unit_fin_one u)
      (isometry_inner_unit_fin_one u) μ ν
  simp_rw [hproj]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [lintegral_const, measure_univ, mul_one, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **1D `Fin 1` pushforward bridge**: pushing univariate score distributions `μ, ν : Measure ℝ`
to `EuclideanSpace ℝ (Fin 1)` along `euclideanFinOneEquivReal.symm` identifies quadratic spherical
Sliced Wasserstein distance with `knowledgePersistence μ ν`. -/
theorem knowledgePersistenceSW_fin_one_eq_knowledgePersistence (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (MeasureTheory.sphericalSlicedWassersteinEDist 2
      (μ.map euclideanFinOneEquivReal.symm)
      (ν.map euclideanFinOneEquivReal.symm)).toReal = knowledgePersistence μ ν := by
  have he : MeasurableEmbedding euclideanFinOneEquivReal.symm :=
    euclideanFinOneEquivReal.symm.toHomeomorph.measurableEmbedding
  have hi : Isometry euclideanFinOneEquivReal.symm := euclideanFinOneEquivReal.symm.isometry
  have : IsProbabilityMeasure (μ.map euclideanFinOneEquivReal.symm) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map euclideanFinOneEquivReal.symm) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  rw [sphericalSlicedWassersteinEDist_fin_one_eq_wassersteinEDist (by norm_num) (by norm_num),
    TauCeti.wassersteinEDist_map_eq he hi μ ν, knowledgePersistence_def]

/-- Embedding of a persistence diagram point `(birth, death) : ℝ × ℝ` into
`EuclideanSpace ℝ (Fin 2)`. -/
def planarDiagramPoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

theorem planarDiagramPoint_def (p : ℝ × ℝ) :
    planarDiagramPoint p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2] := by rfl

theorem continuous_planarDiagramPoint : Continuous planarDiagramPoint := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem measurable_planarDiagramPoint : Measurable planarDiagramPoint :=
  continuous_planarDiagramPoint.measurable

/-- Empirical probability measure in `EuclideanSpace ℝ (Fin 2)` supported on the concatenated
sublevel and superlevel persistence point family `concatPersistenceFamily dSub dSuper`. -/
def concatPersistenceMeasure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Nonempty (ι₁ ⊕ ι₂)]
    (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (TauCeti.Probability.empiricalMeasureOfFintype
    (fun i ↦ planarDiagramPoint (concatPersistenceFamily dSub dSuper i)) :
    Measure (EuclideanSpace ℝ (Fin 2)))

theorem concatPersistenceMeasure_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty (ι₁ ⊕ ι₂)] (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ) :
    concatPersistenceMeasure dSub dSuper =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i ↦ planarDiagramPoint (concatPersistenceFamily dSub dSuper i)) :
        Measure (EuclideanSpace ℝ (Fin 2))) := by rfl

instance isProbabilityMeasure_concatPersistenceMeasure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty (ι₁ ⊕ ι₂)] (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ) :
    IsProbabilityMeasure (concatPersistenceMeasure dSub dSuper) := by
  rw [concatPersistenceMeasure_def]
  infer_instance

/-- **Concatenated PD decomposition**: when both sublevel and superlevel diagrams are nonempty,
`concatPersistenceMeasure dSub dSuper` equals the size-weighted convex combination of their
empirical measures in `EuclideanSpace ℝ (Fin 2)`. -/
theorem concatPersistenceMeasure_eq_weighted_add {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] (dSub : ι₁ → ℝ × ℝ) (dSuper : ι₂ → ℝ × ℝ) :
    concatPersistenceMeasure dSub dSuper =
      ((Fintype.card ι₁ : ℝ≥0∞) / (Fintype.card ι₁ + Fintype.card ι₂)) •
          (TauCeti.Probability.empiricalMeasureOfFintype (planarDiagramPoint ∘ dSub) :
            Measure (EuclideanSpace ℝ (Fin 2))) +
        ((Fintype.card ι₂ : ℝ≥0∞) / (Fintype.card ι₁ + Fintype.card ι₂)) •
          (TauCeti.Probability.empiricalMeasureOfFintype (planarDiagramPoint ∘ dSuper) :
            Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [concatPersistenceMeasure_def, concatPersistenceFamily_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]
  have hsum : (fun i ↦ planarDiagramPoint (Sum.elim dSub dSuper i)) =
      Sum.elim (planarDiagramPoint ∘ dSub) (planarDiagramPoint ∘ dSuper) := by
    ext i
    rcases i with i | j <;> rfl
  rw [hsum, TauCeti.Probability.empiricalFiniteMeasure_sumElim,
    FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul,
    ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  have hpos : ((Fintype.card ι₁ : NNReal) + Fintype.card ι₂) ≠ 0 := by
    have h1 : Fintype.card ι₁ ≠ 0 := Fintype.card_ne_zero
    exact_mod_cast (by omega : Fintype.card ι₁ + Fintype.card ι₂ ≠ 0)
  simp only [ENNReal.smul_def, ENNReal.coe_div hpos, ENNReal.coe_add, ENNReal.coe_natCast]

/-- Planar `SW_p` vanishes between two concatenated empirical PD measures (for `p ≠ 0`) if and
only if the concatenated empirical measures coincide. -/
theorem sphericalSlicedWassersteinEDist_concatPersistenceMeasure_eq_zero_iff {p : ℝ≥0∞}
    (hp : p ≠ 0) {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (ι₃ ⊕ ι₄)]
    (dPosSub : ι₁ → ℝ × ℝ) (dPosSuper : ι₂ → ℝ × ℝ)
    (dNegSub : ι₃ → ℝ × ℝ) (dNegSuper : ι₄ → ℝ × ℝ) :
    MeasureTheory.sphericalSlicedWassersteinEDist p
        (concatPersistenceMeasure dPosSub dPosSuper)
        (concatPersistenceMeasure dNegSub dNegSuper) = 0 ↔
      concatPersistenceMeasure dPosSub dPosSuper =
        concatPersistenceMeasure dNegSub dNegSuper :=
  MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff hp _ _

/-- Affine scaling law for 1D `W_p`: for every `p : ℝ≥0∞`, `c a : ℝ`, and probability measures
`μ, ν` on `ℝ`, pushing forward along `y ↦ c + a * y` scales `TauCeti.wassersteinEDist p` by
`‖a‖ₑ`. -/
theorem wassersteinEDist_map_affine (p : ℝ≥0∞) (c a : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p (μ.map fun y ↦ c + a * y) (ν.map fun y ↦ c + a * y) =
      ‖a‖ₑ * TauCeti.wassersteinEDist p μ ν := by
  by_cases ha : a = 0
  · subst ha
    have hconst : ∀ η : Measure ℝ, [IsProbabilityMeasure η] →
        η.map (fun _ : ℝ ↦ c) = Measure.dirac c := fun η _ ↦ by
      rw [Measure.map_const, measure_univ, one_smul]
    simp [hconst μ, hconst ν]
  · have hmeas_add : Measurable fun z : ℝ ↦ c + z := by fun_prop
    have hmeas_mul (k : ℝ) : Measurable fun y : ℝ ↦ k * y := by fun_prop
    have hcomp : ∀ η : Measure ℝ,
        η.map (fun y ↦ c + a * y) = (η.map (fun y ↦ a * y)).map (fun z ↦ c + z) := fun η ↦ by
      rw [Measure.map_map hmeas_add (hmeas_mul a)]
      rfl
    have heShift : MeasurableEmbedding (fun z : ℝ ↦ c + z) :=
      (Homeomorph.addLeft c).measurableEmbedding
    have hiShift : Isometry (fun z : ℝ ↦ c + z) :=
      Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
    rw [hcomp μ, hcomp ν, TauCeti.wassersteinEDist_map_eq heShift hiShift]
    have hLip (k : ℝ) : LipschitzWith ‖k‖₊ (fun y : ℝ ↦ k * y) :=
      lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
        simp only [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, ← mul_sub, abs_mul]
        exact le_rfl
    have hcoe (k : ℝ) : (‖k‖₊ : ℝ≥0∞) = ‖k‖ₑ := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ofReal_norm]
    have hupper : TauCeti.wassersteinEDist p (μ.map (fun y ↦ a * y)) (ν.map (fun y ↦ a * y)) ≤
        ‖a‖ₑ * TauCeti.wassersteinEDist p μ ν := by
      rw [← hcoe a]
      exact TauCeti.wassersteinEDist_map_le_mul_of_ne_zero measurable_edist (hmeas_mul a)
        (hLip a) (nnNorm_ne_zero_iff.mpr ha) μ ν
    have hinv_upper : TauCeti.wassersteinEDist p μ ν ≤
        ‖a⁻¹‖ₑ * TauCeti.wassersteinEDist p
          (μ.map (fun y ↦ a * y)) (ν.map (fun y ↦ a * y)) := by
      have hback : ∀ η : Measure ℝ,
          (η.map (fun y ↦ a * y)).map (fun z ↦ a⁻¹ * z) = η := fun η ↦ by
        rw [Measure.map_map (hmeas_mul a⁻¹) (hmeas_mul a)]
        simp [Function.comp_def, ha]
      have hle := TauCeti.wassersteinEDist_map_le_mul_of_ne_zero (p := p) measurable_edist
        (hmeas_mul a⁻¹) (hLip a⁻¹) (nnNorm_ne_zero_iff.mpr (inv_ne_zero ha))
        (μ.map (fun y ↦ a * y)) (ν.map (fun y ↦ a * y))
      rw [hback μ, hback ν, hcoe a⁻¹] at hle
      exact hle
    refine le_antisymm hupper ?_
    calc ‖a‖ₑ * TauCeti.wassersteinEDist p μ ν
        ≤ ‖a‖ₑ * (‖a⁻¹‖ₑ *
            TauCeti.wassersteinEDist p (μ.map (fun y ↦ a * y)) (ν.map (fun y ↦ a * y))) := by
          gcongr
      _ = (‖a‖ₑ * ‖a⁻¹‖ₑ) *
            TauCeti.wassersteinEDist p (μ.map (fun y ↦ a * y)) (ν.map (fun y ↦ a * y)) := by
          rw [mul_assoc]
      _ = TauCeti.wassersteinEDist p (μ.map (fun y ↦ a * y)) (ν.map (fun y ↦ a * y)) := by
          have hmul1 : ‖a‖ₑ * ‖a⁻¹‖ₑ = 1 := by
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ ha, abs_one,
              ENNReal.ofReal_one]
          rw [hmul1, one_mul]

/-- Affine line embedding `y ↦ x₀ + y • e` into `EuclideanSpace ℝ (Fin 2)`. -/
def planarLineEmbed (x₀ e : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x₀ + y • e

theorem planarLineEmbed_def (x₀ e : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    planarLineEmbed x₀ e y = x₀ + y • e := by rfl

theorem continuous_planarLineEmbed (x₀ e : EuclideanSpace ℝ (Fin 2)) :
    Continuous (planarLineEmbed x₀ e) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem measurable_planarLineEmbed (x₀ e : EuclideanSpace ℝ (Fin 2)) :
    Measurable (planarLineEmbed x₀ e) :=
  (continuous_planarLineEmbed x₀ e).measurable

/-- Vertical 0-dimensional persistence diagram line `y ↦ (b₀, y)` in `EuclideanSpace ℝ (Fin 2)`
at common birth scale `b₀`. -/
def planarVerticalLine (b₀ y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarDiagramPoint (b₀, y)

theorem planarVerticalLine_def (b₀ y : ℝ) :
    planarVerticalLine b₀ y = planarDiagramPoint (b₀, y) := by rfl

theorem planarVerticalLine_eq_planarLineEmbed (b₀ : ℝ) :
    planarVerticalLine b₀ =
      planarLineEmbed (planarDiagramPoint (b₀, 0))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  ext y i
  fin_cases i <;>
    simp [planarVerticalLine_def, planarLineEmbed_def, planarDiagramPoint_def]

/-- **Planar line `SW_p ↔ W_p` scaling law**: pushing univariate probability measures `μ, ν` onto
any unit-direction line `y ↦ x₀ + y • e` (`‖e‖ = 1`) in `ℝ²` multiplies `W_p` by the exact
1D-to-2D spherical projection factor `(sphericalMomentConst 2 p.toReal) ^ (1 / p.toReal)`. -/
theorem sphericalSlicedWassersteinEDist_map_planarLineEmbed {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (x₀ : EuclideanSpace ℝ (Fin 2))
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.sphericalSlicedWassersteinEDist p
        (μ.map (planarLineEmbed x₀ e)) (ν.map (planarLineEmbed x₀ e)) =
      ENNReal.ofReal (MeasureTheory.sphericalMomentConst 2 p.toReal ^ (1 / p.toReal)) *
        TauCeti.wassersteinEDist p μ ν := by
  have hmeas := measurable_planarLineEmbed x₀ e
  have : IsProbabilityMeasure (μ.map (planarLineEmbed x₀ e)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map (planarLineEmbed x₀ e)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  rw [MeasureTheory.sphericalSlicedWassersteinEDist_eq_lintegral_rpow hp0 hp_top]
  have hproj : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      MeasureTheory.projectedWassersteinEDist p
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪(u : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ)
          (μ.map (planarLineEmbed x₀ e)) (ν.map (planarLineEmbed x₀ e)) =
        ‖⟪(u : EuclideanSpace ℝ (Fin 2)), e⟫_ℝ‖ₑ * TauCeti.wassersteinEDist p μ ν := fun u ↦ by
    have hm_in : Measurable
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪(u : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ) := by
      fun_prop
    have hcomp :
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪(u : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ) ∘
          planarLineEmbed x₀ e =
        fun y : ℝ ↦
          ⟪(u : EuclideanSpace ℝ (Fin 2)), x₀⟫_ℝ +
            ⟪(u : EuclideanSpace ℝ (Fin 2)), e⟫_ℝ * y := by
      ext y
      simp only [Function.comp_apply, planarLineEmbed_def, inner_add_right, real_inner_smul_right]
      ring
    rw [MeasureTheory.projectedWassersteinEDist_def, Measure.map_map hm_in hmeas,
      Measure.map_map hm_in hmeas, hcomp]
    exact wassersteinEDist_map_affine p _ _ μ ν
  simp_rw [hproj]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hm_enorm : Measurable fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ‖⟪(u : EuclideanSpace ℝ (Fin 2)), e⟫_ℝ‖ₑ ^ p.toReal := by
    have hc : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        ⟪(u : EuclideanSpace ℝ (Fin 2)), e⟫_ℝ :=
      continuous_subtype_val.inner continuous_const
    exact (continuous_eNorm.comp hc).measurable.pow_const p.toReal
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
  rw [lintegral_mul_const _ hm_enorm]
  have hmom := MeasureTheory.lintegral_enorm_inner_rpow_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin 2)) (by simp) hp_pos.le e
  simp only [finrank_euclideanSpace_fin] at hmom
  rw [hmom, ← ofReal_norm, he, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg
      (MeasureTheory.sphericalMomentConst_pos (by simp) (by linarith)).le (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Planar 2-Sliced Wasserstein vs. 1D `knowledgePersistence` bridge**: pushing univariate
score distributions `μ, ν : Measure ℝ` onto any unit-direction line in `ℝ²` gives exact scaling
`knowledgePersistenceSW 2 = (√2)⁻¹ * knowledgePersistence`. -/
theorem knowledgePersistenceSW_map_planarLineEmbed (x₀ : EuclideanSpace ℝ (Fin 2))
    {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    knowledgePersistenceSW 2 (μ.map (planarLineEmbed x₀ e)) (ν.map (planarLineEmbed x₀ e)) =
      (Real.sqrt 2)⁻¹ * knowledgePersistence μ ν := by
  have hconst : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.sqrt_eq_rpow, one_div]
  rw [knowledgePersistenceSW_def,
    sphericalSlicedWassersteinEDist_map_planarLineEmbed (by norm_num) (by norm_num) x₀ he μ ν,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    MeasureTheory.sphericalMomentConst_two_exponent le_rfl, Nat.cast_ofNat,
    hconst, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), knowledgePersistence_def]

/-- **Vertical 0D persistence diagram reduction** (`main.tex`, lines 428–430, 896–902): when
0-dimensional persistence diagrams lie on the common birth line `{b₀} × ℝ` in `ℝ²`, planar
`knowledgePersistenceSW 2` equals `(√2)⁻¹ * knowledgePersistence μ ν`. -/
theorem knowledgePersistenceSW_map_planarVerticalLine (b₀ : ℝ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    knowledgePersistenceSW 2
        (μ.map (planarVerticalLine b₀)) (ν.map (planarVerticalLine b₀)) =
      (Real.sqrt 2)⁻¹ * knowledgePersistence μ ν := by
  have he : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [planarVerticalLine_eq_planarLineEmbed b₀]
  exact knowledgePersistenceSW_map_planarLineEmbed _ he μ ν

private lemma concatPersistenceMeasure_vertical_eq (b₀ : ℝ)
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [Nonempty (κ₁ ⊕ κ₂)]
    (f₁ : κ₁ → ℝ) (f₂ : κ₂ → ℝ) :
    concatPersistenceMeasure (fun i ↦ (b₀, f₁ i)) (fun j ↦ (b₀, f₂ j)) =
      ((TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim f₁ f₂) : Measure ℝ)).map
        (planarVerticalLine b₀) := by
  have hm : Measurable (planarVerticalLine b₀) := by
    rw [planarVerticalLine_eq_planarLineEmbed]
    exact measurable_planarLineEmbed _ _
  rw [concatPersistenceMeasure_def, concatPersistenceFamily_def,
    ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype hm]
  congr 2
  ext x
  rcases x with i | j <;> rfl

/-- **Empirical concatenated 0D persistence diagram bridge**: for finite positive and negative 0D
death-value families sharing birth scale `b₀`, planar `knowledgePersistenceSW 2` between their
concatenated empirical measures equals `(√2)⁻¹` times `knowledgePersistence` between the combined
1D empirical score measures. -/
theorem knowledgePersistenceSW_concatPersistenceMeasure_vertical (b₀ : ℝ)
    {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (ι₃ ⊕ ι₄)]
    (sPosSub : ι₁ → ℝ) (sPosSuper : ι₂ → ℝ) (sNegSub : ι₃ → ℝ) (sNegSuper : ι₄ → ℝ) :
    knowledgePersistenceSW 2
        (concatPersistenceMeasure (fun i ↦ (b₀, sPosSub i)) (fun j ↦ (b₀, sPosSuper j)))
        (concatPersistenceMeasure (fun i ↦ (b₀, sNegSub i)) (fun j ↦ (b₀, sNegSuper j))) =
      (Real.sqrt 2)⁻¹ *
        knowledgePersistence
          (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim sPosSub sPosSuper) :
            Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype (Sum.elim sNegSub sNegSuper) :
            Measure ℝ) := by
  rw [concatPersistenceMeasure_vertical_eq b₀ sPosSub sPosSuper,
    concatPersistenceMeasure_vertical_eq b₀ sNegSub sNegSuper]
  exact knowledgePersistenceSW_map_planarVerticalLine b₀ _ _

end KnowledgePersistence

end Papers.arxiv_2301_12929
