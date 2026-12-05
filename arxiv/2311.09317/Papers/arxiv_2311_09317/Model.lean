module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.UniformOn

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Probability.Independence.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Random Community Affiliation Graph Model and Connectivity Parameters

Formalization of the random community affiliation (superposition of Bernoulli random graphs) model
from Bloznelis, Marma, and Vaicekauskas (`arXiv:2311.09317`, Sections 1.1 and 2):

1. **Core scalar functions**: `communityDegreeProb`, `communityDegreeProbPair`.
2. **Fixed-`(x, q)` community law**: `fixedCommunityEdgeGraph`, `fixedCommunityLaw`.
3. **Random community and superposition laws**: `randomCommunityLaw`, `superpositionGraph`,
   `superpositionGraphLaw`, `iidSuperpositionGraphLaw`.
4. **Connectivity and component events**: `initFinset`, `hasNoCutEdges`, `allIsolated`,
   `isolatedVertexCount`, `isConnectedComponentOf`, `hasComponentOfCardRange`.
5. **Model parameters and sanity check**: `communityAlpha`, `communityKappa`,
   `communityTruncKappa`, `communityLogMoment`, `communityAvgMeasure`, `communityLambda`,
   `communityTruncLambda`, `communityLambdaStar`, and the `Fin 2` connectivity evaluation.

## Main declarations

- `Papers.arxiv_2311_09317.communityDegreeProb`,
  `Papers.arxiv_2311_09317.communityDegreeProbPair`,
  `Papers.arxiv_2311_09317.communityDegreeProbPair_le_communityDegreeProb`,
  `Papers.arxiv_2311_09317.fixedCommunityEdgeGraph`,
  `Papers.arxiv_2311_09317.fixedCommunityLaw`,
  `Papers.arxiv_2311_09317.isProbabilityMeasure_fixedCommunityLaw`,
  `Papers.arxiv_2311_09317.fixedCommunityLaw_real_apply`,
  `Papers.arxiv_2311_09317.measurable_fixedCommunityLaw`,
  `Papers.arxiv_2311_09317.fixedCommunityLaw_map_comap_perm`,
  `Papers.arxiv_2311_09317.randomCommunityLaw`,
  `Papers.arxiv_2311_09317.superpositionGraph`,
  `Papers.arxiv_2311_09317.superpositionGraphLaw`,
  `Papers.arxiv_2311_09317.iidSuperpositionGraphLaw`,
  `Papers.arxiv_2311_09317.superpositionGraphLaw_real_edgeSet_disjoint`,
  `Papers.arxiv_2311_09317.measure_pi_real_inter_of_disjoint_coords`,
  `Papers.arxiv_2311_09317.initFinset`,
  `Papers.arxiv_2311_09317.hasNoCutEdges`,
  `Papers.arxiv_2311_09317.allIsolated`,
  `Papers.arxiv_2311_09317.isolatedVertexCount`,
  `Papers.arxiv_2311_09317.factorialMoment_isolatedVertexCount`,
  `Papers.arxiv_2311_09317.isConnectedComponentOf`,
  `Papers.arxiv_2311_09317.hasComponentOfCardRange`,
  `Papers.arxiv_2311_09317.not_connected_iff_hasComponentOfCardRange`,
  `Papers.arxiv_2311_09317.abs_connected_sub_isolatedVertexCount_eq_zero_le`,
  `Papers.arxiv_2311_09317.superpositionGraphLaw_real_hasComponentOfCardRange_le`,
  `Papers.arxiv_2311_09317.communityAlpha`,
  `Papers.arxiv_2311_09317.communityKappa`,
  `Papers.arxiv_2311_09317.communityTruncKappa`,
  `Papers.arxiv_2311_09317.communityLogMoment`,
  `Papers.arxiv_2311_09317.communityAvgMeasure`,
  `Papers.arxiv_2311_09317.communityLambda`,
  `Papers.arxiv_2311_09317.communityTruncLambda`,
  `Papers.arxiv_2311_09317.communityLambdaStar`,
  `Papers.arxiv_2311_09317.communityAlpha_le_communityKappa`,
  `Papers.arxiv_2311_09317.communityKappa_pos_of_communityAlpha_pos`,
  `Papers.arxiv_2311_09317.fixedCommunityLaw_two_two_half_connected`.

## Source correspondence

`main.tex` (`arXiv:2311.09317`):
- Section 1.1: `communityDegreeProb`, `fixedCommunityEdgeGraph`, `fixedCommunityLaw`,
  `randomCommunityLaw`, `superpositionGraph`, `superpositionGraphLaw`, `iidSuperpositionGraphLaw`,
  `communityAlpha`, `communityKappa`, `communityAvgMeasure`, `communityLambda`,
  `communityLambdaStar`, `communityAlpha_le_communityKappa`,
  `communityKappa_pos_of_communityAlpha_pos`.
- Section 2: `initFinset`, `hasNoCutEdges`, `allIsolated`,
  `isolatedVertexCount`, `factorialMoment_isolatedVertexCount`, `isConnectedComponentOf`,
  `hasComponentOfCardRange`, `not_connected_iff_hasComponentOfCardRange`,
  `abs_connected_sub_isolatedVertexCount_eq_zero_le`,
  `superpositionGraphLaw_real_hasComponentOfCardRange_le`, `communityDegreeProbPair`,
  `communityDegreeProbPair_le_communityDegreeProb`, `communityTruncKappa`, `communityTruncLambda`,
  `communityLogMoment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Nat ProbabilityTheory Topology

/-! ### 1. Core scalar functions -/

section ScalarFunctions
/-- Probability that a vertex in a community of size `x` with edge probability `q` has at least one
incident edge inside the community: `h(x, q) = 1 - (1 - q) ^ (x - 1)`. -/
def communityDegreeProb (x : ℕ) (q : ℝ) : ℝ := 1 - (1 - q) ^ (x - 1)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityDegreeProb`. -/
theorem communityDegreeProb_def (x : ℕ) (q : ℝ) :
    communityDegreeProb x q = 1 - (1 - q) ^ (x - 1) := by rfl
/-- At community size `0`, `communityDegreeProb 0 q = 0`. -/
@[simp, grind =] theorem communityDegreeProb_zero (q : ℝ) : communityDegreeProb 0 q = 0 := by
  simp [communityDegreeProb_def]
/-- At community size `1`, `communityDegreeProb 1 q = 0`. -/
@[simp, grind =] theorem communityDegreeProb_one (q : ℝ) : communityDegreeProb 1 q = 0 := by
  simp [communityDegreeProb_def]
/-- For `q ∈ [0, 1]`, `0 ≤ communityDegreeProb x q`. -/
theorem communityDegreeProb_nonneg (x : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ communityDegreeProb x q := sub_nonneg.mpr <| pow_le_one₀ (sub_nonneg.mpr hq1) (by linarith)
/-- For `q ≤ 1`, `communityDegreeProb x q ≤ 1`. -/
theorem communityDegreeProb_le_one (x : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    communityDegreeProb x q ≤ 1 := by
  rw [communityDegreeProb_def]; linarith [pow_nonneg (sub_nonneg.mpr hq1) (x - 1)]
/-- For `2 ≤ x` and `q ∈ [0, 1]`, `q ≤ communityDegreeProb x q`. -/
theorem le_communityDegreeProb {x : ℕ} (hx : 2 ≤ x) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ≤ communityDegreeProb x q := by
  rw [communityDegreeProb_def]
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith) (by omega : 1 ≤ x - 1)
  rw [pow_one] at h; linarith
/-- For `q ∈ [0, 1]`, `x ↦ communityDegreeProb x q` is nondecreasing. -/
theorem communityDegreeProb_mono_left {x y : ℕ} (hxy : x ≤ y) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : communityDegreeProb x q ≤ communityDegreeProb y q := by
  rw [communityDegreeProb_def, communityDegreeProb_def]
  linarith [pow_le_pow_of_le_one (sub_nonneg.mpr hq1) (by linarith) (Nat.sub_le_sub_right hxy 1)]
/-- For `q₁ ≤ q₂ ≤ 1`, `communityDegreeProb x q₁ ≤ communityDegreeProb x q₂`. -/
theorem communityDegreeProb_mono_right (x : ℕ) {q₁ q₂ : ℝ} (hq12 : q₁ ≤ q₂) (hq2 : q₂ ≤ 1) :
    communityDegreeProb x q₁ ≤ communityDegreeProb x q₂ := by
  rw [communityDegreeProb_def, communityDegreeProb_def]
  have h : (1 - q₂) ^ (x - 1) ≤ (1 - q₁) ^ (x - 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq2) (by linarith) _
  linarith
/-- Linear upper bound `communityDegreeProb x q ≤ ((x - 1 : ℕ) : ℝ) * q` for `q ≤ 1`. -/
theorem communityDegreeProb_le_mul (x : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    communityDegreeProb x q ≤ ((x - 1 : ℕ) : ℝ) * q := by
  rw [communityDegreeProb_def]
  have hbern : 1 - ((x - 1 : ℕ) : ℝ) * q ≤ (1 - q) ^ (x - 1) := by
    have h := one_add_mul_le_pow (a := -q) (by linarith) (x - 1)
    simpa [sub_eq_add_neg, mul_neg] using h
  linarith
/-- Continuity of `(x, q) ↦ communityDegreeProb x q` on `ℕ × unitInterval`. -/
@[fun_prop] theorem continuous_communityDegreeProb :
    Continuous (fun p : ℕ × unitInterval ↦ communityDegreeProb p.1 (p.2 : ℝ)) := by
  refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
  change Continuous (fun q : unitInterval ↦ 1 - (1 - (q : ℝ)) ^ (x - 1)); fun_prop
/-- Pairwise community non-isolation probability `h₁(x, q) = q + (1 - q) (1 - (1 - q)^(x - 2))^2`.
-/
def communityDegreeProbPair (x : ℕ) (q : ℝ) : ℝ := q + (1 - q) * (1 - (1 - q) ^ (x - 2)) ^ 2
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityDegreeProbPair`. -/
theorem communityDegreeProbPair_def (x : ℕ) (q : ℝ) :
    communityDegreeProbPair x q = q + (1 - q) * (1 - (1 - q) ^ (x - 2)) ^ 2 := by rfl
/-- For `2 ≤ x` and `q ∈ [0, 1]`, `communityDegreeProbPair x q ≤ communityDegreeProb x q`. -/
theorem communityDegreeProbPair_le_communityDegreeProb {x : ℕ} (hx : 2 ≤ x) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : communityDegreeProbPair x q ≤ communityDegreeProb x q := by
  rw [communityDegreeProbPair_def, communityDegreeProb_def]; set r : ℝ := 1 - q
  have hr0 : 0 ≤ r := sub_nonneg.mpr hq1; have hr1 : r ≤ 1 := by simp [r, hq0]
  have hpow : r ^ (2 * (x - 2) + 1) ≤ r ^ ((x - 2) + 1) :=
    pow_le_pow_of_le_one hr0 hr1 (by omega)
  have halg : q + r * (1 - r ^ (x - 2)) ^ 2 =
      1 - 2 * r ^ ((x - 2) + 1) + r ^ (2 * (x - 2) + 1) := by
    have hq : q = 1 - r := by simp [r]
    rw [hq, pow_succ, pow_succ, two_mul, pow_add]; ring
  rw [show x - 1 = (x - 2) + 1 by omega, halg]; linarith
end ScalarFunctions
/-! ### 2. Fixed-`(x, q)` Bernoulli random subgraph law on `Fin n` -/
section FixedCommunityLaw

/-- Restriction of a simple graph `H` on `Fin n` to edges with both endpoints in `V`. -/
def fixedCommunityEdgeGraph {n : ℕ} (V : Finset (Fin n)) (H : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ∈ V ∧ v ∈ V ∧ H.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.2.2⟩
/-- Adjacency characterization of `fixedCommunityEdgeGraph`. -/
@[simp, grind =] theorem fixedCommunityEdgeGraph_adj {n : ℕ} (V : Finset (Fin n))
    (H : SimpleGraph (Fin n)) (u v : Fin n) :
    (fixedCommunityEdgeGraph V H).Adj u v ↔ u ∈ V ∧ v ∈ V ∧ H.Adj u v := Iff.rfl
/-- `fixedCommunityEdgeGraph V H` is always a subgraph of `H`. -/
theorem fixedCommunityEdgeGraph_le {n : ℕ} (V : Finset (Fin n)) (H : SimpleGraph (Fin n)) :
    fixedCommunityEdgeGraph V H ≤ H := fun _ _ h ↦ h.2.2
/-- `fixedCommunityEdgeGraph` is measurable on `Finset (Fin n) × SimpleGraph (Fin n)`. -/
@[fun_prop] theorem measurable_fixedCommunityEdgeGraph (n : ℕ) :
    Measurable (fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦
      fixedCommunityEdgeGraph p.1 p.2) := by
  refine SimpleGraph.measurable_iff_adj.mpr fun u v ↦ ?_
  have h1 : Measurable (fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦ u ∈ p.1) :=
    (measurable_of_countable (fun V : Finset (Fin n) ↦ u ∈ V)).comp measurable_fst
  have h2 : Measurable (fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦ v ∈ p.1) :=
    (measurable_of_countable (fun V : Finset (Fin n) ↦ v ∈ V)).comp measurable_fst
  have h3 : Measurable (fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦ p.2.Adj u v) :=
    (SimpleGraph.measurable_iff_adj.mp measurable_id u v).comp measurable_snd
  exact h1.and (h2.and h3)
/-- Equivariance of `fixedCommunityEdgeGraph` under vertex permutations `σ : Equiv.Perm (Fin n)`. -/
theorem fixedCommunityEdgeGraph_comap_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (V : Finset (Fin n)) (H : SimpleGraph (Fin n)) :
    (fixedCommunityEdgeGraph V H).comap σ =
      fixedCommunityEdgeGraph (V.map σ.symm.toEmbedding) (H.comap σ) := by
  ext u v; simp only [comap_adj, fixedCommunityEdgeGraph_adj, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨hu, hv, h⟩ ↦ ⟨⟨σ u, hu, by simp⟩, ⟨σ v, hv, by simp⟩, h⟩,
    fun ⟨⟨_, ha, hae⟩, ⟨_, hb, hbe⟩, h⟩ ↦
      ⟨by simpa [← hae] using ha, by simpa [← hbe] using hb, h⟩⟩
/-- Law of a single Bernoulli random community on `Fin n` with deterministic size `min x n` and
edge probability `q : unitInterval`. -/
noncomputable def fixedCommunityLaw (n x : ℕ) (q : unitInterval) : Measure (SimpleGraph (Fin n)) :=
  ((uniformOn
      (((Finset.univ : Finset (Fin n)).powersetCard (min x n) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n)))).prod
    (SimpleGraph.binomialRandomMeasure (Fin n) q)).map
    (fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦ fixedCommunityEdgeGraph p.1 p.2)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.fixedCommunityLaw`. -/
theorem fixedCommunityLaw_def (n x : ℕ) (q : unitInterval) :
    fixedCommunityLaw n x q = ((uniformOn
      (((Finset.univ : Finset (Fin n)).powersetCard (min x n) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n)))).prod (SimpleGraph.binomialRandomMeasure (Fin n) q)).map
      (fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦ fixedCommunityEdgeGraph p.1 p.2) := by rfl
private lemma isProbabilityMeasure_uniformOn_powersetCard_min (n x : ℕ) :
    IsProbabilityMeasure (uniformOn
      (((Finset.univ : Finset (Fin n)).powersetCard (min x n) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n)))) := by
  refine isProbabilityMeasure_uniformOn (Finset.finite_toSet _) (Finset.coe_nonempty.mpr ?_)
  rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.choose_pos (Nat.min_le_right x n)
/-- `fixedCommunityLaw n x q` is unconditionally a probability measure for all `n, x, q`. -/
instance isProbabilityMeasure_fixedCommunityLaw (n x : ℕ) (q : unitInterval) :
    IsProbabilityMeasure (fixedCommunityLaw n x q) := by
  have _ := isProbabilityMeasure_uniformOn_powersetCard_min n x; rw [fixedCommunityLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fixedCommunityEdgeGraph n).aemeasurable).mpr inferInstance
private lemma fixedCommunityEdgeGraph_eq_bot_of_card_le_one {n : ℕ} {V : Finset (Fin n)}
    (hV : V.card ≤ 1) (H : SimpleGraph (Fin n)) : fixedCommunityEdgeGraph V H = ⊥ := by
  ext u v; simp only [fixedCommunityEdgeGraph_adj, bot_adj, iff_false, not_and]
  exact fun hu hv hadj ↦ hadj.ne (Finset.card_le_one.mp hV u hu v hv)
/-- Exact `ℝ≥0∞` averaging formula for `fixedCommunityLaw n x q` over vertex subsets of size
`min x n`. -/
theorem fixedCommunityLaw_apply (n x : ℕ) (q : unitInterval) (S : Set (SimpleGraph (Fin n))) :
    fixedCommunityLaw n x q S = ((n.choose (min x n) : ℝ≥0∞))⁻¹ *
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        SimpleGraph.binomialRandomMeasure (Fin n) q {H | fixedCommunityEdgeGraph V H ∈ S} := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (min x n)
  have _ := isProbabilityMeasure_uniformOn_powersetCard_min n x
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hpre : MeasurableSet ((fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦
      fixedCommunityEdgeGraph p.1 p.2) ⁻¹' S) := (measurable_fixedCommunityEdgeGraph n) hS
  rw [fixedCommunityLaw_def, Measure.map_apply (measurable_fixedCommunityEdgeGraph n) hS,
    Measure.prod_apply hpre, lintegral_fintype]
  have hcount : Measure.count (P : Set (Finset (Fin n))) = (n.choose (min x n) : ℝ≥0∞) := by
    rw [Measure.count_apply_finset]; simp [P]
  have hsing (V : Finset (Fin n)) : uniformOn (P : Set (Finset (Fin n))) {V} =
      if V ∈ P then ((n.choose (min x n) : ℝ≥0∞))⁻¹ else 0 := by
    rw [uniformOn, cond_apply P.measurableSet, hcount]
    by_cases hV : V ∈ P
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hV), Measure.count_singleton,
        mul_one, ite_eq_left hV]
    · rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hV), measure_empty,
        mul_zero, ite_eq_right hV]
  calc ∑ V : Finset (Fin n), SimpleGraph.binomialRandomMeasure (Fin n) q (Prod.mk V ⁻¹'
        ((fun p : Finset (Fin n) × SimpleGraph (Fin n) ↦
          fixedCommunityEdgeGraph p.1 p.2) ⁻¹' S)) * uniformOn (P : Set (Finset (Fin n))) {V}
      = ∑ V ∈ Finset.univ, if V ∈ P then ((n.choose (min x n) : ℝ≥0∞))⁻¹ *
          SimpleGraph.binomialRandomMeasure (Fin n) q
            {H | fixedCommunityEdgeGraph V H ∈ S} else 0 := by
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          rw [hsing V]; by_cases hV : V ∈ P <;> simp [hV, mul_comm]; rfl
    _ = ((n.choose (min x n) : ℝ≥0∞))⁻¹ * ∑ V ∈ P,
          SimpleGraph.binomialRandomMeasure (Fin n) q {H | fixedCommunityEdgeGraph V H ∈ S} := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
/-- Real-valued averaging formula for `fixedCommunityLaw n x q`. -/
theorem fixedCommunityLaw_real_apply (n x : ℕ) (q : unitInterval) (S : Set (SimpleGraph (Fin n))) :
    (fixedCommunityLaw n x q).real S = ((n.choose (min x n) : ℝ))⁻¹ *
      ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
        (SimpleGraph.binomialRandomMeasure (Fin n) q).real
          {H | fixedCommunityEdgeGraph V H ∈ S} := by
  rw [measureReal_def, fixedCommunityLaw_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
private lemma fixedCommunityLaw_eq_dirac_bot_of_le_one {n x : ℕ} (hx : x ≤ 1) (q : unitInterval) :
    fixedCommunityLaw n x q = Measure.dirac ⊥ := by
  classical
  ext S hS; rw [fixedCommunityLaw_apply, Measure.dirac_apply' _ hS]
  have hterm : ∀ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
      SimpleGraph.binomialRandomMeasure (Fin n) q {H | fixedCommunityEdgeGraph V H ∈ S} =
        S.indicator 1 ⊥ := fun V hV ↦ by
    have hcard : V.card ≤ 1 := by have hc := (Finset.mem_powersetCard.mp hV).2; omega
    have hset : {H : SimpleGraph (Fin n) | fixedCommunityEdgeGraph V H ∈ S} =
        if (⊥ : SimpleGraph (Fin n)) ∈ S then Set.univ else ∅ := by
      ext H; have hbot := fixedCommunityEdgeGraph_eq_bot_of_card_le_one hcard H
      by_cases h : (⊥ : SimpleGraph (Fin n)) ∈ S <;> simp [hbot, h]
    rw [hset]; by_cases h : (⊥ : SimpleGraph (Fin n)) ∈ S <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hpos : (n.choose (min x n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.min_le_right x n)).ne'
  rw [ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _), one_mul]
/-- At community size `0`, `fixedCommunityLaw n 0 q` is `Measure.dirac ⊥`. -/
@[simp, grind =] theorem fixedCommunityLaw_zero (n : ℕ) (q : unitInterval) :
    fixedCommunityLaw n 0 q = Measure.dirac ⊥ :=
  fixedCommunityLaw_eq_dirac_bot_of_le_one (Nat.zero_le 1) q
/-- At community size `1`, `fixedCommunityLaw n 1 q` is `Measure.dirac ⊥`. -/
@[simp, grind =] theorem fixedCommunityLaw_one (n : ℕ) (q : unitInterval) :
    fixedCommunityLaw n 1 q = Measure.dirac ⊥ := fixedCommunityLaw_eq_dirac_bot_of_le_one le_rfl q
/-- Continuity of `(x, q) ↦ (fixedCommunityLaw n x q).real S` on `ℕ × unitInterval`. -/
@[fun_prop] theorem continuous_fixedCommunityLaw_real_apply (n : ℕ)
    (S : Set (SimpleGraph (Fin n))) :
    Continuous (fun p : ℕ × unitInterval ↦ (fixedCommunityLaw n p.1 p.2).real S) := by
  classical
  refine continuous_prod_of_discrete_left.mpr fun x ↦ ?_
  have hrew : (fun q : unitInterval ↦ (fixedCommunityLaw n x q).real S) =
      fun q : unitInterval ↦ ((n.choose (min x n) : ℝ))⁻¹ *
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (min x n),
          ∑ H ∈ (Set.toFinite {H : SimpleGraph (Fin n) |
              fixedCommunityEdgeGraph V H ∈ S}).toFinset,
            (q : ℝ) ^ H.edgeSet.ncard * (1 - (q : ℝ)) ^ (n.choose 2 - H.edgeSet.ncard) := by
    funext q; rw [fixedCommunityLaw_real_apply]; congr 1
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    let E : Set (SimpleGraph (Fin n)) := {H | fixedCommunityEdgeGraph V H ∈ S}
    have hfin : E.Finite := Set.toFinite E
    rw [SimpleGraph.binomialRandomMeasure_eq_binomialRandom]; change (G(Fin n, q)).real E = _
    rw [(Set.Finite.coe_toFinset hfin).symm, ← sum_measureReal_singleton]
    exact Finset.sum_congr rfl fun H _ ↦ by simp [Fintype.card_fin]
  rw [hrew]
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ ?_)
  fun_prop
/-- Measurability of `(x, q) ↦ fixedCommunityLaw n x q` into `Measure (SimpleGraph (Fin n))`. -/
@[fun_prop] theorem measurable_fixedCommunityLaw (n : ℕ) :
    Measurable (fun p : ℕ × unitInterval ↦ fixedCommunityLaw n p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_
  have heq : (fun p : ℕ × unitInterval ↦ fixedCommunityLaw n p.1 p.2 S) =
      fun p ↦ ENNReal.ofReal ((fixedCommunityLaw n p.1 p.2).real S) := by
    funext p; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (continuous_fixedCommunityLaw_real_apply n S).measurable
/-- Vertex-permutation invariance of `fixedCommunityLaw n x q`. -/
@[simp] theorem fixedCommunityLaw_map_comap_perm (n x : ℕ) (q : unitInterval)
    (σ : Equiv.Perm (Fin n)) :
    (fixedCommunityLaw n x q).map (SimpleGraph.comap σ) = fixedCommunityLaw n x q := by
  ext S hS; rw [Measure.map_apply (SimpleGraph.measurable_comap σ) hS, fixedCommunityLaw_apply,
    fixedCommunityLaw_apply]
  congr 1
  refine Finset.sum_nbij (fun V ↦ V.map σ.symm.toEmbedding)
    (fun _ hV ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa using (Finset.mem_powersetCard.mp hV).2⟩)
    (fun _ _ _ _ hEq ↦ by ext u; simpa using Finset.ext_iff.mp hEq (σ.symm u))
    (fun W hW ↦ ⟨W.map σ.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simpa using (Finset.mem_powersetCard.mp hW).2⟩, by ext u; simp⟩)
    fun V _ ↦ ?_
  have hset : {H : SimpleGraph (Fin n) | fixedCommunityEdgeGraph V H ∈ SimpleGraph.comap σ ⁻¹' S} =
      SimpleGraph.comap σ ⁻¹' {H | fixedCommunityEdgeGraph (V.map σ.symm.toEmbedding) H ∈ S} := by
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_preimage, fixedCommunityEdgeGraph_comap_perm]
  rw [hset, ← Measure.map_apply (SimpleGraph.measurable_comap σ) (Set.toFinite _).measurableSet,
    SimpleGraph.map_comap_perm_binomialRandomMeasure]

end FixedCommunityLaw

/-! ### 3. Random community law and superposition graph law -/

section SuperpositionGraphLaw

/-- Law of a single random community on `Fin n` with parameter distribution `μ`. -/
noncomputable def randomCommunityLaw (n : ℕ) (μ : Measure (ℕ × unitInterval)) :
    Measure (SimpleGraph (Fin n)) := μ.bind (fun p ↦ fixedCommunityLaw n p.1 p.2)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.randomCommunityLaw`. -/
theorem randomCommunityLaw_def (n : ℕ) (μ : Measure (ℕ × unitInterval)) :
    randomCommunityLaw n μ = μ.bind (fun p ↦ fixedCommunityLaw n p.1 p.2) := by rfl
/-- When `μ` is a probability measure, `randomCommunityLaw n μ` is a probability measure. -/
instance isProbabilityMeasure_randomCommunityLaw (n : ℕ) (μ : Measure (ℕ × unitInterval))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (randomCommunityLaw n μ) := by
  refine ⟨?_⟩; rw [randomCommunityLaw_def,
    Measure.bind_apply MeasurableSet.univ (measurable_fixedCommunityLaw n).aemeasurable]; simp
/-- Real-valued event probability under `randomCommunityLaw n μ` as a Bochner integral over `μ`. -/
theorem randomCommunityLaw_real_apply (n : ℕ) (μ : Measure (ℕ × unitInterval))
    (S : Set (SimpleGraph (Fin n))) :
    (randomCommunityLaw n μ).real S = ∫ p, (fixedCommunityLaw n p.1 p.2).real S ∂μ := by
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hmeas : Measurable (fun p : ℕ × unitInterval ↦ fixedCommunityLaw n p.1 p.2 S) :=
    (Measure.measurable_coe hS).comp (measurable_fixedCommunityLaw n)
  rw [measureReal_def, randomCommunityLaw_def,
    Measure.bind_apply hS (measurable_fixedCommunityLaw n).aemeasurable,
    ← integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl
/-- Vertex-permutation invariance of `randomCommunityLaw n μ`. -/
@[simp] theorem randomCommunityLaw_map_comap_perm (n : ℕ) (μ : Measure (ℕ × unitInterval))
    (σ : Equiv.Perm (Fin n)) :
    (randomCommunityLaw n μ).map (SimpleGraph.comap σ) = randomCommunityLaw n μ := by
  rw [randomCommunityLaw_def, Measure.map_bind (measurable_fixedCommunityLaw n).aemeasurable
    (SimpleGraph.measurable_comap σ).aemeasurable]
  simp_rw [fixedCommunityLaw_map_comap_perm]
/-- Superposition (edge union) of `m` simple graphs on `Fin n`. -/
def superpositionGraph {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) : SimpleGraph (Fin n) := ⨆ i, G i
/-- Definitional unfolding of `Papers.arxiv_2311_09317.superpositionGraph`. -/
theorem superpositionGraph_def {n m : ℕ} (G : Fin m → SimpleGraph (Fin n)) :
    superpositionGraph G = ⨆ i, G i := by rfl
/-- Adjacency in `superpositionGraph G` is adjacency in at least one layer `G i`. -/
@[simp, grind =] theorem superpositionGraph_adj {n m : ℕ} (G : Fin m → SimpleGraph (Fin n))
    (u v : Fin n) : (superpositionGraph G).Adj u v ↔ ∃ i : Fin m, (G i).Adj u v := by
  simp [superpositionGraph]
/-- `superpositionGraph` is measurable on `Fin m → SimpleGraph (Fin n)`. -/
@[fun_prop] theorem measurable_superpositionGraph (n m : ℕ) :
    Measurable (superpositionGraph (n := n) (m := m)) := by
  refine SimpleGraph.measurable_iff_adj.mpr fun u v ↦ ?_
  change Measurable (fun G : Fin m → SimpleGraph (Fin n) ↦ (superpositionGraph G).Adj u v)
  simp_rw [superpositionGraph_adj]
  have hcoord (i : Fin m) : MeasurableSet {G : Fin m → SimpleGraph (Fin n) | (G i).Adj u v} := by
    have hm : Measurable (fun G : Fin m → SimpleGraph (Fin n) ↦ (G i).Adj u v) :=
      (SimpleGraph.measurable_iff_adj.mp measurable_id u v).comp (measurable_pi_apply i)
    simpa [Set.preimage] using hm (measurableSet_singleton True)
  exact measurable_to_countable' fun p ↦ by
    by_cases hp : p
    · rw [show (fun G : Fin m → SimpleGraph (Fin n) ↦ ∃ i : Fin m, (G i).Adj u v) ⁻¹' {p} =
          ⋃ i : Fin m, {G | (G i).Adj u v} from by ext; simp [hp]]
      exact MeasurableSet.iUnion hcoord
    · rw [show (fun G : Fin m → SimpleGraph (Fin n) ↦ ∃ i : Fin m, (G i).Adj u v) ⁻¹' {p} =
          (⋃ i : Fin m, {G | (G i).Adj u v})ᶜ from by ext; simp [hp]]
      exact (MeasurableSet.iUnion hcoord).compl
/-- Equivariance of `superpositionGraph` under vertex permutations `σ : Equiv.Perm (Fin n)`. -/
theorem superpositionGraph_comap_perm {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (G : Fin m → SimpleGraph (Fin n)) :
    (superpositionGraph G).comap σ = superpositionGraph (fun i ↦ (G i).comap σ) := by ext u v; simp
/-- Law of the superposition of `m` independent random communities on `Fin n`. -/
noncomputable def superpositionGraphLaw (n m : ℕ) (μ : Fin m → Measure (ℕ × unitInterval)) :
    Measure (SimpleGraph (Fin n)) :=
  (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).map superpositionGraph
/-- Definitional unfolding of `Papers.arxiv_2311_09317.superpositionGraphLaw`. -/
theorem superpositionGraphLaw_def (n m : ℕ) (μ : Fin m → Measure (ℕ × unitInterval)) :
    superpositionGraphLaw n m μ =
      (Measure.pi (fun i ↦ randomCommunityLaw n (μ i))).map superpositionGraph := by rfl
/-- Law of the i.i.d. superposition of `m` random communities on `Fin n`. -/
noncomputable def iidSuperpositionGraphLaw (n m : ℕ) (μ : Measure (ℕ × unitInterval)) :
    Measure (SimpleGraph (Fin n)) := superpositionGraphLaw n m (fun _ ↦ μ)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.iidSuperpositionGraphLaw`. -/
theorem iidSuperpositionGraphLaw_def (n m : ℕ) (μ : Measure (ℕ × unitInterval)) :
    iidSuperpositionGraphLaw n m μ = superpositionGraphLaw n m (fun _ ↦ μ) := by rfl
/-- When each `μ i` is a probability measure, `superpositionGraphLaw n m μ` is a probability
measure. -/
instance isProbabilityMeasure_superpositionGraphLaw (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (superpositionGraphLaw n m μ) := by
  rw [superpositionGraphLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_superpositionGraph n m).aemeasurable).mpr inferInstance
/-- When `μ` is a probability measure, `iidSuperpositionGraphLaw n m μ` is a probability measure. -/
instance isProbabilityMeasure_iidSuperpositionGraphLaw (n m : ℕ)
    (μ : Measure (ℕ × unitInterval)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidSuperpositionGraphLaw n m μ) := by
  rw [iidSuperpositionGraphLaw_def]; infer_instance
/-- Vertex-permutation invariance of `superpositionGraphLaw n m μ`. -/
@[simp] theorem superpositionGraphLaw_map_comap_perm (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (σ : Equiv.Perm (Fin n)) :
    (superpositionGraphLaw n m μ).map (SimpleGraph.comap σ) = superpositionGraphLaw n m μ := by
  rw [superpositionGraphLaw_def,
    Measure.map_map (SimpleGraph.measurable_comap σ) (measurable_superpositionGraph n m)]
  have hcomp : SimpleGraph.comap σ ∘ superpositionGraph (n := n) (m := m) =
      superpositionGraph ∘ fun (G : Fin m → SimpleGraph (Fin n)) i ↦ (G i).comap σ :=
    funext fun G ↦ superpositionGraph_comap_perm σ G
  have hmeas : Measurable (fun (G : Fin m → SimpleGraph (Fin n)) i ↦ (G i).comap σ) :=
    measurable_pi_iff.mpr fun i ↦ (SimpleGraph.measurable_comap σ).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map (measurable_superpositionGraph n m) hmeas]
  exact congrArg (Measure.map superpositionGraph)
    (measurePreserving_pi _ _ fun i ↦
      ⟨SimpleGraph.measurable_comap σ, randomCommunityLaw_map_comap_perm n (μ i) σ⟩).map_eq
/-- Independence factorization for edge-absence events under `superpositionGraphLaw`. -/
theorem superpositionGraphLaw_real_edgeSet_disjoint (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (F : Set (Sym2 (Fin n))) :
    (superpositionGraphLaw n m μ).real {G | Disjoint G.edgeSet F} =
      ∏ i : Fin m, (randomCommunityLaw n (μ i)).real {G | Disjoint G.edgeSet F} := by
  have hpre : superpositionGraph (n := n) (m := m) ⁻¹' {G | Disjoint G.edgeSet F} =
      Set.univ.pi (fun _ : Fin m ↦ {G : SimpleGraph (Fin n) | Disjoint G.edgeSet F}) := by
    ext G; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.disjoint_left]
    refine ⟨fun h i e heG heF ↦ h ?_ heF, fun h e heG heF ↦ ?_⟩
    · induction e using Sym2.ind with | _ u v => simpa [mem_edgeSet] using ⟨i, heG⟩
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨i, hi⟩ := (superpositionGraph_adj G u v).mp heG; exact h i hi heF
  rw [measureReal_def, superpositionGraphLaw_def,
    Measure.map_apply (measurable_superpositionGraph n m) (Set.toFinite _).measurableSet,
    hpre, Measure.pi_pi, ENNReal.toReal_prod]; rfl
/-- Coordinate-block independence under `Measure.pi`: for disjoint index sets `I, J ⊆ Fin m`,
measurable events depending only on coordinates in `I` and `J` factor as a product. -/
theorem measure_pi_real_inter_of_disjoint_coords {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ν i)]
    {I J : Finset (Fin m)} (hIJ : Disjoint I J)
    {A : Set (∀ i : I, α i)} {B : Set (∀ j : J, α j)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.pi ν).real ((fun x (i : I) ↦ x i) ⁻¹' A ∩ (fun x (j : J) ↦ x j) ⁻¹' B) =
      (Measure.pi ν).real ((fun x (i : I) ↦ x i) ⁻¹' A) *
        (Measure.pi ν).real ((fun x (j : J) ↦ x j) ⁻¹' B) := by
  have hind : iIndepFun (fun (i : Fin m) (x : ∀ k, α k) ↦ x i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hfg : IndepFun (fun (x : ∀ k, α k) (i : I) ↦ x i)
      (fun (x : ∀ k, α k) (j : J) ↦ x j) (Measure.pi ν) :=
    hind.indepFun_finset I J hIJ (fun i ↦ measurable_pi_apply i)
  have hmul := hfg.measure_inter_preimage_eq_mul A B hA hB
  rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

end SuperpositionGraphLaw

/-! ### 4. Connectivity, cut, isolated-vertex, and component events -/

section ConnectivityAndComponents

/-- The initial subset `{0, 1, ..., k - 1} ⊆ Fin n`. -/
def initFinset (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < k)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.initFinset`. -/
theorem initFinset_def (n k : ℕ) :
    initFinset n k = Finset.univ.filter (fun v : Fin n ↦ v.val < k) := by rfl
/-- Membership in `initFinset n k` is equivalent to `v.val < k`. -/
@[simp, grind =] theorem mem_initFinset_iff {n k : ℕ} {v : Fin n} :
    v ∈ initFinset n k ↔ v.val < k := by simp [initFinset_def]
/-- Cardinality of `initFinset n k` is `min k n`. -/
@[simp, grind =] theorem card_initFinset (n k : ℕ) : (initFinset n k).card = min k n := by
  have heq : initFinset n k = (Finset.range (min k n)).attach.image
      (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.min_le_right k n)⟩) := by
    ext v; simp only [mem_initFinset_iff, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hv ↦ ⟨v.val, lt_min hv v.isLt, rfl⟩,
      fun ⟨a, ha, hav⟩ ↦ hav ▸ lt_of_lt_of_le ha (Nat.min_le_left k n)⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)]; simp

private lemma exists_perm_map_eq_initFinset {n : ℕ} (U : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), U.map σ.toEmbedding = initFinset n U.card := by
  classical
  let W : Finset (Fin n) := initFinset n U.card
  have hcard : U.card = W.card := by
    simp only [W, card_initFinset]
    exact (min_eq_left ((Finset.card_le_univ U).trans_eq (Fintype.card_fin n))).symm
  have hcompl : Uᶜ.card = Wᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hcard]
  let e1 : ↥U ≃ ↥W := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard])
  let e2 : ↥(Uᶜ) ≃ ↥(Wᶜ) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcompl])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ U then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦
        if hy : y ∈ W then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ U
        · simp only [hx, ↓reduceDIte, (e1 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ W :=
            Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp only [hx, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ W
        · simp only [hy, ↓reduceDIte, (e1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnot : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ U :=
            Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp only [hy, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨σ, ?_⟩; ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by
      simp only [σ, Equiv.coe_fn_mk, hx, ↓reduceDIte]; exact (e1 ⟨x, hx⟩).2,
    fun hy ↦ ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, by
      simp only [σ, Equiv.coe_fn_mk, (e1.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta,
        Equiv.apply_symm_apply]⟩⟩
private lemma measureReal_comap_perm_eq {n : ℕ} {μ : Measure (SimpleGraph (Fin n))}
    {P : Finset (Fin n) → SimpleGraph (Fin n) → Prop} (U : Finset (Fin n))
    (hinv : ∀ σ : Equiv.Perm (Fin n), μ.map (SimpleGraph.comap σ) = μ)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (G : SimpleGraph (Fin n)),
      P U (G.comap σ) ↔ P (U.map σ.toEmbedding) G) :
    μ.real {G | P U G} = μ.real {G | P (initFinset n U.card) G} := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq_initFinset U
  have hpre : SimpleGraph.comap σ ⁻¹' {G | P U G} = {G | P (initFinset n U.card) G} := by
    ext G; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hperm, hσ]
  rw [← hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (SimpleGraph.measurable_comap σ) (Set.toFinite _).measurableSet, hinv σ]
/-- Event that `G` has no edges crossing the cut between `U` and `Uᶜ`. -/
def hasNoCutEdges {n : ℕ} (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ v, v ∉ U → ¬ G.Adj u v
/-- Definitional unfolding of `Papers.arxiv_2311_09317.hasNoCutEdges`. -/
theorem hasNoCutEdges_def {n : ℕ} (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    hasNoCutEdges U G ↔ ∀ u ∈ U, ∀ v, v ∉ U → ¬ G.Adj u v := Iff.rfl
/-- `hasNoCutEdges U G` iff `G.edgeSet` is disjoint from cut edges between `U` and `Uᶜ`. -/
theorem hasNoCutEdges_iff_disjoint_cutEdges {n : ℕ} (U : Finset (Fin n))
    (G : SimpleGraph (Fin n)) :
    hasNoCutEdges U G ↔
      Disjoint G.edgeSet {e : Sym2 (Fin n) | ∃ u ∈ U, ∃ v, v ∉ U ∧ e = s(u, v)} := by
  rw [hasNoCutEdges_def, Set.disjoint_left]; constructor
  · rintro h e heG ⟨u, hu, v, hv, rfl⟩; exact h u hu v hv heG
  · intro h u hu v hv hadj; exact h hadj ⟨u, hu, v, hv, rfl⟩
/-- Permutation equivariance of `hasNoCutEdges`. -/
theorem hasNoCutEdges_comap_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (G : SimpleGraph (Fin n)) :
    hasNoCutEdges U (G.comap σ) ↔ hasNoCutEdges (U.map σ.toEmbedding) G := by
  simp only [hasNoCutEdges_def, comap_adj, Finset.mem_map, Equiv.coe_toEmbedding]; constructor
  · rintro h _ ⟨u, hu, rfl⟩ v hv hadj
    exact h u hu (σ.symm v) (fun hmem ↦ hv ⟨σ.symm v, hmem, by simp⟩) (by simpa using hadj)
  · intro h u hu v hv hadj
    exact h (σ u) ⟨u, hu, rfl⟩ (σ v) (fun ⟨_, hw, hwe⟩ ↦ hv (σ.injective hwe ▸ hw)) hadj
/-- Independence factorization for `hasNoCutEdges U` under `superpositionGraphLaw`. -/
theorem superpositionGraphLaw_real_hasNoCutEdges (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (U : Finset (Fin n)) :
    (superpositionGraphLaw n m μ).real {G | hasNoCutEdges U G} =
      ∏ i : Fin m, (randomCommunityLaw n (μ i)).real {G | hasNoCutEdges U G} := by
  simp_rw [hasNoCutEdges_iff_disjoint_cutEdges]
  exact superpositionGraphLaw_real_edgeSet_disjoint n m μ _
/-- `(randomCommunityLaw n μ).real {G | hasNoCutEdges U G}` depends on `U` only via `U.card`. -/
theorem randomCommunityLaw_real_hasNoCutEdges_eq_initFinset (n : ℕ)
    (μ : Measure (ℕ × unitInterval)) (U : Finset (Fin n)) :
    (randomCommunityLaw n μ).real {G | hasNoCutEdges U G} =
      (randomCommunityLaw n μ).real {G | hasNoCutEdges (initFinset n U.card) G} :=
  measureReal_comap_perm_eq U (randomCommunityLaw_map_comap_perm n μ) hasNoCutEdges_comap_perm
/-- `(superpositionGraphLaw n m μ).real {G | hasNoCutEdges U G}` depends on `U` only via
`U.card`. -/
theorem superpositionGraphLaw_real_hasNoCutEdges_eq_initFinset (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (U : Finset (Fin n)) :
    (superpositionGraphLaw n m μ).real {G | hasNoCutEdges U G} =
      (superpositionGraphLaw n m μ).real {G | hasNoCutEdges (initFinset n U.card) G} :=
  measureReal_comap_perm_eq U (superpositionGraphLaw_map_comap_perm n m μ) hasNoCutEdges_comap_perm
/-- Event that every vertex in `S` is isolated in `G`. -/
def allIsolated {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v ∈ S, ∀ w, ¬ G.Adj v w
/-- Definitional unfolding of `Papers.arxiv_2311_09317.allIsolated`. -/
theorem allIsolated_def {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    allIsolated S G ↔ ∀ v ∈ S, ∀ w, ¬ G.Adj v w := Iff.rfl
/-- `allIsolated S G` iff `G.edgeSet` is disjoint from edges incident to `S`. -/
theorem allIsolated_iff_disjoint_incidentEdges {n : ℕ} (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) :
    allIsolated S G ↔ Disjoint G.edgeSet {e : Sym2 (Fin n) | ∃ v ∈ S, ∃ w, e = s(v, w)} := by
  rw [allIsolated_def, Set.disjoint_left]; constructor
  · rintro h e heG ⟨v, hv, w, rfl⟩; exact h v hv w heG
  · intro h v hv w hadj; exact h hadj ⟨v, hv, w, rfl⟩
/-- Permutation equivariance of `allIsolated`. -/
theorem allIsolated_comap_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) :
    allIsolated S (G.comap σ) ↔ allIsolated (S.map σ.toEmbedding) G := by
  simp only [allIsolated_def, comap_adj, Finset.mem_map, Equiv.coe_toEmbedding]; constructor
  · rintro h _ ⟨v, hv, rfl⟩ w hadj; exact h v hv (σ.symm w) (by simpa using hadj)
  · intro h v hv w hadj; exact h (σ v) ⟨v, hv, rfl⟩ (σ w) hadj
/-- Independence factorization for `allIsolated S` under `superpositionGraphLaw`. -/
theorem superpositionGraphLaw_real_allIsolated (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset (Fin n)) :
    (superpositionGraphLaw n m μ).real {G | allIsolated S G} =
      ∏ i : Fin m, (randomCommunityLaw n (μ i)).real {G | allIsolated S G} := by
  simp_rw [allIsolated_iff_disjoint_incidentEdges]
  exact superpositionGraphLaw_real_edgeSet_disjoint n m μ _
/-- `(superpositionGraphLaw n m μ).real {G | allIsolated S G}` depends on `S` only via `S.card`. -/
theorem superpositionGraphLaw_real_allIsolated_eq_initFinset (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset (Fin n)) :
    (superpositionGraphLaw n m μ).real {G | allIsolated S G} =
      (superpositionGraphLaw n m μ).real {G | allIsolated (initFinset n S.card) G} :=
  measureReal_comap_perm_eq S (superpositionGraphLaw_map_comap_perm n m μ) allIsolated_comap_perm
/-- Number of isolated vertices (vertices of degree `0`) in a simple graph `G` on `Fin n`. -/
noncomputable def isolatedVertexCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  let _ := Classical.decPred (fun v : Fin n ↦ ∀ w, ¬ G.Adj v w)
  (Finset.univ.filter (fun v : Fin n ↦ ∀ w, ¬ G.Adj v w)).card
/-- Definitional unfolding of `Papers.arxiv_2311_09317.isolatedVertexCount`. -/
theorem isolatedVertexCount_def {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidablePred (fun v : Fin n ↦ ∀ w, ¬ G.Adj v w)] :
    isolatedVertexCount G = (Finset.univ.filter (fun v : Fin n ↦ ∀ w, ¬ G.Adj v w)).card := by
  unfold isolatedVertexCount; exact congrArg Finset.card (by ext v; simp)
/-- `isolatedVertexCount G = 0` iff every vertex of `G` has at least one neighbor. -/
theorem isolatedVertexCount_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    isolatedVertexCount G = 0 ↔ ∀ v : Fin n, ∃ w : Fin n, G.Adj v w := by
  classical
  rw [isolatedVertexCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_const, not_forall, not_not]
/-- `isolatedVertexCount` is measurable on `SimpleGraph (Fin n)`. -/
@[fun_prop] theorem measurable_isolatedVertexCount (n : ℕ) :
    Measurable (isolatedVertexCount (n := n)) := measurable_of_countable _
/-- Falling-factorial moment identity for `isolatedVertexCount` under `superpositionGraphLaw`. -/
theorem factorialMoment_isolatedVertexCount (n m r : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    factorialMoment (fun G ↦ (isolatedVertexCount G : ℝ)) r (superpositionGraphLaw n m μ) =
      (n.descFactorial r : ℝ) *
        (superpositionGraphLaw n m μ).real {G | allIsolated (initFinset n r) G} := by
  classical
  let A : Fin n → Set (SimpleGraph (Fin n)) := fun v ↦ {G | ∀ w, ¬ G.Adj v w}
  have hsum : (fun G : SimpleGraph (Fin n) ↦ (isolatedVertexCount G : ℝ)) =
      fun G ↦ ((∑ v ∈ (Finset.univ : Finset (Fin n)),
        (A v).indicator (1 : SimpleGraph (Fin n) → ℕ) G : ℕ) : ℝ) := by
    funext G; congr 1; rw [isolatedVertexCount_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : ∀ w, ¬ G.Adj v w <;> simp [A, h]
  rw [hsum, factorialMoment_sum_indicator_eq_powersetCard Finset.univ
    (fun v _ ↦ (Set.toFinite _).measurableSet) r]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      (superpositionGraphLaw n m μ).real (⋂ v ∈ t, A v) =
        (superpositionGraphLaw n m μ).real {G | allIsolated (initFinset n r) G} := fun t ht ↦ by
    rw [show (⋂ v ∈ t, A v) = {G | allIsolated t G} from by ext; simp [A, allIsolated_def],
      superpositionGraphLaw_real_allIsolated_eq_initFinset, (Finset.mem_powersetCard.mp ht).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
/-- Event that a vertex subset `U ⊆ Fin n` forms a connected component of `G`. -/
def isConnectedComponentOf {n : ℕ} (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  U.Nonempty ∧ (G.induce (U : Set (Fin n))).Connected ∧ hasNoCutEdges U G
/-- Definitional unfolding of `Papers.arxiv_2311_09317.isConnectedComponentOf`. -/
theorem isConnectedComponentOf_def {n : ℕ} (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    isConnectedComponentOf U G ↔
      U.Nonempty ∧ (G.induce (U : Set (Fin n))).Connected ∧ hasNoCutEdges U G := Iff.rfl
/-- Permutation equivariance of `isConnectedComponentOf`. -/
theorem isConnectedComponentOf_comap_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (U : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    isConnectedComponentOf U (G.comap σ) ↔ isConnectedComponentOf (U.map σ.toEmbedding) G := by
  rw [isConnectedComponentOf_def, isConnectedComponentOf_def, hasNoCutEdges_comap_perm]
  have hne : U.Nonempty ↔ (U.map σ.toEmbedding).Nonempty := by simp
  have hiso : (G.comap σ).induce (U : Set (Fin n)) ≃g
      G.induce ((U.map σ.toEmbedding : Finset (Fin n)) : Set (Fin n)) :=
    { toFun := fun x ↦ ⟨σ x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦ ⟨σ.symm y.1, by
        obtain ⟨u, hu, huy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        exact (by simpa using congrArg σ.symm huy.symm : σ.symm y.1 = u) ▸ hu⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp)
      map_rel_iff' := by intro a b; simp }
  rw [hne, hiso.connected_iff]
/-- `(superpositionGraphLaw n m μ).real {G | isConnectedComponentOf U G}` depends on `U` only via
`U.card`. -/
theorem superpositionGraphLaw_real_isConnectedComponentOf_eq_initFinset (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)]
    (U : Finset (Fin n)) :
    (superpositionGraphLaw n m μ).real {G | isConnectedComponentOf U G} =
      (superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n U.card) G} :=
  measureReal_comap_perm_eq U (superpositionGraphLaw_map_comap_perm n m μ)
    isConnectedComponentOf_comap_perm
/-- Event that `G` has a connected component whose vertex cardinality lies in `[a, b]`. -/
def hasComponentOfCardRange {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ U : Finset (Fin n), a ≤ U.card ∧ U.card ≤ b ∧ isConnectedComponentOf U G
/-- Definitional unfolding of `Papers.arxiv_2311_09317.hasComponentOfCardRange`. -/
theorem hasComponentOfCardRange_def {n : ℕ} (a b : ℕ) (G : SimpleGraph (Fin n)) :
    hasComponentOfCardRange a b G ↔
      ∃ U : Finset (Fin n), a ≤ U.card ∧ U.card ≤ b ∧ isConnectedComponentOf U G := Iff.rfl
private lemma isConnectedComponentOf_supp_toFinset {n : ℕ} (G : SimpleGraph (Fin n))
    (C : G.ConnectedComponent) : isConnectedComponentOf (Set.toFinite C.supp).toFinset G := by
  refine ⟨⟨C.nonempty_supp.choose, (Set.Finite.mem_toFinset _).mpr C.nonempty_supp.choose_spec⟩,
    ?_, fun u hu v hv hadj ↦ hv ((Set.Finite.mem_toFinset _).mpr
      (C.mem_supp_of_adj_mem_supp ((Set.Finite.mem_toFinset _).mp hu) hadj))⟩
  rw [Set.Finite.coe_toFinset]; exact C.connected_toSimpleGraph
private lemma walk_mem_of_hasNoCutEdges {n : ℕ} {U : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    (hcut : hasNoCutEdges U G) {u v : Fin n} (p : G.Walk u v) (hu : u ∈ U) : v ∈ U := by
  induction p with
  | nil => exact hu
  | @cons a b _ hab _ ih => exact ih (by_contra fun hnb ↦ hcut a hu b hnb hab)
/-- For `1 ≤ n`, `G` is disconnected iff it has a connected component of size in `[1, n / 2]`. -/
theorem not_connected_iff_hasComponentOfCardRange {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) : ¬ G.Connected ↔ hasComponentOfCardRange 1 (n / 2) G := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hnc
    have hnotpre : ¬ G.Preconnected := fun hpre ↦ hnc ⟨hpre⟩
    unfold SimpleGraph.Preconnected at hnotpre; push Not at hnotpre
    obtain ⟨u, v, huv⟩ := hnotpre
    let Cu := G.connectedComponentMk u; let Cv := G.connectedComponentMk v
    have hne : Cu ≠ Cv := fun h ↦ huv (ConnectedComponent.exact h)
    let U := (Set.toFinite Cu.supp).toFinset; let V := (Set.toFinite Cv.supp).toFinset
    have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun _ hwU hwV ↦ hne
      (ConnectedComponent.eq_of_common_vertex ((Set.Finite.mem_toFinset _).mp hwU)
        ((Set.Finite.mem_toFinset _).mp hwV))
    have hsum : U.card + V.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hUpos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨u, (Set.Finite.mem_toFinset _).mpr rfl⟩
    have hVpos : 1 ≤ V.card := Finset.one_le_card.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr rfl⟩
    by_cases hUle : U.card ≤ n / 2
    · exact ⟨U, hUpos, hUle, isConnectedComponentOf_supp_toFinset G Cu⟩
    · exact ⟨V, hVpos, by omega, isConnectedComponentOf_supp_toFinset G Cv⟩
  · rintro ⟨U, _, hUle, hUne, _, hcut⟩ hconn
    obtain ⟨u, hu⟩ := hUne
    have hcompl_ne : Uᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨v, hv⟩ := hcompl_ne; obtain ⟨p⟩ := hconn.preconnected u v
    exact (Finset.mem_compl.mp hv) (walk_mem_of_hasNoCutEdges hcut p hu)
/-- For `2 ≤ n`, having a component of size in `[1, n / 2]` splits into having an isolated vertex
or having a component of size in `[2, n / 2]`. -/
theorem hasComponentOfCardRange_one_iff {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    hasComponentOfCardRange 1 (n / 2) G ↔
      1 ≤ isolatedVertexCount G ∨ hasComponentOfCardRange 2 (n / 2) G := by
  classical
  constructor
  · rintro ⟨U, _, hUle, hUne, hUconn, hUcut⟩
    by_cases hcard1 : U.card = 1
    · left; obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1; rw [isolatedVertexCount_def]
      refine Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun w hadj ↦ ?_⟩⟩
      by_cases hwv : w = v
      · exact hadj.ne hwv.symm
      · exact hUcut v (Finset.mem_singleton_self v) w (by simp [hwv]) hadj
    · exact Or.inr ⟨U, by omega, hUle, hUne, hUconn, hUcut⟩
  · rintro (hiso | ⟨U, _, hUle, hcomp⟩)
    · rw [isolatedVertexCount_def] at hiso
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hiso)
      have hv_iso : ∀ w, ¬ G.Adj v w := (Finset.mem_filter.mp hv).2
      have hcard_sing : ({v} : Finset (Fin n)).card = 1 := Finset.card_singleton v
      refine ⟨{v}, by omega, by omega, Finset.singleton_nonempty v, ?_, fun u hu w _ ↦
          (Finset.mem_singleton.mp hu) ▸ hv_iso w⟩
      have _ : Nonempty (({v} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨v, by simp⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have hab : a = b := Subtype.ext <| (Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)).trans
        (Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)).symm
      subst hab; exact SimpleGraph.Reachable.refl _
    · exact ⟨U, by omega, hUle, hcomp⟩
/-- Connectivity sandwich: for `2 ≤ n`, the probability of connectedness differs from the
probability of having no isolated vertices by at most the probability of having a component of size
in `[2, n / 2]`. -/
theorem abs_connected_sub_isolatedVertexCount_eq_zero_le {n m : ℕ} (hn : 2 ≤ n)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    |(superpositionGraphLaw n m μ).real {G | G.Connected} -
        (superpositionGraphLaw n m μ).real {G | isolatedVertexCount G = 0}| ≤
      (superpositionGraphLaw n m μ).real {G | hasComponentOfCardRange 2 (n / 2) G} := by
  set P : Measure (SimpleGraph (Fin n)) := superpositionGraphLaw n m μ
  have h1 : P.real {G | G.Connected} + P.real {G | ¬ G.Connected} = 1 := by
    have h := measureReal_add_measureReal_compl (μ := P)
      (Set.toFinite {G : SimpleGraph (Fin n) | G.Connected}).measurableSet
    simpa [show ({G : SimpleGraph (Fin n) | G.Connected})ᶜ = {G | ¬ G.Connected} from rfl,
      probReal_univ] using h
  have h2 : P.real {G | isolatedVertexCount G = 0} +
      P.real {G | 1 ≤ isolatedVertexCount G} = 1 := by
    have hcompl : ({G : SimpleGraph (Fin n) | isolatedVertexCount G = 0})ᶜ =
        {G | 1 ≤ isolatedVertexCount G} := by
      ext G; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
    have h := measureReal_add_measureReal_compl (μ := P)
      (Set.toFinite {G | isolatedVertexCount G = 0}).measurableSet
    simpa [hcompl, probReal_univ] using h
  have hset : {G : SimpleGraph (Fin n) | ¬ G.Connected} =
      {G | 1 ≤ isolatedVertexCount G} ∪ {G | hasComponentOfCardRange 2 (n / 2) G} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_union,
      not_connected_iff_hasComponentOfCardRange (by omega : 1 ≤ n),
      hasComponentOfCardRange_one_iff hn]
  have hge : P.real {G | 1 ≤ isolatedVertexCount G} ≤ P.real {G | ¬ G.Connected} :=
    hset ▸ measureReal_mono Set.subset_union_left
  have hle : P.real {G | ¬ G.Connected} ≤
      P.real {G | 1 ≤ isolatedVertexCount G} +
        P.real {G | hasComponentOfCardRange 2 (n / 2) G} := hset ▸ measureReal_union_le _ _
  have hdiff : P.real {G | G.Connected} - P.real {G | isolatedVertexCount G = 0} =
      P.real {G | 1 ≤ isolatedVertexCount G} - P.real {G | ¬ G.Connected} := by linarith
  rw [hdiff, abs_le]; constructor <;> linarith
/-- Union bound for intermediate connected components of size `2 ≤ k ≤ n / 2`. -/
theorem superpositionGraphLaw_real_hasComponentOfCardRange_le (n m : ℕ)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    (superpositionGraphLaw n m μ).real {G | hasComponentOfCardRange 2 (n / 2) G} ≤
      ∑ k ∈ Finset.Icc 2 (n / 2), (n.choose k : ℝ) *
        (superpositionGraphLaw n m μ).real {G | isConnectedComponentOf (initFinset n k) G} := by
  set P : Measure (SimpleGraph (Fin n)) := superpositionGraphLaw n m μ
  have hsub : {G : SimpleGraph (Fin n) | hasComponentOfCardRange 2 (n / 2) G} ⊆
      ⋃ k ∈ Finset.Icc 2 (n / 2), ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        {G | isConnectedComponentOf U G} := by
    rintro G ⟨U, hU2, hUle, hcomp⟩
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hU2, hUle⟩)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, rfl⟩) hcomp)
  calc P.real {G | hasComponentOfCardRange 2 (n / 2) G}
      ≤ P.real (⋃ k ∈ Finset.Icc 2 (n / 2), ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          {G | isConnectedComponentOf U G}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ k ∈ Finset.Icc 2 (n / 2), P.real (⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          {G | isConnectedComponentOf U G}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 2 (n / 2), ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          P.real {G | isConnectedComponentOf U G} :=
        Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ = ∑ k ∈ Finset.Icc 2 (n / 2),
          (n.choose k : ℝ) * P.real {G | isConnectedComponentOf (initFinset n k) G} := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            P.real {G | isConnectedComponentOf U G} =
              P.real {G | isConnectedComponentOf (initFinset n k) G} := fun U hU ↦ by
          rw [superpositionGraphLaw_real_isConnectedComponentOf_eq_initFinset,
            (Finset.mem_powersetCard.mp hU).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ConnectivityAndComponents

/-! ### 5. Paper parameters -/

section Parameters

/-- Effective edge-density parameter `α = E[Q 1_{X ≥ 2}]`. -/
noncomputable def communityAlpha (μ : Measure (ℕ × unitInterval)) : ℝ :=
  ∫ p, (if 2 ≤ p.1 then (p.2 : ℝ) else 0) ∂μ
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityAlpha`. -/
theorem communityAlpha_def (μ : Measure (ℕ × unitInterval)) :
    communityAlpha μ = ∫ p, (if 2 ≤ p.1 then (p.2 : ℝ) else 0) ∂μ := by rfl
/-- Threshold parameter `ϰ = E[X h(X, Q)]`. -/
noncomputable def communityKappa (μ : Measure (ℕ × unitInterval)) : ℝ :=
  ∫ p, (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityKappa`. -/
theorem communityKappa_def (μ : Measure (ℕ × unitInterval)) :
    communityKappa μ = ∫ p, (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) ∂μ := by rfl
/-- Truncated threshold parameter `ϰ̃_n = E[min(X, n) h(min(X, n), Q)]`. -/
noncomputable def communityTruncKappa (n : ℕ) (μ : Measure (ℕ × unitInterval)) : ℝ :=
  ∫ p, (min p.1 n : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityTruncKappa`. -/
theorem communityTruncKappa_def (n : ℕ) (μ : Measure (ℕ × unitInterval)) :
    communityTruncKappa n μ =
      ∫ p, (min p.1 n : ℝ) * communityDegreeProb (min p.1 n) (p.2 : ℝ) ∂μ := by rfl
/-- Logarithmic moment `E[X h(X, Q) ln(X + 1)]`. -/
noncomputable def communityLogMoment (μ : Measure (ℕ × unitInterval)) : ℝ :=
  ∫ p, (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) * Real.log ((p.1 : ℝ) + 1) ∂μ
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityLogMoment`. -/
theorem communityLogMoment_def (μ : Measure (ℕ × unitInterval)) :
    communityLogMoment μ =
      ∫ p, (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) * Real.log ((p.1 : ℝ) + 1) ∂μ := by rfl
/-- Mixture (average) measure `P_{n,m} = m⁻¹ ∑_{i=1}^m μ_i` of `m` parameter distributions. -/
noncomputable def communityAvgMeasure {m : ℕ} (μ : Fin m → Measure (ℕ × unitInterval)) :
    Measure (ℕ × unitInterval) := ((m : ℝ≥0∞)⁻¹) • ∑ i : Fin m, μ i
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityAvgMeasure`. -/
theorem communityAvgMeasure_def {m : ℕ} (μ : Fin m → Measure (ℕ × unitInterval)) :
    communityAvgMeasure μ = ((m : ℝ≥0∞)⁻¹) • ∑ i : Fin m, μ i := by rfl
/-- Centered scaling parameter `λ_{m,n} = ln n - ϰ (m / n)`. -/
noncomputable def communityLambda (n m : ℕ) (μ : Measure (ℕ × unitInterval)) : ℝ :=
  Real.log n - communityKappa μ * ((m : ℝ) / n)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityLambda`. -/
theorem communityLambda_def (n m : ℕ) (μ : Measure (ℕ × unitInterval)) :
    communityLambda n m μ = Real.log n - communityKappa μ * ((m : ℝ) / n) := by rfl
/-- Truncated centered scaling parameter `λ̃_{m,n} = ln n - ϰ̃_n (m / n)`. -/
noncomputable def communityTruncLambda (n m : ℕ) (μ : Measure (ℕ × unitInterval)) : ℝ :=
  Real.log n - communityTruncKappa n μ * ((m : ℝ) / n)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityTruncLambda`. -/
theorem communityTruncLambda_def (n m : ℕ) (μ : Measure (ℕ × unitInterval)) :
    communityTruncLambda n m μ = Real.log n - communityTruncKappa n μ * ((m : ℝ) / n) := by rfl
/-- Non-i.i.d. centered scaling parameter `λ^*_{n,m} = ln n - (m / n) κ_n`. -/
noncomputable def communityLambdaStar (n m : ℕ) (μ : Fin m → Measure (ℕ × unitInterval)) : ℝ :=
  Real.log n - ((m : ℝ) / n) * communityKappa (communityAvgMeasure μ)
/-- Definitional unfolding of `Papers.arxiv_2311_09317.communityLambdaStar`. -/
theorem communityLambdaStar_def (n m : ℕ) (μ : Fin m → Measure (ℕ × unitInterval)) :
    communityLambdaStar n m μ =
      Real.log n - ((m : ℝ) / n) * communityKappa (communityAvgMeasure μ) := by rfl
/-- For `m ≠ 0` and probability measures `μ i`, `communityAvgMeasure μ` is a probability measure. -/
theorem isProbabilityMeasure_communityAvgMeasure {m : ℕ} (hm : m ≠ 0)
    (μ : Fin m → Measure (ℕ × unitInterval)) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (communityAvgMeasure μ) := by
  refine ⟨?_⟩
  rw [communityAvgMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    show (∑ i : Fin m, μ i) Set.univ = ∑ i : Fin m, μ i Set.univ by simp]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m)
/-- Expectation under `communityAvgMeasure μ` equals the average of individual expectations. -/
theorem integral_communityAvgMeasure {m : ℕ} (μ : Fin m → Measure (ℕ × unitInterval))
    {f : ℕ × unitInterval → ℝ} (hf : ∀ i, Integrable f (μ i)) :
    ∫ p, f p ∂(communityAvgMeasure μ) = (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ p, f p ∂(μ i) := by
  rw [communityAvgMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, integral_finsetSum_measure (fun i _ ↦ hf i)]
/-- Under integrability of `(x, q) ↦ x h(x, q)` on a finite measure `μ`,
`communityAlpha μ ≤ communityKappa μ`. -/
theorem communityAlpha_le_communityKappa {μ : Measure (ℕ × unitInterval)} [IsFiniteMeasure μ]
    (hint : Integrable
      (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) μ) :
    communityAlpha μ ≤ communityKappa μ := by
  rw [communityAlpha_def, communityKappa_def]
  have hint_alpha : Integrable (fun p : ℕ × unitInterval ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0) μ := by
    have hcont : Continuous (fun p : ℕ × unitInterval ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0) :=
      continuous_prod_of_discrete_left.mpr fun x ↦ by
        by_cases hx : 2 ≤ x
        · simp only [hx, ↓reduceIte]; exact continuous_subtype_val
        · simp only [hx, ↓reduceIte]; exact continuous_const
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hx : 2 ≤ p.1
    · simp only [hx, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg p.2.2.1]; exact p.2.2.2
    · simp [hx]
  refine integral_mono hint_alpha hint fun p ↦ ?_
  by_cases hx : 2 ≤ p.1
  · simp only [hx, ↓reduceIte]
    have hq := le_communityDegreeProb hx p.2.2.1 p.2.2.2
    have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1)
    calc (p.2 : ℝ) = 1 * (p.2 : ℝ) := (one_mul _).symm
      _ ≤ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ) := mul_le_mul h1 hq p.2.2.1 (by positivity)
  · simp only [hx, ↓reduceIte]
    exact mul_nonneg (Nat.cast_nonneg _) (communityDegreeProb_nonneg p.1 p.2.2.1 p.2.2.2)
/-- Strict positivity `0 < communityAlpha μ` implies `0 < communityKappa μ`. -/
theorem communityKappa_pos_of_communityAlpha_pos {μ : Measure (ℕ × unitInterval)}
    [IsFiniteMeasure μ] (hint : Integrable
      (fun p : ℕ × unitInterval ↦ (p.1 : ℝ) * communityDegreeProb p.1 (p.2 : ℝ)) μ)
    (hpos : 0 < communityAlpha μ) : 0 < communityKappa μ :=
  lt_of_lt_of_le hpos (communityAlpha_le_communityKappa hint)

end Parameters
/-! ### 6. Concrete non-vacuity sanity check -/
section SanityCheck
/-- Non-vacuity sanity check: on `Fin 2`, a single community of size `2` with edge probability
`1 / 2` is connected with probability `1 / 2`. -/
theorem fixedCommunityLaw_two_two_half_connected :
    (fixedCommunityLaw 2 2 ⟨1 / 2, by norm_num, by norm_num⟩).real {G | G.Connected} = 1 / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change (fixedCommunityLaw 2 2 q).real {G | G.Connected} = 1 / 2
  rw [fixedCommunityLaw_real_apply]
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    ext V; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card V (by simpa using h), fun h ↦ by simp [h]⟩
  rw [min_self, Nat.choose_self, Nat.cast_one, inv_one, one_mul, hpow, Finset.sum_singleton]
  have hset : {H : SimpleGraph (Fin 2) |
        fixedCommunityEdgeGraph Finset.univ H ∈ {G : SimpleGraph (Fin 2) | G.Connected}} =
      {H : SimpleGraph (Fin 2) | (⊤ : SimpleGraph (Fin 2)) ≤ H} := by
    ext H
    have hEq : fixedCommunityEdgeGraph (Finset.univ : Finset (Fin 2)) H = H := by ext u v; simp
    simp only [Set.mem_ofPred_eq, hEq]
    refine ⟨fun hconn u v huv ↦ ?_, fun htop ↦ ⟨fun u v ↦ ?_⟩⟩
    · obtain ⟨p⟩ := hconn.preconnected u v
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ b _ hab _ =>
        have hbv : b = v := by
          have hne : u ≠ b := hab.ne; fin_cases u <;> fin_cases b <;> fin_cases v <;> simp_all
        exact hbv ▸ hab
    · by_cases huv : u = v
      · exact huv ▸ SimpleGraph.Reachable.refl u
      · exact (htop huv).reachable
  rw [hset, SimpleGraph.binomialRandomMeasure_real_le q (Set.toFinite _)]
  have hcard : ((⊤ : SimpleGraph (Fin 2)).edgeSet).ncard = 1 := by
    rw [SimpleGraph.edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Sym2.card_diagSet_compl, Fintype.card_fin]; norm_num
  rw [hcard, pow_one]
end SanityCheck
end Papers.arxiv_2311_09317

end
