module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
public import Mathlib.Probability.Independence.InfinitePi

import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Definitions and Walk Classes for Rarely Visited Edges of the Simple Symmetric Random Walk

This module defines the simple symmetric random walk predicate classes, site and edge local times,
favorite and rarely visited sites and edges, half-axis rarely visited edge subsets, and excursion
events for Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of rarely
visited edges of the simple random walk* (`arXiv:2310.16657v2`).

## Main declarations

- **Fair parameter, coordinate walk, and simple symmetric random walk class**:
  `Papers.arxiv_2310_16657.fairProb`, `Papers.arxiv_2310_16657.coordWalk`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalkAt`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalk`,
  `Papers.arxiv_2310_16657.ae_unit_steps`, `Papers.arxiv_2310_16657.hasLaw_increment`,
  `Papers.arxiv_2310_16657.hasLaw_markovChainLaw`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalkAt.of_hasLaw_markovChainLaw`,
  `Papers.arxiv_2310_16657.isSimpleSymmRandomWalkAt_iff_hasLaw_markovChainLaw`,
  `Papers.arxiv_2310_16657.instIsSimpleSymmRandomWalkAt_infinitePi`,
  `Papers.arxiv_2310_16657.instIsSimpleSymmRandomWalkAt_markovChainLaw`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalkAt.neg`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalk.neg`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalkAt.add_const`,
  `Papers.arxiv_2310_16657.IsSimpleSymmRandomWalkAt.shift_sub`.
- **Site and edge local times, rarely visited edges, subsets, and excursion events**:
  `Papers.arxiv_2310_16657.walkIncrement`, `Papers.arxiv_2310_16657.siteLocalTime`,
  `Papers.arxiv_2310_16657.IsFavoriteSite`, `Papers.arxiv_2310_16657.IsRarelyVisitedSite`,
  `Papers.arxiv_2310_16657.rarelyVisitedSites`,
  `Papers.arxiv_2310_16657.rarelyVisitedSiteCount`, `Papers.arxiv_2310_16657.intEdge`,
  `Papers.arxiv_2310_16657.upcrossingCount`, `Papers.arxiv_2310_16657.downcrossingCount`,
  `Papers.arxiv_2310_16657.edgeLocalTime`, `Papers.arxiv_2310_16657.IsFavoriteEdge`,
  `Papers.arxiv_2310_16657.IsRarelyVisitedEdge`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeSites`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdges`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeCount`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdges`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdgeCount`,
  `Papers.arxiv_2310_16657.negRarelyVisitedEdges`,
  `Papers.arxiv_2310_16657.negRarelyVisitedEdgeCount`,
  `Papers.arxiv_2310_16657.rarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.posRarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.negRarelyVisitedEdgeSubsets`,
  `Papers.arxiv_2310_16657.eventC1`, `Papers.arxiv_2310_16657.eventC2Between`,
  `Papers.arxiv_2310_16657.eventC2`, `Papers.arxiv_2310_16657.eventD1`,
  `Papers.arxiv_2310_16657.eventD2`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 1 (lines 77–133): `IsSimpleSymmRandomWalk`, `walkIncrement`,
  `siteLocalTime`, `IsFavoriteSite`, `isFavoriteSite_iff_eq_iSup`, `IsRarelyVisitedSite`,
  `rarelyVisitedSites`, `rarelyVisitedSiteCount`, `intEdge`, `upcrossingCount`,
  `downcrossingCount`, `edgeLocalTime`, `IsFavoriteEdge`, `isFavoriteEdge_iff_eq_iSup`,
  `IsRarelyVisitedEdge`, `rarelyVisitedEdgeSites`, `rarelyVisitedEdges`, `rarelyVisitedEdgeCount`.
- Section 2 (lines 193–215): `IsSimpleSymmRandomWalkAt`, `coordWalk`, `hasLaw_markovChainLaw`,
  `isSimpleSymmRandomWalkAt_iff_hasLaw_markovChainLaw`,
  `instIsSimpleSymmRandomWalkAt_markovChainLaw`.
- Section 3.1 (lines 406–438 and 487–509):
  `rarelyVisitedEdgeSubsets`, `eventC1`, `eventC2Between`, `eventC2`, `eventD1`, `eventD2`,
  `posRarelyVisitedEdges`, `posRarelyVisitedEdgeCount`, `negRarelyVisitedEdges`,
  `negRarelyVisitedEdgeCount`, `posRarelyVisitedEdgeSubsets`, `negRarelyVisitedEdgeSubsets`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2310_16657

/-! ### Fair parameter, coordinate walk, and simple symmetric random walk class -/

section RandomWalkClass

/-- The fair coin parameter `1 / 2` in `unitInterval`. -/
noncomputable def fairProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem fairProb_def : fairProb = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

@[simp, grind =] theorem coe_fairProb : (fairProb : ℝ) = 1 / 2 := by rfl

/-- The complementary probability `1 - fairProb` equals `1 / 2`. -/
theorem one_sub_coe_fairProb : 1 - (fairProb : ℝ) = 1 / 2 := by rw [coe_fairProb]; norm_num

private lemma toNNReal_fairProb_coe : (unitInterval.toNNReal fairProb : ℝ≥0∞) = 1 / 2 := by
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, coe_fairProb,
    one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]

private lemma toNNReal_symm_fairProb_coe :
    (unitInterval.toNNReal (unitInterval.symm fairProb) : ℝ≥0∞) = 1 / 2 := by
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    one_sub_coe_fairProb, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
    one_div]

/-- The canonical coordinate process `(n, w) ↦ w n` on integer path space `ℕ → ℤ`. -/
@[expose] def coordWalk : ℕ → (ℕ → ℤ) → ℤ := fun n w ↦ w n

theorem coordWalk_def : coordWalk = fun n w ↦ w n := by rfl

@[simp, grind =] theorem coordWalk_apply (n : ℕ) (w : ℕ → ℤ) : coordWalk n w = w n := by rfl

/-- Each coordinate evaluation `coordWalk n` is measurable on `ℕ → ℤ`. -/
theorem measurable_coordWalk (n : ℕ) : Measurable (coordWalk n) := measurable_pi_apply n

/-- Predicate class asserting that `S : ℕ → Ω → ℤ` under `P` is a simple symmetric random walk on
`ℤ` started almost surely at `x : ℤ`. -/
class IsSimpleSymmRandomWalkAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → Ω → ℤ) (x : ℤ) : Prop where
  /-- Every step position `S n` is measurable. -/
  measurable_step : ∀ n : ℕ, Measurable (S n)
  /-- The initial position `S 0` equals `x` almost surely under `P`. -/
  ae_zero_eq : ∀ᵐ ω ∂P, S 0 ω = x
  /-- The step increments `k ↦ S (k + 1) - S k` are mutually independent under `P`. -/
  indep_increments : iIndepFun (fun (k : ℕ) ω ↦ S (k + 1) ω - S k ω) P
  /-- Each step increment equals `1` with measure `1 / 2`. -/
  prob_increment_one : ∀ k : ℕ, P {ω | S (k + 1) ω - S k ω = 1} = 1 / 2
  /-- Each step increment equals `-1` with measure `1 / 2`. -/
  prob_increment_neg_one : ∀ k : ℕ, P {ω | S (k + 1) ω - S k ω = -1} = 1 / 2

/-- A simple symmetric random walk on `ℤ` started almost surely at `0`. -/
abbrev IsSimpleSymmRandomWalk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → Ω → ℤ) : Prop := IsSimpleSymmRandomWalkAt P S 0

section BasicProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : ℕ → Ω → ℤ} {x : ℤ}

/-- Almost every trajectory of a simple symmetric random walk started at `x` satisfies `S 0 ω = x`
and `S (k + 1) ω - S k ω ∈ {1, -1}` for all `k : ℕ`. -/
theorem ae_unit_steps [IsProbabilityMeasure P] [IsSimpleSymmRandomWalkAt P S x] :
    ∀ᵐ ω ∂P, S 0 ω = x ∧ ∀ k : ℕ, S (k + 1) ω - S k ω = 1 ∨ S (k + 1) ω - S k ω = -1 := by
  refine (IsSimpleSymmRandomWalkAt.ae_zero_eq (P := P) (S := S) (x := x)).and
    (ae_all_iff.mpr fun k ↦ ?_)
  have hX : Measurable (fun ω ↦ S (k + 1) ω - S k ω) :=
    (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) (k + 1)).sub
      (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) k)
  let A₁ : Set Ω := {ω | S (k + 1) ω - S k ω = 1}
  let A₂ : Set Ω := {ω | S (k + 1) ω - S k ω = -1}
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    change S (k + 1) ω - S k ω = 1 at h1; change S (k + 1) ω - S k ω = -1 at h2; omega
  have hunion : P (A₁ ∪ A₂) = 1 := by
    rw [measure_union hdisj (hX (measurableSet_singleton (-1))),
      IsSimpleSymmRandomWalkAt.prob_increment_one (P := P) (S := S) (x := x) k,
      IsSimpleSymmRandomWalkAt.prob_increment_neg_one (P := P) (S := S) (x := x) k]
    exact ENNReal.add_halves 1
  exact ae_iff.mpr ((prob_compl_eq_zero_iff
    ((hX (measurableSet_singleton 1)).union (hX (measurableSet_singleton (-1))))).mpr hunion)

/-- Each increment `S (k + 1) - S k` has law `bernoulliMeasure 1 (-1) fairProb`. -/
theorem hasLaw_increment [IsProbabilityMeasure P] [IsSimpleSymmRandomWalkAt P S x] (k : ℕ) :
    HasLaw (fun ω ↦ S (k + 1) ω - S k ω) (bernoulliMeasure (1 : ℤ) (-1 : ℤ) fairProb) P := by
  have hX : Measurable (fun ω ↦ S (k + 1) ω - S k ω) :=
    (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) (k + 1)).sub
      (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) k)
  refine ⟨hX.aemeasurable, Measure.ext_of_singleton fun z ↦ ?_⟩
  rw [Measure.map_apply hX (measurableSet_singleton z)]
  by_cases hz1 : z = 1
  · subst hz1
    rw [bernoulliMeasure_apply_of_mem_of_notMem fairProb (measurableSet_singleton 1) rfl (by simp),
      toNNReal_fairProb_coe]
    exact IsSimpleSymmRandomWalkAt.prob_increment_one (P := P) (S := S) (x := x) k
  · by_cases hzn1 : z = -1
    · subst hzn1
      rw [bernoulliMeasure_apply_of_notMem_of_mem fairProb (measurableSet_singleton (-1))
        (by simp) rfl, toNNReal_symm_fairProb_coe]
      exact IsSimpleSymmRandomWalkAt.prob_increment_neg_one (P := P) (S := S) (x := x) k
    · rw [bernoulliMeasure_apply_of_notMem_of_notMem fairProb (measurableSet_singleton z)
        (by simpa [eq_comm] using hz1) (by simpa [eq_comm] using hzn1)]
      refine measure_mono_null ?_ (ae_iff.mp (ae_unit_steps (P := P) (S := S) (x := x)))
      intro ω hω ⟨_, hstep⟩
      exact (hstep k).elim (fun h1 ↦ hz1 (hω.symm.trans h1)) (fun h2 ↦ hzn1 (hω.symm.trans h2))

private lemma additiveWalk_bernoulliMeasure_one_neg_one (p : unitInterval) :
    (bernoulliMeasure (1 : ℤ) (-1 : ℤ) p).additiveWalk = integerWalk p := by
  ext y s hs
  rw [Measure.additiveWalk_apply _ y, integerWalk_apply, map_bernoulliMeasure, ← sub_eq_add_neg]

private lemma partialSums_sub_eq {w : ℕ → ℤ} {x : ℤ} (hw : w 0 = x) (n : ℕ) :
    x + ∑ j ∈ Finset.range n, (w (j + 1) - w j) = w n := by
  induction n with
  | zero => simp [hw]
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- The trajectory map `ω ↦ (fun n ↦ S n ω)` of any `IsSimpleSymmRandomWalkAt P S x` on a
probability space has law `markovChainLaw (Measure.dirac x) (integerWalk fairProb)`. -/
theorem hasLaw_markovChainLaw [IsProbabilityMeasure P] [IsSimpleSymmRandomWalkAt P S x] :
    HasLaw (fun ω n ↦ S n ω) (markovChainLaw (Measure.dirac x) (integerWalk fairProb)) P := by
  have hU (k : ℕ) : Measurable (fun ω ↦ S (k + 1) ω - S k ω) :=
    (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) (k + 1)).sub
      (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) k)
  have hps : HasLaw (fun ω n ↦ x + ∑ j ∈ Finset.range n, (S (j + 1) ω - S j ω))
      (markovChainLaw (Measure.dirac x) (integerWalk fairProb)) P := by
    simpa only [additiveWalk_bernoulliMeasure_one_neg_one] using
      hasLaw_markovChainLaw_partialSums hU
        (IsSimpleSymmRandomWalkAt.indep_increments (P := P) (S := S) (x := x))
        (fun k ↦ hasLaw_increment (P := P) (S := S) (x := x) k) x
  refine hps.congr ?_
  filter_upwards [IsSimpleSymmRandomWalkAt.ae_zero_eq (P := P) (S := S) (x := x)] with ω hω
  exact funext fun n ↦ (partialSums_sub_eq (w := fun k ↦ S k ω) hω n).symm

end BasicProperties

private lemma binaryPartialSum_step (x : ℤ) (k : ℕ) (ξ : ℕ → Bool) :
    (x + ∑ j ∈ Finset.range (k + 1), binaryStep (ξ j)) -
      (x + ∑ j ∈ Finset.range k, binaryStep (ξ j)) = binaryStep (ξ k) := by
  rw [Finset.sum_range_succ]; ring

/-- Partial sums of fair Bernoulli `±1` steps on `ℕ → Bool` form a simple symmetric random walk
started at `x`. -/
instance instIsSimpleSymmRandomWalkAt_infinitePi (x : ℤ) :
    IsSimpleSymmRandomWalkAt
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false fairProb)
      (fun n ξ ↦ x + ∑ j ∈ Finset.range n, binaryStep (ξ j)) x where
  measurable_step n := measurable_const.add <| Finset.measurable_sum _ fun j _ ↦
    (Measurable.of_discrete : Measurable binaryStep).comp (measurable_pi_apply j)
  ae_zero_eq := Filter.Eventually.of_forall fun _ ↦ by simp
  indep_increments := by
    simp_rw [binaryPartialSum_step]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false fairProb)
      (X := fun _ ↦ binaryStep) (fun _ ↦ Measurable.of_discrete)
  prob_increment_one k := by
    have hset : {ξ : ℕ → Bool |
        (x + ∑ j ∈ Finset.range (k + 1), binaryStep (ξ j)) -
          (x + ∑ j ∈ Finset.range k, binaryStep (ξ j)) = 1} =
        (fun ξ : ℕ → Bool ↦ ξ k) ⁻¹' {true} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        binaryPartialSum_step]; cases ξ k <;> simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
      Measure.infinitePi_map_eval,
      bernoulliMeasure_apply_of_mem_of_notMem fairProb (measurableSet_singleton true) rfl (by simp),
      toNNReal_fairProb_coe]
  prob_increment_neg_one k := by
    have hset : {ξ : ℕ → Bool |
        (x + ∑ j ∈ Finset.range (k + 1), binaryStep (ξ j)) -
          (x + ∑ j ∈ Finset.range k, binaryStep (ξ j)) = -1} =
        (fun ξ : ℕ → Bool ↦ ξ k) ⁻¹' {false} := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        binaryPartialSum_step]; cases ξ k <;> simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton false),
      Measure.infinitePi_map_eval,
      bernoulliMeasure_apply_of_notMem_of_mem fairProb (measurableSet_singleton false)
        (by simp) rfl, toNNReal_symm_fairProb_coe]

/-- Any measurable process `S : ℕ → Ω → ℤ` on a probability space whose trajectory map has law
`markovChainLaw (Measure.dirac x) (integerWalk fairProb)` satisfies
`IsSimpleSymmRandomWalkAt P S x`. -/
theorem IsSimpleSymmRandomWalkAt.of_hasLaw_markovChainLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} {x : ℤ}
    (hS : ∀ n : ℕ, Measurable (S n))
    (hlaw : HasLaw (fun ω n ↦ S n ω) (markovChainLaw (Measure.dirac x) (integerWalk fairProb)) P) :
    IsSimpleSymmRandomWalkAt P S x := by
  let P₀ := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false fairProb
  let S₀ : ℕ → (ℕ → Bool) → ℤ := fun n ξ ↦ x + ∑ j ∈ Finset.range n, binaryStep (ξ j)
  have hlaw₀ := hasLaw_partialSums_binaryStep fairProb x
  have hΦ : Measurable (fun ω n ↦ S n ω) := measurable_pi_iff.mpr hS
  have hΦ₀ : Measurable (fun ξ n ↦ S₀ n ξ) :=
    measurable_pi_iff.mpr (IsSimpleSymmRandomWalkAt.measurable_step (P := P₀) (S := S₀) (x := x))
  have hmap_eq : P.map (fun ω n ↦ S n ω) = P₀.map (fun ξ n ↦ S₀ n ξ) :=
    hlaw.map_eq.trans hlaw₀.map_eq.symm
  let Δ : (ℕ → ℤ) → (ℕ → ℤ) := fun w k ↦ w (k + 1) - w k
  have hΔ : Measurable Δ :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k)
  let Δk (k : ℕ) : (ℕ → ℤ) → ℤ := fun w ↦ w (k + 1) - w k
  have hΔk (k : ℕ) : Measurable (Δk k) := (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k)
  refine ⟨hS, ?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hp0 : Measurable (fun w : ℕ → ℤ ↦ w 0 = x) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
    exact (hlaw.ae_iff hp0).mpr <| (hlaw₀.ae_iff hp0).mp
      (IsSimpleSymmRandomWalkAt.ae_zero_eq (P := P₀) (S := S₀) (x := x))
  · have hinc : ∀ i, Measurable (fun ω ↦ S (i + 1) ω - S i ω) := fun i ↦ (hS (i + 1)).sub (hS i)
    have hinc₀ : ∀ i, Measurable (fun ξ ↦ S₀ (i + 1) ξ - S₀ i ξ) :=
      fun i ↦ (IsSimpleSymmRandomWalkAt.measurable_step (P := P₀) (x := x) (i + 1)).sub
        (IsSimpleSymmRandomWalkAt.measurable_step (P := P₀) (x := x) i)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hinc]
    have h1 : P.map (fun ω i ↦ S (i + 1) ω - S i ω) =
        P₀.map (fun ξ i ↦ S₀ (i + 1) ξ - S₀ i ξ) := by
      change P.map (Δ ∘ fun ω n ↦ S n ω) = P₀.map (Δ ∘ fun ξ n ↦ S₀ n ξ)
      rw [← Measure.map_map hΔ hΦ, hmap_eq, Measure.map_map hΔ hΦ₀]
    have h2 (i : ℕ) : P.map (fun ω ↦ S (i + 1) ω - S i ω) =
        P₀.map (fun ξ ↦ S₀ (i + 1) ξ - S₀ i ξ) := by
      change P.map (Δk i ∘ fun ω n ↦ S n ω) = P₀.map (Δk i ∘ fun ξ n ↦ S₀ n ξ)
      rw [← Measure.map_map (hΔk i) hΦ, hmap_eq, Measure.map_map (hΔk i) hΦ₀]
    rw [h1]; simp_rw [h2]
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hinc₀).mp
      (IsSimpleSymmRandomWalkAt.indep_increments (P := P₀) (S := S₀) (x := x))
  · have hm : MeasurableSet {w : ℕ → ℤ | Δk k w = 1} := (hΔk k) (measurableSet_singleton 1)
    exact (hlaw.measure_eq hm).trans <| (hlaw₀.measure_eq hm).symm.trans
      (IsSimpleSymmRandomWalkAt.prob_increment_one (P := P₀) (S := S₀) (x := x) k)
  · have hm : MeasurableSet {w : ℕ → ℤ | Δk k w = -1} := (hΔk k) (measurableSet_singleton (-1))
    exact (hlaw.measure_eq hm).trans <| (hlaw₀.measure_eq hm).symm.trans
      (IsSimpleSymmRandomWalkAt.prob_increment_neg_one (P := P₀) (S := S₀) (x := x) k)

/-- Characterization of `IsSimpleSymmRandomWalkAt` on probability spaces via `markovChainLaw`. -/
theorem isSimpleSymmRandomWalkAt_iff_hasLaw_markovChainLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} {x : ℤ} :
    IsSimpleSymmRandomWalkAt P S x ↔
      (∀ n : ℕ, Measurable (S n)) ∧
        HasLaw (fun ω n ↦ S n ω) (markovChainLaw (Measure.dirac x) (integerWalk fairProb)) P :=
  ⟨fun h ↦ ⟨h.measurable_step, hasLaw_markovChainLaw (P := P) (S := S) (x := x)⟩,
    fun ⟨hS, hlaw⟩ ↦ IsSimpleSymmRandomWalkAt.of_hasLaw_markovChainLaw hS hlaw⟩

/-- The canonical coordinate walk `coordWalk` under
`markovChainLaw (Measure.dirac x) (integerWalk fairProb)` is a simple symmetric random walk at `x`.
-/
instance instIsSimpleSymmRandomWalkAt_markovChainLaw (x : ℤ) :
    IsSimpleSymmRandomWalkAt
      (markovChainLaw (Measure.dirac x) (integerWalk fairProb)) coordWalk x :=
  IsSimpleSymmRandomWalkAt.of_hasLaw_markovChainLaw measurable_coordWalk HasLaw.id

/-- Negating a simple symmetric random walk started at `x` yields one started at `-x`. -/
theorem IsSimpleSymmRandomWalkAt.neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℕ → Ω → ℤ} {x : ℤ} [IsSimpleSymmRandomWalkAt P S x] :
    IsSimpleSymmRandomWalkAt P (fun n ω ↦ -S n ω) (-x) where
  measurable_step n := (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) n).neg
  ae_zero_eq := (IsSimpleSymmRandomWalkAt.ae_zero_eq (P := P) (S := S) (x := x)).mono
    fun _ hω ↦ neg_inj.mpr hω
  indep_increments := by
    have heq : (fun (k : ℕ) ω ↦ -S (k + 1) ω - -S k ω) = fun k ω ↦ -(S (k + 1) ω - S k ω) := by
      ext k ω; ring
    rw [heq]; exact (IsSimpleSymmRandomWalkAt.indep_increments (P := P) (S := S) (x := x)).comp
      (fun _ z ↦ -z) (fun _ ↦ measurable_neg)
  prob_increment_one k := by
    rw [show {ω | -S (k + 1) ω - -S k ω = 1} = {ω | S (k + 1) ω - S k ω = -1} by
      ext ω; simp only [Set.mem_ofPred_eq]; omega]
    exact IsSimpleSymmRandomWalkAt.prob_increment_neg_one (P := P) (S := S) (x := x) k
  prob_increment_neg_one k := by
    rw [show {ω | -S (k + 1) ω - -S k ω = -1} = {ω | S (k + 1) ω - S k ω = 1} by
      ext ω; simp only [Set.mem_ofPred_eq]; omega]
    exact IsSimpleSymmRandomWalkAt.prob_increment_one (P := P) (S := S) (x := x) k

/-- Negating a simple symmetric random walk started at `0` preserves `IsSimpleSymmRandomWalk`. -/
theorem IsSimpleSymmRandomWalk.neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S] :
    IsSimpleSymmRandomWalk P (fun n ω ↦ -S n ω) := by
  simpa using IsSimpleSymmRandomWalkAt.neg (P := P) (S := S) (x := 0)

/-- Translating a simple symmetric random walk started at `x` by `c : ℤ` yields one at `x + c`. -/
theorem IsSimpleSymmRandomWalkAt.add_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℕ → Ω → ℤ} {x : ℤ} [IsSimpleSymmRandomWalkAt P S x] (c : ℤ) :
    IsSimpleSymmRandomWalkAt P (fun n ω ↦ S n ω + c) (x + c) where
  measurable_step n :=
    (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) n).add measurable_const
  ae_zero_eq := (IsSimpleSymmRandomWalkAt.ae_zero_eq (P := P) (S := S) (x := x)).mono
    fun _ hω ↦ congrArg (· + c) hω
  indep_increments := by
    rw [show (fun (k : ℕ) ω ↦ (S (k + 1) ω + c) - (S k ω + c)) = fun k ω ↦ S (k + 1) ω - S k ω by
      ext k ω; ring]
    exact IsSimpleSymmRandomWalkAt.indep_increments (P := P) (S := S) (x := x)
  prob_increment_one k := by
    rw [show {ω | (S (k + 1) ω + c) - (S k ω + c) = 1} = {ω | S (k + 1) ω - S k ω = 1} by
      ext ω; simp only [Set.mem_ofPred_eq]; omega]
    exact IsSimpleSymmRandomWalkAt.prob_increment_one (P := P) (S := S) (x := x) k
  prob_increment_neg_one k := by
    rw [show {ω | (S (k + 1) ω + c) - (S k ω + c) = -1} = {ω | S (k + 1) ω - S k ω = -1} by
      ext ω; simp only [Set.mem_ofPred_eq]; omega]
    exact IsSimpleSymmRandomWalkAt.prob_increment_neg_one (P := P) (S := S) (x := x) k

/-- Re-centering a simple symmetric random walk at time `m : ℕ` via `k ↦ S (m + k) - S m` produces
a simple symmetric random walk started at `0`. -/
theorem IsSimpleSymmRandomWalkAt.shift_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S : ℕ → Ω → ℤ} {x : ℤ} [IsSimpleSymmRandomWalkAt P S x] (m : ℕ) :
    IsSimpleSymmRandomWalk P (fun k ω ↦ S (m + k) ω - S m ω) where
  measurable_step k :=
    (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) (m + k)).sub
      (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (x := x) m)
  ae_zero_eq := Filter.Eventually.of_forall fun _ ↦ by simp
  indep_increments := by
    rw [show (fun (k : ℕ) ω ↦ (S (m + (k + 1)) ω - S m ω) - (S (m + k) ω - S m ω)) =
      fun k ω ↦ S ((m + k) + 1) ω - S (m + k) ω by ext k ω; rw [← Nat.add_assoc]; ring]
    exact (IsSimpleSymmRandomWalkAt.indep_increments (P := P) (S := S) (x := x)).precomp
      (add_right_injective m)
  prob_increment_one k := by
    rw [show {ω | (S (m + (k + 1)) ω - S m ω) - (S (m + k) ω - S m ω) = 1} =
      {ω | S ((m + k) + 1) ω - S (m + k) ω = 1} by
      ext ω; rw [← Nat.add_assoc]; simp only [Set.mem_ofPred_eq]; omega]
    exact IsSimpleSymmRandomWalkAt.prob_increment_one (P := P) (S := S) (x := x) (m + k)
  prob_increment_neg_one k := by
    rw [show {ω | (S (m + (k + 1)) ω - S m ω) - (S (m + k) ω - S m ω) = -1} =
      {ω | S ((m + k) + 1) ω - S (m + k) ω = -1} by
      ext ω; rw [← Nat.add_assoc]; simp only [Set.mem_ofPred_eq]; omega]
    exact IsSimpleSymmRandomWalkAt.prob_increment_neg_one (P := P) (S := S) (x := x) (m + k)

end RandomWalkClass

/-! ### Site and edge local times, rarely visited edges, subsets, and excursion events -/

section ObservablesAndEvents

/-- The undirected nearest-neighbor integer edge `⟨y, y + 1⟩` in `Sym2 ℤ`. -/
@[expose] def intEdge (y : ℤ) : Sym2 ℤ := s(y, y + 1)

theorem intEdge_def (y : ℤ) : intEdge y = s(y, y + 1) := by rfl

/-- Each undirected nearest-neighbor edge `s(y, y + 1)` uniquely determines `y`. -/
theorem intEdge_injective : Function.Injective intEdge := by
  intro x y h; rw [intEdge, intEdge, Sym2.eq_iff] at h; omega

@[simp, grind =] theorem intEdge_inj {x y : ℤ} : intEdge x = intEdge y ↔ x = y :=
  intEdge_injective.eq_iff

private lemma card_Ioc_zero_filter_eq_card_range (n : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    #{k ∈ Finset.Ioc 0 n | R k (k - 1)} = #{j ∈ Finset.range n | R (j + 1) j} := by
  refine (card_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_).symm
  · intro j hj; rcases mem_filter.mp hj with ⟨hj, hR⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.succ_pos j, mem_range.mp hj⟩, hR⟩
  · intro k hk; rcases mem_filter.mp hk with ⟨hk, hR⟩; rcases mem_Ioc.mp hk with ⟨hk0, hkn⟩
    exact ⟨k - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_add_cancel hk0 ▸ hR⟩, by omega⟩

variable {Ω : Type*} (S : ℕ → Ω → ℤ)

/-- Step-increment sequence of `S`, with `0 ↦ S 0` and `n + 1 ↦ S (n + 1) - S n`. -/
@[expose] def walkIncrement : ℕ → Ω → ℤ
  | 0 => S 0
  | n + 1 => fun ω ↦ S (n + 1) ω - S n ω

@[simp, grind =] theorem walkIncrement_zero (ω : Ω) : walkIncrement S 0 ω = S 0 ω := by rfl

@[simp, grind =] theorem walkIncrement_succ (n : ℕ) (ω : Ω) :
    walkIncrement S (n + 1) ω = S (n + 1) ω - S n ω := by rfl

/-- Site local time `ξ(y, n)(ω)`: number of times `0 ≤ k ≤ n` at which `S k ω = y`. -/
@[expose] def siteLocalTime (y : ℤ) (n : ℕ) (ω : Ω) : ℕ := #{k ∈ Finset.Iic n | S k ω = y}

theorem siteLocalTime_def (y : ℤ) (n : ℕ) (ω : Ω) :
    siteLocalTime S y n ω = #{k ∈ Finset.Iic n | S k ω = y} := by rfl

theorem siteLocalTime_le_succ (y : ℤ) (n : ℕ) (ω : Ω) : siteLocalTime S y n ω ≤ n + 1 := by
  simpa [siteLocalTime] using card_filter_le (Finset.Iic n) (fun k ↦ S k ω = y)

/-- A site `x : ℤ` is a favorite (most visited) site of `S` up to time `n`. -/
@[expose] def IsFavoriteSite (x : ℤ) (n : ℕ) (ω : Ω) : Prop :=
  ∀ y : ℤ, siteLocalTime S y n ω ≤ siteLocalTime S x n ω

theorem isFavoriteSite_def (x : ℤ) (n : ℕ) (ω : Ω) :
    IsFavoriteSite S x n ω ↔ ∀ y : ℤ, siteLocalTime S y n ω ≤ siteLocalTime S x n ω := by rfl

/-- Characterization of `IsFavoriteSite` via `⨆ y : ℤ, siteLocalTime S y n ω`. -/
theorem isFavoriteSite_iff_eq_iSup (x : ℤ) (n : ℕ) (ω : Ω) :
    IsFavoriteSite S x n ω ↔ siteLocalTime S x n ω = ⨆ y : ℤ, siteLocalTime S y n ω := by
  have hbdd : BddAbove (Set.range fun y : ℤ ↦ siteLocalTime S y n ω) :=
    ⟨n + 1, by rintro _ ⟨y, rfl⟩; exact siteLocalTime_le_succ S y n ω⟩
  exact ⟨fun h ↦ le_antisymm (le_ciSup hbdd x) (ciSup_le h), fun h y ↦ h ▸ le_ciSup hbdd y⟩

/-- A site `x : ℤ` is rarely visited up to time `n` if `siteLocalTime S x n ω = 1`. -/
@[expose] def IsRarelyVisitedSite (x : ℤ) (n : ℕ) (ω : Ω) : Prop := siteLocalTime S x n ω = 1

@[simp, grind =] theorem isRarelyVisitedSite_iff (x : ℤ) (n : ℕ) (ω : Ω) :
    IsRarelyVisitedSite S x n ω ↔ siteLocalTime S x n ω = 1 := by rfl

/-- Finite set of all rarely visited sites `{x ∈ ℤ | ξ(x, n) = 1}` up to time `n`. -/
@[expose] def rarelyVisitedSites (n : ℕ) (ω : Ω) : Finset ℤ :=
  ((Finset.Iic n).image (fun k ↦ S k ω)).filter (fun x ↦ siteLocalTime S x n ω = 1)

theorem rarelyVisitedSites_def (n : ℕ) (ω : Ω) : rarelyVisitedSites S n ω =
    ((Finset.Iic n).image (fun k ↦ S k ω)).filter (fun x ↦ siteLocalTime S x n ω = 1) := by rfl

@[simp, grind =] theorem mem_rarelyVisitedSites (x : ℤ) (n : ℕ) (ω : Ω) :
    x ∈ rarelyVisitedSites S n ω ↔ siteLocalTime S x n ω = 1 := by
  rw [rarelyVisitedSites, mem_filter]; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have h1 : #{k ∈ Finset.Iic n | S k ω = x} = 1 := h
  rcases card_pos.mp (by omega : 0 < #{k ∈ Finset.Iic n | S k ω = x}) with ⟨k, hk⟩
  exact mem_image.mpr ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩

/-- Number `f₁(n)(ω)` of rarely visited sites of `S` up to time `n`. -/
@[expose] def rarelyVisitedSiteCount (n : ℕ) (ω : Ω) : ℕ := (rarelyVisitedSites S n ω).card

theorem rarelyVisitedSiteCount_def (n : ℕ) (ω : Ω) :
    rarelyVisitedSiteCount S n ω = (rarelyVisitedSites S n ω).card := by rfl

theorem rarelyVisitedSiteCount_le_succ (n : ℕ) (ω : Ω) :
    rarelyVisitedSiteCount S n ω ≤ n + 1 :=
  (card_filter_le _ _).trans (card_image_le.trans (by simp))

/-- Number `L^U(y, n)(ω)` of upcrossings to `y` from `y - 1` during `0 < k ≤ n`. -/
@[expose] def upcrossingCount (y : ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  #{k ∈ Finset.Ioc 0 n | S k ω = y ∧ S (k - 1) ω = y - 1}

theorem upcrossingCount_def (y : ℤ) (n : ℕ) (ω : Ω) :
    upcrossingCount S y n ω = #{k ∈ Finset.Ioc 0 n | S k ω = y ∧ S (k - 1) ω = y - 1} := by rfl

@[simp, grind =] theorem upcrossingCount_zero (y : ℤ) (ω : Ω) :
    upcrossingCount S y 0 ω = 0 := by simp [upcrossingCount]

/-- Reindexing `upcrossingCount` over step start times `j ∈ Finset.range n`. -/
theorem upcrossingCount_eq_card_range (y : ℤ) (n : ℕ) (ω : Ω) :
    upcrossingCount S y n ω = #{j ∈ Finset.range n | S (j + 1) ω = y ∧ S j ω = y - 1} :=
  card_Ioc_zero_filter_eq_card_range n (fun a b ↦ S a ω = y ∧ S b ω = y - 1)

/-- Number `L^D(y, n)(ω)` of downcrossings to `y` from `y + 1` during `0 < k ≤ n`. -/
@[expose] def downcrossingCount (y : ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  #{k ∈ Finset.Ioc 0 n | S k ω = y ∧ S (k - 1) ω = y + 1}

theorem downcrossingCount_def (y : ℤ) (n : ℕ) (ω : Ω) :
    downcrossingCount S y n ω = #{k ∈ Finset.Ioc 0 n | S k ω = y ∧ S (k - 1) ω = y + 1} := by rfl

@[simp, grind =] theorem downcrossingCount_zero (y : ℤ) (ω : Ω) :
    downcrossingCount S y 0 ω = 0 := by simp [downcrossingCount]

/-- Reindexing `downcrossingCount` over step start times `j ∈ Finset.range n`. -/
theorem downcrossingCount_eq_card_range (y : ℤ) (n : ℕ) (ω : Ω) :
    downcrossingCount S y n ω = #{j ∈ Finset.range n | S (j + 1) ω = y ∧ S j ω = y + 1} :=
  card_Ioc_zero_filter_eq_card_range n (fun a b ↦ S a ω = y ∧ S b ω = y + 1)

/-- Edge local time `L(y, n)(ω) = L^U(y + 1, n)(ω) + L^D(y, n)(ω)` for edge `⟨y, y + 1⟩`. -/
@[expose] def edgeLocalTime (y : ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  upcrossingCount S (y + 1) n ω + downcrossingCount S y n ω

theorem edgeLocalTime_def (y : ℤ) (n : ℕ) (ω : Ω) :
    edgeLocalTime S y n ω = upcrossingCount S (y + 1) n ω + downcrossingCount S y n ω := by rfl

@[simp, grind =] theorem edgeLocalTime_zero (y : ℤ) (ω : Ω) :
    edgeLocalTime S y 0 ω = 0 := by simp [edgeLocalTime]

/-- `edgeLocalTime S y n ω` counts transitions `j ∈ Finset.range n` crossing `⟨y, y + 1⟩`. -/
theorem edgeLocalTime_eq_card_range (y : ℤ) (n : ℕ) (ω : Ω) :
    edgeLocalTime S y n ω = #{j ∈ Finset.range n |
      (S j ω = y ∧ S (j + 1) ω = y + 1) ∨ (S j ω = y + 1 ∧ S (j + 1) ω = y)} := by
  rw [edgeLocalTime, upcrossingCount_eq_card_range, downcrossingCount_eq_card_range]
  have hdisj : Disjoint
      ({j ∈ Finset.range n | S (j + 1) ω = y + 1 ∧ S j ω = y + 1 - 1})
      ({j ∈ Finset.range n | S (j + 1) ω = y ∧ S j ω = y + 1}) :=
    disjoint_left.mpr fun j hj1 hj2 ↦ by
      have h1 := (mem_filter.mp hj1).2.1; have h2 := (mem_filter.mp hj2).2.1; omega
  rw [← card_union_of_disjoint hdisj]; congr 1; ext j; simp only [mem_union, mem_filter]
  exact ⟨fun h ↦ by rcases h with ⟨hj, _, _⟩ | ⟨hj, _, _⟩ <;> refine ⟨hj, ?_⟩ <;> omega,
    fun ⟨hj, h⟩ ↦ h.elim (fun ⟨_, _⟩ ↦ Or.inl ⟨hj, by omega, by omega⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨hj, h2, h1⟩)⟩

/-- One-step recursion for `edgeLocalTime` from time `n` to `n + 1`. -/
theorem edgeLocalTime_succ (y : ℤ) (n : ℕ) (ω : Ω) :
    edgeLocalTime S y (n + 1) ω = edgeLocalTime S y n ω +
      if (S n ω = y ∧ S (n + 1) ω = y + 1) ∨ (S n ω = y + 1 ∧ S (n + 1) ω = y) then 1 else 0 := by
  rw [edgeLocalTime_eq_card_range, edgeLocalTime_eq_card_range, Finset.range_add_one, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- Up to time `n`, any edge `⟨y, y + 1⟩` is traversed at most `n` times. -/
theorem edgeLocalTime_le (y : ℤ) (n : ℕ) (ω : Ω) : edgeLocalTime S y n ω ≤ n := by
  rw [edgeLocalTime_eq_card_range]; simpa using card_filter_le (Finset.range n) _

/-- An edge `⟨x, x + 1⟩` is a favorite edge of `S` up to time `n`. -/
@[expose] def IsFavoriteEdge (x : ℤ) (n : ℕ) (ω : Ω) : Prop :=
  ∀ y : ℤ, edgeLocalTime S y n ω ≤ edgeLocalTime S x n ω

theorem isFavoriteEdge_def (x : ℤ) (n : ℕ) (ω : Ω) :
    IsFavoriteEdge S x n ω ↔ ∀ y : ℤ, edgeLocalTime S y n ω ≤ edgeLocalTime S x n ω := by rfl

/-- Characterization of `IsFavoriteEdge` via `⨆ y : ℤ, edgeLocalTime S y n ω`. -/
theorem isFavoriteEdge_iff_eq_iSup (x : ℤ) (n : ℕ) (ω : Ω) :
    IsFavoriteEdge S x n ω ↔ edgeLocalTime S x n ω = ⨆ y : ℤ, edgeLocalTime S y n ω := by
  have hbdd : BddAbove (Set.range fun y : ℤ ↦ edgeLocalTime S y n ω) :=
    ⟨n, by rintro _ ⟨y, rfl⟩; exact edgeLocalTime_le S y n ω⟩
  exact ⟨fun h ↦ le_antisymm (le_ciSup hbdd x) (ciSup_le h), fun h y ↦ h ▸ le_ciSup hbdd y⟩

/-- An edge `⟨x, x + 1⟩` is rarely visited up to time `n` if `edgeLocalTime S x n ω = 1`. -/
@[expose] def IsRarelyVisitedEdge (x : ℤ) (n : ℕ) (ω : Ω) : Prop := edgeLocalTime S x n ω = 1

@[simp, grind =] theorem isRarelyVisitedEdge_iff (x : ℤ) (n : ℕ) (ω : Ω) :
    IsRarelyVisitedEdge S x n ω ↔ edgeLocalTime S x n ω = 1 := by rfl

/-- Left endpoints `{x ∈ ℤ | L(x, n) = 1}` of all rarely visited edges up to time `n`. -/
@[expose] def rarelyVisitedEdgeSites (n : ℕ) (ω : Ω) : Finset ℤ :=
  ((Finset.Iic n).image (fun k ↦ S k ω)).filter (fun x ↦ edgeLocalTime S x n ω = 1)

theorem rarelyVisitedEdgeSites_def (n : ℕ) (ω : Ω) : rarelyVisitedEdgeSites S n ω =
    ((Finset.Iic n).image (fun k ↦ S k ω)).filter (fun x ↦ edgeLocalTime S x n ω = 1) := by rfl

@[simp, grind =] theorem mem_rarelyVisitedEdgeSites (x : ℤ) (n : ℕ) (ω : Ω) :
    x ∈ rarelyVisitedEdgeSites S n ω ↔ edgeLocalTime S x n ω = 1 := by
  rw [rarelyVisitedEdgeSites, mem_filter]; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [edgeLocalTime_eq_card_range] at h
  rcases card_pos.mp (by omega : 0 < #{j ∈ Finset.range n |
      (S j ω = x ∧ S (j + 1) ω = x + 1) ∨ (S j ω = x + 1 ∧ S (j + 1) ω = x)}) with ⟨j, hj⟩
  rcases mem_filter.mp hj with ⟨hj_range, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact mem_image.mpr ⟨j, mem_Iic.mpr (Nat.le_of_lt (mem_range.mp hj_range)), h1⟩
  · exact mem_image.mpr ⟨j + 1, mem_Iic.mpr (mem_range.mp hj_range), h2⟩

/-- Finite set `𝒜_n(ω)` of all rarely visited undirected edges `{⟨x, x + 1⟩ | L(x, n) = 1}`. -/
@[expose] def rarelyVisitedEdges (n : ℕ) (ω : Ω) : Finset (Sym2 ℤ) :=
  (rarelyVisitedEdgeSites S n ω).map ⟨intEdge, intEdge_injective⟩

theorem rarelyVisitedEdges_def (n : ℕ) (ω : Ω) :
    rarelyVisitedEdges S n ω = (rarelyVisitedEdgeSites S n ω).map ⟨intEdge, intEdge_injective⟩ := by
  rfl

@[simp, grind =] theorem intEdge_mem_rarelyVisitedEdges (x : ℤ) (n : ℕ) (ω : Ω) :
    intEdge x ∈ rarelyVisitedEdges S n ω ↔ edgeLocalTime S x n ω = 1 := by simp [rarelyVisitedEdges]

/-- Membership characterization for `e : Sym2 ℤ` in `rarelyVisitedEdges`. -/
theorem mem_rarelyVisitedEdges_iff (e : Sym2 ℤ) (n : ℕ) (ω : Ω) :
    e ∈ rarelyVisitedEdges S n ω ↔ ∃ x : ℤ, edgeLocalTime S x n ω = 1 ∧ intEdge x = e := by
  simp [rarelyVisitedEdges]

/-- Number `α(n)(ω) = #𝒜_n(ω)` of rarely visited edges of `S` up to time `n`. -/
@[expose] def rarelyVisitedEdgeCount (n : ℕ) (ω : Ω) : ℕ := (rarelyVisitedEdges S n ω).card

theorem rarelyVisitedEdgeCount_def (n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount S n ω = (rarelyVisitedEdges S n ω).card := by rfl

/-- `rarelyVisitedEdgeCount` equals the cardinality of `rarelyVisitedEdgeSites`. -/
theorem rarelyVisitedEdgeCount_eq_card_sites (n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount S n ω = (rarelyVisitedEdgeSites S n ω).card := card_map _

@[simp, grind =] theorem rarelyVisitedEdgeCount_zero (ω : Ω) :
    rarelyVisitedEdgeCount S 0 ω = 0 := by
  rw [rarelyVisitedEdgeCount_eq_card_sites, card_eq_zero, eq_empty_iff_forall_notMem]; simp

/-- At most `n` edges can be rarely visited during the first `n` transitions. -/
theorem rarelyVisitedEdgeCount_le (n : ℕ) (ω : Ω) : rarelyVisitedEdgeCount S n ω ≤ n := by
  rw [rarelyVisitedEdgeCount_eq_card_sites]
  have hsub : rarelyVisitedEdgeSites S n ω ⊆
      (Finset.range n).image (fun j ↦ min (S j ω) (S (j + 1) ω)) := fun x hx ↦ by
    rw [mem_rarelyVisitedEdgeSites, edgeLocalTime_eq_card_range] at hx
    rcases card_pos.mp (by omega : 0 < #{j ∈ Finset.range n |
        (S j ω = x ∧ S (j + 1) ω = x + 1) ∨ (S j ω = x + 1 ∧ S (j + 1) ω = x)}) with ⟨j, hj⟩
    rcases mem_filter.mp hj with ⟨hj_range, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      exact mem_image.mpr ⟨j, hj_range, by omega⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

/-- Positive-half-axis rarely visited edge index set `𝒜⁺_n(ω) = {z ≥ 0 | ⟨z, z + 1⟩ ∈ 𝒜_n(ω)}`. -/
@[expose] def posRarelyVisitedEdges (n : ℕ) (ω : Ω) : Finset ℤ :=
  (rarelyVisitedEdgeSites S n ω).filter (0 ≤ ·)

theorem posRarelyVisitedEdges_def (n : ℕ) (ω : Ω) :
    posRarelyVisitedEdges S n ω = (rarelyVisitedEdgeSites S n ω).filter (0 ≤ ·) := by rfl

@[simp, grind =] theorem mem_posRarelyVisitedEdges (z : ℤ) (n : ℕ) (ω : Ω) :
    z ∈ posRarelyVisitedEdges S n ω ↔ 0 ≤ z ∧ edgeLocalTime S z n ω = 1 := by
  rw [posRarelyVisitedEdges, mem_filter, mem_rarelyVisitedEdgeSites, and_comm]

/-- Number `α⁺(n)(ω) = #𝒜⁺_n(ω)` of rarely visited edges on the positive half-axis. -/
@[expose] def posRarelyVisitedEdgeCount (n : ℕ) (ω : Ω) : ℕ := (posRarelyVisitedEdges S n ω).card

theorem posRarelyVisitedEdgeCount_def (n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeCount S n ω = (posRarelyVisitedEdges S n ω).card := by rfl

@[simp, grind =] theorem posRarelyVisitedEdgeCount_zero (ω : Ω) :
    posRarelyVisitedEdgeCount S 0 ω = 0 := by
  rw [posRarelyVisitedEdgeCount, card_eq_zero, eq_empty_iff_forall_notMem]; simp

/-- Negative-half-axis rarely visited edge index set `𝒜⁻_n(ω) = {z ≤ 0 | ⟨z - 1, z⟩ ∈ 𝒜_n(ω)}`. -/
@[expose] def negRarelyVisitedEdges (n : ℕ) (ω : Ω) : Finset ℤ :=
  ((rarelyVisitedEdgeSites S n ω).image (· + 1)).filter (· ≤ 0)

theorem negRarelyVisitedEdges_def (n : ℕ) (ω : Ω) : negRarelyVisitedEdges S n ω =
    ((rarelyVisitedEdgeSites S n ω).image (· + 1)).filter (· ≤ 0) := by rfl

@[simp, grind =] theorem mem_negRarelyVisitedEdges (z : ℤ) (n : ℕ) (ω : Ω) :
    z ∈ negRarelyVisitedEdges S n ω ↔ z ≤ 0 ∧ edgeLocalTime S (z - 1) n ω = 1 := by
  rw [negRarelyVisitedEdges, mem_filter, mem_image]
  exact ⟨fun ⟨⟨x, hx, hxz⟩, hz⟩ ↦ ⟨hz, by rw [← hxz, add_sub_cancel_right]; exact
      (mem_rarelyVisitedEdgeSites S x n ω).mp hx⟩,
    fun ⟨hz, hx⟩ ↦ ⟨⟨z - 1, (mem_rarelyVisitedEdgeSites S (z - 1) n ω).mpr hx, by ring⟩, hz⟩⟩

/-- Number `α⁻(n)(ω) = #𝒜⁻_n(ω)` of rarely visited edges on the negative half-axis. -/
@[expose] def negRarelyVisitedEdgeCount (n : ℕ) (ω : Ω) : ℕ := (negRarelyVisitedEdges S n ω).card

theorem negRarelyVisitedEdgeCount_def (n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeCount S n ω = (negRarelyVisitedEdges S n ω).card := by rfl

@[simp, grind =] theorem negRarelyVisitedEdgeCount_zero (ω : Ω) :
    negRarelyVisitedEdgeCount S 0 ω = 0 := by
  rw [negRarelyVisitedEdgeCount, card_eq_zero, eq_empty_iff_forall_notMem]; simp

/-- Partition of rarely visited edges into positive and negative half-axes: `α⁺(n) + α⁻(n) = α(n)`.
-/
theorem posRarelyVisitedEdgeCount_add_negRarelyVisitedEdgeCount (n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeCount S n ω + negRarelyVisitedEdgeCount S n ω =
      rarelyVisitedEdgeCount S n ω := by
  rw [posRarelyVisitedEdgeCount, posRarelyVisitedEdges, negRarelyVisitedEdgeCount,
    rarelyVisitedEdgeCount_eq_card_sites]
  have hcard : (negRarelyVisitedEdges S n ω).card =
      ((rarelyVisitedEdgeSites S n ω).filter (fun x ↦ ¬ 0 ≤ x)).card := by
    refine card_bij (fun z _ ↦ z - 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
    · intro z hz; rcases (mem_negRarelyVisitedEdges S z n ω).mp hz with ⟨hz0, hx⟩
      exact mem_filter.mpr ⟨(mem_rarelyVisitedEdgeSites S (z - 1) n ω).mpr hx, by omega⟩
    · intro x hx; rcases mem_filter.mp hx with ⟨hx_mem, hx0⟩
      refine ⟨x + 1, (mem_negRarelyVisitedEdges S (x + 1) n ω).mpr ⟨by omega, ?_⟩, by ring⟩
      simpa using (mem_rarelyVisitedEdgeSites S x n ω).mp hx_mem
  rw [hcard]; exact card_filter_add_card_filter_not (fun x : ℤ ↦ 0 ≤ x)

/-- `posRarelyVisitedEdgeCount` is bounded above by `rarelyVisitedEdgeCount`. -/
theorem posRarelyVisitedEdgeCount_le_rarelyVisitedEdgeCount (n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeCount S n ω ≤ rarelyVisitedEdgeCount S n ω := by
  have h := posRarelyVisitedEdgeCount_add_negRarelyVisitedEdgeCount S n ω; omega

/-- `negRarelyVisitedEdgeCount` is bounded above by `rarelyVisitedEdgeCount`. -/
theorem negRarelyVisitedEdgeCount_le_rarelyVisitedEdgeCount (n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeCount S n ω ≤ rarelyVisitedEdgeCount S n ω := by
  have h := posRarelyVisitedEdgeCount_add_negRarelyVisitedEdgeCount S n ω; omega

/-- `posRarelyVisitedEdgeCount` up to time `n` is at most `n`. -/
theorem posRarelyVisitedEdgeCount_le (n : ℕ) (ω : Ω) : posRarelyVisitedEdgeCount S n ω ≤ n :=
  (posRarelyVisitedEdgeCount_le_rarelyVisitedEdgeCount S n ω).trans
    (rarelyVisitedEdgeCount_le S n ω)

/-- `negRarelyVisitedEdgeCount` up to time `n` is at most `n`. -/
theorem negRarelyVisitedEdgeCount_le (n : ℕ) (ω : Ω) : negRarelyVisitedEdgeCount S n ω ≤ n :=
  (negRarelyVisitedEdgeCount_le_rarelyVisitedEdgeCount S n ω).trans
    (rarelyVisitedEdgeCount_le S n ω)

/-- Number `α_k(n)(ω)` of `k`-element subsets of `𝒜_n(ω)`. -/
@[expose] def rarelyVisitedEdgeSubsets (k n : ℕ) (ω : Ω) : ℕ :=
  ((rarelyVisitedEdges S n ω).powersetCard k).card

theorem rarelyVisitedEdgeSubsets_def (k n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeSubsets S k n ω = ((rarelyVisitedEdges S n ω).powersetCard k).card := by rfl

@[simp, grind =] theorem rarelyVisitedEdgeSubsets_eq_choose (k n : ℕ) (ω : Ω) :
    rarelyVisitedEdgeSubsets S k n ω = (rarelyVisitedEdgeCount S n ω).choose k :=
  card_powersetCard k (rarelyVisitedEdges S n ω)

/-- Number `α⁺_k(n)(ω)` of `k`-element subsets of `𝒜⁺_n(ω)`. -/
@[expose] def posRarelyVisitedEdgeSubsets (k n : ℕ) (ω : Ω) : ℕ :=
  ((posRarelyVisitedEdges S n ω).powersetCard k).card

theorem posRarelyVisitedEdgeSubsets_def (k n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeSubsets S k n ω = ((posRarelyVisitedEdges S n ω).powersetCard k).card := by
  rfl

@[simp, grind =] theorem posRarelyVisitedEdgeSubsets_eq_choose (k n : ℕ) (ω : Ω) :
    posRarelyVisitedEdgeSubsets S k n ω = (posRarelyVisitedEdgeCount S n ω).choose k :=
  card_powersetCard k (posRarelyVisitedEdges S n ω)

/-- Number `α⁻_k(n)(ω)` of `k`-element subsets of `𝒜⁻_n(ω)`. -/
@[expose] def negRarelyVisitedEdgeSubsets (k n : ℕ) (ω : Ω) : ℕ :=
  ((negRarelyVisitedEdges S n ω).powersetCard k).card

theorem negRarelyVisitedEdgeSubsets_def (k n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeSubsets S k n ω = ((negRarelyVisitedEdges S n ω).powersetCard k).card := by
  rfl

@[simp, grind =] theorem negRarelyVisitedEdgeSubsets_eq_choose (k n : ℕ) (ω : Ω) :
    negRarelyVisitedEdgeSubsets S k n ω = (negRarelyVisitedEdgeCount S n ω).choose k :=
  card_powersetCard k (negRarelyVisitedEdges S n ω)

/-- Strict interior bridge event `C₁(t) = {0 < S_l < S_t for all 0 < l < t}`. -/
@[expose] def eventC1 (t : ℕ) : Set Ω := {ω | ∀ l : ℕ, 0 < l → l < t → 0 < S l ω ∧ S l ω < S t ω}

theorem eventC1_def (t : ℕ) :
    eventC1 S t = {ω | ∀ l : ℕ, 0 < l → l < t → 0 < S l ω ∧ S l ω < S t ω} := by rfl

@[simp, grind =] theorem mem_eventC1 (t : ℕ) (ω : Ω) :
    ω ∈ eventC1 S t ↔ ∀ l : ℕ, 0 < l → l < t → 0 < S l ω ∧ S l ω < S t ω := by rfl

/-- Two-time strip event `C₂(r, t) = {S_r < S_l ≤ S_t for all r < l ≤ t}`. -/
@[expose] def eventC2Between (r t : ℕ) : Set Ω :=
  {ω | ∀ l : ℕ, r < l → l ≤ t → S r ω < S l ω ∧ S l ω ≤ S t ω}

theorem eventC2Between_def (r t : ℕ) :
    eventC2Between S r t = {ω | ∀ l : ℕ, r < l → l ≤ t → S r ω < S l ω ∧ S l ω ≤ S t ω} := by rfl

@[simp, grind =] theorem mem_eventC2Between (r t : ℕ) (ω : Ω) :
    ω ∈ eventC2Between S r t ↔ ∀ l : ℕ, r < l → l ≤ t → S r ω < S l ω ∧ S l ω ≤ S t ω := by rfl

/-- Origin-started strip event `C₂(t) = {0 < S_l ≤ S_t for all 0 < l ≤ t}`. -/
@[expose] def eventC2 (t : ℕ) : Set Ω := {ω | ∀ l : ℕ, 0 < l → l ≤ t → 0 < S l ω ∧ S l ω ≤ S t ω}

theorem eventC2_def (t : ℕ) :
    eventC2 S t = {ω | ∀ l : ℕ, 0 < l → l ≤ t → 0 < S l ω ∧ S l ω ≤ S t ω} := by rfl

@[simp, grind =] theorem mem_eventC2 (t : ℕ) (ω : Ω) :
    ω ∈ eventC2 S t ↔ ∀ l : ℕ, 0 < l → l ≤ t → 0 < S l ω ∧ S l ω ≤ S t ω := by rfl

/-- Running-maximum attainment event `D₁(t) = {S_l ≤ S_t for all 0 ≤ l ≤ t}`. -/
@[expose] def eventD1 (t : ℕ) : Set Ω := {ω | ∀ l : ℕ, l ≤ t → S l ω ≤ S t ω}

theorem eventD1_def (t : ℕ) : eventD1 S t = {ω | ∀ l : ℕ, l ≤ t → S l ω ≤ S t ω} := by rfl

@[simp, grind =] theorem mem_eventD1 (t : ℕ) (ω : Ω) :
    ω ∈ eventD1 S t ↔ ∀ l : ℕ, l ≤ t → S l ω ≤ S t ω := by rfl

/-- Post-time strict lower-barrier event `D₂(r, t) = {S_r < S_l for all r < l ≤ t}`. -/
@[expose] def eventD2 (r t : ℕ) : Set Ω := {ω | ∀ l : ℕ, r < l → l ≤ t → S r ω < S l ω}

theorem eventD2_def (r t : ℕ) : eventD2 S r t = {ω | ∀ l : ℕ, r < l → l ≤ t → S r ω < S l ω} := by
  rfl

@[simp, grind =] theorem mem_eventD2 (r t : ℕ) (ω : Ω) :
    ω ∈ eventD2 S r t ↔ ∀ l : ℕ, r < l → l ≤ t → S r ω < S l ω := by rfl

/-- Re-centering `eventC2Between S r (r + d)` as `eventC2` of `k ↦ S (r + k) - S r`. -/
theorem eventC2Between_add_eq_eventC2_shift (r d : ℕ) :
    eventC2Between S r (r + d) = eventC2 (fun k ω ↦ S (r + k) ω - S r ω) d := by
  ext ω; simp only [mem_eventC2Between, mem_eventC2]
  refine ⟨fun h k hk0 hkd ↦ ?_, fun h l hrl hlt ↦ ?_⟩
  · have hr := h (r + k) (by omega) (by omega); omega
  · have hr := h (l - r) (by omega) (by omega); rw [Nat.add_sub_of_le (le_of_lt hrl)] at hr; omega

/-- Re-centering `eventD2 S r (r + d)` as `eventD2 · 0 d` of `k ↦ S (r + k) - S r`. -/
theorem eventD2_add_eq_eventD2_shift (r d : ℕ) :
    eventD2 S r (r + d) = eventD2 (fun k ω ↦ S (r + k) ω - S r ω) 0 d := by
  ext ω; simp only [mem_eventD2]
  refine ⟨fun h k hk0 hkd ↦ ?_, fun h l hrl hlt ↦ ?_⟩
  · have hr := h (r + k) (by omega) (by omega); rw [Nat.add_zero, sub_self]; omega
  · have hr := h (l - r) (by omega) (by omega)
    rw [Nat.add_sub_of_le (le_of_lt hrl), Nat.add_zero, sub_self] at hr; omega

end ObservablesAndEvents

end Papers.arxiv_2310_16657
