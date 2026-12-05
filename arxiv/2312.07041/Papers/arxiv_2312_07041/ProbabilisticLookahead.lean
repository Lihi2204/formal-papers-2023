module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041, https://arxiv.org/abs/2312.07041v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_07041.NodesUsed
public import Papers.arxiv_2312_07041.DepthDistribution
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Probabilistic Lookahead Strong Branching on Pandora's MVB

This module formalizes the third part of Section 4.2 of Mexi, Shamsi,
Besançon, and Le Bodic (`arXiv:2312.07041v1`) on top of `Papers.arxiv_2312_07041.NodesUsed` and
`Papers.arxiv_2312_07041.DepthDistribution` under standard Lean axioms:

- **One-step depth recurrence & MVB size bridge**: `minKnownDepthNat_insert`,
  `exists_pos_of_one_le_minKnownDepthNat`, and `nodesUsedFormula_nextMinDepth_eq_sInf` linking
  `nextMinDepth` after revealing `jNew` to the minimum MVB node count at iteration `i + 1`.
- **Theorem 1**: `expectedNodesNextLaw`, `expectedNodesNextRV`, unconditional
  integrability (`integrable_nodesUsedFormula_nextMinDepth`), random-variable, prescribed-law, and
  `AssumptionA2` expectation identities, together with the conditioned-law, conditional-expectation
  (`P[| {ω | d*_i = dStar}]`), and set-integral `sInf` tree-size forms
  (`integral_sInf_nodesUsed_insert_of_hasLaw`, `integral_sInf_nodesUsed_insert_eq`,
  `setIntegral_sInf_nodesUsed_insert_eq`).
- **Probabilistic Lookahead stopping rule**: `ProbLookaheadStops`, expected-savings
  characterization (`probLookaheadStops_iff_expected_saving_le_two`), iteration independence
  (`probLookaheadStops_iff_zero`), unconditional stopping at `dStar = 1` or when `cdf μ gMax = 1`
  (covering `uniformMeasure` and `empiricalMeasureOfFintype`), continuation witnesses under
  `mixedParetoLaw`, `mixedExpLaw`, and `mixedLogNormalLaw`, and joint `Measure.pi` intended-domain
  non-vacuity witnesses (`exists_joint_theorem1_cond_nonvacuity` and
  `exists_joint_assumptionA0_assumptionA1_assumptionA2_not_probLookaheadStops`).

## Main declarations

- `minKnownDepthNat_insert`, `exists_pos_of_one_le_minKnownDepthNat`,
  `nodesUsedFormula_nextMinDepth_eq_sInf`
- `expectedNodesNextLaw`, `expectedNodesNextRV`,
  `expectedNodesNextRV_eq_expectedNodesNextLaw_of_hasLaw`
- `integrable_nodesUsedFormula_nextMinDepth`, `integral_nodesUsedFormula_nextMinDepth_eq`,
  `integral_nodesUsedFormula_nextMinDepth_of_hasLaw`,
  `integral_nodesUsedFormula_nextMinDepth_of_assumptionA2`,
  `integral_sInf_nodesUsed_insert_of_hasLaw`, `integral_sInf_nodesUsed_insert_eq`,
  `setIntegral_sInf_nodesUsed_insert_eq`
- `ProbLookaheadStops`, `expectedNodesNextLaw_sub_nodesUsedFormula`,
  `probLookaheadStops_iff_expected_saving_le_two`, `probLookaheadStops_iff_zero`,
  `expectedNodesNextLaw_one`, `probLookaheadStops_one`, `expectedNodesNextLaw_of_cdf_eq_one`,
  `probLookaheadStops_of_cdf_eq_one`, `probLookaheadStops_uniformMeasure`,
  `probLookaheadStops_empiricalMeasureOfFintype`
- `exists_not_probLookaheadStops_mixedParetoLaw`, `exists_not_probLookaheadStops_mixedExpLaw`,
  `exists_not_probLookaheadStops_mixedLogNormalLaw`,
  `exists_joint_assumptionA0_assumptionA1_assumptionA2_not_probLookaheadStops`,
  `exists_joint_theorem1_cond_nonvacuity`

## Source correspondence

Corresponds to `arXiv:2312.07041v1` (`dynamiclookahead.tex`),
Section 4.2:
- Depth update `d^*_{i+1}` on revealing a new variable: `minKnownDepthNat_insert`.
- Theorem 1: `expectedNodesNextLaw`, `expectedNodesNextRV`,
  `integral_nodesUsedFormula_nextMinDepth_of_assumptionA2`,
  `integral_sInf_nodesUsed_insert_of_hasLaw`, `integral_sInf_nodesUsed_insert_eq`,
  `setIntegral_sInf_nodesUsed_insert_eq`.
- Probabilistic Lookahead stopping criterion and Section 5 link (`cdf μ gMax = 1` vs unbounded
  upper tail): `ProbLookaheadStops`, `probLookaheadStops_iff_expected_saving_le_two`,
  `probLookaheadStops_of_cdf_eq_one`, `exists_not_probLookaheadStops_mixedParetoLaw`,
  `exists_not_probLookaheadStops_mixedExpLaw`, `exists_not_probLookaheadStops_mixedLogNormalLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

/-! ### Step-Transition Depth Recurrence and MVB Size Bridge -/

section TransitionBridge

/-- Step-transition recurrence for `minKnownDepthNat` upon revealing a new variable `jNew`. -/
theorem minKnownDepthNat_insert {V : Type*} {l r : V → ℝ} {G : ℝ} {S : Set V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) (jNew : V) :
    minKnownDepthNat l r G (insert jNew S) =
      nextMinDepth G (minKnownDepthNat l r G S) (geomMeanGain l r jNew) := by
  rw [minKnownDepthNat_def, minKnownSymDepth_insert, min_comm, ← coe_minKnownDepthNat_eq hpos,
    ← coe_nextMinDepth_eq, ENat.toNat_natCast]

/-- For `0 < G`, if `1 ≤ minKnownDepthNat l r G S`, then `S` contains a variable with strictly
positive geometric mean dual gain (since `minKnownSymDepth = ⊤` maps to `.toNat = 0`). -/
theorem exists_pos_of_one_le_minKnownDepthNat {V : Type*} {l r : V → ℝ} {G : ℝ} {S : Set V}
    (hG : 0 < G) (hd : 1 ≤ minKnownDepthNat l r G S) :
    ∃ j ∈ S, 0 < geomMeanGain l r j := by
  by_contra hnot
  push Not at hnot
  have hsym : minKnownSymDepth l r G S = ⊤ := by
    rw [minKnownSymDepth_def]
    exact le_antisymm le_top (le_iInf₂ fun j hj ↦ (svbSymDepth_of_gain_nonpos hG (hnot j hj)).ge)
  have h0 : minKnownDepthNat l r G S = 0 := by rw [minKnownDepthNat_def, hsym]; rfl
  omega

/-- Under Assumptions A0 and A1 on `insert jNew S`, `0 ≤ G`, and a positive-gain variable in `S`,
`nodesUsedFormula` applied to `nextMinDepth` after `i + 1` SB iterations equals the exact minimum
total node count over MVB trees using variables in `insert jNew S`. -/
theorem nodesUsedFormula_nextMinDepth_eq_sInf {V : Type*} {l r : V → ℝ} {G : ℝ} {S : Set V}
    {jNew : V} (i : ℕ) (h0 : AssumptionA0 l r G (insert jNew S))
    (h1 : AssumptionA1 l r G (insert jNew S)) (hG : 0 ≤ G)
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    nodesUsedFormula (nextMinDepth G (minKnownDepthNat l r G S) (geomMeanGain l r jNew)) (i + 1) =
      sInf {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ insert jNew S ∧
        T.ClosesGap l r G ∧ k = T.nodeCount + 2 * (i + 1)} := by
  obtain ⟨j₀, hj₀S, hj₀pos⟩ := hpos
  rw [← minKnownDepthNat_insert ⟨j₀, hj₀S, hj₀pos⟩ jNew]
  exact (sInf_nodesUsed_eq_nodesUsedFormula (i + 1) h0 h1 hG
    ⟨j₀, Set.mem_insert_of_mem jNew hj₀S, hj₀pos⟩).symm

end TransitionBridge

/-! ### Theorem 1 (`eq:sb`) and Probabilistic Lookahead Stopping Criterion -/

section Theorem1AndStopping

/-- Expected total nodes used after one more strong-branching iteration (`i + 1`), evaluated with
respect to a dual gain distribution `μ`. -/
def expectedNodesNextLaw (μ : Measure ℝ) (G : ℝ) (dStar i : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbLaw μ G dStar d) +
    2 * ((i + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `expectedNodesNextLaw`. -/
theorem expectedNodesNextLaw_def (μ : Measure ℝ) (G : ℝ) (dStar i : ℕ) :
    expectedNodesNextLaw μ G dStar i =
      (∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbLaw μ G dStar d) +
        2 * ((i + 1 : ℕ) : ℝ) := by
  rfl

/-- Expected total nodes used after one more strong-branching iteration (`i + 1`), evaluated on a
random variable `gNew` under measure `P`. -/
def expectedNodesNextRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (gNew : Ω → ℝ)
    (G : ℝ) (dStar i : ℕ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbRV P gNew G dStar d) +
    2 * ((i + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `expectedNodesNextRV`. -/
theorem expectedNodesNextRV_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (gNew : Ω → ℝ)
    (G : ℝ) (dStar i : ℕ) :
    expectedNodesNextRV P gNew G dStar i =
      (∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbRV P gNew G dStar d) +
        2 * ((i + 1 : ℕ) : ℝ) := by
  rfl

/-- On the identity random variable `id : ℝ → ℝ`, `expectedNodesNextRV` equals
`expectedNodesNextLaw`. -/
@[simp, grind =]
theorem expectedNodesNextRV_id (μ : Measure ℝ) (G : ℝ) (dStar i : ℕ) :
    expectedNodesNextRV μ id G dStar i = expectedNodesNextLaw μ G dStar i := by
  simp only [expectedNodesNextRV_def, expectedNodesNextLaw_def, depthProbRV_id]

/-- Whenever `gNew` has law `μ` under `P`, `expectedNodesNextRV P gNew G dStar i` equals
`expectedNodesNextLaw μ G dStar i`. -/
theorem expectedNodesNextRV_eq_expectedNodesNextLaw_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gNew : Ω → ℝ} {μ : Measure ℝ} (h : HasLaw gNew μ P)
    (G : ℝ) (dStar i : ℕ) :
    expectedNodesNextRV P gNew G dStar i = expectedNodesNextLaw μ G dStar i := by
  rw [expectedNodesNextRV_def, expectedNodesNextLaw_def]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by rw [depthProbRV_eq_depthProbLaw_of_hasLaw h]

/-- Unconditional integrability of
`ω ↦ (nodesUsedFormula (nextMinDepth G dStar (gNew ω)) (i + 1) : ℝ)` under any probability measure
`P` and `AEMeasurable` gain `gNew`. -/
theorem integrable_nodesUsedFormula_nextMinDepth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {gNew : Ω → ℝ} (hg : AEMeasurable gNew P) (G : ℝ) (dStar i : ℕ) :
    Integrable (fun ω ↦ (nodesUsedFormula (nextMinDepth G dStar (gNew ω)) (i + 1) : ℝ)) P := by
  have hmeas_nat : AEMeasurable (fun ω ↦ nextMinDepth G dStar (gNew ω)) P :=
    (measurable_nextMinDepth G dStar).comp_aemeasurable hg
  have hae : AEStronglyMeasurable
      (fun ω ↦ (nodesUsedFormula (nextMinDepth G dStar (gNew ω)) (i + 1) : ℝ)) P :=
    (Measurable.of_discrete (f := fun d : ℕ ↦ (nodesUsedFormula d (i + 1) : ℝ))).comp_aemeasurable
      hmeas_nat |>.aestronglyMeasurable
  refine Integrable.of_bound hae (nodesUsedFormula dStar (i + 1) : ℝ) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
  exact nodesUsedFormula_mono_depth (nextMinDepth_le G dStar (gNew ω)) (i + 1)

/-- Expected total nodes used after one more strong-branching iteration (random variable form): for
any probability measure `P`, `AEMeasurable` gain `gNew`, `0 < G`, and `1 ≤ dStar`, the expected
value of `nodesUsedFormula` after one more SB iteration equals
`expectedNodesNextRV P gNew G dStar i`. -/
theorem integral_nodesUsedFormula_nextMinDepth_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {gNew : Ω → ℝ} (hg : AEMeasurable gNew P) {G : ℝ} (hG : 0 < G)
    {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ) :
    (∫ ω, (nodesUsedFormula (nextMinDepth G dStar (gNew ω)) (i + 1) : ℝ) ∂P) =
      expectedNodesNextRV P gNew G dStar i := by
  let g' : Ω → ℝ := hg.mk gNew
  have hge : gNew =ᵐ[P] g' := hg.ae_eq_mk
  have hg' : Measurable g' := hg.measurable_mk
  have hmeas : ∀ d : ℕ, MeasurableSet {ω : Ω | nextMinDepth G dStar (g' ω) = d} := fun d ↦
    ((measurable_nextMinDepth G dStar).comp hg') (MeasurableSet.singleton d)
  have hint_ind : ∀ d : ℕ, Integrable
      (Set.indicator {ω : Ω | nextMinDepth G dStar (g' ω) = d}
        (fun _ ↦ ((2 ^ (d + 1) - 1 : ℕ) : ℝ))) P := fun d ↦
    (integrable_const _).indicator (hmeas d)
  have hpoint : ∀ ω : Ω,
      (nodesUsedFormula (nextMinDepth G dStar (g' ω)) (i + 1) : ℝ) =
        (∑ d ∈ Finset.Icc 1 dStar,
          Set.indicator {ω' : Ω | nextMinDepth G dStar (g' ω') = d}
            (fun _ ↦ ((2 ^ (d + 1) - 1 : ℕ) : ℝ)) ω) +
          2 * ((i + 1 : ℕ) : ℝ) := fun ω ↦ by
    rw [nodesUsedFormula_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    have hmem := nextMinDepth_mem_Icc hG hd (g' ω)
    rw [Finset.sum_eq_single (nextMinDepth G dStar (g' ω))]
    · simp
    · intro d _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro habs
      exact absurd hmem habs
  have hcongr :
      (∫ ω, (nodesUsedFormula (nextMinDepth G dStar (gNew ω)) (i + 1) : ℝ) ∂P) =
        ∫ ω, (nodesUsedFormula (nextMinDepth G dStar (g' ω)) (i + 1) : ℝ) ∂P :=
    integral_congr_ae (hge.mono fun ω hω ↦ by simp [hω])
  have hint_sum : Integrable
      (fun ω ↦ ∑ d ∈ Finset.Icc 1 dStar,
        Set.indicator {ω' : Ω | nextMinDepth G dStar (g' ω') = d}
          (fun _ ↦ ((2 ^ (d + 1) - 1 : ℕ) : ℝ)) ω) P :=
    integrable_finsetSum _ fun d _ ↦ hint_ind d
  rw [hcongr]
  simp_rw [hpoint]
  rw [integral_add hint_sum (integrable_const _), integral_finsetSum _ fun d _ ↦ hint_ind d,
    integral_const, probReal_univ, one_smul, expectedNodesNextRV_def]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_indicator_const _ (hmeas d), smul_eq_mul, mul_comm, depthProbRV_def]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [hge] with ω hω
  simp [hω]

/-- Expected total nodes used after one more strong-branching iteration (prescribed-law form): when
`gNew` has distribution `μ` under `P`, the expected nodes used equal
`expectedNodesNextLaw μ G dStar i`. -/
theorem integral_nodesUsedFormula_nextMinDepth_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {gNew : Ω → ℝ} {μ : Measure ℝ} (hLaw : HasLaw gNew μ P)
    [IsProbabilityMeasure P] {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ) :
    (∫ ω, (nodesUsedFormula (nextMinDepth G dStar (gNew ω)) (i + 1) : ℝ) ∂P) =
      expectedNodesNextLaw μ G dStar i := by
  rw [integral_nodesUsedFormula_nextMinDepth_eq P hLaw.aemeasurable hG hd i,
    expectedNodesNextRV_eq_expectedNodesNextLaw_of_hasLaw hLaw]

/-- Expected total nodes used after one more strong-branching iteration (multi-variable
`AssumptionA2` form): under `AssumptionA2 L R P μ`, evaluating a fresh candidate `jNew : V` gives
expected node count `expectedNodesNextLaw μ G dStar i`. -/
theorem integral_nodesUsedFormula_nextMinDepth_of_assumptionA2 {V Ω : Type*} [MeasurableSpace Ω]
    {L R : V → Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} (hA2 : AssumptionA2 L R P μ)
    [IsProbabilityMeasure P] {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ)
    (jNew : V) :
    (∫ ω, (nodesUsedFormula
      (nextMinDepth G dStar (geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) jNew)) (i + 1) : ℝ)
      ∂P) = expectedNodesNextLaw μ G dStar i :=
  integral_nodesUsedFormula_nextMinDepth_of_hasLaw (assumptionA2_iff.mp hA2 jNew) hG hd i

private lemma hasLaw_cond_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} {X : Ω → α} {μ : Measure ℝ}
    (hLaw : HasLaw g μ P) (hIndep : g ⟂ᵢ[P] X) {s : Set α} (hs : MeasurableSet s)
    (hPE : P (X ⁻¹' s) ≠ 0) :
    HasLaw g μ (P[| X ⁻¹' s]) := by
  have hg_cond : AEMeasurable g (P[| X ⁻¹' s]) :=
    hLaw.aemeasurable.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  refine ⟨hg_cond, Measure.ext fun B hB ↦ ?_⟩
  let g' : Ω → ℝ := hLaw.aemeasurable.mk g
  have hgg' : g =ᵐ[P] g' := hLaw.aemeasurable.ae_eq_mk
  have hg'm : Measurable g' := hLaw.aemeasurable.measurable_mk
  have hgg'_cond : g =ᵐ[P[| X ⁻¹' s]] g' := ProbabilityTheory.cond_absolutelyContinuous hgg'
  have hIndep' : g' ⟂ᵢ[P] X := hIndep.congr hgg' .rfl
  rw [Measure.map_congr hgg'_cond, Measure.map_apply hg'm hB,
    ProbabilityTheory.cond_apply' (hg'm hB), Set.inter_comm,
    hIndep'.measure_inter_preimage_eq_mul B s hB hs, mul_comm (P (g' ⁻¹' B)), ← mul_assoc,
    ENNReal.inv_mul_cancel hPE (measure_ne_top P _), one_mul, ← Measure.map_apply hg'm hB,
    ← Measure.map_congr hgg', hLaw.map_eq]

/-- Conditioned-space form of Theorem 1: under any probability measure `P` where
the newly sampled candidate `jNew` has law `μ` and `minKnownDepthNat ... G S = dStar` (`dStar ≥ 1`)
almost everywhere, the expected minimum MVB node count after revealing `jNew` equals
`expectedNodesNextLaw μ G dStar i`. -/
theorem integral_sInf_nodesUsed_insert_of_hasLaw {V Ω : Type*} [MeasurableSpace Ω]
    {L R : V → Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure P]
    {S : Set V} {jNew : V} {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ)
    (hLawNew : HasLaw (fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) jNew) μ P)
    (hA0 : ∀ᵐ ω ∂P, AssumptionA0 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S))
    (hA1 : ∀ᵐ ω ∂P, AssumptionA1 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S))
    (hmin : ∀ᵐ ω ∂P, minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar) :
    (∫ ω, ((sInf {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ insert jNew S ∧
      T.ClosesGap (fun v ↦ L v ω) (fun v ↦ R v ω) G ∧
      k = T.nodeCount + 2 * (i + 1)} : ℕ) : ℝ) ∂P) = expectedNodesNextLaw μ G dStar i := by
  have hae :
      (fun ω ↦ ((sInf {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ insert jNew S ∧
        T.ClosesGap (fun v ↦ L v ω) (fun v ↦ R v ω) G ∧
        k = T.nodeCount + 2 * (i + 1)} : ℕ) : ℝ)) =ᵐ[P]
      (fun ω ↦ (nodesUsedFormula
        (nextMinDepth G dStar (geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) jNew))
        (i + 1) : ℝ)) := by
    filter_upwards [hA0, hA1, hmin] with ω h0ω h1ω hminω
    have hposω : ∃ j ∈ S, 0 < geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) j :=
      exists_pos_of_one_le_minKnownDepthNat hG (hminω ▸ hd)
    rw [← nodesUsedFormula_nextMinDepth_eq_sInf i h0ω h1ω hG.le hposω, hminω]
  rw [integral_congr_ae hae]
  exact integral_nodesUsedFormula_nextMinDepth_of_hasLaw hLawNew hG hd i

/-- Minimum MVB expected node count after revealing `jNew` (`\label{eq:sb}`, conditional on
`d*_i = dStar`): on an ambient probability space `P` satisfying `AssumptionA2 L R P μ` where the
gain of `jNew` is independent of `d*_i = minKnownDepthNat ... G S`, if `E = {ω | d*_i(ω) = dStar}`
(`dStar ≥ 1`) is null-measurable with `P E ≠ 0`, then the conditional expectation on `P[| E]`
equals `expectedNodesNextLaw μ G dStar i`. -/
theorem integral_sInf_nodesUsed_insert_eq {V Ω : Type*} [MeasurableSpace Ω]
    {L R : V → Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure P]
    {S : Set V} {jNew : V} {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ)
    (hA2 : AssumptionA2 L R P μ)
    (hIndep : (fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) jNew) ⟂ᵢ[P]
      (fun ω ↦ minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S))
    (hEm : NullMeasurableSet
      {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar} P)
    (hE : P {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar} ≠ 0)
    (hA0 : ∀ᵐ ω ∂P, AssumptionA0 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S))
    (hA1 : ∀ᵐ ω ∂P, AssumptionA1 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S)) :
    (∫ ω, ((sInf {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ insert jNew S ∧
      T.ClosesGap (fun v ↦ L v ω) (fun v ↦ R v ω) G ∧
      k = T.nodeCount + 2 * (i + 1)} : ℕ) : ℝ)
      ∂P[| {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar}]) =
      expectedNodesNextLaw μ G dStar i := by
  have _ : IsProbabilityMeasure
      (P[| {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hE
  have hLawCond := hasLaw_cond_of_indepFun (assumptionA2_iff.mp hA2 jNew) hIndep
    (MeasurableSet.singleton dStar) hE
  exact integral_sInf_nodesUsed_insert_of_hasLaw hG hd i hLawCond
    (ProbabilityTheory.cond_absolutelyContinuous hA0)
    (ProbabilityTheory.cond_absolutelyContinuous hA1)
    (ProbabilityTheory.ae_cond_mem₀ hEm)

/-- Set-integral form of Theorem 1 on the depth-`dStar` event
`E = {ω | minKnownDepthNat ... G S = dStar}`:
`∫ ω in E, (sInf ... : ℝ) ∂P = P.real E * expectedNodesNextLaw μ G dStar i`. -/
theorem setIntegral_sInf_nodesUsed_insert_eq {V Ω : Type*} [MeasurableSpace Ω]
    {L R : V → Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure P]
    {S : Set V} {jNew : V} {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ)
    (hA2 : AssumptionA2 L R P μ)
    (hIndep : (fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) jNew) ⟂ᵢ[P]
      (fun ω ↦ minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S))
    (hEm : NullMeasurableSet
      {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar} P)
    (hA0 : ∀ᵐ ω ∂P, AssumptionA0 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S))
    (hA1 : ∀ᵐ ω ∂P, AssumptionA1 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S)) :
    (∫ ω in {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar},
      ((sInf {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ insert jNew S ∧
        T.ClosesGap (fun v ↦ L v ω) (fun v ↦ R v ω) G ∧
        k = T.nodeCount + 2 * (i + 1)} : ℕ) : ℝ) ∂P) =
      P.real {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar} *
        expectedNodesNextLaw μ G dStar i := by
  set E := {ω : Ω | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar}
  by_cases hE : P E = 0
  · simp [Measure.restrict_eq_zero.mpr hE, measureReal_def, hE]
  · have hcond := integral_sInf_nodesUsed_insert_eq hG hd i hA2 hIndep hEm hE hA0 hA1
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul] at hcond
    have hEpos : P.real E ≠ 0 := (ENNReal.toReal_pos hE (measure_ne_top P E)).ne'
    have hmul := congr_arg (P.real E * ·) hcond
    rwa [← mul_assoc, mul_inv_cancel₀ hEpos, one_mul] at hmul

/-- Probabilistic Lookahead strong-branching stopping criterion: stop strong branching at iteration
`i` (with current minimum depth `dStar`) when
`nodesUsedFormula dStar i ≤ expectedNodesNextLaw μ G dStar i`. -/
def ProbLookaheadStops (μ : Measure ℝ) (G : ℝ) (dStar i : ℕ) : Prop :=
  (nodesUsedFormula dStar i : ℝ) ≤ expectedNodesNextLaw μ G dStar i

/-- Definitional unfolding of `ProbLookaheadStops`. -/
theorem probLookaheadStops_def (μ : Measure ℝ) (G : ℝ) (dStar i : ℕ) :
    ProbLookaheadStops μ G dStar i =
      ((nodesUsedFormula dStar i : ℝ) ≤ expectedNodesNextLaw μ G dStar i) := by rfl

/-- Equivalence characterization of `ProbLookaheadStops`. -/
@[simp, grind =] theorem probLookaheadStops_iff {μ : Measure ℝ} {G : ℝ} {dStar i : ℕ} :
    ProbLookaheadStops μ G dStar i ↔
      (nodesUsedFormula dStar i : ℝ) ≤ expectedNodesNextLaw μ G dStar i := Iff.rfl

/-- Exact decomposition of the expected one-step node change `E[t_{i+1}(G)] - t_i(G)` into the
SB restart cost `2` minus the expected tree-size reduction over depths `d ∈ [1, dStar)`. -/
theorem expectedNodesNextLaw_sub_nodesUsedFormula (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ) :
    expectedNodesNextLaw μ G dStar i - (nodesUsedFormula dStar i : ℝ) =
      2 - ∑ d ∈ Finset.Ico 1 dStar,
        ((2 ^ (dStar + 1) - 2 ^ (d + 1) : ℕ) : ℝ) * depthProbLaw μ G dStar d := by
  have hsum1 := sum_depthProbLaw_eq_one μ hG hd
  have hcur : (nodesUsedFormula dStar i : ℝ) = ((2 ^ (dStar + 1) - 1 : ℕ) : ℝ) + 2 * (i : ℝ) := by
    rw [nodesUsedFormula_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hnext : expectedNodesNextLaw μ G dStar i =
      (∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbLaw μ G dStar d) +
        2 * (i : ℝ) + 2 := by rw [expectedNodesNextLaw_def, Nat.cast_add, Nat.cast_one]; ring
  have hscale : ((2 ^ (dStar + 1) - 1 : ℕ) : ℝ) =
      ∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (dStar + 1) - 1 : ℕ) : ℝ) * depthProbLaw μ G dStar d := by
    rw [← Finset.mul_sum, hsum1, mul_one]
  have hdiff : expectedNodesNextLaw μ G dStar i - (nodesUsedFormula dStar i : ℝ) =
      2 - ∑ d ∈ Finset.Icc 1 dStar,
        (((2 ^ (dStar + 1) - 1 : ℕ) : ℝ) - ((2 ^ (d + 1) - 1 : ℕ) : ℝ)) *
          depthProbLaw μ G dStar d := by
    rw [hnext, hcur]
    have hsub : (∑ d ∈ Finset.Icc 1 dStar,
        ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbLaw μ G dStar d) + 2 * (i : ℝ) + 2 -
        (((2 ^ (dStar + 1) - 1 : ℕ) : ℝ) + 2 * (i : ℝ)) =
      2 - (((2 ^ (dStar + 1) - 1 : ℕ) : ℝ) -
        ∑ d ∈ Finset.Icc 1 dStar, ((2 ^ (d + 1) - 1 : ℕ) : ℝ) * depthProbLaw μ G dStar d) := by
      ring
    rw [hsub]; nth_rw 1 [hscale]; rw [← Finset.sum_sub_distrib]; congr 2; ext d; ring
  rw [hdiff, ← Finset.insert_right_Ico hd, Finset.sum_insert Finset.right_notMem_Ico]
  simp only [sub_self, zero_mul, zero_add]; congr 1
  refine Finset.sum_congr rfl fun d hdmem ↦ ?_
  rw [Finset.mem_Ico] at hdmem
  have hpow_le : 2 ^ (d + 1) ≤ 2 ^ (dStar + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hpow2 : 1 ≤ 2 ^ (dStar + 1) := Nat.one_le_two_pow
  have hnat : (2 ^ (dStar + 1) - 1) - (2 ^ (d + 1) - 1) = 2 ^ (dStar + 1) - 2 ^ (d + 1) := by
    omega
  rw [← Nat.cast_sub (R := ℝ) (by omega), hnat]

/-- **Expected savings characterization**: for `[IsProbabilityMeasure μ]`, `0 < G`, and
`1 ≤ dStar`, `ProbLookaheadStops μ G dStar i` holds if and only if the expected tree-size reduction
over `d < dStar` is at most `2` (the node cost of one SB restart). -/
theorem probLookaheadStops_iff_expected_saving_le_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G : ℝ} (hG : 0 < G) {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ) :
    ProbLookaheadStops μ G dStar i ↔
      (∑ d ∈ Finset.Ico 1 dStar,
        ((2 ^ (dStar + 1) - 2 ^ (d + 1) : ℕ) : ℝ) * depthProbLaw μ G dStar d) ≤ 2 := by
  rw [probLookaheadStops_iff, ← sub_nonneg,
    expectedNodesNextLaw_sub_nodesUsedFormula μ hG hd i, sub_nonneg]

/-- **Iteration-independence of Probabilistic Lookahead stopping**: under `0 < G` and `1 ≤ dStar`,
stopping at iteration `i` is equivalent to stopping at iteration `0`. -/
theorem probLookaheadStops_iff_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] {G : ℝ} (hG : 0 < G)
    {dStar : ℕ} (hd : 1 ≤ dStar) (i : ℕ) :
    ProbLookaheadStops μ G dStar i ↔ ProbLookaheadStops μ G dStar 0 := by
  rw [probLookaheadStops_iff_expected_saving_le_two μ hG hd i,
    probLookaheadStops_iff_expected_saving_le_two μ hG hd 0]

/-- When `dStar = 1` and `0 < G`, `expectedNodesNextLaw μ G 1 i = (nodesUsedFormula 1 i : ℝ) + 2`.
-/
theorem expectedNodesNextLaw_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {G : ℝ} (hG : 0 < G)
    (i : ℕ) :
    expectedNodesNextLaw μ G 1 i = (nodesUsedFormula 1 i : ℝ) + 2 := by
  have h := expectedNodesNextLaw_sub_nodesUsedFormula μ hG le_rfl i
  simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at h
  linarith

/-- When `dStar = 1` and `0 < G`, Probabilistic Lookahead unconditionally stops SB. -/
theorem probLookaheadStops_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {G : ℝ} (hG : 0 < G)
    (i : ℕ) :
    ProbLookaheadStops μ G 1 i := by
  rw [probLookaheadStops_iff, expectedNodesNextLaw_one μ hG i]
  linarith

/-- Whenever `cdf μ gMax = 1` for `0 < gMax` and `0 < G`, setting `dStar := svbDepthNat G gMax`
assigns zero probability to every improvement `d < dStar`, so
`expectedNodesNextLaw μ G (svbDepthNat G gMax) i` equals
`(nodesUsedFormula (svbDepthNat G gMax) i : ℝ) + 2`. -/
theorem expectedNodesNextLaw_of_cdf_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G gMax : ℝ} (hG : 0 < G) (hgMax : 0 < gMax) (hcdf : cdf μ gMax = 1) (i : ℕ) :
    expectedNodesNextLaw μ G (svbDepthNat G gMax) i =
      (nodesUsedFormula (svbDepthNat G gMax) i : ℝ) + 2 := by
  let dStar := svbDepthNat G gMax
  have hd : 1 ≤ dStar := one_le_svbDepthNat hG hgMax
  have htail : μ.real (Set.Ioi gMax) = 0 := by
    rw [μ.measureReal_Ioi_eq_one_sub_cdf gMax, hcdf, sub_self]
  have hp0 : ∀ d ∈ Finset.Ico 1 dStar, depthProbLaw μ G dStar d = 0 := fun d hdmem ↦ by
    rw [Finset.mem_Ico] at hdmem
    have hnot : ¬ (dStar ≤ d) := by omega
    have hlt_gain : gMax < G / (d : ℝ) := by
      rw [← not_le]
      intro hge
      exact hnot ((svbDepthNat_le_iff hgMax hdmem.1).mpr hge)
    have hsub : {y : ℝ | nextMinDepth G dStar y = d} ⊆ Set.Ioi gMax := fun y hy ↦ by
      have hle : nextMinDepth G dStar y ≤ d := by
        change nextMinDepth G dStar y = d at hy
        omega
      exact hlt_gain.trans_le ((nextMinDepth_le_iff_of_lt hG hdmem.1 hdmem.2 y).mp hle)
    refine le_antisymm ?_ (depthProbLaw_nonneg μ G dStar d)
    rw [depthProbLaw_def, ← htail]
    exact measureReal_mono hsub
  have hdiff := expectedNodesNextLaw_sub_nodesUsedFormula μ hG hd i
  have hzero : ∑ d ∈ Finset.Ico 1 dStar,
      ((2 ^ (dStar + 1) - 2 ^ (d + 1) : ℕ) : ℝ) * depthProbLaw μ G dStar d = 0 :=
    Finset.sum_eq_zero fun d hdmem ↦ by rw [hp0 d hdmem, mul_zero]
  change expectedNodesNextLaw μ G dStar i = (nodesUsedFormula dStar i : ℝ) + 2
  rw [hzero, sub_zero] at hdiff
  linarith

/-- Whenever `cdf μ gMax = 1` (zero tail mass above `gMax`), at depth `dStar := svbDepthNat G gMax`
Probabilistic Lookahead unconditionally stops SB and never explores further candidates. -/
theorem probLookaheadStops_of_cdf_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G gMax : ℝ} (hG : 0 < G) (hgMax : 0 < gMax) (hcdf : cdf μ gMax = 1) (i : ℕ) :
    ProbLookaheadStops μ G (svbDepthNat G gMax) i := by
  rw [probLookaheadStops_iff, expectedNodesNextLaw_of_cdf_eq_one μ hG hgMax hcdf i]
  linarith

/-- For the uniform distribution on `(0, gMax]`, Probabilistic Lookahead always stops at
`dStar := svbDepthNat G gMax`. -/
theorem probLookaheadStops_uniformMeasure {G gMax : ℝ} (hG : 0 < G) (hgMax : 0 < gMax) (i : ℕ) :
    ProbLookaheadStops (TauCeti.Probability.uniformMeasure 0 gMax) G (svbDepthNat G gMax) i := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 gMax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hgMax
  exact probLookaheadStops_of_cdf_eq_one (TauCeti.Probability.uniformMeasure 0 gMax) hG hgMax
    (cdf_uniformMeasure_zero_self hgMax) i

/-- For the empirical distribution of observed gains bounded above by `gMax`, Probabilistic
Lookahead always stops at `dStar := svbDepthNat G gMax`. -/
theorem probLookaheadStops_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    {sample : κ → ℝ} {G gMax : ℝ} (hG : 0 < G) (hgMax : 0 < gMax)
    (hsample : ∀ k, sample k ≤ gMax) (i : ℕ) :
    ProbLookaheadStops
      (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) G (svbDepthNat G gMax) i :=
  probLookaheadStops_of_cdf_eq_one
    (TauCeti.Probability.empiricalMeasureOfFintype sample : Measure ℝ) hG hgMax
    (cdf_empiricalMeasureOfFintype_eq_one_of_le hsample) i

private lemma expectedNodesNextLaw_lt_mixedPareto_half :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∀ i : ℕ, expectedNodesNextLaw (mixedParetoLaw 1 1 p₀) 4 4 i <
      (nodesUsedFormula 4 i : ℝ) := by
  intro p₀ i
  let μ : Measure ℝ := mixedParetoLaw 1 1 p₀
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_mixedParetoLaw zero_lt_one zero_lt_one p₀
  have _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hp1 : depthProbLaw μ 4 4 1 = 1 / 8 := by
    rw [depthProbLaw_mixedParetoLaw_one zero_lt_one zero_lt_one p₀ (by norm_num) (by omega),
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one 4]
    have hp₀ : (p₀ : ℝ) = 1 / 2 := rfl
    rw [hp₀, ite_eq_right (by norm_num : ¬ (4 : ℝ) < 1)]; norm_num
  have hterm : (7 / 2 : ℝ) ≤ ∑ d ∈ Finset.Ico 1 4,
      ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) * depthProbLaw μ 4 4 d := by
    have hsingle := Finset.single_le_sum
      (f := fun d ↦ ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) * depthProbLaw μ 4 4 d)
      (fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (depthProbLaw_nonneg _ _ _ _))
      (by simp : (1 : ℕ) ∈ Finset.Ico 1 4)
    have heval : ((2 ^ (4 + 1) - 2 ^ (1 + 1) : ℕ) : ℝ) * depthProbLaw μ 4 4 1 = 7 / 2 := by
      rw [hp1]; norm_num
    exact heval.symm.le.trans hsingle
  have hdiff := expectedNodesNextLaw_sub_nodesUsedFormula μ (by norm_num : (0 : ℝ) < 4)
    (by omega : 1 ≤ 4) i
  norm_num only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] at hterm hdiff ⊢
  linarith

/-- **Non-vacuity witness (Mixed Pareto continues SB)**: with `t = 1`, `r = 1`, `p₀ = 1 / 2`,
`G = 4`, and `dStar = 4`, `depthProbLaw (mixedParetoLaw 1 1 p₀) 4 4 1 = 1 / 8`, giving an expected
node saving of at least `28 / 8 = 7 / 2 > 2`, so strong branching continues for every iteration
index `i`. -/
theorem exists_not_probLookaheadStops_mixedParetoLaw :
    ∃ (t r : ℝ) (p₀ : unitInterval) (G : ℝ) (dStar : ℕ),
      0 < t ∧ 0 < r ∧ 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < G ∧ 1 ≤ dStar ∧
        ∀ i : ℕ, ¬ ProbLookaheadStops (mixedParetoLaw t r p₀) G dStar i ∧
          expectedNodesNextLaw (mixedParetoLaw t r p₀) G dStar i <
            (nodesUsedFormula dStar i : ℝ) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨1, 1, p₀, 4, 4, zero_lt_one, zero_lt_one, by norm_num [p₀], by norm_num [p₀],
    by norm_num, by omega, fun i ↦ ?_⟩
  have hlt := expectedNodesNextLaw_lt_mixedPareto_half i
  exact ⟨fun hstop ↦ hlt.not_ge (probLookaheadStops_iff.mp hstop), hlt⟩

/-- **Non-vacuity witness (Mixed Exponential continues SB)**: with `r = 1 / 10`, `p₀ = 1 / 2`,
`G = 4`, and `dStar = 4`, strong branching continues for every iteration index `i`. -/
theorem exists_not_probLookaheadStops_mixedExpLaw :
    ∃ (r : ℝ) (p₀ : unitInterval) (G : ℝ) (dStar : ℕ),
      0 < r ∧ 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < G ∧ 1 ≤ dStar ∧
        ∀ i : ℕ, ¬ ProbLookaheadStops (mixedExpLaw r p₀) G dStar i ∧
          expectedNodesNextLaw (mixedExpLaw r p₀) G dStar i <
            (nodesUsedFormula dStar i : ℝ) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨1 / 10, p₀, 4, 4, by norm_num, by norm_num [p₀], by norm_num [p₀],
    by norm_num, by omega, fun i ↦ ?_⟩
  have _ := isProbabilityMeasure_mixedExpLaw (by norm_num : (0 : ℝ) < 1 / 10) p₀
  have hp1 : (3 / 10 : ℝ) ≤ depthProbLaw (mixedExpLaw (1 / 10) p₀) 4 4 1 := by
    rw [depthProbLaw_mixedExpLaw_one (by norm_num) p₀ (by norm_num) (by omega)]
    have hp₀ : (p₀ : ℝ) = 1 / 2 := rfl
    have hexp : (3 / 5 : ℝ) ≤ Real.exp (-((1 / 10 : ℝ) * 4)) := by
      linarith [Real.add_one_le_exp (-((1 / 10 : ℝ) * 4))]
    rw [hp₀]; linarith
  have hterm : (42 / 5 : ℝ) ≤ ∑ d ∈ Finset.Ico 1 4,
      ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) * depthProbLaw (mixedExpLaw (1 / 10) p₀) 4 4 d := by
    have hsingle := Finset.single_le_sum
      (f := fun d ↦ ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedExpLaw (1 / 10) p₀) 4 4 d)
      (fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (depthProbLaw_nonneg _ _ _ _))
      (by simp : (1 : ℕ) ∈ Finset.Ico 1 4)
    have hmul : (42 / 5 : ℝ) ≤ ((2 ^ (4 + 1) - 2 ^ (1 + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedExpLaw (1 / 10) p₀) 4 4 1 := by
      have h28 : ((2 ^ (4 + 1) - 2 ^ (1 + 1) : ℕ) : ℝ) = 28 := by norm_num
      rw [h28]; linarith
    exact hmul.trans hsingle
  have hlt : expectedNodesNextLaw (mixedExpLaw (1 / 10) p₀) 4 4 i <
      (nodesUsedFormula 4 i : ℝ) := by
    have hdiff := expectedNodesNextLaw_sub_nodesUsedFormula (mixedExpLaw (1 / 10) p₀)
      (by norm_num : (0 : ℝ) < 4) (by omega : 1 ≤ 4) i
    linarith
  exact ⟨fun hstop ↦ hlt.not_ge (probLookaheadStops_iff.mp hstop), hlt⟩

/-- **Non-vacuity witness (Mixed Log-Normal continues SB)**: with `m = 0`, `v = 1`, `p₀ = 1 / 2`,
`G = 1`, and `dStar = 4`, `depthProbLaw (mixedLogNormalLaw 0 1 p₀) 1 4 1 = 1 / 4`, giving an
expected node saving of at least `28 / 4 = 7 > 2`, so strong branching continues for every
iteration index `i`. -/
theorem exists_not_probLookaheadStops_mixedLogNormalLaw :
    ∃ (m : ℝ) (v : ℝ≥0) (p₀ : unitInterval) (G : ℝ) (dStar : ℕ),
      v ≠ 0 ∧ 0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < G ∧ 1 ≤ dStar ∧
        ∀ i : ℕ, ¬ ProbLookaheadStops (mixedLogNormalLaw m v p₀) G dStar i ∧
          expectedNodesNextLaw (mixedLogNormalLaw m v p₀) G dStar i <
            (nodesUsedFormula dStar i : ℝ) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨0, 1, p₀, 1, 4, one_ne_zero, by norm_num [p₀], by norm_num [p₀],
    zero_lt_one, by omega, fun i ↦ ?_⟩
  have _ := isProbabilityMeasure_mixedLogNormalLaw 0 1 p₀
  have hp1 : depthProbLaw (mixedLogNormalLaw 0 1 p₀) 1 4 1 = 1 / 4 := by
    rw [depthProbLaw_mixedLogNormalLaw_one 0 one_ne_zero p₀ zero_lt_one (by omega)]
    have hp₀ : (p₀ : ℝ) = 1 / 2 := rfl
    simp [hp₀, Real.log_one, TauCeti.Real.erf_zero]; norm_num
  have hterm : (7 : ℝ) ≤ ∑ d ∈ Finset.Ico 1 4,
      ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedLogNormalLaw 0 1 p₀) 1 4 d := by
    have hsingle := Finset.single_le_sum
      (f := fun d ↦ ((2 ^ (4 + 1) - 2 ^ (d + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedLogNormalLaw 0 1 p₀) 1 4 d)
      (fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (depthProbLaw_nonneg _ _ _ _))
      (by simp : (1 : ℕ) ∈ Finset.Ico 1 4)
    have heval : ((2 ^ (4 + 1) - 2 ^ (1 + 1) : ℕ) : ℝ) *
        depthProbLaw (mixedLogNormalLaw 0 1 p₀) 1 4 1 = 7 := by rw [hp1]; norm_num
    exact heval.symm.le.trans hsingle
  have hlt : expectedNodesNextLaw (mixedLogNormalLaw 0 1 p₀) 1 4 i <
      (nodesUsedFormula 4 i : ℝ) := by
    have hdiff := expectedNodesNextLaw_sub_nodesUsedFormula (mixedLogNormalLaw 0 1 p₀)
      zero_lt_one (by omega : 1 ≤ 4) i
    norm_num only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub] at hterm hdiff ⊢
    linarith
  exact ⟨fun hstop ↦ hlt.not_ge (probLookaheadStops_iff.mp hstop), hlt⟩

private lemma pi_maxZero_assumptionA2 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    AssumptionA2 (fun j ω ↦ max 0 (ω j)) (fun j ω ↦ max 0 (ω j))
      (Measure.pi (fun _ : Fin 2 ↦ μ)) μ := by
  rw [assumptionA2_iff]
  intro j
  have heval : MeasurePreserving (Function.eval j) (Measure.pi (fun _ : Fin 2 ↦ μ)) μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ) j
  have hLawCoord : HasLaw (Function.eval j) μ (Measure.pi (fun _ : Fin 2 ↦ μ)) :=
    ⟨heval.measurable.aemeasurable, heval.map_eq⟩
  have haeNonneg : ∀ᵐ ω ∂Measure.pi (fun _ : Fin 2 ↦ μ), 0 ≤ ω j := by
    have hpre : Measure.pi (fun _ : Fin 2 ↦ μ) ((Function.eval j) ⁻¹' Set.Iio 0) = 0 := by
      rw [heval.measure_preimage measurableSet_Iio.nullMeasurableSet, h0]
    exact ae_iff.mpr (by simpa [Set.preimage, not_le] using hpre)
  refine hLawCoord.congr ?_
  filter_upwards [haeNonneg] with ω hω
  change geomMeanGain (fun v ↦ max 0 (ω v)) (fun v ↦ max 0 (ω v)) j = ω j
  rw [geomMeanGain_self (g := fun v ↦ max 0 (ω v)) (le_max_left 0 (ω j)), max_eq_right hω]

private lemma not_probLookaheadStops_mixedPareto_half :
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∀ i : ℕ, ¬ ProbLookaheadStops (mixedParetoLaw 1 1 p₀) 4 4 i := fun i hstop ↦
  (expectedNodesNextLaw_lt_mixedPareto_half i).not_ge (probLookaheadStops_iff.mp hstop)

/-- **Joint intended-domain non-vacuity witness**: on the product probability space
`Measure.pi (fun _ : Fin 2 ↦ mixedParetoLaw 1 1 p₀)` (`p₀ = 1 / 2`) with nonnegative dual gains
`L j ω = R j ω = max 0 (ω j)` and `G = 4`, Assumptions `A0`, `A1`, and `A2` hold simultaneously,
the expectation identity (`integral_nodesUsedFormula_nextMinDepth_of_assumptionA2`) applies, and
strong branching continues (`¬ ProbLookaheadStops`). -/
theorem exists_joint_assumptionA0_assumptionA1_assumptionA2_not_probLookaheadStops :
    ∃ (L R : Fin 2 → (Fin 2 → ℝ) → ℝ) (P : Measure (Fin 2 → ℝ)) (μ : Measure ℝ)
      (G : ℝ) (dStar : ℕ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ 0 < G ∧ 1 ≤ dStar ∧
      AssumptionA2 L R P μ ∧
      (∀ ω (S : Set (Fin 2)), AssumptionA0 (fun j ↦ L j ω) (fun j ↦ R j ω) G S) ∧
      (∀ ω (S : Set (Fin 2)), AssumptionA1 (fun j ↦ L j ω) (fun j ↦ R j ω) G S) ∧
      (∀ i : ℕ, ¬ ProbLookaheadStops μ G dStar i) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure ℝ := mixedParetoLaw 1 1 p₀
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_mixedParetoLaw zero_lt_one zero_lt_one p₀
  exact ⟨fun j ω ↦ max 0 (ω j), fun j ω ↦ max 0 (ω j), Measure.pi (fun _ : Fin 2 ↦ μ), μ, 4, 4,
    inferInstance, inferInstance, by norm_num, by omega,
    pi_maxZero_assumptionA2 (mixedParetoLaw_Iio_zero zero_lt_one 1 p₀),
    fun _ _ ↦ assumptionA0_symm_of_pos (by norm_num),
    fun _ _ ↦ assumptionA1_symm (fun j _ ↦ le_max_left 0 _),
    not_probLookaheadStops_mixedPareto_half⟩

/-- **Joint non-vacuity witness for conditional Theorem 1 (`integral_sInf_nodesUsed_insert_eq`)**:
on `Measure.pi (fun _ : Fin 2 ↦ mixedParetoLaw 1 1 (1 / 2))` with `G = 4`, `dStar = 4 ≥ 2`,
`S = {0}`, and `jNew = 1`, all hypotheses of `integral_sInf_nodesUsed_insert_eq` (`AssumptionA2`,
`IndepFun`, `NullMeasurableSet`, `P E ≠ 0`, `AssumptionA0`, `AssumptionA1`), the conditional-law
Theorem 1 conclusion on `P[| E]`, and `¬ ProbLookaheadStops` hold simultaneously. -/
theorem exists_joint_theorem1_cond_nonvacuity :
    ∃ (L R : Fin 2 → (Fin 2 → ℝ) → ℝ) (P : Measure (Fin 2 → ℝ)) (μ : Measure ℝ)
      (S : Set (Fin 2)) (jNew : Fin 2) (G : ℝ) (dStar : ℕ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧ 0 < G ∧ 2 ≤ dStar ∧
      AssumptionA2 L R P μ ∧
      ((fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) jNew) ⟂ᵢ[P]
        (fun ω ↦ minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S)) ∧
      NullMeasurableSet
        {ω : Fin 2 → ℝ | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar} P ∧
      P {ω : Fin 2 → ℝ | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar} ≠ 0 ∧
      (∀ ω, AssumptionA0 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S)) ∧
      (∀ ω, AssumptionA1 (fun v ↦ L v ω) (fun v ↦ R v ω) G (insert jNew S)) ∧
      (∀ i : ℕ,
        (∫ ω, ((sInf {k : ℕ | ∃ T : BranchingTree (Fin 2), T.branchVars ⊆ insert jNew S ∧
          T.ClosesGap (fun v ↦ L v ω) (fun v ↦ R v ω) G ∧
          k = T.nodeCount + 2 * (i + 1)} : ℕ) : ℝ)
          ∂P[| {ω : Fin 2 → ℝ |
            minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) G S = dStar}]) =
          expectedNodesNextLaw μ G dStar i ∧
        ¬ ProbLookaheadStops μ G dStar i) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure ℝ := mixedParetoLaw 1 1 p₀
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_mixedParetoLaw zero_lt_one zero_lt_one p₀
  have _ := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ μ)
  let L : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ max 0 (ω j)
  let R : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ max 0 (ω j)
  have hA2 := pi_maxZero_assumptionA2 (mixedParetoLaw_Iio_zero zero_lt_one 1 p₀)
  let φ : ℝ → ℝ := fun x ↦ max 0 x
  let ψ : ℝ → ℕ := fun x ↦ if 0 < x then Nat.ceil (4 / x) else 0
  have hψm : Measurable ψ := Measurable.ite measurableSet_Ioi
    ((Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h).comp (measurable_const.div measurable_id))
    measurable_const
  have hg1_eq : (fun ω : Fin 2 → ℝ ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) 1) =
      φ ∘ fun ω ↦ ω 1 := by ext ω; exact geomMeanGain_self (le_max_left 0 (ω 1))
  have hd_eq : (fun ω : Fin 2 → ℝ ↦ minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) 4 {0}) =
      ψ ∘ fun ω ↦ ω 0 := by
    ext ω
    rw [minKnownDepthNat_def, minKnownSymDepth_singleton,
      geomMeanGain_self (g := fun v ↦ max 0 (ω v)) (le_max_left 0 (ω 0))]
    by_cases hx : 0 < ω 0
    · dsimp [ψ]; rw [ite_eq_left hx, max_eq_right hx.le, svbSymDepth_of_pos (by norm_num) hx,
        ENat.toNat_natCast, svbDepthNat_def]
    · dsimp [ψ]; rw [ite_eq_right hx, max_eq_left (not_lt.mp hx),
        svbSymDepth_of_gain_nonpos (by norm_num) le_rfl]; rfl
  have hIndep : (fun ω : Fin 2 → ℝ ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) 1) ⟂ᵢ[P]
      (fun ω ↦ minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) 4 {0}) := by
    rw [hg1_eq, hd_eq]
    have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ)
      (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    exact (hi.indepFun (by decide : (1 : Fin 2) ≠ 0)).comp (measurable_const.max measurable_id) hψm
  let E : Set (Fin 2 → ℝ) :=
    {ω : Fin 2 → ℝ | minKnownDepthNat (fun v ↦ L v ω) (fun v ↦ R v ω) 4 {0} = 4}
  let E₀ : Set ℝ := {x : ℝ | ψ x = 4}
  have hE₀m : MeasurableSet E₀ := hψm (MeasurableSet.singleton 4)
  have hE_eq : E = (Function.eval 0) ⁻¹' E₀ := by
    ext ω; have h := congr_fun hd_eq ω
    simp only [E, E₀, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply] at h ⊢; rw [h]
  have hEm : NullMeasurableSet E P := by
    rw [hE_eq]; exact hE₀m.preimage (measurable_pi_apply 0) |>.nullMeasurableSet
  have hE : P E ≠ 0 := by
    rw [hE_eq, (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).measure_preimage
      hE₀m.nullMeasurableSet]
    have hsub : Set.Ioc (1 : ℝ) (5 / 4) ⊆ E₀ := fun x hx ↦ by
      have hx0 : 0 < x := by linarith [hx.1]
      dsimp [E₀, ψ]; rw [ite_eq_left hx0, Nat.ceil_eq_iff (by norm_num)]
      exact ⟨by rw [lt_div_iff₀ hx0]; norm_num; linarith [hx.2],
        by rw [div_le_iff₀ hx0]; norm_num; linarith [hx.1]⟩
    have hpos_real : 0 < μ.real (Set.Ioc (1 : ℝ) (5 / 4)) := by
      rw [μ.measureReal_Ioc_eq_cdf_sub (by norm_num : (1 : ℝ) ≤ 5 / 4),
        cdf_mixedParetoLaw_of_nonneg zero_lt_one zero_lt_one p₀ (by norm_num : (0 : ℝ) ≤ 5 / 4),
        cdf_mixedParetoLaw_of_nonneg zero_lt_one zero_lt_one p₀ (by norm_num : (0 : ℝ) ≤ 1)]
      have hp₀ : (p₀ : ℝ) = 1 / 2 := rfl
      rw [hp₀, ite_eq_right (by norm_num : ¬ (5 / 4 : ℝ) < 1),
        ite_eq_right (by norm_num : ¬ (1 : ℝ) < 1)]; norm_num
    exact fun h0 ↦ hpos_real.ne' (by simp [measureReal_def, measure_mono_null hsub h0])
  have hA0 : ∀ ω, AssumptionA0 (fun v ↦ L v ω) (fun v ↦ R v ω) 4 (insert 1 {0}) :=
    fun _ ↦ assumptionA0_symm_of_pos (by norm_num)
  have hA1 : ∀ ω, AssumptionA1 (fun v ↦ L v ω) (fun v ↦ R v ω) 4 (insert 1 {0}) :=
    fun _ ↦ assumptionA1_symm fun j _ ↦ le_max_left 0 _
  refine ⟨L, R, P, μ, {0}, 1, 4, 4, inferInstance, inferInstance, by norm_num, by omega, hA2,
    hIndep, hEm, hE, hA0, hA1, fun i ↦ ?_⟩
  exact ⟨integral_sInf_nodesUsed_insert_eq (by norm_num) (by omega) i hA2 hIndep hEm hE
      (ae_of_all P hA0) (ae_of_all P hA1),
    not_probLookaheadStops_mixedPareto_half i⟩

end Theorem1AndStopping

end Papers.arxiv_2312_07041
