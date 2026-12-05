module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2306_08791.SinglePrivateInfo
public import Papers.arxiv_2306_08791.WorstCaseConvex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples

This module formalizes concrete counterexamples for three statement discrepancies in
`main_v3.tex` (`arXiv:2306.08791v3`):

1. **Appendix B (`ThirdAppendix`, Eq. `eqn:def_strt_fun`, lines 1085–1100)**: defining the
   strategy function `P^A_k(x, z) = Pr{α^A = k | X = x, Z = z}` when `Pr{X = x, Z = z} > 0` and
   `0` otherwise (`pointMassStrategyFun`) causes `P^A_k` to vanish identically under continuous
   reward distributions while `probA` remains `1`.
2. **Lemma `lemma:push_back` (Section 4.2, lines 417–431)**: omitting convexity of the constraint
   set `C` allows a two-point set `C = {1, 3} ⊆ ℝ` with `ω x = x ^ 2` and `g x = 3 * x` to satisfy
   all stated hypotheses while violating the push-back inequality (`7 > 5`).
3. **Problem `(P5)` monotonicity sign slip (Appendix H.2, `main_v3.tex`, line 1507)**: the text
   asserts that `E[W_1 | F_{W_1}(W_1) ≥ 1 - p_1] p_1` is "non-increasing" in `p_1`, whereas for
   `W_0 ~ Unif[0, 1)` on `(CexSpace, cexMeasure)` (`cexW 0`) it increases from `0` at `p_1 = 0` to
   `1 / 2` at `p_1 = 1` (`condTailMass_not_antitoneOn_cex`).

## Main declarations

- `Papers.«arxiv-2306.08791».pointMassStrategyFun`,
  `Papers.«arxiv-2306.08791».pointMassStrategyFun_def`
- `Papers.«arxiv-2306.08791».CexSpace`, `Papers.«arxiv-2306.08791».cexUnifMeasure`,
  `Papers.«arxiv-2306.08791».cexMeasure`, `Papers.«arxiv-2306.08791».cexW`,
  `Papers.«arxiv-2306.08791».cexUA`, `Papers.«arxiv-2306.08791».cexUB`,
  `Papers.«arxiv-2306.08791».cexStrategyA`
- `Papers.«arxiv-2306.08791».isProbabilityMeasure_cexMeasure`,
  `Papers.«arxiv-2306.08791».cexW_nonneg`, `Papers.«arxiv-2306.08791».integrable_cexW`,
  `Papers.«arxiv-2306.08791».integrable_sq_cexW`,
  `Papers.«arxiv-2306.08791».isUniformUnit_cexUA`, `Papers.«arxiv-2306.08791».isUniformUnit_cexUB`,
  `Papers.«arxiv-2306.08791».iIndepFun_cexJointRV`,
  `Papers.«arxiv-2306.08791».indepFun_cexUA_cexW`
- `Papers.«arxiv-2306.08791».cex_pointMass_real_eq_zero`,
  `Papers.«arxiv-2306.08791».cex_pointMassStrategyFun_eq_zero`,
  `Papers.«arxiv-2306.08791».cex_probA_cexStrategyA_eq_one`,
  `Papers.«arxiv-2306.08791».appendixB_pointMass_counterexample`
- `Papers.«arxiv-2306.08791».bregmanDivergence_sq_real`,
  `Papers.«arxiv-2306.08791».pushBack_nonconvex_counterexample`,
  `Papers.«arxiv-2306.08791».exists_pushBack_nonconvex_counterexample`
- `Papers.«arxiv-2306.08791».continuous_cdf_cexW_zero`,
  `Papers.«arxiv-2306.08791».condTailMass_not_antitoneOn_cex`

## Source correspondence

- `main_v3.tex` Appendix B (`\label{ThirdAppendix}`, `\label{eqn:def_strt_fun}`,
  lines 1085–1100): point-mass strategy function counterexample.
- `main_v3.tex` Section 4.2 (`\label{lemma:push_back}`, lines 417–431): nonconvex constraint
  counterexample to the Bregman push-back lemma.
- `main_v3.tex` Appendix H.2 (`\label{subsec:solving_a1}`, line 1507): counterexample refuting
  the "non-increasing" claim for `condTailMass`.

## Formalization notes

All three counterexamples document statement discrepancies resolved in the formalization
(`WorstCaseConvex` replaces Appendix B with `[0, 1)`-rescaling `mixStrategyA`, Bregman push-back
invocations require convexity of the constraint set, and `SinglePrivateInfo.monotoneOn_condTailMass`
proves `condTailMass` is non-decreasing rather than non-increasing).
-/

public section

namespace Papers.arxiv_2306_08791

open MeasureTheory ProbabilityTheory

/-! ### 1. Appendix B Point-Mass Strategy Function Counterexample -/

/-- Point-mass conditional strategy function returning `Pr{α^A = k | X = x, Z = z}` when
`Pr{X = x, Z = z} > 0` and `0` otherwise. -/
noncomputable def pointMassStrategyFun {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (x : P.A → ℝ) (z : P.AB → ℝ) (k : Fin n) : ℝ :=
  let event : Set Ω :=
    {ω | (fun j : P.A ↦ W j.1 ω) = x ∧ (fun j : P.AB ↦ W j.1 ω) = z}
  if 0 < μ.real event then
    μ.real (event ∩ {ω | actionA gA W UA ω = k}) / μ.real event
  else 0

/-- Definitional unfolding of `pointMassStrategyFun`. -/
theorem pointMassStrategyFun_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) (W : Fin n → Ω → ℝ) (UA : Ω → ℝ)
    (gA : StrategyA P) (x : P.A → ℝ) (z : P.AB → ℝ) (k : Fin n) :
    pointMassStrategyFun P μ W UA gA x z k =
      if 0 < μ.real {ω | (fun j : P.A ↦ W j.1 ω) = x ∧ (fun j : P.AB ↦ W j.1 ω) = z} then
        μ.real ({ω | (fun j : P.A ↦ W j.1 ω) = x ∧ (fun j : P.AB ↦ W j.1 ω) = z} ∩
          {ω | actionA gA W UA ω = k}) /
          μ.real {ω | (fun j : P.A ↦ W j.1 ω) = x ∧ (fun j : P.AB ↦ W j.1 ω) = z}
      else 0 := (rfl)

/-- Sample space `[0, 1)^3` carrying three independent uniform `[0, 1)` coordinates for
`(W_0, U^A, U^B)`. -/
abbrev CexSpace := Fin 3 → Set.Ico (0 : ℝ) 1

/-- Uniform probability measure on the half-open unit interval `Set.Ico (0 : ℝ) 1`. -/
noncomputable def cexUnifMeasure : Measure (Set.Ico (0 : ℝ) 1) :=
  volume.comap Subtype.val

/-- Product probability measure on `CexSpace` making `(W_0, U^A, U^B)` mutually independent and
uniform on `[0, 1)`. -/
noncomputable def cexMeasure : Measure CexSpace :=
  Measure.pi fun _ ↦ cexUnifMeasure

/-- Continuous reward vector `W : Fin 1 → CexSpace → ℝ` with `W_0 ~ Unif[0, 1)`. -/
def cexW : Fin 1 → CexSpace → ℝ :=
  fun _ ω ↦ (ω 0).1

/-- Randomization variable `U^A ~ Unif[0, 1)` for player A. -/
def cexUA : CexSpace → ℝ :=
  fun ω ↦ (ω 1).1

/-- Randomization variable `U^B ~ Unif[0, 1)` for player B. -/
def cexUB : CexSpace → ℝ :=
  fun ω ↦ (ω 2).1

/-- Constant pure strategy `g^A(u, x, z) = 0` on the single-resource partition `a = 1`. -/
def cexStrategyA : StrategyA (canonicalPartition 1 0 0 0) :=
  StrategyA.ofPure (canonicalPartition 1 0 0 0) (fun _ _ ↦ 0) measurable_const

private lemma cexStrategyA_apply (u : ℝ) (x : (canonicalPartition 1 0 0 0).A → ℝ)
    (z : (canonicalPartition 1 0 0 0).AB → ℝ) : cexStrategyA u x z = 0 :=
  StrategyA.ofPure_apply _ _ _ _ _ _

/-- `cexUnifMeasure` is a probability measure on `Set.Ico (0 : ℝ) 1`. -/
theorem isProbabilityMeasure_cexUnifMeasure : IsProbabilityMeasure cexUnifMeasure := by
  refine ⟨?_⟩
  rw [cexUnifMeasure, comap_subtype_coe_apply measurableSet_Ico, Set.image_univ,
    Subtype.range_coe, Real.volume_Ico]
  norm_num

/-- `cexMeasure` is a probability measure on `CexSpace`. -/
theorem isProbabilityMeasure_cexMeasure : IsProbabilityMeasure cexMeasure := by
  have hUnif : IsProbabilityMeasure cexUnifMeasure := isProbabilityMeasure_cexUnifMeasure
  exact Measure.pi.instIsProbabilityMeasure _

/-- The reward random variable `cexW` is everywhere nonnegative. -/
theorem cexW_nonneg (k : Fin 1) (ω : CexSpace) : 0 ≤ cexW k ω :=
  (ω 0).2.1

/-- The reward random variable `cexW` is everywhere strictly bounded above by `1`. -/
theorem cexW_lt_one (k : Fin 1) (ω : CexSpace) : cexW k ω < 1 :=
  (ω 0).2.2

/-- Every coordinate `cexW k` is Borel measurable. -/
theorem measurable_cexW (k : Fin 1) : Measurable (cexW k) :=
  measurable_subtype_coe.comp (measurable_pi_apply 0)

/-- `cexUA` is Borel measurable. -/
theorem measurable_cexUA : Measurable cexUA :=
  measurable_subtype_coe.comp (measurable_pi_apply 1)

/-- `cexUB` is Borel measurable. -/
theorem measurable_cexUB : Measurable cexUB :=
  measurable_subtype_coe.comp (measurable_pi_apply 2)

/-- Each `cexW k` has finite first moment under `cexMeasure`. -/
theorem integrable_cexW (k : Fin 1) : Integrable (cexW k) cexMeasure := by
  have hProb : IsProbabilityMeasure cexMeasure := isProbabilityMeasure_cexMeasure
  refine Integrable.of_bound (measurable_cexW k).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cexW_nonneg k ω)]
  exact (cexW_lt_one k ω).le

/-- Each `(cexW k) ^ 2` has finite expectation (hence finite variance) under `cexMeasure`. -/
theorem integrable_sq_cexW (k : Fin 1) : Integrable (fun ω ↦ (cexW k ω) ^ 2) cexMeasure := by
  have hProb : IsProbabilityMeasure cexMeasure := isProbabilityMeasure_cexMeasure
  refine Integrable.of_bound ((measurable_cexW k).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  have h0 : 0 ≤ cexW k ω := cexW_nonneg k ω
  have h1 : cexW k ω ≤ 1 := (cexW_lt_one k ω).le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

private lemma isUniformUnit_coord (i : Fin 3) :
    IsUniformUnit cexMeasure (fun ω : CexSpace ↦ (ω i).1) := by
  have hUnif : IsProbabilityMeasure cexUnifMeasure := isProbabilityMeasure_cexUnifMeasure
  rw [isUniformUnit_iff]
  change cexMeasure.map (Subtype.val ∘ fun ω : CexSpace ↦ ω i) = volume.restrict (Set.Ico (0 : ℝ) 1)
  rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply i), cexMeasure,
    (measurePreserving_eval (fun _ : Fin 3 ↦ cexUnifMeasure) i).map_eq, cexUnifMeasure,
    map_comap_subtype_coe measurableSet_Ico]

/-- `cexW 0` is uniformly distributed on `[0, 1)`. -/
theorem isUniformUnit_cexW : IsUniformUnit cexMeasure (cexW 0) :=
  isUniformUnit_coord 0

/-- `cexUA` satisfies `IsUniformUnit cexMeasure cexUA`. -/
theorem isUniformUnit_cexUA : IsUniformUnit cexMeasure cexUA :=
  isUniformUnit_coord 1

/-- `cexUB` satisfies `IsUniformUnit cexMeasure cexUB`. -/
theorem isUniformUnit_cexUB : IsUniformUnit cexMeasure cexUB :=
  isUniformUnit_coord 2

/-- `(W_0, U^A, U^B)` are mutually independent under `cexMeasure`. -/
theorem iIndepFun_cexJointRV : iIndepFun (jointRV cexW cexUA cexUB) cexMeasure := by
  have hUnif : IsProbabilityMeasure cexUnifMeasure := isProbabilityMeasure_cexUnifMeasure
  have hpi : iIndepFun (fun (i : Fin 3) (ω : CexSpace) ↦ (ω i).1) cexMeasure :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ cexUnifMeasure)
      (X := fun (_ : Fin 3) (x : Set.Ico (0 : ℝ) 1) ↦ x.1)
      (fun _ ↦ measurable_subtype_coe.aemeasurable)
  have hEq : jointRV cexW cexUA cexUB = fun (i : Fin 3) (ω : CexSpace) ↦ (ω i).1 := by
    ext i ω
    fin_cases i
    · exact congrFun (jointRV_of_lt cexW cexUA cexUB 0) ω
    · exact congrFun (jointRV_left cexW cexUA cexUB) ω
    · exact congrFun (jointRV_right cexW cexUA cexUB) ω
  rw [hEq]
  exact hpi

/-- `cexUA` is independent of the reward vector `ω j ↦ cexW j ω`. -/
theorem indepFun_cexUA_cexW :
    IndepFun cexUA (fun ω (j : Fin 1) ↦ cexW j ω) cexMeasure := by
  have hInd : IndepFun (jointRV cexW cexUA cexUB ⟨1, by omega⟩)
      (jointRV cexW cexUA cexUB ⟨(0 : Fin 1).1, by omega⟩) cexMeasure :=
    iIndepFun_cexJointRV.indepFun (show (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ by decide)
  rw [jointRV_left, jointRV_of_lt] at hInd
  have hVec : (fun ω (j : Fin 1) ↦ cexW j ω) = (fun r : ℝ ↦ fun _ : Fin 1 ↦ r) ∘ cexW 0 := by
    ext ω j; fin_cases j; rfl
  rw [hVec]
  exact hInd.comp measurable_id (Measurable.of_eval fun _ ↦ measurable_id)

/-- `cexStrategyA` is a pure strategy for player A. -/
theorem isPureStrategyA_cexStrategyA : IsPureStrategyA cexStrategyA :=
  isPureStrategyA_ofPure _ _ _

/-- Every point-mass probability `cexMeasure.real {ω | X ω = x ∧ Z ω = z}` equals `0`. -/
theorem cex_pointMass_real_eq_zero (x : (canonicalPartition 1 0 0 0).A → ℝ)
    (z : (canonicalPartition 1 0 0 0).AB → ℝ) :
    cexMeasure.real {ω : CexSpace |
      (fun j : (canonicalPartition 1 0 0 0).A ↦ cexW j.1 ω) = x ∧
      (fun j : (canonicalPartition 1 0 0 0).AB ↦ cexW j.1 ω) = z} = 0 := by
  have h0mem : (0 : Fin 1) ∈ (canonicalPartition 1 0 0 0).A := by
    rw [canonicalPartition_A, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by decide⟩
  let k0 : (canonicalPartition 1 0 0 0).A := ⟨0, h0mem⟩
  have hSub : {ω : CexSpace |
      (fun j : (canonicalPartition 1 0 0 0).A ↦ cexW j.1 ω) = x ∧
      (fun j : (canonicalPartition 1 0 0 0).AB ↦ cexW j.1 ω) = z} ⊆
      cexW 0 ⁻¹' {x k0} := fun ω hω ↦ by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using congrFun hω.1 k0
  have hMap : cexMeasure (cexW 0 ⁻¹' {x k0}) = 0 := by
    rw [← Measure.map_apply (measurable_cexW 0) (measurableSet_singleton _),
      isUniformUnit_iff.mp isUniformUnit_cexW, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [Measure.real_def, measure_mono_null hSub hMap, ENNReal.toReal_zero]

/-- On `cexMeasure`, the point-mass conditional strategy function `pointMassStrategyFun` vanishes
identically for every strategy `gA` and every `(x, z, k)`. -/
theorem cex_pointMassStrategyFun_eq_zero (gA : StrategyA (canonicalPartition 1 0 0 0))
    (x : (canonicalPartition 1 0 0 0).A → ℝ) (z : (canonicalPartition 1 0 0 0).AB → ℝ)
    (k : Fin 1) :
    pointMassStrategyFun (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA gA x z k = 0 := by
  simp only [pointMassStrategyFun_def, cex_pointMass_real_eq_zero, lt_self_iff_false, ↓reduceIte]

/-- For the pure constant strategy `cexStrategyA`, `probA ... z 0 = 1`. -/
theorem cex_probA_cexStrategyA_eq_one (z : (canonicalPartition 1 0 0 0).AB → ℝ) :
    probA (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA z 0 = 1 := by
  have hProb : IsProbabilityMeasure cexMeasure := isProbabilityMeasure_cexMeasure
  rw [probA_def]
  simp only [cexStrategyA_apply, ↓reduceIte, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, mul_one]

/-- Counterexample showing that point-mass conditional recovery fails under continuous rewards: on a
model satisfying probability measure, nonnegative finite-variance reward, unit-uniform
randomization, and mutual independence assumptions, `pointMassStrategyFun` integrates to `0`,
contradicting `probA ... = 1`. -/
theorem appendixB_pointMass_counterexample (z : (canonicalPartition 1 0 0 0).AB → ℝ) :
    IsProbabilityMeasure cexMeasure ∧
      (∀ k ω, 0 ≤ cexW k ω) ∧
      (∀ k, Integrable (cexW k) cexMeasure) ∧
      (∀ k, Integrable (fun ω ↦ (cexW k ω) ^ 2) cexMeasure) ∧
      IsUniformUnit cexMeasure cexUA ∧
      IsUniformUnit cexMeasure cexUB ∧
      iIndepFun (jointRV cexW cexUA cexUB) cexMeasure ∧
      (∀ x z' k,
        pointMassStrategyFun (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA
          x z' k = 0) ∧
      (∫ ω, pointMassStrategyFun (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA
        (fun j : (canonicalPartition 1 0 0 0).A ↦ cexW j.1 ω)
        (fun j : (canonicalPartition 1 0 0 0).AB ↦ cexW j.1 ω) 0 ∂cexMeasure = 0) ∧
      probA (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA z 0 = 1 ∧
      (∫ ω, pointMassStrategyFun (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA
        (fun j : (canonicalPartition 1 0 0 0).A ↦ cexW j.1 ω)
        (fun j : (canonicalPartition 1 0 0 0).AB ↦ cexW j.1 ω) 0 ∂cexMeasure) ≠
        probA (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA z 0 := by
  have hInt :
      ∫ ω, pointMassStrategyFun (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA
        (fun j : (canonicalPartition 1 0 0 0).A ↦ cexW j.1 ω)
        (fun j : (canonicalPartition 1 0 0 0).AB ↦ cexW j.1 ω) 0 ∂cexMeasure = 0 := by
    simp_rw [cex_pointMassStrategyFun_eq_zero]
    exact integral_zero _ _
  have hProb1 : probA (canonicalPartition 1 0 0 0) cexMeasure cexW cexUA cexStrategyA z 0 = 1 :=
    cex_probA_cexStrategyA_eq_one z
  refine ⟨isProbabilityMeasure_cexMeasure, cexW_nonneg, integrable_cexW, integrable_sq_cexW,
    isUniformUnit_cexUA, isUniformUnit_cexUB, iIndepFun_cexJointRV,
    cex_pointMassStrategyFun_eq_zero cexStrategyA, hInt, hProb1, ?_⟩
  rw [hInt, hProb1]
  norm_num

/-! ### 2. Nonconvex Constraint Counterexample to Lemma `lemma:push_back` -/

/-- Exact 1D Bregman divergence of the quadratic potential `t ↦ t ^ 2`:
`bregmanDivergence (fun t : ℝ ↦ t ^ 2) x y = (x - y) ^ 2`. -/
theorem bregmanDivergence_sq_real (x y : ℝ) :
    bregmanDivergence (fun t : ℝ ↦ t ^ 2) x y = (x - y) ^ 2 := by
  have hEq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖t‖ ^ 2) := by
    ext t
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [hEq, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq, Real.norm_eq_abs, sq_abs]
  ring

/-- Concrete 1D Euclidean counterexample showing that the Bregman push-back variational
inequality fails without convexity of `C`: on `G = Set.univ : Set ℝ`, `C = ({1, 3} : Set ℝ)`,
`ω x = x ^ 2`, `g x = 3 * x`, `α = 1`, `y = 3`, `xStar = 1`, and `z = 3`, all stated
differentiability, convexity on `G`, interiority, and minimality hypotheses hold while `7 > 5`
violates the push-back inequality. -/
theorem pushBack_nonconvex_counterexample :
    Convex ℝ (Set.univ : Set ℝ) ∧
      (interior (Set.univ : Set ℝ)).Nonempty ∧
      ({1, 3} : Set ℝ) ⊆ Set.univ ∧
      (({1, 3} : Set ℝ) ∩ interior (Set.univ : Set ℝ)).Nonempty ∧
      ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) ∧
      ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ 3 * x) ∧
      (0 < (1 : ℝ)) ∧
      (3 : ℝ) ∈ ({1, 3} : Set ℝ) ∩ interior (Set.univ : Set ℝ) ∧
      (1 : ℝ) ∈ ({1, 3} : Set ℝ) ∩ interior (Set.univ : Set ℝ) ∧
      (3 : ℝ) ∈ ({1, 3} : Set ℝ) ∧
      IsMinOn (fun x : ℝ ↦ 3 * x + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) x 3)
        ({1, 3} : Set ℝ) 1 ∧
      (3 : ℝ) * 1 + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 1 3 = 7 ∧
      (3 : ℝ) * 3 + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 3 3 -
        1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 3 1 = 5 ∧
      ¬ ((3 : ℝ) * 1 + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 1 3 ≤
        (3 : ℝ) * 3 + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 3 3 -
          1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 3 1) := by
  have hMemUniv : ∀ x : ℝ, x ∈ interior (Set.univ : Set ℝ) := fun x ↦ by
    rw [interior_univ]; exact Set.mem_univ x
  have hIntNonempty : (interior (Set.univ : Set ℝ)).Nonempty := ⟨0, hMemUniv 0⟩
  have h3mem : (3 : ℝ) ∈ ({1, 3} : Set ℝ) := by simp
  have h1mem : (1 : ℝ) ∈ ({1, 3} : Set ℝ) := by simp
  have hContDiff : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hConvexG : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ 3 * x) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩
  have hMin :
      IsMinOn (fun x : ℝ ↦ 3 * x + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) x 3)
        ({1, 3} : Set ℝ) 1 := by
    intro x hx
    change 3 * (1 : ℝ) + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 1 3 ≤
      3 * x + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) x 3
    rw [bregmanDivergence_sq_real, bregmanDivergence_sq_real]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hLHS : (3 : ℝ) * 1 + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 1 3 = 7 := by
    rw [bregmanDivergence_sq_real]; norm_num
  have hRHS : (3 : ℝ) * 3 + 1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 3 3 -
      1 * bregmanDivergence (fun t : ℝ ↦ t ^ 2) 3 1 = 5 := by
    rw [bregmanDivergence_sq_real, bregmanDivergence_sq_real]; norm_num
  refine ⟨convex_univ, hIntNonempty, Set.subset_univ _, ⟨1, h1mem, hMemUniv 1⟩, hContDiff,
    hConvexG, one_pos, ⟨h3mem, hMemUniv 3⟩, ⟨h1mem, hMemUniv 1⟩, h3mem, hMin, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

/-- Existential refutation of the Bregman push-back variational inequality when convexity of the
constraint subset `C ⊆ G` is omitted. -/
theorem exists_pushBack_nonconvex_counterexample :
    ∃ (G C : Set ℝ) (ω g : ℝ → ℝ) (α y xStar z : ℝ),
      Convex ℝ G ∧ (interior G).Nonempty ∧ C ⊆ G ∧ (C ∩ interior G).Nonempty ∧
        ContDiffOn ℝ 1 ω (interior G) ∧ ConvexOn ℝ G g ∧ 0 < α ∧
        y ∈ C ∩ interior G ∧ xStar ∈ C ∩ interior G ∧ z ∈ C ∧
        IsMinOn (fun x ↦ g x + α * bregmanDivergence ω x y) C xStar ∧
        ¬ (g xStar + α * bregmanDivergence ω xStar y ≤
          g z + α * bregmanDivergence ω z y - α * bregmanDivergence ω z xStar) := by
  have h := pushBack_nonconvex_counterexample
  refine ⟨(Set.univ : Set ℝ), ({1, 3} : Set ℝ), (fun x : ℝ ↦ x ^ 2), (fun x : ℝ ↦ 3 * x),
    1, 3, 1, 3, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.contDiffOn, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### 3. Counterexample to Non-Increasing Conditional Tail Mass (`main_v3.tex`, line 1507) -/

/-- The cumulative distribution function of `cexW 0` under `cexMeasure` is continuous. -/
theorem continuous_cdf_cexW_zero :
    Continuous (ProbabilityTheory.cdf (cexMeasure.map (cexW 0))) := by
  have hMap : cexMeasure.map (cexW 0) = volume.restrict (Set.Ico (0 : ℝ) 1) :=
    isUniformUnit_iff.mp isUniformUnit_cexW
  have hProb : IsProbabilityMeasure (cexMeasure.map (cexW 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cexW 0).aemeasurable).mpr
      isProbabilityMeasure_cexMeasure
  have hNoAtoms : NullSingletonClass (cexMeasure.map (cexW 0)) := ⟨fun x ↦ by
    rw [hMap, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton⟩
  exact Measure.continuous_cdf_of_noAtoms (cexMeasure.map (cexW 0))

/-- Counterexample showing that `condTailMass` need not be antitone on `[0, 1]`: for `cexW 0`
distributed uniformly on `[0, 1)` under `cexMeasure`, the CDF is continuous while
`condTailMass cexMeasure cexW 0 0 = 0 < 1 / 2 = condTailMass cexMeasure cexW 0 1`, refuting
`AntitoneOn (condTailMass cexMeasure cexW 0) (Set.Icc 0 1)`. -/
theorem condTailMass_not_antitoneOn_cex :
    Continuous (ProbabilityTheory.cdf (cexMeasure.map (cexW 0))) ∧
      condTailMass cexMeasure cexW 0 0 = 0 ∧
      condTailMass cexMeasure cexW 0 1 = 1 / 2 ∧
      ¬ AntitoneOn (condTailMass cexMeasure cexW 0) (Set.Icc 0 1) := by
  have hProb : IsProbabilityMeasure cexMeasure := isProbabilityMeasure_cexMeasure
  have hCont := continuous_cdf_cexW_zero
  have h0 : condTailMass cexMeasure cexW 0 0 = 0 := condTailMass_zero cexMeasure cexW 0
  have h1 : condTailMass cexMeasure cexW 0 1 = 1 / 2 := by
    rw [condTailMass_eq_setIntegral cexMeasure cexW 0 (measurable_cexW 0) hCont zero_le_one le_rfl,
      sub_self, show {ω | (0 : ℝ) ≤ cdf (cexMeasure.map (cexW 0)) (cexW 0 ω)} = Set.univ from
        Set.eq_univ_of_forall fun ω ↦ ProbabilityTheory.cdf_nonneg _ _, setIntegral_univ]
    change ∫ ω, id (cexW 0 ω) ∂cexMeasure = 1 / 2
    rw [← integral_map (measurable_cexW 0).aemeasurable aestronglyMeasurable_id,
      isUniformUnit_iff.mp isUniformUnit_cexW]
    simp only [id_eq]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  refine ⟨hCont, h0, h1, fun hAnti ↦ ?_⟩
  have hle := hAnti (by norm_num) (by norm_num) zero_le_one
  linarith

end Papers.arxiv_2306_08791
