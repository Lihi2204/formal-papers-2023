module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.Survival.CompetingRisks
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Preliminaries, Conditional Exogeneity Graph, and Counterfactual Survival Distributions

This module formalizes Section 2 and Section 3.1 of *Causal survival embeddings: non-parametric
counterfactual inference under censoring* (`arXiv:2306.11704v1`, `Chapter1.tex` lines 111--277)
under standard Lean axioms:

- Potential and realized survival times, censoring times, covariates, and event indicators on
  canonical `ProbabilityTheory.realizedOutcome`, `ProbabilityTheory.censoredTime`, and
  `ProbabilityTheory.eventIndicator` carriers, together with commutativity between censoring and
  treatment-arm realization and arm-conditional law coincidences.
- The 6-vertex undirected conditional exogeneity graph (`ExogeneityNode`, `exogeneityGraph`),
  graph vertex cuts separating `{t0, t1}`, `{c0, c1}`, and `{t0, t1, c0, c1}` from `{z}` by `{x}`,
  and the implication from `GlobalMarkovProperty` to conditional exogeneity and
  `ProbabilityTheory.IsUnconfounded`.
- The Oaxaca--Blinder counterfactual decomposition, counterfactual survival distributions
  (`counterfactualMeasure`), diagonal and cross-arm identification, and the integral representation
  of the composition effect.

## Main declarations

- `Papers.arxiv_2306_11704.realizedTime`, `realizedCensoring`, `realizedCovariates`,
  `observedTime`, `observedEvent`, `realizedOutcome_censoredTime_eq`,
  `observedEvent_eq_eventIndicator_realized`
- `Papers.arxiv_2306_11704.armMeasure`, `survivalFun_realizedTime_armMeasure`,
  `cdf_realizedTime_armMeasure`, `exists_arm_survivalFun_ne_marginal_survivalFun`
- `Papers.arxiv_2306_11704.ExogeneityNode`, `exogeneityGraph`, `IsVertexCut`,
  `GlobalMarkovProperty`, `globalMarkov_implies_conditionalExogeneity`
- `Papers.arxiv_2306_11704.oaxacaBlinder_decomposition`, `counterfactualMeasure`,
  `cdf_counterfactualMeasure`, `survivalFun_counterfactualMeasure`, `counterfactualMeasure_self`,
  `counterfactualMeasure_cross`, `compositionEffect_eq_cdf_integral`

## Source correspondence

- `Chapter1.tex` lines 132--153: `realizedTime`, `realizedCensoring`, `observedTime`,
  `realizedCovariates`, `observedEvent`, `realizedOutcome_censoredTime_eq`
- `Chapter1.tex` lines 139, 203--207: `cdf_realizedTime_armMeasure`,
  `survivalFun_realizedTime_armMeasure`, `exists_arm_survivalFun_ne_marginal_survivalFun`
- `Chapter1.tex` lines 210--239 (TikZ undirected graph): `exogeneityGraph`,
  `exogeneityGraph_cut_tc_z`, `globalMarkov_implies_conditionalExogeneity`
- `Chapter1.tex` line 243: `oaxacaBlinder_decomposition`
- `Chapter1.tex` lines 256--275 (Definition 1, Lemma 1, composition effect `(A)`):
  `counterfactualMeasure`, `cdf_counterfactualMeasure`, `counterfactualMeasure_self`,
  `counterfactualMeasure_cross`, `compositionEffect_eq_cdf_integral`

## Formalization Notes

- In `Chapter1.tex` line 262 (Lemma 1), equality of topological supports
  `support(S_{X^1}) = support(S_{X^0})` does not suffice when `F_{X^1}` has an atom on an
  `F_{X^0}`-null set; `counterfactualMeasure_cross` uses absolute continuity
  `(armMeasure P Z c).map X ≪ (armMeasure P Z b).map X` (matching Assumption iii in `Chapter1.tex`
  line 537, with a counterexample in `Errata.lean` and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ProbabilityTheory

/-! ### Section 2: Potential Outcomes, Realized Observables, and Commutativity -/

section RealizedOutcomes

variable {Ω 𝒳 : Type*}

/-- Realized survival time `T = (1 - Z) * T̃⁰ + Z * T̃¹ = T̃_{Z}`. -/
def realizedTime (Z : Ω → Bool) (Tpot : Bool → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.realizedOutcome Z Tpot ω

/-- Definitional equality for `realizedTime`. -/
theorem realizedTime_def (Z : Ω → Bool) (Tpot : Bool → Ω → ℝ) :
    realizedTime Z Tpot = ProbabilityTheory.realizedOutcome Z Tpot := by rfl

@[simp, grind =] theorem realizedTime_apply (Z : Ω → Bool) (Tpot : Bool → Ω → ℝ) (ω : Ω) :
    realizedTime Z Tpot ω = Tpot (Z ω) ω := by rfl

/-- Realized censoring time `C = (1 - Z) * C⁰ + Z * C¹ = C_{Z}`. -/
def realizedCensoring (Z : Ω → Bool) (Cpot : Bool → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.realizedOutcome Z Cpot ω

/-- Definitional equality for `realizedCensoring`. -/
theorem realizedCensoring_def (Z : Ω → Bool) (Cpot : Bool → Ω → ℝ) :
    realizedCensoring Z Cpot = ProbabilityTheory.realizedOutcome Z Cpot := by rfl

@[simp, grind =] theorem realizedCensoring_apply (Z : Ω → Bool) (Cpot : Bool → Ω → ℝ) (ω : Ω) :
    realizedCensoring Z Cpot ω = Cpot (Z ω) ω := by rfl

/-- Realized covariates `X = (1 - Z) * X⁰ + Z * X¹ = X_{Z}`. -/
def realizedCovariates (Z : Ω → Bool) (Xpot : Bool → Ω → 𝒳) (ω : Ω) : 𝒳 :=
  ProbabilityTheory.realizedOutcome Z Xpot ω

/-- Definitional equality for `realizedCovariates`. -/
theorem realizedCovariates_def (Z : Ω → Bool) (Xpot : Bool → Ω → 𝒳) :
    realizedCovariates Z Xpot = ProbabilityTheory.realizedOutcome Z Xpot := by rfl

@[simp, grind =] theorem realizedCovariates_apply (Z : Ω → Bool) (Xpot : Bool → Ω → 𝒳) (ω : Ω) :
    realizedCovariates Z Xpot ω = Xpot (Z ω) ω := by rfl

/-- Observed censored time `T* = min T C` constructed from realized times. -/
def observedTime (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.censoredTime (realizedTime Z Tpot) (realizedCensoring Z Cpot) ω

/-- Definitional equality for `observedTime`. -/
theorem observedTime_def (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) :
    observedTime Z Tpot Cpot =
      ProbabilityTheory.censoredTime (realizedTime Z Tpot) (realizedCensoring Z Cpot) := by rfl

@[simp, grind =] theorem observedTime_apply (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) (ω : Ω) :
    observedTime Z Tpot Cpot ω = min (Tpot (Z ω) ω) (Cpot (Z ω) ω) := by
  simp [observedTime_def]

/-- Observed event indicator `Δ = (1 - Z) * 1(T̃⁰ ≤ C⁰) + Z * 1(T̃¹ ≤ C¹)`. -/
noncomputable def observedEvent (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) (ω : Ω) : Bool :=
  ProbabilityTheory.realizedOutcome Z
    (fun b ↦ ProbabilityTheory.eventIndicator (Tpot b) (Cpot b)) ω

/-- Definitional equality for `observedEvent`. -/
theorem observedEvent_def (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) :
    observedEvent Z Tpot Cpot = ProbabilityTheory.realizedOutcome Z
      (fun b ↦ ProbabilityTheory.eventIndicator (Tpot b) (Cpot b)) := by rfl

@[simp, grind =] theorem observedEvent_apply (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) (ω : Ω) :
    observedEvent Z Tpot Cpot ω = decide (Tpot (Z ω) ω ≤ Cpot (Z ω) ω) := by
  simp [observedEvent_def]

/-- Indicator-arithmetic form `T = (1 - Z) T̃⁰ + Z T̃¹`. -/
theorem realizedTime_eq_indicator_mul_add (Z : Ω → Bool) (Tpot : Bool → Ω → ℝ) (ω : Ω) :
    realizedTime Z Tpot ω =
      {ω' | Z ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω * Tpot true ω +
        {ω' | Z ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω * Tpot false ω :=
  ProbabilityTheory.realizedOutcome_eq_indicator_mul_add Z Tpot ω

/-- Indicator-arithmetic form `X = (1 - Z) X⁰ + Z X¹` in any real module. -/
theorem realizedCovariates_eq_indicator_smul_add [AddCommMonoid 𝒳] [Module ℝ 𝒳]
    (Z : Ω → Bool) (Xpot : Bool → Ω → 𝒳) (ω : Ω) :
    realizedCovariates Z Xpot ω =
      ({ω' | Z ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) • Xpot true ω +
        ({ω' | Z ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω) • Xpot false ω :=
  ProbabilityTheory.realizedOutcome_eq_indicator_smul_add Z Xpot ω

/-- Commutativity between censoring and treatment-arm realization:
`(1 - Z) min(T̃⁰, C⁰) + Z min(T̃¹, C¹) = min(T, C) = T*`. -/
theorem realizedOutcome_censoredTime_eq (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) :
    ProbabilityTheory.realizedOutcome Z
        (fun b ↦ ProbabilityTheory.censoredTime (Tpot b) (Cpot b)) =
      observedTime Z Tpot Cpot := by
  ext ω; cases h : Z ω <;> simp [h]

/-- Commutativity of the censoring event indicator and treatment-arm realization:
`(1 - Z) 1(T̃⁰ ≤ C⁰) + Z 1(T̃¹ ≤ C¹) = 1(T ≤ C)`. -/
theorem observedEvent_eq_eventIndicator_realized (Z : Ω → Bool) (Tpot Cpot : Bool → Ω → ℝ) :
    observedEvent Z Tpot Cpot =
      ProbabilityTheory.eventIndicator (realizedTime Z Tpot) (realizedCensoring Z Cpot) := by
  ext ω; cases h : Z ω <;> simp [h]

theorem measurable_realizedTime [MeasurableSpace Ω] {Z : Ω → Bool} {Tpot : Bool → Ω → ℝ}
    (hZ : Measurable Z) (hT : ∀ b, Measurable (Tpot b)) :
    Measurable (realizedTime Z Tpot) :=
  hZ.realizedOutcome (hT false) (hT true)

theorem measurable_realizedCensoring [MeasurableSpace Ω] {Z : Ω → Bool} {Cpot : Bool → Ω → ℝ}
    (hZ : Measurable Z) (hC : ∀ b, Measurable (Cpot b)) :
    Measurable (realizedCensoring Z Cpot) :=
  hZ.realizedOutcome (hC false) (hC true)

theorem measurable_realizedCovariates [MeasurableSpace Ω] [MeasurableSpace 𝒳] {Z : Ω → Bool}
    {Xpot : Bool → Ω → 𝒳} (hZ : Measurable Z) (hX : ∀ b, Measurable (Xpot b)) :
    Measurable (realizedCovariates Z Xpot) :=
  hZ.realizedOutcome (hX false) (hX true)

theorem measurable_observedTime [MeasurableSpace Ω] {Z : Ω → Bool} {Tpot Cpot : Bool → Ω → ℝ}
    (hZ : Measurable Z) (hT : ∀ b, Measurable (Tpot b)) (hC : ∀ b, Measurable (Cpot b)) :
    Measurable (observedTime Z Tpot Cpot) :=
  ProbabilityTheory.measurable_censoredTime
    (measurable_realizedTime hZ hT) (measurable_realizedCensoring hZ hC)

theorem measurable_observedEvent [MeasurableSpace Ω] {Z : Ω → Bool} {Tpot Cpot : Bool → Ω → ℝ}
    (hZ : Measurable Z) (hT : ∀ b, Measurable (Tpot b)) (hC : ∀ b, Measurable (Cpot b)) :
    Measurable (observedEvent Z Tpot Cpot) := by
  rw [observedEvent_eq_eventIndicator_realized]
  exact ProbabilityTheory.measurable_eventIndicator
    (measurable_realizedTime hZ hT) (measurable_realizedCensoring hZ hC)

end RealizedOutcomes

section ArmMeasures

variable {Ω 𝒳 α : Type*} [MeasurableSpace Ω]

/-- Conditional probability measure `P[|{ω | Z ω = b}]` given treatment arm `Z = b`. -/
noncomputable def armMeasure (P : Measure Ω) (Z : Ω → Bool) (b : Bool) : Measure Ω :=
  P[|{ω | Z ω = b}]

/-- Definitional equality for `armMeasure`. -/
theorem armMeasure_def (P : Measure Ω) (Z : Ω → Bool) (b : Bool) :
    armMeasure P Z b = P[|{ω | Z ω = b}] := by rfl

/-- For any measure `P`, `armMeasure P Z b` is a finite measure. -/
instance isFiniteMeasure_armMeasure (P : Measure Ω) (Z : Ω → Bool)
    (b : Bool) : IsFiniteMeasure (armMeasure P Z b) := by
  rw [armMeasure_def]
  infer_instance

lemma isProbabilityMeasure_armMeasure {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Bool}
    {b : Bool} (hb : P {ω | Z ω = b} ≠ 0) : IsProbabilityMeasure (armMeasure P Z b) := by
  rw [armMeasure_def]
  exact cond_isProbabilityMeasure hb

lemma realizedOutcome_ae_eq_arm (P : Measure Ω) {Z : Ω → Bool} (hZ : Measurable Z)
    (Y : Bool → Ω → α) (b : Bool) :
    ProbabilityTheory.realizedOutcome Z Y =ᵐ[armMeasure P Z b] Y b := by
  rw [armMeasure_def, Filter.EventuallyEq, ae_iff]
  have hs : MeasurableSet {ω | Z ω = b} := hZ (measurableSet_singleton b)
  rw [cond_apply hs]
  have hinter : {ω | Z ω = b} ∩ {ω | ¬ProbabilityTheory.realizedOutcome Z Y ω = Y b ω} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hZb hneq
    exact hneq (by simp [ProbabilityTheory.realizedOutcome_apply, hZb])
  rw [hinter, measure_empty, mul_zero]

/-- On arm `Z = b`, the law of `realizedOutcome Z Y` equals the conditional law of `Y b`. -/
theorem map_realizedOutcome_armMeasure [MeasurableSpace α] (P : Measure Ω) {Z : Ω → Bool}
    (hZ : Measurable Z) (Y : Bool → Ω → α) (b : Bool) :
    (armMeasure P Z b).map (ProbabilityTheory.realizedOutcome Z Y) =
      (armMeasure P Z b).map (Y b) :=
  Measure.map_congr (realizedOutcome_ae_eq_arm P hZ Y b)

/-- Equality of arm-conditional survival functions `S_{T | Z=b} = S_{T̃^b | Z=b}`. -/
theorem survivalFun_realizedTime_armMeasure (P : Measure Ω) {Z : Ω → Bool} (hZ : Measurable Z)
    (Tpot : Bool → Ω → ℝ) (b : Bool) (t : ℝ) :
    ProbabilityTheory.survivalFun ((armMeasure P Z b).map (realizedTime Z Tpot)) t =
      ProbabilityTheory.survivalFun ((armMeasure P Z b).map (Tpot b)) t := by
  rw [realizedTime_def, map_realizedOutcome_armMeasure P hZ Tpot b]

/-- Equality of arm-conditional CDFs `F_{T | Z=b} = F_{T̃^b | Z=b}`. -/
theorem cdf_realizedTime_armMeasure (P : Measure Ω) {Z : Ω → Bool} (hZ : Measurable Z)
    (Tpot : Bool → Ω → ℝ) (b : Bool) (t : ℝ) :
    ProbabilityTheory.cdf ((armMeasure P Z b).map (realizedTime Z Tpot)) t =
      ProbabilityTheory.cdf ((armMeasure P Z b).map (Tpot b)) t := by
  rw [realizedTime_def, map_realizedOutcome_armMeasure P hZ Tpot b]

/-- Concrete confounding witness showing that in general `S_{T̃¹ | Z=1} ≠ S_{T̃¹}` when `T̃¹` and
`Z` are dependent. -/
theorem exists_arm_survivalFun_ne_marginal_survivalFun :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Z : Bool → Bool)
      (Tpot : Bool → Bool → ℝ) (t : ℝ),
      Measurable Z ∧ (∀ b, Measurable (Tpot b)) ∧ P {ω | Z ω = true} ≠ 0 ∧
      ProbabilityTheory.survivalFun ((armMeasure P Z true).map (Tpot true)) t ≠
        ProbabilityTheory.survivalFun (P.map (Tpot true)) t := by
  let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
  have hP_univ : P Set.univ = 1 := by
    simp [P, ENNReal.inv_two_add_inv_two]
  have hP : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Z : Bool → Bool := id
  let Tpot : Bool → Bool → ℝ := fun _ ω ↦ if ω then 2 else 0
  refine ⟨P, hP, Z, Tpot, 1, measurable_id, fun _ ↦ measurable_of_finite _, ?_, ?_⟩
  · have htrue : P {ω | Z ω = true} = (2 : ℝ≥0∞)⁻¹ := by
      have h1 : {ω : Bool | Z ω = true} = {true} := rfl
      rw [h1]
      simp [P]
    rw [htrue]
    norm_num
  · have harm : (armMeasure P Z true).map (Tpot true) = Measure.dirac 2 := by
      ext s hs
      have h1 : {ω : Bool | Z ω = true} = {true} := rfl
      rw [Measure.map_apply (measurable_of_finite _) hs, armMeasure_def, h1,
        cond_apply (measurableSet_singleton true)]
      by_cases h2s : (2 : ℝ) ∈ s
      · have h2 : {true} ∩ Tpot true ⁻¹' s = {true} := by
          ext ω; cases ω <;> simp [Tpot, h2s]
        rw [h2, Measure.dirac_apply' _ hs]
        simp only [add_apply, smul_apply, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
          Set.indicator, Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, smul_eq_mul,
          mul_zero, Pi.one_apply, mul_one, zero_add, inv_inv, h2s, P]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      · have h2 : {true} ∩ Tpot true ⁻¹' s = ∅ := by
          ext ω; cases ω <;> simp [Tpot, h2s]
        rw [h2, Measure.dirac_apply' _ hs]
        simp [h2s, Set.indicator]
    have hS1 : ProbabilityTheory.survivalFun ((armMeasure P Z true).map (Tpot true)) 1 = 1 := by
      rw [harm, ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real, Measure.real,
        Measure.dirac_apply' _ measurableSet_Iic]
      simp [Set.indicator]
    have hS2 : ProbabilityTheory.survivalFun (P.map (Tpot true)) 1 = 1 / 2 := by
      rw [ProbabilityTheory.survivalFun_def, ProbabilityTheory.cdf_eq_real, Measure.real,
        Measure.map_apply (measurable_of_finite _) measurableSet_Iic]
      have hpre : Tpot true ⁻¹' Set.Iic (1 : ℝ) = {false} := by
        ext ω; cases ω <;> simp [Tpot]
      rw [hpre]
      simp [P]
      norm_num
    rw [hS1, hS2]
    norm_num

end ArmMeasures

/-! ### Section 3.1: Conditional Exogeneity Graph and Global Markov Property -/

section ExogeneityGraph

/-- The 6 vertices `(c0, c1, t0, t1, x, z)` of the undirected conditional exogeneity graph. -/
inductive ExogeneityNode : Type
  | c0
  | c1
  | t0
  | t1
  | x
  | z
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on the 6-vertex `ExogeneityNode` type. -/
instance instFintypeExogeneityNode : Fintype ExogeneityNode where
  elems := {.c0, .c1, .t0, .t1, .x, .z}
  complete v := by cases v <;> simp

/-- Adjacency predicate of the 6-vertex conditional exogeneity graph. -/
def exogAdj : ExogeneityNode → ExogeneityNode → Prop
  | .c0, .c1 | .c1, .c0 => True
  | .t0, .t1 | .t1, .t0 => True
  | .c0, .x  | .x,  .c0 => True
  | .c1, .x  | .x,  .c1 => True
  | .t0, .x  | .x,  .t0 => True
  | .t1, .x  | .x,  .t1 => True
  | .x,  .z  | .z,  .x  => True
  | _,   _              => False

private lemma exogAdj_symm : Std.Symm exogAdj where
  symm u v h := by cases u <;> cases v <;> simp [exogAdj] at h ⊢

private lemma exogAdj_loopless : Std.Irrefl exogAdj := by
  refine ⟨fun u h ↦ ?_⟩; cases u <;> simp [exogAdj] at h

/-- Undirected conditional exogeneity graph with edges `c0--c1`, `t0--t1`,
`{c0, c1, t0, t1}--x`, and `x--z`. -/
def exogeneityGraph : SimpleGraph ExogeneityNode where
  Adj := exogAdj
  symm := exogAdj_symm
  loopless := exogAdj_loopless

/-- Adjacency characterization in `exogeneityGraph`. -/
theorem exogeneityGraph_adj (u v : ExogeneityNode) :
    exogeneityGraph.Adj u v ↔ exogAdj u v := by rfl

@[simp, grind =] theorem exogeneityGraph_adj_z_iff (u : ExogeneityNode) :
    exogeneityGraph.Adj u .z ↔ u = .x := by
  cases u <;> simp [exogeneityGraph, exogAdj]

@[simp, grind =] theorem exogeneityGraph_z_adj_iff (v : ExogeneityNode) :
    exogeneityGraph.Adj .z v ↔ v = .x := by
  cases v <;> simp [exogeneityGraph, exogAdj]

/-- A vertex set `S` separates `A` from `B` in `G` if every walk from `A` to `B` meets `S`. -/
def IsVertexCut {V : Type*} (G : SimpleGraph V) (A B S : Set V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ∀ w : G.Walk u v, ∃ s ∈ S, s ∈ w.support

/-- Definitional equality for `IsVertexCut`. -/
theorem isVertexCut_def {V : Type*} (G : SimpleGraph V) (A B S : Set V) :
    IsVertexCut G A B S =
      (∀ u ∈ A, ∀ v ∈ B, ∀ w : G.Walk u v, ∃ s ∈ S, s ∈ w.support) := by rfl

private lemma walk_hits_x_of_eq_z {u w_end : ExogeneityNode} (hu : u ≠ .z) (hw : w_end = .z)
    (w : exogeneityGraph.Walk u w_end) : ExogeneityNode.x ∈ w.support := by
  induction w with
  | nil => exact absurd hw hu
  | @cons u v _ h_adj rest ih =>
    by_cases hv : v = .z
    · subst hv
      have hux : u = .x := (exogeneityGraph_adj_z_iff u).mp h_adj
      subst hux
      exact SimpleGraph.Walk.start_mem_support _
    · rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (ih hv hw)

/-- `{x}` separates `{t0, t1, c0, c1}` from `{z}` in `exogeneityGraph`. -/
theorem exogeneityGraph_cut_tc_z :
    IsVertexCut exogeneityGraph {.t0, .t1, .c0, .c1} {.z} {.x} := by
  intro u hu v hv w
  rcases hv with rfl
  have huz : u ≠ .z := by
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  exact ⟨.x, rfl, walk_hits_x_of_eq_z huz rfl w⟩

/-- `{x}` separates `{t0, t1}` from `{z}` in `exogeneityGraph`. -/
theorem exogeneityGraph_cut_t_z :
    IsVertexCut exogeneityGraph {.t0, .t1} {.z} {.x} := by
  intro u hu v hv w
  exact exogeneityGraph_cut_tc_z u (by rcases hu with rfl | rfl <;> simp) v hv w

/-- `{x}` separates `{c0, c1}` from `{z}` in `exogeneityGraph`. -/
theorem exogeneityGraph_cut_c_z :
    IsVertexCut exogeneityGraph {.c0, .c1} {.z} {.x} := by
  intro u hu v hv w
  exact exogeneityGraph_cut_tc_z u (by rcases hu with rfl | rfl <;> simp) v hv w

/-- Global Markov property with respect to an undirected graph `G` and vertex sub-σ-algebras
`m : V → MeasurableSpace Ω`: every vertex cut `IsVertexCut G A B S` induces conditional
independence of the generated σ-algebras `⨆ a ∈ A, m a` and `⨆ b ∈ B, m b` given
`⨆ s ∈ S, m s`. -/
def GlobalMarkovProperty {V Ω : Type*} (G : SimpleGraph V) (m : V → MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : ∀ v, m v ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  ∀ A B S : Set V, IsVertexCut G A B S →
    CondIndep (⨆ s ∈ S, m s) (⨆ a ∈ A, m a) (⨆ b ∈ B, m b)
      (iSup₂_le fun s _ ↦ hm s) P

/-- Definitional equality for `GlobalMarkovProperty`. -/
theorem globalMarkovProperty_def {V Ω : Type*} (G : SimpleGraph V) (m : V → MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm : ∀ v, m v ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    GlobalMarkovProperty G m hm P =
      (∀ A B S : Set V, IsVertexCut G A B S →
        CondIndep (⨆ s ∈ S, m s) (⨆ a ∈ A, m a) (⨆ b ∈ B, m b)
          (iSup₂_le fun s _ ↦ hm s) P) := by rfl

/-- The 6 vertex sub-σ-algebras induced by `(C⁰, C¹, T̃⁰, T̃¹, X, Z)`. -/
@[instance_reducible]
def exogeneitySigma {Ω 𝒳 : Type*} [MeasurableSpace 𝒳]
    (Cpot Tpot : Bool → Ω → ℝ) (X : Ω → 𝒳) (Z : Ω → Bool) :
    ExogeneityNode → MeasurableSpace Ω
  | .c0 => MeasurableSpace.comap (Cpot false) inferInstance
  | .c1 => MeasurableSpace.comap (Cpot true) inferInstance
  | .t0 => MeasurableSpace.comap (Tpot false) inferInstance
  | .t1 => MeasurableSpace.comap (Tpot true) inferInstance
  | .x  => MeasurableSpace.comap X inferInstance
  | .z  => MeasurableSpace.comap Z inferInstance

lemma exogeneitySigma_le {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {Cpot Tpot : Bool → Ω → ℝ} {X : Ω → 𝒳} {Z : Ω → Bool}
    (hC : ∀ b, Measurable (Cpot b)) (hT : ∀ b, Measurable (Tpot b))
    (hX : Measurable X) (hZ : Measurable Z) :
    ∀ v, exogeneitySigma Cpot Tpot X Z v ≤ ‹MeasurableSpace Ω›
  | .c0 => (hC false).comap_le
  | .c1 => (hC true).comap_le
  | .t0 => (hT false).comap_le
  | .t1 => (hT true).comap_le
  | .x  => hX.comap_le
  | .z  => hZ.comap_le

private lemma comap_pair_le_iSup_exog_t {Ω 𝒳 : Type*} [MeasurableSpace 𝒳]
    (Cpot Tpot : Bool → Ω → ℝ) (X : Ω → 𝒳) (Z : Ω → Bool) :
    MeasurableSpace.comap (fun ω ↦ (Tpot false ω, Tpot true ω)) inferInstance ≤
      (⨆ u ∈ ({.t0, .t1} : Set ExogeneityNode), exogeneitySigma Cpot Tpot X Z u) := by
  refine Measurable.comap_le (Measurable.prodMk ?_ ?_)
  · exact (Measurable.of_comap_le le_rfl).mono
      (le_iSup₂ (f := fun u _ ↦ exogeneitySigma Cpot Tpot X Z u) .t0 (by simp)) le_rfl
  · exact (Measurable.of_comap_le le_rfl).mono
      (le_iSup₂ (f := fun u _ ↦ exogeneitySigma Cpot Tpot X Z u) .t1 (by simp)) le_rfl

private lemma comap_pair_le_iSup_exog_c {Ω 𝒳 : Type*} [MeasurableSpace 𝒳]
    (Cpot Tpot : Bool → Ω → ℝ) (X : Ω → 𝒳) (Z : Ω → Bool) :
    MeasurableSpace.comap (fun ω ↦ (Cpot false ω, Cpot true ω)) inferInstance ≤
      (⨆ u ∈ ({.c0, .c1} : Set ExogeneityNode), exogeneitySigma Cpot Tpot X Z u) := by
  refine Measurable.comap_le (Measurable.prodMk ?_ ?_)
  · exact (Measurable.of_comap_le le_rfl).mono
      (le_iSup₂ (f := fun u _ ↦ exogeneitySigma Cpot Tpot X Z u) .c0 (by simp)) le_rfl
  · exact (Measurable.of_comap_le le_rfl).mono
      (le_iSup₂ (f := fun u _ ↦ exogeneitySigma Cpot Tpot X Z u) .c1 (by simp)) le_rfl

private lemma condIndep_mono_cond {Ω : Type*} {m' m₁ m₁' m₂ m₂' mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {hm' : m' ≤ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (h1 : m₁' ≤ m₁) (h2 : m₂' ≤ m₂) (h : CondIndep m' m₁ m₂ hm' P) :
    CondIndep m' m₁' m₂' hm' P :=
  condIndep_of_condIndep_of_le_left
    (condIndep_of_condIndep_of_le_right h h2) h1

/-- **Global Markov on `exogeneityGraph` implies Conditional Exogeneity:**
If `(C⁰, C¹, T̃⁰, T̃¹, X, Z)` satisfies `GlobalMarkovProperty exogeneityGraph`, then
`(T̃⁰, T̃¹) ⟂ Z | X`, `(C⁰, C¹) ⟂ Z | X`, and `ProbabilityTheory.IsUnconfounded`. -/
theorem globalMarkov_implies_conditionalExogeneity {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsFiniteMeasure P]
    {Cpot Tpot : Bool → Ω → ℝ} {X : Ω → 𝒳} {Z : Ω → Bool}
    (hC : ∀ b, Measurable (Cpot b)) (hT : ∀ b, Measurable (Tpot b))
    (hX : Measurable X) (hZ : Measurable Z)
    (hGM : GlobalMarkovProperty exogeneityGraph (exogeneitySigma Cpot Tpot X Z)
      (exogeneitySigma_le hC hT hX hZ) P) :
    ((fun ω ↦ (Tpot false ω, Tpot true ω)) ⟂ᵢ[X, hX; P] Z) ∧
      ((fun ω ↦ (Cpot false ω, Cpot true ω)) ⟂ᵢ[X, hX; P] Z) ∧
      (Tpot false ⟂ᵢ[X, hX; P] Z) ∧ (Tpot true ⟂ᵢ[X, hX; P] Z) ∧
      ProbabilityTheory.IsUnconfounded Z (Tpot false) (Tpot true)
        (MeasurableSpace.comap X inferInstance) hX.comap_le P := by
  have ht := hGM {.t0, .t1} {.z} {.x} exogeneityGraph_cut_t_z
  have hc := hGM {.c0, .c1} {.z} {.x} exogeneityGraph_cut_c_z
  have hS : (⨆ s ∈ ({.x} : Set ExogeneityNode), exogeneitySigma Cpot Tpot X Z s) =
      MeasurableSpace.comap X inferInstance := by simp [exogeneitySigma]
  have hB : (⨆ s ∈ ({.z} : Set ExogeneityNode), exogeneitySigma Cpot Tpot X Z s) =
      MeasurableSpace.comap Z inferInstance := by simp [exogeneitySigma]
  have ht' : CondIndep (MeasurableSpace.comap X inferInstance)
      (⨆ a ∈ ({.t0, .t1} : Set ExogeneityNode), exogeneitySigma Cpot Tpot X Z a)
      (MeasurableSpace.comap Z inferInstance) hX.comap_le P := by
    rw [← hB]
    convert ht using 1
    exact hS.symm
  have hc' : CondIndep (MeasurableSpace.comap X inferInstance)
      (⨆ a ∈ ({.c0, .c1} : Set ExogeneityNode), exogeneitySigma Cpot Tpot X Z a)
      (MeasurableSpace.comap Z inferInstance) hX.comap_le P := by
    rw [← hB]
    convert hc using 1
    exact hS.symm
  have hTpair : (fun ω ↦ (Tpot false ω, Tpot true ω)) ⟂ᵢ[X, hX; P] Z := by
    rw [condIndepFun_iff_condIndep]
    exact condIndep_mono_cond (comap_pair_le_iSup_exog_t Cpot Tpot X Z) le_rfl ht'
  have hCpair : (fun ω ↦ (Cpot false ω, Cpot true ω)) ⟂ᵢ[X, hX; P] Z := by
    rw [condIndepFun_iff_condIndep]
    exact condIndep_mono_cond (comap_pair_le_iSup_exog_c Cpot Tpot X Z) le_rfl hc'
  have hT0 : Tpot false ⟂ᵢ[X, hX; P] Z :=
    hTpair.comp measurable_fst measurable_id
  have hT1 : Tpot true ⟂ᵢ[X, hX; P] Z :=
    hTpair.comp measurable_snd measurable_id
  have hUnc : ProbabilityTheory.IsUnconfounded Z (Tpot false) (Tpot true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le P := by
    rw [isUnconfounded_iff]
    exact (condIndepFun_iff_condIndep _ _ _ _ _).mp hTpair.symm
  exact ⟨hTpair, hCpair, hT0, hT1, hUnc⟩

end ExogeneityGraph

/-! ### Section 3.1: Oaxaca--Blinder Decomposition and Counterfactual Measures -/

section OaxacaBlinderAndCounterfactual

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Oaxaca--Blinder counterfactual survival decomposition:
`S_{T¹}(t) - S_{T⁰}(t) = F_{T⁰}(t) - F_{T¹}(t) = F_{T̃⁰|Z=0}(t) - F_{T̃¹|Z=1}(t)`
`= (F_{T̃⁰|Z=0}(t) - F_{T̃⁰|Z=1}(t)) + (F_{T̃⁰|Z=1}(t) - F_{T̃¹|Z=1}(t))`. -/
theorem oaxacaBlinder_decomposition (P : Measure Ω) {Z : Ω → Bool} (hZ : Measurable Z)
    (Tpot : Bool → Ω → ℝ) (t : ℝ) :
    ProbabilityTheory.survivalFun ((armMeasure P Z true).map (realizedTime Z Tpot)) t -
        ProbabilityTheory.survivalFun ((armMeasure P Z false).map (realizedTime Z Tpot)) t =
      ProbabilityTheory.cdf ((armMeasure P Z false).map (realizedTime Z Tpot)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (realizedTime Z Tpot)) t ∧
      ProbabilityTheory.cdf ((armMeasure P Z false).map (realizedTime Z Tpot)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (realizedTime Z Tpot)) t =
      ProbabilityTheory.cdf ((armMeasure P Z false).map (Tpot false)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (Tpot true)) t ∧
      ProbabilityTheory.cdf ((armMeasure P Z false).map (Tpot false)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (Tpot true)) t =
      (ProbabilityTheory.cdf ((armMeasure P Z false).map (Tpot false)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (Tpot false)) t) +
      (ProbabilityTheory.cdf ((armMeasure P Z true).map (Tpot false)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (Tpot true)) t) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ProbabilityTheory.survivalFun_def]; ring
  · rw [cdf_realizedTime_armMeasure P hZ Tpot false t,
      cdf_realizedTime_armMeasure P hZ Tpot true t]
  · ring

/-- Counterfactual distribution `P_{T⟨b|c⟩}` obtained by integrating the arm-`b` conditional
distribution of `T` given `X` against the arm-`c` covariate marginal `P_{X^c}`. Here
`b = false, c = true` represents `T⟨0|1⟩`. -/
noncomputable def counterfactualMeasure (P : Measure Ω) (Z : Ω → Bool)
    (T : Ω → ℝ) (X : Ω → 𝒳) (b c : Bool) : Measure ℝ :=
  ProbabilityTheory.condDistrib T X (armMeasure P Z b) ∘ₘ ((armMeasure P Z c).map X)

/-- Definitional equality for `counterfactualMeasure`. -/
theorem counterfactualMeasure_def (P : Measure Ω) (Z : Ω → Bool) (T : Ω → ℝ)
    (X : Ω → 𝒳) (b c : Bool) :
    counterfactualMeasure P Z T X b c =
      ProbabilityTheory.condDistrib T X (armMeasure P Z b) ∘ₘ ((armMeasure P Z c).map X) := by
  rfl

/-- Under positive arm mass `P {ω | Z ω = c} ≠ 0`, `counterfactualMeasure P Z T X b c` is a
probability measure. -/
theorem isProbabilityMeasure_counterfactualMeasure {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Bool} (T : Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (b : Bool) {c : Bool}
    (hc : P {ω | Z ω = c} ≠ 0) :
    IsProbabilityMeasure (counterfactualMeasure P Z T X b c) := by
  rw [counterfactualMeasure_def]
  have hPc : IsProbabilityMeasure (armMeasure P Z c) := isProbabilityMeasure_armMeasure hc
  have : IsProbabilityMeasure ((armMeasure P Z c).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr hPc
  infer_instance

/-- Integral representation of the counterfactual CDF under positive arm mass `P {Z = c} ≠ 0`:
`F_{T⟨b|c⟩}(t) = ∫ F_{T^b | X^b = x}(t) dF_{X^c}(x)`. -/
theorem cdf_counterfactualMeasure {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Bool}
    (T : Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (b : Bool) {c : Bool}
    (hc : P {ω | Z ω = c} ≠ 0) (t : ℝ) :
    ProbabilityTheory.cdf (counterfactualMeasure P Z T X b c) t =
      ∫ x, ProbabilityTheory.cdf (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) t
        ∂((armMeasure P Z c).map X) := by
  have : IsProbabilityMeasure (counterfactualMeasure P Z T X b c) :=
    isProbabilityMeasure_counterfactualMeasure T hX b hc
  let κ := ProbabilityTheory.condDistrib T X (armMeasure P Z b)
  let ν := (armMeasure P Z c).map X
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (armMeasure P Z c) X
  have hmeas : Measurable (fun x ↦ κ x (Set.Iic t)) :=
    ProbabilityTheory.Kernel.measurable_coe κ measurableSet_Iic
  have hfin : ∀ᵐ x ∂ν, κ x (Set.Iic t) < ⊤ :=
    Filter.Eventually.of_forall fun x ↦ measure_lt_top (κ x) _
  have h_cdf : (fun x ↦ ProbabilityTheory.cdf (κ x) t) = fun x ↦ (κ x (Set.Iic t)).toReal :=
    funext fun x ↦ by rw [ProbabilityTheory.cdf_eq_real, Measure.real]
  rw [ProbabilityTheory.cdf_eq_real, Measure.real, counterfactualMeasure_def]
  change (ν.bind κ (Set.Iic t)).toReal = ∫ x, ProbabilityTheory.cdf (κ x) t ∂ν
  rw [h_cdf, Measure.bind_apply measurableSet_Iic κ.aemeasurable,
    ← integral_toReal hmeas.aemeasurable hfin]

/-- Integral representation of the counterfactual survival function `S_{T⟨b|c⟩}(t)`
when arm `c` has positive mass (`P {Z = c} ≠ 0`). -/
theorem survivalFun_counterfactualMeasure {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Bool}
    (T : Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (b : Bool) {c : Bool}
    (hc : P {ω | Z ω = c} ≠ 0) (t : ℝ) :
    ProbabilityTheory.survivalFun (counterfactualMeasure P Z T X b c) t =
      ∫ x, ProbabilityTheory.survivalFun
        (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) t
        ∂((armMeasure P Z c).map X) := by
  have hPc : IsProbabilityMeasure (armMeasure P Z c) := isProbabilityMeasure_armMeasure hc
  have : IsProbabilityMeasure ((armMeasure P Z c).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr hPc
  rw [ProbabilityTheory.survivalFun_def, cdf_counterfactualMeasure T hX b hc t]
  have hint : Integrable
      (fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) t)
      ((armMeasure P Z c).map X) := by
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hc_meas : Measurable (fun x ↦
          ProbabilityTheory.cdf (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) t) := by
        have : (fun x ↦ ProbabilityTheory.cdf
            (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x) t) =
            fun x ↦
              (ProbabilityTheory.condDistrib T X (armMeasure P Z b) x (Set.Iic t)).toReal :=
          funext fun x ↦ by rw [ProbabilityTheory.cdf_eq_real, Measure.real]
        rw [this]
        exact (ProbabilityTheory.Kernel.measurable_coe _ measurableSet_Iic).ennreal_toReal
      exact hc_meas.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (ProbabilityTheory.cdf_nonneg _ _)]
      exact ProbabilityTheory.cdf_le_one _ _
  have h1 : (1 : ℝ) = ∫ _ : 𝒳, (1 : ℝ) ∂((armMeasure P Z c).map X) := by
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  conv_lhs => rw [h1, ← integral_sub (integrable_const 1) hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ProbabilityTheory.survivalFun_def]

/-- Diagonal counterfactual identification `P_{T⟨b|b⟩} = P_{T̃^b | Z=b}`: integrating the arm-`b`
conditional distribution against its own covariate marginal recovers the arm-`b` potential-outcome
distribution. -/
theorem counterfactualMeasure_self {P : Measure Ω} {Z : Ω → Bool}
    (hZ : Measurable Z) (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (b : Bool)
    (hTb : Measurable (Tpot b)) :
    counterfactualMeasure P Z (realizedTime Z Tpot) X b b =
      (armMeasure P Z b).map (Tpot b) := by
  have hae : realizedTime Z Tpot =ᵐ[armMeasure P Z b] Tpot b :=
    realizedOutcome_ae_eq_arm P hZ Tpot b
  have hT_ae : AEMeasurable (realizedTime Z Tpot) (armMeasure P Z b) :=
    hTb.aemeasurable.congr hae.symm
  rw [counterfactualMeasure_def, ProbabilityTheory.condDistrib_comp_map hX.aemeasurable hT_ae,
    Measure.map_congr hae]

/-- Survival-function form of diagonal counterfactual identification:
`S_{T⟨b|b⟩} = S_{T̃^b | Z=b}`. -/
theorem survivalFun_counterfactualMeasure_self {P : Measure Ω} {Z : Ω → Bool}
    (hZ : Measurable Z) (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X) (b : Bool)
    (hTb : Measurable (Tpot b)) (t : ℝ) :
    ProbabilityTheory.survivalFun (counterfactualMeasure P Z (realizedTime Z Tpot) X b b) t =
      ProbabilityTheory.survivalFun ((armMeasure P Z b).map (Tpot b)) t := by
  rw [counterfactualMeasure_self hZ Tpot hX b hTb]

/-- Under conditional independence `Y ⟂ᵢ[X; P] Z`, conditioning `Y` on `X` inside arm `Z = b`
agrees `P_{X^b}`-a.e. with conditioning `Y` on `X` in the ambient population `P`. -/
theorem condDistrib_armMeasure_ae_eq_of_condIndepFun [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → Bool} {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hZ : Measurable Z) (hX : Measurable X) (hY : Measurable Y)
    (hInd : Y ⟂ᵢ[X, hX; P] Z) (b : Bool) :
    ProbabilityTheory.condDistrib Y X (armMeasure P Z b) =ᵐ[(armMeasure P Z b).map X]
      ProbabilityTheory.condDistrib Y X P := by
  refine ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
    hY.aemeasurable ?_
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hsZ : MeasurableSet {ω | Z ω = b} := hZ (measurableSet_singleton b)
  have hsA : MeasurableSet (X ⁻¹' A) := hX hA
  have hsB : MeasurableSet (Y ⁻¹' B) := hY hB
  rw [Measure.map_apply (hX.prodMk hY) (hA.prod hB), Set.mk_preimage_prod,
    Measure.compProd_apply_prod hA hB, armMeasure_def, cond_apply hsZ,
    setLIntegral_map hA (ProbabilityTheory.Kernel.measurable_coe _ hB) hX]
  change (P {ω | Z ω = b})⁻¹ * P ({ω | Z ω = b} ∩ (X ⁻¹' A ∩ Y ⁻¹' B)) =
    ∫⁻ x in X ⁻¹' A, ProbabilityTheory.condDistrib Y X P (X x) B ∂((P {ω | Z ω = b})⁻¹ •
      P.restrict {ω | Z ω = b})
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict hsA,
    Set.inter_comm (X ⁻¹' A) {ω | Z ω = b}]
  congr 1
  have hfinL : P ({ω | Z ω = b} ∩ (X ⁻¹' A ∩ Y ⁻¹' B)) ≠ ⊤ := measure_ne_top P _
  have hfinR : ∫⁻ x in {ω | Z ω = b} ∩ X ⁻¹' A,
      ProbabilityTheory.condDistrib Y X P (X x) B ∂P ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (setLIntegral_mono' (g := fun _ ↦ 1) (hsZ.inter hsA) fun ω _ ↦ prob_le_one) ?_)
    simp [measure_lt_top]
  rw [← ENNReal.toReal_eq_toReal_iff' hfinL hfinR]
  have hmX : MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hsAmX : MeasurableSet[MeasurableSpace.comap X inferInstance] (X ⁻¹' A) := ⟨A, hA, rfl⟩
  let g : Ω → ℝ := fun ω ↦ (ProbabilityTheory.condDistrib Y X P (X ω)).real B
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] g := by
    have hg_meas : Measurable[MeasurableSpace.comap X inferInstance] g :=
      ((ProbabilityTheory.Kernel.measurable_coe _ hB).ennreal_toReal).comp
        (Measurable.of_comap_le le_rfl)
    exact hg_meas.stronglyMeasurable
  have hIndSet : CondIndepSet (MeasurableSpace.comap X inferInstance) hmX (Y ⁻¹' B) {ω | Z ω = b}
      P := by
    have hZpre : Z ⁻¹' {b} = {ω | Z ω = b} := rfl
    rw [← hZpre]
    exact (condIndepFun_iff_condIndepSet_preimage hY hZ).mp hInd B {b} hB
      (measurableSet_singleton b)
  have hce_prod : P⟦Y ⁻¹' B ∩ {ω | Z ω = b} | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P]
      P⟦Y ⁻¹' B | MeasurableSpace.comap X inferInstance⟧ *
        P⟦{ω | Z ω = b} | MeasurableSpace.comap X inferInstance⟧ :=
    (condIndepSet_iff _ hmX _ _ hsB hsZ P).mp hIndSet
  have hce_B : g =ᵐ[P] P⟦Y ⁻¹' B | MeasurableSpace.comap X inferInstance⟧ :=
    ProbabilityTheory.condDistrib_ae_eq_condExp hX hY hB
  have hindZ_int : Integrable ({ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const 1).indicator hsZ
  have hindBZ_int : Integrable ((Y ⁻¹' B ∩ {ω | Z ω = b}).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const 1).indicator (hsB.inter hsZ)
  have hgZ_int : Integrable (g * {ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ))) P := by
    refine hindZ_int.bdd_mul (hg_sm.mono hmX).aestronglyMeasurable (c := 1) ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hce_gZ : P[g * {ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap X inferInstance] =ᵐ[P]
      g * P⟦{ω | Z ω = b} | MeasurableSpace.comap X inferInstance⟧ :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hgZ_int hindZ_int
  have h_real_eq : ENNReal.toReal (P ({ω | Z ω = b} ∩ (X ⁻¹' A ∩ Y ⁻¹' B))) =
      ∫ ω in X ⁻¹' A, ((Y ⁻¹' B ∩ {ω | Z ω = b}).indicator (fun _ ↦ (1 : ℝ))) ω ∂P := by
    rw [setIntegral_indicator (hsB.inter hsZ), setIntegral_const, Measure.real, smul_eq_mul,
      mul_one]
    congr 2; ext ω; simp only [Set.mem_inter_iff]; tauto
  have h_ce1 := setIntegral_condExp hmX hindBZ_int hsAmX
  have h_ce2 := setIntegral_condExp hmX hgZ_int hsAmX
  have h_ae_eq : P⟦Y ⁻¹' B ∩ {ω | Z ω = b} | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P]
      P[g * {ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap X inferInstance] := by
    refine hce_prod.trans ?_
    exact (EventuallyEq.mul hce_B.symm EventuallyEq.rfl).trans hce_gZ.symm
  have h_int_eq : ∫ ω in X ⁻¹' A, ((Y ⁻¹' B ∩ {ω | Z ω = b}).indicator (fun _ ↦ (1 : ℝ))) ω ∂P =
      ∫ ω in X ⁻¹' A, (g * {ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P := by
    rw [← h_ce1, ← h_ce2]
    exact setIntegral_congr_ae hsA (h_ae_eq.mono fun ω hω _ ↦ hω)
  have h_rhs_eq : ∫ ω in X ⁻¹' A, (g * {ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ))) ω ∂P =
      ∫ ω in {ω | Z ω = b} ∩ X ⁻¹' A, g ω ∂P := by
    have hmul : (fun ω ↦ (g * {ω | Z ω = b}.indicator (fun _ ↦ (1 : ℝ))) ω) =
        {ω | Z ω = b}.indicator g := by
      ext ω; by_cases hω : Z ω = b <;> simp [hω]
    rw [hmul, setIntegral_indicator hsZ, Set.inter_comm]
  have h_lint_eq : ENNReal.toReal
      (∫⁻ x in {ω | Z ω = b} ∩ X ⁻¹' A, ProbabilityTheory.condDistrib Y X P (X x) B ∂P) =
      ∫ ω in {ω | Z ω = b} ∩ X ⁻¹' A, g ω ∂P := by
    have hg_eq : g = fun ω ↦ (ProbabilityTheory.condDistrib Y X P (X ω) B).toReal := rfl
    rw [hg_eq, ← integral_toReal]
    · exact ((ProbabilityTheory.Kernel.measurable_coe _ hB).comp hX).aemeasurable.restrict
    · exact Filter.Eventually.of_forall fun ω ↦ measure_lt_top _ _
  rw [h_real_eq, h_int_eq, h_rhs_eq, h_lint_eq]

/-- Cross-arm counterfactual identification: under conditional exogeneity `T̃^b ⟂ᵢ[X; P] Z` and
absolute continuity `(armMeasure P Z c).map X ≪ (armMeasure P Z b).map X`, the counterfactual
distribution `P_{T⟨b|c⟩}` coincides with `P_{T̃^b | Z = c}`. -/
theorem counterfactualMeasure_cross [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳} (hX : Measurable X)
    {b c : Bool} (hTb : Measurable (Tpot b)) (hInd : Tpot b ⟂ᵢ[X, hX; P] Z)
    (hac : (armMeasure P Z c).map X ≪ (armMeasure P Z b).map X) :
    counterfactualMeasure P Z (realizedTime Z Tpot) X b c =
      (armMeasure P Z c).map (Tpot b) := by
  have hae_T : realizedTime Z Tpot =ᵐ[armMeasure P Z b] Tpot b :=
    realizedOutcome_ae_eq_arm P hZ Tpot b
  have hκ_b : ProbabilityTheory.condDistrib (realizedTime Z Tpot) X (armMeasure P Z b) =
      ProbabilityTheory.condDistrib (Tpot b) X (armMeasure P Z b) :=
    ProbabilityTheory.condDistrib_congr_left hae_T
  have h1 :
      ProbabilityTheory.condDistrib (Tpot b) X (armMeasure P Z b) =ᵐ[(armMeasure P Z b).map X]
        ProbabilityTheory.condDistrib (Tpot b) X P :=
    condDistrib_armMeasure_ae_eq_of_condIndepFun hZ hX hTb hInd b
  have h2 :
      ProbabilityTheory.condDistrib (Tpot b) X (armMeasure P Z c) =ᵐ[(armMeasure P Z c).map X]
        ProbabilityTheory.condDistrib (Tpot b) X P :=
    condDistrib_armMeasure_ae_eq_of_condIndepFun hZ hX hTb hInd c
  have hκ_ae : ProbabilityTheory.condDistrib (realizedTime Z Tpot) X (armMeasure P Z b)
      =ᵐ[(armMeasure P Z c).map X] ProbabilityTheory.condDistrib (Tpot b) X (armMeasure P Z c) := by
    rw [hκ_b]
    exact (hac.ae_eq h1).trans h2.symm
  rw [counterfactualMeasure_def, Measure.comp_congr hκ_ae,
    ProbabilityTheory.condDistrib_comp_map hX.aemeasurable hTb.aemeasurable]

/-- Survival-function form of cross-arm counterfactual identification:
`S_{T⟨b|c⟩} = S_{T̃^b | Z = c}`. -/
theorem survivalFun_counterfactualMeasure_cross [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → Bool} (hZ : Measurable Z) (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳}
    (hX : Measurable X) {b c : Bool} (hTb : Measurable (Tpot b)) (hInd : Tpot b ⟂ᵢ[X, hX; P] Z)
    (hac : (armMeasure P Z c).map X ≪ (armMeasure P Z b).map X) (t : ℝ) :
    ProbabilityTheory.survivalFun (counterfactualMeasure P Z (realizedTime Z Tpot) X b c) t =
      ProbabilityTheory.survivalFun ((armMeasure P Z c).map (Tpot b)) t := by
  rw [counterfactualMeasure_cross hZ Tpot hX hTb hInd hac]

/-- Composition effect integral representation: under conditional exogeneity, positive arm
probabilities, and `(armMeasure P Z true).map X ≪ (armMeasure P Z false).map X`,
`F_{T̃⁰|Z=0}(t) - F_{T̃⁰|Z=1}(t) = S_{T⟨0|1⟩}(t) - S_{T⟨0|0⟩}(t)`
`= ∫ F_{T⁰|X⁰=x}(t) dF_{X⁰}(x) - ∫ F_{T⁰|X⁰=x}(t) dF_{X¹}(x)`. -/
theorem compositionEffect_eq_cdf_integral [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → Bool} (hZ : Measurable Z) (Tpot : Bool → Ω → ℝ) {X : Ω → 𝒳}
    (hX : Measurable X) (hT0 : Measurable (Tpot false)) (hInd : Tpot false ⟂ᵢ[X, hX; P] Z)
    (h0 : P {ω | Z ω = false} ≠ 0) (h1 : P {ω | Z ω = true} ≠ 0)
    (hac : (armMeasure P Z true).map X ≪ (armMeasure P Z false).map X) (t : ℝ) :
    ProbabilityTheory.cdf ((armMeasure P Z false).map (Tpot false)) t -
        ProbabilityTheory.cdf ((armMeasure P Z true).map (Tpot false)) t =
      ProbabilityTheory.survivalFun
          (counterfactualMeasure P Z (realizedTime Z Tpot) X false true) t -
        ProbabilityTheory.survivalFun
          (counterfactualMeasure P Z (realizedTime Z Tpot) X false false) t ∧
      ProbabilityTheory.survivalFun
          (counterfactualMeasure P Z (realizedTime Z Tpot) X false true) t -
        ProbabilityTheory.survivalFun
          (counterfactualMeasure P Z (realizedTime Z Tpot) X false false) t =
      (∫ x, ProbabilityTheory.cdf
          (ProbabilityTheory.condDistrib (realizedTime Z Tpot) X (armMeasure P Z false) x) t
          ∂((armMeasure P Z false).map X)) -
        (∫ x, ProbabilityTheory.cdf
          (ProbabilityTheory.condDistrib (realizedTime Z Tpot) X (armMeasure P Z false) x) t
          ∂((armMeasure P Z true).map X)) := by
  have hs01 := survivalFun_counterfactualMeasure_cross (P := P) hZ Tpot hX hT0 hInd hac t
  have hs00 := survivalFun_counterfactualMeasure_self (P := P) hZ Tpot hX false hT0 t
  have hcdf00 := cdf_counterfactualMeasure (P := P) (Z := Z) (realizedTime Z Tpot) hX false h0 t
  have hcdf01 := cdf_counterfactualMeasure (P := P) (Z := Z) (realizedTime Z Tpot) hX false h1 t
  refine ⟨?_, ?_⟩
  · rw [hs01, hs00]
    simp only [ProbabilityTheory.survivalFun_def]; ring
  · rw [← hcdf00, ← hcdf01]
    simp only [ProbabilityTheory.survivalFun_def]; ring

end OaxacaBlinderAndCounterfactual

end

end Papers.arxiv_2306_11704
