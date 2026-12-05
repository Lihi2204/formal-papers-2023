module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.Analysis.Bochner.CramerWold

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.Basic

/-!
# Heyde Functional Equation and Conditional Symmetry

This module establishes the foundational definitions and preliminary lemmas for G.M. Feldman's
characterization theorem in `ℝⁿ` (`arXiv:2307.01132`):

1. **Conditional distribution symmetry and Heyde's functional equation**: characterizes when
   the regular conditional distribution `ProbabilityTheory.condDistrib L₂ L₁ P` of
   `L₂ = ξ₁ + α ξ₂` given `L₁ = ξ₁ + ξ₂` is symmetric (`(condDistrib L₂ L₁ P y).map (-id) = ...`
   almost surely) in terms of the Heyde functional equation
   `charFun μ₁ (u + v) * charFun μ₂ (u + α.adjoint v) =
    charFun μ₁ (u - v) * charFun μ₂ (u - α.adjoint v)`.
2. **Shift invariance, symmetrization, and the `α = -I` case**: proves invariance of Heyde's
   functional equation under admissible shifts `t₁ + α t₂ = 0`, preservation under symmetrization
   `μⱼ ∗ μⱼ.map (-id)`, and the characterization `μ₁ = μ₂` when `α = -I`.

## Main declarations

* `Papers.arxiv_2307_01132.IsCondDistribSymmetric`: symmetry of the regular conditional
  distribution of `L₂` given `L₁`.
* `Papers.arxiv_2307_01132.SatisfiesHeydeEq`: Heyde's functional equation for characteristic
  functions on a finite-dimensional real inner-product space.
* `Papers.arxiv_2307_01132.isCondDistribSymmetric_iff_satisfiesHeydeEq`: equivalence between
  conditional symmetry and Heyde's functional equation.
* `Papers.arxiv_2307_01132.isCondDistribSymmetric_sub_iff_eq`: `α = -I` characterization
  `μ₁ = μ₂`.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:129-139`: reflected measure `μ̄` and Dirac measure.
* `lem1` (`main.tex:155-162`): `isCondDistribSymmetric_iff_satisfiesHeydeEq`.
* `lem3` (`main.tex:197-201`): `isCondDistribSymmetric_sub_iff_eq`.
* `lem13`, Step 1 setup (`main.tex:225-232`): `satisfiesHeydeEq_symmetrize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section HeydeEquation

/-- Symmetry of the regular conditional distribution of `L₂` given `L₁`: for `(P.map L₁)`-almost
every `y`, the conditional distribution `condDistrib L₂ L₁ P y` is invariant under negation. -/
def IsCondDistribSymmetric {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [StandardBorelSpace E]
    (L₂ L₁ : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ᵐ y ∂(P.map L₁), (condDistrib L₂ L₁ P y).map (-id) = condDistrib L₂ L₁ P y

/-- Definitional unfolding of `IsCondDistribSymmetric`. -/
theorem isCondDistribSymmetric_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [StandardBorelSpace E]
    (L₂ L₁ : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    IsCondDistribSymmetric L₂ L₁ P =
      ∀ᵐ y ∂(P.map L₁), (condDistrib L₂ L₁ P y).map (-id) = condDistrib L₂ L₁ P y :=
  rfl

/-- Characterization of `IsCondDistribSymmetric` via reflection-invariance of conditional
distributions. -/
@[simp]
theorem isCondDistribSymmetric_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [StandardBorelSpace E]
    (L₂ L₁ : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    IsCondDistribSymmetric L₂ L₁ P ↔
      ∀ᵐ y ∂(P.map L₁), (condDistrib L₂ L₁ P y).map (-id) = condDistrib L₂ L₁ P y :=
  Iff.rfl

/-- Symmetry of the regular conditional distribution is equivalent to almost-everywhere
`Measure.IsNegInvariant` of `condDistrib L₂ L₁ P y`. -/
theorem isCondDistribSymmetric_iff_ae_isNegInvariant {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    (L₂ L₁ : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    IsCondDistribSymmetric L₂ L₁ P ↔
      ∀ᵐ y ∂(P.map L₁), (condDistrib L₂ L₁ P y).IsNegInvariant := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun y ↦ ?_)
  have hneg : (-id : E → E) = Neg.neg := by
    funext x
    rfl
  rw [hneg, Measure.isNegInvariant_iff_map_neg_eq_self]

/-- Heyde's functional equation for two measures `μ₁, μ₂` on a finite-dimensional real
inner-product space `E` with respect to a linear operator `α : E →ₗ[ℝ] E`. -/
def SatisfiesHeydeEq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (α : E →ₗ[ℝ] E) (μ₁ μ₂ : Measure E) : Prop :=
  ∀ u v : E,
    charFun μ₁ (u + v) * charFun μ₂ (u + LinearMap.adjoint α v) =
      charFun μ₁ (u - v) * charFun μ₂ (u - LinearMap.adjoint α v)

/-- Definitional unfolding of `SatisfiesHeydeEq`. -/
theorem satisfiesHeydeEq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (α : E →ₗ[ℝ] E) (μ₁ μ₂ : Measure E) :
    SatisfiesHeydeEq α μ₁ μ₂ =
      ∀ u v : E,
        charFun μ₁ (u + v) * charFun μ₂ (u + LinearMap.adjoint α v) =
          charFun μ₁ (u - v) * charFun μ₂ (u - LinearMap.adjoint α v) :=
  rfl

/-- Simp characterization of `SatisfiesHeydeEq`. -/
@[simp]
theorem satisfiesHeydeEq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (α : E →ₗ[ℝ] E) (μ₁ μ₂ : Measure E) :
    SatisfiesHeydeEq α μ₁ μ₂ ↔
      ∀ u v : E,
        charFun μ₁ (u + v) * charFun μ₂ (u + LinearMap.adjoint α v) =
          charFun μ₁ (u - v) * charFun μ₂ (u - LinearMap.adjoint α v) :=
  Iff.rfl

private lemma charFun_conv_dirac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (t y : E) :
    charFun (μ ∗ Measure.dirac t) y = charFun μ y * Complex.exp ((⟪t, y⟫ : ℂ) * I) := by
  rw [charFun_conv, charFun_dirac]

/-- Invariance of Heyde's functional equation under admissible shifts `t₁ + α t₂ = 0`. -/
theorem satisfiesHeydeEq_conv_dirac_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : E →ₗ[ℝ] E) (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {t₁ t₂ : E} (ht : t₁ + α t₂ = 0) :
    SatisfiesHeydeEq α (μ₁ ∗ Measure.dirac t₁) (μ₂ ∗ Measure.dirac t₂) ↔
      SatisfiesHeydeEq α μ₁ μ₂ := by
  have hphase : ∀ w : E,
      Complex.exp ((⟪t₁, w⟫ : ℂ) * I) *
        Complex.exp ((⟪t₂, LinearMap.adjoint α w⟫ : ℂ) * I) = 1 := by
    intro w
    rw [← Complex.exp_add, LinearMap.adjoint_inner_right, ← add_mul, ← Complex.ofReal_add,
      ← inner_add_left, ht, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · have huv := h u v
    rw [charFun_conv_dirac, charFun_conv_dirac, charFun_conv_dirac, charFun_conv_dirac] at huv
    have h1 :
        charFun μ₁ (u + v) * Complex.exp ((⟪t₁, u + v⟫ : ℂ) * I) *
          (charFun μ₂ (u + LinearMap.adjoint α v) *
            Complex.exp ((⟪t₂, u + LinearMap.adjoint α v⟫ : ℂ) * I)) =
        (charFun μ₁ (u + v) * charFun μ₂ (u + LinearMap.adjoint α v)) *
          (Complex.exp ((⟪t₁, u⟫ : ℂ) * I) * Complex.exp ((⟪t₂, u⟫ : ℂ) * I)) *
          (Complex.exp ((⟪t₁, v⟫ : ℂ) * I) *
            Complex.exp ((⟪t₂, LinearMap.adjoint α v⟫ : ℂ) * I)) := by
      simp only [inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    have h2 :
        charFun μ₁ (u - v) * Complex.exp ((⟪t₁, u - v⟫ : ℂ) * I) *
          (charFun μ₂ (u - LinearMap.adjoint α v) *
            Complex.exp ((⟪t₂, u - LinearMap.adjoint α v⟫ : ℂ) * I)) =
        (charFun μ₁ (u - v) * charFun μ₂ (u - LinearMap.adjoint α v)) *
          (Complex.exp ((⟪t₁, u⟫ : ℂ) * I) * Complex.exp ((⟪t₂, u⟫ : ℂ) * I)) *
          (Complex.exp ((⟪t₁, -v⟫ : ℂ) * I) *
            Complex.exp ((⟪t₂, LinearMap.adjoint α (-v)⟫ : ℂ) * I)) := by
      simp only [sub_eq_add_neg, inner_add_right, map_neg, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring
    rw [h1, h2, hphase v, hphase (-v), mul_one, mul_one] at huv
    have hne :
        Complex.exp ((⟪t₁, u⟫ : ℂ) * I) * Complex.exp ((⟪t₂, u⟫ : ℂ) * I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    exact mul_right_cancel₀ hne huv
  · rw [charFun_conv_dirac, charFun_conv_dirac, charFun_conv_dirac, charFun_conv_dirac]
    have h1 :
        charFun μ₁ (u + v) * Complex.exp ((⟪t₁, u + v⟫ : ℂ) * I) *
          (charFun μ₂ (u + LinearMap.adjoint α v) *
            Complex.exp ((⟪t₂, u + LinearMap.adjoint α v⟫ : ℂ) * I)) =
        (charFun μ₁ (u + v) * charFun μ₂ (u + LinearMap.adjoint α v)) *
          (Complex.exp ((⟪t₁, u⟫ : ℂ) * I) * Complex.exp ((⟪t₂, u⟫ : ℂ) * I)) *
          (Complex.exp ((⟪t₁, v⟫ : ℂ) * I) *
            Complex.exp ((⟪t₂, LinearMap.adjoint α v⟫ : ℂ) * I)) := by
      simp only [inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    have h2 :
        charFun μ₁ (u - v) * Complex.exp ((⟪t₁, u - v⟫ : ℂ) * I) *
          (charFun μ₂ (u - LinearMap.adjoint α v) *
            Complex.exp ((⟪t₂, u - LinearMap.adjoint α v⟫ : ℂ) * I)) =
        (charFun μ₁ (u - v) * charFun μ₂ (u - LinearMap.adjoint α v)) *
          (Complex.exp ((⟪t₁, u⟫ : ℂ) * I) * Complex.exp ((⟪t₂, u⟫ : ℂ) * I)) *
          (Complex.exp ((⟪t₁, -v⟫ : ℂ) * I) *
            Complex.exp ((⟪t₂, LinearMap.adjoint α (-v)⟫ : ℂ) * I)) := by
      simp only [sub_eq_add_neg, inner_add_right, map_neg, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring
    rw [h1, h2, h u v, hphase v, hphase (-v)]

/-- Preservation of Heyde's functional equation under symmetrization `μⱼ ∗ μⱼ.map (-id)`. -/
theorem satisfiesHeydeEq_symmetrize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : E →ₗ[ℝ] E) (μ₁ μ₂ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : SatisfiesHeydeEq α μ₁ μ₂) :
    SatisfiesHeydeEq α (μ₁ ∗ μ₁.map (-id)) (μ₂ ∗ μ₂.map (-id)) := by
  rw [satisfiesHeydeEq_iff]
  intro u v
  have hmap : ∀ (μ : Measure E) [IsFiniteMeasure μ] (y : E),
      charFun (μ.map (-id)) y = starRingEnd ℂ (charFun μ y) := by
    intro μ _ y
    have hneg : (-id : E → E) = Neg.neg := funext fun _ ↦ rfl
    rw [hneg, charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
    have hconj_int :
        starRingEnd ℂ (∫ x : E, Complex.exp ((⟪x, y⟫ : ℂ) * I) ∂μ) =
          ∫ x : E, starRingEnd ℂ (Complex.exp ((⟪x, y⟫ : ℂ) * I)) ∂μ :=
      (integral_conj).symm
    rw [hconj_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_conj]
    congr 1
    simp [inner_neg_left]
  rw [charFun_conv, charFun_conv, charFun_conv, charFun_conv, hmap, hmap, hmap, hmap]
  have hconj := congrArg (starRingEnd ℂ) (h u v)
  simp only [map_mul] at hconj
  calc charFun μ₁ (u + v) * (starRingEnd ℂ) (charFun μ₁ (u + v)) *
        (charFun μ₂ (u + LinearMap.adjoint α v) *
          (starRingEnd ℂ) (charFun μ₂ (u + LinearMap.adjoint α v)))
    _ = (charFun μ₁ (u + v) * charFun μ₂ (u + LinearMap.adjoint α v)) *
          ((starRingEnd ℂ) (charFun μ₁ (u + v)) *
            (starRingEnd ℂ) (charFun μ₂ (u + LinearMap.adjoint α v))) := by ring
    _ = (charFun μ₁ (u - v) * charFun μ₂ (u - LinearMap.adjoint α v)) *
          ((starRingEnd ℂ) (charFun μ₁ (u - v)) *
            (starRingEnd ℂ) (charFun μ₂ (u - LinearMap.adjoint α v))) := by
          rw [h u v, hconj]
    _ = charFun μ₁ (u - v) * (starRingEnd ℂ) (charFun μ₁ (u - v)) *
          (charFun μ₂ (u - LinearMap.adjoint α v) *
            (starRingEnd ℂ) (charFun μ₂ (u - LinearMap.adjoint α v))) := by ring

private lemma charFun_joint_linear_forms {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : E →ₗ[ℝ] E) {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P) (u v : E) :
    charFun (P.map fun ω ↦ (WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α (ξ₂ ω))))
        (WithLp.toLp 2 (u, v)) =
      charFun (P.map ξ₁) (u + v) * charFun (P.map ξ₂) (u + LinearMap.adjoint α v) := by
  have hα_meas : Measurable α := α.continuous_of_finiteDimensional.measurable
  have hpair_meas : Measurable fun ω ↦ WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α (ξ₂ ω)) :=
    (WithLp.measurable_toLp 2 (E × E)).comp ((hξ₁.add hξ₂).prodMk (hξ₁.add (hα_meas.comp hξ₂)))
  have hphase_meas : ∀ w : E, Measurable (fun x : E ↦ Complex.exp ((⟪x, w⟫ : ℂ) * I)) := fun w ↦
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable
  have hphase_pair_meas :
      Measurable (fun x : WithLp 2 (E × E) ↦
        Complex.exp ((⟪x, WithLp.toLp 2 (u, v)⟫ : ℂ) * I)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable
  rw [charFun_apply, integral_map hpair_meas.aemeasurable hphase_pair_meas.aestronglyMeasurable,
    charFun_apply, charFun_apply,
    integral_map hξ₁.aemeasurable (hphase_meas _).aestronglyMeasurable,
    integral_map hξ₂.aemeasurable (hphase_meas _).aestronglyMeasurable]
  have hsplit :
      (fun ω : Ω ↦ Complex.exp ((⟪WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α (ξ₂ ω)),
          WithLp.toLp 2 (u, v)⟫ : ℂ) * I)) =
      (fun ω : Ω ↦ Complex.exp ((⟪ξ₁ ω, u + v⟫ : ℂ) * I) *
        Complex.exp ((⟪ξ₂ ω, u + LinearMap.adjoint α v⟫ : ℂ) * I)) := by
    funext ω
    rw [WithLp.prod_inner_apply]
    simp only [inner_add_left, inner_add_right, LinearMap.adjoint_inner_right, Complex.ofReal_add]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hind_exp :
      IndepFun (fun ω : Ω ↦ Complex.exp ((⟪ξ₁ ω, u + v⟫ : ℂ) * I))
        (fun ω : Ω ↦ Complex.exp ((⟪ξ₂ ω, u + LinearMap.adjoint α v⟫ : ℂ) * I)) P :=
    hind.comp (hphase_meas (u + v)) (hphase_meas (u + LinearMap.adjoint α v))
  have hint1 : Integrable (fun ω : Ω ↦ Complex.exp ((⟪ξ₁ ω, u + v⟫ : ℂ) * I)) P := by
    refine Integrable.of_bound ((hphase_meas (u + v)).comp hξ₁).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hint2 :
      Integrable (fun ω : Ω ↦ Complex.exp ((⟪ξ₂ ω, u + LinearMap.adjoint α v⟫ : ℂ) * I)) P := by
    refine Integrable.of_bound
      ((hphase_meas (u + LinearMap.adjoint α v)).comp hξ₂).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  exact hind_exp.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable
    hint2.aestronglyMeasurable

/-- **Lemma 2.2 (`lem1`).** For independent `E`-valued random vectors `ξ₁, ξ₂` with distributions
`μ₁, μ₂` and an invertible linear operator `α`, the conditional distribution of
`L₂ = ξ₁ + α ξ₂` given `L₁ = ξ₁ + ξ₂` is symmetric if and only if `μ₁` and `μ₂` satisfy Heyde's
functional equation `SatisfiesHeydeEq α μ₁ μ₂`. -/
theorem isCondDistribSymmetric_iff_satisfiesHeydeEq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : E ≃ₗ[ℝ] E) {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P) :
    IsCondDistribSymmetric (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      SatisfiesHeydeEq α.toLinearMap (P.map ξ₁) (P.map ξ₂) := by
  let L₁ : Ω → E := fun ω ↦ ξ₁ ω + ξ₂ ω
  let L₂ : Ω → E := fun ω ↦ ξ₁ ω + α (ξ₂ ω)
  have hα_meas : Measurable (α : E → E) := α.toLinearMap.continuous_of_finiteDimensional.measurable
  have hL₁ : Measurable L₁ := hξ₁.add hξ₂
  have hL₂ : Measurable L₂ := hξ₁.add (hα_meas.comp hξ₂)
  have hmeas_neg : Measurable (fun ω ↦ WithLp.toLp 2 (L₁ ω, -L₂ ω)) :=
    (WithLp.measurable_toLp 2 (E × E)).comp (hL₁.prodMk hL₂.neg)
  have hmeas_pos : Measurable (fun ω ↦ WithLp.toLp 2 (L₁ ω, L₂ ω)) :=
    (WithLp.measurable_toLp 2 (E × E)).comp (hL₁.prodMk hL₂)
  have hstep1 :
      IsCondDistribSymmetric L₂ L₁ P ↔
        P.map (fun ω ↦ (L₁ ω, -L₂ ω)) = P.map (fun ω ↦ (L₁ ω, L₂ ω)) := by
    rw [isCondDistribSymmetric_iff]
    have hneg : (-id : E → E) = Neg.neg := funext fun _ ↦ rfl
    simp only [hneg]
    have hcomp :
        condDistrib (Neg.neg ∘ L₂) L₁ P =ᵐ[P.map L₁] (condDistrib L₂ L₁ P).map Neg.neg :=
      condDistrib_comp hL₁.aemeasurable hL₂.aemeasurable measurable_neg
    have hae_iff :
        (∀ᵐ y ∂(P.map L₁), (condDistrib L₂ L₁ P y).map Neg.neg = condDistrib L₂ L₁ P y) ↔
          condDistrib (Neg.neg ∘ L₂) L₁ P =ᵐ[P.map L₁] condDistrib L₂ L₁ P := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · filter_upwards [hcomp, h] with y hy1 hy2
        rw [hy1, ProbabilityTheory.Kernel.map_apply _ measurable_neg]
        exact hy2
      · filter_upwards [hcomp, h] with y hy1 hy2
        rw [← ProbabilityTheory.Kernel.map_apply _ measurable_neg, ← hy1]
        exact hy2
    rw [hae_iff, condDistrib_ae_eq_iff_measure_eq_compProd hL₁.aemeasurable
      (measurable_neg.comp hL₂).aemeasurable,
      compProd_map_condDistrib hL₁.aemeasurable hL₂.aemeasurable]
    rfl
  rw [hstep1]
  have hstep2 :
      P.map (fun ω ↦ (L₁ ω, -L₂ ω)) = P.map (fun ω ↦ (L₁ ω, L₂ ω)) ↔
        P.map (fun ω ↦ WithLp.toLp 2 (L₁ ω, -L₂ ω)) =
          P.map (fun ω ↦ WithLp.toLp 2 (L₁ ω, L₂ ω)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 :
          P.map (fun ω ↦ WithLp.toLp 2 (L₁ ω, -L₂ ω)) =
            (P.map (fun ω ↦ (L₁ ω, -L₂ ω))).map (WithLp.toLp 2) :=
        (Measure.map_map (WithLp.measurable_toLp 2 (E × E)) (hL₁.prodMk hL₂.neg)).symm
      have h2 :
          P.map (fun ω ↦ WithLp.toLp 2 (L₁ ω, L₂ ω)) =
            (P.map (fun ω ↦ (L₁ ω, L₂ ω))).map (WithLp.toLp 2) :=
        (Measure.map_map (WithLp.measurable_toLp 2 (E × E)) (hL₁.prodMk hL₂)).symm
      rw [h1, h2, h]
    · have h1 :
          (P.map (fun ω ↦ WithLp.toLp 2 (L₁ ω, -L₂ ω))).map (WithLp.ofLp) =
            P.map (fun ω ↦ (L₁ ω, -L₂ ω)) :=
        Measure.map_map (WithLp.measurable_ofLp 2 (E × E)) hmeas_neg
      have h2 :
          (P.map (fun ω ↦ WithLp.toLp 2 (L₁ ω, L₂ ω))).map (WithLp.ofLp) =
            P.map (fun ω ↦ (L₁ ω, L₂ ω)) :=
        Measure.map_map (WithLp.measurable_ofLp 2 (E × E)) hmeas_pos
      rw [← h1, ← h2, h]
  rw [hstep2]
  constructor
  · intro hmeas u v
    have hcf := congrArg
      (fun ν : Measure (WithLp 2 (E × E)) ↦ charFun ν (WithLp.toLp 2 (u, v))) hmeas
    have hneg_cf :
        charFun (P.map fun ω ↦ WithLp.toLp 2 (L₁ ω, -L₂ ω)) (WithLp.toLp 2 (u, v)) =
          charFun (P.map fun ω ↦ WithLp.toLp 2 (L₁ ω, L₂ ω)) (WithLp.toLp 2 (u, -v)) := by
      have hm : Measurable (fun x : WithLp 2 (E × E) ↦
          Complex.exp ((⟪x, WithLp.toLp 2 (u, v)⟫ : ℂ) * I)) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).measurable
      have hm' : Measurable (fun x : WithLp 2 (E × E) ↦
          Complex.exp ((⟪x, WithLp.toLp 2 (u, -v)⟫ : ℂ) * I)) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).measurable
      rw [charFun_apply, charFun_apply,
        integral_map hmeas_neg.aemeasurable hm.aestronglyMeasurable,
        integral_map hmeas_pos.aemeasurable hm'.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [WithLp.prod_inner_apply, inner_neg_left, inner_neg_right]
    rw [hneg_cf] at hcf
    dsimp only [L₁, L₂] at hcf
    change charFun (P.map fun ω ↦ WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α.toLinearMap (ξ₂ ω)))
        (WithLp.toLp 2 (u, -v)) =
      charFun (P.map fun ω ↦ WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α.toLinearMap (ξ₂ ω)))
        (WithLp.toLp 2 (u, v)) at hcf
    rw [charFun_joint_linear_forms α.toLinearMap hξ₁ hξ₂ hind u (-v),
      charFun_joint_linear_forms α.toLinearMap hξ₁ hξ₂ hind u v,
      map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hcf
    exact hcf.symm
  · intro hheyde
    apply Measure.ext_of_charFun
    ext w
    obtain ⟨⟨u, v⟩⟩ := w
    have hneg_cf :
        charFun (P.map fun ω ↦ WithLp.toLp 2 (L₁ ω, -L₂ ω)) (WithLp.toLp 2 (u, v)) =
          charFun (P.map fun ω ↦ WithLp.toLp 2 (L₁ ω, L₂ ω)) (WithLp.toLp 2 (u, -v)) := by
      have hm : Measurable (fun x : WithLp 2 (E × E) ↦
          Complex.exp ((⟪x, WithLp.toLp 2 (u, v)⟫ : ℂ) * I)) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).measurable
      have hm' : Measurable (fun x : WithLp 2 (E × E) ↦
          Complex.exp ((⟪x, WithLp.toLp 2 (u, -v)⟫ : ℂ) * I)) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).measurable
      rw [charFun_apply, charFun_apply,
        integral_map hmeas_neg.aemeasurable hm.aestronglyMeasurable,
        integral_map hmeas_pos.aemeasurable hm'.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [WithLp.prod_inner_apply, inner_neg_left, inner_neg_right]
    rw [hneg_cf]
    dsimp only [L₁, L₂]
    change charFun (P.map fun ω ↦ WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α.toLinearMap (ξ₂ ω)))
        (WithLp.toLp 2 (u, -v)) =
      charFun (P.map fun ω ↦ WithLp.toLp 2 (ξ₁ ω + ξ₂ ω, ξ₁ ω + α.toLinearMap (ξ₂ ω)))
        (WithLp.toLp 2 (u, v))
    rw [charFun_joint_linear_forms α.toLinearMap hξ₁ hξ₂ hind u (-v),
      charFun_joint_linear_forms α.toLinearMap hξ₁ hξ₂ hind u v,
      map_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact (hheyde u v).symm

/-- **Lemma 2.4 (`lem3`).** For independent `E`-valued random vectors `ξ₁, ξ₂` with distributions
`μ₁, μ₂`, the conditional distribution of `L₂ = ξ₁ - ξ₂` given `L₁ = ξ₁ + ξ₂` is symmetric if and
only if `μ₁ = μ₂`. -/
theorem isCondDistribSymmetric_sub_iff_eq {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ξ₁ ξ₂ : Ω → E} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂)
    (hind : IndepFun ξ₁ ξ₂ P) :
    IsCondDistribSymmetric (fun ω ↦ ξ₁ ω - ξ₂ ω) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      P.map ξ₁ = P.map ξ₂ := by
  let negEquiv : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective (-LinearMap.id) ⟨neg_injective, neg_surjective⟩
  have hsub_eq : (fun ω ↦ ξ₁ ω - ξ₂ ω) = (fun ω ↦ ξ₁ ω + negEquiv (ξ₂ ω)) := by
    funext ω
    exact sub_eq_add_neg (ξ₁ ω) (ξ₂ ω)
  rw [hsub_eq, isCondDistribSymmetric_iff_satisfiesHeydeEq negEquiv hξ₁ hξ₂ hind]
  have hadj : LinearMap.adjoint negEquiv.toLinearMap = -LinearMap.id := by
    ext x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    change ⟪-y, x⟫ = ⟪y, -x⟫
    simp [inner_neg_left, inner_neg_right]
  rw [satisfiesHeydeEq_iff]
  simp only [hadj, LinearMap.neg_apply, LinearMap.id_coe, id_eq, ← sub_eq_add_neg, sub_neg_eq_add]
  have _ : IsProbabilityMeasure (P.map ξ₁) :=
    ⟨by rw [Measure.map_apply hξ₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map ξ₂) :=
    ⟨by rw [Measure.map_apply hξ₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨fun h ↦ ?_, fun h u v ↦ by rw [h, mul_comm]⟩
  apply Measure.ext_of_charFun
  ext y
  have hy := h ((1 / 2 : ℝ) • y) ((1 / 2 : ℝ) • y)
  have hhalf : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by
    rw [← add_smul]
    norm_num
  rw [hhalf, sub_self, charFun_zero, charFun_zero] at hy
  simp only [probReal_univ, Complex.ofReal_one, mul_one, one_mul] at hy
  exact hy

end HeydeEquation

end Papers.arxiv_2307_01132
