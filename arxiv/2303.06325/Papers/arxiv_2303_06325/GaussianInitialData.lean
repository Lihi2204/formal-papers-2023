module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_06325.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Lanford–Lebowitz–Lieb Borel–Cantelli Criterion and Gaussian Initial Data

Probabilistic initial-data theory on the infinite lattice configuration space `ℂ^{ℤ^d}`, proved
under standard Lean axioms:

* Translation shifts `latticeShift` and translation-invariant measures
  `IsTranslationInvariantMeasure` on `(Fin d → ℤ) → ℂ`.
* Uniform moment bounds `HasUniformMomentBound`, tail events `growthViolationEvent`, the
  Lanford–Lebowitz–Lieb Borel–Cantelli criterion `lanford_lebowitz_lieb`, and almost-sure
  membership `ae_mem_powerLawSpace_of_uniform_moment` in `X_{1/a}`.
* Centered translation-invariant complex Gaussian processes
  `IsCenteredTranslationInvariantGaussian`, uniform `L^ξ` moment bounds for translation-invariant
  Gaussian processes via Fernique's theorem, and almost-sure initial data membership
  `almost_sure_initial_data_gaussian` in `X_{1/2 - c}` for `c ∈ (0, 1/2)`.
* An explicit i.i.d. standard complex Gaussian product measure `iidComplexGaussianMeasure` on
  `ℂ^{ℤ^d}` instantiating `IsCenteredTranslationInvariantGaussian`, together with the sharpness
  theorem `not_ae_mem_powerLawSpace_iidComplexGaussian_of_half_le` showing that `X_{1/2 - c}` has
  measure zero whenever `c ≥ 1/2`.

## Main declarations

* `Papers.arxiv_2303_06325.latticeShift`,
  `Papers.arxiv_2303_06325.IsTranslationInvariantMeasure`
* `Papers.arxiv_2303_06325.HasUniformMomentBound`,
  `Papers.arxiv_2303_06325.growthViolationEvent`,
  `Papers.arxiv_2303_06325.lanford_lebowitz_lieb`,
  `Papers.arxiv_2303_06325.ae_mem_powerLawSpace_of_uniform_moment`
* `Papers.arxiv_2303_06325.IsCenteredTranslationInvariantGaussian`,
  `Papers.arxiv_2303_06325.hasUniformMomentBound_of_gaussianProcess`,
  `Papers.arxiv_2303_06325.almost_sure_initial_data_gaussian`,
  `Papers.arxiv_2303_06325.almost_sure_initial_data_centered_gaussian`
* `Papers.arxiv_2303_06325.stdComplexGaussian`,
  `Papers.arxiv_2303_06325.iidComplexGaussianMeasure`,
  `Papers.arxiv_2303_06325.isCenteredTranslationInvariantGaussian_iidComplexGaussian`,
  `Papers.arxiv_2303_06325.iidComplexGaussian_powerLawSpace_eq_zero_of_half_le`,
  `Papers.arxiv_2303_06325.not_ae_mem_powerLawSpace_iidComplexGaussian_of_half_le`

## Source correspondence

* `arXiv:2303.06325v1`, Section 1 (p. 2): zero probability of `ℓ^∞(ℤ^d)` initial data under
  translation-invariant Gaussian measures.
* `arXiv:2303.06325v1`, Section 7 (`sec:random-initial-data`): Proposition 7.1
  (`proposition:lanford-et-al`), equation `ineq:uniform-moment-bound`, Theorem 7.3(1)
  (`thm:almost-sure-initial-data`), and its Gaussian proof (`bound:uniform-moment-ell`).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Lattice shifts and translation-invariant measures on `ℂ^{ℤ^d}` -/

/-- Spatial translation `(τ_a ψ)(x) = ψ(x + a)` on lattice configurations `ψ : ℤ^d → ℂ`. -/
def latticeShift {d : ℕ} (a : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) : (Fin d → ℤ) → ℂ :=
  fun x ↦ ψ (x + a)

theorem latticeShift_def {d : ℕ} (a : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) :
    latticeShift a ψ = fun x ↦ ψ (x + a) := by rfl

@[simp]
theorem latticeShift_apply {d : ℕ} (a : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    latticeShift a ψ x = ψ (x + a) := by rfl

@[simp]
theorem latticeShift_zero {d : ℕ} (ψ : (Fin d → ℤ) → ℂ) :
    latticeShift (0 : Fin d → ℤ) ψ = ψ := by
  ext x
  simp

theorem latticeShift_comp {d : ℕ} (a b : Fin d → ℤ) :
    latticeShift a ∘ latticeShift b = latticeShift (a + b) := by
  ext ψ x
  simp [add_assoc]

theorem continuous_latticeShift {d : ℕ} (a : Fin d → ℤ) :
    Continuous (latticeShift a) :=
  continuous_pi fun x ↦ continuous_apply (x + a)

theorem measurable_latticeShift {d : ℕ} (a : Fin d → ℤ) :
    Measurable (latticeShift a) :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (x + a)

/-- A measure `μ` on `ℂ^{ℤ^d}` is translation-invariant if its pushforward under every spatial
shift `latticeShift a` equals `μ`. -/
def IsTranslationInvariantMeasure {d : ℕ} (μ : Measure ((Fin d → ℤ) → ℂ)) : Prop :=
  ∀ a : Fin d → ℤ, μ.map (latticeShift a) = μ

@[simp]
theorem isTranslationInvariantMeasure_iff {d : ℕ} (μ : Measure ((Fin d → ℤ) → ℂ)) :
    IsTranslationInvariantMeasure μ ↔ ∀ a : Fin d → ℤ, μ.map (latticeShift a) = μ := by rfl

theorem IsTranslationInvariantMeasure.map_eval_eq {d : ℕ}
    {μ : Measure ((Fin d → ℤ) → ℂ)} (htrans : IsTranslationInvariantMeasure μ)
    (x : Fin d → ℤ) :
    μ.map (fun ψ ↦ ψ x) = μ.map (fun ψ ↦ ψ 0) := by
  have hcomp : ((fun ψ : (Fin d → ℤ) → ℂ ↦ ψ 0) ∘ latticeShift x) = fun ψ ↦ ψ x := by
    ext ψ
    simp
  calc μ.map (fun ψ ↦ ψ x)
      = μ.map ((fun ψ : (Fin d → ℤ) → ℂ ↦ ψ 0) ∘ latticeShift x) := by rw [hcomp]
    _ = (μ.map (latticeShift x)).map (fun ψ ↦ ψ 0) :=
        (Measure.map_map (measurable_pi_apply 0) (measurable_latticeShift x)).symm
    _ = μ.map (fun ψ ↦ ψ 0) := by rw [htrans x]

/-! ### Uniform moment bounds and the Lanford–Lebowitz–Lieb Borel–Cantelli criterion -/

/-- Uniform `ξ`-th single-site moment condition `sup_{x ∈ ℤ^d} ∫ |ψ(x)|^ξ dμ < ∞`, guarding both
sitewise Bochner integrability and boundedness above of the family of moments. -/
def HasUniformMomentBound {d : ℕ} (ξ : ℝ) (μ : Measure ((Fin d → ℤ) → ℂ)) : Prop :=
  (∀ x : Fin d → ℤ, Integrable (fun ψ ↦ ‖ψ x‖ ^ ξ) μ) ∧
    BddAbove (range fun x : Fin d → ℤ ↦ ∫ ψ, ‖ψ x‖ ^ ξ ∂μ)

@[simp]
theorem hasUniformMomentBound_iff {d : ℕ} (ξ : ℝ) (μ : Measure ((Fin d → ℤ) → ℂ)) :
    HasUniformMomentBound ξ μ ↔
      (∀ x : Fin d → ℤ, Integrable (fun ψ ↦ ‖ψ x‖ ^ ξ) μ) ∧
        BddAbove (range fun x : Fin d → ℤ ↦ ∫ ψ, ‖ψ x‖ ^ ξ ∂μ) := by rfl

theorem hasUniformMomentBound_iff_exists_le {d : ℕ} (ξ : ℝ)
    (μ : Measure ((Fin d → ℤ) → ℂ)) :
    HasUniformMomentBound ξ μ ↔
      ∃ C : ℝ, (∀ x : Fin d → ℤ, Integrable (fun ψ ↦ ‖ψ x‖ ^ ξ) μ) ∧
        ∀ x : Fin d → ℤ, (∫ ψ, ‖ψ x‖ ^ ξ ∂μ) ≤ C := by
  rw [hasUniformMomentBound_iff, BddAbove, Set.Nonempty]
  constructor
  · rintro ⟨hint, C, hC⟩
    exact ⟨C, hint, forall_mem_range.mp hC⟩
  · rintro ⟨C, hint, hC⟩
    exact ⟨hint, C, forall_mem_range.mpr hC⟩

/-- Single-site polynomial growth violation event
`{ψ : ℤ^d → ℂ | |ψ(x)| ⟨x⟩^{-1/a} > 1}` at lattice site `x`. -/
def growthViolationEvent {d : ℕ} (a : ℝ) (x : Fin d → ℤ) : Set ((Fin d → ℤ) → ℂ) :=
  {ψ | 1 < ‖ψ x‖ * japaneseBracket x ^ (-(1 / a))}

theorem growthViolationEvent_def {d : ℕ} (a : ℝ) (x : Fin d → ℤ) :
    growthViolationEvent a x = {ψ | 1 < ‖ψ x‖ * japaneseBracket x ^ (-(1 / a))} := by rfl

@[simp]
theorem mem_growthViolationEvent_iff {d : ℕ} (a : ℝ) (x : Fin d → ℤ)
    (ψ : (Fin d → ℤ) → ℂ) :
    ψ ∈ growthViolationEvent a x ↔ 1 < ‖ψ x‖ * japaneseBracket x ^ (-(1 / a)) := by rfl

theorem measurableSet_growthViolationEvent {d : ℕ} (a : ℝ) (x : Fin d → ℤ) :
    MeasurableSet (growthViolationEvent a x) :=
  measurableSet_lt measurable_const (((measurable_pi_apply x).norm).mul_const _)

private lemma measure_growthViolationEvent_le {d : ℕ} {μ : Measure ((Fin d → ℤ) → ℂ)}
    {a ξ C : ℝ} {x : Fin d → ℤ} (hξ : 0 < ξ)
    (hint : Integrable (fun ψ ↦ ‖ψ x‖ ^ ξ) μ)
    (hbound : (∫ ψ, ‖ψ x‖ ^ ξ ∂μ) ≤ C) :
    μ (growthViolationEvent a x) ≤ ENNReal.ofReal (C * japaneseBracket x ^ (-(ξ / a))) := by
  have hjb_pos : 0 < japaneseBracket x := japaneseBracket_pos x
  let r : ℝ := japaneseBracket x ^ (ξ / a)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hjb_pos (ξ / a)
  have hsub : growthViolationEvent a x ⊆
      {ψ : (Fin d → ℤ) → ℂ | ENNReal.ofReal r ≤ ENNReal.ofReal (‖ψ x‖ ^ ξ)} := by
    intro ψ hψ
    rw [mem_growthViolationEvent_iff] at hψ
    apply ENNReal.ofReal_le_ofReal
    have hpow_pos : 0 < japaneseBracket x ^ (1 / a) := Real.rpow_pos_of_pos hjb_pos (1 / a)
    have hlt : japaneseBracket x ^ (1 / a) < ‖ψ x‖ := by
      have hmul := mul_lt_mul_of_pos_right hψ hpow_pos
      rw [one_mul, mul_assoc, ← Real.rpow_add hjb_pos, neg_add_cancel, Real.rpow_zero,
        mul_one] at hmul
      exact hmul
    calc r
        = (japaneseBracket x ^ (1 / a)) ^ ξ := by
          dsimp [r]
          rw [← Real.rpow_mul hjb_pos.le, one_div_mul_eq_div]
      _ ≤ ‖ψ x‖ ^ ξ := Real.rpow_le_rpow hpow_pos.le hlt.le hξ.le
  have hmeas_f : Measurable fun ψ : (Fin d → ℤ) → ℂ ↦ ENNReal.ofReal (‖ψ x‖ ^ ξ) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply x).norm).pow_const ξ)
  have hmarkov : ENNReal.ofReal r * μ (growthViolationEvent a x) ≤ ENNReal.ofReal C := by
    calc ENNReal.ofReal r * μ (growthViolationEvent a x)
        ≤ ENNReal.ofReal r *
            μ {ψ : (Fin d → ℤ) → ℂ | ENNReal.ofReal r ≤ ENNReal.ofReal (‖ψ x‖ ^ ξ)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ ψ, ENNReal.ofReal (‖ψ x‖ ^ ξ) ∂μ :=
          mul_meas_ge_le_lintegral hmeas_f (ENNReal.ofReal r)
      _ = ENNReal.ofReal (∫ ψ, ‖ψ x‖ ^ ξ ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun ψ ↦ Real.rpow_nonneg (norm_nonneg _) ξ)).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hbound
  have hprod : ENNReal.ofReal C =
      ENNReal.ofReal r * ENNReal.ofReal (C * japaneseBracket x ^ (-(ξ / a))) := by
    rw [← ENNReal.ofReal_mul hr_pos.le]
    congr 1
    dsimp [r]
    calc C
        = C * (japaneseBracket x ^ (ξ / a) * japaneseBracket x ^ (-(ξ / a))) := by
          rw [← Real.rpow_add hjb_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ = japaneseBracket x ^ (ξ / a) * (C * japaneseBracket x ^ (-(ξ / a))) := by ring
  rw [hprod] at hmarkov
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr_pos).ne'
    ENNReal.ofReal_ne_top).mp hmarkov

/-- Lanford–Lebowitz–Lieb Borel–Cantelli criterion: if a measure `μ` on `ℂ^{ℤ^d}` (`d ≥ 1`)
satisfies a uniform `ξ`-th moment bound with `ξ > a d` and `a > 0`, then for every bijective
enumeration `enum : ℕ → ℤ^d`, the upper limit of `growthViolationEvent a (enum n)` has `μ`-measure
zero. -/
theorem lanford_lebowitz_lieb {d : ℕ} [NeZero d] {μ : Measure ((Fin d → ℤ) → ℂ)}
    {a ξ : ℝ} (ha : 0 < a) (hξ : a * (d : ℝ) < ξ)
    (hmom : HasUniformMomentBound ξ μ) {enum : ℕ → Fin d → ℤ}
    (henum : Function.Bijective enum) :
    μ (limsup (fun n ↦ growthViolationEvent a (enum n)) atTop) = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hξ_pos : 0 < ξ := (mul_pos ha hd_pos).trans hξ
  have hd_lt : (d : ℝ) < ξ / a := (lt_div_iff₀ ha).mpr (by linarith)
  obtain ⟨C₀, hint, hC₀⟩ := (hasUniformMomentBound_iff_exists_le ξ μ).mp hmom
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC : ∀ x : Fin d → ℤ, (∫ ψ, ‖ψ x‖ ^ ξ ∂μ) ≤ C :=
    fun x ↦ (hC₀ x).trans (le_max_left C₀ 0)
  have hsum_lat : Summable fun x : Fin d → ℤ ↦ C * japaneseBracket x ^ (-(ξ / a)) :=
    (summable_japaneseBracket_rpow_neg hd_lt).mul_left C
  have hsum_nat : Summable fun n : ℕ ↦ C * japaneseBracket (enum n) ^ (-(ξ / a)) :=
    (Equiv.ofBijective enum henum).summable_iff.mpr hsum_lat
  have hterm_nn : ∀ n : ℕ, 0 ≤ C * japaneseBracket (enum n) ^ (-(ξ / a)) :=
    fun n ↦ mul_nonneg hC_nn (Real.rpow_nonneg (japaneseBracket_pos (enum n)).le _)
  have htsum_lt_top : ∑' n : ℕ, μ (growthViolationEvent a (enum n)) < ⊤ := by
    calc ∑' n : ℕ, μ (growthViolationEvent a (enum n))
        ≤ ∑' n : ℕ, ENNReal.ofReal (C * japaneseBracket (enum n) ^ (-(ξ / a))) :=
          tsum_le_tsum fun n ↦
            measure_growthViolationEvent_le hξ_pos (hint (enum n)) (hC (enum n))
      _ = ENNReal.ofReal (∑' n : ℕ, C * japaneseBracket (enum n) ^ (-(ξ / a))) :=
          (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_nat).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact measure_limsup_atTop_eq_zero htsum_lt_top.ne

private lemma infinite_lattice (d : ℕ) [NeZero d] : Infinite (Fin d → ℤ) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  infer_instance

/-- Almost-sure polynomial growth bound from uniform moments: if `a > 0`, `ξ > a d`, and `μ` has a
uniform `ξ`-th single-site moment bound, then `μ`-almost every configuration belongs to the
power-law sequence space `X_{1/a}`. -/
theorem ae_mem_powerLawSpace_of_uniform_moment {d : ℕ} [NeZero d]
    {μ : Measure ((Fin d → ℤ) → ℂ)} {a ξ : ℝ}
    (ha : 0 < a) (hξ : a * (d : ℝ) < ξ) (hmom : HasUniformMomentBound ξ μ) :
    ∀ᵐ ψ ∂μ, ψ ∈ powerLawSpace d (1 / a) := by
  have : Infinite (Fin d → ℤ) := infinite_lattice d
  obtain ⟨hD⟩ := nonempty_denumerable (Fin d → ℤ)
  let e : ℕ ≃ (Fin d → ℤ) := (@Denumerable.eqv (Fin d → ℤ) hD).symm
  have hnull : μ (limsup (fun n ↦ growthViolationEvent a (e n)) atTop) = 0 :=
    lanford_lebowitz_lieb ha hξ hmom e.bijective
  rw [ae_iff]
  refine measure_mono_null (fun ψ hψ ↦ ?_) hnull
  rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro N
  by_contra hnone
  push Not at hnone
  apply hψ
  rw [mem_powerLawSpace_iff]
  let boundFn : ℕ → ℝ := fun n ↦ ‖ψ (e n)‖ * powerLawWeight d (1 / a) (e n)
  refine ⟨1 + ∑ n ∈ Finset.range N, boundFn n, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, rfl⟩ := e.surjective x
  have hterm_nn : ∀ k : ℕ, 0 ≤ boundFn k :=
    fun k ↦ mul_nonneg (norm_nonneg _) (powerLawWeight_pos d (1 / a) (e k)).le
  by_cases hn : N ≤ n
  · have hle1 : boundFn n ≤ 1 := by
      have hnot := hnone n hn
      rw [mem_growthViolationEvent_iff, not_lt] at hnot
      simpa [boundFn, powerLawWeight_apply] using hnot
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, boundFn k :=
      Finset.sum_nonneg fun k _ ↦ hterm_nn k
    linarith
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle_sum : boundFn n ≤ ∑ k ∈ Finset.range N, boundFn k :=
      Finset.single_le_sum (fun k _ ↦ hterm_nn k) hmem
    linarith

/-- Measurability of the power-law weighted sequence space `X_p` inside the product Borel
`σ`-algebra on `ℂ^{ℤ^d}`. -/
theorem measurableSet_powerLawSpace (d : ℕ) (p : ℝ) :
    MeasurableSet (powerLawSpace d p) := by
  have heq : powerLawSpace d p =
      ⋃ M : ℕ, ⋂ x : Fin d → ℤ,
        {ψ : (Fin d → ℤ) → ℂ | ‖ψ x‖ * powerLawWeight d p x ≤ (M : ℝ)} := by
    ext ψ
    rw [mem_powerLawSpace_iff, mem_iUnion]
    simp only [mem_iInter, mem_ofPred]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨M, hCM⟩ := exists_nat_ge C
      exact ⟨M, fun x ↦ (hC ⟨x, rfl⟩).trans hCM⟩
    · rintro ⟨M, hM⟩
      exact ⟨M, forall_mem_range.mpr hM⟩
  rw [heq]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun x ↦ ?_
  exact measurableSet_le (((measurable_pi_apply x).norm).mul_const _) measurable_const

/-! ### Centered translation-invariant Gaussian processes and almost-sure initial data -/

/-- A probability measure `μ` on `ℂ^{ℤ^d}` is a centered, translation-invariant complex Gaussian
process if coordinate evaluations form an `ℝ`-Gaussian process, every single-site expectation
vanishes, and `μ` is invariant under lattice translations. -/
def IsCenteredTranslationInvariantGaussian {d : ℕ}
    (μ : Measure ((Fin d → ℤ) → ℂ)) : Prop :=
  IsGaussianProcess (fun (x : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) ↦ ψ x) μ ∧
    (∀ x : Fin d → ℤ, ∫ ψ, ψ x ∂μ = 0) ∧
    IsTranslationInvariantMeasure μ

@[simp]
theorem isCenteredTranslationInvariantGaussian_iff {d : ℕ}
    (μ : Measure ((Fin d → ℤ) → ℂ)) :
    IsCenteredTranslationInvariantGaussian μ ↔
      IsGaussianProcess (fun (x : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) ↦ ψ x) μ ∧
        (∀ x : Fin d → ℤ, ∫ ψ, ψ x ∂μ = 0) ∧
        IsTranslationInvariantMeasure μ := by rfl

/-- Every translation-invariant complex Gaussian process on `ℤ^d` satisfies
`HasUniformMomentBound` of every positive order `ξ > 0` by Fernique's integrability theorem and
shift invariance of single-site marginals. -/
theorem hasUniformMomentBound_of_gaussianProcess {d : ℕ}
    {μ : Measure ((Fin d → ℤ) → ℂ)}
    (hgauss : IsGaussianProcess (fun (x : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) ↦ ψ x) μ)
    (htrans : IsTranslationInvariantMeasure μ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasUniformMomentBound ξ μ := by
  rw [hasUniformMomentBound_iff_exists_le]
  refine ⟨∫ ψ, ‖ψ 0‖ ^ ξ ∂μ, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hmem : MemLp (fun ψ : (Fin d → ℤ) → ℂ ↦ ψ x) (ENNReal.ofReal ξ) μ :=
      (hgauss.hasGaussianLaw_eval x).memLp ENNReal.ofReal_ne_top
    have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hξ).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hξ.le] at hint
  · have hmeas0 : StronglyMeasurable fun z : ℂ ↦ ‖z‖ ^ ξ :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hξ.le).stronglyMeasurable
    have heq : ∫ ψ, ‖ψ x‖ ^ ξ ∂μ = ∫ ψ, ‖ψ 0‖ ^ ξ ∂μ := by
      calc ∫ ψ, ‖ψ x‖ ^ ξ ∂μ
          = ∫ z, ‖z‖ ^ ξ ∂(μ.map (fun ψ ↦ ψ x)) :=
            (integral_map_of_stronglyMeasurable (f := fun z : ℂ ↦ ‖z‖ ^ ξ)
              (measurable_pi_apply (X := fun _ : Fin d → ℤ ↦ ℂ) x) hmeas0).symm
        _ = ∫ z, ‖z‖ ^ ξ ∂(μ.map (fun ψ ↦ ψ 0)) := by rw [htrans.map_eval_eq x]
        _ = ∫ ψ, ‖ψ 0‖ ^ ξ ∂μ :=
            integral_map_of_stronglyMeasurable (f := fun z : ℂ ↦ ‖z‖ ^ ξ)
              (measurable_pi_apply (X := fun _ : Fin d → ℤ ↦ ℂ) (0 : Fin d → ℤ)) hmeas0
    exact heq.le

/-- Every translation-invariant complex Gaussian process on `ℤ^d` (`d ≥ 1`) assigns full
probability to `X_{1/2 - c}` for every `c ∈ (0, 1/2)`. -/
theorem almost_sure_initial_data_gaussian {d : ℕ} [NeZero d]
    {μ : Measure ((Fin d → ℤ) → ℂ)}
    (hgauss : IsGaussianProcess (fun (x : Fin d → ℤ) (ψ : (Fin d → ℤ) → ℂ) ↦ ψ x) μ)
    (htrans : IsTranslationInvariantMeasure μ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ψ ∂μ, ψ ∈ powerLawSpace d (1 / 2 - c) := by
  have hsub : 0 < 1 / 2 - c := sub_pos.mpr hc.2
  let a : ℝ := (1 / 2 - c)⁻¹
  have ha : 0 < a := inv_pos.mpr hsub
  have ha_gt_two : 2 < a := by
    dsimp [a]
    rw [lt_inv_comm₀ two_pos hsub]
    linarith [hc.1]
  let ξ : ℝ := a * (d : ℝ) + 1
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hξ_gt : a * (d : ℝ) < ξ := by dsimp [ξ]; linarith
  have hξ_pos : 0 < ξ := by linarith [mul_nonneg (zero_lt_two.trans ha_gt_two).le hd_nn]
  have hmom : HasUniformMomentBound ξ μ :=
    hasUniformMomentBound_of_gaussianProcess hgauss htrans hξ_pos
  have hae := ae_mem_powerLawSpace_of_uniform_moment ha hξ_gt hmom
  have hinv : 1 / a = 1 / 2 - c := by
    dsimp [a]
    rw [one_div, inv_inv]
  rwa [hinv] at hae

/-- Specialization of `almost_sure_initial_data_gaussian` to centered, translation-invariant
complex Gaussian processes on `ℤ^d`, matching the first class of random initial data. -/
theorem almost_sure_initial_data_centered_gaussian {d : ℕ} [NeZero d]
    {μ : Measure ((Fin d → ℤ) → ℂ)}
    (hμ : IsCenteredTranslationInvariantGaussian μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∀ᵐ ψ ∂μ, ψ ∈ powerLawSpace d (1 / 2 - c) :=
  almost_sure_initial_data_gaussian hμ.1 hμ.2.2 hc

/-- Under a centered, translation-invariant complex Gaussian process on `ℤ^d` (`d ≥ 1`), the
weighted sequence space `X_{1/2 - c}` has full probability `μ (X_{1/2 - c}) = 1` for every
`c ∈ (0, 1/2)`. -/
theorem measure_powerLawSpace_eq_one_of_centered_gaussian {d : ℕ} [NeZero d]
    {μ : Measure ((Fin d → ℤ) → ℂ)}
    (hμ : IsCenteredTranslationInvariantGaussian μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    μ (powerLawSpace d (1 / 2 - c)) = 1 := by
  have : IsProbabilityMeasure μ := hμ.1.isProbabilityMeasure
  have hae := almost_sure_initial_data_centered_gaussian hμ hc
  have hcompl : μ (powerLawSpace d (1 / 2 - c))ᶜ = 0 := ae_iff.mp hae
  have hprob := prob_compl_eq_one_sub (μ := μ) (measurableSet_powerLawSpace d (1 / 2 - c))
  rw [hcompl] at hprob
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hprob.symm)

/-! ### Explicit i.i.d. complex Gaussian witness and sharpness at `c ≥ 1/2` -/

/-- Standard circularly symmetric complex Gaussian measure on `ℂ` with independent `N(0, 1)` real
and imaginary parts. -/
noncomputable def stdComplexGaussian : Measure ℂ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.equivRealProdCLM.symm

theorem stdComplexGaussian_def :
    stdComplexGaussian =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.equivRealProdCLM.symm := by rfl

instance instIsGaussianStdComplexGaussian : IsGaussian stdComplexGaussian := by
  rw [stdComplexGaussian_def]
  infer_instance

instance instIsProbabilityMeasureStdComplexGaussian :
    IsProbabilityMeasure stdComplexGaussian :=
  inferInstance

theorem integral_id_stdComplexGaussian : ∫ z : ℂ, z ∂stdComplexGaussian = 0 := by
  rw [stdComplexGaussian_def]
  let L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  change ∫ z : ℂ, z ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map L) = 0
  rw [integral_map (f := fun z : ℂ ↦ z) L.continuous.aemeasurable
    continuous_id'.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × ℝ ↦ p)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    IsGaussian.integrable_id
  calc ∫ p : ℝ × ℝ, L p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = L (∫ p : ℝ × ℝ, p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
        L.integral_comp_comm hint
    _ = L 0 := by
        congr 1
        apply Prod.ext
        · change (ContinuousLinearMap.fst ℝ ℝ ℝ)
              (∫ p : ℝ × ℝ, p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = 0
          rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint]
          simp [integral_prod (f := fun p : ℝ × ℝ ↦ p.1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hint),
            integral_id_gaussianReal]
        · change (ContinuousLinearMap.snd ℝ ℝ ℝ)
              (∫ p : ℝ × ℝ, p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = 0
          rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint]
          simp [integral_prod (f := fun p : ℝ × ℝ ↦ p.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hint),
            integral_id_gaussianReal]
    _ = 0 := map_zero L

private lemma isGaussian_pi_fin : ∀ (n : ℕ) (ν : Fin n → Measure ℂ) [∀ i, IsGaussian (ν i)],
    IsGaussian (Measure.pi ν)
  | 0, ν, _ => IsGaussian.of_subsingleton
  | n + 1, ν, hν => by
      have : ∀ i : Fin n, IsGaussian (Fin.tail ν i) := fun i ↦ hν i.succ
      have : IsGaussian (Measure.pi (Fin.tail ν)) :=
        isGaussian_pi_fin n (Fin.tail ν)
      let eCLE : (ℂ × (Fin n → ℂ)) ≃L[ℝ] (Fin (n + 1) → ℂ) :=
        { toLinearEquiv :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun f ↦ (f 0, Fin.tail f)
              map_add' := fun p q ↦ by
                ext i
                refine Fin.cases ?_ ?_ i <;> simp
              map_smul' := fun r p ↦ by
                ext i
                refine Fin.cases ?_ ?_ i <;> simp
              left_inv := fun ⟨_, _⟩ ↦ by simp
              right_inv := fun f ↦ Fin.cons_self_tail f }
          continuous_toFun := continuous_pi fun i ↦
            Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
          continuous_invFun := (continuous_apply 0).prodMk
            (continuous_pi fun j ↦ continuous_apply j.succ) }
      have hmp := measurePreserving_piFinSuccAbove ν 0
      have hmap : ((ν 0).prod (Measure.pi (Fin.tail ν))).map eCLE = Measure.pi ν := by
        have hfun : (eCLE : ℂ × (Fin n → ℂ) → (Fin (n + 1) → ℂ)) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm := by
          ext p i
          refine Fin.cases ?_ ?_ i <;> simp [eCLE]
        rw [hfun]
        exact hmp.symm.map_eq
      rw [← hmap]
      infer_instance

private lemma isGaussian_pi {ι : Type*} [Fintype ι] (ν : ι → Measure ℂ)
    [∀ i, IsGaussian (ν i)] : IsGaussian (Measure.pi ν) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have : IsGaussian (Measure.pi fun k : Fin (Fintype.card ι) ↦ ν (e k)) :=
    isGaussian_pi_fin (Fintype.card ι) (fun k ↦ ν (e k))
  let eCLE : (Fin (Fintype.card ι) → ℂ) ≃L[ℝ] (ι → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι ↦ ℂ) e
  have hmap : (Measure.pi fun k : Fin (Fintype.card ι) ↦ ν (e k)).map eCLE = Measure.pi ν := by
    have hfun : (eCLE : (Fin (Fintype.card ι) → ℂ) → (ι → ℂ)) =
        MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℂ) e := by
      ext f i
      simp [eCLE, ContinuousLinearEquiv.piCongrLeft, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft]
    rw [hfun]
    exact Measure.pi_map_piCongrLeft e ν
  rw [← hmap]
  infer_instance

/-- Infinite product measure on `ℂ^{ℤ^d}` with independent, identically distributed
`stdComplexGaussian` coordinates. -/
noncomputable def iidComplexGaussianMeasure (d : ℕ) : Measure ((Fin d → ℤ) → ℂ) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ stdComplexGaussian

theorem iidComplexGaussianMeasure_def (d : ℕ) :
    iidComplexGaussianMeasure d =
      Measure.infinitePi fun _ : Fin d → ℤ ↦ stdComplexGaussian := by rfl

instance instIsProbabilityMeasureIidComplexGaussian (d : ℕ) :
    IsProbabilityMeasure (iidComplexGaussianMeasure d) := by
  rw [iidComplexGaussianMeasure_def]
  infer_instance

/-- The i.i.d. standard complex Gaussian product measure on `ℂ^{ℤ^d}` is a genuine centered,
translation-invariant complex Gaussian process. -/
theorem isCenteredTranslationInvariantGaussian_iidComplexGaussian (d : ℕ) :
    IsCenteredTranslationInvariantGaussian (iidComplexGaussianMeasure d) := by
  refine ⟨⟨fun I ↦ ?_⟩, fun x ↦ ?_, fun a ↦ ?_⟩
  · have hmeas : Measurable (I.restrict : ((Fin d → ℤ) → ℂ) → (I → ℂ)) :=
      Finset.measurable_restrict I
    have hmap : (iidComplexGaussianMeasure d).map I.restrict =
        Measure.pi (fun _ : I ↦ stdComplexGaussian) := by
      rw [iidComplexGaussianMeasure_def]
      exact Measure.infinitePi_map_restrict (fun _ : Fin d → ℤ ↦ stdComplexGaussian)
    have : IsGaussian ((iidComplexGaussianMeasure d).map I.restrict) := by
      rw [hmap]
      exact isGaussian_pi (fun _ : I ↦ stdComplexGaussian)
    exact IsGaussian.hasGaussianLaw hmeas.aemeasurable
  · have heval : (iidComplexGaussianMeasure d).map (fun ψ ↦ ψ x) = stdComplexGaussian := by
      rw [iidComplexGaussianMeasure_def]
      exact Measure.infinitePi_map_eval (fun _ : Fin d → ℤ ↦ stdComplexGaussian) x
    calc ∫ ψ, ψ x ∂iidComplexGaussianMeasure d
        = ∫ z : ℂ, z ∂((iidComplexGaussianMeasure d).map (fun ψ ↦ ψ x)) :=
          (integral_map (f := fun z : ℂ ↦ z)
            (measurable_pi_apply (X := fun _ : Fin d → ℤ ↦ ℂ) x).aemeasurable
            continuous_id'.aestronglyMeasurable).symm
      _ = ∫ z : ℂ, z ∂stdComplexGaussian := by rw [heval]
      _ = 0 := integral_id_stdComplexGaussian
  · rw [iidComplexGaussianMeasure_def]
    let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := (Equiv.addRight a).symm
    have hfun : (latticeShift a : ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ)) =
        MeasurableEquiv.piCongrLeft (fun _ : Fin d → ℤ ↦ ℂ) e := by
      ext ψ x
      simp [e, latticeShift, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : Fin d → ℤ ↦ stdComplexGaussian) e

private lemma stdComplexGaussian_closedBall_lt_one (M : ℕ) :
    stdComplexGaussian {z : ℂ | ‖z‖ ≤ (M : ℝ)} < 1 := by
  have hmeas_le : MeasurableSet {z : ℂ | ‖z‖ ≤ (M : ℝ)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hmeas_gt : MeasurableSet {z : ℂ | (M : ℝ) < ‖z‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hpos_real : 0 < gaussianReal 0 1 (Ioi (M : ℝ)) := by
    by_contra hle
    have hzero : gaussianReal 0 1 (Ioi (M : ℝ)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hvol : volume (Ioi (M : ℝ)) = 0 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioi] at hvol
    exact ENNReal.top_ne_zero hvol
  have hpos_gt : 0 < stdComplexGaussian {z : ℂ | (M : ℝ) < ‖z‖} := by
    rw [stdComplexGaussian_def,
      Measure.map_apply Complex.equivRealProdCLM.symm.continuous.measurable hmeas_gt]
    have hsub : Ioi (M : ℝ) ×ˢ (univ : Set ℝ) ⊆
        Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ | (M : ℝ) < ‖z‖} := by
      rintro ⟨x, y⟩ ⟨hx, _⟩
      rw [mem_preimage, mem_ofPred]
      have hre : (Complex.equivRealProdCLM.symm (x, y)).re = x := by
        simp [Complex.equivRealProdCLM_symm_apply]
      calc (M : ℝ)
          < x := hx
        _ ≤ |x| := le_abs_self x
        _ = |(Complex.equivRealProdCLM.symm (x, y)).re| := by rw [hre]
        _ ≤ ‖Complex.equivRealProdCLM.symm (x, y)‖ := Complex.abs_re_le_norm _
    calc 0
        < gaussianReal 0 1 (Ioi (M : ℝ)) * gaussianReal 0 1 univ := by
          rw [measure_univ, mul_one]
          exact hpos_real
      _ = ((gaussianReal 0 1).prod (gaussianReal 0 1)) (Ioi (M : ℝ) ×ˢ univ) :=
          (Measure.prod_prod (Ioi (M : ℝ)) univ).symm
      _ ≤ ((gaussianReal 0 1).prod (gaussianReal 0 1))
            (Complex.equivRealProdCLM.symm ⁻¹' {z : ℂ | (M : ℝ) < ‖z‖}) :=
          measure_mono hsub
  have hcompl : ({z : ℂ | ‖z‖ ≤ (M : ℝ)})ᶜ = {z : ℂ | (M : ℝ) < ‖z‖} := by
    ext z
    simp [not_le]
  have hprob := prob_compl_eq_one_sub (μ := stdComplexGaussian) hmeas_le
  rw [hcompl] at hprob
  by_contra hge
  have heq1 : stdComplexGaussian {z : ℂ | ‖z‖ ≤ (M : ℝ)} = 1 :=
    le_antisymm prob_le_one (not_lt.mp hge)
  rw [heq1, tsub_self] at hprob
  exact hpos_gt.ne' hprob

/-- Sharpness at the critical exponent `1/2`: when `d ≥ 1` and `c ≥ 1/2`, the weighted space
`X_{1/2 - c}` is contained in `ℓ^∞(ℤ^d)` and has `iidComplexGaussianMeasure d`-measure zero. -/
theorem iidComplexGaussian_powerLawSpace_eq_zero_of_half_le {d : ℕ} [NeZero d]
    {c : ℝ} (hc : 1 / 2 ≤ c) :
    iidComplexGaussianMeasure d (powerLawSpace d (1 / 2 - c)) = 0 := by
  have hsub_zero : powerLawSpace d (1 / 2 - c) ⊆
      ⋃ M : ℕ, {ψ : (Fin d → ℤ) → ℂ | ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ (M : ℝ)} := by
    intro ψ hψ
    have hψ0 : ψ ∈ powerLawSpace d 0 := powerLawSpace_mono (by linarith) hψ
    rw [mem_powerLawSpace_iff] at hψ0
    rcases hψ0 with ⟨C, hC⟩
    obtain ⟨M, hCM⟩ := exists_nat_ge C
    rw [mem_iUnion]
    refine ⟨M, fun x ↦ ?_⟩
    have hx := hC ⟨x, rfl⟩
    simpa [powerLawWeight_apply] using hx.trans hCM
  refine measure_mono_null hsub_zero (measure_iUnion_null_iff.mpr fun M ↦ ?_)
  let q : ℝ≥0∞ := stdComplexGaussian {z : ℂ | ‖z‖ ≤ (M : ℝ)}
  have hq_lt : q < 1 := stdComplexGaussian_closedBall_lt_one M
  have hmeas_ball : MeasurableSet {z : ℂ | ‖z‖ ≤ (M : ℝ)} :=
    measurableSet_le continuous_norm.measurable measurable_const
  let pt : ℕ → Fin d → ℤ := fun k _ ↦ (k : ℤ)
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ hk
    have h0 := congr_fun hk ⟨0, NeZero.pos d⟩
    exact Int.ofNat.inj h0
  have hle_pow : ∀ N : ℕ,
      iidComplexGaussianMeasure d
        {ψ : (Fin d → ℤ) → ℂ | ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ (M : ℝ)} ≤ q ^ N := by
    intro N
    let s : Finset (Fin d → ℤ) := (Finset.range N).image pt
    have hs_card : s.card = N := by
      rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
    have hpi_sub : {ψ : (Fin d → ℤ) → ℂ | ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ (M : ℝ)} ⊆
        Set.pi (↑s) (fun _ ↦ {z : ℂ | ‖z‖ ≤ (M : ℝ)}) :=
      fun ψ hψ x _ ↦ hψ x
    calc iidComplexGaussianMeasure d
            {ψ : (Fin d → ℤ) → ℂ | ∀ x : Fin d → ℤ, ‖ψ x‖ ≤ (M : ℝ)}
        ≤ iidComplexGaussianMeasure d (Set.pi (↑s) (fun _ ↦ {z : ℂ | ‖z‖ ≤ (M : ℝ)})) :=
          measure_mono hpi_sub
      _ = ∏ _x ∈ s, q := by
          rw [iidComplexGaussianMeasure_def]
          exact Measure.infinitePi_pi (fun _ : Fin d → ℤ ↦ stdComplexGaussian)
            (fun _ _ ↦ hmeas_ball)
      _ = q ^ N := by rw [Finset.prod_const, hs_card]
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) hle_pow)

/-- Sharpness of `c < 1/2` in the Gaussian initial-data theorem: for `d ≥ 1` and `c ≥ 1/2`, it is
false that `iidComplexGaussianMeasure d`-almost every sample belongs to `X_{1/2 - c}`. -/
theorem not_ae_mem_powerLawSpace_iidComplexGaussian_of_half_le {d : ℕ} [NeZero d]
    {c : ℝ} (hc : 1 / 2 ≤ c) :
    ¬ (∀ᵐ ψ ∂iidComplexGaussianMeasure d, ψ ∈ powerLawSpace d (1 / 2 - c)) := by
  intro hae
  have hcompl : iidComplexGaussianMeasure d (powerLawSpace d (1 / 2 - c))ᶜ = 0 :=
    ae_iff.mp hae
  have hzero : iidComplexGaussianMeasure d (powerLawSpace d (1 / 2 - c)) = 0 :=
    iidComplexGaussian_powerLawSpace_eq_zero_of_half_le hc
  have huniv : iidComplexGaussianMeasure d univ ≤
      iidComplexGaussianMeasure d (powerLawSpace d (1 / 2 - c)) +
        iidComplexGaussianMeasure d (powerLawSpace d (1 / 2 - c))ᶜ :=
    measure_univ_le_add_compl (powerLawSpace d (1 / 2 - c))
  rw [measure_univ, hzero, hcompl, add_zero] at huniv
  exact not_le_of_gt zero_lt_one huniv

end Papers.arxiv_2303_06325
