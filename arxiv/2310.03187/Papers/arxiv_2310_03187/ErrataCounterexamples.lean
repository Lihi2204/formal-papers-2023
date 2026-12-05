module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Tang, "Synthesis of Data-Driven
   Nonlinear State Observers using Lipschitz-Bounded Neural Networks", arXiv:2310.03187 (v1),
   https://arxiv.org/abs/2310.03187v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03187.Preliminaries
public import Papers.arxiv_2310_03187.GeneralizationBound
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Errata Counterexamples for `arXiv:2310.03187v1`

This module formalizes explicit mathematical counterexamples on genuine Euclidean, matrix, smooth
ODE, ReLU neural network, and probability spaces demonstrating why the unrepaired formulas and
unrestricted domain hypotheses in Wentao Tang, *"Synthesis of Data-Driven Nonlinear State Observers
using Lipschitz-Bounded Neural Networks"* (`arXiv:2310.03187v1`), require the repairs recorded in
`README.md#formalization-notes`:

1. **Unrepaired Paper Formulas**: `paperLiteralDelta` and `paperLiteralBound` formalizing
   Eqs. (18)–(19) (lines 274–283).
2. **Markov Inequality Quantile Factor (Eq. (15), line 244)**:
   `markov_paper_quantile_counterexample` on a concrete two-point `PMF Bool` probability space and
   `markov_gaussian_quantile_counterexample` on the standard Gaussian measure `gaussianReal 0 1`,
   showing that `ℙ(Y ≤ (1 - α / 2)⁻¹ 𝔼[Y])` can be strictly smaller than `1 - α / 2`.
3. **Unrepaired Theorem 1 Generalization Bound (Eqs. (18)–(19), lines 274–283)**:
   `theorem1_paper_formula_counterexample` on a valid `(1, 1, 3)` KKL observer, smooth 1D plant on
   `Metric.closedBall 0 1`, exact KKL immersion `T` (`L_T = 1 / 1000`), 1-hidden-layer ReLU readout
   `S` (`L_S = 1000`, `S (T 0) = 0`), and `64`-sample Rademacher product probability space, where
   the unrepaired inequality fails with probability `1 > 1 / 2 = α`.
4. **Section 3 Algebraic Slips (lines 213 and 215)**:
   `line213_spurious_lt_counterexample` refuting the extra factor `L_T` in Eq. (9) and
   `line215_nonzero_origin_counterexample` refuting the claim that `S (T 0) = 0` holds without
   loss of generality.
5. **Fact 1 Domain Restrictions (lines 95–101)**:
   `fact1_closure_domain_counterexample` (showing that `𝒪 ⊆ closure 𝒳` with `0 ∈ 𝒪 \ 𝒳` allows a
   backward-distinguishable polynomial system whose `C^1` KKL PDE solutions fail to be immersions
   at `0`) and `fact1_unbounded_domain_counterexample` (showing that on `𝒳 = 𝒪 = Set.univ`, a
   complete `C^∞` backward-distinguishable system can fail to possess any `C^1` KKL PDE solution
   for every `ρ > 0` and every diagonal Hurwitz `A` with an eigenvalue `< -max ρ 1` and `B ≠ 0`).

## Main declarations

- `Papers.arxiv_2310_03187.paperLiteralDelta`, `paperLiteralDelta_def`,
  `paperLiteralDelta_apply`.
- `Papers.arxiv_2310_03187.paperLiteralBound`, `paperLiteralBound_def`,
  `paperLiteralBound_apply`.
- `Papers.arxiv_2310_03187.markov_paper_quantile_counterexample`,
  `Papers.arxiv_2310_03187.markov_gaussian_quantile_counterexample`.
- `Papers.arxiv_2310_03187.theorem1_paper_formula_counterexample`.
- `Papers.arxiv_2310_03187.line213_spurious_lt_counterexample`,
  `Papers.arxiv_2310_03187.line215_nonzero_origin_counterexample`.
- `Papers.arxiv_2310_03187.fact1_closure_domain_counterexample`,
  `Papers.arxiv_2310_03187.fact1_unbounded_domain_counterexample`.

## Source correspondence

From `LipschitzNeuralObserver_20230911.tex` (`arXiv:2310.03187v1`):
- Definition 1 and Fact 1 (lines 95–101): `fact1_closure_domain_counterexample`,
  `fact1_unbounded_domain_counterexample`.
- Eq. (9) (line 213): `line213_spurious_lt_counterexample`.
- Line 215: `line215_nonzero_origin_counterexample`.
- Eq. (15) (line 244): `markov_paper_quantile_counterexample`,
  `markov_gaussian_quantile_counterexample`.
- Theorem 1, Eqs. (18)–(19) (lines 274–283): `paperLiteralDelta`, `paperLiteralBound`,
  `theorem1_paper_formula_counterexample`.

## Formalization Notes

Each declaration in this module serves as a self-contained witness for the corresponding entry in
`README.md#formalization-notes`:
1. In `fact1_closure_domain_counterexample`, taking `𝒳 = {x | ‖x‖ < 1 / 2 ∧ x 1 ≠ 0}` and
   `𝒪 = Metric.ball 0 (1 / 2)` (`ε = 1`) ensures backward trajectories stay inside `𝒪 + ε` on
   `[-21 / 20, 0]`, while `(A + (2 : ℝ) • 1).IsHurwitzStable` ensures `A + 1` is invertible so
   every `C^1` PDE solution has vanishing `x₀`-derivative at `0`.
2. In `fact1_unbounded_domain_counterexample`, resonance along `x₀ = Real.log (d i)` prevents
   global `C^1` solutions on `Set.univ` for every `ρ > 0` and diagonal Hurwitz `A` with `B ≠ 0`.
3. In Eq. (15) and Theorem 1, the Markov confidence factor `(1 - α / 2)⁻¹` and the perturbation
   algebra fail on concrete probability spaces and valid KKL observers, whereas the repaired bound
   `generalizationExcess` in `GeneralizationBound.lean` holds unconditionally.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2310_03187

/-! ### 1. Unrepaired Paper Formula Definitions -/

section PaperLiteralFormulas

/-- Unrepaired excess-loss expression `\Delta(h, \sigma, \alpha, \epsilon)` with confidence
factor `(1 - \alpha / 2)^{-1}`. -/
noncomputable def paperLiteralDelta (D h σ α ε : ℝ) (m : ℕ) : ℝ :=
  D ^ 2 * Real.sqrt (Real.log (4 / α) / (2 * m)) +
    h ^ 2 * σ ^ 2 / (1 - α / 2) +
    (D + 2 * ε) * (h * σ / Real.sqrt (1 - α / 2)) +
    (D + ε) * ε

/-- Definitional unfolding of `paperLiteralDelta`. -/
lemma paperLiteralDelta_def (D h σ α ε : ℝ) (m : ℕ) :
    paperLiteralDelta D h σ α ε m =
      D ^ 2 * Real.sqrt (Real.log (4 / α) / (2 * m)) +
        h ^ 2 * σ ^ 2 / (1 - α / 2) +
        (D + 2 * ε) * (h * σ / Real.sqrt (1 - α / 2)) +
        (D + ε) * ε := rfl

/-- Evaluation rule for `paperLiteralDelta`. -/
@[simp, grind =]
lemma paperLiteralDelta_apply (D h σ α ε : ℝ) (m : ℕ) :
    paperLiteralDelta D h σ α ε m =
      D ^ 2 * Real.sqrt (Real.log (4 / α) / (2 * m)) +
        h ^ 2 * σ ^ 2 / (1 - α / 2) +
        (D + 2 * ε) * (h * σ / Real.sqrt (1 - α / 2)) +
        (D + ε) * ε := rfl

/-- Unrepaired generalization loss upper bound `Rhat + (L_S * L_T + 1) ^ 2 * paperLiteralDelta`. -/
noncomputable def paperLiteralBound (Rhat L_S L_T D h σ α ε : ℝ) (m : ℕ) : ℝ :=
  Rhat + (L_S * L_T + 1) ^ 2 * paperLiteralDelta D h σ α ε m

/-- Definitional unfolding of `paperLiteralBound`. -/
lemma paperLiteralBound_def (Rhat L_S L_T D h σ α ε : ℝ) (m : ℕ) :
    paperLiteralBound Rhat L_S L_T D h σ α ε m =
      Rhat + (L_S * L_T + 1) ^ 2 * paperLiteralDelta D h σ α ε m := rfl

/-- Evaluation rule for `paperLiteralBound`. -/
@[simp, grind =]
lemma paperLiteralBound_apply (Rhat L_S L_T D h σ α ε : ℝ) (m : ℕ) :
    paperLiteralBound Rhat L_S L_T D h σ α ε m =
      Rhat + (L_S * L_T + 1) ^ 2 * paperLiteralDelta D h σ α ε m := rfl

end PaperLiteralFormulas

/-! ### 2. Counterexample 1: Markov Inequality Quantile Factor -/

section MarkovCounterexamples

private noncomputable def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fintype.sum_bool]; simp only [one_div]; exact ENNReal.inv_two_add_inv_two)

private lemma fairCoinPMF_apply (b : Bool) : fairCoinPMF b = (1 / 2 : ℝ≥0∞) := rfl

/-- Discrete counterexample to the inverted Markov confidence quantile: on `Bool` equipped with the
fair `PMF`, the nonnegative random variable `Y b = if b then 2 else 0` satisfies
`𝔼[Y] = h ^ 2 * σ ^ 2` (`h = 1`, `σ = 1`), yet at `α = 1 / 5` (`0 < α < 1`),
`μ.real {ω | Y ω ≤ (1 - α / 2)⁻¹ * (h ^ 2 * σ ^ 2)} = 1 / 2 < 9 / 10 = 1 - α / 2`. -/
theorem markov_paper_quantile_counterexample :
    ∃ (p : PMF Bool) (Y : Bool → ℝ),
      (∀ ω, 0 ≤ Y ω) ∧
      let μ := p.toMeasure
      let h : ℝ := 1
      let σ : ℝ := 1
      let α : ℝ := 1 / 5
      0 < α ∧ α < 1 ∧
      ∫ ω, Y ω ∂μ = h ^ 2 * σ ^ 2 ∧
      μ.real {ω | Y ω ≤ (1 - α / 2)⁻¹ * (h ^ 2 * σ ^ 2)} < 1 - α / 2 := by
  let Y : Bool → ℝ := fun b ↦ if b then 2 else 0
  refine ⟨fairCoinPMF, Y, fun b ↦ by cases b <;> norm_num [Y], ?_⟩
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp [fairCoinPMF_apply, Y]
  · have hset : {ω : Bool | Y ω ≤ (1 - (1 / 5 : ℝ) / 2)⁻¹ * (1 ^ 2 * 1 ^ 2)} = {false} := by
      ext b
      cases b <;> simp [Y] <;> norm_num
    rw [hset, MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton fairCoinPMF false (MeasurableSet.singleton false),
      fairCoinPMF_apply]
    norm_num

/-- Continuous Gaussian counterexample to the inverted Markov confidence quantile: for
`v ~ gaussianReal 0 1` (zero mean and unit second moment) at `α = 1 / 5`, the confidence
`1 - α / 2 = 9 / 10` strictly exceeds `μ.real {v | v ^ 2 ≤ (1 - α / 2)⁻¹}`. -/
theorem markov_gaussian_quantile_counterexample :
    let μ := ProbabilityTheory.gaussianReal 0 1
    let α : ℝ := 1 / 5
    0 < α ∧ α < 1 ∧
    ∫ v : ℝ, v ∂μ = 0 ∧
    ∫ v : ℝ, v ^ 2 ∂μ = 1 ∧
    μ.real {v : ℝ | v ^ 2 ≤ (1 - α / 2)⁻¹} < 1 - α / 2 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by simp, ?_, ?_⟩
  · have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa using hvar
  · set c : ℝ := Real.sqrt (10 / 9)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
    have hc_sq : c ^ 2 = 10 / 9 := Real.sq_sqrt (by norm_num)
    have hsub : {v : ℝ | v ^ 2 ≤ (1 - (1 / 5 : ℝ) / 2)⁻¹} ⊆ Set.Icc (-c) c := by
      intro v hv
      have hv_sq : v ^ 2 ≤ c ^ 2 := by rw [hc_sq]; norm_num at hv; exact hv
      exact abs_le_of_sq_le_sq' hv_sq hc_pos.le
    have hmono := MeasureTheory.measureReal_mono (μ := ProbabilityTheory.gaussianReal 0 1) hsub
    have hgauss : (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc (-c) c) =
        ∫ x in Set.Icc (-c) c, ProbabilityTheory.gaussianPDFReal 0 1 x := by
      rw [MeasureTheory.measureReal_def,
        ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-c) c),
        ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun x ↦
          ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
    have hpdf_le : ∀ x ∈ Set.Icc (-c) c,
        ProbabilityTheory.gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      intro x _
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
          zero_le_two)
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
    have hint_le : ∫ x in Set.Icc (-c) c, ProbabilityTheory.gaussianPDFReal 0 1 x ≤
        (2 * c) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hint1 : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Icc (-c) c) :=
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      have hint2 : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹) (Set.Icc (-c) c) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hle := MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Icc hpdf_le
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith)] at hle
      rwa [show c - -c = 2 * c by ring] at hle
    have hnum_lt : (2 * c) * (Real.sqrt (2 * Real.pi))⁻¹ < 1 - (1 / 5 : ℝ) / 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq_lt : ((2 * c) * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2 <
          (1 - (1 / 5 : ℝ) / 2) ^ 2 := by
        have hsqrt_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
        calc
          ((2 * c) * (Real.sqrt (2 * Real.pi))⁻¹) ^ 2
              = 4 * c ^ 2 / Real.sqrt (2 * Real.pi) ^ 2 := by ring
          _ = 20 / (9 * Real.pi) := by rw [hc_sq, hsqrt_pi]; ring
          _ < 20 / 27 := by gcongr; linarith
          _ < (1 - (1 / 5 : ℝ) / 2) ^ 2 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
    linarith

end MarkovCounterexamples

/-! ### 3. Shared KKL Helpers and Counterexamples 2 & 3 -/

section Section3Counterexamples

private noncomputable def euclid1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toContinuousLinearMap

private lemma euclid1_apply (r : ℝ) :
    euclid1 r = (EuclideanSpace.equiv (Fin 1) ℝ).symm ![r] := by
  ext i; fin_cases i; rfl

private noncomputable def euclid2 : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1, q.2]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> continuity) }

private lemma euclid2_apply (a b : ℝ) :
    euclid2 (a, b) = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] := rfl

private lemma isControllable_neg_diagonal {nz : ℕ} (d b : Fin nz → ℝ)
    (hd : Function.Injective d) (hb : ∀ i, b i ≠ 0) :
    (-Matrix.diagonal d).IsControllable (Matrix.of fun i (_ : Fin 1) ↦ b i) := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
  intro v hv
  refine Matrix.eq_zero_of_scaledVandermonde_mulVec_eq_zero (neg_injective.comp hd) hb ?_
  ext k
  have hk := congrFun (hv (Fin.cast (Fintype.card_fin nz).symm k)) 0
  rw [Matrix.mulVec, dotProduct] at hk ⊢
  refine Eq.trans ?_ hk
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.scaledVandermonde_apply, Function.comp_apply]
  have hpow : ∀ m : ℕ,
      ((Matrix.of fun i (_ : Fin 1) ↦ b i)ᵀ * ((-Matrix.diagonal d)ᵀ) ^ m) 0 j =
        b j * (-d j) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      have hrow : ∀ l : Fin nz, ((-Matrix.diagonal d)ᵀ) l j = if l = j then -d j else 0 :=
        fun l ↦ by
          rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_apply]
          by_cases hlj : l = j
          · subst hlj; simp
          · simp [hlj, Ne.symm hlj]
      simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ihm,
        pow_succ]
      ring
  rw [hpow (Fin.cast (Fintype.card_fin nz).symm k)]
  simp

private noncomputable def ceUnitVec : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![6 / 7, 3 / 7, 2 / 7]

private lemma norm_ceUnitVec : ‖ceUnitVec‖ = 1 := by
  rw [← Real.sqrt_one, EuclideanSpace.norm_eq]
  congr 1
  simp [ceUnitVec, Fin.sum_univ_three]
  norm_num

private lemma inner_ceUnitVec_self : ⟪ceUnitVec, ceUnitVec⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_ceUnitVec, one_pow]

private noncomputable def ceObsD : Fin 3 → ℝ := ![1 / 2, 3, 1]

private noncomputable def ceObsBVec : Fin 3 → ℝ := ![3 / 7, 9 / 7, 2 / 7]

private noncomputable def ceObs : KKLObserverSystem 1 1 3 where
  stateMat := -Matrix.diagonal ceObsD
  inputMat := Matrix.of fun i _ ↦ ceObsBVec i
  hurwitz := Dynamics.isHurwitzStable_neg_diagonal ceObsD (fun i ↦ by
    fin_cases i <;> norm_num [ceObsD])
  controllable := isControllable_neg_diagonal ceObsD ceObsBVec
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [ceObsD] at hij ⊢ <;> norm_num at hij)
    (fun i ↦ by fin_cases i <;> norm_num [ceObsBVec])
  dim_ge := by norm_num

private lemma ceObs_sq_h2Norm : ceObs.h2Norm ^ 2 = 1 / 2 := by
  rw [ceObs.sq_h2Norm, KKLObserverSystem.h2NormSq_def, ceObs,
    Dynamics.ltiH2NormSq_neg_diagonal ceObsD (fun i ↦ by fin_cases i <;> norm_num [ceObsD])]
  simp [ceObsD, ceObsBVec, Fin.sum_univ_three]
  norm_num

private noncomputable def cePlant (gain : ℝ) : ScalarAutonomousSystem 1 where
  domain := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  drift := fun _ ↦ 0
  output := fun x ↦ euclid1 (gain * x 0)

private lemma contDiff_cePlant (gain : ℝ) :
    ContDiff ℝ ⊤ (cePlant gain).drift ∧ ContDiff ℝ ⊤ (cePlant gain).output := by
  refine ⟨contDiff_const, ?_⟩
  have heq : (cePlant gain).output =
      fun x ↦ euclid1 (gain * (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x) :=
    rfl
  rw [heq]
  exact euclid1.contDiff.comp
    (contDiff_const.mul (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)

private noncomputable def ceImmersion (gain : ℝ) :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
  fun x ↦ (gain * x 0) • ceUnitVec

private lemma ceImmersion_zero (gain : ℝ) : ceImmersion gain 0 = 0 := by simp [ceImmersion]

private lemma ceImmersion_solvesPDE (gain : ℝ) :
    ceObs.SolvesPDE (cePlant gain) (ceImmersion gain) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := ceImmersion gain
      map_add' := fun x y ↦ by ext i; simp [ceImmersion]; ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [ceImmersion, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      cont := ((continuous_const.mul p0.continuous).smul continuous_const) }
  have hL : ceImmersion gain = L := rfl
  have hL_apply : ∀ z, L z = ceImmersion gain z := fun _ ↦ rfl
  rw [KKLObserverSystem.solvesPDE_iff, Dynamics.isKKLImmersion_iff, hL]
  refine ⟨L.differentiable.differentiableOn, fun x _ ↦ ?_⟩
  rw [L.fderiv]
  simp only [cePlant, hL_apply]
  ext i
  fin_cases i <;>
    simp [ceImmersion, ceObs, ceObsD, ceObsBVec, ceUnitVec, euclid1_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma lipschitzWith_ceImmersion {gain : ℝ} (hgain : 0 ≤ gain) :
    LipschitzWith (⟨gain, hgain⟩ : ℝ≥0) (ceImmersion gain) := by
  let K : ℝ≥0 := ⟨gain, hgain⟩
  change LipschitzWith K (ceImmersion gain)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [dist_eq_norm, ceImmersion, ← sub_smul, ← mul_sub, norm_smul,
    norm_ceUnitVec, mul_one, K, Real.norm_eq_abs, abs_mul, abs_of_nonneg hgain]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) hgain

private noncomputable def clampUnit (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma clampUnit_eq_relu (u : ℝ) :
    clampUnit u = NeuralNetwork.relu u - NeuralNetwork.relu (u - 1) := by
  simp only [clampUnit, NeuralNetwork.relu_def, max_def, min_def]
  split_ifs <;> linarith

private noncomputable def ceReluScalar (t : ℝ) : ℝ :=
  -1000 * NeuralNetwork.relu t +
    2000 * NeuralNetwork.relu (t - 1 / 1000) -
    1000 * NeuralNetwork.relu (t - 3 / 1000)

private lemma ceReluScalar_eq_left {t : ℝ} (ht : t ≤ 1 / 1000) :
    ceReluScalar t = -clampUnit (1000 * t) := by
  rw [ceReluScalar, clampUnit_eq_relu]
  have h1 : 1000 * NeuralNetwork.relu t = NeuralNetwork.relu (1000 * t) :=
    (NeuralNetwork.relu_mul_of_nonneg (by norm_num) t).symm
  have h2 : 1000 * NeuralNetwork.relu (t - 1 / 1000) = NeuralNetwork.relu (1000 * t - 1) := by
    rw [← NeuralNetwork.relu_mul_of_nonneg (by norm_num),
      show (1000 : ℝ) * (t - 1 / 1000) = 1000 * t - 1 by ring]
  have h3 : NeuralNetwork.relu (t - 3 / 1000) = 0 :=
    NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
  have hzero : NeuralNetwork.relu (1000 * t - 1) = 0 :=
    NeuralNetwork.relu_eq_zero_of_nonpos (by linarith)
  linarith

private lemma ceReluScalar_eq_right {t : ℝ} (ht : 1 / 1000 ≤ t) :
    ceReluScalar t = -1 + 2 * clampUnit (500 * (t - 1 / 1000)) := by
  rw [ceReluScalar, clampUnit_eq_relu]
  have h1 : NeuralNetwork.relu t = t := NeuralNetwork.relu_eq_self_of_nonneg (by linarith)
  have h2 : NeuralNetwork.relu (t - 1 / 1000) = t - 1 / 1000 :=
    NeuralNetwork.relu_eq_self_of_nonneg (by linarith)
  have h3 : NeuralNetwork.relu (500 * (t - 1 / 1000)) = 500 * (t - 1 / 1000) :=
    NeuralNetwork.relu_eq_self_of_nonneg (by linarith)
  have h4 : NeuralNetwork.relu (500 * (t - 1 / 1000) - 1) =
      500 * NeuralNetwork.relu (t - 3 / 1000) := by
    rw [← NeuralNetwork.relu_mul_of_nonneg (by norm_num)]
    congr 1
    ring
  rw [h1, h2, h3, h4]
  ring

private lemma abs_ceReluScalar_sub_le (a b : ℝ) :
    |ceReluScalar a - ceReluScalar b| ≤ 1000 * |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm a b, abs_sub_comm (ceReluScalar a) (ceReluScalar b)]
    exact this b a (le_of_not_ge hab)
  have hclamp : LipschitzWith 1 clampUnit := (LipschitzWith.id.const_min 1).const_max 0
  have hleft : ∀ u v : ℝ, u ≤ 1 / 1000 → v ≤ 1 / 1000 →
      |ceReluScalar u - ceReluScalar v| ≤ 1000 * |u - v| := by
    intro u v hu hv
    rw [ceReluScalar_eq_left hu, ceReluScalar_eq_left hv, neg_sub_neg, abs_sub_comm]
    have hlip := hclamp.dist_le_mul (1000 * u) (1000 * v)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1000)] at hlip
    exact hlip
  have hright : ∀ u v : ℝ, 1 / 1000 ≤ u → 1 / 1000 ≤ v →
      |ceReluScalar u - ceReluScalar v| ≤ 1000 * |u - v| := by
    intro u v hu hv
    rw [ceReluScalar_eq_right hu, ceReluScalar_eq_right hv]
    have hlip := hclamp.dist_le_mul (500 * (u - 1 / 1000)) (500 * (v - 1 / 1000))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    have hdiff : (-1 + 2 * clampUnit (500 * (u - 1 / 1000))) -
        (-1 + 2 * clampUnit (500 * (v - 1 / 1000))) =
        2 * (clampUnit (500 * (u - 1 / 1000)) - clampUnit (500 * (v - 1 / 1000))) := by ring
    have harg : 500 * (u - 1 / 1000) - 500 * (v - 1 / 1000) = 500 * (u - v) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [harg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 500)] at hlip
    linarith
  rcases le_total b (1 / 1000) with hb | hb
  · exact hleft a b (hab.trans hb) hb
  · rcases le_total (1 / 1000) a with ha | ha
    · exact hright a b ha (ha.trans hab)
    · have h1 := hleft a (1 / 1000) ha le_rfl
      have h2 := hright (1 / 1000) b le_rfl hb
      rw [abs_of_nonpos (sub_nonpos.mpr ha)] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr hb)] at h2
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      calc
        |ceReluScalar a - ceReluScalar b|
            = |(ceReluScalar a - ceReluScalar (1 / 1000)) +
                (ceReluScalar (1 / 1000) - ceReluScalar b)| := by ring_nf
        _ ≤ |ceReluScalar a - ceReluScalar (1 / 1000)| +
              |ceReluScalar (1 / 1000) - ceReluScalar b| := abs_add_le _ _
        _ ≤ 1000 * -(a - 1 / 1000) + 1000 * -(1 / 1000 - b) := add_le_add h1 h2
        _ = 1000 * -(a - b) := by ring

private noncomputable def ceReluNet :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) :=
  fun z ↦ euclid1 (ceReluScalar ⟪ceUnitVec, z⟫_ℝ)

private lemma ceReluNet_zero : ceReluNet 0 = 0 := by
  ext i
  fin_cases i
  simp [ceReluNet, ceReluScalar, euclid1_apply, NeuralNetwork.relu_def]
  norm_num

private lemma lipschitzWith_ceReluNet : LipschitzWith (1000 : ℝ≥0) ceReluNet := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  have h1 : ‖ceReluNet z₁ - ceReluNet z₂‖ =
      |ceReluScalar ⟪ceUnitVec, z₁⟫_ℝ - ceReluScalar ⟪ceUnitVec, z₂⟫_ℝ| := by
    rw [EuclideanSpace.norm_eq]
    simp [ceReluNet, euclid1_apply, Real.sqrt_sq_eq_abs]
  have h2 : |⟪ceUnitVec, z₁⟫_ℝ - ⟪ceUnitVec, z₂⟫_ℝ| ≤ ‖z₁ - z₂‖ := by
    rw [← inner_sub_right]
    simpa [norm_ceUnitVec] using abs_real_inner_le_norm ceUnitVec (z₁ - z₂)
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  calc
    ‖ceReluNet z₁ - ceReluNet z₂‖
        = |ceReluScalar ⟪ceUnitVec, z₁⟫_ℝ - ceReluScalar ⟪ceUnitVec, z₂⟫_ℝ| := h1
    _ ≤ 1000 * |⟪ceUnitVec, z₁⟫_ℝ - ⟪ceUnitVec, z₂⟫_ℝ| := abs_ceReluScalar_sub_le _ _
    _ ≤ 1000 * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- Counterexample to the unrepaired generalization bound `paperLiteralBound`: constructs a valid
`(1, 1, 3)` KKL observer `obs` (`obs.h2Norm ^ 2 = 1 / 2`), a smooth 1D plant `sys` on
`Metric.closedBall 0 1` (`D = 1`), an exact KKL immersion `T` (`L_T = 1 / 1000`, `T 0 = 0`), a
1-hidden-layer ReLU neural network readout `S` (`L_S = 1000`, `S (T 0) = 0`), and a `64`-sample
Rademacher product probability space where `paperLiteralBound` fails everywhere (event probability
`0 < 1 - 1 / 2`). -/
theorem theorem1_paper_formula_counterexample :
    ∃ (obs : KKLObserverSystem 1 1 3) (sys : ScalarAutonomousSystem 1)
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
      (S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1))
      (μ : MeasureTheory.Measure (Fin 64 → Bool))
      (_ : MeasureTheory.IsProbabilityMeasure μ)
      (X : Fin 64 → (Fin 64 → Bool) → EuclideanSpace ℝ (Fin 1))
      (V : Fin 64 → (Fin 64 → Bool) → EuclideanSpace ℝ (Fin 3)),
      sys.domain = Metric.closedBall 0 1 ∧
      ContDiff ℝ ⊤ sys.drift ∧
      ContDiff ℝ ⊤ sys.output ∧
      obs.h2Norm ^ 2 = 1 / 2 ∧
      obs.SolvesPDE sys T ∧
      T 0 = 0 ∧
      LipschitzOnWith (1 / 1000 : ℝ≥0) T sys.domain ∧
      LipschitzWith (1000 : ℝ≥0) S ∧
      S (T 0) = 0 ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω ∈ sys.domain) ∧
      (∀ i ω, ‖X i ω‖ ≤ 1) ∧
      (∀ i, ∫ ω, ‖X i ω - S (T (X i ω))‖ ^ 2 ∂μ =
        generalizationLoss μ S T (X ⟨0, by decide⟩)) ∧
      ProbabilityTheory.iIndepFun V μ ∧
      (∀ i, Measurable (V i)) ∧
      (∀ i, ∫ ω, V i ω ∂μ = 0) ∧
      let σ : ℝ := Real.sqrt 2 / 500
      let α : ℝ := 1 / 2
      ∫ ω, (64 : ℝ)⁻¹ * ∑ i : Fin 64, ‖V i ω‖ ^ 2 ∂μ = obs.h2Norm ^ 2 * σ ^ 2 ∧
      μ.real {ω | generalizationLoss μ S T (X ⟨0, by decide⟩) ≤
        paperLiteralBound
          (empiricalLoss 64 S (fun i ↦ X i ω) (fun i ↦ T (X i ω) + V i ω))
          1000 (1 / 1000) 1 obs.h2Norm σ α 0 64} < 1 - α := by
  let sys := cePlant (1 / 1000)
  let T := ceImmersion (1 / 1000)
  let S := ceReluNet
  let μ : MeasureTheory.Measure (Fin 64 → Bool) :=
    MeasureTheory.Measure.pi fun _ ↦ fairCoinPMF.toMeasure
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  let x₀ : EuclideanSpace ℝ (Fin 1) := euclid1 1
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀, euclid1_apply]
  let X : Fin 64 → (Fin 64 → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ x₀
  let stepV : Bool → EuclideanSpace ℝ (Fin 3) :=
    fun b ↦ (if b then (1 / 500 : ℝ) else (-1 / 500 : ℝ)) • ceUnitVec
  let V : Fin 64 → (Fin 64 → Bool) → EuclideanSpace ℝ (Fin 3) := fun i ω ↦ stepV (ω i)
  have hT_lip : LipschitzOnWith (1 / 1000 : ℝ≥0) T sys.domain :=
    (lipschitzWith_ceImmersion (by norm_num)).lipschitzOnWith
  have hS_T0 : S (T 0) = 0 := by
    change ceReluNet (ceImmersion (1 / 1000) 0) = 0
    rw [ceImmersion_zero]
    exact ceReluNet_zero
  have hX_indep : ProbabilityTheory.iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦
      (measurable_const : Measurable (fun _ : Bool ↦ x₀)).aemeasurable
  have hV_indep : ProbabilityTheory.iIndepFun V μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hV_mean : ∀ i : Fin 64, ∫ ω, V i ω ∂μ = 0 := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 64 ↦ fairCoinPMF.toMeasure) i
    have hint : ∫ ω, V i ω ∂μ = ∫ b : Bool, stepV b ∂fairCoinPMF.toMeasure := by
      rw [← hmp.map_eq, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hint, PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [fairCoinPMF_apply, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      stepV, ↓reduceIte, Bool.false_eq_true, smul_smul]
    rw [← add_smul]
    norm_num
  have hV_normSq : ∀ i ω, ‖V i ω‖ ^ 2 = 1 / 250000 := by
    intro i ω
    simp only [V, stepV, norm_smul, norm_ceUnitVec, mul_one, Real.norm_eq_abs, sq_abs]
    cases ω i <;> norm_num
  have hV_exp : ∫ ω, (64 : ℝ)⁻¹ * ∑ i : Fin 64, ‖V i ω‖ ^ 2 ∂μ =
      ceObs.h2Norm ^ 2 * (Real.sqrt 2 / 500) ^ 2 := by
    have hfun : (fun ω ↦ (64 : ℝ)⁻¹ * ∑ i : Fin 64, ‖V i ω‖ ^ 2) =
        fun _ ↦ (1 / 250000 : ℝ) := by
      ext ω
      simp [hV_normSq]
    rw [hfun, MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul,
      ceObs_sq_h2Norm]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (1 / 250000 : ℝ) = (1 / 2) * (Real.sqrt 2 ^ 2 / 250000) := by rw [hsq2]; norm_num
      _ = (1 / 2) * (Real.sqrt 2 / 500) ^ 2 := by ring
  have hgen : generalizationLoss μ S T (X ⟨0, by decide⟩) = 4 := by
    have hinner_T : ⟪ceUnitVec, T x₀⟫_ℝ = 1 / 1000 := by
      rw [show T x₀ = ((1 / 1000 : ℝ) * x₀ 0) • ceUnitVec from rfl,
        inner_smul_right, inner_ceUnitVec_self]
      simp [x₀, euclid1_apply]
    have hSTx₀ : S (T x₀) = euclid1 (-1) := by
      ext i
      fin_cases i
      simp only [S, ceReluNet, hinner_T, euclid1_apply, ceReluScalar]
      rw [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num),
        show (1 / 1000 : ℝ) - 1 / 1000 = 0 by norm_num, NeuralNetwork.relu_zero,
        NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)]
      norm_num
    have hnorm_sq : ‖x₀ - S (T x₀)‖ ^ 2 = 4 := by
      rw [hSTx₀, EuclideanSpace.norm_eq]
      simp [x₀, euclid1_apply]
      norm_num
    rw [generalizationLoss_def]
    have hfun : (fun ω ↦ ‖X ⟨0, by decide⟩ ω - S (T (X ⟨0, by decide⟩ ω))‖ ^ 2) =
        fun _ ↦ (4 : ℝ) := funext fun _ ↦ hnorm_sq
    rw [hfun, MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
  have hemp_le : ∀ ω, empiricalLoss 64 S (fun i ↦ X i ω) (fun i ↦ T (X i ω) + V i ω) ≤ 1 := by
    intro ω
    rw [empiricalLoss_def]
    have hterm : ∀ i : Fin 64, ‖S (T (X i ω) + V i ω) - X i ω‖ ^ 2 ≤ 1 := by
      intro i
      have hinner_Z : ⟪ceUnitVec, T (X i ω) + V i ω⟫_ℝ =
          1 / 1000 + (if ω i then (1 / 500 : ℝ) else (-1 / 500 : ℝ)) := by
        rw [inner_add_right]
        have h1 : ⟪ceUnitVec, T (X i ω)⟫_ℝ = 1 / 1000 := by
          rw [show T (X i ω) = ((1 / 1000 : ℝ) * (X i ω) 0) • ceUnitVec from rfl,
            inner_smul_right, inner_ceUnitVec_self]
          simp [X, x₀, euclid1_apply]
        have h2 : ⟪ceUnitVec, V i ω⟫_ℝ =
            (if ω i then (1 / 500 : ℝ) else (-1 / 500 : ℝ)) := by
          simp only [V, stepV, inner_smul_right, inner_ceUnitVec_self, mul_one]
        rw [h1, h2]
      cases hbi : ω i
      · have hval : ceReluScalar (1 / 1000 + (-1 / 500 : ℝ)) = 0 := by
          simp only [ceReluScalar]
          rw [NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num),
            NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num),
            NeuralNetwork.relu_eq_zero_of_nonpos (by norm_num)]
          norm_num
        have hSZ : S (T (X i ω) + V i ω) = euclid1 0 := by
          ext j
          fin_cases j
          simp only [S, ceReluNet, hinner_Z, hbi, Bool.false_eq_true, ↓reduceIte, hval,
            euclid1_apply]
        rw [hSZ, EuclideanSpace.norm_eq]
        simp [X, x₀, euclid1_apply]
      · have hval : ceReluScalar (1 / 1000 + (1 / 500 : ℝ)) = 1 := by
          simp only [ceReluScalar]
          rw [NeuralNetwork.relu_eq_self_of_nonneg (by norm_num),
            NeuralNetwork.relu_eq_self_of_nonneg (by norm_num),
            show (1 / 1000 + (1 / 500 : ℝ) - 3 / 1000 : ℝ) = 0 by norm_num,
            NeuralNetwork.relu_zero]
          norm_num
        have hSZ : S (T (X i ω) + V i ω) = euclid1 1 := by
          ext j
          fin_cases j
          simp only [S, ceReluNet, hinner_Z, hbi, ↓reduceIte, hval, euclid1_apply]
        rw [hSZ, EuclideanSpace.norm_eq]
        simp [X, x₀, euclid1_apply]
    calc
      (64 : ℝ)⁻¹ * ∑ i : Fin 64, ‖S (T (X i ω) + V i ω) - X i ω‖ ^ 2
          ≤ (64 : ℝ)⁻¹ * ∑ _i : Fin 64, (1 : ℝ) := by gcongr with i _; exact hterm i
      _ = 1 := by norm_num
  have hdelta_lt :
      paperLiteralDelta 1 ceObs.h2Norm (Real.sqrt 2 / 500) (1 / 2) 0 64 < 1 / 4 := by
    rw [paperLiteralDelta_def]
    have hlog_lt : Real.log (4 / (1 / 2 : ℝ)) < 3 := by
      rw [show (4 / (1 / 2 : ℝ)) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have hsqrt_hoeff : Real.sqrt (Real.log (4 / (1 / 2 : ℝ)) / (2 * (64 : ℕ))) < 1 / 6 :=
      (Real.sqrt_lt' (by positivity)).mpr (by linarith)
    have hprod_hσ : ceObs.h2Norm * (Real.sqrt 2 / 500) = 1 / 500 := by
      have hsq : (ceObs.h2Norm * (Real.sqrt 2 / 500)) ^ 2 = (1 / 500 : ℝ) ^ 2 := by
        calc
          (ceObs.h2Norm * (Real.sqrt 2 / 500)) ^ 2
              = ceObs.h2Norm ^ 2 * (Real.sqrt 2 ^ 2 / 250000) := by ring
          _ = (1 / 2) * (2 / 250000) := by rw [ceObs_sq_h2Norm, Real.sq_sqrt (by norm_num)]
          _ = (1 / 500 : ℝ) ^ 2 := by norm_num
      exact (sq_eq_sq₀ (mul_nonneg ceObs.h2Norm_nonneg (by positivity)) (by positivity)).mp hsq
    have hsqrt_three_fourths : (1 / 2 : ℝ) < Real.sqrt (1 - (1 / 2 : ℝ) / 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hcs_lt : (1 + 2 * (0 : ℝ)) *
        (ceObs.h2Norm * (Real.sqrt 2 / 500) / Real.sqrt (1 - (1 / 2 : ℝ) / 2)) < 1 / 250 := by
      rw [hprod_hσ]
      have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 500)
        (by norm_num) hsqrt_three_fourths
      linarith
    have hvar_eq : ceObs.h2Norm ^ 2 * (Real.sqrt 2 / 500) ^ 2 / (1 - (1 / 2 : ℝ) / 2) =
        4 / 750000 := by
      rw [ceObs_sq_h2Norm]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        (1 / 2 : ℝ) * (Real.sqrt 2 / 500) ^ 2 / (1 - 1 / 2 / 2)
            = (1 / 2) * (Real.sqrt 2 ^ 2 / 250000) / (3 / 4) := by ring
        _ = 4 / 750000 := by rw [hsq2]; norm_num
    linarith
  have hempty : {ω : Fin 64 → Bool | generalizationLoss μ S T (X ⟨0, by decide⟩) ≤
      paperLiteralBound
        (empiricalLoss 64 S (fun i ↦ X i ω) (fun i ↦ T (X i ω) + V i ω))
        1000 (1 / 1000) 1 ceObs.h2Norm (Real.sqrt 2 / 500) (1 / 2) 0 64} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [hgen, paperLiteralBound_def]
    linarith [hemp_le ω]
  refine ⟨ceObs, sys, T, S, μ, hμ_prob, X, V, rfl, (contDiff_cePlant _).1,
    (contDiff_cePlant _).2, ceObs_sq_h2Norm, ceImmersion_solvesPDE _, ceImmersion_zero _,
    hT_lip, lipschitzWith_ceReluNet, hS_T0, hX_indep, fun _ ↦ measurable_const,
    fun _ _ ↦ show x₀ ∈ Metric.closedBall 0 1 by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx₀_norm.le,
    fun _ _ ↦ hx₀_norm.le, fun _ ↦ rfl, hV_indep,
    fun _ ↦ Measurable.of_discrete, hV_mean, hV_exp, ?_⟩
  rw [hempty]
  simp
  norm_num

/-- Counterexample refuting an extra Lipschitz factor `L_T` in the readout perturbation bound:
for a valid KKL observer `obs`, smooth 1D plant `sys`, exact KKL immersion `T`
(`LipschitzWith (1 / 10) T`, `T 0 = 0`), and linear readout `S` (`LipschitzWith 10 S`), a unit
perturbation `v` (`‖v‖ = 1`) satisfies
`‖S (T x + v) - S (T x)‖ = 10 > 1 = (10 : ℝ) * (1 / 10) * ‖v‖`. -/
theorem line213_spurious_lt_counterexample :
    ∃ (obs : KKLObserverSystem 1 1 3) (sys : ScalarAutonomousSystem 1)
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
      (S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 3)),
      obs.SolvesPDE sys T ∧
      T 0 = 0 ∧
      LipschitzWith (1 / 10 : ℝ≥0) T ∧
      LipschitzWith (10 : ℝ≥0) S ∧
      x ∈ sys.domain ∧
      ‖v‖ = 1 ∧
      ‖S (T x + v) - S (T x)‖ = 10 ∧
      (10 : ℝ) * (1 / 10 : ℝ) * ‖v‖ < ‖S (T x + v) - S (T x)‖ := by
  let sys := cePlant (1 / 10)
  let T := ceImmersion (1 / 10)
  let S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ euclid1 (10 * ⟪ceUnitVec, z⟫_ℝ)
  have hS_lip : LipschitzWith (10 : ℝ≥0) S := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    have hnorm : ‖S z₁ - S z₂‖ = 10 * |⟪ceUnitVec, z₁ - z₂⟫_ℝ| := by
      rw [EuclideanSpace.norm_eq]
      simp [S, euclid1_apply, inner_sub_right, ← mul_sub]
    have hcs : |⟪ceUnitVec, z₁ - z₂⟫_ℝ| ≤ ‖z₁ - z₂‖ := by
      simpa [norm_ceUnitVec] using abs_real_inner_le_norm ceUnitVec (z₁ - z₂)
    simp only [dist_eq_norm, NNReal.coe_ofNat]
    linarith
  have hdiff : ‖S (T 0 + ceUnitVec) - S (T 0)‖ = 10 := by
    have hT0 : T 0 = 0 := ceImmersion_zero (1 / 10)
    rw [hT0, zero_add]
    have hS0 : S 0 = 0 := by ext i; fin_cases i; simp [S, euclid1_apply]
    rw [hS0, sub_zero, EuclideanSpace.norm_eq]
    simp only [S, euclid1_apply, PiLp.continuousLinearEquiv_symm_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [inner_ceUnitVec_self]
    norm_num
  refine ⟨ceObs, sys, T, S, 0, ceUnitVec, ceImmersion_solvesPDE _, ceImmersion_zero _,
    lipschitzWith_ceImmersion (by norm_num), hS_lip,
    by simp [sys, cePlant, Metric.mem_closedBall], norm_ceUnitVec, hdiff, ?_⟩
  rw [hdiff, norm_ceUnitVec]
  norm_num

/-- Counterexample showing that `S (T 0) = 0` cannot be assumed without loss of generality when
bounding `‖x - S (T x)‖`: for a valid KKL observer `obs`, smooth 1D plant `sys` on
`𝒳 = Metric.closedBall 0 1` (`D = 1`), KKL immersion `T` (`LipschitzWith 1 T`, `T 0 = 0`), and
affine readout `S` (`LipschitzWith 1 S`, `S (T 0) ≠ 0`), `‖x - S (T x)‖ = 5 > 2 = (1 * 1 + 1) * 1`
for every `x ∈ 𝒳`. -/
theorem line215_nonzero_origin_counterexample :
    ∃ (obs : KKLObserverSystem 1 1 3) (sys : ScalarAutonomousSystem 1)
      (T : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
      (S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1)),
      sys.domain = Metric.closedBall 0 1 ∧
      obs.SolvesPDE sys T ∧
      T 0 = 0 ∧
      LipschitzWith (1 : ℝ≥0) T ∧
      LipschitzWith (1 : ℝ≥0) S ∧
      S (T 0) ≠ 0 ∧
      ∀ x ∈ sys.domain, ‖x - S (T x)‖ = 5 ∧ ((1 : ℝ) * 1 + 1) * 1 < ‖x - S (T x)‖ := by
  let sys := cePlant 1
  let T := ceImmersion 1
  let S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ euclid1 (⟪ceUnitVec, z⟫_ℝ + 5)
  have hS_lip : LipschitzWith (1 : ℝ≥0) S := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    have hnorm : ‖S z₁ - S z₂‖ = |⟪ceUnitVec, z₁ - z₂⟫_ℝ| := by
      rw [EuclideanSpace.norm_eq]
      simp [S, euclid1_apply, inner_sub_right, Real.sqrt_sq_eq_abs]
    have hcs : |⟪ceUnitVec, z₁ - z₂⟫_ℝ| ≤ ‖z₁ - z₂‖ := by
      simpa [norm_ceUnitVec] using abs_real_inner_le_norm ceUnitVec (z₁ - z₂)
    simpa [dist_eq_norm, hnorm] using hcs
  have hST0 : S (T 0) ≠ 0 := by
    intro h0
    have hcoord := congrFun (congrArg WithLp.ofLp h0) 0
    simp [S, T, ceImmersion_zero, euclid1_apply] at hcoord
  have herr : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x - S (T x)‖ = 5 := by
    intro x
    have hinner : ⟪ceUnitVec, T x⟫_ℝ = x 0 := by
      rw [show T x = (1 * x 0) • ceUnitVec from rfl, inner_smul_right, inner_ceUnitVec_self,
        one_mul, mul_one]
    rw [EuclideanSpace.norm_eq]
    simp [S, hinner, euclid1_apply]
  refine ⟨ceObs, sys, T, S, rfl, ceImmersion_solvesPDE 1, ceImmersion_zero 1,
    lipschitzWith_ceImmersion zero_le_one, hS_lip, hST0, fun x _ ↦ ?_⟩
  rw [herr x]
  norm_num

end Section3Counterexamples

/-! ### 4. Counterexample 4: Fact 1 Domain Hypotheses -/

section Fact1Counterexamples

private lemma isUnit_add_smul_one_of_isHurwitzStable_add_two {nz : ℕ}
    {A : Matrix (Fin nz) (Fin nz) ℝ}
    (hA : (A + (2 : ℝ) • (1 : Matrix (Fin nz) (Fin nz) ℝ)).IsHurwitzStable)
    {r : ℝ} (hr : r ≤ 2) :
    IsUnit (A + r • (1 : Matrix (Fin nz) (Fin nz) ℝ)) := by
  have hinj : Function.Injective (A + r • (1 : Matrix (Fin nz) (Fin nz) ℝ)).mulVec := by
    intro u v huv
    have hsub : (A + r • (1 : Matrix (Fin nz) (Fin nz) ℝ)) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    set w : Fin nz → ℝ := u - v
    by_contra hw
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hw
    have hwC : (fun i ↦ (w i : ℂ)) ≠ 0 := fun h0 ↦ hw_ne (funext fun i ↦
      Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have heig : ((A + (2 : ℝ) • (1 : Matrix (Fin nz) (Fin nz) ℝ)).map
        (algebraMap ℝ ℂ)) *ᵥ (fun i ↦ (w i : ℂ)) =
        (((2 - r : ℝ) : ℂ)) • (fun i ↦ (w i : ℂ)) := by
      ext i
      have hi := congrFun hsub i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hreal : ∑ j : Fin nz, (A i j + (if i = j then (2 : ℝ) else 0)) * w j =
          (2 - r) * w i := by
        have h1 : ∑ j : Fin nz, (A i j + (if i = j then (2 : ℝ) else 0)) * w j =
            (∑ j : Fin nz, A i j * w j) + 2 * w i := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        have h2 : (∑ j : Fin nz, A i j * w j) + r * w i = 0 := by
          simpa [Matrix.mulVec, dotProduct] using hi
        linarith
      have hcomplex := congrArg (algebraMap ℝ ℂ) hreal
      simp only [map_sum, map_mul, map_add, map_sub] at hcomplex
      simpa [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        using hcomplex
    have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hA
      ((2 - r : ℝ) : ℂ) (fun i ↦ (w i : ℂ)) hwC heig
    simp only [Complex.ofReal_re, sub_lt_zero] at hre
    linarith
  let f : (Fin nz → ℝ) →ₗ[ℝ] (Fin nz → ℝ) :=
    Matrix.toLin' (A + r • (1 : Matrix (Fin nz) (Fin nz) ℝ))
  let e : (Fin nz → ℝ) ≃ₗ[ℝ] (Fin nz → ℝ) := f.linearEquivOfInjective hinj rfl
  exact (Matrix.isUnit_toLin'_iff).mp
    ⟨⟨f, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩, rfl⟩

private lemma ball_three_halves_subset_thickenedSet_ball_half :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) ⊆
      thickenedSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) 1 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [mem_thickenedSet_iff]
  by_cases hz_half : ‖z‖ < 1 / 2
  · exact ⟨z, mem_ball_zero_iff.mpr hz_half, by simp⟩
  · push Not at hz_half
    set r : ℝ := (‖z‖ - 1 / 2) / 2
    have hr_def : r = (‖z‖ - 1 / 2) / 2 := rfl
    have hr_nonneg : 0 ≤ r := by linarith
    have hr_lt : r < 1 / 2 := by linarith
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_half
    let ξ : EuclideanSpace ℝ (Fin 2) := (r / ‖z‖) • z
    have hξ_norm : ‖ξ‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_nonneg hz_pos.le),
        div_mul_cancel₀ _ hz_pos.ne']
    have hsub_coeff : 0 ≤ 1 - r / ‖z‖ := by
      rw [sub_nonneg, div_le_one hz_pos]
      linarith
    have hzξ_norm : ‖z - ξ‖ = (‖z‖ + 1 / 2) / 2 := by
      rw [show z - ξ = (1 - r / ‖z‖) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg hsub_coeff, sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
      ring
    exact ⟨ξ, mem_ball_zero_iff.mpr (hξ_norm.trans_lt hr_lt), by linarith⟩

/-- Counterexample showing that `𝒪 ⊆ closure 𝒳` with `0 ∈ 𝒪 \ 𝒳` does not guarantee that
`C^1` solutions of the KKL PDE on `𝒪` are immersions: for the smooth polynomial system
`drift (x₀, x₁) = (-x₀, -x₁)` and `output (x₀, x₁) = x₁ + x₀ ^ 2 + x₀ * x₁ ^ 2` on
`𝒳 = {x | ‖x‖ < 1 / 2 ∧ x 1 ≠ 0}`, `𝒪 = Metric.ball 0 (1 / 2)` is bounded, open, and contained
in `closure 𝒳`, the system is `(𝒪, 1)`-backward distinguishable, yet for any `(A, B)` with
`A + 2I` Hurwitz (hence `A` Hurwitz and `A + 2I` invertible) and any `C^1` solution `T` of the KKL
PDE on `𝒪`, `T` fails to be an immersion at `0 ∈ 𝒪`
(`fderiv ℝ T 0 (EuclideanSpace.single 0 1) = 0`). -/
theorem fact1_closure_domain_counterexample :
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ < 1 / 2 ∧ x 1 ≠ 0}
    let drift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-x 0, -x 1]
    let output : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x 1 + x 0 ^ 2 + x 0 * x 1 ^ 2]
    let sys : ScalarAutonomousSystem 2 :=
      { domain := 𝒳, drift := drift, output := output }
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t ξ ↦ Real.exp (-t) • ξ
    let 𝒪 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 2)
    ContDiff ℝ ⊤ drift ∧
    ContDiff ℝ ⊤ output ∧
    (∀ x, Φ 0 x = x) ∧
    (∀ t x, HasDerivAt (fun s ↦ Φ s x) (drift (Φ t x)) t) ∧
    IsOpen 𝒪 ∧
    Bornology.IsBounded 𝒪 ∧
    𝒪 ⊆ closure 𝒳 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ 𝒪 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ 𝒳 ∧
    IsBackwardDistinguishable Φ sys 𝒪 1 ∧
    ∀ (A : Matrix (Fin 5) (Fin 5) ℝ) (B : Matrix (Fin 5) (Fin 1) ℝ),
      (A + (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).IsHurwitzStable →
      A.IsHurwitzStable ∧
      IsUnit (A + (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) ∧
      ∀ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5),
        ContDiffOn ℝ 1 T 𝒪 →
        Dynamics.IsKKLImmersion drift output A B 𝒪 T →
        fderiv ℝ T 0 (EuclideanSpace.single 0 1) = 0 := by
  intro 𝒳 drift output sys Φ 𝒪
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdrift_eq : drift = fun x ↦ euclid2 (-p0 x, -p1 x) := rfl
  have houtput_eq : output = fun x ↦ euclid1 (p1 x + p0 x ^ 2 + p0 x * p1 x ^ 2) := by
    ext x i; fin_cases i; simp [output, euclid1_apply, p0, p1]
  have hdrift_cinf : ContDiff ℝ ⊤ drift := by
    rw [hdrift_eq]
    exact euclid2.contDiff.comp (p0.contDiff.neg.prodMk p1.contDiff.neg)
  have houtput_cinf : ContDiff ℝ ⊤ output := by
    rw [houtput_eq]
    exact euclid1.contDiff.comp ((p1.contDiff.add (p0.contDiff.pow 2)).add
      (p0.contDiff.mul (p1.contDiff.pow 2)))
  have hΦ_zero : ∀ x, Φ 0 x = x := fun x ↦ by simp [Φ]
  have hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (drift (Φ t x)) t := by
    intro t x
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      rw [show (-Real.exp (-t)) = (-1 : ℝ) • Real.exp (-t) by simp]
      exact (Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_neg t)
    refine (hexp.smul_const x).congr_deriv ?_
    ext i
    fin_cases i <;> simp [Φ, drift]
  have h𝒪_closure : 𝒪 ⊆ closure 𝒳 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hx1 : x 1 = 0
    · set δ : ℝ := min (ε / 2) ((1 / 2 - ‖x‖) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx))
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
      let y : EuclideanSpace ℝ (Fin 2) := x + δ • e₁
      have hy_mem : y ∈ 𝒳 := by
        refine ⟨?_, ?_⟩
        · calc
            ‖y‖ ≤ ‖x‖ + ‖δ • e₁‖ := norm_add_le _ _
            _ = ‖x‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, he₁_norm, mul_one]
            _ < 1 / 2 := by linarith [min_le_right (ε / 2) ((1 / 2 - ‖x‖) / 2)]
        · simp [y, e₁, hx1, hδ_pos.ne']
      refine ⟨y, hy_mem, ?_⟩
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, he₁_norm, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact ⟨x, ⟨hx, hx1⟩, by simpa using hε⟩
  have hdist : IsBackwardDistinguishable Φ sys 𝒪 1 := by
    rw [isBackwardDistinguishable_iff]
    refine ⟨zero_lt_one, fun ξ₁ hξ₁ ξ₂ hξ₂ hne ↦ ?_⟩
    have hexit_bound : ∀ ξ ∈ 𝒳,
        backwardEscapeTime Φ (thickenedSet 𝒪 1) ξ ≤ ((-21 / 20 : ℝ) : EReal) := by
      intro ξ hξ
      refine Dynamics.backwardExitTime_le_of_forall_mem_Icc Φ (by norm_num) fun s hs ↦ ?_
      apply ball_three_halves_subset_thickenedSet_ball_half
      rw [Metric.mem_ball, dist_zero_right]
      have hns_le : -s ≤ 21 / 20 := by linarith [hs.1]
      have hexp_lt : Real.exp (-s) < 3 := by
        have h1 : Real.exp (-s) ≤ Real.exp (21 / 20) := Real.exp_le_exp.mpr hns_le
        have hsplit : Real.exp (21 / 20 : ℝ) = Real.exp 1 * Real.exp (1 / 20) := by
          rw [← Real.exp_add]; norm_num
        have h2 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
          have hle : 1 - (1 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
          rw [Real.exp_neg] at hle
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 20) hle
          rw [inv_inv] at hinv
          norm_num at hinv
          exact hinv
        have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 20 : ℝ)]
      rw [show Φ s ξ = Real.exp (-s) • ξ from rfl, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hξ.1, Real.exp_pos (-s)]
    have hmax_lt :
        max (backwardEscapeTime Φ (thickenedSet 𝒪 1) ξ₁)
            (backwardEscapeTime Φ (thickenedSet 𝒪 1) ξ₂) < ((-1 / 10 : ℝ) : EReal) :=
      lt_of_le_of_lt (max_le (hexit_bound ξ₁ hξ₁) (hexit_bound ξ₂ hξ₂))
        (EReal.coe_lt_coe_iff.mpr (by norm_num))
    by_contra! hall
    set c₁ : ℝ := ξ₁ 1 - ξ₂ 1
    set c₂ : ℝ := ξ₁ 0 ^ 2 - ξ₂ 0 ^ 2
    set c₃ : ℝ := ξ₁ 0 * ξ₁ 1 ^ 2 - ξ₂ 0 * ξ₂ 1 ^ 2
    set u : ℝ := Real.exp (1 / 60)
    have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (by norm_num)
    have hu_pos : 0 < u := by linarith
    have hpoly : ∀ k : ℕ, k ≤ 2 →
        c₁ + (c₂ * u) * u ^ k + (c₃ * u ^ 2) * (u ^ k) ^ 2 = 0 := by
      intro k hk
      set t : ℝ := -(((k + 1 : ℕ) : ℝ) / 60)
      have hk1_ge : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hk
      have ht_gt : (-1 / 10 : ℝ) < t := by dsimp [t]; linarith
      have ht_lt : t < 0 := by dsimp [t]; linarith
      have hlt : max (backwardEscapeTime Φ (thickenedSet 𝒪 1) ξ₁)
          (backwardEscapeTime Φ (thickenedSet 𝒪 1) ξ₂) < (t : EReal) :=
        lt_trans hmax_lt (EReal.coe_lt_coe_iff.mpr ht_gt)
      have hcoord := congrFun (congrArg WithLp.ofLp (hall t hlt ht_lt)) 0
      change (output (Φ t ξ₁)) 0 = (output (Φ t ξ₂)) 0 at hcoord
      simp only [output, Φ, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero,
        PiLp.smul_apply, smul_eq_mul] at hcoord
      have hexp_u : Real.exp (-t) = u * u ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp [t]; ring
      rw [hexp_u] at hcoord
      have hprod : (u * u ^ k) * (c₁ + (c₂ * u) * u ^ k + (c₃ * u ^ 2) * (u ^ k) ^ 2) = 0 := by
        linear_combination hcoord
      exact (mul_eq_zero.mp hprod).resolve_left (mul_pos hu_pos (pow_pos hu_pos k)).ne'
    have heq0 : c₁ + c₂ * u + c₃ * u ^ 2 = 0 := by simpa using hpoly 0 (by decide)
    have heq1 : c₁ + c₂ * u ^ 2 + c₃ * u ^ 4 = 0 := by linear_combination hpoly 1 (by decide)
    have heq2 : c₁ + c₂ * u ^ 3 + c₃ * u ^ 6 = 0 := by linear_combination hpoly 2 (by decide)
    have hd01 : (c₂ * u) * (u - 1) + (c₃ * u ^ 2) * (u ^ 2 - 1) = 0 := by
      linear_combination heq1 - heq0
    have hd12 : (c₂ * u) * u * (u - 1) + (c₃ * u ^ 2) * u ^ 2 * (u ^ 2 - 1) = 0 := by
      linear_combination heq2 - heq1
    have hu_sub : 0 < u - 1 := sub_pos.mpr hu_gt
    have hu2_sub : 0 < u ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hu_gt (by decide))
    have hc3 : c₃ = 0 :=
      (mul_eq_zero.mp (by linear_combination hd12 - u * hd01 :
        c₃ * (u ^ 3 * (u ^ 2 - 1) * (u - 1)) = 0)).resolve_right (by positivity)
    have hc2 : c₂ = 0 :=
      (mul_eq_zero.mp (by linear_combination hd01 - (u ^ 2 - 1) * u ^ 2 * hc3 :
        c₂ * (u * (u - 1)) = 0)).resolve_right (by positivity)
    have hc1 : c₁ = 0 := by rw [hc2, hc3] at heq0; linear_combination heq0
    have hξ_1 : ξ₁ 1 = ξ₂ 1 := sub_eq_zero.mp hc1
    have hξ_0 : ξ₁ 0 = ξ₂ 0 := by
      have hmul : (ξ₁ 0 - ξ₂ 0) * ξ₁ 1 ^ 2 = 0 := by
        have hsub : ξ₁ 0 * ξ₁ 1 ^ 2 - ξ₂ 0 * ξ₂ 1 ^ 2 = 0 := hc3
        rw [← hξ_1] at hsub; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hξ₁.2))
    apply hne
    ext i
    fin_cases i <;> [exact hξ_0; exact hξ_1]
  refine ⟨hdrift_cinf, houtput_cinf, hΦ_zero, hΦ_ode, Metric.isOpen_ball,
    Metric.isBounded_ball, h𝒪_closure, Metric.mem_ball_self (by norm_num),
    fun h0 ↦ by simp [𝒳] at h0, hdist, fun A B hA2 ↦ ?_⟩
  have hA_hurwitz : A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv hmv
    have heig2 : ((A + (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)).map
        (algebraMap ℝ ℂ)) *ᵥ v = (z + 2) • v := by
      ext i
      have hi := congrFun hmv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.smul_apply] at hi ⊢
      have hi' : (∑ j : Fin 5, (A i j : ℂ) * v j) = z * v i := by simpa using hi
      have hreal : ∀ j : Fin 5,
          (algebraMap ℝ ℂ) (A i j + 2 * if i = j then 1 else 0) =
            (A i j : ℂ) + (if i = j then (2 : ℂ) else 0) := fun j ↦ by
        by_cases hij : i = j <;> simp [hij]
      simp_rw [hreal]
      have hsplit : ∑ j : Fin 5, ((A i j : ℂ) + (if i = j then (2 : ℂ) else 0)) * v j =
          (∑ j : Fin 5, (A i j : ℂ) * v j) + 2 * v i := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hsplit, hi']
      ring
    have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hA2 (z + 2) v hv heig2
    have hre2 : (z + 2).re = z.re + 2 := rfl
    linarith
  have hunit2 : IsUnit (A + (2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) :=
    isUnit_add_smul_one_of_isHurwitzStable_add_two hA2 le_rfl
  refine ⟨hA_hurwitz, hunit2, fun T hT_c1 hT_pde ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let v : EuclideanSpace ℝ (Fin 5) := fderiv ℝ T 0 e₀
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ 𝒪 := Metric.mem_ball_self (by norm_num)
  have hpde0 : A *ᵥ (T 0).ofLp = 0 := by
    have h0 := hT_pde.2 0 h0_mem
    have hdrift0 : drift 0 = 0 := by ext i; fin_cases i <;> simp [drift]
    have houtput0 : output 0 = 0 := by ext i; fin_cases i; simp [output]
    rw [hdrift0, houtput0, ContinuousLinearMap.map_zero] at h0
    have hcoe := congrArg WithLp.ofLp h0
    change 0 = A *ᵥ (T 0).ofLp + B *ᵥ (0 : Fin 1 → ℝ) at hcoe
    simpa using hcoe.symm
  have htend_slope : Tendsto (fun s : ℝ ↦ s⁻¹ • (T (s • e₀) - T 0)) (𝓝[≠] 0) (𝓝 v) := by
    have hTd : DifferentiableAt ℝ T 0 :=
      (hT_c1.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)
    have hcurve : HasFDerivAt (fun s : ℝ ↦ s • e₀)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e₀) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const e₀
    rw [show (0 : EuclideanSpace ℝ (Fin 2)) = (0 : ℝ) • e₀ by simp] at hTd
    have hv_eq_deriv : (fderiv ℝ T ((0 : ℝ) • e₀) ∘SL
        (ContinuousLinearMap.id ℝ ℝ).smulRight e₀) 1 = v := by simp [v]
    have ht0 := hv_eq_deriv ▸
      hasDerivAt_iff_tendsto_slope.mp (hTd.hasFDerivAt.comp 0 hcurve).hasDerivAt
    exact ht0.congr fun s ↦ PiLp.ext fun i ↦ by simp [slope_def_module]
  have htend_fderiv : Tendsto (fun s : ℝ ↦ fderiv ℝ T (s • e₀) e₀) (𝓝[≠] 0) (𝓝 v) := by
    have hcont_fd : ContinuousAt (fderiv ℝ T) (0 : EuclideanSpace ℝ (Fin 2)) :=
      (hT_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
        (Metric.isOpen_ball.mem_nhds h0_mem)
    have hcont_curve : ContinuousAt (fun s : ℝ ↦ s • e₀) (0 : ℝ) :=
      continuous_id.continuousAt.smul continuous_const.continuousAt
    have hcont_fd' : ContinuousAt (fderiv ℝ T) ((fun s : ℝ ↦ s • e₀) (0 : ℝ)) := by
      simpa using hcont_fd
    have hcomp : ContinuousAt (fun s : ℝ ↦ fderiv ℝ T (s • e₀)) (0 : ℝ) :=
      ContinuousAt.comp hcont_fd' hcont_curve
    have hcont_eval : ContinuousAt (fun s : ℝ ↦ fderiv ℝ T (s • e₀) e₀) (0 : ℝ) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 5)) e₀).continuous.continuousAt.comp
        hcomp
    simpa [v] using hcont_eval.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  let bVec : EuclideanSpace ℝ (Fin 5) :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm (Matrix.mulVec B (fun _ ↦ 1))
  let aCLM : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have haCLM_apply : ∀ (w : EuclideanSpace ℝ (Fin 5)) (i : Fin 5),
      (aCLM w) i = ∑ j : Fin 5, A i j * w j := fun _ _ ↦ rfl
  have hbVec_apply : ∀ i : Fin 5, bVec i = B i 0 := fun i ↦ by
    simp [bVec, Matrix.mulVec, dotProduct]
  have htend_rhs : Tendsto (fun s : ℝ ↦ -(aCLM (s⁻¹ • (T (s • e₀) - T 0))) - s • bVec)
      (𝓝[≠] 0) (𝓝 (-(aCLM v) - (0 : EuclideanSpace ℝ (Fin 5)))) := by
    refine (aCLM.continuous.continuousAt.tendsto.comp htend_slope).neg.sub ?_
    have hzero_smul : ContinuousAt (fun s : ℝ ↦ s • bVec) (0 : ℝ) :=
      continuous_id.continuousAt.smul continuous_const.continuousAt
    simpa using hzero_smul.tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : (fun s : ℝ ↦ fderiv ℝ T (s • e₀) e₀) =ᶠ[𝓝[≠] 0]
      (fun s : ℝ ↦ -(aCLM (s⁻¹ • (T (s • e₀) - T 0))) - s • bVec) := by
    have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [nhdsWithin_le_nhds hball,
      (self_mem_nhdsWithin : ({0} : Set ℝ)ᶜ ∈ 𝓝[≠] (0 : ℝ))] with s hs_ball hs_ne
    have hs_mem : s • e₀ ∈ 𝒪 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      exact mem_ball_zero_iff.mp hs_ball
    have hpde_s := hT_pde.2 (s • e₀) hs_mem
    have hdrift_s : drift (s • e₀) = (-s) • e₀ := by ext i; fin_cases i <;> simp [drift, e₀]
    have houtput_s : output (s • e₀) = euclid1 (s ^ 2) := by
      ext i; fin_cases i; simp [output, e₀, euclid1_apply]
    rw [hdrift_s, ContinuousLinearMap.map_smul, houtput_s] at hpde_s
    have hs_ne' : (s : ℝ) ≠ 0 := hs_ne
    refine PiLp.ext fun i ↦ ?_
    have hi := congrFun (congrArg WithLp.ofLp hpde_s) i
    have hi0 := congrFun hpde0 i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.continuousLinearEquiv_symm_apply,
      Pi.add_apply, Matrix.mulVec, dotProduct, euclid1_apply] at hi hi0
    have hA0 : ∑ j : Fin 5, A i j * T 0 j = 0 := hi0
    have hB1 : ∑ j : Fin 1, B i j * (![s ^ 2] : Fin 1 → ℝ) j = B i 0 * s ^ 2 := by simp
    rw [hB1] at hi
    rw [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, haCLM_apply, hbVec_apply]
    have hmul_sum : ∑ j : Fin 5, A i j * (s⁻¹ • (T (s • e₀) - T 0)) j =
        s⁻¹ * ((∑ j : Fin 5, A i j * T (s • e₀) j) - (∑ j : Fin 5, A i j * T 0 j)) := by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_) <;> ring
    rw [hmul_sum, hA0, sub_zero]
    field_simp
    linear_combination -hi
  have hv_eq : v = -(aCLM v) := by
    simpa using tendsto_nhds_unique htend_fderiv (htend_rhs.congr' hev_eq.symm)
  have hker : (A + (1 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ v.ofLp = 0 := by
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hv_eq) i
    rw [PiLp.neg_apply, haCLM_apply] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    linarith
  have hunit1 := isUnit_add_smul_one_of_isHurwitzStable_add_two hA2 (by norm_num : (1 : ℝ) ≤ 2)
  have hv0 : v.ofLp = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero ((Matrix.isUnit_iff_isUnit_det _).mp hunit1).ne_zero hker
  exact PiLp.ext fun i ↦ congrFun hv0 i

private lemma eq_of_exp_mul_add_arctan_eq {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂)
    (heq : ∀ s : ℝ, 0 < s →
      b₁ * Real.exp (s * Real.exp a₁) + Real.arctan a₁ =
        b₂ * Real.exp (s * Real.exp a₂) + Real.arctan a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · have h1 := heq 1 zero_lt_one
    rw [one_mul] at h1
    have hmul : (b₁ - b₂) * Real.exp (Real.exp a₁) = 0 := by linear_combination h1
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (Real.exp_pos _).ne')⟩
  · have hexp_lt : Real.exp a₁ < Real.exp a₂ := Real.exp_lt_exp.mpr ha_lt
    have hb2 : b₂ = 0 := by
      have htend_rhs : Tendsto (fun s : ℝ ↦
          b₁ * Real.exp (s * (Real.exp a₁ - Real.exp a₂)) +
            (Real.arctan a₁ - Real.arctan a₂) * Real.exp (-s * Real.exp a₂)) atTop (𝓝 0) := by
        have harg1 : Tendsto (fun s : ℝ ↦ s * (Real.exp a₁ - Real.exp a₂)) atTop atBot :=
          Tendsto.atTop_mul_const_of_neg (sub_neg.mpr hexp_lt) tendsto_id
        have harg2 : Tendsto (fun s : ℝ ↦ -s * Real.exp a₂) atTop atBot := by
          rw [show (fun s : ℝ ↦ -s * Real.exp a₂) = fun s : ℝ ↦ s * (-Real.exp a₂) by
            ext s; ring]
          exact Tendsto.atTop_mul_const_of_neg (neg_neg_iff_pos.mpr (Real.exp_pos a₂)) tendsto_id
        simpa using ((Real.tendsto_exp_atBot.comp harg1).const_mul b₁).add
          ((Real.tendsto_exp_atBot.comp harg2).const_mul (Real.arctan a₁ - Real.arctan a₂))
      have hev : (fun _ : ℝ ↦ b₂) =ᶠ[atTop]
          (fun s : ℝ ↦ b₁ * Real.exp (s * (Real.exp a₁ - Real.exp a₂)) +
            (Real.arctan a₁ - Real.arctan a₂) * Real.exp (-s * Real.exp a₂)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        have hs_eq := heq s hs
        have he1 : Real.exp (s * Real.exp a₁) =
            Real.exp (s * (Real.exp a₁ - Real.exp a₂)) * Real.exp (s * Real.exp a₂) := by
          rw [← Real.exp_add]; ring_nf
        have he2 : (1 : ℝ) = Real.exp (-s * Real.exp a₂) * Real.exp (s * Real.exp a₂) := by
          rw [← Real.exp_add]; simp
        have hmul : (b₂ - (b₁ * Real.exp (s * (Real.exp a₁ - Real.exp a₂)) +
            (Real.arctan a₁ - Real.arctan a₂) * Real.exp (-s * Real.exp a₂))) *
            Real.exp (s * Real.exp a₂) = 0 := by
          linear_combination -hs_eq + b₁ * he1 + (Real.arctan a₁ - Real.arctan a₂) * he2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (Real.exp_pos _).ne')
      exact tendsto_nhds_unique tendsto_const_nhds (htend_rhs.congr' hev.symm)
    have h1 := heq 1 zero_lt_one
    have h2 := heq 2 (by norm_num)
    rw [hb2] at h1 h2
    simp only [zero_mul, one_mul, zero_add] at h1 h2
    have hexp2 : Real.exp (2 * Real.exp a₁) = Real.exp (Real.exp a₁) * Real.exp (Real.exp a₁) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp2] at h2
    have hexp_pos : 0 < Real.exp (Real.exp a₁) := Real.exp_pos _
    have hexp_sub : 0 < Real.exp (Real.exp a₁) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos a₁))
    have hb1 : b₁ = 0 :=
      (mul_eq_zero.mp (by linear_combination h2 - h1 :
        b₁ * (Real.exp (Real.exp a₁) * (Real.exp (Real.exp a₁) - 1)) = 0)).resolve_right
        (by positivity)
    rw [hb1, zero_mul, zero_add] at h1
    exact False.elim ((Real.arctan_strictMono ha_lt).ne h1)

private lemma not_isKKLImmersion_unbounded_of_pos_diag {nz : ℕ}
    (d : Fin nz → ℝ) (hd : ∀ i, 0 < d i)
    (B : Matrix (Fin nz) (Fin 1) ℝ) (hB : B ≠ 0)
    (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin nz)) :
    let drift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ euclid2 (0, -Real.exp (x 0) * x 1)
    let output : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ euclid1 (x 1 + Real.arctan (x 0))
    ¬ Dynamics.IsKKLImmersion drift output (-Matrix.diagonal d) B Set.univ T := by
  intro drift output hT
  have hex_i : ∃ i : Fin nz, B i 0 ≠ 0 := by
    by_contra! h0; apply hB; ext i j; fin_cases j; exact h0 i
  rcases hex_i with ⟨i, hbeta⟩
  set lam : ℝ := d i
  set beta : ℝ := B i 0
  have hlam : 0 < lam := hd i
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ euclid2 (Real.log lam, y)
  let g : ℝ → ℝ := fun y ↦ (T (γ y)) i
  let pi : EuclideanSpace ℝ (Fin nz) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hT_diff : Differentiable ℝ T := differentiableOn_univ.mp hT.1
  have hγ_eq : γ = fun y ↦ euclid2 (Real.log lam, 0) + y • euclid2 (0, 1) := by
    ext y j; fin_cases j <;> simp [γ, euclid2_apply]
  have hγ_fderiv : ∀ y : ℝ,
      HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℝ).smulRight (euclid2 (0, 1))) y := by
    intro y; rw [hγ_eq]
    exact ((hasFDerivAt_id y).smul_const (euclid2 (0, 1))).const_add (euclid2 (Real.log lam, 0))
  have hg_deriv : ∀ y : ℝ, HasDerivAt g ((fderiv ℝ T (γ y) (euclid2 (0, 1))) i) y :=
    fun y ↦ ((pi.hasFDerivAt.comp (γ y) (hT_diff (γ y)).hasFDerivAt).comp y
      (hγ_fderiv y)).hasDerivAt.congr_deriv (by simp [pi])
  have hg_diff : Differentiable ℝ g := fun y ↦ (hg_deriv y).differentiableAt
  have hode : ∀ y : ℝ,
      (-lam * y) * deriv g y = -lam * g y + beta * (y + Real.arctan (Real.log lam)) := by
    intro y
    have hpde := hT.2 (γ y) (Set.mem_univ _)
    have hdrift_y : drift (γ y) = (-lam * y) • euclid2 (0, 1) := by
      ext j; fin_cases j <;> simp [drift, γ, euclid2_apply, Real.exp_log hlam]
    rw [hdrift_y, ContinuousLinearMap.map_smul] at hpde
    have hi := congrFun (congrArg WithLp.ofLp hpde) i
    rw [(hg_deriv y).deriv]
    simpa [g, γ, lam, beta, output, euclid1_apply, euclid2_apply, Matrix.mulVec, dotProduct,
      Matrix.diagonal_apply, Fin.sum_univ_one] using hi
  have hg0 : lam * g 0 = beta * Real.arctan (Real.log lam) := by linarith [hode 0]
  let h : ℝ → ℝ := fun y ↦ (g y - g 0) / y + (beta / lam) * Real.log y
  have hh_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt h 0 y := by
    intro y hy
    have hy_ne : y ≠ 0 := ne_of_gt hy
    have h1 := ((hg_diff y).hasDerivAt.sub_const (g 0)).div (hasDerivAt_id y) hy_ne
    have h2 := (Real.hasDerivAt_log hy_ne).const_mul (beta / lam)
    refine (h1.add h2).congr_deriv ?_
    have hode_y := hode y
    have hlam_ne : lam ≠ 0 := hlam.ne'
    dsimp
    field_simp
    linear_combination -hode_y + hg0
  have hh_diff : DifferentiableOn ℝ h (Set.Ioi (0 : ℝ)) :=
    fun y hy ↦ (hh_deriv y hy).differentiableAt.differentiableWithinAt
  have hh_eqOn : (Set.Ioi (0 : ℝ)).EqOn (deriv h) 0 := fun y hy ↦ (hh_deriv y hy).deriv
  have hlog_eq : (fun y : ℝ ↦ (lam / beta) * ((g 1 - g 0) - slope g 0 y)) =ᶠ[𝓝[>] (0 : ℝ)]
      Real.log := by
    refine eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ ?_
    have hconst : h y = h 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hh_diff hh_eqOn hy zero_lt_one
    have hh1 : h 1 = g 1 - g 0 := by simp [h]
    rw [hh1] at hconst
    rw [show slope g 0 y = (g y - g 0) / y by simp [slope_def_field]]
    have hmul : (beta / lam) * Real.log y = (g 1 - g 0) - (g y - g 0) / y := by linarith
    have hlam_ne : lam ≠ 0 := hlam.ne'
    rw [← hmul]
    field_simp
  have htend_slope : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hg_diff 0).hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ (hy : 0 < _) ↦ ne_of_gt hy)
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _
    (((tendsto_const_nhds.sub htend_slope).const_mul (lam / beta)).congr' hlog_eq)

/-- Counterexample showing that unbounded backward-distinguishable systems on `Set.univ` need not
possess global `C^1` KKL PDE solutions: the complete `C^∞` system
`drift (x₀, x₁) = (0, -Real.exp x₀ * x₁)`, `output (x₀, x₁) = x₁ + Real.arctan x₀` on
`𝒳 = 𝒪 = Set.univ` is `(𝒪, ε)`-backward distinguishable for every `ε > 0`, yet for every `ρ > 0`
and every diagonal Hurwitz matrix `A = -Matrix.diagonal d` with an eigenvalue `< -max ρ 1` and
`B ≠ 0` (as well as an explicit controllable `obs : KKLObserverSystem 2 1 5` with
`obs.stateMat + ρ I` Hurwitz), no `C^1` solution `T` of the KKL PDE exists on `Set.univ`. -/
theorem fact1_unbounded_domain_counterexample :
    let drift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -Real.exp (x 0) * x 1]
    let output : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x 1 + Real.arctan (x 0)]
    let sys : ScalarAutonomousSystem 2 :=
      { domain := Set.univ, drift := drift, output := output }
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t ξ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![ξ 0, Real.exp (-t * Real.exp (ξ 0)) * ξ 1]
    ContDiff ℝ ⊤ drift ∧
    ContDiff ℝ ⊤ output ∧
    (∀ x, Φ 0 x = x) ∧
    (∀ t x, HasDerivAt (fun s ↦ Φ s x) (drift (Φ t x)) t) ∧
    ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ ε : ℝ, 0 < ε → IsBackwardDistinguishable Φ sys Set.univ ε) ∧
    (∀ (ρ : ℝ), 0 < ρ →
      (∀ {nz : ℕ} (d : Fin nz → ℝ),
        (-Matrix.diagonal d).IsHurwitzStable →
        (∃ i, -d i < -max ρ 1) →
        ∀ (B : Matrix (Fin nz) (Fin 1) ℝ), B ≠ 0 →
        ∀ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin nz),
          ContDiff ℝ 1 T →
          ¬ Dynamics.IsKKLImmersion drift output (-Matrix.diagonal d) B Set.univ T) ∧
      (∃ obs : KKLObserverSystem 2 1 5,
        (obs.stateMat + ρ • (1 : Matrix (Fin 5) (Fin 5) ℝ)).IsHurwitzStable ∧
        ∀ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5),
          ContDiff ℝ 1 T → ¬ obs.SolvesPDE sys T)) := by
  intro drift output sys Φ
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdrift_eq : drift = fun x ↦ euclid2 (0, -(Real.exp (p0 x)) * p1 x) := rfl
  have houtput_eq : output = fun x ↦ euclid1 (p1 x + Real.arctan (p0 x)) := by
    ext x i; fin_cases i; simp [output, euclid1_apply, p0, p1]
  have hdrift_cinf : ContDiff ℝ ⊤ drift := by
    rw [hdrift_eq]
    exact euclid2.contDiff.comp (contDiff_const.prodMk
      ((Real.contDiff_exp.comp p0.contDiff).neg.mul p1.contDiff))
  have houtput_cinf : ContDiff ℝ ⊤ output := by
    rw [houtput_eq]
    exact euclid1.contDiff.comp (p1.contDiff.add (Real.contDiff_arctan.comp p0.contDiff))
  have hΦ_zero : ∀ x, Φ 0 x = x := fun x ↦ by ext i; fin_cases i <;> simp [Φ]
  have hΦ_ode : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (drift (Φ t x)) t := by
    intro t x
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * Real.exp (x 0)) (-Real.exp (x 0)) t := by
      simpa using (hasDerivAt_id t).neg.mul_const (Real.exp (x 0))
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * Real.exp (x 0)))
        ((-Real.exp (x 0)) * Real.exp (-t * Real.exp (x 0))) t := by
      rw [show (-Real.exp (x 0)) * Real.exp (-t * Real.exp (x 0)) =
          (-Real.exp (x 0)) • Real.exp (-t * Real.exp (x 0)) by rfl]
      exact (Real.hasDerivAt_exp (-t * Real.exp (x 0))).scomp t hlin
    have hΦ_decomp : (fun s ↦ Φ s x) =
        fun s ↦ euclid2 (x 0, 0) + (Real.exp (-s * Real.exp (x 0)) * x 1) • euclid2 (0, 1) := by
      ext s i; fin_cases i <;> simp [Φ, euclid2_apply]
    rw [hΦ_decomp]
    refine ((hexp.mul_const (x 1)).smul_const (euclid2 (0, 1))).const_add (euclid2 (x 0, 0))
      |>.congr_deriv ?_
    ext i
    fin_cases i
    · simp [drift, euclid2_apply]
    · simp [drift, Φ, euclid2_apply]; ring
  have hunbounded : ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hbdd
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let x : EuclideanSpace ℝ (Fin 2) := euclid2 (max C 0 + 1, 0)
    have hle := hC x (Set.mem_univ x)
    have hnorm : ‖x‖ = max C 0 + 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [x, euclid2_apply, Real.sqrt_sq (by positivity : 0 ≤ max C 0 + 1)]
    linarith [le_max_left C 0]
  have hdist : ∀ ε : ℝ, 0 < ε → IsBackwardDistinguishable Φ sys Set.univ ε := by
    intro ε hε
    have hthick : thickenedSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ε = Set.univ := by
      ext z; rw [mem_thickenedSet_iff]
      exact ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ ⟨z, Set.mem_univ z, by simpa using hε⟩⟩
    rw [isBackwardDistinguishable_iff]
    refine ⟨hε, fun ξ₁ _ ξ₂ _ hne ↦ ?_⟩
    by_contra! hall
    have heq_coord : ∀ s : ℝ, 0 < s →
        ξ₁ 1 * Real.exp (s * Real.exp (ξ₁ 0)) + Real.arctan (ξ₁ 0) =
          ξ₂ 1 * Real.exp (s * Real.exp (ξ₂ 0)) + Real.arctan (ξ₂ 0) := by
      intro s hs
      have hmax : max (backwardEscapeTime Φ (thickenedSet Set.univ ε) ξ₁)
          (backwardEscapeTime Φ (thickenedSet Set.univ ε) ξ₂) < ((-s : ℝ) : EReal) := by
        change max (Dynamics.backwardExitTime Φ (thickenedSet Set.univ ε) ξ₁)
          (Dynamics.backwardExitTime Φ (thickenedSet Set.univ ε) ξ₂) < ((-s : ℝ) : EReal)
        rw [hthick, Dynamics.backwardExitTime_univ, Dynamics.backwardExitTime_univ, max_self]
        exact EReal.bot_lt_coe (-s)
      have h := hall (-s) hmax (neg_lt_zero.mpr hs)
      have hcoord := congrFun (congrArg WithLp.ofLp h) 0
      simpa [sys, output, Φ, mul_comm] using hcoord
    have hξ_eq : ξ₁ 0 = ξ₂ 0 ∧ ξ₁ 1 = ξ₂ 1 := by
      rcases le_total (ξ₁ 0) (ξ₂ 0) with h12 | h21
      · exact eq_of_exp_mul_add_arctan_eq h12 heq_coord
      · have hsymm := eq_of_exp_mul_add_arctan_eq h21 (fun s hs ↦ (heq_coord s hs).symm)
        exact ⟨hsymm.1.symm, hsymm.2.symm⟩
    apply hne
    ext i; fin_cases i <;> [exact hξ_eq.1; exact hξ_eq.2]
  have hdrift_euclid : drift = fun x ↦ euclid2 (0, -Real.exp (x 0) * x 1) := rfl
  have houtput_euclid : output = fun x ↦ euclid1 (x 1 + Real.arctan (x 0)) := by
    ext x i; fin_cases i; simp [output, euclid1_apply]
  refine ⟨hdrift_cinf, houtput_cinf, hΦ_zero, hΦ_ode, hunbounded, hdist, fun ρ hρ ↦ ⟨?_, ?_⟩⟩
  · intro nz d hA _ B hB T _ hT_pde
    have hd_pos : ∀ i, 0 < d i := by
      intro i
      have heig : ((-Matrix.diagonal d).map (algebraMap ℝ ℂ)) *ᵥ (Pi.single i (1 : ℂ)) =
          ((-d i : ℝ) : ℂ) • (Pi.single i (1 : ℂ)) := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply,
          Matrix.diagonal_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Ne.symm hij]
      have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hA (-d i : ℝ)
        (Pi.single i (1 : ℂ)) (by simp) heig
      simpa using hre
    rw [hdrift_euclid, houtput_euclid] at hT_pde
    exact not_isKKLImmersion_unbounded_of_pos_diag d hd_pos B hB T hT_pde
  · let d : Fin 5 → ℝ := fun i ↦ max ρ 1 + 1 + (i : ℝ)
    have hd_pos : ∀ i : Fin 5, 0 < d i := fun i ↦ by
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith [le_max_right ρ 1]
    have hd_inj : Function.Injective d := fun i j hij ↦
      Fin.ext (Nat.cast_injective (add_left_cancel hij))
    let B : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let obs : KKLObserverSystem 2 1 5 :=
      { stateMat := -Matrix.diagonal d
        inputMat := B
        hurwitz := Dynamics.isHurwitzStable_neg_diagonal d hd_pos
        controllable := isControllable_neg_diagonal d (fun _ ↦ 1) hd_inj
          (fun _ ↦ one_ne_zero)
        dim_ge := by norm_num }
    have hhurwitz_rho : (obs.stateMat + ρ • (1 : Matrix (Fin 5) (Fin 5) ℝ)).IsHurwitzStable := by
      have hdiag : obs.stateMat + ρ • (1 : Matrix (Fin 5) (Fin 5) ℝ) =
          -Matrix.diagonal (fun i ↦ d i - ρ) := by
        ext i j; by_cases hij : i = j <;> simp [obs, hij]; ring
      rw [hdiag]
      exact Dynamics.isHurwitzStable_neg_diagonal _ fun i ↦ by
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        linarith [le_max_left ρ 1, le_max_right ρ 1]
    have hB_ne : B ≠ 0 := fun h0 ↦ by
      have h00 := congr_fun₂ h0 0 0
      simp [B] at h00
    refine ⟨obs, hhurwitz_rho, fun T _ hT_pde ↦ ?_⟩
    rw [KKLObserverSystem.solvesPDE_iff] at hT_pde
    change Dynamics.IsKKLImmersion drift output (-Matrix.diagonal d) B Set.univ T at hT_pde
    rw [hdrift_euclid, houtput_euclid] at hT_pde
    exact not_isKKLImmersion_unbounded_of_pos_diag d hd_pos B hB_ne T hT_pde

end Fact1Counterexamples

end Papers.arxiv_2310_03187
