module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihui Zhu, Joseph M. Lukens, Brian T.
   Kirby, "On the connection between least squares, regularization, and classical shadows",
   arXiv:2310.16921 (v4), https://arxiv.org/abs/2310.16921, DOI:
   https://doi.org/10.22331/q-2024-08-29-1455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2310_16921.LeastSquares
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Probability.Distributions.Multinomial.Measurability

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Topology.Instances.Matrix

/-!
# Classical Shadows Channel, Two-Stage Measurement Law, Mismatch, and Multishot Duplication

Formalization of Section 3.2 (`sec:CS`), Section 4.3 (distribution mismatch under mixture
models), and Section 4.4 (single-shot vs. multishot POVM duplication equivalence) of
Zhihui Zhu, Joseph M. Lukens, and Brian T. Kirby, *On the connection between least squares,
regularization, and classical shadows* (`arXiv:2310.16921v4`, *Quantum* 8, 1455 (2024)).

## Main declarations

- `povmGramOp`: single-POVM normal operator `A_m† A_m : X ↦ ∑ k, trace (A_m k * X) • A_m k`.
- `shadowChannel`, `shadowChannelEquiv`: expected quantum shadow channel
  `M(ρ) = E[A† A(ρ)] = ∫ θ, povmGramOp (A θ) ρ ∂P` (`Eq. 13`, `\label{eq:Exp-AtA}`) and its
  linear equivalence inverse `M⁻¹` when `IsUnit M`.
- `csShadow`, `csEstimator`: single-round CS shadow `M⁻¹(A_m†(p̂_m))` and averaged CS estimator
  `(1 / M) ∑_m csShadow M⁻¹ (A m) (p m)` (`Eq. 14`, `\label{eq:shadow-v3}`).
- `shotKernel`, `singleRoundMeasure`, `ensembleMeasure`: Born-rule multinomial shot kernel,
  two-stage single-round measure `P ⊗ₘ shotKernel`, and `M`-round independent product measure.
- `integral_csShadow_singleRound`, `integral_csEstimator_ensemble`: exact unbiasedness
  `E[wh ρ_m] = ρ` and `E[wh ρ] = ρ` (`Eq. 15`).
- `mixtureMeasure`, `integral_csShadow_mismatch`, `integral_csEstimator_mixture_bias`,
  `integral_rlsEstimator_shotPiMeasure`: Section 4.3 distribution-mismatch bias formula
  `E[wh ρ] - ρ = η • (M_P⁻¹ (M_Q ρ) - ρ)` for mixtures `(1 - η) P + η Q` vs. conditional
  expectation `(A† A + μ I)⁻¹ (A† A ρ) = ρ - μ (A† A + μ I)⁻¹ ρ` of `rlsEstimator` given realized
  POVMs `A` (independent of any assumed POVM sampling prior).
- `shotCounts`, `dupPOVM`, `dupOneHot`, `csEstimator_dup_eq`, `lsEstimator_dup_eq`,
  `rlsEstimator_dup_eq`, `rlsEstimator_dup_unscaled_eq`: Section 4.4 multishot duplication
  equivalence (`L_eff = 1`, `M_eff = M L`), exact for CS and LS and requiring `μ_eff = L * μ` for
  RLS.

## Source correspondence

- `\label{eq:Exp-AtA}`: `shadowChannel`, `shadowChannel_apply`,
  `shadowChannel_eq_integral_ensembleGramOp`.
- `\label{eq:shadow-v3}`: `csShadow`, `csEstimator`, `integral_csShadow_singleRound`,
  `integral_csEstimator_ensemble`.
- Section 4.3 (`\label{fig:RLS-Shadow-model-shift}`): `mixtureMeasure`,
  `integral_csEstimator_mixture_bias`, `integral_rlsEstimator_shotPiMeasure`.
- Section 4.4: `csEstimator_dup_eq`, `lsEstimator_dup_eq`, `rlsEstimator_dup_eq`.

## Formalization notes

- Section 4.4 states that multishot `L > 1` shadows in Eqs. (12, 14) can always be viewed as
  single-shot shadows with `M_eff = M L` duplicated POVMs; while exact for CS (`csEstimator_dup_eq`)
  and LS (`lsEstimator_dup_eq`), for RLS (`μ > 0`) duplication multiplies `A† A` and `A† p̂` by
  `L` while leaving `μ I` unscaled, so equality holds for `μ_eff = L * μ` (`rlsEstimator_dup_eq`),
  whereas unscaled `μ` corresponds to effective penalty `μ / L` (`rlsEstimator_dup_unscaled_eq`).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2310_16921

section SinglePOVMGramAndChannel

open scoped Matrix.Norms.Frobenius

variable {d κ : Type*}

/-- Single-POVM normal (Gram) operator `A† ∘ A : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ`. -/
def povmGramOp [Fintype d] [Fintype κ] (A : κ → Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
  povmAdjoint A ∘ₗ povmOp A

/-- Definitional unfolding of `povmGramOp`. -/
theorem povmGramOp_def [Fintype d] [Fintype κ] (A : κ → Matrix d d ℂ) :
    povmGramOp A = povmAdjoint A ∘ₗ povmOp A := by rfl

/-- Explicit expansion `povmGramOp A X = ∑ k, (A k * X).trace • A k` when every `A k` is
Hermitian. -/
@[simp]
theorem povmGramOp_apply [Fintype d] [Fintype κ] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) (X : Matrix d d ℂ) :
    povmGramOp A X = ∑ k : κ, (A k * X).trace • A k := by
  rw [povmGramOp_def, LinearMap.comp_apply, povmAdjoint_apply hA]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [povmOp_apply]

/-- `povmGramOp A` commutes with conjugate transposition when every `A k` is Hermitian. -/
theorem povmGramOp_conjTranspose [Fintype d] [Fintype κ] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) (X : Matrix d d ℂ) :
    (povmGramOp A X)ᴴ = povmGramOp A Xᴴ := by
  simp only [povmGramOp_apply hA, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    (hA _).eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htr : star (A k * X).trace = (A k * Xᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (hA k).eq,
      Matrix.trace_mul_comm]
  rw [htr]

/-- `povmGramOp A` maps Hermitian matrices to Hermitian matrices. -/
theorem isHermitian_povmGramOp [Fintype d] [Fintype κ] {A : κ → Matrix d d ℂ}
    (hA : ∀ k, (A k).IsHermitian) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (povmGramOp A X).IsHermitian := by
  rw [Matrix.IsHermitian, povmGramOp_conjTranspose hA, hX.eq]

/-- `povmGramOp A` is self-adjoint for the complex Frobenius inner product. -/
theorem inner_povmGramOp_comm [Fintype d] [Fintype κ] (A : κ → Matrix d d ℂ)
    (X Y : Matrix d d ℂ) :
    ⟪X, povmGramOp A Y⟫_ℂ = ⟪povmGramOp A X, Y⟫_ℂ := by
  rw [povmGramOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_povmAdjoint_left, ← inner_conj_symm X, inner_povmAdjoint_left, inner_conj_symm]

/-- Positive semidefinite quadratic form `⟪X, povmGramOp A X⟫_ℂ = ‖povmOp A X‖ ^ 2`. -/
theorem inner_povmGramOp_self [Fintype d] [Fintype κ] (A : κ → Matrix d d ℂ)
    (X : Matrix d d ℂ) :
    ⟪X, povmGramOp A X⟫_ℂ = ((‖povmOp A X‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_povmGramOp_comm, povmGramOp_def, LinearMap.comp_apply, inner_povmAdjoint_left,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- For any POVM effect `E`, `‖E‖ ^ 2 ≤ (E.trace).re`. -/
theorem norm_sq_le_re_trace_of_isEffect [Fintype d] [DecidableEq d]
    {E : Matrix d d ℂ} (hE : E.IsEffect) :
    ‖E‖ ^ 2 ≤ (E.trace).re := by
  have hre : 0 ≤ (⟪E, 1 - E⟫_ℂ).re := hE.posSemidef.re_frobenius_inner_nonneg hE.one_sub.posSemidef
  have hid : ⟪E, 1 - E⟫_ℂ = E.trace - ((‖E‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hE.isHermitian.eq, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub]
    have hnorm : (E * E).trace = ((‖E‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪E, E⟫_ℂ = ((‖E‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hE.isHermitian.eq] at h1
    rw [hnorm]
  rw [hid, Complex.sub_re, Complex.ofReal_re, sub_nonneg] at hre
  exact hre

/-- For any POVM effect `E`, `(E.trace).re ≤ Fintype.card d` and hence `‖E‖ ^ 2 ≤ card d`. -/
theorem re_trace_le_card_of_isEffect [Fintype d] [DecidableEq d]
    {E : Matrix d d ℂ} (hE : E.IsEffect) :
    (E.trace).re ≤ Fintype.card d := by
  have htr : 0 ≤ ((1 - E).trace).re :=
    (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_nonneg hE.one_sub.posSemidef)).1
  rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re, sub_nonneg] at htr
  exact htr

/-- Uniform Frobenius norm bound `‖E‖ ≤ √(Fintype.card d)` for any POVM effect `E`. -/
theorem norm_le_sqrt_card_of_isEffect [Fintype d] [DecidableEq d]
    {E : Matrix d d ℂ} (hE : E.IsEffect) :
    ‖E‖ ≤ √(Fintype.card d : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact (norm_sq_le_re_trace_of_isEffect hE).trans (re_trace_le_card_of_isEffect hE)

/-- Uniform Frobenius bound `‖povmGramOp A X‖_F ≤ Fintype.card d * ‖X‖_F` for any POVM `A`. -/
theorem norm_povmGramOp_le [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} (hA : Matrix.IsPOVM A) (X : Matrix d d ℂ) :
    ‖povmGramOp A X‖ ≤ (Fintype.card d : ℝ) * ‖X‖ := by
  have hHerm : ∀ k, (A k).IsHermitian := fun k ↦ (hA.1 k).isHermitian
  rw [povmGramOp_apply hHerm]
  calc ‖∑ k : κ, (A k * X).trace • A k‖
      ≤ ∑ k : κ, ‖(A k * X).trace • A k‖ := norm_sum_le _ _
    _ = ∑ k : κ, ‖⟪A k, X⟫_ℂ‖ * ‖A k‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hHerm k).eq]
    _ ≤ ∑ k : κ, (‖A k‖ * ‖X‖) * ‖A k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (norm_inner_le_norm (A k) X) (norm_nonneg _)
    _ = (∑ k : κ, ‖A k‖ ^ 2) * ‖X‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (∑ k : κ, ((A k).trace).re) * ‖X‖ := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) (norm_nonneg _)
        exact norm_sq_le_re_trace_of_isEffect (hA.isEffect k)
    _ = (Fintype.card d : ℝ) * ‖X‖ := by
        have hsum : ∑ k : κ, ((A k).trace).re = (Fintype.card d : ℝ) := by
          rw [← Complex.re_sum, ← Matrix.trace_sum, hA.2, Matrix.trace_one, Complex.natCast_re]
        rw [hsum]

private lemma norm_povmAdjoint_empiricalFreq_frob_le [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} (hA : Matrix.IsPOVM A) (L : ℕ) (f : κ → ℕ)
    (hf : ∑ k : κ, f k = L) (hL : 0 < L) :
    ‖povmAdjoint A (realVecToC (empiricalFreq L f))‖ ≤ √(Fintype.card d : ℝ) := by
  have hHerm : ∀ k, (A k).IsHermitian := fun k ↦ (hA.1 k).isHermitian
  rw [povmAdjoint_realVecToC hHerm]
  calc ‖∑ k : κ, (empiricalFreq L f k : ℂ) • A k‖
      ≤ ∑ k : κ, ‖(empiricalFreq L f k : ℂ) • A k‖ := norm_sum_le _ _
    _ = ∑ k : κ, empiricalFreq L f k * ‖A k‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (empiricalFreq_nonneg L f k)]
    _ ≤ ∑ k : κ, empiricalFreq L f k * √(Fintype.card d : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (norm_le_sqrt_card_of_isEffect (hA.isEffect k)) (empiricalFreq_nonneg L f k)
    _ = (∑ k : κ, empiricalFreq L f k) * √(Fintype.card d : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = √(Fintype.card d : ℝ) := by rw [sum_empiricalFreq_eq_one hL hf, one_mul]

private lemma l2OpNorm_povmGramOp_le [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} (hA : Matrix.IsPOVM A) (X : Matrix d d ℂ) :
    @Norm.norm (Matrix d d ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm (povmGramOp A X) ≤
      (Fintype.card d : ℝ) * ‖X‖ :=
  (Matrix.l2_opNorm_le_frobeniusNorm (povmGramOp A X)).trans (norm_povmGramOp_le hA X)

private lemma l2OpNorm_povmAdjoint_empiricalFreq_le [Fintype d] [DecidableEq d] [Fintype κ]
    {A : κ → Matrix d d ℂ} (hA : Matrix.IsPOVM A) (L : ℕ) (f : κ → ℕ)
    (hf : ∑ k : κ, f k = L) (hL : 0 < L) :
    @Norm.norm (Matrix d d ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm
        (povmAdjoint A (realVecToC (empiricalFreq L f))) ≤
      √(Fintype.card d : ℝ) :=
  (Matrix.l2_opNorm_le_frobeniusNorm _).trans
    (norm_povmAdjoint_empiricalFreq_frob_le hA L f hf hL)

end SinglePOVMGramAndChannel

section ShadowChannelAndLaw

open scoped Matrix.Norms.L2Operator

variable {d κ ι Ω : Type*}

private def matrixApplyCLM [Fintype d] [DecidableEq d] (i j : d) :
    Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

private def conjTransposeCLM [Fintype d] [DecidableEq d] :
    Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun _ _ ↦ by simp }
    1 fun X ↦ by
      change ‖Xᴴ‖ ≤ 1 * ‖X‖
      rw [one_mul, Matrix.l2_opNorm_conjTranspose]

private def traceMatrixCLM [Fintype d] [DecidableEq d] :
    Matrix d d ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous (Matrix.traceLinearMap d ℂ ℂ) (Fintype.card d)
    Matrix.norm_trace_le_card_mul_l2_opNorm

private def mulLeftCLM [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X
      map_add' := fun _ _ ↦ mul_add A _ _
      map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, RingHom.id_apply] }
    ‖A‖ fun X ↦ Matrix.l2_opNorm_mul A X

private lemma trace_mul_left_integral [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    {μ : Measure Ω} {f : Ω → Matrix d d ℂ} (hf : Integrable f μ) (A : Matrix d d ℂ) :
    (A * ∫ x, f x ∂μ).trace = ∫ x, (A * f x).trace ∂μ :=
  ((traceMatrixCLM.comp (mulLeftCLM A)).integral_comp_comm hf).symm

private lemma measurable_povmGramOp_eval [MeasurableSpace Ω] [Fintype d] [Fintype κ]
    {A : Ω → κ → Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ k, (A θ k).IsHermitian)
    (X : Matrix d d ℂ) :
    Measurable (fun θ ↦ povmGramOp (A θ) X) := by
  have hterm : ∀ k : κ, Measurable (fun θ ↦ (A θ k * X).trace • A θ k) := fun k ↦ by
    have hk : Measurable (fun θ ↦ A θ k) := (measurable_pi_apply k).comp hAm
    have htr : Measurable (fun θ ↦ (A θ k * X).trace) := by
      have hm : Measurable (fun M : Matrix d d ℂ ↦ (M * X).trace) :=
        (Continuous.matrix_trace (continuous_id.mul continuous_const)).measurable
      exact hm.comp hk
    exact htr.smul hk
  have hfun : (fun θ ↦ povmGramOp (A θ) X) = fun θ ↦ ∑ k : κ, (A θ k * X).trace • A θ k := by
    funext θ
    exact povmGramOp_apply (hA θ) X
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ hterm k

/-- Integrability of `θ ↦ povmGramOp (A θ) X` against any finite measure `P` for measurable
POVM families. -/
theorem integrable_povmGramOp [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (X : Matrix d d ℂ) :
    Integrable (fun θ ↦ povmGramOp (A θ) X) P := by
  let B : ℝ := (Fintype.card d : ℝ) *
    @Norm.norm (Matrix d d ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm X
  refine Integrable.of_bound
    (measurable_povmGramOp_eval hAm (fun θ k ↦ ((hA θ).1 k).isHermitian) X).aestronglyMeasurable
    B (Filter.Eventually.of_forall fun θ ↦ ?_)
  exact l2OpNorm_povmGramOp_le (hA θ) X

/-- Expected quantum shadow channel `M(ρ) = E[A† A(ρ)] = ∫ θ, ∑ k, trace (A θ k * ρ) • A θ k ∂P`
(`Eq. 13`, `\label{eq:Exp-AtA}`). -/
def shadowChannel [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := ∫ θ, povmGramOp (A θ) X ∂P
  map_add' X Y := by
    have hintX := integrable_povmGramOp (P := P) hAm hA X
    have hintY := integrable_povmGramOp (P := P) hAm hA Y
    simp only [map_add]
    exact integral_add hintX hintY
  map_smul' c X := by
    simp only [map_smul, RingHom.id_apply]
    exact integral_smul c (fun θ ↦ povmGramOp (A θ) X)

/-- Pointwise evaluation of `shadowChannel`. -/
@[simp]
theorem shadowChannel_apply [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (X : Matrix d d ℂ) :
    shadowChannel P hAm hA X = ∫ θ, povmGramOp (A θ) X ∂P := by rfl

/-- `Eq. 13` (`\label{eq:Exp-AtA}`): for any `M` identically distributed POVMs on `Measure.pi`,
the expectation of `(1 / M) A† A(ρ)` equals `shadowChannel P hAm hA ρ`. -/
theorem shadowChannel_eq_integral_ensembleGramOp [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype ι] [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → κ → Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (X : Matrix d d ℂ) :
    ∫ ω : ι → Ω,
        (Fintype.card ι : ℂ)⁻¹ • ensembleGramOp (fun m ↦ A (ω m)) X ∂(Measure.pi fun _ ↦ P) =
      shadowChannel P hAm hA X := by
  have hHerm : ∀ θ k, (A θ k).IsHermitian := fun θ k ↦ ((hA θ).1 k).isHermitian
  have hmeasX := (measurable_povmGramOp_eval hAm hHerm X).aestronglyMeasurable (μ := P)
  have hsingle : ∀ m : ι,
      ∫ ω : ι → Ω, povmGramOp (A (ω m)) X ∂(Measure.pi fun _ ↦ P) =
        shadowChannel P hAm hA X := fun m ↦ by
    rw [integral_comp_eval (μ := fun _ : ι ↦ P) (i := m) hmeasX, shadowChannel_apply]
  have hint : ∀ m : ι,
      Integrable (fun ω : ι → Ω ↦ povmGramOp (A (ω m)) X) (Measure.pi fun _ ↦ P) := fun m ↦
    (measurePreserving_eval (fun _ : ι ↦ P) m).integrable_comp_of_integrable
      (integrable_povmGramOp (P := P) hAm hA X)
  have hsum : (fun ω : ι → Ω ↦
        (Fintype.card ι : ℂ)⁻¹ • ensembleGramOp (fun m ↦ A (ω m)) X) =
      fun ω ↦ (Fintype.card ι : ℂ)⁻¹ • ∑ m : ι, povmGramOp (A (ω m)) X := by
    funext ω
    congr 1
    rw [ensembleGramOp_apply (fun m k ↦ hHerm (ω m) k)]
    exact Finset.sum_congr rfl fun m _ ↦ (povmGramOp_apply (hHerm (ω m)) X).symm
  rw [hsum, integral_smul, integral_finsetSum _ fun m _ ↦ hint m]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_smul_smul₀ hcard]

/-- `shadowChannel` commutes with conjugate transposition. -/
theorem shadowChannel_conjTranspose [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (X : Matrix d d ℂ) :
    (shadowChannel P hAm hA X)ᴴ = shadowChannel P hAm hA Xᴴ := by
  have hint := integrable_povmGramOp (P := P) hAm hA X
  have hcomm := (conjTransposeCLM.integral_comp_comm hint).symm
  have heqL : conjTransposeCLM (∫ θ, povmGramOp (A θ) X ∂P) =
      (∫ θ, povmGramOp (A θ) X ∂P)ᴴ := rfl
  have heqR : (fun θ ↦ conjTransposeCLM (povmGramOp (A θ) X)) =
      fun θ ↦ (povmGramOp (A θ) X)ᴴ := rfl
  rw [heqL, heqR] at hcomm
  rw [shadowChannel_apply, hcomm, shadowChannel_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  exact povmGramOp_conjTranspose (fun k ↦ ((hA θ).1 k).isHermitian) X

/-- `shadowChannel` preserves Hermiticity. -/
theorem isHermitian_shadowChannel [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (shadowChannel P hAm hA X).IsHermitian := by
  rw [Matrix.IsHermitian, shadowChannel_conjTranspose, hX.eq]

/-- `shadowChannel` is self-adjoint for the trace pairing `(Xᴴ * shadowChannel Y).trace`. -/
theorem trace_conjTranspose_mul_shadowChannel_comm [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (X Y : Matrix d d ℂ) :
    (Xᴴ * shadowChannel P hAm hA Y).trace = ((shadowChannel P hAm hA X)ᴴ * Y).trace := by
  have hintX := integrable_povmGramOp (P := P) hAm hA X
  have hintY := integrable_povmGramOp (P := P) hAm hA Y
  have h1 : (Xᴴ * shadowChannel P hAm hA Y).trace =
      ∫ θ, (Xᴴ * povmGramOp (A θ) Y).trace ∂P := by
    rw [shadowChannel_apply, trace_mul_left_integral hintY Xᴴ]
  have h2 : ((shadowChannel P hAm hA X)ᴴ * Y).trace =
      ∫ θ, ((povmGramOp (A θ) X)ᴴ * Y).trace ∂P := by
    have hintXh : Integrable (fun θ ↦ (povmGramOp (A θ) X)ᴴ) P :=
      (conjTransposeCLM.integrable_comp hintX).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [shadowChannel_conjTranspose, shadowChannel_apply]
    have hpt : (fun θ ↦ povmGramOp (A θ) Xᴴ) = fun θ ↦ (povmGramOp (A θ) X)ᴴ :=
      funext fun θ ↦ (povmGramOp_conjTranspose (fun k ↦ ((hA θ).1 k).isHermitian) X).symm
    rw [hpt, Matrix.trace_mul_comm, trace_mul_left_integral hintXh Y]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Matrix.trace_mul_comm _ _)
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  open scoped Matrix.Norms.Frobenius in
  simpa only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul] using
    inner_povmGramOp_comm (A θ) X Y

open scoped Matrix.Norms.Frobenius in
/-- `shadowChannel` is self-adjoint for the Frobenius inner product. -/
theorem inner_shadowChannel_comm [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (X Y : Matrix d d ℂ) :
    ⟪X, shadowChannel P hAm hA Y⟫_ℂ = ⟪shadowChannel P hAm hA X, Y⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  exact trace_conjTranspose_mul_shadowChannel_comm P hAm hA X Y

/-- Invertible quantum shadow channel packaged as `Matrix d d ℂ ≃ₗ[ℂ] Matrix d d ℂ`, whose `.symm`
provides `M⁻¹`. -/
def shadowChannelEquiv [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hM : IsUnit (shadowChannel P hAm hA)) :
    Matrix d d ℂ ≃ₗ[ℂ] Matrix d d ℂ :=
  LinearEquiv.ofBijective (shadowChannel P hAm hA) ((Module.End.isUnit_iff _).mp hM)

/-- Application of `shadowChannelEquiv` coincides with `shadowChannel`. -/
@[simp]
theorem shadowChannelEquiv_apply [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hM : IsUnit (shadowChannel P hAm hA)) (X : Matrix d d ℂ) :
    shadowChannelEquiv P hAm hA hM X = shadowChannel P hAm hA X := by rfl

/-- The inverse shadow channel `M⁻¹` commutes with conjugate transposition. -/
theorem shadowChannelEquiv_symm_conjTranspose [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hM : IsUnit (shadowChannel P hAm hA)) (X : Matrix d d ℂ) :
    ((shadowChannelEquiv P hAm hA hM).symm X)ᴴ =
      (shadowChannelEquiv P hAm hA hM).symm Xᴴ := by
  let E := shadowChannelEquiv P hAm hA hM
  apply E.injective
  have hE : ∀ Z, E Z = shadowChannel P hAm hA Z := shadowChannelEquiv_apply P hAm hA hM
  rw [hE, ← shadowChannel_conjTranspose P hAm hA, ← hE, E.apply_symm_apply, E.apply_symm_apply]

/-- The inverse shadow channel `M⁻¹` preserves Hermiticity. -/
theorem isHermitian_shadowChannelEquiv_symm [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hM : IsUnit (shadowChannel P hAm hA)) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    ((shadowChannelEquiv P hAm hA hM).symm X).IsHermitian := by
  rw [Matrix.IsHermitian, shadowChannelEquiv_symm_conjTranspose, hX.eq]

open scoped Matrix.Norms.Frobenius in
/-- When `shadowChannel` is invertible, its inverse `(shadowChannelEquiv ...).symm` is also
self-adjoint for the Frobenius inner product. -/
theorem inner_shadowChannelEquiv_symm_comm [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hM : IsUnit (shadowChannel P hAm hA)) (X Y : Matrix d d ℂ) :
    ⟪X, (shadowChannelEquiv P hAm hA hM).symm Y⟫_ℂ =
      ⟪(shadowChannelEquiv P hAm hA hM).symm X, Y⟫_ℂ := by
  let E := shadowChannelEquiv P hAm hA hM
  calc ⟪X, E.symm Y⟫_ℂ
      = ⟪shadowChannel P hAm hA (E.symm X), E.symm Y⟫_ℂ := by
          rw [← shadowChannelEquiv_apply P hAm hA hM, E.apply_symm_apply]
    _ = ⟪E.symm X, shadowChannel P hAm hA (E.symm Y)⟫_ℂ :=
          (inner_shadowChannel_comm P hAm hA (E.symm X) (E.symm Y)).symm
    _ = ⟪E.symm X, Y⟫_ℂ := by
          rw [← shadowChannelEquiv_apply P hAm hA hM, E.apply_symm_apply]

/-- Single-round classical shadow `S (A_m†(p_m))` (`Eq. 14`, `\label{eq:shadow-v3}`). -/
def csShadow [Fintype d] [Fintype κ] (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (A_m : κ → Matrix d d ℂ) (p_m : κ → ℝ) : Matrix d d ℂ :=
  S (povmAdjoint A_m (realVecToC p_m))

/-- Definitional unfolding of `csShadow`. -/
theorem csShadow_def [Fintype d] [Fintype κ] (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (A_m : κ → Matrix d d ℂ) (p_m : κ → ℝ) :
    csShadow S A_m p_m = S (povmAdjoint A_m (realVecToC p_m)) := by rfl

/-- Classical shadows (CS) state estimator `(1 / M) ∑_m S (A_m†(p_m))` (`Eq. 14`,
`\label{eq:shadow-v3}`). -/
def csEstimator [Fintype d] [Fintype ι] [Fintype κ] (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (A : ι → κ → Matrix d d ℂ) (p : ι → κ → ℝ) : Matrix d d ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ m : ι, csShadow S (A m) (p m)

/-- Definitional unfolding of `csEstimator`. -/
theorem csEstimator_def [Fintype d] [Fintype ι] [Fintype κ]
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (A : ι → κ → Matrix d d ℂ) (p : ι → κ → ℝ) :
    csEstimator S A p = (Fintype.card ι : ℂ)⁻¹ • ∑ m : ι, csShadow S (A m) (p m) := by rfl

/-- When `S` preserves Hermiticity and every `A_m k` is Hermitian, `csShadow` is Hermitian. -/
theorem isHermitian_csShadow [Fintype d] [Fintype κ]
    {S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hSHerm : ∀ X : Matrix d d ℂ, X.IsHermitian → (S X).IsHermitian)
    {A_m : κ → Matrix d d ℂ} (hA : ∀ k, (A_m k).IsHermitian) (p_m : κ → ℝ) :
    (csShadow S A_m p_m).IsHermitian := by
  rw [csShadow_def]
  refine hSHerm _ ?_
  rw [povmAdjoint_realVecToC hA]
  refine Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.isHermitian_zero fun k _ ↦ ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    (hA k).eq]

/-- When `S` preserves Hermiticity and every `A m k` is Hermitian, `csEstimator` is Hermitian. -/
theorem isHermitian_csEstimator [Fintype d] [Fintype ι] [Fintype κ]
    {S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ}
    (hSHerm : ∀ X : Matrix d d ℂ, X.IsHermitian → (S X).IsHermitian)
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (p : ι → κ → ℝ) :
    (csEstimator S A p).IsHermitian := by
  rw [csEstimator_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def,
    Complex.conj_inv, Complex.conj_natCast, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (isHermitian_csShadow hSHerm (hA m) (p m)).eq

private lemma measurable_bornStdSimplex [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix) :
    Measurable (fun θ ↦ bornStdSimplex (hA θ) hρ) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have hreal : Measurable (fun θ ↦ ((bornStdSimplex (hA θ) hρ).weights k : ℝ)) := by
    simp_rw [bornStdSimplex_weights, bornProb_def]
    have hk : Measurable (fun θ ↦ A θ k) := (measurable_pi_apply k).comp hAm
    have hm : Measurable (fun M : Matrix d d ℂ ↦ ((M * ρ).trace).re) :=
      (Complex.continuous_re.comp
        (Continuous.matrix_trace (continuous_id.mul continuous_const))).measurable
    exact hm.comp hk
  exact hreal.subtype_mk

/-- Markov kernel mapping a POVM parameter `θ : Ω` to the `L`-shot Born-rule multinomial
distribution on outcome count vectors `κ → ℕ`. -/
def shotKernel [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) : Kernel Ω (κ → ℕ) where
  toFun θ := multinomialMeasure L (bornStdSimplex (hA θ) hρ)
  measurable' :=
    (measurable_multinomialMeasure (ι := κ)).comp
      (measurable_const.prodMk (measurable_bornStdSimplex hAm hA hρ))

/-- Definitional evaluation of `shotKernel`. -/
@[simp]
theorem shotKernel_apply [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) (θ : Ω) :
    shotKernel hAm hA hρ L θ = multinomialMeasure L (bornStdSimplex (hA θ) hρ) := by rfl

/-- `shotKernel` is a Markov kernel (`IsMarkovKernel`). -/
instance instIsMarkovKernel_shotKernel [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) : IsMarkovKernel (shotKernel hAm hA hρ L) :=
  ⟨fun θ ↦ isProbabilityMeasure_multinomialMeasure L (bornStdSimplex (hA θ) hρ)⟩

/-- Joint two-stage single-round probability measure `P ⊗ₘ shotKernel` on `(θ, f)`. -/
def singleRoundMeasure [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) : Measure (Ω × (κ → ℕ)) :=
  P ⊗ₘ shotKernel hAm hA hρ L

/-- Definitional unfolding of `singleRoundMeasure`. -/
theorem singleRoundMeasure_def [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) :
    singleRoundMeasure P hAm hA hρ L = P ⊗ₘ shotKernel hAm hA hρ L := by rfl

/-- `singleRoundMeasure` is a finite measure whenever `P` is a finite measure. -/
instance instIsFiniteMeasure_singleRoundMeasure [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    {ρ : Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hρ : ρ.IsDensityMatrix) (L : ℕ) :
    IsFiniteMeasure (singleRoundMeasure P hAm hA hρ L) := by
  rw [singleRoundMeasure_def]
  infer_instance

/-- `singleRoundMeasure` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasure_singleRoundMeasure [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) :
    IsProbabilityMeasure (singleRoundMeasure P hAm hA hρ L) := by
  rw [singleRoundMeasure_def]
  infer_instance

/-- Joint `M`-round independent measurement measure `Measure.pi (fun _ ↦ singleRoundMeasure ...)`
indexed by `ι`. -/
def ensembleMeasure [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ] [Fintype ι]
    (P : Measure Ω) {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) : Measure (ι → Ω × (κ → ℕ)) :=
  Measure.pi fun _ : ι ↦ singleRoundMeasure P hAm hA hρ L

/-- Definitional unfolding of `ensembleMeasure`. -/
theorem ensembleMeasure_def [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    [Fintype ι] (P : Measure Ω) {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) :
    ensembleMeasure (ι := ι) P hAm hA hρ L =
      Measure.pi fun _ : ι ↦ singleRoundMeasure P hAm hA hρ L := by rfl

/-- `ensembleMeasure` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasure_ensembleMeasure [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (L : ℕ) :
    IsProbabilityMeasure (ensembleMeasure (ι := ι) P hAm hA hρ L) := by
  rw [ensembleMeasure_def]
  infer_instance

/-- Under `shotKernel hAm hA hρ L θ` with `0 < L`, the conditional expectation of
`empiricalFreq L f k` equals `bornProb (A θ) ρ k`. -/
theorem integral_empiricalFreq_shotKernel [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) (θ : Ω) (k : κ) :
    ∫ f : κ → ℕ, empiricalFreq L f k ∂(shotKernel hAm hA hρ L θ) = bornProb (A θ) ρ k := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  simp only [shotKernel_apply, empiricalFreq_def, div_eq_inv_mul, integral_const_mul,
    integral_cast_apply_multinomialMeasure]
  rw [← mul_assoc, inv_mul_cancel₀ hL0, one_mul, bornStdSimplex_weights]

/-- Conditional expectation of `A_θ†(p̂)` given `θ` equals `povmGramOp (A θ) ρ` when `0 < L`. -/
theorem integral_povmAdjoint_empiricalFreq_shotKernel [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) (θ : Ω) :
    ∫ f : κ → ℕ, povmAdjoint (A θ) (realVecToC (empiricalFreq L f))
        ∂(shotKernel hAm hA hρ L θ) =
      povmGramOp (A θ) ρ := by
  have hHerm : ∀ k, (A θ k).IsHermitian := fun k ↦ ((hA θ).1 k).isHermitian
  have hfun : (fun f : κ → ℕ ↦ povmAdjoint (A θ) (realVecToC (empiricalFreq L f))) =
      fun f ↦ ∑ k : κ, (empiricalFreq L f k : ℂ) • A θ k := by
    funext f
    exact povmAdjoint_realVecToC hHerm (empiricalFreq L f)
  rw [hfun, shotKernel_apply, integral_finsetSum _ fun k _ ↦
    integrable_multinomialMeasure _ L (bornStdSimplex (hA θ) hρ)]
  have hterm : ∀ k : κ,
      ∫ f : κ → ℕ, (empiricalFreq L f k : ℂ) • A θ k
          ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ) =
        (A θ k * ρ).trace • A θ k := fun k ↦ by
    have hadj : (fun f : κ → ℕ ↦ (empiricalFreq L f k : ℂ) • A θ k) =
        fun f ↦ (empiricalFreq L f k) • A θ k := by
      funext f
      exact (Complex.coe_smul (empiricalFreq L f k) (A θ k)).symm
    have hsm :
        ∫ f : κ → ℕ, (empiricalFreq L f k) • A θ k
            ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ) =
          (∫ f : κ → ℕ, empiricalFreq L f k
            ∂multinomialMeasure L (bornStdSimplex (hA θ) hρ)) • A θ k :=
      integral_smul_const _ (A θ k)
    rw [hadj, hsm, ← shotKernel_apply hAm hA hρ L θ,
      integral_empiricalFreq_shotKernel hAm hA hρ hL θ k,
      ← Complex.coe_smul, bornProb_ofReal (hHerm k) hρ.isHermitian]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, povmGramOp_apply hHerm ρ]

private lemma measurable_empiricalFreq (L : ℕ) (k : κ) :
    Measurable (fun f : κ → ℕ ↦ empiricalFreq L f k) := by
  simp_rw [empiricalFreq_def]
  exact (measurable_from_nat.comp (measurable_pi_apply k)).div_const _

private lemma ae_norm_povmAdjoint_empiricalFreq_le [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    {ρ : Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hρ : ρ.IsDensityMatrix) {L : ℕ} (hL : 0 < L) :
    ∀ᵐ x ∂(singleRoundMeasure P hAm hA hρ L),
      ‖povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))‖ ≤ √(Fintype.card d : ℝ) := by
  have hs : MeasurableSet {f : κ → ℕ | ∑ k : κ, f k = L} :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) measurable_const
  have hae : ∀ᵐ x ∂(singleRoundMeasure P hAm hA hρ L), x.2 ∈ {f : κ → ℕ | ∑ k : κ, f k = L} := by
    rw [singleRoundMeasure_def]
    refine (Measure.ae_compProd_iff (hs.preimage measurable_snd)).mpr ?_
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    let _ : IsProbabilityMeasure (multinomialMeasure L (bornStdSimplex (hA θ) hρ)) :=
      isProbabilityMeasure_multinomialMeasure L (bornStdSimplex (hA θ) hρ)
    rw [ae_iff, shotKernel_apply]
    have hcomp : {f : κ → ℕ | ¬ f ∈ {f' : κ → ℕ | ∑ k : κ, f' k = L}} =
        {f : κ → ℕ | ∑ k : κ, f k = L}ᶜ := rfl
    rw [hcomp, measure_compl hs (measure_ne_top _ _), multinomialMeasure_sum_eq, measure_univ,
      tsub_self]
  filter_upwards [hae] with x hx
  exact l2OpNorm_povmAdjoint_empiricalFreq_le (hA x.1) L x.2 hx hL

private lemma measurable_povmAdjoint_empiricalFreq [MeasurableSpace Ω] [Fintype d] [Fintype κ]
    {A : Ω → κ → Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ k, (A θ k).IsHermitian)
    (L : ℕ) :
    Measurable (fun x : Ω × (κ → ℕ) ↦ povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))) := by
  have hfun : (fun x : Ω × (κ → ℕ) ↦ povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))) =
      fun x ↦ ∑ k : κ, (empiricalFreq L x.2 k : ℂ) • A x.1 k := by
    funext x
    exact povmAdjoint_realVecToC (hA x.1) (empiricalFreq L x.2)
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hkA : Measurable (fun x : Ω × (κ → ℕ) ↦ A x.1 k) :=
    ((measurable_pi_apply k).comp hAm).comp measurable_fst
  have hkf : Measurable (fun x : Ω × (κ → ℕ) ↦ (empiricalFreq L x.2 k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_empiricalFreq L k).comp measurable_snd)
  exact hkf.smul hkA

/-- Integrability of `A_θ†(p̂)` under the two-stage single-round measure `singleRoundMeasure`. -/
theorem integrable_povmAdjoint_empiricalFreq_singleRound [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) :
    Integrable (fun x : Ω × (κ → ℕ) ↦ povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2)))
      (singleRoundMeasure P hAm hA hρ L) := by
  have hmeas := (measurable_povmAdjoint_empiricalFreq hAm
    (fun θ k ↦ ((hA θ).1 k).isHermitian) L).aestronglyMeasurable
    (μ := singleRoundMeasure P hAm hA hρ L)
  exact Integrable.of_bound hmeas √(Fintype.card d : ℝ)
    (ae_norm_povmAdjoint_empiricalFreq_le P hAm hA hρ hL)

/-- Iterated expectation `E[A_θ†(p̂)] = M(ρ)` under `singleRoundMeasure`. -/
theorem integral_povmAdjoint_empiricalFreq_singleRound [MeasurableSpace Ω] [Fintype d]
    [DecidableEq d] [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) :
    ∫ x : Ω × (κ → ℕ), povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))
        ∂(singleRoundMeasure P hAm hA hρ L) =
      shadowChannel P hAm hA ρ := by
  have hint := integrable_povmAdjoint_empiricalFreq_singleRound P hAm hA hρ hL
  rw [singleRoundMeasure_def] at hint ⊢
  rw [Measure.integral_compProd hint, shadowChannel_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  exact integral_povmAdjoint_empiricalFreq_shotKernel hAm hA hρ hL θ

private def linearEndToCLM [Fintype d] (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  { S with cont := S.continuous_of_finiteDimensional }

/-- Expected mismatched CS shadow
`E_{P_true, shotKernel}[M_assumed⁻¹(A_θ†(p̂))] = M_assumed⁻¹(M_{P_true}(ρ))` (Section 4.3). -/
theorem integral_csShadow_mismatch [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P_assumed P_true : Measure Ω) [IsFiniteMeasure P_assumed] [IsFiniteMeasure P_true]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P_assumed hAm hA)) {L : ℕ} (hL : 0 < L) :
    ∫ x : Ω × (κ → ℕ),
        csShadow (shadowChannelEquiv P_assumed hAm hA hM).symm.toLinearMap (A x.1)
          (empiricalFreq L x.2) ∂(singleRoundMeasure P_true hAm hA hρ L) =
      (shadowChannelEquiv P_assumed hAm hA hM).symm (shadowChannel P_true hAm hA ρ) := by
  let S := linearEndToCLM (shadowChannelEquiv P_assumed hAm hA hM).symm.toLinearMap
  have hint := integrable_povmAdjoint_empiricalFreq_singleRound P_true hAm hA hρ hL
  have hcomm := S.integral_comp_comm hint
  change ∫ x, S (povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2)))
      ∂(singleRoundMeasure P_true hAm hA hρ L) = _
  rw [hcomm, integral_povmAdjoint_empiricalFreq_singleRound P_true hAm hA hρ hL]
  rfl

/-- **Eq. (15), Single-Round Unbiasedness**: when the sampling distribution matches `P` and
`shadowChannel P hAm hA` is invertible, each CS shadow is unbiased: `E[wh ρ_m] = ρ`. -/
theorem integral_csShadow_singleRound [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) {L : ℕ} (hL : 0 < L) :
    ∫ x : Ω × (κ → ℕ),
        csShadow (shadowChannelEquiv P hAm hA hM).symm.toLinearMap (A x.1)
          (empiricalFreq L x.2) ∂(singleRoundMeasure P hAm hA hρ L) = ρ := by
  rw [integral_csShadow_mismatch P P hAm hA hρ hM hL, ← shadowChannelEquiv_apply P hAm hA hM,
    (shadowChannelEquiv P hAm hA hM).symm_apply_apply]

/-- Square-integrability (`MemLp 2`) of `csShadow` under `singleRoundMeasure`. -/
theorem memLp_csShadow_singleRound [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    {ρ : Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hρ : ρ.IsDensityMatrix) (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    {L : ℕ} (hL : 0 < L) :
    MemLp (fun x : Ω × (κ → ℕ) ↦ csShadow S (A x.1) (empiricalFreq L x.2)) 2
      (singleRoundMeasure P hAm hA hρ L) := by
  let S_clm := linearEndToCLM S
  have hmeas := (S_clm.continuous.measurable.comp
    (measurable_povmAdjoint_empiricalFreq hAm
      (fun θ k ↦ ((hA θ).1 k).isHermitian) L)).aestronglyMeasurable
    (μ := singleRoundMeasure P hAm hA hρ L)
  have hae : ∀ᵐ x ∂(singleRoundMeasure P hAm hA hρ L),
      ‖csShadow S (A x.1) (empiricalFreq L x.2)‖ ≤ ‖S_clm‖ * √(Fintype.card d : ℝ) := by
    filter_upwards [ae_norm_povmAdjoint_empiricalFreq_le P hAm hA hρ hL] with x hx
    calc ‖S_clm (povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2)))‖
        ≤ ‖S_clm‖ * ‖povmAdjoint (A x.1) (realVecToC (empiricalFreq L x.2))‖ :=
          S_clm.le_opNorm _
      _ ≤ ‖S_clm‖ * √(Fintype.card d : ℝ) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg S_clm)
  exact MemLp.of_bound hmeas _ hae

/-- Integrability of `csShadow` under `singleRoundMeasure`. -/
theorem integrable_csShadow_singleRound [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → κ → Matrix d d ℂ}
    {ρ : Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (hρ : ρ.IsDensityMatrix) (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    {L : ℕ} (hL : 0 < L) :
    Integrable (fun x : Ω × (κ → ℕ) ↦ csShadow S (A x.1) (empiricalFreq L x.2))
      (singleRoundMeasure P hAm hA hρ L) :=
  (memLp_csShadow_singleRound P hAm hA hρ S hL).integrable one_le_two

/-- Mutual independence of the `M` round shadows under `ensembleMeasure` (`Measure.pi`). -/
theorem iIndepFun_csShadow_ensemble [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (L : ℕ) :
    iIndepFun (fun m (ω : ι → Ω × (κ → ℕ)) ↦
        csShadow S (A (ω m).1) (empiricalFreq L (ω m).2))
      (ensembleMeasure P hAm hA hρ L) := by
  have hm : Measurable (fun x : Ω × (κ → ℕ) ↦ csShadow S (A x.1) (empiricalFreq L x.2)) :=
    (linearEndToCLM S).continuous.measurable.comp
      (measurable_povmAdjoint_empiricalFreq hAm (fun θ k ↦ ((hA θ).1 k).isHermitian) L)
  have hpi := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : ι ↦ singleRoundMeasure P hAm hA hρ L)
    (X := fun _ x ↦ csShadow S (A x.1) (empiricalFreq L x.2))
    (fun _ ↦ hm.aemeasurable)
  rwa [← ensembleMeasure_def] at hpi

/-- **Eq. (15), Ensemble Unbiasedness**: when `M ≥ 1` (`[Nonempty ι]`) and `L ≥ 1`, the CS
estimator `(1 / M) ∑_m M⁻¹(A_m†(p̂_m))` is an unbiased estimator of `ρ` under `ensembleMeasure`. -/
theorem integral_csEstimator_ensemble [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype ι] [Nonempty ι] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) {L : ℕ} (hL : 0 < L) :
    ∫ ω : ι → Ω × (κ → ℕ),
        csEstimator (shadowChannelEquiv P hAm hA hM).symm.toLinearMap
          (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)
        ∂(ensembleMeasure P hAm hA hρ L) = ρ := by
  let S := (shadowChannelEquiv P hAm hA hM).symm.toLinearMap
  have hm : Measurable (fun x : Ω × (κ → ℕ) ↦ csShadow S (A x.1) (empiricalFreq L x.2)) :=
    (linearEndToCLM S).continuous.measurable.comp
      (measurable_povmAdjoint_empiricalFreq hAm (fun θ k ↦ ((hA θ).1 k).isHermitian) L)
  have hsingle : ∀ m : ι,
      ∫ ω : ι → Ω × (κ → ℕ),
          csShadow S (A (ω m).1) (empiricalFreq L (ω m).2)
          ∂(ensembleMeasure P hAm hA hρ L) = ρ := fun m ↦ by
    rw [ensembleMeasure_def,
      integral_comp_eval (μ := fun _ : ι ↦ singleRoundMeasure P hAm hA hρ L) (i := m)
        (hm.aestronglyMeasurable (μ := singleRoundMeasure P hAm hA hρ L))]
    exact integral_csShadow_singleRound P hAm hA hρ hM hL
  have hint : ∀ m : ι,
      Integrable (fun ω : ι → Ω × (κ → ℕ) ↦
          csShadow S (A (ω m).1) (empiricalFreq L (ω m).2))
        (ensembleMeasure P hAm hA hρ L) := fun m ↦ by
    rw [ensembleMeasure_def]
    exact (measurePreserving_eval (fun _ : ι ↦ singleRoundMeasure P hAm hA hρ L) m)
      |>.integrable_comp_of_integrable (integrable_csShadow_singleRound P hAm hA hρ S hL)
  simp only [csEstimator_def]
  rw [integral_smul, integral_finsetSum _ fun m _ ↦ hint m]
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_smul_smul₀ hcard]

/-- Convex mixture `(1 - η) P + η Q` of two measures on `Ω` (Section 4.3). -/
def mixtureMeasure [MeasurableSpace Ω] (η : ℝ) (P Q : Measure Ω) : Measure Ω :=
  ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • Q

/-- Definitional unfolding of `mixtureMeasure`. -/
theorem mixtureMeasure_def [MeasurableSpace Ω] (η : ℝ) (P Q : Measure Ω) :
    mixtureMeasure η P Q = ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • Q := by rfl

/-- `mixtureMeasure η P Q` is a finite measure whenever `P` and `Q` are finite measures. -/
instance instIsFiniteMeasure_mixtureMeasure [MeasurableSpace Ω] (η : ℝ) (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : IsFiniteMeasure (mixtureMeasure η P Q) := by
  refine ⟨?_⟩
  rw [mixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q _)⟩

/-- When `0 ≤ η ≤ 1` and `P, Q` are probability measures, `mixtureMeasure η P Q` is a
probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure [MeasurableSpace Ω] {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mixtureMeasure η P Q) := by
  rw [isProbabilityMeasure_iff, mixtureMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hη1) hη0]
  simp

/-- Linearity of `shadowChannel` under `mixtureMeasure`:
`M_{(1 - η) P + η Q}(X) = (1 - η) • M_P(X) + η • M_Q(X)` for `0 ≤ η ≤ 1`. -/
theorem shadowChannel_mixtureMeasure [MeasurableSpace Ω] [Fintype d] [DecidableEq d] [Fintype κ]
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {A : Ω → κ → Matrix d d ℂ} (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ))
    (X : Matrix d d ℂ) :
    shadowChannel (mixtureMeasure η P Q) hAm hA X =
      ((1 - η : ℝ) : ℂ) • shadowChannel P hAm hA X + (η : ℂ) • shadowChannel Q hAm hA X := by
  have hintP := integrable_povmGramOp (P := P) hAm hA X
  have hintQ := integrable_povmGramOp (P := Q) hAm hA X
  have h1 : Integrable (fun θ ↦ povmGramOp (A θ) X) (ENNReal.ofReal (1 - η) • P) :=
    hintP.smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun θ ↦ povmGramOp (A θ) X) (ENNReal.ofReal η • Q) :=
    hintQ.smul_measure ENNReal.ofReal_ne_top
  rw [shadowChannel_apply, mixtureMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hη1),
    ENNReal.toReal_ofReal hη0, Complex.coe_smul, Complex.coe_smul]
  rfl

/-- **Section 4.3 Distribution Mismatch Bias**: when shadows are inverted via an assumed channel
`M_P` (`P_assumed`) while measurements are sampled from `(1 - η) P + η Q`, the CS estimator
expectation shifts to `(1 - η) ρ + η M_P⁻¹(M_Q ρ)` with bias `η (M_P⁻¹(M_Q ρ) - ρ)`. -/
theorem integral_csEstimator_mixture_bias [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    [Fintype κ] [Fintype ι] [Nonempty ι] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Ω → κ → Matrix d d ℂ} {ρ : Matrix d d ℂ}
    (hAm : Measurable A) (hA : ∀ θ, Matrix.IsPOVM (A θ)) (hρ : ρ.IsDensityMatrix)
    (hM : IsUnit (shadowChannel P hAm hA)) {L : ℕ} (hL : 0 < L) :
    let M_inv := (shadowChannelEquiv P hAm hA hM).symm
    (∫ ω : ι → Ω × (κ → ℕ),
        csEstimator M_inv.toLinearMap (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)
        ∂(ensembleMeasure (mixtureMeasure η P Q) hAm hA hρ L) =
      ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • M_inv (shadowChannel Q hAm hA ρ)) ∧
    ((∫ ω : ι → Ω × (κ → ℕ),
        csEstimator M_inv.toLinearMap (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)
        ∂(ensembleMeasure (mixtureMeasure η P Q) hAm hA hρ L)) - ρ =
      (η : ℂ) • (M_inv (shadowChannel Q hAm hA ρ) - ρ)) := by
  let _ : IsProbabilityMeasure (mixtureMeasure η P Q) :=
    isProbabilityMeasure_mixtureMeasure hη0 hη1 P Q
  let S := (shadowChannelEquiv P hAm hA hM).symm.toLinearMap
  have hm : Measurable (fun x : Ω × (κ → ℕ) ↦ csShadow S (A x.1) (empiricalFreq L x.2)) :=
    (linearEndToCLM S).continuous.measurable.comp
      (measurable_povmAdjoint_empiricalFreq hAm (fun θ k ↦ ((hA θ).1 k).isHermitian) L)
  have hsingle : ∀ m : ι,
      ∫ ω : ι → Ω × (κ → ℕ),
          csShadow S (A (ω m).1) (empiricalFreq L (ω m).2)
          ∂(ensembleMeasure (mixtureMeasure η P Q) hAm hA hρ L) =
        ((1 - η : ℝ) : ℂ) • ρ +
          (η : ℂ) • (shadowChannelEquiv P hAm hA hM).symm (shadowChannel Q hAm hA ρ) := by
    intro m
    rw [ensembleMeasure_def,
      integral_comp_eval (μ := fun _ : ι ↦ singleRoundMeasure (mixtureMeasure η P Q) hAm hA hρ L)
        (i := m)
        (hm.aestronglyMeasurable (μ := singleRoundMeasure (mixtureMeasure η P Q) hAm hA hρ L)),
      integral_csShadow_mismatch P (mixtureMeasure η P Q) hAm hA hρ hM hL,
      shadowChannel_mixtureMeasure hη0 hη1 P Q hAm hA ρ, map_add, map_smul, map_smul,
      ← shadowChannelEquiv_apply P hAm hA hM, (shadowChannelEquiv P hAm hA hM).symm_apply_apply]
  have hint : ∀ m : ι,
      Integrable (fun ω : ι → Ω × (κ → ℕ) ↦
          csShadow S (A (ω m).1) (empiricalFreq L (ω m).2))
        (ensembleMeasure (mixtureMeasure η P Q) hAm hA hρ L) := fun m ↦ by
    rw [ensembleMeasure_def]
    exact (measurePreserving_eval
      (fun _ : ι ↦ singleRoundMeasure (mixtureMeasure η P Q) hAm hA hρ L) m)
      |>.integrable_comp_of_integrable
      (integrable_csShadow_singleRound (mixtureMeasure η P Q) hAm hA hρ S hL)
  have hexp :
      ∫ ω : ι → Ω × (κ → ℕ),
          csEstimator S (fun m ↦ A (ω m).1) (fun m ↦ empiricalFreq L (ω m).2)
          ∂(ensembleMeasure (mixtureMeasure η P Q) hAm hA hρ L) =
        ((1 - η : ℝ) : ℂ) • ρ +
          (η : ℂ) • (shadowChannelEquiv P hAm hA hM).symm (shadowChannel Q hAm hA ρ) := by
    simp only [csEstimator_def]
    rw [integral_smul, integral_finsetSum _ fun m _ ↦ hint m]
    simp_rw [hsingle, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [inv_smul_smul₀ hcard]
  refine ⟨hexp, ?_⟩
  rw [hexp, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
  abel

/-- **Section 3.1 & Section 4.3 RLS Conditional Expectation & Regularization Bias**: conditioned
on any realized POVM collection `A : ι → κ → Matrix d d ℂ` (`∀ m, Matrix.IsPOVM (A m)`), under the
independent Born-rule `L`-shot product law `Measure.pi (fun m ↦ multinomialMeasure L ...)` with
`0 < L` and `0 < μ`, the expectation of `rlsEstimator` depends purely on `(A, μ, ρ)` (with zero
dependence on any assumed POVM sampling distribution `P`) and equals
`(A† A + μ I)⁻¹ (A† A ρ) = ρ - μ • (A† A + μ I)⁻¹ ρ`. -/
theorem integral_rlsEstimator_shotPiMeasure [Fintype d] [DecidableEq d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m, Matrix.IsPOVM (A m))
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {L : ℕ} (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) :
    let ν : Measure (ι → κ → ℕ) :=
      Measure.pi fun m : ι ↦ multinomialMeasure L (bornStdSimplex (hA m) hρ)
    (∫ f : ι → κ → ℕ, rlsEstimator A hμ (fun m ↦ empiricalFreq L (f m)) ∂ν =
      (rlsGramEquiv A hμ).symm (ensembleGramOp A ρ)) ∧
    ((∫ f : ι → κ → ℕ, rlsEstimator A hμ (fun m ↦ empiricalFreq L (f m)) ∂ν) - ρ =
      -((μ : ℂ) • (rlsGramEquiv A hμ).symm ρ)) := by
  intro ν
  let μm : ∀ m : ι, Measure (κ → ℕ) :=
    fun m ↦ multinomialMeasure L (bornStdSimplex (hA m) hρ)
  let _ : ∀ m : ι, IsProbabilityMeasure (μm m) :=
    fun m ↦ isProbabilityMeasure_multinomialMeasure L (bornStdSimplex (hA m) hρ)
  have hHerm : ∀ m k, (A m k).IsHermitian := fun m k ↦ ((hA m).1 k).isHermitian
  let G_inv := linearEndToCLM (rlsGramEquiv A hμ).symm.toLinearMap
  have hfun : (fun f : ι → κ → ℕ ↦ rlsEstimator A hμ (fun m ↦ empiricalFreq L (f m))) =
      fun f ↦ G_inv (∑ m : ι, povmAdjoint (A m) (realVecToC (empiricalFreq L (f m)))) := by
    funext f
    rw [rlsEstimator_def, ensembleAdjoint_realEnsembleVecToC hHerm]
    have hsum : (∑ m : ι, ∑ k : κ, (empiricalFreq L (f m) k : ℂ) • A m k) =
        ∑ m : ι, povmAdjoint (A m) (realVecToC (empiricalFreq L (f m))) :=
      Finset.sum_congr rfl fun m _ ↦ (povmAdjoint_realVecToC (hHerm m) (empiricalFreq L (f m))).symm
    rw [hsum]
    rfl
  have hint_single : ∀ m : ι,
      Integrable (fun g : κ → ℕ ↦ povmAdjoint (A m) (realVecToC (empiricalFreq L g))) (μm m) :=
    fun m ↦ by
      have heq_g : (fun g : κ → ℕ ↦ povmAdjoint (A m) (realVecToC (empiricalFreq L g))) =
          fun g ↦ ∑ k : κ, (empiricalFreq L g k : ℂ) • A m k := by
        funext g
        exact povmAdjoint_realVecToC (hHerm m) (empiricalFreq L g)
      rw [heq_g]
      exact integrable_finsetSum _ fun k _ ↦
        integrable_multinomialMeasure _ L (bornStdSimplex (hA m) hρ)
  have hint_pi : ∀ m : ι,
      Integrable (fun f : ι → κ → ℕ ↦
        povmAdjoint (A m) (realVecToC (empiricalFreq L (f m)))) ν :=
    fun m ↦ (measurePreserving_eval μm m).integrable_comp_of_integrable (hint_single m)
  have hint_sum : Integrable (fun f : ι → κ → ℕ ↦
      ∑ m : ι, povmAdjoint (A m) (realVecToC (empiricalFreq L (f m)))) ν :=
    integrable_finsetSum _ fun m _ ↦ hint_pi m
  have hexp_m : ∀ m : ι,
      ∫ f : ι → κ → ℕ, povmAdjoint (A m) (realVecToC (empiricalFreq L (f m))) ∂ν =
        povmGramOp (A m) ρ := fun m ↦ by
    have hmeas_m : Measurable (fun g : κ → ℕ ↦
        povmAdjoint (A m) (realVecToC (empiricalFreq L g))) := by
      have heq_g : (fun g : κ → ℕ ↦ povmAdjoint (A m) (realVecToC (empiricalFreq L g))) =
          fun g ↦ ∑ k : κ, (empiricalFreq L g k : ℂ) • A m k := by
        funext g
        exact povmAdjoint_realVecToC (hHerm m) (empiricalFreq L g)
      rw [heq_g]
      exact Finset.measurable_sum _ fun k _ ↦
        (Complex.continuous_ofReal.measurable.comp (measurable_empiricalFreq L k)).smul
          measurable_const
    rw [integral_comp_eval (μ := μm) (i := m) (hmeas_m.aestronglyMeasurable (μ := μm m))]
    let Aconst : Unit → κ → Matrix d d ℂ := fun _ ↦ A m
    have hAc : Measurable Aconst := measurable_const
    have hAPOVM : ∀ u : Unit, Matrix.IsPOVM (Aconst u) := fun _ ↦ hA m
    simpa [shotKernel_apply, Aconst, μm] using
      integral_povmAdjoint_empiricalFreq_shotKernel hAc hAPOVM hρ hL ()
  have hgram_sum : ∑ m : ι, povmGramOp (A m) ρ = ensembleGramOp A ρ := by
    rw [ensembleGramOp_apply hHerm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact povmGramOp_apply (hHerm m) ρ
  have hexp :
      ∫ f : ι → κ → ℕ, rlsEstimator A hμ (fun m ↦ empiricalFreq L (f m)) ∂ν =
        (rlsGramEquiv A hμ).symm (ensembleGramOp A ρ) := by
    rw [hfun, G_inv.integral_comp_comm hint_sum, integral_finsetSum _ fun m _ ↦ hint_pi m]
    simp_rw [hexp_m, hgram_sum]
    rfl
  refine ⟨hexp, ?_⟩
  rw [hexp, rlsGramEquiv_symm_ensembleGramOp A hμ ρ, sub_sub_cancel_left]

end ShadowChannelAndLaw

section DuplicationAndRobustness

open scoped Matrix.Norms.Frobenius

variable {d κ ι : Type*}

/-- Outcome count table `shotCounts outcome m k = #{ℓ : Fin L | outcome m ℓ = k}` for
multishot duplication in Section 4.4. -/
def shotCounts {L : ℕ} [DecidableEq κ] (outcome : ι → Fin L → κ) (m : ι) (k : κ) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin L ↦ outcome m ℓ = k).card

/-- Pointwise evaluation of `shotCounts`. -/
@[simp, grind =]
theorem shotCounts_apply {L : ℕ} [DecidableEq κ] (outcome : ι → Fin L → κ) (m : ι) (k : κ) :
    shotCounts outcome m k = (Finset.univ.filter fun ℓ : Fin L ↦ outcome m ℓ = k).card := by rfl

/-- Total counts per POVM `m` sum to `L`. -/
theorem sum_shotCounts {L : ℕ} [Fintype κ] [DecidableEq κ] (outcome : ι → Fin L → κ) (m : ι) :
    ∑ k : κ, shotCounts outcome m k = L := by
  simp only [shotCounts_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Sum of one-hot indicators across `L` shots recovers `shotCounts`. -/
theorem sum_single_eq_shotCounts {L : ℕ} [DecidableEq κ] (outcome : ι → Fin L → κ)
    (m : ι) (k : κ) :
    ∑ ℓ : Fin L, (Pi.single (outcome m ℓ) (1 : ℝ) : κ → ℝ) k = (shotCounts outcome m k : ℝ) := by
  simp only [shotCounts_apply, Pi.single_apply, Finset.sum_boole]
  refine congrArg Nat.cast ?_
  congr 1
  ext ℓ
  simp [eq_comm]

/-- Duplicated `M_eff = M * L` POVM ensemble `(m, ℓ) ↦ A m` (Section 4.4). -/
def dupPOVM (A : ι → κ → Matrix d d ℂ) (L : ℕ) : ι × Fin L → κ → Matrix d d ℂ :=
  fun mℓ ↦ A mℓ.1

/-- Pointwise evaluation of `dupPOVM`. -/
@[simp, grind =]
theorem dupPOVM_apply (A : ι → κ → Matrix d d ℂ) (L : ℕ) (mℓ : ι × Fin L) :
    dupPOVM A L mℓ = A mℓ.1 := by rfl

/-- Duplicated single-shot (`L_eff = 1`) one-hot empirical frequency ensemble
`(m, ℓ) ↦ Pi.single (outcome m ℓ) 1` (Section 4.4). -/
def dupOneHot {L : ℕ} [DecidableEq κ] (outcome : ι → Fin L → κ) : ι × Fin L → κ → ℝ :=
  fun mℓ ↦ Pi.single (outcome mℓ.1 mℓ.2) 1

/-- Pointwise evaluation of `dupOneHot`. -/
@[simp, grind =]
theorem dupOneHot_apply {L : ℕ} [DecidableEq κ] (outcome : ι → Fin L → κ) (mℓ : ι × Fin L) :
    dupOneHot outcome mℓ = Pi.single (outcome mℓ.1 mℓ.2) 1 := by rfl

/-- **Section 4.4 Multishot Duplication Equivalence (CS)**: for any linear shadow map `S`,
the CS estimator on `M_eff = M L` duplicated single-shot POVMs equals the multishot CS
estimator on `M` POVMs with `L` shots each. -/
theorem csEstimator_dup_eq [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (A : ι → κ → Matrix d d ℂ)
    {L : ℕ} (outcome : ι → Fin L → κ) :
    csEstimator S (dupPOVM A L) (dupOneHot outcome) =
      csEstimator S A (fun m ↦ empiricalFreq L (shotCounts outcome m)) := by
  simp only [csEstimator_def, csShadow_def, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    mul_inv, Fintype.sum_prod_type]
  rw [← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [dupPOVM_apply]
  rw [← map_sum, ← map_sum, ← map_smul, ← map_smul]
  congr 2
  ext k
  simp only [realVecToC_apply, empiricalFreq_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dupOneHot_apply,
    ← sum_single_eq_shotCounts outcome m k]
  push_cast
  simp [div_eq_inv_mul]

/-- Ensemble Gram operator of duplicated POVMs scales by `L`:
`ensembleGramOp (dupPOVM A L) = (L : ℂ) • ensembleGramOp A`. -/
theorem ensembleGramOp_dup [Fintype d] [Fintype ι] [Fintype κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian) (L : ℕ)
    (X : Matrix d d ℂ) :
    ensembleGramOp (dupPOVM A L) X = (L : ℂ) • ensembleGramOp A X := by
  have hAdup : ∀ mℓ : ι × Fin L, ∀ k : κ, (dupPOVM A L mℓ k).IsHermitian :=
    fun mℓ k ↦ hA mℓ.1 k
  rw [ensembleGramOp_apply hAdup, ensembleGramOp_apply hA,
    Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [dupPOVM_apply, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

/-- Ensemble adjoint of duplicated one-hot outcomes equals `L` times the multishot adjoint. -/
theorem ensembleAdjoint_dup [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian)
    {L : ℕ} (hL : 0 < L) (outcome : ι → Fin L → κ) :
    ensembleAdjoint (dupPOVM A L) (realEnsembleVecToC (dupOneHot outcome)) =
      (L : ℂ) • ensembleAdjoint A
        (realEnsembleVecToC (fun m ↦ empiricalFreq L (shotCounts outcome m))) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hAdup : ∀ mℓ : ι × Fin L, ∀ k : κ, (dupPOVM A L mℓ k).IsHermitian :=
    fun mℓ k ↦ hA mℓ.1 k
  rw [ensembleAdjoint_realEnsembleVecToC hAdup,
    ensembleAdjoint_realEnsembleVecToC hA, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← Finset.sum_smul, dupOneHot_apply, dupPOVM_apply, empiricalFreq_apply, smul_smul]
  congr 1
  have h1 := congrArg (Complex.ofReal) (sum_single_eq_shotCounts outcome m k)
  push_cast at h1 ⊢
  rw [h1, div_eq_mul_inv, mul_comm (L : ℂ), mul_assoc, inv_mul_cancel₀ hL0, mul_one]

private lemma norm_sq_dup_sub_ensembleOp_eq [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → κ → Matrix d d ℂ) {L : ℕ} (hL : 0 < L) (outcome : ι → Fin L → κ)
    (ρ' : Matrix d d ℂ) :
    ‖realEnsembleVecToC (dupOneHot outcome) - ensembleOp (dupPOVM A L) ρ'‖ ^ 2 =
      (L : ℝ) * ‖realEnsembleVecToC (fun m ↦ empiricalFreq L (shotCounts outcome m)) -
          ensembleOp A ρ'‖ ^ 2 +
        ∑ m : ι, ∑ k : κ, ∑ ℓ : Fin L,
          ‖(dupOneHot outcome (m, ℓ) k : ℂ) -
            (empiricalFreq L (shotCounts outcome m) k : ℂ)‖ ^ 2 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hnorm_lhs :
      ‖realEnsembleVecToC (dupOneHot outcome) - ensembleOp (dupPOVM A L) ρ'‖ ^ 2 =
        ∑ m : ι, ∑ k : κ, ∑ ℓ : Fin L,
          ‖(dupOneHot outcome (m, ℓ) k : ℂ) - (A m k * ρ').trace‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, realEnsembleVecToC_apply, ensembleOp_apply, dupPOVM_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have hnorm_rhs :
      ‖realEnsembleVecToC (fun m ↦ empiricalFreq L (shotCounts outcome m)) -
          ensembleOp A ρ'‖ ^ 2 =
        ∑ m : ι, ∑ k : κ,
          ‖(empiricalFreq L (shotCounts outcome m) k : ℂ) - (A m k * ρ').trace‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, realEnsembleVecToC_apply, ensembleOp_apply, Fintype.sum_prod_type]
  rw [hnorm_lhs, hnorm_rhs, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  set pmk : ℂ := (empiricalFreq L (shotCounts outcome m) k : ℂ)
  set z : ℂ := (A m k * ρ').trace
  have hsum0 : ∑ ℓ : Fin L, ((dupOneHot outcome (m, ℓ) k : ℂ) - pmk) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_eq_zero]
    simp only [pmk, empiricalFreq_apply, dupOneHot_apply]
    have h1 := congrArg Complex.ofReal (sum_single_eq_shotCounts outcome m k)
    push_cast at h1 ⊢
    rw [h1, div_eq_mul_inv, mul_comm (L : ℂ), mul_assoc, inv_mul_cancel₀ hL0, mul_one]
  have hpyth : ∀ ℓ : Fin L,
      ‖(dupOneHot outcome (m, ℓ) k : ℂ) - z‖ ^ 2 =
        ‖pmk - z‖ ^ 2 + ‖(dupOneHot outcome (m, ℓ) k : ℂ) - pmk‖ ^ 2 +
          2 * (⟪(dupOneHot outcome (m, ℓ) k : ℂ) - pmk, pmk - z⟫_ℂ).re := fun ℓ ↦ by
    have hsplit : (dupOneHot outcome (m, ℓ) k : ℂ) - z =
        ((dupOneHot outcome (m, ℓ) k : ℂ) - pmk) + (pmk - z) := by ring
    rw [hsplit, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex]
    ring
  simp_rw [hpyth, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcross :
      ∑ ℓ : Fin L, 2 * (⟪(dupOneHot outcome (m, ℓ) k : ℂ) - pmk, pmk - z⟫_ℂ).re = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← sum_inner, hsum0, inner_zero_left,
      Complex.zero_re, mul_zero]
  rw [hcross, add_zero, add_comm ((L : ℝ) * ‖pmk - z‖ ^ 2)]

/-- **Section 4.4 Multishot Duplication Equivalence (LS)**: for `0 < L`, the minimum-norm
LS estimator on `M_eff = M L` duplicated single-shot POVMs equals the multishot LS estimator. -/
theorem lsEstimator_dup_eq [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → κ → Matrix d d ℂ) {L : ℕ} (hL : 0 < L) (outcome : ι → Fin L → κ) :
    lsEstimator (dupPOVM A L) (dupOneHot outcome) =
      lsEstimator A (fun m ↦ empiricalFreq L (shotCounts outcome m)) := by
  set p := fun m ↦ empiricalFreq L (shotCounts outcome m)
  set X₁ := lsEstimator (dupPOVM A L) (dupOneHot outcome)
  set X₂ := lsEstimator A p
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hmin1 : ∀ σ : Matrix d d ℂ,
      ‖realEnsembleVecToC p - ensembleOp A X₁‖ ≤ ‖realEnsembleVecToC p - ensembleOp A σ‖ :=
    fun σ ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hdup := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_sub_ensembleOp_lsEstimator_le (dupPOVM A L) (dupOneHot outcome) σ)
      rw [norm_sq_dup_sub_ensembleOp_eq A hL outcome X₁,
        norm_sq_dup_sub_ensembleOp_eq A hL outcome σ] at hdup
      exact le_of_mul_le_mul_left (by linarith) hLpos
  have hmin2 : ∀ σ : Matrix d d ℂ,
      ‖realEnsembleVecToC (dupOneHot outcome) - ensembleOp (dupPOVM A L) X₂‖ ≤
        ‖realEnsembleVecToC (dupOneHot outcome) - ensembleOp (dupPOVM A L) σ‖ := fun σ ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_dup_sub_ensembleOp_eq A hL outcome X₂,
      norm_sq_dup_sub_ensembleOp_eq A hL outcome σ]
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_sub_ensembleOp_lsEstimator_le A p σ)
    nlinarith
  exact eq_lsEstimator_of_isLeastSquares_of_norm_le hmin1
    (norm_lsEstimator_le_of_isLeastSquares hmin2)

/-- Congruence of `rlsEstimator` in the regularization parameter `μ`. -/
theorem rlsEstimator_congr_mu [Fintype d] [Fintype ι] [Fintype κ]
    (A : ι → κ → Matrix d d ℂ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (h : μ₁ = μ₂)
    (p : ι → κ → ℝ) :
    rlsEstimator A hμ₁ p = rlsEstimator A hμ₂ p := by
  subst h
  rfl

/-- **Section 4.4 Multishot Duplication Equivalence (RLS, rescaled)**: for `0 < L` and `0 < μ`,
duplicating each POVM `L` times into single-shot measurements agrees with the multishot RLS
estimator at rescaled regularization parameter `μ_eff = L * μ`. -/
theorem rlsEstimator_dup_eq [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian)
    {L : ℕ} (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) (outcome : ι → Fin L → κ) :
    have hLμ : 0 < (L : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hL) hμ
    rlsEstimator (dupPOVM A L) hLμ (dupOneHot outcome) =
      rlsEstimator A hμ (fun m ↦ empiricalFreq L (shotCounts outcome m)) := by
  intro hLμ
  apply injective_rlsGramOp (dupPOVM A L) hLμ
  have hrhs1 :
      rlsGramOp (dupPOVM A L) ((L : ℝ) * μ) (rlsEstimator (dupPOVM A L) hLμ (dupOneHot outcome)) =
        ensembleAdjoint (dupPOVM A L) (realEnsembleVecToC (dupOneHot outcome)) := by
    rw [rlsEstimator_def, ← rlsGramEquiv_apply (dupPOVM A L) hLμ]
    exact (rlsGramEquiv (dupPOVM A L) hLμ).apply_symm_apply _
  have hrhs2 :
      rlsGramOp A μ (rlsEstimator A hμ (fun m ↦ empiricalFreq L (shotCounts outcome m))) =
        ensembleAdjoint A
          (realEnsembleVecToC (fun m ↦ empiricalFreq L (shotCounts outcome m))) := by
    rw [rlsEstimator_def, ← rlsGramEquiv_apply A hμ]
    exact (rlsGramEquiv A hμ).apply_symm_apply _
  have hgram : ∀ X : Matrix d d ℂ,
      rlsGramOp (dupPOVM A L) ((L : ℝ) * μ) X = (L : ℂ) • rlsGramOp A μ X := fun X ↦ by
    simp only [rlsGramOp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ensembleGramOp_dup hA L, smul_add, smul_smul]
    push_cast
    rfl
  rw [hrhs1, hgram, hrhs2, ensembleAdjoint_dup hA hL outcome]

/-- **Section 4.4 Unscaled RLS Duplication Relation**: keeping the same parameter `μ > 0`
on the `M L` duplicated POVMs yields the multishot RLS estimator with effective penalty `μ / L`. -/
theorem rlsEstimator_dup_unscaled_eq [Fintype d] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → κ → Matrix d d ℂ} (hA : ∀ m k, (A m k).IsHermitian)
    {L : ℕ} (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) (outcome : ι → Fin L → κ) :
    have hμL : 0 < μ / (L : ℝ) := div_pos hμ (Nat.cast_pos.mpr hL)
    rlsEstimator (dupPOVM A L) hμ (dupOneHot outcome) =
      rlsEstimator A hμL (fun m ↦ empiricalFreq L (shotCounts outcome m)) := by
  intro hμL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have heq : (L : ℝ) * (μ / (L : ℝ)) = μ := mul_div_cancel₀ μ hL0
  have hmain := rlsEstimator_dup_eq hA hL hμL outcome
  rwa [← rlsEstimator_congr_mu (dupPOVM A L) _ hμ heq]

end DuplicationAndRobustness

end Papers.arxiv_2310_16921
