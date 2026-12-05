module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import PaperLib.Optimization.FirstOrder.ZerothOrderSGD
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.FiniteHorizonApprox
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.SampleComplexity
public import Papers.arxiv_2302_13144.StageConvergence
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Per-Stage Sample Complexity (Proposition 3.4) & Horizon-Uniform Bounds for RHPG

Formalization of Proposition 3.4 and the horizon-uniform landscape/perturbation bounds for
Receding-Horizon Policy Gradient (`arXiv:2302.13144`, `algorithm.tex` §3.3 and `appendix2.tex`
§C.1):

1. **Matrix norm comparison**: `l2_opNorm_le_matrixFrobeniusEquiv`,
   `frob_norm_sq_le_card_mul_l2_opNorm_sq`.
2. **Per-stage Proposition 3.4 (`algorithm.tex` `\label{prop:sample}`)**:
   `rhpgMaxStepsize`, `rhpgMaxStepsize_def`, `rhpgMaxStepsize_pos`, `rhpgStageIters`,
   `rhpgStageIters_def`, `rhpgStageIters_le`, `prop_sample_frobenius`, `prop_sample`.
3. **Horizon-uniform bounds & stage perturbation (`algorithm.tex` Alg. 1, §3.3)**:
   `rhpgTailValCap`, `rhpgTailValCap_def`, `rhpgTailValCap_pos`, `rhpgUniformStrongConvexity`,
   `rhpgUniformStrongConvexity_def`, `rhpgUniformStrongConvexity_pos`, `rhpgUniformSmoothness`,
   `rhpgUniformSmoothness_def`, `rhpgUniformSmoothness_pos`, `rhpgUniformInitSuboptCap`,
   `rhpgUniformInitSuboptCap_def`, `rhpgUniformMaxStepsize`, `rhpgUniformMaxStepsize_def`,
   `rhpgUniformMaxStepsize_pos`, `rhpgUniformStageIters`, `rhpgUniformStageIters_def`,
   `rhpgUniformStageIters_le`, `rhpgLyap_tail_norm_le`, `stage_uniform_bounds_hold`,
   `stage_prop_sample_l2_of_bounds`.

## Main declarations

- `Papers.arxiv_2302_13144.l2_opNorm_le_matrixFrobeniusEquiv`,
  `Papers.arxiv_2302_13144.frob_norm_sq_le_card_mul_l2_opNorm_sq`.
- `Papers.arxiv_2302_13144.rhpgMaxStepsize`, `Papers.arxiv_2302_13144.rhpgMaxStepsize_pos`,
  `Papers.arxiv_2302_13144.rhpgStageIters`, `Papers.arxiv_2302_13144.rhpgStageIters_le`,
  `Papers.arxiv_2302_13144.prop_sample_frobenius`, `Papers.arxiv_2302_13144.prop_sample`.
- `Papers.arxiv_2302_13144.rhpgTailValCap`,
  `Papers.arxiv_2302_13144.rhpgUniformStrongConvexity`,
  `Papers.arxiv_2302_13144.rhpgUniformSmoothness`,
  `Papers.arxiv_2302_13144.rhpgUniformInitSuboptCap`,
  `Papers.arxiv_2302_13144.rhpgUniformMaxStepsize`,
  `Papers.arxiv_2302_13144.rhpgUniformStageIters`,
  `Papers.arxiv_2302_13144.rhpgLyap_tail_norm_le`,
  `Papers.arxiv_2302_13144.stage_uniform_bounds_hold`,
  `Papers.arxiv_2302_13144.stage_prop_sample_l2_of_bounds`.

## Source correspondence

In `arXiv:2302.13144`:
- `algorithm.tex` (`\label{prop:sample}`, lines 85–90): `prop_sample`, `prop_sample_frobenius`.
- `appendix2.tex`: `rhpgMaxStepsize`, `rhpgStageIters`,
  `rhpgUniformMaxStepsize`, `rhpgUniformStageIters`.

## Formalization Notes

None for Proposition 3.4 and the horizon-uniform stage bounds under the repaired
dynamic-programming error tolerance of Theorem 3.2 (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2302_13144

/-! ### Section 1: Frobenius Measure Instances & Matrix Norm Comparison -/

section FrobeniusInstances

open scoped Matrix.Norms.Frobenius

private lemma frob_norm_eq_matrixFrobeniusEquiv {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    @norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M =
      ‖Matrix.matrixFrobeniusEquiv m n M‖ :=
  ((Matrix.matrixFrobeniusEquiv m n).norm_map M).symm

private lemma frob_smul_eq_sample {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (x : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x = c • x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hs1 := @inner_smul_left ℝ (Matrix m n ℝ) _ _ _ x z c
  have hs2 := Matrix.frobenius_inner_smul_left c x z
  rw [conj_trivial] at hs1
  exact hs1.trans hs2.symm

private noncomputable def frobLinearEquivSample (m n : Type*) [Fintype m] [Fintype n] :
    @LinearEquiv ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid inferInstance
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance :=
  let e := Matrix.matrixFrobeniusEquiv m n
  @LinearEquiv.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ) (RingHom.id ℝ) _ _
    (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid inferInstance
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance
    (@LinearMap.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
      (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid inferInstance
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance
      { toFun := e, map_add' := e.map_add }
      fun c x ↦ by
        dsimp only [RingHom.id_apply]
        change e (@HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
          (@instHSMul ℝ (Matrix m n ℝ)
            Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x) = c • e x
        rw [frob_smul_eq_sample, e.map_smul])
    e.symm e.left_inv e.right_inv

/-- Borel space instance on `Matrix m n ℝ` with the scoped Frobenius topology. -/
local instance instBorelSpaceMatrixFrobeniusSample (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] ↦
      BorelSpace E) (E := Matrix m n ℝ) :=
  @Matrix.instBorelSpaceOfCountableOfSecondCountableTopology m n ℝ _ _ _ _ _ _

/-- Finite-dimensional real vector space instance on `Matrix m n ℝ` with the Frobenius norm. -/
local instance instFiniteDimensionalMatrixFrobeniusSample (m n : Type*)
    [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ↦
      FiniteDimensional ℝ E) (E := Matrix m n ℝ) :=
  @LinearEquiv.finiteDimensional ℝ (EuclideanSpace ℝ (m × n)) Real.instDivisionRing
    inferInstance inferInstance (Matrix m n ℝ)
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (frobLinearEquivSample m n).symm inferInstance

/-- Probability-measure instance for `TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)`. -/
noncomputable local instance instIsProbSphereMatrixFrobeniusSample (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)) :=
  @TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (Matrix m n ℝ) _ _ _ _ _ inferInstance

/-- Probability-measure instance for `rhpgStepMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgStepMeasureSample (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgStepMeasure m n ν) := by
  rw [rhpgStepMeasure_def]; infer_instance

/-- Probability-measure instance for `rhpgStageMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgStageMeasureSample (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgStageMeasure m n ν) := by
  rw [rhpgStageMeasure_def]; infer_instance

private lemma rhpgStageMeasure_ne_top (m n : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (s : Set (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀)) :
    rhpgStageMeasure m n ν s ≠ ⊤ :=
  measure_ne_top _ _

end FrobeniusInstances

section MatrixNormBridge

open scoped Matrix.Norms.L2Operator

/-- Spectral (`ℓ²` operator) norm is bounded above by the Frobenius norm
(`Matrix.matrixFrobeniusEquiv`). -/
theorem l2_opNorm_le_matrixFrobeniusEquiv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    ‖M‖ ≤ ‖Matrix.matrixFrobeniusEquiv m n M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have h1 : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap M) x‖ ^ 2 ≤
      (‖Matrix.matrixFrobeniusEquiv m n M‖ * ‖x‖) ^ 2 := by
    have hvec : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap M) x‖ ^ 2 =
        ∑ i : m, (∑ j : n, M i j * x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hx : ‖x‖ ^ 2 = ∑ j : n, (x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hM : ‖Matrix.matrixFrobeniusEquiv m n M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.matrixFrobeniusEquiv_apply, Real.norm_eq_abs, sq_abs]
    rw [hvec, mul_pow, hM, hx, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
  exact le_of_sq_le_sq h1 (by positivity)

/-- Squared Frobenius norm is at most `card m * card n` times the squared `ℓ²` operator norm. -/
theorem frob_norm_sq_le_card_mul_l2_opNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    ‖Matrix.matrixFrobeniusEquiv m n M‖ ^ 2 ≤ (Fintype.card m * Fintype.card n : ℝ) * ‖M‖ ^ 2 := by
  have hM : ‖Matrix.matrixFrobeniusEquiv m n M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.matrixFrobeniusEquiv_apply, Real.norm_eq_abs, sq_abs]
  rw [hM]
  calc ∑ i : m, ∑ j : n, (M i j) ^ 2
      ≤ ∑ _i : m, ∑ _j : n, ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have h := Matrix.norm_apply_le_l2_opNorm M i j
        rw [Real.norm_eq_abs] at h
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (Fintype.card m * Fintype.card n : ℝ) * ‖M‖ ^ 2 := by
        simp [mul_assoc]

end MatrixNormBridge

/-! ### Section 2: Per-Stage Proposition 3.4 (`prop:sample`) -/

section StageSampleComplexity

/-- Stage-$h$ stepsize upper bound $\eta_{\max, h}(\varepsilon, \delta)$ (`O(ε^2)` in `ε`) for
Proposition 3.4 (`algorithm.tex` `\label{prop:sample}`). -/
noncomputable def rhpgMaxStepsize {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N h : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (ε δ : ℝ) : ℝ :=
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let hS := Matrix.posDef_lqrControlHessian B hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
  let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
  let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
  let e_nn := Matrix.matrixFrobeniusEquiv n n
  let e_mn := Matrix.matrixFrobeniusEquiv m n
  let B_lin := 4 * ‖e_mn (Bᵀ * Pnext * A)‖ ^ 2 *
    ∫ ω₀, ‖e_nn (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
  let B_hess := 4 * ‖Matrix.matrixFrobeniusEquiv m m (Matrix.lqrControlHessian B R Pnext)‖ ^ 2 *
    ∫ ω₀, ‖e_nn (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
  let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
  rhpgBoundMaxStepsize m n α_h L_h B_lin B_hess (‖e_mn Kstar_h‖ ^ 2) ε δ

/-- Definitional formula for `rhpgMaxStepsize`. -/
theorem rhpgMaxStepsize_def {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N h : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (ε δ : ℝ) :
    rhpgMaxStepsize ν x₀ A B hQ hR hQN hS₀ N h Ktail ε δ =
      let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
      let hS := Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
      let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
      let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
      let e_nn := Matrix.matrixFrobeniusEquiv n n
      let e_mn := Matrix.matrixFrobeniusEquiv m n
      let B_lin := 4 * ‖e_mn (Bᵀ * Pnext * A)‖ ^ 2 *
        ∫ ω₀, ‖e_nn (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
      let B_hess :=
        4 * ‖Matrix.matrixFrobeniusEquiv m m (Matrix.lqrControlHessian B R Pnext)‖ ^ 2 *
          ∫ ω₀, ‖e_nn (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
      let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
      rhpgBoundMaxStepsize m n α_h L_h B_lin B_hess (‖e_mn Kstar_h‖ ^ 2) ε δ := rfl

/-- Strict positivity of `rhpgMaxStepsize`. -/
theorem rhpgMaxStepsize_pos {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N h : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    0 < rhpgMaxStepsize ν x₀ A B hQ hR hQN hS₀ N h Ktail ε δ := by
  rw [rhpgMaxStepsize_def]
  have hS := Matrix.posDef_lqrControlHessian B hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
  exact rhpgBoundMaxStepsize_pos m n (rhpgStrongConvexity_pos hS hS₀)
    (rhpgSmoothness_pos hS hS₀) hε hδ

/-- Stage-$h$ inner-loop iteration threshold $T_h$ (`O((η α_h)⁻¹ log(D₀ / (ε^2 α_h δ)))`) for
Proposition 3.4 (`algorithm.tex` `\label{prop:sample}`). -/
noncomputable def rhpgStageIters {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N h : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (Kinit : Matrix m n ℝ) (η ε δ : ℝ) : ℕ :=
  let S₀ := vecSecondMoment ν x₀
  let hS := Matrix.posDef_lqrControlHessian B hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
  let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
  let D₀ := max (rhpgStageCost A B Q R QN S₀ N Ktail h Kinit -
    rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h)) 1
  rhpgBoundStageIters α_h η D₀ ε δ

/-- Definitional formula for `rhpgStageIters`. -/
theorem rhpgStageIters_def {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N h : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (Kinit : Matrix m n ℝ) (η ε δ : ℝ) :
    rhpgStageIters ν x₀ A B hQ hR hQN hS₀ N h Ktail Kinit η ε δ =
      let S₀ := vecSecondMoment ν x₀
      let hS := Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
      let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
      let D₀ := max (rhpgStageCost A B Q R QN S₀ N Ktail h Kinit -
        rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h)) 1
      rhpgBoundStageIters α_h η D₀ ε δ := rfl

/-- Logarithmic upper bound on `rhpgStageIters`. -/
theorem rhpgStageIters_le {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N h : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (Kinit : Matrix m n ℝ) {η ε δ : ℝ}
    (hη : 0 < η)
    (hη_le : η ≤ rhpgMaxStepsize ν x₀ A B hQ hR hQN hS₀ N h Ktail ε δ) :
    let S₀ := vecSecondMoment ν x₀
    let hS := Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
    let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
    let D₀ := max (rhpgStageCost A B Q R QN S₀ N Ktail h Kinit -
      rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h)) 1
    (rhpgStageIters ν x₀ A B hQ hR hQN hS₀ N h Ktail Kinit η ε δ : ℝ) ≤
      (2 / (η * α_h)) * max (Real.log (2 * D₀ / (ε ^ 2 * α_h / 2 * δ))) 0 + 1 := by
  intro S₀ hS α_h D₀
  have hα_pos : 0 < α_h := rhpgStrongConvexity_pos hS hS₀
  have hL_pos : 0 < rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm :=
    rhpgSmoothness_pos hS hS₀
  have hα_le_L := rhpgStrongConvexity_le_rhpgSmoothness hS.posSemidef hS₀.posSemidef
  have hηL : η ≤ 1 / (2 * rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm) := by
    rw [rhpgMaxStepsize_def] at hη_le
    exact hη_le.trans (min_le_left _ _)
  have hηα : η * α_h < 2 := by
    have h1 : η * α_h ≤ 1 / 2 := by
      calc η * α_h ≤ (1 / (2 * rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm)) *
            rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm :=
            mul_le_mul hηL hα_le_L hα_pos.le (by positivity)
        _ = 1 / 2 := by field_simp
    linarith
  exact rhpgBoundStageIters_le hα_pos hη hηα

end StageSampleComplexity

section StagePropSampleFrobenius

open scoped Matrix.Norms.Frobenius

/-- **Proposition 3.4 (`algorithm.tex` `\label{prop:sample}`, Frobenius norm)**: for every stage
`h < N`, any nonzero smoothing radius `r ≠ 0`, any constant stepsize `0 < η ≤ rhpgMaxStepsize ...`,
and any iteration count `T ≥ rhpgStageIters ...`, the zeroth-order PG iterate `K_{h, T}` satisfies
`‖K_{h, T} - \tilde{K}_h^*‖_F ≤ ε` with probability at least `1 - δ`. -/
theorem prop_sample_frobenius {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {r : ℝ} (hr : r ≠ 0) (Kinit : Matrix m n ℝ) {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hη0 : 0 < η)
    (hη_le : η ≤ rhpgMaxStepsize ν x₀ A B hQ hR hQN hS₀ N h Ktail ε δ)
    {T : ℕ}
    (hT_lo : rhpgStageIters ν x₀ A B hQ hR hQN hS₀ N h Ktail Kinit η ε δ ≤ T) :
    1 - δ ≤ (rhpgStageMeasure m n ν).real {ω |
      ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω -
        rhpgOptGain A B Q R QN N Ktail h‖ ≤ ε} := by
  let S₀ := vecSecondMoment ν x₀
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let hS := Matrix.posDef_lqrControlHessian B hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
  let e_nn := Matrix.matrixFrobeniusEquiv n n
  let e_mn := Matrix.matrixFrobeniusEquiv m n
  let B_lin := 4 * ‖e_mn (Bᵀ * Pnext * A)‖ ^ 2 *
    ∫ ω₀, ‖e_nn (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
  let B_hess := 4 * ‖Matrix.matrixFrobeniusEquiv m m (Matrix.lqrControlHessian B R Pnext)‖ ^ 2 *
    ∫ ω₀, ‖e_nn (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
  let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
  have hBl : 4 * ‖Bᵀ * Pnext * A‖ ^ 2 *
      ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν ≤ B_lin := by
    refine le_of_eq ?_
    dsimp only [B_lin, e_mn, e_nn]
    simp_rw [(Matrix.matrixFrobeniusEquiv n n).norm_map,
      (Matrix.matrixFrobeniusEquiv m n).norm_map]
  have hBh : 4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 *
      ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν ≤ B_hess := by
    refine le_of_eq ?_
    dsimp only [B_hess, e_nn]
    simp_rw [(Matrix.matrixFrobeniusEquiv n n).norm_map,
      (Matrix.matrixFrobeniusEquiv m m).norm_map]
  have hK : ‖Kstar_h‖ ^ 2 ≤ ‖e_mn Kstar_h‖ ^ 2 := by
    dsimp only [e_mn]; rw [(Matrix.matrixFrobeniusEquiv m n).norm_map]
  exact prop_sample_of_bounds_frobenius hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail hr Kinit
    (rhpgStrongConvexity_pos hS hS₀) (rhpgSmoothness_pos hS hS₀)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) hε hδ le_rfl le_rfl hBl hBh hK
    (le_max_left _ 1) hη0 hη_le hT_lo

end StagePropSampleFrobenius

section StagePropSampleL2

open scoped Matrix.Norms.L2Operator

/-- **Proposition 3.4 (`algorithm.tex` `\label{prop:sample}`, `ℓ²` operator norm)**: for every stage
`h < N`, any nonzero smoothing radius `r ≠ 0`, any constant stepsize `0 < η ≤ rhpgMaxStepsize ...`,
and any iteration count `T ≥ rhpgStageIters ...`, the zeroth-order PG iterate `K_{h, T}` satisfies
`‖K_{h, T} - \tilde{K}_h^*‖_2 ≤ ε` with probability at least `1 - δ`. -/
theorem prop_sample {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {r : ℝ} (hr : r ≠ 0) (Kinit : Matrix m n ℝ) {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hη0 : 0 < η)
    (hη_le : η ≤ rhpgMaxStepsize ν x₀ A B hQ hR hQN hS₀ N h Ktail ε δ)
    {T : ℕ}
    (hT_lo : rhpgStageIters ν x₀ A B hQ hR hQN hS₀ N h Ktail Kinit η ε δ ≤ T) :
    1 - δ ≤ (rhpgStageMeasure m n ν).real {ω |
      ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω -
        rhpgOptGain A B Q R QN N Ktail h‖ ≤ ε} := by
  have hfrob := prop_sample_frobenius hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail hr Kinit
    hε hδ hη0 hη_le hT_lo
  refine hfrob.trans (measureReal_mono (fun ω hω ↦ ?_) (rhpgStageMeasure_ne_top m n ν _))
  exact (l2_opNorm_le_matrixFrobeniusEquiv _).trans
    ((frob_norm_eq_matrixFrobeniusEquiv _).symm.trans_le hω)

end StagePropSampleL2

section FrobeniusSmoothHelper

open scoped Matrix.Norms.Frobenius

private lemma frob_sub_le_half_smooth {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN S₀ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : S₀.PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    (Kinit : Matrix m n ℝ) :
    let hS := Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
    rhpgStageCost A B Q R QN S₀ N Ktail h Kinit -
        rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) ≤
      (rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm / 2) *
        ‖Matrix.matrixFrobeniusEquiv m n (Kinit - rhpgOptGain A B Q R QN N Ktail h)‖ ^ 2 := by
  intro hS
  have hsm := isSmooth_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  have hmin : IsMinOn (rhpgStageCost A B Q R QN S₀ N Ktail h) Set.univ
      (rhpgOptGain A B Q R QN N Ktail h) :=
    fun y _ ↦ rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail y
  have h0 := hsm.sub_le_half_mul_norm_sub_sq_of_isMin hmin Kinit
  rwa [frob_norm_eq_matrixFrobeniusEquiv] at h0

end FrobeniusSmoothHelper

/-! ### Section 3: Horizon-Uniform Bounds & Stage Perturbation -/

section UniformBounds

open scoped Matrix.Norms.L2Operator

/-- Uniform upper bound $\bar{P} := \|P^*\|_2 (\|P^*^{-1/2}(Q_N - P^*)P^*^{-1/2}\|_2 + 2)$ on the
backward DP value matrices $\tilde{P}_{h+1}$ under the Theorem 3.2 per-stage error tolerance. -/
noncomputable def rhpgTailValCap {n : Type*} [Fintype n] [DecidableEq n]
    (Pstar QN : Matrix n n ℝ) : ℝ :=
  ‖Pstar‖ * (rhpgNormError Pstar (QN - Pstar) + 2)

/-- Definitional formula for `rhpgTailValCap`. -/
theorem rhpgTailValCap_def {n : Type*} [Fintype n] [DecidableEq n]
    (Pstar QN : Matrix n n ℝ) :
    rhpgTailValCap Pstar QN = ‖Pstar‖ * (rhpgNormError Pstar (QN - Pstar) + 2) := rfl

private lemma eigenvalues₀_last_pos_sample {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

private lemma eigenvalues₀_zero_pos_sample {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  (eigenvalues₀_last_pos_sample hW).trans_le
    (hW.isHermitian.eigenvalues₀_antitone
      (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card k)) ≤
        ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Nat.zero_le _))

/-- Strict positivity of `rhpgTailValCap` when `Pstar` is positive definite on a nonempty index
type. -/
theorem rhpgTailValCap_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Pstar : Matrix n n ℝ} (hP : Pstar.PosDef) (QN : Matrix n n ℝ) :
    0 < rhpgTailValCap Pstar QN := by
  rw [rhpgTailValCap_def]
  have hP_pos : 0 < ‖Pstar‖ := by
    rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hP.posSemidef]
    exact eigenvalues₀_zero_pos_sample hP
  have he : 0 ≤ rhpgNormError Pstar (QN - Pstar) := norm_nonneg _
  positivity

private lemma l2_opNorm_sub_dare_le_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Pstar M : Matrix n n ℝ} (hP : Pstar.PosDef) :
    ‖M - Pstar‖ ≤ ‖Pstar‖ * rhpgNormError Pstar (M - Pstar) := by
  set S := CFC.sqrt Pstar
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hP.posDef_cfcSqrt.1.isUnit
  have hfac : M - Pstar = S * (S⁻¹ * (M - Pstar) * S⁻¹) * S := by
    rw [Matrix.mul_assoc S ((S⁻¹ * (M - Pstar)) * S⁻¹) S,
      Matrix.mul_assoc (S⁻¹ * (M - Pstar)) S⁻¹ S, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one,
      ← Matrix.mul_assoc S S⁻¹ (M - Pstar), Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul]
  have hS_sq : ‖S‖ ^ 2 = ‖Pstar‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self S,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Pstar)).isHermitian.isSymm.eq,
      CFC.sqrt_mul_sqrt_self Pstar hP.posSemidef.nonneg]
  rw [rhpgNormError_apply, ← hS_sq]
  calc ‖M - Pstar‖ = ‖S * (S⁻¹ * (M - Pstar) * S⁻¹) * S‖ := by conv_lhs => rw [hfac]
    _ ≤ (‖S‖ * ‖S⁻¹ * (M - Pstar) * S⁻¹‖) * ‖S‖ := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖S‖ ^ 2 * ‖S⁻¹ * (M - Pstar) * S⁻¹‖ := by ring

private lemma dotProduct_mulVec_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (E *ᵥ x) ≤ ‖E‖ * (x ⬝ᵥ x) := by
  by_cases hn : Nonempty n
  · rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hE]
    have hr := hE.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
      (WithLp.toLp 2 x)
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
    have hinner : ⟪WithLp.toLp 2 x, E.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (E *ᵥ x) := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.inner_toEuclideanCLM E (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rwa [hnorm, hinner] at hr
  · have : IsEmpty n := not_nonempty_iff.mp hn; simp

private lemma dotProduct_mulVec_self_le {k n : Type*} [Fintype k] [Fintype n] [DecidableEq n]
    (M : Matrix k n ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ ^ 2 * (x ⬝ᵥ x) := by
  have h1 : ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (M *ᵥ x))
  have h2 : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  calc (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 := h1.symm
    _ ≤ (‖M‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (WithLp.toLp 2 x)) 2
    _ = ‖M‖ ^ 2 * (x ⬝ᵥ x) := by rw [mul_pow, h2]

private lemma dotProduct_conj_mulVec {k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix k n ℝ) (W : Matrix k k ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * W * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (W *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ, Matrix.vecMul_transpose]

private lemma rhpgNormError_le_of_loewner {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {Pstar AKstar Pt Pnext : Matrix n n ℝ} {St : Matrix m m ℝ} {δt : Matrix m n ℝ}
    (hP_pos : Pstar.PosDef) (hSt_psd : St.PosSemidef)
    (hlo : (Pt - Pstar).PosSemidef) (hnext : (Pnext - Pstar).PosSemidef)
    (hhi : ((AKstarᵀ * (Pnext - Pstar) * AKstar + δtᵀ * St * δt) - (Pt - Pstar)).PosSemidef) :
    rhpgNormError Pstar (Pt - Pstar) ≤
      Matrix.weightedOpNorm Pstar AKstar ^ 2 * rhpgNormError Pstar (Pnext - Pstar) +
        ‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2 := by
  have hS := hP_pos.posDef_cfcSqrt.1; set S := CFC.sqrt Pstar
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hEt_psd : (S⁻¹ * (Pt - Pstar) * S⁻¹).PosSemidef := by
    have h1 := hlo.conjTranspose_mul_mul_same S⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm] at h1
  have hEnext_psd : (S⁻¹ * (Pnext - Pstar) * S⁻¹).PosSemidef := by
    have h1 := hnext.conjTranspose_mul_mul_same S⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm] at h1
  have hSinv_norm : ‖S⁻¹‖ ^ 2 = ‖Pstar⁻¹‖ := by
    have hSinv_sq : S⁻¹ * S⁻¹ = Pstar⁻¹ := (Matrix.inv_eq_left_inv (by
      rw [← CFC.sqrt_mul_sqrt_self Pstar hP_pos.posSemidef.nonneg, ← Matrix.mul_assoc,
        Matrix.mul_assoc S⁻¹ S⁻¹ S, Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hS_det])).symm
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self S⁻¹,
      Matrix.conjTranspose_eq_transpose_of_trivial, hSinv_symm, hSinv_sq]
  have hC_nn : 0 ≤ Matrix.weightedOpNorm Pstar AKstar ^ 2 * rhpgNormError Pstar (Pnext - Pstar) +
      ‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2 := by
    have := Matrix.weightedOpNorm_nonneg Pstar AKstar
    have : 0 ≤ rhpgNormError Pstar (Pnext - Pstar) := norm_nonneg _; positivity
  rw [rhpgNormError_apply]
  refine Matrix.l2_opNorm_le_of_posSemidef_quad hEt_psd hC_nn fun x ↦ ?_
  let y : n → ℝ := S⁻¹ *ᵥ x
  have hEt_x : x ⬝ᵥ ((S⁻¹ * (Pt - Pstar) * S⁻¹) *ᵥ x) = y ⬝ᵥ ((Pt - Pstar) *ᵥ y) := by
    have hc := dotProduct_conj_mulVec S⁻¹ (Pt - Pstar) x
    rwa [hSinv_symm] at hc
  have hquad_hi : y ⬝ᵥ ((Pt - Pstar) *ᵥ y) ≤
      (AKstar *ᵥ y) ⬝ᵥ ((Pnext - Pstar) *ᵥ (AKstar *ᵥ y)) + (δt *ᵥ y) ⬝ᵥ (St *ᵥ (δt *ᵥ y)) := by
    have h0 : 0 ≤ y ⬝ᵥ (((AKstarᵀ * (Pnext - Pstar) * AKstar + δtᵀ * St * δt) -
        (Pt - Pstar)) *ᵥ y) := by simpa only [star_trivial] using hhi.dotProduct_mulVec_nonneg y
    rwa [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, sub_nonneg,
      dotProduct_conj_mulVec AKstar, dotProduct_conj_mulVec δt] at h0
  have h1 : (AKstar *ᵥ y) ⬝ᵥ ((Pnext - Pstar) *ᵥ (AKstar *ᵥ y)) ≤
      (Matrix.weightedOpNorm Pstar AKstar ^ 2 * rhpgNormError Pstar (Pnext - Pstar)) *
        (x ⬝ᵥ x) := by
    let M := S * AKstar * S⁻¹
    have hSinv_Mx : S⁻¹ *ᵥ (M *ᵥ x) = AKstar *ᵥ y := by
      dsimp only [M, y]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc S⁻¹ (S * AKstar) S⁻¹,
        ← Matrix.mul_assoc S⁻¹ S AKstar, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    have hdot : (AKstar *ᵥ y) ⬝ᵥ ((Pnext - Pstar) *ᵥ (AKstar *ᵥ y)) =
        (M *ᵥ x) ⬝ᵥ ((S⁻¹ * (Pnext - Pstar) * S⁻¹) *ᵥ (M *ᵥ x)) := by
      have hc := dotProduct_conj_mulVec S⁻¹ (Pnext - Pstar) (M *ᵥ x)
      rw [hSinv_Mx, hSinv_symm] at hc; exact hc.symm
    rw [hdot, Matrix.weightedOpNorm_def, rhpgNormError_apply]
    calc (M *ᵥ x) ⬝ᵥ ((S⁻¹ * (Pnext - Pstar) * S⁻¹) *ᵥ (M *ᵥ x))
        ≤ ‖S⁻¹ * (Pnext - Pstar) * S⁻¹‖ * (‖M‖ ^ 2 * (x ⬝ᵥ x)) :=
          (dotProduct_mulVec_quad_le hEnext_psd _).trans
            (mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le M x) (norm_nonneg _))
      _ = (‖M‖ ^ 2 * ‖S⁻¹ * (Pnext - Pstar) * S⁻¹‖) * (x ⬝ᵥ x) := by ring
  have h2 : (δt *ᵥ y) ⬝ᵥ (St *ᵥ (δt *ᵥ y)) ≤ (‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2) * (x ⬝ᵥ x) := by
    calc (δt *ᵥ y) ⬝ᵥ (St *ᵥ (δt *ᵥ y))
        ≤ ‖St‖ * (‖δt‖ ^ 2 * (y ⬝ᵥ y)) := (dotProduct_mulVec_quad_le hSt_psd _).trans
            (mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le δt y) (norm_nonneg _))
      _ ≤ ‖St‖ * (‖δt‖ ^ 2 * (‖S⁻¹‖ ^ 2 * (x ⬝ᵥ x))) := by
          gcongr; exact dotProduct_mulVec_self_le S⁻¹ x
      _ = (‖Pstar⁻¹‖ * ‖St‖ * ‖δt‖ ^ 2) * (x ⬝ᵥ x) := by rw [hSinv_norm]; ring
  linarith

/-- Uniform `ℓ²` operator-norm bound
`‖rhpgLyap A B Q R QN N Ktilde (h + 1)‖ ≤ rhpgTailValCap Pstar QN`
whenever all future stages `h < s < N` satisfy the Theorem 3.2 policy-error tolerance. -/
theorem rhpgLyap_tail_norm_le {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) (Ktilde : ℕ → Matrix m n ℝ) {h : ℕ} (_hh : h < N)
    (hδ : ∀ s, h < s → s < N →
      ‖rhpgPolicyError A B Q R QN N Ktilde s‖ ≤ rhpgErrorTol A B R QN Pstar hR ε) :
    ‖rhpgLyap A B Q R QN N Ktilde (h + 1)‖ ≤ rhpgTailValCap Pstar QN := by
  have hP_pos := Matrix.posDef_of_dare_of_posDef hQ hR hP hdare
  set Ptilde := rhpgLyap A B Q R QN N Ktilde; set δ := rhpgPolicyError A B Q R QN N Ktilde
  set Kstar := Matrix.lqrGain A B R Pstar; set AKstar := A - B * Kstar
  set r := Matrix.weightedOpNorm Pstar AKstar; set eN := rhpgNormError Pstar (QN - Pstar)
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set M := max (2 * ‖Pstar‖ * ‖AKstar‖ * ‖B‖) 1; set L := (ε * rmin) / M
  set target := min 1 L; set hessCap := ‖R‖ + ‖B‖ ^ 2 * ‖Pstar‖ * (eN + 2)
  set tol := rhpgErrorTol A B R QN Pstar hR ε
  have hrmin_pos : 0 < rmin := eigenvalues₀_last_pos_sample hR
  have hM_pos : 0 < M := by positivity
  have hL_pos : 0 < L := div_pos (mul_pos hε hrmin_pos) hM_pos
  have hr_nn := Matrix.weightedOpNorm_nonneg Pstar AKstar
  have hr_lt := Matrix.weightedOpNorm_closedLoop_lt_one_of_dare hQ hR hP hdare
  have heN_nn : 0 ≤ eN := norm_nonneg _
  have htol_nn := (rhpgErrorTol_pos A B QN hQ hR hP hdare hε).le
  have htol_sq : ‖Pstar⁻¹‖ * hessCap * tol ^ 2 ≤ (1 - r ^ 2) * (target / 2) := by
    have hPinv_pos : 0 < ‖Pstar⁻¹‖ := by
      rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hP_pos.inv.posSemidef]
      exact eigenvalues₀_zero_pos_sample hP_pos.inv
    have hR_pos : 0 < ‖R‖ := by
      rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hR.posSemidef]
      exact eigenvalues₀_zero_pos_sample hR
    have hhess_pos : 0 < hessCap := by dsimp only [hessCap]; positivity
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have htarget_nn : 0 ≤ target := le_min zero_le_one hL_pos.le
    have htol_le_sqrt : tol ≤ √(((1 - r ^ 2) * (target / 2)) / (‖Pstar⁻¹‖ * hessCap)) := by
      dsimp [tol]; rw [rhpgErrorTol_def]; exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ htol_nn htol_le_sqrt 2).trans_eq
      (Real.sq_sqrt (by positivity))) (by positivity)).trans_eq
      (by field_simp [(mul_pos hPinv_pos hhess_pos).ne'])
  obtain ⟨hpsd_all, hsand⟩ := rhpgLyap_sub_dare_bounds A B hQ.posSemidef hR hP hdare hQN N Ktilde
  set e : ℕ → ℝ := fun t ↦ rhpgNormError Pstar (Ptilde t - Pstar)
  have he_bound : ∀ d t, N - t = d → h < t →
      e t ≤ r ^ (2 * d) * eN + (1 - r ^ (2 * d)) * (target / 2) := by
    intro d; induction d with
    | zero => intro t ht _; simp [e, eN, ht, Ptilde, rhpgLyap_apply]
    | succ d ih =>
      intro t ht hht; have htN : t < N := by omega
      have ih1 := ih (t + 1) (by omega) (by omega)
      have he_next_le : e (t + 1) ≤ eN + 1 := by
        have := pow_nonneg hr_nn (2 * d); have := pow_le_one₀ hr_nn hr_lt.le (n := 2 * d)
        have : target ≤ 1 := min_le_left 1 L; nlinarith
      have hPnext_norm : ‖Ptilde (t + 1)‖ ≤ ‖Pstar‖ * (eN + 2) := by
        calc ‖Ptilde (t + 1)‖ = ‖Pstar + (Ptilde (t + 1) - Pstar)‖ := by rw [add_sub_cancel]
          _ ≤ ‖Pstar‖ + ‖Pstar‖ * e (t + 1) := (norm_add_le _ _).trans
              (add_le_add_right (l2_opNorm_sub_dare_le_mul hP_pos) _)
          _ ≤ ‖Pstar‖ + ‖Pstar‖ * (eN + 1) :=
              add_le_add_right (mul_le_mul_of_nonneg_left he_next_le (norm_nonneg _)) _
          _ = ‖Pstar‖ * (eN + 2) := by ring
      have hSnext_norm : ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ ≤ hessCap := by
        rw [Matrix.lqrControlHessian_def]
        have hBt : ‖Bᵀ‖ = ‖B‖ := by simp
        calc ‖R + Bᵀ * Ptilde (t + 1) * B‖ ≤ ‖R‖ + (‖Bᵀ‖ * ‖Ptilde (t + 1)‖) * ‖B‖ :=
              (norm_add_le _ _).trans (add_le_add_right ((Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) _)
          _ ≤ ‖R‖ + (‖B‖ * (‖Pstar‖ * (eN + 2))) * ‖B‖ := by rw [hBt]; gcongr
          _ = hessCap := by dsimp only [hessCap]; ring
      have hδt_sq := pow_le_pow_left₀ (norm_nonneg _) (hδ t hht htN) 2
      have hterm2 : ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ * ‖δ t‖ ^ 2 ≤
          (1 - r ^ 2) * (target / 2) :=
        (by gcongr : ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ * ‖δ t‖ ^ 2 ≤
          ‖Pstar⁻¹‖ * hessCap * tol ^ 2).trans htol_sq
      obtain ⟨hlo, hhi⟩ := hsand t htN
      have hstep := rhpgNormError_le_of_loewner hP_pos
        (Matrix.posDef_lqrControlHessian B hR (posSemidef_rhpgLyap A B hQ.posSemidef
          hR.posSemidef (add_sub_cancel Pstar QN ▸ hP.add hQN) N Ktilde (t + 1))).posSemidef
        hlo (hpsd_all (t + 1)) hhi
      calc e t ≤ r ^ 2 * e (t + 1) +
              ‖Pstar⁻¹‖ * ‖Matrix.lqrControlHessian B R (Ptilde (t + 1))‖ * ‖δ t‖ ^ 2 := hstep
        _ ≤ r ^ 2 * (r ^ (2 * d) * eN + (1 - r ^ (2 * d)) * (target / 2)) +
              (1 - r ^ 2) * (target / 2) := by gcongr
        _ = r ^ (2 * (d + 1)) * eN + (1 - r ^ (2 * (d + 1))) * (target / 2) := by
            rw [show 2 * (d + 1) = 2 + 2 * d by omega, pow_add]; ring
  have heh1 : e (h + 1) ≤ eN + 1 := by
    have hb := he_bound (N - (h + 1)) (h + 1) rfl (by omega)
    have := pow_nonneg hr_nn (2 * (N - (h + 1)))
    have := pow_le_one₀ hr_nn hr_lt.le (n := 2 * (N - (h + 1)))
    have : target ≤ 1 := min_le_left 1 L; nlinarith
  rw [rhpgTailValCap_def]
  calc ‖Ptilde (h + 1)‖ = ‖Pstar + (Ptilde (h + 1) - Pstar)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Pstar‖ + ‖Pstar‖ * e (h + 1) := (norm_add_le _ _).trans
        (add_le_add_right (l2_opNorm_sub_dare_le_mul hP_pos) _)
    _ ≤ ‖Pstar‖ + ‖Pstar‖ * (eN + 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left heh1 (norm_nonneg _)) _
    _ = ‖Pstar‖ * (eN + 2) := by ring

/-- Horizon-uniform strong-convexity lower bound $\alpha_{\mathrm{lo}} := 2 \lambda_{\min}(R)
\lambda_{\min}(\Sigma_0) \le \alpha_h$ across all stages $h < N$. -/
noncomputable def rhpgUniformStrongConvexity {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ} (hR : R.PosDef) (hS₀ : S₀.PosDef) : ℝ :=
  2 *
    hR.isHermitian.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
    hS₀.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Definitional formula for `rhpgUniformStrongConvexity`. -/
theorem rhpgUniformStrongConvexity_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ} (hR : R.PosDef) (hS₀ : S₀.PosDef) :
    rhpgUniformStrongConvexity hR hS₀ =
      2 *
        hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        hS₀.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- Strict positivity of `rhpgUniformStrongConvexity`. -/
theorem rhpgUniformStrongConvexity_pos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ} (hR : R.PosDef) (hS₀ : S₀.PosDef) :
    0 < rhpgUniformStrongConvexity hR hS₀ :=
  mul_pos (mul_pos two_pos (eigenvalues₀_last_pos_sample hR)) (eigenvalues₀_last_pos_sample hS₀)

/-- Horizon-uniform smoothness upper bound $L_{\mathrm{hi}} := 2 (\|R\|_2 + \|B\|_2^2 \bar{P})
\lambda_{\max}(\Sigma_0) \ge L_h$ across all stages $h < N$. -/
noncomputable def rhpgUniformSmoothness {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hS₀ : S₀.PosDef) : ℝ :=
  2 * (‖R‖ + ‖B‖ ^ 2 * rhpgTailValCap Pstar QN) *
    hS₀.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional formula for `rhpgUniformSmoothness`. -/
theorem rhpgUniformSmoothness_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hS₀ : S₀.PosDef) :
    rhpgUniformSmoothness B R QN Pstar hS₀ =
      2 * (‖R‖ + ‖B‖ ^ 2 * rhpgTailValCap Pstar QN) *
        hS₀.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl

/-- Strict positivity of `rhpgUniformSmoothness`. -/
theorem rhpgUniformSmoothness_pos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef) :
    0 < rhpgUniformSmoothness B R QN Pstar hS₀ := by
  rw [rhpgUniformSmoothness_def]
  have hR_pos : 0 < ‖R‖ := by
    rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hR.posSemidef]
    exact eigenvalues₀_zero_pos_sample hR
  have hcap : 0 ≤ rhpgTailValCap Pstar QN := by
    rw [rhpgTailValCap_def]
    have : 0 ≤ rhpgNormError Pstar (QN - Pstar) := norm_nonneg _
    positivity
  exact mul_pos (mul_pos two_pos (by positivity)) (eigenvalues₀_zero_pos_sample hS₀)

/-- Horizon-uniform initial suboptimality upper bound $D_{0,\mathrm{hi}}$ across all stages
$h < N$. -/
noncomputable def rhpgUniformInitSuboptCap {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    (N : ℕ) (Kinit : ℕ → Matrix m n ℝ) : ℝ :=
  let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
  let Kstar_hi :=
    (hR.isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ *
      ‖B‖ * rhpgTailValCap Pstar QN * ‖A‖
  max (L_hi * (Fintype.card m * Fintype.card n : ℝ) *
    ((∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2) + Kstar_hi ^ 2)) 1

/-- Definitional formula for `rhpgUniformInitSuboptCap`. -/
theorem rhpgUniformInitSuboptCap_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    (N : ℕ) (Kinit : ℕ → Matrix m n ℝ) :
    rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit =
      let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
      let Kstar_hi :=
        (hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ *
          ‖B‖ * rhpgTailValCap Pstar QN * ‖A‖
      max (L_hi * (Fintype.card m * Fintype.card n : ℝ) *
        ((∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2) + Kstar_hi ^ 2)) 1 := rfl

/-- Horizon-uniform stepsize upper bound $\eta_{\max}(\varepsilon, \delta)$ (`O(ε^2)` in `ε`) for
all stages $h < N$ of Algorithm 1. -/
noncomputable def rhpgUniformMaxStepsize {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} (QN Pstar : Matrix n n ℝ) (hR : R.PosDef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (ε δ : ℝ) : ℝ :=
  let α_lo := rhpgUniformStrongConvexity hR hS₀
  let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
  let Pcap := rhpgTailValCap Pstar QN
  let M4 := ∫ ω₀, ‖Matrix.matrixFrobeniusEquiv n n
    (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
  let B_lin_hi := 4 * ((Fintype.card m * Fintype.card n : ℝ) * (‖B‖ * Pcap * ‖A‖) ^ 2) * M4
  let B_hess_hi := 4 * ((Fintype.card m * Fintype.card m : ℝ) *
    (‖R‖ + ‖B‖ ^ 2 * Pcap) ^ 2) * M4
  let Kstar_hi :=
    (hR.isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ * ‖B‖ * Pcap * ‖A‖
  let Kstar_sq_hi := (Fintype.card m * Fintype.card n : ℝ) * Kstar_hi ^ 2
  let tol := rhpgErrorTol A B R QN Pstar hR ε
  rhpgBoundMaxStepsize m n α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi tol δ

/-- Definitional formula for `rhpgUniformMaxStepsize`. -/
theorem rhpgUniformMaxStepsize_def {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} (QN Pstar : Matrix n n ℝ) (hR : R.PosDef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (ε δ : ℝ) :
    rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε δ =
      let α_lo := rhpgUniformStrongConvexity hR hS₀
      let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
      let Pcap := rhpgTailValCap Pstar QN
      let M4 := ∫ ω₀, ‖Matrix.matrixFrobeniusEquiv n n
        (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
      let B_lin_hi := 4 * ((Fintype.card m * Fintype.card n : ℝ) * (‖B‖ * Pcap * ‖A‖) ^ 2) * M4
      let B_hess_hi := 4 * ((Fintype.card m * Fintype.card m : ℝ) *
        (‖R‖ + ‖B‖ ^ 2 * Pcap) ^ 2) * M4
      let Kstar_hi :=
        (hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ * ‖B‖ * Pcap * ‖A‖
      let Kstar_sq_hi := (Fintype.card m * Fintype.card n : ℝ) * Kstar_hi ^ 2
      let tol := rhpgErrorTol A B R QN Pstar hR ε
      rhpgBoundMaxStepsize m n α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi tol δ := rfl

/-- Strict positivity of `rhpgUniformMaxStepsize`. -/
theorem rhpgUniformMaxStepsize_pos {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    (hS₀ : (vecSecondMoment ν x₀).PosDef)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    0 < rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε δ := by
  rw [rhpgUniformMaxStepsize_def]
  exact rhpgBoundMaxStepsize_pos m n (rhpgUniformStrongConvexity_pos hR hS₀)
    (rhpgUniformSmoothness_pos B QN Pstar hR hS₀)
    (rhpgErrorTol_pos A B QN hQ hR hP hdare hε) hδ

/-- Horizon-uniform inner-loop iteration threshold $T_{\mathrm{unif}}$
(`O((η α_lo)⁻¹ log(D_{0,\mathrm{hi}} / (δ_{tol}(ε)^2 α_lo δ)))`) for Algorithm 1. -/
noncomputable def rhpgUniformStageIters {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    (N : ℕ) (Kinit : ℕ → Matrix m n ℝ) (η ε δ : ℝ) : ℕ :=
  rhpgBoundStageIters (rhpgUniformStrongConvexity hR hS₀) η
    (rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit)
    (rhpgErrorTol A B R QN Pstar hR ε) δ

/-- Definitional formula for `rhpgUniformStageIters`. -/
theorem rhpgUniformStageIters_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    (N : ℕ) (Kinit : ℕ → Matrix m n ℝ) (η ε δ : ℝ) :
    rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε δ =
      rhpgBoundStageIters (rhpgUniformStrongConvexity hR hS₀) η
        (rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit)
        (rhpgErrorTol A B R QN Pstar hR ε) δ := rfl

private lemma rhpgUniformStrongConvexity_le_smoothness {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (QN Pstar : Matrix n n ℝ) (hR : R.PosDef) (hS₀ : S₀.PosDef) :
    rhpgUniformStrongConvexity hR hS₀ ≤ rhpgUniformSmoothness B R QN Pstar hS₀ := by
  rw [rhpgUniformStrongConvexity_def, rhpgUniformSmoothness_def]
  have hR_le : hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ ‖R‖ := by
    rw [Matrix.l2_opNorm_eq_eigenvalues₀_zero hR.posSemidef]
    exact hR.isHermitian.eigenvalues₀_antitone
      (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card m)) ≤
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Nat.zero_le _)
  have hcap_nn : 0 ≤ rhpgTailValCap Pstar QN := by
    rw [rhpgTailValCap_def]
    have : 0 ≤ rhpgNormError Pstar (QN - Pstar) := norm_nonneg _
    positivity
  have hS₀_min_nn : 0 ≤ hS₀.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    (eigenvalues₀_last_pos_sample hS₀).le
  have hS₀_le := hS₀.isHermitian.eigenvalues₀_antitone
    (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)) ≤
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Nat.zero_le _)
  have h1 : hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      ‖R‖ + ‖B‖ ^ 2 * rhpgTailValCap Pstar QN := by
    nlinarith [sq_nonneg ‖B‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hS₀_le hS₀_min_nn (by positivity)

/-- Logarithmic upper bound on `rhpgUniformStageIters`. -/
theorem rhpgUniformStageIters_le {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} (QN Pstar : Matrix n n ℝ) (hR : R.PosDef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) (N : ℕ) (Kinit : ℕ → Matrix m n ℝ)
    {η ε δ : ℝ} (hη : 0 < η)
    (hη_le : η ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε δ) :
    let α_lo := rhpgUniformStrongConvexity hR hS₀
    let D₀_hi := rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit
    let tol := rhpgErrorTol A B R QN Pstar hR ε
    (rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε δ : ℝ) ≤
      (2 / (η * α_lo)) * max (Real.log (2 * D₀_hi / (tol ^ 2 * α_lo / 2 * δ))) 0 + 1 := by
  intro α_lo D₀_hi tol
  have hα_pos := rhpgUniformStrongConvexity_pos hR hS₀
  have hL_pos := rhpgUniformSmoothness_pos B QN Pstar hR hS₀
  have hα_le_L := rhpgUniformStrongConvexity_le_smoothness B QN Pstar hR hS₀
  have hηL : η ≤ 1 / (2 * rhpgUniformSmoothness B R QN Pstar hS₀) := by
    rw [rhpgUniformMaxStepsize_def] at hη_le
    exact hη_le.trans (min_le_left _ _)
  have hηα : η * α_lo < 2 := by
    have h1 : η * α_lo ≤ 1 / 2 := by
      calc η * α_lo ≤ (1 / (2 * rhpgUniformSmoothness B R QN Pstar hS₀)) *
            rhpgUniformSmoothness B R QN Pstar hS₀ :=
            mul_le_mul hηL hα_le_L hα_pos.le (by positivity)
        _ = 1 / 2 := by field_simp
    linarith
  exact rhpgBoundStageIters_le hα_pos hη hηα

/-- Whenever the tail policy errors `h < s < N` satisfy the Theorem 3.2 tolerance, stage `h`'s
landscape constants satisfy all six horizon-uniform bounds. -/
theorem stage_uniform_bounds_hold {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) (x₀ : Ω₀ → n → ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {ε : ℝ} (hε : 0 < ε)
    {N h : ℕ} (hh : h < N) (Kinit : ℕ → Matrix m n ℝ) (Ktail : ℕ → Matrix m n ℝ)
    (hδ_tail : ∀ s, h < s → s < N →
      ‖rhpgPolicyError A B Q R QN N Ktail s‖ ≤ rhpgErrorTol A B R QN Pstar hR ε) :
    let S₀ := vecSecondMoment ν x₀
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS := Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ.posSemidef hR.posSemidef
        (add_sub_cancel Pstar QN ▸ hP.add hQN) N Ktail (h + 1))
    let α_lo := rhpgUniformStrongConvexity hR hS₀
    let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
    let Pcap := rhpgTailValCap Pstar QN
    let M4 := ∫ ω₀, ‖Matrix.matrixFrobeniusEquiv n n
      (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν
    let B_lin_hi := 4 * ((Fintype.card m * Fintype.card n : ℝ) * (‖B‖ * Pcap * ‖A‖) ^ 2) * M4
    let B_hess_hi := 4 * ((Fintype.card m * Fintype.card m : ℝ) *
      (‖R‖ + ‖B‖ ^ 2 * Pcap) ^ 2) * M4
    let Kstar_hi :=
      (hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ * ‖B‖ * Pcap * ‖A‖
    let Kstar_sq_hi := (Fintype.card m * Fintype.card n : ℝ) * Kstar_hi ^ 2
    let D₀_hi := rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit
    α_lo ≤ rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm ∧
    rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm ≤ L_hi ∧
    4 * ‖Matrix.matrixFrobeniusEquiv m n (Bᵀ * Pnext * A)‖ ^ 2 * M4 ≤ B_lin_hi ∧
    4 * ‖Matrix.matrixFrobeniusEquiv m m (Matrix.lqrControlHessian B R Pnext)‖ ^ 2 * M4 ≤
      B_hess_hi ∧
    ‖Matrix.matrixFrobeniusEquiv m n (rhpgOptGain A B Q R QN N Ktail h)‖ ^ 2 ≤ Kstar_sq_hi ∧
    rhpgStageCost A B Q R QN S₀ N Ktail h (Kinit h) -
      rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) ≤ D₀_hi := by
  intro S₀ Pnext hS α_lo L_hi Pcap M4 B_lin_hi B_hess_hi Kstar_hi Kstar_sq_hi D₀_hi
  have hQN_psd : QN.PosSemidef := add_sub_cancel Pstar QN ▸ hP.add hQN
  have hPnext_psd := posSemidef_rhpgLyap A B hQ.posSemidef hR.posSemidef hQN_psd N Ktail (h + 1)
  have hPnext_le : ‖Pnext‖ ≤ Pcap :=
    rhpgLyap_tail_norm_le A B hQ hR hP hdare hQN hε N Ktail hh hδ_tail
  have hBt : ‖Bᵀ‖ = ‖B‖ := by simp
  have hBPB_psd : (Bᵀ * Pnext * B).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hPnext_psd.conjTranspose_mul_mul_same B
  have hmin_le : hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (Matrix.isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    let last : Fin (Fintype.card m) :=
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hweyl := hR.isHermitian.le_eigenvalues₀_add hBPB_psd.isHermitian
      (i := last) (j := last) (k := last) (by dsimp [last]; omega)
    have hBPB_nn : 0 ≤ hBPB_psd.isHermitian.eigenvalues₀ last :=
      hBPB_psd.eigenvalues₀_nonneg last
    have heq : (hR.isHermitian.add hBPB_psd.isHermitian).eigenvalues₀ last =
        (Matrix.isHermitian_iff_isSymm.mpr hS.isHermitian.isSymm).eigenvalues₀ last := rfl
    linarith
  have hα_le : α_lo ≤ rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    dsimp only [α_lo]
    rw [rhpgUniformStrongConvexity_def, rhpgStrongConvexity_apply]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_le zero_le_two)
      (eigenvalues₀_last_pos_sample hS₀).le
  have hS_norm_le : ‖Matrix.lqrControlHessian B R Pnext‖ ≤ ‖R‖ + ‖B‖ ^ 2 * Pcap := by
    rw [Matrix.lqrControlHessian_def]
    calc ‖R + Bᵀ * Pnext * B‖ ≤ ‖R‖ + (‖Bᵀ‖ * ‖Pnext‖) * ‖B‖ :=
          (norm_add_le _ _).trans (add_le_add_right ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))) _)
      _ ≤ ‖R‖ + (‖B‖ * Pcap) * ‖B‖ := by rw [hBt]; gcongr
      _ = ‖R‖ + ‖B‖ ^ 2 * Pcap := by ring
  have hL_le : rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm ≤ L_hi := by
    dsimp only [L_hi]
    rw [rhpgSmoothness_apply, rhpgUniformSmoothness_def,
      ← Matrix.l2_opNorm_eq_eigenvalues₀_zero hS.posSemidef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_norm_le zero_le_two)
      (eigenvalues₀_zero_pos_sample hS₀).le
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun _ ↦ sq_nonneg _
  have hBPA_le : ‖Bᵀ * Pnext * A‖ ≤ ‖B‖ * Pcap * ‖A‖ := by
    calc ‖Bᵀ * Pnext * A‖ ≤ (‖Bᵀ‖ * ‖Pnext‖) * ‖A‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (‖B‖ * Pcap) * ‖A‖ := by rw [hBt]; gcongr
  have hBl : 4 * ‖Matrix.matrixFrobeniusEquiv m n (Bᵀ * Pnext * A)‖ ^ 2 * M4 ≤ B_lin_hi := by
    have hf := frob_norm_sq_le_card_mul_l2_opNorm_sq (Bᵀ * Pnext * A)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hBPA_le 2
    dsimp only [B_lin_hi]
    have h1 : ‖Matrix.matrixFrobeniusEquiv m n (Bᵀ * Pnext * A)‖ ^ 2 ≤
        (Fintype.card m * Fintype.card n : ℝ) * (‖B‖ * Pcap * ‖A‖) ^ 2 :=
      hf.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hM4_nn
  have hBh : 4 * ‖Matrix.matrixFrobeniusEquiv m m (Matrix.lqrControlHessian B R Pnext)‖ ^ 2 * M4 ≤
      B_hess_hi := by
    have hf := frob_norm_sq_le_card_mul_l2_opNorm_sq (Matrix.lqrControlHessian B R Pnext)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hS_norm_le 2
    dsimp only [B_hess_hi]
    have h1 : ‖Matrix.matrixFrobeniusEquiv m m (Matrix.lqrControlHessian B R Pnext)‖ ^ 2 ≤
        (Fintype.card m * Fintype.card m : ℝ) * (‖R‖ + ‖B‖ ^ 2 * Pcap) ^ 2 :=
      hf.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hM4_nn
  have hKstar_norm : ‖rhpgOptGain A B Q R QN N Ktail h‖ ≤ Kstar_hi := by
    rw [rhpgOptGain_apply, Matrix.lqrGain_def]
    have hSinv : ‖(Matrix.lqrControlHessian B R Pnext)⁻¹‖ ≤
        (hR.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ :=
      hS.l2_opNorm_inv_le_inv_eigenvalues₀_last.trans
        (inv_anti₀ (eigenvalues₀_last_pos_sample hR) hmin_le)
    calc ‖(Matrix.lqrControlHessian B R Pnext)⁻¹ * (Bᵀ * Pnext * A)‖
        ≤ ‖(Matrix.lqrControlHessian B R Pnext)⁻¹‖ * ‖Bᵀ * Pnext * A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (hR.isHermitian.eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ *
            (‖B‖ * Pcap * ‖A‖) :=
          mul_le_mul hSinv hBPA_le (norm_nonneg _)
            (inv_nonneg.mpr (eigenvalues₀_last_pos_sample hR).le)
      _ = Kstar_hi := by dsimp [Kstar_hi]; ring
  have hK_sq : ‖Matrix.matrixFrobeniusEquiv m n (rhpgOptGain A B Q R QN N Ktail h)‖ ^ 2 ≤
      Kstar_sq_hi := by
    have hf := frob_norm_sq_le_card_mul_l2_opNorm_sq (rhpgOptGain A B Q R QN N Ktail h)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hKstar_norm 2
    exact hf.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hD₀ : rhpgStageCost A B Q R QN S₀ N Ktail h (Kinit h) -
      rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) ≤ D₀_hi := by
    have hquad_frob := frob_sub_le_half_smooth A B hQ.posSemidef hR hQN_psd hS₀ hh Ktail (Kinit h)
    have hdiff_l2 : ‖Kinit h - rhpgOptGain A B Q R QN N Ktail h‖ ^ 2 ≤
        2 * ‖Kinit h‖ ^ 2 + 2 * Kstar_hi ^ 2 := by
      have htri : ‖Kinit h - rhpgOptGain A B Q R QN N Ktail h‖ ≤
          ‖Kinit h‖ + ‖rhpgOptGain A B Q R QN N Ktail h‖ := norm_sub_le _ _
      have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hK_le : ‖rhpgOptGain A B Q R QN N Ktail h‖ ^ 2 ≤ Kstar_hi ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hKstar_norm 2
      nlinarith [sq_nonneg (‖Kinit h‖ - ‖rhpgOptGain A B Q R QN N Ktail h‖)]
    have hdiff_frob : ‖Matrix.matrixFrobeniusEquiv m n
        (Kinit h - rhpgOptGain A B Q R QN N Ktail h)‖ ^ 2 ≤
        (Fintype.card m * Fintype.card n : ℝ) * (2 * ‖Kinit h‖ ^ 2 + 2 * Kstar_hi ^ 2) :=
      (frob_norm_sq_le_card_mul_l2_opNorm_sq _).trans
        (mul_le_mul_of_nonneg_left hdiff_l2 (by positivity))
    have hKh_sum : ‖Kinit h‖ ^ 2 ≤ ∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2 :=
      Finset.single_le_sum (fun s _ ↦ sq_nonneg (‖Kinit s‖)) (Finset.mem_range.mpr hh)
    have hL_nn : 0 ≤ rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm :=
      (rhpgSmoothness_pos hS hS₀).le
    have hcard_nn : 0 ≤ (Fintype.card m * Fintype.card n : ℝ) := by positivity
    have hsum_le : (Fintype.card m * Fintype.card n : ℝ) * (2 * ‖Kinit h‖ ^ 2 + 2 * Kstar_hi ^ 2) ≤
        (Fintype.card m * Fintype.card n : ℝ) *
          (2 * (∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2) + 2 * Kstar_hi ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hKh_sum zero_le_two) _) hcard_nn
    have hbound : rhpgStageCost A B Q R QN S₀ N Ktail h (Kinit h) -
        rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) ≤
        L_hi * (Fintype.card m * Fintype.card n : ℝ) *
          ((∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2) + Kstar_hi ^ 2) := by
      have hterm1_nn : 0 ≤ (Fintype.card m * Fintype.card n : ℝ) *
          (2 * ‖Kinit h‖ ^ 2 + 2 * Kstar_hi ^ 2) :=
        mul_nonneg hcard_nn (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (mul_nonneg zero_le_two (sq_nonneg _)))
      have hLhi_nn : 0 ≤ L_hi / 2 := div_nonneg (hL_nn.trans hL_le) zero_le_two
      calc rhpgStageCost A B Q R QN S₀ N Ktail h (Kinit h) -
            rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h)
          ≤ (rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm / 2) *
              ((Fintype.card m * Fintype.card n : ℝ) * (2 * ‖Kinit h‖ ^ 2 + 2 * Kstar_hi ^ 2)) :=
            hquad_frob.trans (mul_le_mul_of_nonneg_left hdiff_frob (by positivity))
        _ ≤ (L_hi / 2) *
              ((Fintype.card m * Fintype.card n : ℝ) *
                (2 * (∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2) + 2 * Kstar_hi ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hL_le zero_le_two) hsum_le
              hterm1_nn hLhi_nn
        _ = L_hi * (Fintype.card m * Fintype.card n : ℝ) *
              ((∑ s ∈ Finset.range N, ‖Kinit s‖ ^ 2) + Kstar_hi ^ 2) := by ring
    exact hbound.trans (le_max_left _ 1)
  exact ⟨hα_le, hL_le, hBl, hBh, hK_sq, hD₀⟩

/-- Stage-$h$ all-horizon `ℓ²` operator-norm high-probability convergence under horizon-uniform
parameter bounds, valid for every `T ≥ rhpgBoundStageIters α_lo η D₀_hi ε δ`. -/
theorem stage_prop_sample_l2_of_bounds {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {r : ℝ} (hr : r ≠ 0) (Kinit : Matrix m n ℝ)
    {α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi D₀_hi ε δ η : ℝ}
    (hα_pos : 0 < α_lo) (hL_pos : 0 < L_hi) (hD_pos : 0 < D₀_hi) (hε : 0 < ε) (hδ : 0 < δ)
    (hα_lo : α_lo ≤ rhpgStrongConvexity
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))).isHermitian.isSymm
      hS₀.isHermitian.isSymm)
    (hL_hi : rhpgSmoothness
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))).isHermitian.isSymm
      hS₀.isHermitian.isSymm ≤ L_hi)
    (hBl_hi : 4 * ‖Matrix.matrixFrobeniusEquiv m n
        (Bᵀ * rhpgLyap A B Q R QN N Ktail (h + 1) * A)‖ ^ 2 *
        ∫ ω₀, ‖Matrix.matrixFrobeniusEquiv n n
          (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν ≤ B_lin_hi)
    (hBh_hi : 4 * ‖Matrix.matrixFrobeniusEquiv m m
        (Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1)))‖ ^ 2 *
        ∫ ω₀, ‖Matrix.matrixFrobeniusEquiv n n
          (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀))‖ ^ 2 ∂ν ≤ B_hess_hi)
    (hK_hi : ‖Matrix.matrixFrobeniusEquiv m n (rhpgOptGain A B Q R QN N Ktail h)‖ ^ 2 ≤
      Kstar_sq_hi)
    (hΔ₀_hi : rhpgStageCost A B Q R QN (vecSecondMoment ν x₀) N Ktail h Kinit -
        rhpgStageCost A B Q R QN (vecSecondMoment ν x₀) N Ktail h
          (rhpgOptGain A B Q R QN N Ktail h) ≤ D₀_hi)
    (hη0 : 0 < η)
    (hη_le : η ≤ rhpgBoundMaxStepsize m n α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi ε δ)
    {T : ℕ}
    (hT_lo : rhpgBoundStageIters α_lo η D₀_hi ε δ ≤ T) :
    1 - δ ≤ (rhpgStageMeasure m n ν).real {ω |
      ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω -
        rhpgOptGain A B Q R QN N Ktail h‖ ≤ ε} := by
  have hBl' : 4 * @norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
      (Bᵀ * rhpgLyap A B Q R QN N Ktail (h + 1) * A) ^ 2 *
      ∫ ω₀, @norm (Matrix n n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)) ^ 2 ∂ν ≤ B_lin_hi := by
    simp_rw [frob_norm_eq_matrixFrobeniusEquiv]
    exact hBl_hi
  have hBh' : 4 * @norm (Matrix m m ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
      (Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1))) ^ 2 *
      ∫ ω₀, @norm (Matrix n n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)) ^ 2 ∂ν ≤ B_hess_hi := by
    simp_rw [frob_norm_eq_matrixFrobeniusEquiv]
    exact hBh_hi
  have hK' : @norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
      (rhpgOptGain A B Q R QN N Ktail h) ^ 2 ≤ Kstar_sq_hi := by
    rw [frob_norm_eq_matrixFrobeniusEquiv]
    exact hK_hi
  have hfrob := prop_sample_of_bounds_frobenius hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail hr Kinit
    hα_pos hL_pos hD_pos hε hδ hα_lo hL_hi hBl' hBh' hK' hΔ₀_hi hη0 hη_le hT_lo
  refine hfrob.trans (measureReal_mono (fun ω hω ↦ ?_) (rhpgStageMeasure_ne_top m n ν _))
  exact (l2_opNorm_le_matrixFrobeniusEquiv _).trans
    ((frob_norm_eq_matrixFrobeniusEquiv _).symm.trans_le hω)

end UniformBounds

end Papers.arxiv_2302_13144
