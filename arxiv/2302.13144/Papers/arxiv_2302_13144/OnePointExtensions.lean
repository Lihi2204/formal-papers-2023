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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.RhpgConvergence
public import Papers.arxiv_2302_13144.RhpgSampleComplexity
public import Papers.arxiv_2302_13144.SampleComplexity
public import Papers.arxiv_2302_13144.StageConvergence
public import Papers.arxiv_2302_13144.StochasticLqrFiniteHorizon
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.FirstOrder.ZerothOrderSGD
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Section 5.2 Arbitrary Deterministic `x₀` & Additive-Noise One-Point Oracle

Formalization of the arbitrary deterministic initial-state and additive-noise one-point gradient
oracle extensions of Section 5.2 (`discussion.tex` `\label{sec:extension}`) of Xiangyuan Zhang and
Tamer Başar, *"Revisiting LQR Control from the Perspective of Receding-Horizon Policy Gradient"*
(`arXiv:2302.13144`, Jan. 2024):

1. **Arbitrary Deterministic Initial State `x₀`**:
   - Rank-one second-moment identification via `Measure.dirac ()` (`vecSecondMoment_dirac_unit`,
     `rhpgStageCost_dirac_eq_sampleCost`).
   - Convexity, `rhpgSmoothness`-Lipschitz gradient, and stationary-point optimality of
     `rhpgStageCost` for arbitrary positive-semidefinite covariances `S₀.PosSemidef` including
     rank-one `Matrix.vecMulVec x₀ x₀` (`convexOn_rhpgStageCost_of_posSemidef`,
     `isSmooth_rhpgStageCost_of_posSemidef`,
     `isMinOn_rhpgStageCost_of_posSemidef_of_grad_eq_zero`).
   - Two-point spherical estimator unbiasedness and second-moment bound for arbitrary
     deterministic `x₀ : n → ℝ` (`integral_rhpgTwoPointGrad_dirac_eq_grad`,
     `integral_norm_sq_rhpgTwoPointGrad_dirac_le`).
   - End-to-end sample-complexity and closed-loop stabilization guarantees for arbitrary nonzero
     deterministic initial states in `Fin 1` (`rhpg_det_fin_one_end_to_end`,
     `rhpg_det_fin_one_end_to_end_stabilizing`).
2. **Additive-Noise Stage Subproblem & One-Point Estimator**:
   - Trajectory sample and expected additive-noise stage-$h$ LQR objectives
     (`stochasticLqrStageSampleCost`, `stochasticLqrStageCost`).
   - Exact constant-shift decomposition `stochasticLqrStageCost_eq_rhpgStageCost_add_trace`
     yielding invariance of strong convexity, smoothness, and the unique minimizer `rhpgOptGain`
     (`isStronglyConvex_stochasticLqrStageCost`, `isSmooth_stochasticLqrStageCost`,
     `stochasticLqrStageCost_eq_opt_iff`).
   - One-point spherical zeroth-order gradient estimator `rhpgOnePointGrad` and exact unbiasedness
     `integral_rhpgOnePointGrad_eq_rhpgStageGrad` for independent zero-mean noise `{w_t}`.

## Main declarations

- `Papers.arxiv_2302_13144.vecSecondMoment_dirac_unit`,
  `Papers.arxiv_2302_13144.rhpgStageCost_dirac_eq_sampleCost`,
  `Papers.arxiv_2302_13144.convexOn_rhpgStageCost_of_posSemidef`,
  `Papers.arxiv_2302_13144.isSmooth_rhpgStageCost_of_posSemidef`,
  `Papers.arxiv_2302_13144.isMinOn_rhpgStageCost_of_posSemidef_of_grad_eq_zero`,
  `Papers.arxiv_2302_13144.integral_rhpgTwoPointGrad_dirac_eq_grad`,
  `Papers.arxiv_2302_13144.integral_norm_sq_rhpgTwoPointGrad_dirac_le`,
  `Papers.arxiv_2302_13144.rhpg_det_fin_one_end_to_end`,
  `Papers.arxiv_2302_13144.rhpg_det_fin_one_end_to_end_stabilizing`.
- `Papers.arxiv_2302_13144.stochasticLqrStageSampleCost`,
  `Papers.arxiv_2302_13144.stochasticLqrStageCost`,
  `Papers.arxiv_2302_13144.stochasticLqrStageCost_eq_rhpgStageCost_add_trace`,
  `Papers.arxiv_2302_13144.isStronglyConvex_stochasticLqrStageCost`,
  `Papers.arxiv_2302_13144.isSmooth_stochasticLqrStageCost`,
  `Papers.arxiv_2302_13144.stochasticLqrStageCost_eq_opt_iff`,
  `Papers.arxiv_2302_13144.rhpgOnePointGrad`,
  `Papers.arxiv_2302_13144.integral_rhpgOnePointGrad_eq_rhpgStageGrad`.

## Source correspondence

In `discussion.tex` §5.2:
- Arbitrary deterministic `x₀` and two-point oracle: Sections 1 and 3 declarations.
- Additive-noise finite-horizon stage subproblem and one-point spherical oracle: Section 2.

## Formalization Notes

None under the repaired Theorem 3.1/3.2 conditions of Sections 3.1–3.2 (see
`README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2302_13144

/-! ### Sections 1–2: Frobenius Landscape, Deterministic `x₀` & Additive-Noise One-Point Oracle -/

section FrobeniusExtensions

open scoped Matrix.Norms.Frobenius

private noncomputable def frobLinearEquivOnePt (m n : Type*) [Fintype m] [Fintype n] :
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
        have hsm : @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
            (@instHSMul ℝ (Matrix m n ℝ)
              Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x = c • x := by
          refine ext_inner_right ℝ fun z ↦ ?_
          have hs1 := @inner_smul_left ℝ (Matrix m n ℝ) _ _ _ x z c
          have hs2 := Matrix.frobenius_inner_smul_left c x z
          rw [conj_trivial] at hs1; exact hs1.trans hs2.symm
        rw [hsm, e.map_smul])
    e.symm e.left_inv e.right_inv

/-- Borel space instance on `Matrix m n ℝ` with the scoped Frobenius topology. -/
local instance instBorelSpaceMatrixFrobeniusOnePt (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] ↦
      BorelSpace E) (E := Matrix m n ℝ) :=
  @Matrix.instBorelSpaceOfCountableOfSecondCountableTopology m n ℝ _ _ _ _ _ _

/-- Finite-dimensional real vector space instance on `Matrix m n ℝ` with the Frobenius norm. -/
local instance instFiniteDimensionalMatrixFrobeniusOnePt (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ↦
      FiniteDimensional ℝ E) (E := Matrix m n ℝ) :=
  @LinearEquiv.finiteDimensional ℝ (EuclideanSpace ℝ (m × n)) Real.instDivisionRing
    inferInstance inferInstance (Matrix m n ℝ)
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (frobLinearEquivOnePt m n).symm inferInstance

/-- Continuous `enorm` instance on `Matrix m n ℝ` with the scoped Frobenius norm. -/
noncomputable local instance instContinuousENormMatrixFrobeniusOnePt (m n : Type*)
    [Fintype m] [Fintype n] : ContinuousENorm (Matrix m n ℝ) :=
  ⟨ENNReal.continuous_coe.comp continuous_nnNorm⟩

/-- Probability-measure instance for `TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)`. -/
noncomputable local instance instIsProbSphereMatrixFrobeniusOnePt (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)) :=
  @TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (Matrix m n ℝ) _ _ _ _ _ inferInstance

/-- Deterministic Dirac initial state has rank-one second-moment matrix
`Matrix.vecMulVec x₀ x₀`. -/
theorem vecSecondMoment_dirac_unit {n : Type*} (x₀ : n → ℝ) :
    vecSecondMoment (Measure.dirac () : Measure Unit) (fun _ ↦ x₀) = Matrix.vecMulVec x₀ x₀ := by
  ext i j
  rw [vecSecondMoment_apply, integral_dirac (fun _ ↦ x₀ i * x₀ j) ()]
  rfl

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Equivalence of `rhpgStageCost` at `vecMulVec x₀ x₀` with `rhpgStageSampleCost` for arbitrary
deterministic `x₀ : n → ℝ`. -/
theorem rhpgStageCost_dirac_eq_sampleCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) (x₀ : n → ℝ) :
    rhpgStageCost A B Q R QN (vecSecondMoment (Measure.dirac () : Measure Unit) (fun _ ↦ x₀))
        N Ktail h Kh =
      rhpgStageSampleCost A B Q R QN N Ktail h Kh x₀ := by
  rw [vecSecondMoment_dirac_unit, rhpgStageSampleCost_eq_trace_vecMulVec]

/-- **Convexity of `rhpgStageCost` for ANY `PosSemidef` covariance `S₀`** (including rank-one
`Matrix.vecMulVec x₀ x₀` from arbitrary deterministic $x_0 \in \mathbb{R}^n$). -/
theorem convexOn_rhpgStageCost_of_posSemidef [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN S₀ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : S₀.PosSemidef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) :
    ConvexOn ℝ Set.univ (rhpgStageCost A B Q R QN S₀ N Ktail h) := by
  classical
  set Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef :=
    (Matrix.posDef_lqrControlHessian B hR hPnext).posSemidef
  have hcost : rhpgStageCost A B Q R QN S₀ N Ktail h =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) := funext fun Kh ↦
    rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail Kh
  rw [hcost, ← strongConvexOn_zero]
  refine strongConvexOn_frobInner_iff.mp (Optimization.strongConvexOn_quadFun _ _
    (isSymmetric_rhpgStageHessian B hR.isHermitian.isSymm hPnext.isHermitian.isSymm
      hS₀.isHermitian.isSymm) 0 fun X ↦ ?_)
  rw [zero_mul]
  have hlb := rhpgStrongConvexity_mul_norm_sq_le B hS hS₀ X
  have hsc_nn : 0 ≤ rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgStrongConvexity_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (hS.eigenvalues₀_nonneg _))
      (hS₀.eigenvalues₀_nonneg _)
  exact (mul_nonneg hsc_nn (sq_nonneg _)).trans hlb

/-- **Smoothness of `rhpgStageCost` for ANY `PosSemidef` covariance `S₀`** (including rank-one
`Matrix.vecMulVec x₀ x₀` from arbitrary deterministic $x_0 \in \mathbb{R}^n$). -/
theorem isSmooth_rhpgStageCost_of_posSemidef [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN S₀ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : S₀.PosSemidef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef :=
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))).posSemidef
    TauCeti.HasLipschitzGrad (rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm)
      (rhpgStageCost A B Q R QN S₀ N Ktail h) (rhpgStageGrad A B Q R QN S₀ N Ktail h) := by
  intro Pnext hS
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hS' : (Matrix.lqrControlHessian B R Pnext).PosSemidef := hS
  have hcost : rhpgStageCost A B Q R QN S₀ N Ktail h =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) := funext fun Kh ↦
    rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail Kh
  rw [hcost, show rhpgStageGrad A B Q R QN S₀ N Ktail h =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) from rfl]
  have hL_nn : 0 ≤ rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgSmoothness_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (hS'.eigenvalues₀_nonneg _))
      (hS₀.eigenvalues₀_nonneg _)
  have hsc_nn : 0 ≤ rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgStrongConvexity_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (hS'.eigenvalues₀_nonneg _))
      (hS₀.eigenvalues₀_nonneg _)
  have hpsd : ∀ v : Matrix m n ℝ, 0 ≤ ⟪v, rhpgStageHessian B R Pnext S₀ v⟫_ℝ := fun v ↦
    (mul_nonneg hsc_nn (sq_nonneg _)).trans (rhpgStrongConvexity_mul_norm_sq_le B hS' hS₀ v)
  exact Optimization.hasLipschitzGrad_quadFun _ _
    (isSymmetric_rhpgStageHessian B hR.isHermitian.isSymm hPnext.isHermitian.isSymm
      hS₀.isHermitian.isSymm) hL_nn hpsd (inner_rhpgStageHessian_le_rhpgSmoothness B hS' hS₀)

/-- Every stationary point of `rhpgStageCost` for `S₀.PosSemidef` is a global minimizer. -/
theorem isMinOn_rhpgStageCost_of_posSemidef_of_grad_eq_zero [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN S₀ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : S₀.PosSemidef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {Kh : Matrix m n ℝ} (hgrad : rhpgStageGrad A B Q R QN S₀ N Ktail h Kh = 0) :
    IsMinOn (rhpgStageCost A B Q R QN S₀ N Ktail h) Set.univ Kh := by
  classical
  intro K' _
  set Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef :=
    (Matrix.posDef_lqrControlHessian B hR hPnext).posSemidef
  have htay := Optimization.quadFun_eq_taylor (c := rhpgStageConst A Q Pnext S₀)
    (b := rhpgStageLin A B Pnext S₀)
    (isSymmetric_rhpgStageHessian B hR.isHermitian.isSymm hPnext.isHermitian.isSymm
      hS₀.isHermitian.isSymm) Kh K'
  rw [← rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail K',
    ← rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail Kh,
    show Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) Kh =
      rhpgStageGrad A B Q R QN S₀ N Ktail h Kh from rfl,
    hgrad, inner_zero_left, add_zero] at htay
  have hsc_nn : 0 ≤ rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgStrongConvexity_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (hS.eigenvalues₀_nonneg _))
      (hS₀.eigenvalues₀_nonneg _)
  have hpsd : 0 ≤ ⟪K' - Kh, rhpgStageHessian B R Pnext S₀ (K' - Kh)⟫_ℝ :=
    (mul_nonneg hsc_nn (sq_nonneg _)).trans
      (rhpgStrongConvexity_mul_norm_sq_le B hS hS₀ (K' - Kh))
  dsimp only [Pnext] at hpsd
  change rhpgStageCost A B Q R QN S₀ N Ktail h Kh ≤ rhpgStageCost A B Q R QN S₀ N Ktail h K'
  rw [htay]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hpsd)

/-- Exact unbiasedness of the two-point spherical gradient estimator for an arbitrary deterministic
initial vector `x₀ : n → ℝ` (`discussion.tex` §5.2). -/
theorem integral_rhpgTwoPointGrad_dirac_eq_grad [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (Kh : Matrix m n ℝ) (x₀ : n → ℝ) :
    ∫ p, rhpgTwoPointGrad A B Q R QN N Ktail h r (fun _ : Unit ↦ x₀) Kh p
        ∂(rhpgStepMeasure m n (Measure.dirac () : Measure Unit)) =
      rhpgStageGrad A B Q R QN (Matrix.vecMulVec x₀ x₀) N Ktail h Kh := by
  have hx₀ : ∀ i : n, MemLp (fun _ : Unit ↦ x₀ i) 2 (Measure.dirac ()) := fun i ↦
    MemLp.of_bound measurable_const.aestronglyMeasurable |x₀ i| (ae_of_all _ fun _ ↦ le_rfl)
  rw [← vecSecondMoment_dirac_unit x₀, rhpgStepMeasure_def]
  exact integral_rhpgTwoPointGrad_eq_rhpgStageGrad hx₀ A B hQ hR hQN hh Ktail hr Kh

/-- Second-moment bound of the two-point estimator for an arbitrary deterministic `x₀ : n → ℝ`. -/
theorem integral_norm_sq_rhpgTwoPointGrad_dirac_le [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (Kh : Matrix m n ℝ) (x₀ : n → ℝ) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let Sω := Matrix.vecMulVec x₀ x₀
    ∫ p, ‖rhpgTwoPointGrad A B Q R QN N Ktail h r (fun _ : Unit ↦ x₀) Kh p‖ ^ 2
        ∂(rhpgStepMeasure m n (Measure.dirac () : Measure Unit)) ≤
      2 * (Fintype.card m * Fintype.card n : ℝ) *
        (4 * ‖Bᵀ * Pnext * A‖ ^ 2 * ‖Sω‖ ^ 2 +
          4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 * ‖Sω‖ ^ 2 * ‖Kh‖ ^ 2) := by
  have hx₀ : ∀ i : n, MemLp (fun _ : Unit ↦ x₀ i) 4 (Measure.dirac ()) := fun i ↦
    MemLp.of_bound measurable_const.aestronglyMeasurable |x₀ i| (ae_of_all _ fun _ ↦ le_rfl)
  have hm := integral_norm_sq_rhpgTwoPointGrad_le hx₀ A B hQ hR hQN hh Ktail hr Kh
  simpa only [rhpgStepMeasure_def, integral_dirac, probReal_univ, one_smul] using hm

/-! #### Additive-Noise Finite-Horizon Stage Subproblem & One-Point Estimator (§5.2) -/

/-- Single-trajectory noisy stage-$h$ LQR cost from state `x₀` and disturbance path `w`. -/
def stochasticLqrStageSampleCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) : ℝ :=
  let Ksub : ℕ → Matrix m n ℝ := fun s ↦ if s = 0 then Kh else Ktail (h + s)
  (∑ s ∈ Finset.range (N - h),
      noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) s () ⬝ᵥ
        ((Q + (Ksub s)ᵀ * R * Ksub s) *ᵥ
          noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) s ())) +
    noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) (N - h) () ⬝ᵥ
      (QN *ᵥ noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) (N - h) ())

/-- Definitional formula for `stochasticLqrStageSampleCost`. -/
theorem stochasticLqrStageSampleCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    stochasticLqrStageSampleCost A B Q R QN N Ktail h Kh x₀ w =
      let Ksub : ℕ → Matrix m n ℝ := fun s ↦ if s = 0 then Kh else Ktail (h + s)
      (∑ s ∈ Finset.range (N - h),
          noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) s () ⬝ᵥ
            ((Q + (Ksub s)ᵀ * R * Ksub s) *ᵥ
              noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) s ())) +
        noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) (N - h) () ⬝ᵥ
          (QN *ᵥ
            noisyClosedLoopStateTV A B Ksub (fun _ : Unit ↦ x₀) (fun s _ ↦ w s) (N - h) ()) :=
  rfl

/-- Expected additive-noise stage-$h$ RHPG subproblem cost `stochasticLqrStageCost`. -/
noncomputable def stochasticLqrStageCost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℝ :=
  stochasticLqrFiniteHorizonCost μ A B Q R QN (N - h)
    (fun s ↦ if s = 0 then Kh else Ktail (h + s)) x₀ w

/-- Definitional formula for `stochasticLqrStageCost`. -/
theorem stochasticLqrStageCost_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) :
    stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w =
      stochasticLqrFiniteHorizonCost μ A B Q R QN (N - h)
        (fun s ↦ if s = 0 then Kh else Ktail (h + s)) x₀ w := rfl

private lemma rhpgLyap_stage_sub_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) (s : ℕ) :
    rhpgLyap A B Q R QN (N - h) (fun t ↦ if t = 0 then Kh else Ktail (h + t)) (s + 1) =
      rhpgLyap A B Q R QN N Ktail (h + 1 + s) := by
  by_cases hs : s + 1 ≤ N - h
  · rw [rhpgLyap_apply, rhpgLyap_apply]
    have hback : ∀ d ≤ N - h - (s + 1),
        rhpgLyapBack A B Q R QN (N - h) (fun t ↦ if t = 0 then Kh else Ktail (h + t)) d =
          rhpgLyapBack A B Q R QN N Ktail d := fun d hd ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [rhpgLyapBack_succ, rhpgLyapBack_succ, ih (Nat.le_of_succ_le hd)]
        have hne : N - h - (d + 1) ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        congr 2; omega
    rw [show N - (h + 1 + s) = N - h - (s + 1) by omega]
    exact hback _ le_rfl
  · have hge1 : N - h ≤ s + 1 := Nat.le_of_not_ge hs
    have hge2 : N ≤ h + 1 + s := by omega
    rw [rhpgLyap_of_le A B Q R QN hge1, rhpgLyap_of_le A B Q R QN hge2]

/-- **Constant-shift identity for additive-noise stage subproblems (`discussion.tex` §5.2)**:
for independent zero-mean noise $\{w_s\}$, the noisy stage-$h$ objective equals `rhpgStageCost`
plus a noise trace constant independent of $K_h$. -/
theorem stochasticLqrStageCost_eq_rhpgStageCost_add_trace {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w =
      rhpgStageCost A B Q R QN (vecSecondMoment μ x₀) N Ktail h Kh +
        ∑ s ∈ Finset.range (N - h),
          (rhpgLyap A B Q R QN N Ktail (h + 1 + s) * vecSecondMoment μ (w s)).trace := by
  rw [stochasticLqrStageCost_def, stochasticLqrFiniteHorizonCost_eq_finiteLqrCost_add_trace
    μ A B Q R QN (N - h) _ x₀ w hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep, ← rhpgStageCost_apply]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [rhpgLyap_stage_sub_succ]

/-- Strong convexity carryover to `stochasticLqrStageCost` (`discussion.tex` §5.2). -/
theorem isStronglyConvex_stochasticLqrStageCost [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ)
    (hS₀ : (vecSecondMoment μ x₀).PosDef) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS : (Matrix.lqrControlHessian B R Pnext).PosDef :=
      Matrix.posDef_lqrControlHessian B hR (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail _)
    StrongConvexOn Set.univ
      (rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm)
      (fun Kh ↦ stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w) := by
  intro Pnext hS
  have heq : (fun Kh ↦ stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w) =
      fun Kh ↦ rhpgStageCost A B Q R QN (vecSecondMoment μ x₀) N Ktail h Kh +
        ∑ s ∈ Finset.range (N - h),
          (rhpgLyap A B Q R QN N Ktail (h + 1 + s) * vecSecondMoment μ (w s)).trace :=
    funext fun Kh ↦ stochasticLqrStageCost_eq_rhpgStageCost_add_trace μ A B Q R QN N Ktail h Kh
      x₀ w hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep
  rw [heq]
  have hsc := isStronglyConvex_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  refine ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy := hsc.2 hx hy ha hb hab
  set c := ∑ s ∈ Finset.range (N - h),
    (rhpgLyap A B Q R QN N Ktail (h + 1 + s) * vecSecondMoment μ (w s)).trace
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hxy ⊢
  linarith

/-- Smoothness carryover to `stochasticLqrStageCost` (`discussion.tex` §5.2). -/
theorem isSmooth_stochasticLqrStageCost [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ)
    (hS₀ : (vecSecondMoment μ x₀).PosDef) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef :=
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail _)).posSemidef
    TauCeti.HasLipschitzGrad (rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm)
      (fun Kh ↦ stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w)
      (rhpgStageGrad A B Q R QN (vecSecondMoment μ x₀) N Ktail h) := by
  intro Pnext hS
  set S₀ := vecSecondMoment μ x₀
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hS' : (Matrix.lqrControlHessian B R Pnext).PosSemidef := hS
  set C_noise : ℝ := ∑ s ∈ Finset.range (N - h),
    (rhpgLyap A B Q R QN N Ktail (h + 1 + s) * vecSecondMoment μ (w s)).trace
  have hcost : (fun Kh ↦ stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w) =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀ + C_noise)
        (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) := funext fun Kh ↦ by
    rw [stochasticLqrStageCost_eq_rhpgStageCost_add_trace μ A B Q R QN N Ktail h Kh
        x₀ w hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep,
      rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
        hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail Kh,
      Optimization.quadFun_apply, Optimization.quadFun_apply]
    ring
  rw [hcost, show rhpgStageGrad A B Q R QN S₀ N Ktail h =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) from rfl]
  have hL_nn : 0 ≤ rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgSmoothness_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (hS'.eigenvalues₀_nonneg _))
      (hS₀.posSemidef.eigenvalues₀_nonneg _)
  have hsc_nn : 0 ≤ rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgStrongConvexity_apply]
    exact mul_nonneg (mul_nonneg zero_le_two (hS'.eigenvalues₀_nonneg _))
      (hS₀.posSemidef.eigenvalues₀_nonneg _)
  have hpsd : ∀ v : Matrix m n ℝ, 0 ≤ ⟪v, rhpgStageHessian B R Pnext S₀ v⟫_ℝ := fun v ↦
    (mul_nonneg hsc_nn (sq_nonneg _)).trans
      (rhpgStrongConvexity_mul_norm_sq_le B hS' hS₀.posSemidef v)
  exact Optimization.hasLipschitzGrad_quadFun _ _
    (isSymmetric_rhpgStageHessian B hR.isHermitian.isSymm hPnext.isHermitian.isSymm
      hS₀.isHermitian.isSymm) hL_nn hpsd
    (inner_rhpgStageHessian_le_rhpgSmoothness B hS' hS₀.posSemidef)

/-- **Unique global minimizer of `stochasticLqrStageCost` (`discussion.tex` §5.2)**: equals
`rhpgOptGain A B Q R QN N Ktail h`. -/
theorem stochasticLqrStageCost_eq_opt_iff [DecidableEq m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    {x₀ : Ω → n → ℝ} (hS₀ : (vecSecondMoment μ x₀).PosDef) {N h : ℕ} (hh : h < N)
    (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    stochasticLqrStageCost μ A B Q R QN N Ktail h Kh x₀ w =
        stochasticLqrStageCost μ A B Q R QN N Ktail h (rhpgOptGain A B Q R QN N Ktail h) x₀ w ↔
      Kh = rhpgOptGain A B Q R QN N Ktail h := by
  classical
  rw [stochasticLqrStageCost_eq_rhpgStageCost_add_trace μ A B Q R QN N Ktail h Kh x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep,
    stochasticLqrStageCost_eq_rhpgStageCost_add_trace μ A B Q R QN N Ktail h _ x₀ w
      hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep,
    add_left_inj]
  exact rhpgStageCost_eq_opt_iff A B hQ hR hQN hS₀ hh Ktail Kh

/-- **One-point zeroth-order spherical policy-gradient estimator (`discussion.tex` §5.2)** for
additive-noise stochastic LQR:
$g^{(1)}(K_h; U, x_0, w) := \frac{mn}{r_h} J_h^{\mathrm{noisy}}(K_h + r_h U; x_0, w)\, U$. -/
noncomputable def rhpgOnePointGrad {Ω : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (r : ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (Kh : Matrix m n ℝ) (p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω) : Matrix m n ℝ :=
  (((Fintype.card m * Fintype.card n : ℕ) : ℝ) / r *
    stochasticLqrStageSampleCost A B Q R QN N Ktail h (Kh + r • (p.1 : Matrix m n ℝ))
      (x₀ p.2) (fun s ↦ w s p.2)) • (p.1 : Matrix m n ℝ)

/-- Definitional formula for `rhpgOnePointGrad`. -/
theorem rhpgOnePointGrad_def {Ω : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (r : ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (Kh : Matrix m n ℝ) (p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω) :
    rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh p =
      (((Fintype.card m * Fintype.card n : ℕ) : ℝ) / r *
        stochasticLqrStageSampleCost A B Q R QN N Ktail h (Kh + r • (p.1 : Matrix m n ℝ))
          (x₀ p.2) (fun s ↦ w s p.2)) • (p.1 : Matrix m n ℝ) := rfl

private lemma noisyClosedLoopStateTV_eval_path {Ω : Type*} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (s : ℕ) (ω : Ω) :
    noisyClosedLoopStateTV A B K (fun _ : Unit ↦ x₀ ω) (fun t _ ↦ w t ω) s () =
      noisyClosedLoopStateTV A B K x₀ w s ω := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [noisyClosedLoopStateTV_succ, ih]

private lemma stochasticLqrStageSampleCost_eq_quad_sum {Ω : Type*}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (Kh : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    stochasticLqrStageSampleCost A B Q R QN N Ktail h Kh (x₀ ω) (fun s ↦ w s ω) =
      (∑ s ∈ Finset.range (N - h),
          noisyClosedLoopStateTV A B (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x₀ w s ω ⬝ᵥ
            ((Q + (if s = 0 then Kh else Ktail (h + s))ᵀ * R *
                (if s = 0 then Kh else Ktail (h + s))) *ᵥ
              noisyClosedLoopStateTV A B
                (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x₀ w s ω)) +
        noisyClosedLoopStateTV A B (fun t ↦ if t = 0 then Kh else Ktail (h + t))
            x₀ w (N - h) ω ⬝ᵥ
          (QN *ᵥ noisyClosedLoopStateTV A B
            (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x₀ w (N - h) ω) := by
  rw [stochasticLqrStageSampleCost_def]
  simp_rw [noisyClosedLoopStateTV_eval_path]

private lemma frobenius_mulVec_dotProduct_le (M : Matrix n n ℝ) (v : n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have hc : ∀ i : n, ((M *ᵥ v) i) ^ 2 ≤ (∑ j : n, M i j ^ 2) * (v ⬝ᵥ v) := fun i ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) v
    simpa only [Matrix.mulVec, dotProduct, ← sq] using h1
  have hsum : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ (∑ i : n, ∑ j : n, M i j ^ 2) * (v ⬝ᵥ v) := by
    calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ i : n, ((M *ᵥ v) i) ^ 2 := by simp only [dotProduct, ← sq]
      _ ≤ ∑ i : n, (∑ j : n, M i j ^ 2) * (v ⬝ᵥ v) := Finset.sum_le_sum fun i _ ↦ hc i
      _ = (∑ i : n, ∑ j : n, M i j ^ 2) * (v ⬝ᵥ v) := by rw [Finset.sum_mul]
  have hfrob : ∑ i : n, ∑ j : n, M i j ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hfrob] at hsum

private lemma frobenius_abs_dotProduct_mulVec_le (M : Matrix n n ℝ) (v : n → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * (v ⬝ᵥ v) := by
  have hcs : |v ⬝ᵥ (M *ᵥ v)| ≤ √(v ⬝ᵥ v) * √((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
    have h := abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 (M *ᵥ v))
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm,
      EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, ← sq] using h
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnorm : √((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ ‖M‖ * √(v ⬝ᵥ v) := by
    have hsq : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ (‖M‖ * √(v ⬝ᵥ v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hvv]; exact frobenius_mulVec_dotProduct_le M v
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  calc |v ⬝ᵥ (M *ᵥ v)| ≤ √(v ⬝ᵥ v) * (‖M‖ * √(v ⬝ᵥ v)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    _ = ‖M‖ * (√(v ⬝ᵥ v) * √(v ⬝ᵥ v)) := by ring
    _ = ‖M‖ * (v ⬝ᵥ v) := by rw [Real.mul_self_sqrt hvv]

private lemma integrable_noisyClosedLoopStateTV_quad_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh₀ : Matrix m n ℝ) (r : ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀ : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ) :
    ∀ s : ℕ, ∃ g : Ω → ℝ, Integrable g μ ∧
      ∀ (u : Metric.sphere (0 : Matrix m n ℝ) 1) (ω : Ω),
        let Ksub := fun t ↦ if t = 0 then Kh₀ + r • (u : Matrix m n ℝ) else Ktail (h + t)
        noisyClosedLoopStateTV A B Ksub x₀ w s ω ⬝ᵥ
            noisyClosedLoopStateTV A B Ksub x₀ w s ω ≤ g ω := by
  intro s
  induction s with
  | zero =>
    refine ⟨fun ω ↦ x₀ ω ⬝ᵥ x₀ ω, ?_, fun u ω ↦ by simp [noisyClosedLoopStateTV_zero]⟩
    simpa only [dotProduct, Pi.mul_apply] using
      integrable_finsetSum Finset.univ fun i _ ↦ (hx₀ i).integrable_mul (hx₀ i)
  | succ s ih =>
    obtain ⟨g_prev, hg_prev_int, hg_prev_bd⟩ := ih
    let M₁ := A - B * Kh₀
    let C_s : ℝ := if s = 0 then 2 * (‖M₁‖ + |r| * ‖B‖) ^ 2 else 2 * ‖A - B * Ktail (h + s)‖ ^ 2
    have hw_int : Integrable (fun ω ↦ 2 * (w s ω ⬝ᵥ w s ω)) μ := by
      simpa only [dotProduct, Pi.mul_apply] using
        (integrable_finsetSum Finset.univ fun i _ ↦ (hw s i).integrable_mul (hw s i)).const_mul 2
    refine ⟨fun ω ↦ C_s * g_prev ω + 2 * (w s ω ⬝ᵥ w s ω),
      (hg_prev_int.const_mul C_s).add hw_int, fun u ω ↦ ?_⟩
    set Ksub := fun t ↦ if t = 0 then Kh₀ + r • (u : Matrix m n ℝ) else Ktail (h + t)
    set xs := noisyClosedLoopStateTV A B Ksub x₀ w s ω
    have hu_norm : ‖(u : Matrix m n ℝ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hM_norm : ‖A - B * Ksub s‖ ^ 2 ≤ C_s / 2 := by
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte, Ksub, C_s]
        have heq : A - B * (Kh₀ + r • (u : Matrix m n ℝ)) = M₁ - r • (B * (u : Matrix m n ℝ)) := by
          dsimp [M₁]; rw [Matrix.mul_add, Matrix.mul_smul, sub_add_eq_sub_sub]
        have htri : ‖A - B * (Kh₀ + r • (u : Matrix m n ℝ))‖ ≤ ‖M₁‖ + |r| * ‖B‖ := by
          rw [heq]
          calc ‖M₁ - r • (B * (u : Matrix m n ℝ))‖
              ≤ ‖M₁‖ + ‖r • (B * (u : Matrix m n ℝ))‖ := norm_sub_le _ _
            _ = ‖M₁‖ + |r| * ‖B * (u : Matrix m n ℝ)‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖M₁‖ + |r| * (‖B‖ * ‖(u : Matrix m n ℝ)‖) := by
                gcongr; exact Matrix.frobenius_norm_mul _ _
            _ = ‖M₁‖ + |r| * ‖B‖ := by rw [hu_norm, mul_one]
        calc ‖A - B * (Kh₀ + r • (u : Matrix m n ℝ))‖ ^ 2 ≤ (‖M₁‖ + |r| * ‖B‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ = 2 * (‖M₁‖ + |r| * ‖B‖) ^ 2 / 2 := by ring
      · simp only [hs0, ↓reduceIte, Ksub, C_s]; linarith
    have hMxs : ((A - B * Ksub s) *ᵥ xs) ⬝ᵥ ((A - B * Ksub s) *ᵥ xs) ≤
        (C_s / 2) * (xs ⬝ᵥ xs) :=
      (frobenius_mulVec_dotProduct_le (A - B * Ksub s) xs).trans
        (mul_le_mul_of_nonneg_right hM_norm (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    have hadd_sq : ((A - B * Ksub s) *ᵥ xs + w s ω) ⬝ᵥ ((A - B * Ksub s) *ᵥ xs + w s ω) ≤
        2 * (((A - B * Ksub s) *ᵥ xs) ⬝ᵥ ((A - B * Ksub s) *ᵥ xs)) +
          2 * (w s ω ⬝ᵥ w s ω) := by
      simp only [dotProduct, Pi.add_apply]
      have hsum : ∑ i : n, (((A - B * Ksub s) *ᵥ xs) i + w s ω i) *
            (((A - B * Ksub s) *ᵥ xs) i + w s ω i) ≤
          ∑ i : n, (2 * (((A - B * Ksub s) *ᵥ xs) i * ((A - B * Ksub s) *ᵥ xs) i) +
            2 * (w s ω i * w s ω i)) :=
        Finset.sum_le_sum fun i _ ↦ by
          nlinarith [sq_nonneg (((A - B * Ksub s) *ᵥ xs) i - w s ω i)]
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
    have hC_nn : 0 ≤ C_s := by dsimp [C_s]; split_ifs <;> positivity
    change noisyClosedLoopStateTV A B Ksub x₀ w (s + 1) ω ⬝ᵥ
      noisyClosedLoopStateTV A B Ksub x₀ w (s + 1) ω ≤ C_s * g_prev ω + 2 * (w s ω ⬝ᵥ w s ω)
    rw [noisyClosedLoopStateTV_succ]
    calc ((A - B * Ksub s) *ᵥ xs + w s ω) ⬝ᵥ ((A - B * Ksub s) *ᵥ xs + w s ω)
        ≤ 2 * (((A - B * Ksub s) *ᵥ xs) ⬝ᵥ ((A - B * Ksub s) *ᵥ xs)) +
            2 * (w s ω ⬝ᵥ w s ω) := hadd_sq
      _ ≤ 2 * ((C_s / 2) * (xs ⬝ᵥ xs)) + 2 * (w s ω ⬝ᵥ w s ω) := by gcongr
      _ = C_s * (xs ⬝ᵥ xs) + 2 * (w s ω ⬝ᵥ w s ω) := by ring
      _ ≤ C_s * g_prev ω + 2 * (w s ω ⬝ᵥ w s ω) := by gcongr; exact hg_prev_bd u ω

private lemma measurable_matrix_add_onept {p q α : Type*} [MeasurableSpace α]
    {f g : α → Matrix p q ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a + g a) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).add
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg))

private lemma measurable_matrix_sub_onept {p q α : Type*} [MeasurableSpace α]
    {f g : α → Matrix p q ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - g a) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg))

private lemma measurable_matrix_mul_onept {p q s α : Type*} [Fintype q] [MeasurableSpace α]
    {f : α → Matrix p q ℝ} {g : α → Matrix q s ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a * g a) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

private lemma measurable_matrix_transpose_onept {p q α : Type*} [MeasurableSpace α]
    {f : α → Matrix p q ℝ} (hf : Measurable f) : Measurable (fun a ↦ (f a)ᵀ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

private lemma measurable_sphere_add_smul {α : Type*} [MeasurableSpace α]
    (Kh : Matrix m n ℝ) (r : ℝ)
    {φ : α → Metric.sphere (0 : Matrix m n ℝ) 1} (hφ : Measurable φ) :
    Measurable (fun a ↦ Kh + r • (φ a : Matrix m n ℝ)) := by
  have hu : Measurable (fun a ↦ (φ a : Matrix m n ℝ)) :=
    continuous_subtype_val.measurable.comp hφ
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact measurable_const.add (measurable_const.mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hu)))

private lemma measurable_noisyClosedLoopStateTV_sphere {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (Kh : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (s : ℕ) :
    Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦
      noisyClosedLoopStateTV A B
        (fun t ↦ if t = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + t))
        x₀ w s p.2) := by
  have hKu_meas := measurable_sphere_add_smul Kh r
    (measurable_fst : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦ p.1))
  induction s with
  | zero => exact hx₀_meas.comp measurable_snd
  | succ s ih =>
    refine Measurable.of_eval fun i ↦ ?_
    simp only [noisyClosedLoopStateTV_succ, Matrix.mulVec, dotProduct, Pi.add_apply]
    refine (Finset.measurable_sum _ fun j _ ↦ ?_).add
      ((measurable_pi_apply i).comp ((hw_meas s).comp measurable_snd))
    have hM_meas : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦
        A - B * (if s = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + s))) := by
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte]
        exact measurable_matrix_sub_onept measurable_const
          (measurable_matrix_mul_onept measurable_const hKu_meas)
      · simp only [hs0, ↓reduceIte]; exact measurable_const
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM_meas)).mul
      ((measurable_pi_apply j).comp ih)

private lemma stronglyMeasurable_rhpgOnePointGrad {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (Kh : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) :
    StronglyMeasurable (rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh) := by
  have hu_meas : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦
      (p.1 : Matrix m n ℝ)) := continuous_subtype_val.measurable.comp measurable_fst
  have hKu_meas := measurable_sphere_add_smul Kh r
    (measurable_fst : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦ p.1))
  have hcost_meas : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦
      stochasticLqrStageSampleCost A B Q R QN N Ktail h (Kh + r • (p.1 : Matrix m n ℝ))
        (x₀ p.2) (fun s ↦ w s p.2)) := by
    simp_rw [stochasticLqrStageSampleCost_eq_quad_sum]
    refine Measurable.add (Finset.measurable_sum _ fun s _ ↦ ?_) ?_
    · have hxs := measurable_noisyClosedLoopStateTV_sphere A B Ktail h r Kh x₀ w hx₀_meas hw_meas s
      have hK_s : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦
          if s = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + s)) := by
        by_cases hs0 : s = 0
        · simp only [hs0, ↓reduceIte]; exact hKu_meas
        · simp only [hs0, ↓reduceIte]; exact measurable_const
      have hM_meas : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω ↦
          Q + (if s = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + s))ᵀ * R *
            (if s = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + s))) :=
        measurable_matrix_add_onept measurable_const (measurable_matrix_mul_onept
          (measurable_matrix_mul_onept (measurable_matrix_transpose_onept hK_s) measurable_const)
          hK_s)
      refine Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hxs).mul ?_
      exact Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM_meas)).mul
          ((measurable_pi_apply j).comp hxs)
    · have hxN :=
        measurable_noisyClosedLoopStateTV_sphere A B Ktail h r Kh x₀ w hx₀_meas hw_meas (N - h)
      exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hxN).mul
        (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp hxN))
  have hm : Measurable (rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [rhpgOnePointGrad_def, Matrix.smul_apply, smul_eq_mul]
    exact (measurable_const.mul hcost_meas).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hu_meas))
  exact hm.stronglyMeasurable

private lemma integrable_noisyStageQuad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (Kh : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (u : Metric.sphere (0 : Matrix m n ℝ) 1) (M : Matrix n n ℝ) (s : ℕ) :
    Integrable (fun ω ↦
      noisyClosedLoopStateTV A B
          (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t)) x₀ w s ω ⬝ᵥ
        (M *ᵥ noisyClosedLoopStateTV A B
          (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t))
          x₀ w s ω)) μ := by
  obtain ⟨g, hg_int, hg_bd⟩ :=
    integrable_noisyClosedLoopStateTV_quad_bound A B Ktail h Kh r x₀ w hx₀_lp hw_lp s
  have hm : Measurable (fun ω : Ω ↦ noisyClosedLoopStateTV A B
      (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t)) x₀ w s ω) :=
    (measurable_noisyClosedLoopStateTV_sphere A B Ktail h r Kh x₀ w hx₀_meas hw_meas s).comp
      (measurable_const.prodMk measurable_id)
  have hmeas : AEStronglyMeasurable (fun ω ↦
      noisyClosedLoopStateTV A B
          (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t)) x₀ w s ω ⬝ᵥ
        (M *ᵥ noisyClosedLoopStateTV A B
          (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t))
          x₀ w s ω)) μ :=
    (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hm).mul
      (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hm))).aestronglyMeasurable
  exact (hg_int.const_mul ‖M‖).mono' hmeas (ae_of_all _ fun ω ↦ by
    simpa only [Real.norm_eq_abs] using
      (frobenius_abs_dotProduct_mulVec_le M _).trans
        (mul_le_mul_of_nonneg_left (hg_bd u ω) (norm_nonneg _)))

private lemma integrable_rhpgOnePointGrad
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (Kh : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ) :
    Integrable (rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh)
      ((TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod μ) := by
  let μs := TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)
  have hmeas :=
    stronglyMeasurable_rhpgOnePointGrad A B Q R QN N Ktail h r Kh x₀ w hx₀_meas hw_meas
  choose gs hgs_int hgs_bd using
    integrable_noisyClosedLoopStateTV_quad_bound A B Ktail h Kh r x₀ w hx₀_lp hw_lp
  let c0 : ℝ := ‖Q‖ + (‖Kh‖ + |r|) ^ 2 * ‖R‖
  let cM : ℕ → ℝ := fun s ↦ if s = 0 then c0 else ‖Q + (Ktail (h + s))ᵀ * R * Ktail (h + s)‖
  let dom : Ω → ℝ := fun ω ↦
    |(Fintype.card m * Fintype.card n : ℕ) / r| *
      ((∑ s ∈ Finset.range (N - h), cM s * gs s ω) + ‖QN‖ * gs (N - h) ω)
  have hdom_int : Integrable dom μ :=
    ((integrable_finsetSum _ fun s _ ↦ (hgs_int s).const_mul (cM s)).add
      ((hgs_int (N - h)).const_mul ‖QN‖)).const_mul _
  refine (hdom_int.comp_snd μs).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [rhpgOnePointGrad_def, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.1.2,
    mul_one, abs_mul, stochasticLqrStageSampleCost_eq_quad_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hM_le : ∀ s : ℕ, ‖Q + (if s = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + s))ᵀ *
      R * (if s = 0 then Kh + r • (p.1 : Matrix m n ℝ) else Ktail (h + s))‖ ≤ cM s := by
    intro s
    by_cases hs0 : s = 0
    · simp only [hs0, ↓reduceIte, cM, c0]
      set K' := Kh + r • (p.1 : Matrix m n ℝ)
      have hK'_le : ‖K'‖ ≤ ‖Kh‖ + |r| := by
        calc ‖Kh + r • (p.1 : Matrix m n ℝ)‖
            ≤ ‖Kh‖ + ‖r • (p.1 : Matrix m n ℝ)‖ := norm_add_le _ _
          _ = ‖Kh‖ + |r| := by
              rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      have hKt_norm : ‖K'ᵀ‖ = ‖K'‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          ← Real.sqrt_sq (norm_nonneg K'ᴴ), ← Real.sqrt_sq (norm_nonneg K'),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Matrix.conjTranspose_apply, star_trivial]
        rw [Finset.sum_comm]
      calc ‖Q + K'ᵀ * R * K'‖ ≤ ‖Q‖ + ‖K'ᵀ * R * K'‖ := norm_add_le _ _
        _ ≤ ‖Q‖ + ‖K'ᵀ‖ * ‖R‖ * ‖K'‖ := by
            gcongr; exact (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ = ‖Q‖ + ‖K'‖ ^ 2 * ‖R‖ := by rw [hKt_norm]; ring
        _ ≤ ‖Q‖ + (‖Kh‖ + |r|) ^ 2 * ‖R‖ := by gcongr
    · simp only [hs0, ↓reduceIte, cM]; exact le_rfl
  calc |∑ s ∈ Finset.range (N - h),
          noisyClosedLoopStateTV A B (fun t ↦ if t = 0 then Kh + r • (p.1 : Matrix m n ℝ)
            else Ktail (h + t)) x₀ w s p.2 ⬝ᵥ _ + _|
      ≤ (∑ s ∈ Finset.range (N - h),
          |noisyClosedLoopStateTV A B (fun t ↦ if t = 0 then Kh + r • (p.1 : Matrix m n ℝ)
            else Ktail (h + t)) x₀ w s p.2 ⬝ᵥ _|) +
          |noisyClosedLoopStateTV A B (fun t ↦ if t = 0 then Kh + r • (p.1 : Matrix m n ℝ)
            else Ktail (h + t)) x₀ w (N - h) p.2 ⬝ᵥ _| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ s ∈ Finset.range (N - h), cM s * gs s p.2) + ‖QN‖ * gs (N - h) p.2 := by
        refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) ?_
        · exact (frobenius_abs_dotProduct_mulVec_le _ _).trans
            (mul_le_mul (hM_le s) (hgs_bd s p.1 p.2)
              (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
              (by dsimp [cM, c0]; split_ifs <;> positivity))
        · exact (frobenius_abs_dotProduct_mulVec_le QN _).trans
            (mul_le_mul_of_nonneg_left (hgs_bd (N - h) p.1 p.2) (norm_nonneg _))

private lemma integral_quadForm_smul_uniformSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (H : E →L[ℝ] E) :
    ∫ u : Metric.sphere (0 : E) 1,
        ⟪(u : E), H (u : E)⟫_ℝ • (u : E) ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let neg : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  set φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map neg fun x hx ↦ by simpa using hx
  have hφ_meas : Measurable φ := neg.continuous.measurable.subtype_map _
  have hneg_am : AEStronglyMeasurable
      (fun u : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), H (u : E)⟫_ℝ • (u : E)) μ :=
    ((continuous_subtype_val.inner (H.continuous.comp continuous_subtype_val)).smul
      continuous_subtype_val).aestronglyMeasurable
  have hmap := integral_map (μ := μ) hφ_meas.aemeasurable
    (by rw [neg.map_uniformSphereMeasure]; exact hneg_am)
  rw [neg.map_uniformSphereMeasure] at hmap
  have hpt : ∀ u : Metric.sphere (0 : E) 1,
      ⟪(φ u : E), H (φ u : E)⟫_ℝ • (φ u : E) = -(⟪(u : E), H (u : E)⟫_ℝ • (u : E)) := fun u ↦ by
    have hcoe : (φ u : E) = -(u : E) := rfl
    rw [hcoe, map_neg, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
  simp_rw [hpt, integral_neg] at hmap
  have h2 : (2 : ℝ) • ∫ u : Metric.sphere (0 : E) 1, ⟪(u : E), H (u : E)⟫_ℝ • (u : E) ∂μ = 0 := by
    rw [two_smul]; nth_rewrite 1 [hmap]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

private lemma integral_onePoint_quadFun_uniformSphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (c_q : ℝ) (bE : E) {HE : E →L[ℝ] E} (hHE_symm : LinearMap.IsSymmetric (HE : E →ₗ[ℝ] E))
    {r : ℝ} (hr : r ≠ 0) (x : E) :
    ∫ uE : Metric.sphere (0 : E) 1,
        (((Module.finrank ℝ E : ℝ) / r *
          Optimization.quadFun c_q bE HE (x + r • (uE : E))) • (uE : E))
        ∂TauCeti.Probability.uniformSphereMeasure E =
      Optimization.quadFunGrad bE HE x := by
  let μE := TauCeti.Probability.uniformSphereMeasure E
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let gE : E := Optimization.quadFunGrad bE HE x
  let c₀ : ℝ := d / r * Optimization.quadFun c_q bE HE x
  have hval : Continuous (fun uE : Metric.sphere (0 : E) 1 ↦ (uE : E)) :=
    continuous_subtype_val
  have hsplit : (fun uE : Metric.sphere (0 : E) 1 ↦
      (d / r * Optimization.quadFun c_q bE HE (x + r • (uE : E))) • (uE : E)) =
      fun uE : Metric.sphere (0 : E) 1 ↦ (c₀ • (uE : E)) +
        (d • (⟪gE, (uE : E)⟫_ℝ • (uE : E)) +
          (d * r / 2) • (⟪(uE : E), HE (uE : E)⟫_ℝ • (uE : E))) := by
    ext uE
    have h1 := Optimization.quadFun_eq_taylor (c := c_q) (b := bE) hHE_symm x
      (x + r • (uE : E))
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_left, HE.map_smul,
      real_inner_smul_right] at h1
    have hmul : d / r * Optimization.quadFun c_q bE HE (x + r • (uE : E)) =
        c₀ + d * ⟪gE, (uE : E)⟫_ℝ + (d * r / 2) * ⟪(uE : E), HE (uE : E)⟫_ℝ := by
      rw [h1]
      dsimp only [c₀, gE]
      field_simp [hr]
    rw [hmul, add_smul, add_smul, mul_smul, mul_smul, mul_smul, add_assoc]
  have hint1 : Integrable (fun uE : Metric.sphere (0 : E) 1 ↦ c₀ • (uE : E)) μE :=
    Integrable.of_bound (hval.const_smul c₀).aestronglyMeasurable |c₀|
      (ae_of_all _ fun uE ↦ by
        rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp uE.2, mul_one])
  have hint2 : Integrable (fun uE : Metric.sphere (0 : E) 1 ↦
      d • (⟪gE, (uE : E)⟫_ℝ • (uE : E))) μE :=
    Integrable.of_bound
      (((continuous_const.inner hval).smul hval).const_smul d).aestronglyMeasurable
      (|d| * ‖gE‖) (ae_of_all _ fun uE ↦ by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp uE.2, mul_one]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm gE _).trans_eq (by
            rw [mem_sphere_zero_iff_norm.mp uE.2, mul_one])) (abs_nonneg _))
  have hint3 : Integrable (fun uE : Metric.sphere (0 : E) 1 ↦
      (d * r / 2) • (⟪(uE : E), HE (uE : E)⟫_ℝ • (uE : E))) μE :=
    Integrable.of_bound
      (((hval.inner (HE.continuous.comp hval)).smul hval).const_smul
        (d * r / 2)).aestronglyMeasurable
      (|d * r / 2| * ‖HE‖) (ae_of_all _ fun uE ↦ by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp uE.2, mul_one]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm (uE : E) (HE (uE : E))).trans (by
            have hHu := HE.le_opNorm (uE : E)
            rw [mem_sphere_zero_iff_norm.mp uE.2, mul_one] at hHu
            rw [mem_sphere_zero_iff_norm.mp uE.2, one_mul]
            exact hHu)) (abs_nonneg _))
  have hI1 : ∫ uE : Metric.sphere (0 : E) 1, c₀ • (uE : E) ∂μE = 0 := by
    rw [integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]
  have hI3 : ∫ uE : Metric.sphere (0 : E) 1,
      (d * r / 2) • (⟪(uE : E), HE (uE : E)⟫_ℝ • (uE : E)) ∂μE = 0 := by
    rw [integral_smul, integral_quadForm_smul_uniformSphere HE, smul_zero]
  have hI2 : ∫ uE : Metric.sphere (0 : E) 1,
      d • (⟪gE, (uE : E)⟫_ℝ • (uE : E)) ∂μE = gE := by
    have hd_pos : 0 < d := by dsimp [d]; exact Nat.cast_pos.mpr Module.finrank_pos
    rw [integral_smul, Optimization.integral_smul_inner_uniformSphereMeasure]
    dsimp only [d]
    rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
  change ∫ uE : Metric.sphere (0 : E) 1,
      (d / r * Optimization.quadFun c_q bE HE (x + r • (uE : E))) • (uE : E) ∂μE = gE
  have hadd1 := integral_add hint1 (hint2.add hint3)
  have hadd2 := integral_add hint2 hint3
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hsplit, hadd1, hadd2, hI1, hI2, hI3, add_zero, zero_add]

private lemma matrixFrobeniusEquiv_inner_onept (X Y : Matrix m n ℝ) :
    ⟪Matrix.matrixFrobeniusEquiv m n X, Matrix.matrixFrobeniusEquiv m n Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  simp [Matrix.matrixFrobeniusEquiv_def, EuclideanSpace.inner_eq_star_dotProduct,
    Fintype.sum_prod_type, dotProduct, mul_comm]

private noncomputable def mkHE_onept (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Pnext S₀ : Matrix n n ℝ) : EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n) :=
  let e := Matrix.matrixFrobeniusEquiv m n
  LinearMap.toContinuousLinearMap
    ({ toFun := fun y ↦ e ((2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * e.symm y * S₀))
       map_add' := fun x y ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul, smul_add]
       map_smul' := fun c x ↦ by
         ext q
         change (2 : ℝ) * (Matrix.lqrControlHessian B R Pnext * e.symm (c • x) * S₀) q.1 q.2 =
           c * ((2 : ℝ) * (Matrix.lqrControlHessian B R Pnext * e.symm x * S₀) q.1 q.2)
         simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
         refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
         have hsm : e.symm (c • x) j i = c * e.symm x j i := by simp
         rw [hsm]; ring } :
      EuclideanSpace ℝ (m × n) →ₗ[ℝ] EuclideanSpace ℝ (m × n))

private lemma mkHE_onept_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Pnext S₀ : Matrix n n ℝ) (y : EuclideanSpace ℝ (m × n)) :
    mkHE_onept B R Pnext S₀ y =
      Matrix.matrixFrobeniusEquiv m n
        (rhpgStageHessian B R Pnext S₀ ((Matrix.matrixFrobeniusEquiv m n).symm y)) := rfl

private lemma mkHE_onept_isSymmetric (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hR : R.IsSymm) (hPnext : Pnext.IsSymm) (hS₀ : S₀.IsSymm) :
    LinearMap.IsSymmetric (mkHE_onept B R Pnext S₀ :
      EuclideanSpace ℝ (m × n) →ₗ[ℝ] EuclideanSpace ℝ (m × n)) := fun x y ↦ by
  let e := Matrix.matrixFrobeniusEquiv m n
  change ⟪e (rhpgStageHessian B R Pnext S₀ (e.symm x)), y⟫_ℝ =
    ⟪x, e (rhpgStageHessian B R Pnext S₀ (e.symm y))⟫_ℝ
  rw [show y = e (e.symm y) from (e.apply_symm_apply y).symm,
    show x = e (e.symm x) from (e.apply_symm_apply x).symm,
    matrixFrobeniusEquiv_inner_onept, matrixFrobeniusEquiv_inner_onept,
    e.apply_symm_apply x, e.apply_symm_apply y]
  exact isSymmetric_rhpgStageHessian B hR hPnext hS₀ (e.symm x) (e.symm y)

private lemma inv_frob_continuous_onept :
    Continuous ((Matrix.matrixFrobeniusEquiv m n).symm :
      EuclideanSpace ℝ (m × n) → Matrix m n ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    PiLp.continuous_apply 2 (fun _ : m × n ↦ ℝ) (i, j)

private lemma map_sphere_matrixFrobeniusEquiv_onept :
    (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).map
        (Subtype.map (Matrix.matrixFrobeniusEquiv m n) fun x hx ↦ by
          simpa [(Matrix.matrixFrobeniusEquiv m n).norm_map] using hx) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n)) := by
  let e := Matrix.matrixFrobeniusEquiv m n
  let φ : @LinearIsometryEquiv ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
      Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup inferInstance
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance :=
    @LinearIsometryEquiv.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
      Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup inferInstance
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance
      (frobLinearEquivOnePt m n) e.norm_map
  have h := @LinearIsometryEquiv.map_uniformSphereMeasure
    (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace
    (instFiniteDimensionalMatrixFrobeniusOnePt m n) inferInstance
    (instBorelSpaceMatrixFrobeniusOnePt m n) _ _ _ _ _ φ
  convert h using 2; ext x; rfl

/-- **Exact unbiasedness of the one-point estimator in stochastic LQR (`discussion.tex` §5.2)**:
for any independent zero-mean noise $\{w_t\}$ with finite second moments and any $r \ne 0$,
$\mathbb{E}_{U, x_0, w}[g^{(1)}(K_h; U, x_0, w)] = \nabla J_h(K_h)$ (`rhpgStageGrad`). -/
theorem integral_rhpgOnePointGrad_eq_rhpgStageGrad [Nonempty n] [Nonempty m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (Kh : Matrix m n ℝ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ)
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t))
    (hx₀_lp : ∀ i : n, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw_lp : ∀ t (i : n), MemLp (fun ω ↦ w t ω i) 2 μ)
    (hw_zero : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hindep : iIndepFun (fun i : Option ℕ ↦ i.elim x₀ w) μ) :
    ∫ p, rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh p
        ∂((TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod μ) =
      rhpgStageGrad A B Q R QN (vecSecondMoment μ x₀) N Ktail h Kh := by
  classical
  let μs := TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)
  have hsm := stronglyMeasurable_rhpgOnePointGrad A B Q R QN N Ktail h r Kh x₀ w hx₀_meas hw_meas
  have hint := integrable_rhpgOnePointGrad A B Q R QN N Ktail h r Kh x₀ w
    hx₀_meas hw_meas hx₀_lp hw_lp
  rw [integral_prod _ hint]
  let S₀ := vecSecondMoment μ x₀
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let C_noise : ℝ := ∑ s ∈ Finset.range (N - h),
    (rhpgLyap A B Q R QN N Ktail (h + 1 + s) * vecSecondMoment μ (w s)).trace
  have hS₀_symm : S₀.IsSymm := Matrix.ext fun i j ↦ by
    dsimp only [S₀]; rw [Matrix.transpose_apply, vecSecondMoment_apply, vecSecondMoment_apply]
    simp_rw [mul_comm (x₀ _ j)]
  have hPnext_symm : Pnext.IsSymm := isSymm_rhpgLyap A B hQ hR hQN N Ktail (h + 1)
  have hinner_eq : ∀ u : Metric.sphere (0 : Matrix m n ℝ) 1,
      (∫ ω, rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh (u, ω) ∂μ) =
        (((Fintype.card m * Fintype.card n : ℕ) : ℝ) / r *
          (rhpgStageCost A B Q R QN S₀ N Ktail h (Kh + r • (u : Matrix m n ℝ)) + C_noise)) •
            (u : Matrix m n ℝ) := fun u ↦ by
    let fω : Ω → ℝ := fun ω ↦ ((Fintype.card m * Fintype.card n : ℕ) : ℝ) / r *
      stochasticLqrStageSampleCost A B Q R QN N Ktail h (Kh + r • (u : Matrix m n ℝ))
        (x₀ ω) (fun s ↦ w s ω)
    have hsum_int : ∀ s ∈ Finset.range (N - h), Integrable (fun ω ↦
        noisyClosedLoopStateTV A B
            (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t)) x₀ w s ω ⬝ᵥ
          ((Q + (if s = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + s))ᵀ * R *
              (if s = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + s))) *ᵥ
            noisyClosedLoopStateTV A B
              (fun t ↦ if t = 0 then Kh + r • (u : Matrix m n ℝ) else Ktail (h + t))
              x₀ w s ω)) μ := fun s _ ↦
      integrable_noisyStageQuad A B Ktail h r Kh x₀ w hx₀_meas hw_meas hx₀_lp hw_lp u _ s
    have hN_int :=
      integrable_noisyStageQuad A B Ktail h r Kh x₀ w hx₀_meas hw_meas hx₀_lp hw_lp u QN (N - h)
    have hf_int_base : Integrable (fun ω ↦
        stochasticLqrStageSampleCost A B Q R QN N Ktail h (Kh + r • (u : Matrix m n ℝ))
          (x₀ ω) (fun s ↦ w s ω)) μ := by
      simp_rw [stochasticLqrStageSampleCost_eq_quad_sum]
      exact (integrable_finsetSum _ hsum_int).add hN_int
    have hf_int : Integrable fω μ := hf_int_base.const_mul _
    have hu_int : Integrable (fun ω ↦ rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh (u, ω)) μ :=
      hf_int.norm.mono'
        (hsm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [rhpgOnePointGrad_def, norm_smul, Real.norm_eq_abs,
            mem_sphere_zero_iff_norm.mp u.2, mul_one])
    have hcost_int : (∫ ω, stochasticLqrStageSampleCost A B Q R QN N Ktail h
        (Kh + r • (u : Matrix m n ℝ)) (x₀ ω) (fun s ↦ w s ω) ∂μ) =
        rhpgStageCost A B Q R QN S₀ N Ktail h (Kh + r • (u : Matrix m n ℝ)) + C_noise := by
      have heq1 : (∫ ω, stochasticLqrStageSampleCost A B Q R QN N Ktail h
          (Kh + r • (u : Matrix m n ℝ)) (x₀ ω) (fun s ↦ w s ω) ∂μ) =
          stochasticLqrStageCost μ A B Q R QN N Ktail h (Kh + r • (u : Matrix m n ℝ)) x₀ w := by
        rw [stochasticLqrStageCost_def, stochasticLqrFiniteHorizonCost_def]
        simp_rw [stochasticLqrStageSampleCost_eq_quad_sum]
        rw [integral_add (integrable_finsetSum _ hsum_int) hN_int, integral_finsetSum _ hsum_int]
      rw [heq1]
      exact stochasticLqrStageCost_eq_rhpgStageCost_add_trace μ A B Q R QN N Ktail h _ x₀ w
        hx₀_meas hw_meas hx₀_lp hw_lp hw_zero hindep
    apply @ext_inner_left ℝ (Matrix m n ℝ) _ _ _ _
    intro Z
    rw [← integral_inner hu_int Z]
    have hin : (fun ω ↦ ⟪Z, rhpgOnePointGrad A B Q R QN N Ktail h r x₀ w Kh (u, ω)⟫_ℝ) =
        fun ω ↦ fω ω * ⟪Z, (u : Matrix m n ℝ)⟫_ℝ := funext fun ω ↦ by
      rw [rhpgOnePointGrad_def]
      rw [real_inner_comm (_ • ((u, ω).1 : Matrix m n ℝ)) Z,
        Matrix.frobenius_inner_smul_left, real_inner_comm Z ((u, ω).1 : Matrix m n ℝ)]
      rfl
    rw [hin, integral_mul_const, real_inner_comm (_ • (u : Matrix m n ℝ)) Z,
      Matrix.frobenius_inner_smul_left, real_inner_comm Z (u : Matrix m n ℝ)]
    simp only [conj_trivial]
    congr 1
    dsimp only [fω]
    rw [integral_const_mul, hcost_int]
  simp_rw [hinner_eq]
  let e := Matrix.matrixFrobeniusEquiv m n
  let d : ℝ := ((Fintype.card m * Fintype.card n : ℕ) : ℝ)
  let c_q : ℝ := rhpgStageConst A Q Pnext S₀ + C_noise
  let bE : EuclideanSpace ℝ (m × n) := e (rhpgStageLin A B Pnext S₀)
  let HE : EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n) := mkHE_onept B R Pnext S₀
  let μE := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))
  let φ : Metric.sphere (0 : Matrix m n ℝ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 :=
    Subtype.map e fun x hx ↦ by simpa [e.norm_map] using hx
  let fM : Metric.sphere (0 : Matrix m n ℝ) 1 → Matrix m n ℝ := fun u ↦
    (d / r * (rhpgStageCost A B Q R QN S₀ N Ktail h (Kh + r • (u : Matrix m n ℝ)) + C_noise)) •
      (u : Matrix m n ℝ)
  let fE : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 → EuclideanSpace ℝ (m × n) := fun uE ↦
    (d / r * Optimization.quadFun c_q bE HE (e Kh + r • (uE : EuclideanSpace ℝ (m × n)))) •
      (uE : EuclideanSpace ℝ (m × n))
  have hquad_E : ∀ y : EuclideanSpace ℝ (m × n),
      rhpgStageCost A B Q R QN S₀ N Ktail h (e.symm y) + C_noise =
        Optimization.quadFun c_q bE HE y := fun y ↦ by
    rw [rhpgStageCost_eq_quadFun A B hQ hR hQN hS₀_symm hh Ktail (e.symm y),
      Optimization.quadFun_apply, Optimization.quadFun_apply, mkHE_onept_apply,
      ← matrixFrobeniusEquiv_inner_onept (e.symm y), e.apply_symm_apply y,
      ← matrixFrobeniusEquiv_inner_onept (rhpgStageLin A B Pnext S₀) (e.symm y),
      e.apply_symm_apply y]
    dsimp only [c_q, bE]
    ring
  have hfM_eq : ∀ u : Metric.sphere (0 : Matrix m n ℝ) 1, fM u = e.symm (fE (φ u)) := fun u ↦ by
    have hpt : Kh + r • (u : Matrix m n ℝ) =
        e.symm (e Kh + r • (φ u : EuclideanSpace ℝ (m × n))) := by
      have hcoe : (φ u : EuclideanSpace ℝ (m × n)) = e (u : Matrix m n ℝ) := rfl
      rw [hcoe, ← e.map_smul, ← e.map_add, e.symm_apply_apply]
    dsimp only [fM, fE]
    rw [hpt, hquad_E, e.symm.map_smul,
      show (φ u : EuclideanSpace ℝ (m × n)) = e (u : Matrix m n ℝ) from rfl, e.symm_apply_apply]
  have hq_cont : Continuous (Optimization.quadFun c_q bE HE) := by
    have hq_eq : Optimization.quadFun c_q bE HE =
        fun y ↦ c_q + ⟪bE, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, HE y⟫_ℝ :=
      funext fun y ↦ Optimization.quadFun_apply c_q bE HE y
    rw [hq_eq]
    exact (continuous_const.add (continuous_const.inner continuous_id)).add
      (continuous_const.mul (continuous_id.inner HE.continuous))
  have hfE_cont : Continuous fE :=
    ((hq_cont.comp ((continuous_subtype_val.const_smul r).const_add (e Kh))).const_mul
      (d / r)).smul continuous_subtype_val
  have hφ_cont : Continuous φ := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hfM_cont : Continuous fM := by
    have heq : fM = fun u ↦ e.symm (fE (φ u)) := funext hfM_eq
    rw [heq]
    exact inv_frob_continuous_onept.comp (hfE_cont.comp hφ_cont)
  let M_E : ℝ := |d / r| *
    (|c_q| + ‖bE‖ * (‖e Kh‖ + |r|) + (1 / 2 : ℝ) * ‖HE‖ * (‖e Kh‖ + |r|) ^ 2)
  have hfE_bd : ∀ uE : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1,
      ‖fE uE‖ ≤ M_E := fun uE ↦ by
    set y : EuclideanSpace ℝ (m × n) := e Kh + r • (uE : EuclideanSpace ℝ (m × n))
    have hu_norm : ‖(uE : EuclideanSpace ℝ (m × n))‖ = 1 := mem_sphere_zero_iff_norm.mp uE.2
    have hy_norm : ‖y‖ ≤ ‖e Kh‖ + |r| := by
      calc ‖e Kh + r • (uE : EuclideanSpace ℝ (m × n))‖
          ≤ ‖e Kh‖ + ‖r • (uE : EuclideanSpace ℝ (m × n))‖ := norm_add_le _ _
        _ = ‖e Kh‖ + |r| := by rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    have hq_bd : |Optimization.quadFun c_q bE HE y| ≤
        |c_q| + ‖bE‖ * (‖e Kh‖ + |r|) + (1 / 2 : ℝ) * ‖HE‖ * (‖e Kh‖ + |r|) ^ 2 := by
      rw [Optimization.quadFun_apply]
      have h1 : |c_q + ⟪bE, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, HE y⟫_ℝ| ≤
          |c_q| + |⟪bE, y⟫_ℝ| + |(1 / 2 : ℝ) * ⟪y, HE y⟫_ℝ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h2 : |⟪bE, y⟫_ℝ| ≤ ‖bE‖ * (‖e Kh‖ + |r|) :=
        (abs_real_inner_le_norm bE y).trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _))
      have h3 : |(1 / 2 : ℝ) * ⟪y, HE y⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖HE‖ * (‖e Kh‖ + |r|) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hHy : |⟪y, HE y⟫_ℝ| ≤ ‖HE‖ * (‖e Kh‖ + |r|) ^ 2 := by
          calc |⟪y, HE y⟫_ℝ| ≤ ‖y‖ * ‖HE y‖ := abs_real_inner_le_norm y (HE y)
            _ ≤ ‖y‖ * (‖HE‖ * ‖y‖) := mul_le_mul_of_nonneg_left (HE.le_opNorm y) (norm_nonneg _)
            _ = ‖HE‖ * ‖y‖ ^ 2 := by ring
            _ ≤ ‖HE‖ * (‖e Kh‖ + |r|) ^ 2 := by gcongr
        linarith
      linarith
    dsimp only [fE]
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_mul]
    exact mul_le_mul_of_nonneg_left hq_bd (abs_nonneg _)
  have : IsProbabilityMeasure μs := instIsProbSphereMatrixFrobeniusOnePt m n
  have : IsProbabilityMeasure μE :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := EuclideanSpace ℝ (m × n))
  have hfE_int : Integrable fE μE :=
    Integrable.of_bound hfE_cont.aestronglyMeasurable M_E (ae_of_all _ hfE_bd)
  have hfM_int : Integrable fM μs :=
    Integrable.of_bound hfM_cont.aestronglyMeasurable M_E (ae_of_all _ fun u ↦ by
      rw [hfM_eq u, ← e.norm_map, e.apply_symm_apply]
      exact hfE_bd (φ u))
  have hHE_symm := mkHE_onept_isSymmetric B hR hPnext_symm hS₀_symm
  let gE : EuclideanSpace ℝ (m × n) := Optimization.quadFunGrad bE HE (e Kh)
  have hgE_eq : gE = e (rhpgStageGrad A B Q R QN S₀ N Ktail h Kh) := by
    change bE + HE (e Kh) = e (rhpgStageLin A B Pnext S₀ + rhpgStageHessian B R Pnext S₀ Kh)
    rw [map_add, mkHE_onept_apply, e.symm_apply_apply]
  have hfE_integral : ∫ uE, fE uE ∂μE = gE := by
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (m × n)) : ℝ) = d := by
      rw [finrank_euclideanSpace, Fintype.card_prod]
    simpa only [fE, μE, hfin, gE] using
      integral_onePoint_quadFun_uniformSphere c_q bE hHE_symm hr (e Kh)
  apply @ext_inner_left ℝ (Matrix m n ℝ) _ _ _ _
  intro Z
  change ⟪Z, ∫ u, fM u ∂μs⟫_ℝ = ⟪Z, rhpgStageGrad A B Q R QN S₀ N Ktail h Kh⟫_ℝ
  rw [← integral_inner hfM_int Z]
  have hZ_eq : (fun u ↦ ⟪Z, fM u⟫_ℝ) = fun u ↦ ⟪e Z, fE (φ u)⟫_ℝ := funext fun u ↦ by
    rw [hfM_eq u, ← matrixFrobeniusEquiv_inner_onept Z (e.symm (fE (φ u))), e.apply_symm_apply]
  rw [hZ_eq]
  have hmap : ∫ u, ⟪e Z, fE (φ u)⟫_ℝ ∂μs = ∫ uE, ⟪e Z, fE uE⟫_ℝ ∂μE := by
    have hm := integral_map (f := fun uE ↦ ⟪e Z, fE uE⟫_ℝ) hφ_cont.measurable.aemeasurable
      (by rw [map_sphere_matrixFrobeniusEquiv_onept]
          exact (Continuous.inner (𝕜 := ℝ) continuous_const hfE_cont).aestronglyMeasurable)
    rw [map_sphere_matrixFrobeniusEquiv_onept] at hm
    exact hm.symm
  rw [hmap, integral_inner hfE_int (e Z), hfE_integral, hgE_eq, matrixFrobeniusEquiv_inner_onept]

end FrobeniusExtensions

/-! ### Section 3: Deterministic `Fin 1` End-to-End Sample Complexity & Stabilization (§5.2) -/

section DetFinOneEndToEnd

open scoped Matrix.Norms.L2Operator

/-- Rank-one second-moment matrix `Matrix.vecMulVec x₀ x₀` is positive definite for any nonzero
vector `x₀ : Fin 1 → ℝ`. -/
theorem posDef_vecMulVec_fin_one {x₀ : Fin 1 → ℝ} (hx₀ : x₀ ≠ 0) :
    (Matrix.vecMulVec x₀ x₀).PosDef := by
  have hx_ne : x₀ 0 ≠ 0 := fun h ↦ hx₀ (funext fun i ↦ by fin_cases i; exact h)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun i j ↦ by simp [Matrix.vecMulVec_apply, mul_comm]) fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
  have hval : v ⬝ᵥ (Matrix.vecMulVec x₀ x₀ *ᵥ v) = (x₀ 0 * v 0) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]; ring
  rw [star_trivial, hval]
  exact sq_pos_of_ne_zero (mul_ne_zero hx_ne hv0)

/-- **Deterministic `Fin 1` RHPG end-to-end sample complexity (`discussion.tex` §5.2)**: for any
nonzero deterministic initial vector `x₀ : Fin 1 → ℝ`, Algorithm 1 with two-point spherical gradient
estimates achieves $\|K_{0, T_0} - K^*\|_2 \le \varepsilon$ with probability at least
$1 - N \delta$. -/
theorem rhpg_det_fin_one_end_to_end {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (x₀ : Fin 1 → ℝ) (hx₀ : x₀ ≠ 0)
    (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) m ℝ)
    {Q : Matrix (Fin 1) (Fin 1) ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix (Fin 1) (Fin 1) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m (Fin 1) ℝ) (T : ℕ → ℕ)
    (hr : ∀ h < N, r h ≠ 0) (hη0 : ∀ h < N, 0 < η h)
    (hη_le : ∀ h < N, η h ≤ rhpgUniformMaxStepsize (Measure.dirac () : Measure Unit)
      (fun _ ↦ x₀) A B QN Pstar hR
      (vecSecondMoment_dirac_unit x₀ ▸ posDef_vecMulVec_fin_one hx₀) ε δ)
    (hT_lo : ∀ h < N, rhpgUniformStageIters A B QN Pstar hR
      (vecSecondMoment_dirac_unit x₀ ▸ posDef_vecMulVec_fin_one hx₀) N Kinit (η h) ε δ ≤ T h) :
    1 - (N : ℝ) * δ ≤ (rhpgMeasure m (Fin 1) (Measure.dirac () : Measure Unit)).real {ω |
      ‖rhpgAlgorithm A B Q R QN N r η (fun _ ↦ x₀) Kinit T ω 0 -
        Matrix.lqrGain A B R Pstar‖ ≤ ε} := by
  have hx₀_lp : ∀ i : Fin 1, MemLp (fun _ : Unit ↦ x₀ i) 4 (Measure.dirac ()) := fun i ↦
    MemLp.of_bound measurable_const.aestronglyMeasurable |x₀ i| (ae_of_all _ fun _ ↦ le_rfl)
  exact theorem_rhpg_end_to_end measurable_const hx₀_lp A B hQ hR hP hdare hQN
    (vecSecondMoment_dirac_unit x₀ ▸ posDef_vecMulVec_fin_one hx₀)
    hε hδ hN1 hN0 r η Kinit T hr hη0 hη_le hT_lo

/-- **Deterministic `Fin 1` RHPG closed-loop stabilization (`discussion.tex` §5.2)**: under the
stability ball condition, `rhpgAlgorithm` produces $K_{0, T_0} \in \mathcal{K}$ with probability
at least $1 - N \delta$ for any nonzero deterministic `x₀ : Fin 1 → ℝ`. -/
theorem rhpg_det_fin_one_end_to_end_stabilizing {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (x₀ : Fin 1 → ℝ) (hx₀ : x₀ ≠ 0)
    (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) m ℝ)
    {Q : Matrix (Fin 1) (Fin 1) ℝ} {R : Matrix m m ℝ} {Pstar QN : Matrix (Fin 1) (Fin 1) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m (Fin 1) ℝ) (T : ℕ → ℕ)
    (hr : ∀ h < N, r h ≠ 0) (hη0 : ∀ h < N, 0 < η h)
    (hη_le : ∀ h < N, η h ≤ rhpgUniformMaxStepsize (Measure.dirac () : Measure Unit)
      (fun _ ↦ x₀) A B QN Pstar hR
      (vecSecondMoment_dirac_unit x₀ ▸ posDef_vecMulVec_fin_one hx₀) ε δ)
    (hT_lo : ∀ h < N, rhpgUniformStageIters A B QN Pstar hR
      (vecSecondMoment_dirac_unit x₀ ▸ posDef_vecMulVec_fin_one hx₀) N Kinit (η h) ε δ ≤ T h)
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    1 - (N : ℝ) * δ ≤ (rhpgMeasure m (Fin 1) (Measure.dirac () : Measure Unit)).real {ω |
      rhpgAlgorithm A B Q R QN N r η (fun _ ↦ x₀) Kinit T ω 0 ∈ stabilizingPolicies A B} := by
  have hx₀_lp : ∀ i : Fin 1, MemLp (fun _ : Unit ↦ x₀ i) 4 (Measure.dirac ()) := fun i ↦
    MemLp.of_bound measurable_const.aestronglyMeasurable |x₀ i| (ae_of_all _ fun _ ↦ le_rfl)
  exact theorem_rhpg_end_to_end_stabilizing measurable_const hx₀_lp A B hQ hR hP hdare hQN
    (vecSecondMoment_dirac_unit x₀ ▸ posDef_vecMulVec_fin_one hx₀)
    hε hδ hN1 hN0 r η Kinit T hr hη0 hη_le hT_lo hball

end DetFinOneEndToEnd

end Papers.arxiv_2302_13144
