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
public import PaperLib.Optimization.FirstOrder.ZerothOrderSGD
public import PaperLib.Optimization.NonsmoothOptimization.RandomizedSmoothing
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.FiniteHorizonApprox
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation
public import Papers.arxiv_2302_13144.Formulation
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Trajectory Sample Cost, Frobenius Quadratic Landscape & Two-Point Estimator

Formalization of the stage subproblem quadratic structure, two-point spherical gradient
estimator, and unbiasedness / second-moment foundations for Receding-Horizon Policy Gradient
(`arXiv:2302.13144`, `algorithm.tex` Algorithm 1, Eq. `(3.2)`, and `appendix2.tex` §C.1–C.2):

1. **Trajectory sample cost & Frobenius quadratic landscape (`algorithm.tex` Alg. 1, Eq. `(3.2)`,
   `appendix2.tex` §C.1)**: `rhpgStageSampleCost`, `rhpgStageSampleCost_eq_trace_vecMulVec`,
   `rhpgStageSampleCost_eq_dotProduct_lyapunovStep`,
   `integral_rhpgStageSampleCost_eq_rhpgStageCost`, `rhpgStageConst`, `rhpgStageLin`,
   `rhpgStageHessian`, `isSymmetric_rhpgStageHessian`, `rhpgStageGrad`, `rhpgStageCost_eq_quadFun`,
   `rhpgStageSampleCost_eq_quadFun`, `rhpgStageGrad_rhpgOptGain`, `rhpgStrongConvexity`,
   `rhpgSmoothness`, `rhpgStrongConvexity_pos`, `rhpgSmoothness_pos`,
   `rhpgStrongConvexity_le_rhpgSmoothness`, `rhpgStrongConvexity_mul_norm_sq_le`,
   `inner_rhpgStageHessian_le_rhpgSmoothness`, `isStronglyConvex_rhpgStageCost`,
   `isSmooth_rhpgStageCost`.
2. **Spherical two-point zeroth-order estimator & moments (`algorithm.tex` Alg. 1,
   `appendix2.tex` §C.1–C.2)**: `rhpgTwoPointGrad`, `rhpgTwoPointGrad_eq_formula`,
   `integral_rhpgTwoPointGrad_eq_rhpgStageGrad`, `integral_norm_sq_rhpgTwoPointGrad_le`.

## Main declarations

- `Papers.arxiv_2302_13144.rhpgStageSampleCost`,
  `Papers.arxiv_2302_13144.rhpgStageSampleCost_eq_trace_vecMulVec`,
  `Papers.arxiv_2302_13144.rhpgStageSampleCost_eq_dotProduct_lyapunovStep`,
  `Papers.arxiv_2302_13144.integral_rhpgStageSampleCost_eq_rhpgStageCost`.
- `Papers.arxiv_2302_13144.rhpgStageConst`, `Papers.arxiv_2302_13144.rhpgStageLin`,
  `Papers.arxiv_2302_13144.rhpgStageHessian`, `Papers.arxiv_2302_13144.rhpgStageGrad`,
  `Papers.arxiv_2302_13144.rhpgStageCost_eq_quadFun`,
  `Papers.arxiv_2302_13144.rhpgStageSampleCost_eq_quadFun`,
  `Papers.arxiv_2302_13144.rhpgStrongConvexity`, `Papers.arxiv_2302_13144.rhpgSmoothness`,
  `Papers.arxiv_2302_13144.isStronglyConvex_rhpgStageCost`,
  `Papers.arxiv_2302_13144.isSmooth_rhpgStageCost`.
- `Papers.arxiv_2302_13144.rhpgTwoPointGrad`,
  `Papers.arxiv_2302_13144.rhpgTwoPointGrad_eq_formula`,
  `Papers.arxiv_2302_13144.integral_rhpgTwoPointGrad_eq_rhpgStageGrad`,
  `Papers.arxiv_2302_13144.integral_norm_sq_rhpgTwoPointGrad_le`.

## Source correspondence

In `arXiv:2302.13144`:
- `algorithm.tex` (`\label{alg:DP}`, Eq. `(3.2)` / `\label{eqn:induction_lqr}`):
  `rhpgStageSampleCost`, `rhpgTwoPointGrad`, `rhpgTwoPointGrad_eq_formula`.
- `appendix2.tex` (§C.1–C.2): `rhpgStageCost_eq_quadFun`, `rhpgStageSampleCost_eq_quadFun`,
  `isStronglyConvex_rhpgStageCost`, `isSmooth_rhpgStageCost`,
  `integral_rhpgTwoPointGrad_eq_rhpgStageGrad`, `integral_norm_sq_rhpgTwoPointGrad_le`.

## Formalization Notes

None for the stage quadratic landscape and spherical two-point estimator moments (Lemma C.1
follows in `Papers.arxiv_2302_13144.StageConvergence`, Proposition 3.4 in
`Papers.arxiv_2302_13144.RhpgSampleComplexity`, and the $N$-stage theorem in
`Papers.arxiv_2302_13144.RhpgConvergence`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2302_13144

/-! ### Section 1: Trajectory Sample Cost & Frobenius Quadratic Optimization Landscape -/

section StageSampleCost

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Single-trajectory stage-$h$ RHPG cost $J_h(K_h; x)$ from initial state `x : n → ℝ` over
horizon `N` with tail policies `Ktail`. -/
def rhpgStageSampleCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) (x : n → ℝ) : ℝ :=
  let Ksub : ℕ → Matrix m n ℝ := fun s ↦ if s = 0 then Kh else Ktail (h + s)
  (∑ s ∈ Finset.range (N - h),
      (closedLoopStateTV A B Ksub x s) ⬝ᵥ
        ((Q + (Ksub s)ᵀ * R * Ksub s) *ᵥ closedLoopStateTV A B Ksub x s)) +
    (closedLoopStateTV A B Ksub x (N - h)) ⬝ᵥ (QN *ᵥ closedLoopStateTV A B Ksub x (N - h))

/-- Definitional formula for `rhpgStageSampleCost`. -/
theorem rhpgStageSampleCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) (x : n → ℝ) :
    rhpgStageSampleCost A B Q R QN N Ktail h Kh x =
      let Ksub : ℕ → Matrix m n ℝ := fun s ↦ if s = 0 then Kh else Ktail (h + s)
      (∑ s ∈ Finset.range (N - h),
          (closedLoopStateTV A B Ksub x s) ⬝ᵥ
            ((Q + (Ksub s)ᵀ * R * Ksub s) *ᵥ closedLoopStateTV A B Ksub x s)) +
        (closedLoopStateTV A B Ksub x (N - h)) ⬝ᵥ
          (QN *ᵥ closedLoopStateTV A B Ksub x (N - h)) := rfl

/-- Evaluation formula for `rhpgStageSampleCost`. -/
@[simp, grind =]
lemma rhpgStageSampleCost_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) (x : n → ℝ) :
    rhpgStageSampleCost A B Q R QN N Ktail h Kh x =
      (∑ s ∈ Finset.range (N - h),
          (closedLoopStateTV A B (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x s) ⬝ᵥ
            ((Q + (if s = 0 then Kh else Ktail (h + s))ᵀ * R *
                (if s = 0 then Kh else Ktail (h + s))) *ᵥ
              closedLoopStateTV A B (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x s)) +
        (closedLoopStateTV A B (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x (N - h)) ⬝ᵥ
          (QN *ᵥ closedLoopStateTV A B
            (fun t ↦ if t = 0 then Kh else Ktail (h + t)) x (N - h)) := rfl

private lemma closedLoopGramianTV_vecMulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x : n → ℝ) (s : ℕ) :
    closedLoopGramianTV A B K (Matrix.vecMulVec x x) s =
      Matrix.vecMulVec (closedLoopStateTV A B K x s) (closedLoopStateTV A B K x s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [closedLoopGramianTV_succ, closedLoopStateTV_succ, ih]; ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_mul_vecMulVec (M : Matrix n n ℝ) (x : n → ℝ) :
    (M * Matrix.vecMulVec x x).trace = x ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Equality of single-trajectory cost `rhpgStageSampleCost` and deterministic rank-one covariance
cost `rhpgStageCost` at `Matrix.vecMulVec x x`. -/
theorem rhpgStageSampleCost_eq_trace_vecMulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) (x : n → ℝ) :
    rhpgStageSampleCost A B Q R QN N Ktail h Kh x =
      rhpgStageCost A B Q R QN (Matrix.vecMulVec x x) N Ktail h Kh := by
  rw [rhpgStageSampleCost_apply, rhpgStageCost_apply, finiteLqrCost_def]; congr 1
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [closedLoopGramianTV_vecMulVec, trace_mul_vecMulVec]
  · rw [closedLoopGramianTV_vecMulVec, trace_mul_vecMulVec]

/-- Quadratic-form Lyapunov-step identity for `rhpgStageSampleCost` when `h < N`. -/
theorem rhpgStageSampleCost_eq_dotProduct_lyapunovStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) {N h : ℕ} (hh : h < N)
    (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) (x : n → ℝ) :
    rhpgStageSampleCost A B Q R QN N Ktail h Kh x =
      x ⬝ᵥ (Matrix.lyapunovStep A B Q R Kh
        (rhpgLyap A B Q R QN N Ktail (h + 1)) *ᵥ x) := by
  rw [rhpgStageSampleCost_eq_trace_vecMulVec,
    rhpgStageCost_eq_trace_lyapunovStep A B Q R QN _ hh, trace_mul_vecMulVec]

/-- Expectation of `rhpgStageSampleCost` over `x₀ ~ ν` equals `rhpgStageCost` at
`vecSecondMoment ν x₀`. -/
theorem integral_rhpgStageSampleCost_eq_rhpgStageCost {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} {x₀ : Ω₀ → n → ℝ} (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (Kh : Matrix m n ℝ) :
    ∫ ω₀, rhpgStageSampleCost A B Q R QN N Ktail h Kh (x₀ ω₀) ∂ν =
      rhpgStageCost A B Q R QN (vecSecondMoment ν x₀) N Ktail h Kh := by
  by_cases hh : h < N
  · simp_rw [rhpgStageSampleCost_eq_dotProduct_lyapunovStep A B Q R QN hh Ktail Kh]
    rw [integral_dotProduct_mulVec_eq_trace_vecSecondMoment _ hx₀,
      rhpgStageCost_eq_trace_lyapunovStep A B Q R QN _ hh]
  · have hsub : N - h = 0 := Nat.sub_eq_zero_of_le (Nat.not_lt.mp hh)
    have hs : ∀ x : n → ℝ, rhpgStageSampleCost A B Q R QN N Ktail h Kh x = x ⬝ᵥ (QN *ᵥ x) :=
      fun x ↦ by simp [rhpgStageSampleCost_apply, hsub]
    simp_rw [hs]
    rw [integral_dotProduct_mulVec_eq_trace_vecSecondMoment QN hx₀,
      rhpgStageCost_apply, hsub, finiteLqrCost_zero]

end StageSampleCost

section FrobeniusQuadratic

open scoped Matrix.Norms.Frobenius

/-- Constant offset `((Q + Aᵀ * Pnext * A) * S₀).trace` of the stage-$h$ quadratic objective. -/
def rhpgStageConst {n : Type*} [Fintype n] (A Q Pnext S₀ : Matrix n n ℝ) : ℝ :=
  ((Q + Aᵀ * Pnext * A) * S₀).trace
theorem rhpgStageConst_def {n : Type*} [Fintype n] (A Q Pnext S₀ : Matrix n n ℝ) :
    rhpgStageConst A Q Pnext S₀ = ((Q + Aᵀ * Pnext * A) * S₀).trace := rfl
@[simp, grind =]
lemma rhpgStageConst_apply {n : Type*} [Fintype n] (A Q Pnext S₀ : Matrix n n ℝ) :
    rhpgStageConst A Q Pnext S₀ = ((Q + Aᵀ * Pnext * A) * S₀).trace := rfl

/-- Linear gradient coefficient `-(2 : ℝ) • (Bᵀ * Pnext * A * S₀)` of the stage-$h$ objective. -/
def rhpgStageLin {n m : Type*} [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Pnext S₀ : Matrix n n ℝ) : Matrix m n ℝ := -(2 : ℝ) • (Bᵀ * Pnext * A * S₀)
theorem rhpgStageLin_def {n m : Type*} [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Pnext S₀ : Matrix n n ℝ) :
    rhpgStageLin A B Pnext S₀ = -(2 : ℝ) • (Bᵀ * Pnext * A * S₀) := rfl
@[simp, grind =]
lemma rhpgStageLin_apply {n m : Type*} [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Pnext S₀ : Matrix n n ℝ) :
    rhpgStageLin A B Pnext S₀ = -(2 : ℝ) • (Bᵀ * Pnext * A * S₀) := rfl

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma frob_smul_eq (c : ℝ) (x : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x = c • x := by
  have hs1 : ∀ z : Matrix m n ℝ,
      @inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner
        (@HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
          (@instHSMul ℝ (Matrix m n ℝ)
            Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x) z =
      c * @inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner x z :=
    fun z ↦ by simpa only [conj_trivial] using @inner_smul_left ℝ (Matrix m n ℝ) _ _ _ x z c
  have hs2 : ∀ z : Matrix m n ℝ,
      @inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner (c • x) z =
      c * @inner ℝ (Matrix m n ℝ) Matrix.frobeniusInnerProductSpace.toInner x z :=
    fun z ↦ by simpa only [conj_trivial] using Matrix.frobenius_inner_smul_left c x z
  exact ext_inner_right ℝ fun z ↦ (hs1 z).trans (hs2 z).symm

/-- Hessian continuous linear operator `X ↦ (2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * X * S₀)`
of the stage-$h$ quadratic objective under the Frobenius norm. -/
noncomputable def rhpgStageHessian (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Pnext S₀ : Matrix n n ℝ) :
    @ContinuousLinearMap ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
      (Matrix m n ℝ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      (Matrix m n ℝ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @ContinuousLinearMap.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
    (Matrix m n ℝ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
    (Matrix m n ℝ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (@LinearMap.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
      (Matrix m n ℝ) (Matrix m n ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
      { toFun := fun X ↦ (2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * X * S₀)
        map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul, smul_add] }
      fun c X ↦ by
        dsimp only [RingHom.id_apply]
        change (2 : ℝ) • (Matrix.lqrControlHessian B R Pnext *
          (@HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
            (@instHSMul ℝ (Matrix m n ℝ)
              Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c X) * S₀) =
          (@HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
            (@instHSMul ℝ (Matrix m n ℝ)
              Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c
            ((2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * X * S₀)))
        rw [frob_smul_eq, frob_smul_eq, Matrix.mul_smul, Matrix.smul_mul, smul_comm c (2 : ℝ)])
    (let L0 : Matrix m n ℝ →L[ℝ] Matrix m n ℝ :=
      LinearMap.mkContinuous
        { toFun := fun X ↦ (2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * X * S₀)
          map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
          map_smul' := fun c X ↦ by
            simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm c (2 : ℝ)] }
        (2 * ‖Matrix.lqrControlHessian B R Pnext‖ * ‖S₀‖) fun X ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [norm_smul, Real.norm_of_nonneg two_pos.le]
          calc 2 * ‖Matrix.lqrControlHessian B R Pnext * X * S₀‖
              ≤ 2 * (‖Matrix.lqrControlHessian B R Pnext * X‖ * ‖S₀‖) :=
                mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) two_pos.le
            _ ≤ 2 * (‖Matrix.lqrControlHessian B R Pnext‖ * ‖X‖ * ‖S₀‖) := by
                gcongr; exact Matrix.frobenius_norm_mul _ _
            _ = 2 * ‖Matrix.lqrControlHessian B R Pnext‖ * ‖S₀‖ * ‖X‖ := by ring
     L0.continuous)

/-- Definitional formula for `rhpgStageHessian`. -/
theorem rhpgStageHessian_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Pnext S₀ : Matrix n n ℝ)
    (X : Matrix m n ℝ) :
    rhpgStageHessian B R Pnext S₀ X =
      (2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * X * S₀) := rfl

/-- Evaluation formula for `rhpgStageHessian`. -/
@[simp, grind =]
lemma rhpgStageHessian_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Pnext S₀ : Matrix n n ℝ)
    (X : Matrix m n ℝ) :
    rhpgStageHessian B R Pnext S₀ X =
      (2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * X * S₀) := rfl

/-- Symmetry of `rhpgStageHessian B R Pnext S₀` under the Frobenius inner product. -/
theorem isSymmetric_rhpgStageHessian (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hR : R.IsSymm) (hPnext : Pnext.IsSymm) (hS₀ : S₀.IsSymm) :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ↦
      fun (L : E →L[ℝ] E) ↦ LinearMap.IsSymmetric (L : E →ₗ[ℝ] E))
      (rhpgStageHessian B R Pnext S₀) := by
  intro X Y; have hS := Matrix.isSymm_lqrControlHessian B hR hPnext
  change ⟪rhpgStageHessian B R Pnext S₀ X, Y⟫_ℝ = ⟪X, rhpgStageHessian B R Pnext S₀ Y⟫_ℝ
  simp only [rhpgStageHessian_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1; simp only [Matrix.transpose_mul, hS.eq, hS₀.eq, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm S₀, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Exact Frobenius gradient $\nabla J_h(K_h)$ of the stage-$h$ RHPG subproblem. -/
noncomputable def rhpgStageGrad (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) : Matrix m n ℝ :=
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) Kh
theorem rhpgStageGrad_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) :
    rhpgStageGrad A B Q R QN S₀ N Ktail h Kh =
      Optimization.quadFunGrad
        (rhpgStageLin A B (rhpgLyap A B Q R QN N Ktail (h + 1)) S₀)
        (rhpgStageHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1)) S₀) Kh := rfl
@[simp, grind =]
lemma rhpgStageGrad_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (Kh : Matrix m n ℝ) :
    rhpgStageGrad A B Q R QN S₀ N Ktail h Kh =
      (2 : ℝ) • ((Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1)) * Kh -
        Bᵀ * rhpgLyap A B Q R QN N Ktail (h + 1) * A) * S₀) := by
  rw [rhpgStageGrad_def, Optimization.quadFunGrad_apply, rhpgStageLin_apply,
    rhpgStageHessian_apply, neg_smul, neg_add_eq_sub, ← smul_sub, Matrix.sub_mul]

/-- Quadratic objective identity `rhpgStageCost ... = Optimization.quadFun ...` for `h < N`. -/
theorem rhpgStageCost_eq_quadFun (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    (hS₀ : S₀.IsSymm) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) :
    rhpgStageCost A B Q R QN S₀ N Ktail h Kh =
      Optimization.quadFun
        (rhpgStageConst A Q (rhpgLyap A B Q R QN N Ktail (h + 1)) S₀)
        (rhpgStageLin A B (rhpgLyap A B Q R QN N Ktail (h + 1)) S₀)
        (rhpgStageHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1)) S₀) Kh := by
  set Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  have hPnext := isSymm_rhpgLyap A B hQ hR hQN N Ktail (h + 1)
  rw [rhpgStageCost_eq_trace_lyapunovStep A B Q R QN S₀ hh Ktail Kh,
    Optimization.quadFun_apply, rhpgStageConst_apply, rhpgStageLin_apply, rhpgStageHessian_apply,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr_lin : ((Bᵀ * Pnext * A * S₀)ᵀ * Kh).trace = (Aᵀ * Pnext * B * Kh * S₀).trace := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS₀.eq, Matrix.mul_assoc]
    dsimp only [Pnext]; rw [Matrix.trace_mul_comm S₀, hPnext.eq]; simp only [Matrix.mul_assoc]
  have htr_lin' : (Khᵀ * Bᵀ * Pnext * A * S₀).trace = (Aᵀ * Pnext * B * Kh * S₀).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hS₀.eq, Matrix.mul_assoc]
    dsimp only [Pnext]; rw [Matrix.trace_mul_comm S₀, hPnext.eq]; simp only [Matrix.mul_assoc]
  have hlyap : Matrix.lyapunovStep A B Q R Kh Pnext * S₀ =
      (Q + Aᵀ * Pnext * A) * S₀ - Aᵀ * Pnext * B * Kh * S₀ - Khᵀ * Bᵀ * Pnext * A * S₀ +
        Khᵀ * Matrix.lqrControlHessian B R Pnext * Kh * S₀ := by
    rw [Matrix.lyapunovStep_def, Matrix.lqrControlHessian_def]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have htr_quad : (Khᵀ * (Matrix.lqrControlHessian B R Pnext * Kh * S₀)).trace =
      (Khᵀ * Matrix.lqrControlHessian B R Pnext * Kh * S₀).trace := by simp only [Matrix.mul_assoc]
  rw [hlyap, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr_lin, htr_lin', htr_quad]
  ring

/-- Quadratic objective identity for the single-trajectory cost `rhpgStageSampleCost`. -/
theorem rhpgStageSampleCost_eq_quadFun (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) (Kh : Matrix m n ℝ) (x : n → ℝ) :
    rhpgStageSampleCost A B Q R QN N Ktail h Kh x =
      Optimization.quadFun
        (rhpgStageConst A Q (rhpgLyap A B Q R QN N Ktail (h + 1)) (Matrix.vecMulVec x x))
        (rhpgStageLin A B (rhpgLyap A B Q R QN N Ktail (h + 1)) (Matrix.vecMulVec x x))
        (rhpgStageHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1)) (Matrix.vecMulVec x x)) Kh :=
  (rhpgStageSampleCost_eq_trace_vecMulVec A B Q R QN N Ktail h Kh x).trans
    (rhpgStageCost_eq_quadFun A B hQ hR hQN (Matrix.ext fun _ _ ↦ mul_comm _ _) hh Ktail Kh)

/-- Vanishing of the stage-$h$ Frobenius gradient at `rhpgOptGain A B Q R QN N Ktail h`. -/
theorem rhpgStageGrad_rhpgOptGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef) (S₀ : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) :
    rhpgStageGrad A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h) = 0 := by
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  rw [rhpgStageGrad_apply, rhpgOptGain_apply,
    Matrix.lqrControlHessian_mul_lqrGain A B (Matrix.isUnit_lqrControlHessian B hR hPnext),
    sub_self, Matrix.zero_mul, smul_zero]

private lemma inner_rhpgStageHessian_eq_sums (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef) (X : Matrix m n ℝ) :
    ∃ v : n → m → ℝ,
      ⟪X, rhpgStageHessian B R Pnext S₀ X⟫_ℝ =
        2 * ∑ j : n, v j ⬝ᵥ (Matrix.lqrControlHessian B R Pnext *ᵥ v j) ∧
      ∑ j : n, v j ⬝ᵥ v j = ∑ i : m, (fun j ↦ X i j) ⬝ᵥ (S₀ *ᵥ (fun j ↦ X i j)) ∧
      ∑ i : m, (fun j ↦ X i j) ⬝ᵥ (fun j ↦ X i j) = ‖X‖ ^ 2 := by
  classical
  set S := Matrix.lqrControlHessian B R Pnext; set C := CFC.sqrt S₀
  have hCC : S₀ = C * C := (CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg).symm
  have hCt : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)).isHermitian.isSymm.eq
  refine ⟨fun j i ↦ (X * C) i j, ?_, ?_, ?_⟩
  · rw [rhpgStageHessian_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have htr : (Xᵀ * (S * X * S₀)).trace = ((X * C)ᵀ * (S * (X * C))).trace := by
      conv_lhs => rw [hCC]
      rw [← Matrix.mul_assoc (S * X) C C, ← Matrix.mul_assoc Xᵀ (S * X * C) C,
        Matrix.trace_mul_cycle, Matrix.transpose_mul, hCt]; simp only [Matrix.mul_assoc]
    rw [htr, Matrix.trace]; refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Matrix.mulVec]
  · have htr : (X * (S₀ * Xᵀ)).trace = ((X * C)ᵀ * (X * C)).trace := by
      conv_lhs => rw [hCC]
      rw [Matrix.mul_assoc C C Xᵀ, ← Matrix.mul_assoc X C (C * Xᵀ), Matrix.trace_mul_cycle,
        Matrix.transpose_mul, hCt, Matrix.mul_assoc]
    have hL : ∑ j : n, (fun i ↦ (X * C) i j) ⬝ᵥ (fun i ↦ (X * C) i j) = (X * (S₀ * Xᵀ)).trace := by
      rw [htr, Matrix.trace]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [hL, Matrix.trace]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
        Matrix.mulVec]
  · rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; rfl

/-- Bridge between `StrongConvexOn` using `Matrix.frobeniusInnerProductSpace.toNormedSpace` and
`Matrix.frobeniusNormedSpace` on `Set.univ`. -/
theorem strongConvexOn_frobInner_iff {α : ℝ} {f : Matrix m n ℝ → ℝ} :
    @StrongConvexOn (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
        Matrix.frobeniusInnerProductSpace.toNormedSpace Set.univ α f ↔
      StrongConvexOn Set.univ α f := by
  constructor
  · intro h
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [frob_smul_eq] using h.2 hx hy ha hb hab
  · intro h
    refine ⟨fun _ _ _ _ _ _ _ _ _ ↦ Set.mem_univ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [frob_smul_eq] using h.2 hx hy ha hb hab

section SmoothnessAndStrongConvexity
variable [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]

private lemma eigenvalues₀_last_pos_sc {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

private lemma eigenvalues₀_zero_pos_sc {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
  (eigenvalues₀_last_pos_sc hW).trans_le (hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))

private lemma norm_toLp_two_sq_sc {k : Type*} [Fintype k] (x : k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

private lemma inner_toEuclideanLin_toLp_sc {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℝ) (x : k → ℝ) :
    ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (M *ᵥ x) := by
  simpa only [Matrix.toEuclideanCLM_apply] using
    Matrix.inner_toEuclideanCLM M (WithLp.toLp 2 x) (WithLp.toLp 2 x)

private lemma eigenvalues₀_last_mul_dotProduct_le_sc {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {W : Matrix k k ℝ} (hW : W.IsHermitian) (x : k → ℝ) :
    hW.eigenvalues₀ ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (x ⬝ᵥ x) ≤
      x ⬝ᵥ (W *ᵥ x) := by
  have hr := hW.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 x)
  rwa [norm_toLp_two_sq_sc, inner_toEuclideanLin_toLp_sc] at hr

private lemma dotProduct_mulVec_le_eigenvalues₀_zero_sc {k : Type*} [Fintype k] [DecidableEq k]
    [Nonempty k] {W : Matrix k k ℝ} (hW : W.IsHermitian) (x : k → ℝ) :
    x ⬝ᵥ (W *ᵥ x) ≤ hW.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  have hr := hW.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 x)
  rwa [norm_toLp_two_sq_sc, inner_toEuclideanLin_toLp_sc] at hr

/-- Stage-$h$ strong-convexity constant $2 \lambda_{\min}(R + B^\top \tilde{P}_{h+1} B)
\lambda_{\min}(S_0)$. -/
noncomputable def rhpgStrongConvexity {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).IsSymm)
    (hS₀ : S₀.IsSymm) : ℝ :=
  2 * (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
    (Matrix.isHermitian_iff_isSymm.mpr hS₀).eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
theorem rhpgStrongConvexity_def {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).IsSymm)
    (hS₀ : S₀.IsSymm) :
    rhpgStrongConvexity hS hS₀ =
      2 * (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (Matrix.isHermitian_iff_isSymm.mpr hS₀).eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl
@[simp, grind =]
lemma rhpgStrongConvexity_apply {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).IsSymm)
    (hS₀ : S₀.IsSymm) :
    rhpgStrongConvexity hS hS₀ =
      2 * (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (Matrix.isHermitian_iff_isSymm.mpr hS₀).eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

/-- Stage-$h$ smoothness constant $2 \lambda_{\max}(R + B^\top \tilde{P}_{h+1} B)
\lambda_{\max}(S_0)$. -/
noncomputable def rhpgSmoothness {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).IsSymm)
    (hS₀ : S₀.IsSymm) : ℝ :=
  2 * (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
    (Matrix.isHermitian_iff_isSymm.mpr hS₀).eigenvalues₀ ⟨0, Fintype.card_pos⟩
theorem rhpgSmoothness_def {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).IsSymm)
    (hS₀ : S₀.IsSymm) :
    rhpgSmoothness hS hS₀ =
      2 * (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
        (Matrix.isHermitian_iff_isSymm.mpr hS₀).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl
@[simp, grind =]
lemma rhpgSmoothness_apply {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).IsSymm)
    (hS₀ : S₀.IsSymm) :
    rhpgSmoothness hS hS₀ =
      2 * (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
        (Matrix.isHermitian_iff_isSymm.mpr hS₀).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := rfl

/-- Positivity of `rhpgStrongConvexity` for `PosDef` control Hessian and state covariance. -/
theorem rhpgStrongConvexity_pos {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).PosDef)
    (hS₀ : S₀.PosDef) : 0 < rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
  rw [rhpgStrongConvexity_apply]
  exact mul_pos (mul_pos two_pos (eigenvalues₀_last_pos_sc hS)) (eigenvalues₀_last_pos_sc hS₀)

/-- Positivity of `rhpgSmoothness` for `PosDef` control Hessian and state covariance. -/
theorem rhpgSmoothness_pos {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).PosDef)
    (hS₀ : S₀.PosDef) : 0 < rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
  rw [rhpgSmoothness_apply]
  exact mul_pos (mul_pos two_pos (eigenvalues₀_zero_pos_sc hS)) (eigenvalues₀_zero_pos_sc hS₀)

/-- Ordering `rhpgStrongConvexity ≤ rhpgSmoothness` for `PosSemidef` matrices. -/
theorem rhpgStrongConvexity_le_rhpgSmoothness {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef)
    (hS₀ : S₀.PosSemidef) :
    rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm ≤
      rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
  have hSmin : 0 ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := hS.eigenvalues₀_nonneg _
  have hS₀min : 0 ≤ hS₀.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := hS₀.eigenvalues₀_nonneg _
  have hS_le : hS.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hS.isHermitian.eigenvalues₀_antitone (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card m)) ≤
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Nat.zero_le _)
  have hS₀_le : hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hS₀.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hS₀.isHermitian.eigenvalues₀_antitone (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)) ≤
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from Nat.zero_le _)
  rw [rhpgStrongConvexity_apply, rhpgSmoothness_apply]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hS_le zero_le_two) hS₀_le hS₀min
    (mul_nonneg zero_le_two (hSmin.trans hS_le))

/-- Rayleigh-quotient lower bound for `rhpgStageHessian`. -/
theorem rhpgStrongConvexity_mul_norm_sq_le (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef)
    (hS₀ : S₀.PosSemidef) (X : Matrix m n ℝ) :
    rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm * ‖X‖ ^ 2 ≤
      ⟪X, rhpgStageHessian B R Pnext S₀ X⟫_ℝ := by
  obtain ⟨v, h1, h2, h3⟩ := inner_rhpgStageHessian_eq_sums B hS₀ X
  have hSmin_nn : 0 ≤ hS.isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := hS.eigenvalues₀_nonneg _
  have hs1 : hS.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        (∑ j : n, v j ⬝ᵥ v j) ≤
      ∑ j : n, v j ⬝ᵥ (Matrix.lqrControlHessian B R Pnext *ᵥ v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ eigenvalues₀_last_mul_dotProduct_le_sc hS.isHermitian _
  have hs2 : hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖X‖ ^ 2 ≤
      ∑ j : n, v j ⬝ᵥ v j := by
    rw [h2, ← h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ eigenvalues₀_last_mul_dotProduct_le_sc hS₀.isHermitian _
  rw [h1, rhpgStrongConvexity_apply]; nlinarith

/-- Rayleigh-quotient upper bound for `rhpgStageHessian`. -/
theorem inner_rhpgStageHessian_le_rhpgSmoothness (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef)
    (hS₀ : S₀.PosSemidef) (X : Matrix m n ℝ) :
    ⟪X, rhpgStageHessian B R Pnext S₀ X⟫_ℝ ≤
      rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm * ‖X‖ ^ 2 := by
  obtain ⟨v, h1, h2, h3⟩ := inner_rhpgStageHessian_eq_sums B hS₀ X
  have hSmax_nn : 0 ≤ hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hS.eigenvalues₀_nonneg _
  have hs1 : ∑ j : n, v j ⬝ᵥ (Matrix.lqrControlHessian B R Pnext *ᵥ v j) ≤
      hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (∑ j : n, v j ⬝ᵥ v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ dotProduct_mulVec_le_eigenvalues₀_zero_sc hS.isHermitian _
  have hs2 : ∑ j : n, v j ⬝ᵥ v j ≤
      hS₀.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * ‖X‖ ^ 2 := by
    rw [h2, ← h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ dotProduct_mulVec_le_eigenvalues₀_zero_sc hS₀.isHermitian _
  rw [h1, rhpgSmoothness_apply]; nlinarith

/-- Strong convexity of `rhpgStageCost` on `Matrix m n ℝ` with Frobenius norm for `h < N`. -/
theorem isStronglyConvex_rhpgStageCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (hS₀ : S₀.PosDef) {N h : ℕ} (hh : h < N)
    (Ktail : ℕ → Matrix m n ℝ) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS : (Matrix.lqrControlHessian B R Pnext).PosDef :=
      Matrix.posDef_lqrControlHessian B hR (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail _)
    StrongConvexOn Set.univ
      (rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm)
      (rhpgStageCost A B Q R QN S₀ N Ktail h) := by
  intro Pnext hS
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hcost : rhpgStageCost A B Q R QN S₀ N Ktail h =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) := funext fun Kh ↦
    rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail Kh
  rw [hcost]
  exact strongConvexOn_frobInner_iff.mp <| Optimization.strongConvexOn_quadFun _ _
    (isSymmetric_rhpgStageHessian B hR.isHermitian.isSymm hPnext.isHermitian.isSymm
      hS₀.isHermitian.isSymm)
    _ (rhpgStrongConvexity_mul_norm_sq_le B hS.posSemidef hS₀.posSemidef)

/-- Smoothness of `rhpgStageCost` on `Matrix m n ℝ` with Frobenius norm for `h < N`. -/
theorem isSmooth_rhpgStageCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {QN S₀ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQN : QN.PosSemidef) (hS₀ : S₀.PosDef) {N h : ℕ} (hh : h < N)
    (Ktail : ℕ → Matrix m n ℝ) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS : (Matrix.lqrControlHessian B R Pnext).PosSemidef :=
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail _)).posSemidef
    TauCeti.HasLipschitzGrad (rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm)
      (rhpgStageCost A B Q R QN S₀ N Ktail h)
      (rhpgStageGrad A B Q R QN S₀ N Ktail h) := by
  intro Pnext hS
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hS_pos : (Matrix.lqrControlHessian B R Pnext).PosDef :=
    Matrix.posDef_lqrControlHessian B hR hPnext
  have hcost : rhpgStageCost A B Q R QN S₀ N Ktail h =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) := funext fun Kh ↦
    rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail Kh
  rw [hcost, show rhpgStageGrad A B Q R QN S₀ N Ktail h =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) from rfl]
  have hL_nn : 0 ≤ rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm := by
    rw [rhpgSmoothness_apply]
    exact mul_nonneg (mul_nonneg two_pos.le (hS.eigenvalues₀_nonneg _))
      (hS₀.posSemidef.eigenvalues₀_nonneg _)
  have hpsd : ∀ v : Matrix m n ℝ, 0 ≤ ⟪v, rhpgStageHessian B R Pnext S₀ v⟫_ℝ := fun v ↦
    (mul_nonneg (rhpgStrongConvexity_pos hS_pos hS₀).le (sq_nonneg _)).trans
      (rhpgStrongConvexity_mul_norm_sq_le B hS hS₀.posSemidef v)
  exact Optimization.hasLipschitzGrad_quadFun _ _
    (isSymmetric_rhpgStageHessian B hR.isHermitian.isSymm hPnext.isHermitian.isSymm
      hS₀.isHermitian.isSymm)
    hL_nn hpsd (inner_rhpgStageHessian_le_rhpgSmoothness B hS hS₀.posSemidef)

end SmoothnessAndStrongConvexity
end FrobeniusQuadratic

/-! ### Section 2: Spherical Two-Point Estimator, Iterates, Filtration & Lemma C.1 -/

section TwoPointAndLemmaC1

open scoped Matrix.Norms.Frobenius

private lemma frob_smul_eq' {n m : Type*} [Fintype n] [Fintype m] (c : ℝ) (x : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        (@SMulZeroClass.toSMul ℝ (Matrix m n ℝ) _
          (@DistribSMul.toSMulZeroClass ℝ (Matrix m n ℝ) _
            (@DistribMulAction.toDistribSMul ℝ (Matrix m n ℝ) _ _
              (@Module.toDistribMulAction ℝ (Matrix m n ℝ) _ _
                Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule))))) c x = c • x :=
  frob_smul_eq c x

private noncomputable def frobLinearEquiv (m n : Type*) [Fintype m] [Fintype n] :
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
        rw [frob_smul_eq, e.map_smul])
    e.symm e.left_inv e.right_inv

/-- Borel space instance on `Matrix m n ℝ` with the scoped Frobenius topology. -/
local instance instBorelSpaceMatrixFrobenius (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] ↦
      BorelSpace E) (E := Matrix m n ℝ) :=
  @Matrix.instBorelSpaceOfCountableOfSecondCountableTopology m n ℝ _ _ _ _ _ _

/-- Finite-dimensional real vector space instance on `Matrix m n ℝ` with the Frobenius norm. -/
local instance instFiniteDimensionalMatrixFrobenius (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ↦
      FiniteDimensional ℝ E) (E := Matrix m n ℝ) :=
  @LinearEquiv.finiteDimensional ℝ (EuclideanSpace ℝ (m × n)) Real.instDivisionRing
    inferInstance inferInstance (Matrix m n ℝ)
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (frobLinearEquiv m n).symm inferInstance

/-- Continuous `enorm` instance on `Matrix m n ℝ` with the scoped Frobenius norm. -/
noncomputable local instance instContinuousENormMatrixFrobenius (m n : Type*)
    [Fintype m] [Fintype n] : ContinuousENorm (Matrix m n ℝ) :=
  ⟨ENNReal.continuous_coe.comp continuous_nnNorm⟩

/-- Probability-measure instance for `TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)`. -/
noncomputable local instance instIsProbSphereMatrixFrobenius (m n : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)) :=
  @TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (Matrix m n ℝ) _ _ _ _ _ inferInstance

section EstimatorAndMoments

private lemma finrank_matrix_frobenius_inner (m n : Type*) [Fintype m] [Fintype n] :
    @Module.finrank ℝ (Matrix m n ℝ) Real.semiring
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule =
      Fintype.card m * Fintype.card n := by
  have h := @LinearEquiv.finrank_eq ℝ (Matrix m n ℝ) (EuclideanSpace ℝ (m × n)) Real.semiring
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance inferInstance
    (frobLinearEquiv m n)
  rw [finrank_euclideanSpace, Fintype.card_prod] at h; exact h

variable {n m Ω₀ : Type*} [Fintype n] [Fintype m]

private lemma matrixFrobeniusEquiv_inner (X Y : Matrix m n ℝ) :
    ⟪Matrix.matrixFrobeniusEquiv m n X, Matrix.matrixFrobeniusEquiv m n Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  simp [Matrix.matrixFrobeniusEquiv_def, EuclideanSpace.inner_eq_star_dotProduct,
    Fintype.sum_prod_type, dotProduct, mul_comm]

private noncomputable def mkHE (B : Matrix n m ℝ) (R : Matrix m m ℝ)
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

private lemma mkHE_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Pnext S₀ : Matrix n n ℝ) (y : EuclideanSpace ℝ (m × n)) :
    mkHE B R Pnext S₀ y =
      Matrix.matrixFrobeniusEquiv m n
        (rhpgStageHessian B R Pnext S₀ ((Matrix.matrixFrobeniusEquiv m n).symm y)) := rfl

private lemma mkHE_isSymmetric (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {Pnext S₀ : Matrix n n ℝ} (hR : R.IsSymm) (hPnext : Pnext.IsSymm) (hS₀ : S₀.IsSymm) :
    LinearMap.IsSymmetric (mkHE B R Pnext S₀ :
      EuclideanSpace ℝ (m × n) →ₗ[ℝ] EuclideanSpace ℝ (m × n)) := fun x y ↦ by
  let e := Matrix.matrixFrobeniusEquiv m n
  change ⟪e (rhpgStageHessian B R Pnext S₀ (e.symm x)), y⟫_ℝ =
    ⟪x, e (rhpgStageHessian B R Pnext S₀ (e.symm y))⟫_ℝ
  rw [show y = e (e.symm y) from (e.apply_symm_apply y).symm,
    show x = e (e.symm x) from (e.apply_symm_apply x).symm,
    matrixFrobeniusEquiv_inner, matrixFrobeniusEquiv_inner,
    e.apply_symm_apply x, e.apply_symm_apply y]
  exact isSymmetric_rhpgStageHessian B hR hPnext hS₀ (e.symm x) (e.symm y)

private lemma norm_mkHE_le (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (Pnext S₀ : Matrix n n ℝ) :
    ‖mkHE B R Pnext S₀‖ ≤ 2 * ‖Matrix.lqrControlHessian B R Pnext‖ * ‖S₀‖ := by
  let e := Matrix.matrixFrobeniusEquiv m n
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  change ‖e ((2 : ℝ) • (Matrix.lqrControlHessian B R Pnext * e.symm y * S₀))‖ ≤ _
  rw [e.norm_map, norm_smul, Real.norm_of_nonneg two_pos.le]
  calc 2 * ‖Matrix.lqrControlHessian B R Pnext * e.symm y * S₀‖
      ≤ 2 * (‖Matrix.lqrControlHessian B R Pnext * e.symm y‖ * ‖S₀‖) :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) two_pos.le
    _ ≤ 2 * (‖Matrix.lqrControlHessian B R Pnext‖ * ‖e.symm y‖ * ‖S₀‖) := by
        gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = 2 * ‖Matrix.lqrControlHessian B R Pnext‖ * ‖S₀‖ * ‖y‖ := by rw [e.symm.norm_map]; ring

/-- Spherical two-point zeroth-order gradient estimator $\tilde{\nabla} J_h(K_h)$
(`algorithm.tex` Alg. 1, Eq. `(3.3)`). -/
noncomputable def rhpgTwoPointGrad (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (x₀ : Ω₀ → n → ℝ) (Kh : Matrix m n ℝ)
    (p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) : Matrix m n ℝ :=
  NonsmoothOptimization.twoPointEstimator
    (fun K' ↦ rhpgStageSampleCost A B Q R QN N Ktail h K' (x₀ p.2)) r Kh (p.1 : Matrix m n ℝ)

/-- Definitional formula for `rhpgTwoPointGrad`. -/
theorem rhpgTwoPointGrad_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (x₀ : Ω₀ → n → ℝ) (Kh : Matrix m n ℝ)
    (p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p =
      NonsmoothOptimization.twoPointEstimator
        (fun K' ↦ rhpgStageSampleCost A B Q R QN N Ktail h K' (x₀ p.2)) r Kh
        (p.1 : Matrix m n ℝ) := rfl

/-- Evaluation formula for `rhpgTwoPointGrad`. -/
@[simp, grind =]
lemma rhpgTwoPointGrad_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (x₀ : Ω₀ → n → ℝ) (Kh : Matrix m n ℝ)
    (p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p =
      NonsmoothOptimization.twoPointEstimator
        (fun K' ↦ rhpgStageSampleCost A B Q R QN N Ktail h K' (x₀ p.2)) r Kh
        (p.1 : Matrix m n ℝ) := rfl

/-- Explicit matrix formula matching Algorithm 1 for `rhpgTwoPointGrad`. -/
theorem rhpgTwoPointGrad_eq_formula (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (x₀ : Ω₀ → n → ℝ) (Kh : Matrix m n ℝ)
    (p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p =
      (((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (2 * r) *
        (rhpgStageSampleCost A B Q R QN N Ktail h (Kh + r • (p.1 : Matrix m n ℝ)) (x₀ p.2) -
          rhpgStageSampleCost A B Q R QN N Ktail h
            (Kh - r • (p.1 : Matrix m n ℝ)) (x₀ p.2))) • (p.1 : Matrix m n ℝ) := by
  rw [rhpgTwoPointGrad_apply, NonsmoothOptimization.twoPointEstimator_def,
    finrank_matrix_frobenius_inner m n]
  simp only [frob_smul_eq']
  rw [smul_smul]

private lemma rhpgTwoPointGrad_equiv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ)
    (r : ℝ) (x₀ : Ω₀ → n → ℝ) (Kh : Matrix m n ℝ) (u : Metric.sphere (0 : Matrix m n ℝ) 1)
    (ω₀ : Ω₀) :
    let e := Matrix.matrixFrobeniusEquiv m n
    let uE : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 := ⟨e u.1, by simp [e.norm_map]⟩
    e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh (u, ω₀)) =
      NonsmoothOptimization.twoPointEstimator
        (fun y ↦ rhpgStageSampleCost A B Q R QN N Ktail h (e.symm y) (x₀ ω₀)) r (e Kh) uE := by
  intro e uE
  rw [rhpgTwoPointGrad_eq_formula, NonsmoothOptimization.twoPointEstimator_def,
    finrank_euclideanSpace, Fintype.card_prod, e.map_smul, smul_smul]
  have hplus : Kh + r • (u : Matrix m n ℝ) =
      e.symm (e Kh + r • (uE : EuclideanSpace ℝ (m × n))) := by simp [uE, e]
  have hminus : Kh - r • (u : Matrix m n ℝ) =
      e.symm (e Kh - r • (uE : EuclideanSpace ℝ (m × n))) := by simp [uE, e]
  rw [hplus, hminus]

private lemma vecMulVec_frob_norm_eq (x : n → ℝ) :
    ‖Matrix.vecMulVec x x‖ = ∑ i : n, (x i) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsq : ∑ i : n, ∑ j : n, ‖Matrix.vecMulVec x x i j‖ ^ (2 : ℝ) = (∑ i : n, (x i) ^ 2) ^ 2 := by
    have h1 : ∀ i j : n, ‖Matrix.vecMulVec x x i j‖ ^ (2 : ℝ) = (x i) ^ 2 * (x j) ^ 2 :=
      fun i j ↦ by simp [Matrix.vecMulVec_apply, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  rw [hsq, Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma integrable_vecMulVec_norm [MeasurableSpace Ω₀] {ν : Measure Ω₀} {x₀ : Ω₀ → n → ℝ}
    (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν) :
    Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖) ν := by
  simp_rw [vecMulVec_frob_norm_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using (hx₀ i).integrable_norm_pow two_ne_zero

/-- Fourth-moment integrability implies square integrability of the rank-one sample covariance. -/
theorem integrable_vecMulVec_norm_sq [MeasurableSpace Ω₀] {ν : Measure Ω₀} {x₀ : Ω₀ → n → ℝ}
    (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν) :
    Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2) ν := by
  have h4 : ∀ i : n, Integrable (fun ω₀ ↦ (x₀ ω₀ i) ^ 4) ν := fun i ↦ by
    simpa only [Real.norm_eq_abs, show ∀ a : ℝ, |a| ^ 4 = a ^ 4 from fun a ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using
      (hx₀ i).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hmeas : AEStronglyMeasurable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2) ν := by
    simp_rw [vecMulVec_frob_norm_eq]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (hx₀ i).aestronglyMeasurable.pow 2).pow 2
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((h4 i).add (h4 j)).div_const 2).mono' hmeas (ae_of_all _ fun ω₀ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.add_apply]
  have hsq_eq : x₀ ω₀ i * x₀ ω₀ j * (x₀ ω₀ i * x₀ ω₀ j) = (x₀ ω₀ i) ^ 2 * (x₀ ω₀ j) ^ 2 := by ring
  change x₀ ω₀ i * x₀ ω₀ j * (x₀ ω₀ i * x₀ ω₀ j) ≤ (x₀ ω₀ i ^ 4 + x₀ ω₀ j ^ 4) / 2
  rw [hsq_eq]; nlinarith [sq_nonneg ((x₀ ω₀ i) ^ 2 - (x₀ ω₀ j) ^ 2)]

private lemma norm_rhpgStageLin_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Pnext S₀ : Matrix n n ℝ) :
    ‖rhpgStageLin A B Pnext S₀‖ ≤ 2 * ‖Bᵀ * Pnext * A‖ * ‖S₀‖ := by
  rw [rhpgStageLin_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
  calc 2 * ‖Bᵀ * Pnext * A * S₀‖ ≤ 2 * (‖Bᵀ * Pnext * A‖ * ‖S₀‖) :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) two_pos.le
    _ = 2 * ‖Bᵀ * Pnext * A‖ * ‖S₀‖ := by ring

/-- Pointwise Frobenius-norm upper bound on the two-point spherical gradient estimator. -/
theorem norm_rhpgTwoPointGrad_pt_le (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hQN : QN.IsSymm) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (x₀ : Ω₀ → n → ℝ) (K : Matrix m n ℝ) (u : Metric.sphere (0 : Matrix m n ℝ) 1) (ω₀ : Ω₀) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    ‖rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ K (u, ω₀)‖ ≤
      (Fintype.card m * Fintype.card n : ℕ) *
        (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖K‖) *
          ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖) := by
  classical
  intro Pnext; let e := Matrix.matrixFrobeniusEquiv m n
  have hPnext := isSymm_rhpgLyap A B hQ hR hQN N Ktail (h + 1)
  set S_ω := Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)
  have hS_ω : S_ω.IsSymm := Matrix.ext fun _ _ ↦ mul_comm _ _
  let uE : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 := ⟨e u.1, by simp [e.norm_map]⟩
  have hcost : (fun y : EuclideanSpace ℝ (m × n) ↦
      rhpgStageSampleCost A B Q R QN N Ktail h (e.symm y) (x₀ ω₀)) =
      Optimization.quadFun (rhpgStageConst A Q Pnext S_ω) (e (rhpgStageLin A B Pnext S_ω))
        (mkHE B R Pnext S_ω) := funext fun y ↦ by
    rw [rhpgStageSampleCost_eq_quadFun A B hQ hR hQN hh Ktail (e.symm y) (x₀ ω₀),
      Optimization.quadFun_apply, Optimization.quadFun_apply, mkHE_apply,
      ← matrixFrobeniusEquiv_inner (e.symm y), e.apply_symm_apply y,
      ← matrixFrobeniusEquiv_inner (rhpgStageLin A B Pnext S_ω) (e.symm y), e.apply_symm_apply y]
  rw [← e.norm_map, rhpgTwoPointGrad_equiv, hcost, NonsmoothOptimization.twoPointEstimator_def,
    Optimization.quadFun_add_sub_quadFun_sub (mkHE_isSymmetric B hR hPnext hS_ω),
    finrank_euclideanSpace, Fintype.card_prod, smul_smul]
  have hsc : ((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (2 * r) *
      (2 * r * ⟪Optimization.quadFunGrad (e (rhpgStageLin A B Pnext S_ω)) (mkHE B R Pnext S_ω)
        (e K), (uE : EuclideanSpace ℝ (m × n))⟫_ℝ) =
      (Fintype.card m * Fintype.card n : ℕ) *
        ⟪Optimization.quadFunGrad (e (rhpgStageLin A B Pnext S_ω)) (mkHE B R Pnext S_ω) (e K),
          (uE : EuclideanSpace ℝ (m × n))⟫_ℝ := by field_simp
  rw [hsc, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp uE.2, mul_one,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h1 : |⟪Optimization.quadFunGrad (e (rhpgStageLin A B Pnext S_ω)) (mkHE B R Pnext S_ω)
      (e K), (uE : EuclideanSpace ℝ (m × n))⟫_ℝ| ≤
      ‖e (rhpgStageLin A B Pnext S_ω) + mkHE B R Pnext S_ω (e K)‖ := by
    simpa [mem_sphere_zero_iff_norm.mp uE.2, Optimization.quadFunGrad_apply] using
      abs_real_inner_le_norm (Optimization.quadFunGrad (e (rhpgStageLin A B Pnext S_ω))
        (mkHE B R Pnext S_ω) (e K)) (uE : EuclideanSpace ℝ (m × n))
  have h2 : ‖e (rhpgStageLin A B Pnext S_ω) + mkHE B R Pnext S_ω (e K)‖ ≤
      ‖rhpgStageLin A B Pnext S_ω‖ + ‖mkHE B R Pnext S_ω‖ * ‖K‖ :=
    (norm_add_le _ _).trans (by
      rw [e.norm_map]; gcongr
      exact ((mkHE B R Pnext S_ω).le_opNorm (e K)).trans_eq (by rw [e.norm_map]))
  have hlin := norm_rhpgStageLin_le A B Pnext S_ω
  have hhess := norm_mkHE_le B R Pnext S_ω
  have hK_nn : 0 ≤ ‖K‖ := norm_nonneg K
  nlinarith [h1.trans h2]

variable [MeasurableSpace Ω₀]

private lemma stage_integrable_b_H (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (Pnext : Matrix n n ℝ) {ν : Measure Ω₀}
    {x₀ : Ω₀ → n → ℝ} (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν) :
    let e := Matrix.matrixFrobeniusEquiv m n
    let Sω : Ω₀ → Matrix n n ℝ := fun ω₀ ↦ Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)
    let bE : Ω₀ → EuclideanSpace ℝ (m × n) := fun ω₀ ↦ e (rhpgStageLin A B Pnext (Sω ω₀))
    let HE : Ω₀ → EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n) :=
      fun ω₀ ↦ mkHE B R Pnext (Sω ω₀)
    Integrable bE ν ∧ Integrable HE ν ∧
      ∫ ω₀, bE ω₀ ∂ν = e (rhpgStageLin A B Pnext (vecSecondMoment ν x₀)) ∧
      ∀ K : Matrix m n ℝ,
        (∫ ω₀, HE ω₀ ∂ν) (e K) = e (rhpgStageHessian B R Pnext (vecSecondMoment ν x₀) K) := by
  classical
  intro e Sω bE HE; let en := Matrix.matrixFrobeniusEquiv n n
  have hS_int : Integrable (fun ω₀ ↦ en (Sω ω₀)) ν := by
    refine (integrable_finsetSum Finset.univ fun p : n × n ↦ fun _ ↦
      ((hx₀ p.1).integrable_mul (hx₀ p.2)).smul_const (EuclideanSpace.single p (1 : ℝ))).congr ?_
    refine ae_of_all _ fun ω₀ ↦ PiLp.ext fun q ↦ ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  let Lb : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (m × n) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ e (rhpgStageLin A B Pnext (en.symm v))
         map_add' := fun v₁ v₂ ↦ by simp [rhpgStageLin_apply, map_add, Matrix.mul_add, smul_add]
         map_smul' := fun c v ↦ by
           ext q; change (-2 : ℝ) * (Bᵀ * Pnext * A * en.symm (c • v)) q.1 q.2 =
             c * ((-2 : ℝ) * (Bᵀ * Pnext * A * en.symm v) q.1 q.2)
           simp only [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
           have hsm : en.symm (c • v) k q.2 = c * en.symm v k q.2 := by simp
           rw [hsm]; ring } : EuclideanSpace ℝ (n × n) →ₗ[ℝ] EuclideanSpace ℝ (m × n))
  let LH : EuclideanSpace ℝ (n × n) →L[ℝ]
      (EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n)) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ mkHE B R Pnext (en.symm v)
         map_add' := fun v₁ v₂ ↦ ContinuousLinearMap.ext fun y ↦ PiLp.ext fun q ↦ by
           change 2 * (Matrix.lqrControlHessian B R Pnext * e.symm y *
               (en.symm v₁ + en.symm v₂)) q.1 q.2 =
             2 * (Matrix.lqrControlHessian B R Pnext * e.symm y * en.symm v₁) q.1 q.2 +
               2 * (Matrix.lqrControlHessian B R Pnext * e.symm y * en.symm v₂) q.1 q.2
           simp [Matrix.mul_add, mul_add]
         map_smul' := fun c v ↦ ContinuousLinearMap.ext fun y ↦ PiLp.ext fun q ↦ by
           change 2 * (Matrix.lqrControlHessian B R Pnext * e.symm y * (c • en.symm v)) q.1 q.2 =
             c * (2 * (Matrix.lqrControlHessian B R Pnext * e.symm y * en.symm v) q.1 q.2)
           simp [Matrix.mul_smul, mul_left_comm] } :
        EuclideanSpace ℝ (n × n) →ₗ[ℝ] (EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n)))
  have hb_eq : bE = fun ω₀ ↦ Lb (en (Sω ω₀)) := funext fun _ ↦ rfl
  have hH_eq : HE = fun ω₀ ↦ LH (en (Sω ω₀)) := funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  have hint_en : ∫ ω₀, en (Sω ω₀) ∂ν = en (vecSecondMoment ν x₀) := by
    refine PiLp.ext fun q ↦ ?_
    rw [show (∫ ω₀, en (Sω ω₀) ∂ν).ofLp q = (EuclideanSpace.proj q) (∫ ω₀, en (Sω ω₀) ∂ν) from rfl,
      ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj q) hS_int]
    simp [en, Sω, Matrix.vecMulVec_apply, vecSecondMoment_apply]
  refine ⟨hb_eq ▸ Lb.integrable_comp hS_int, hH_eq ▸ LH.integrable_comp hS_int, ?_, fun K ↦ ?_⟩
  · rw [hb_eq, Lb.integral_comp_comm hS_int, hint_en]; rfl
  · rw [hH_eq, LH.integral_comp_comm hS_int, hint_en]
    exact ContinuousLinearMap.ext_iff.mp (show LH (en (vecSecondMoment ν x₀)) =
      mkHE B R Pnext (vecSecondMoment ν x₀) from rfl) (e K) |>.trans
      (mkHE_apply B R Pnext (vecSecondMoment ν x₀) (e K)) |>.trans (by simp [e])

private lemma inv_frob_continuous :
    Continuous ((Matrix.matrixFrobeniusEquiv m n).symm : EuclideanSpace ℝ (m × n) → Matrix m n ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : m × n ↦ ℝ) (i, j))

private lemma map_sphere_matrixFrobeniusEquiv :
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
      (frobLinearEquiv m n) e.norm_map
  have h := @LinearIsometryEquiv.map_uniformSphereMeasure
    (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace
    (instFiniteDimensionalMatrixFrobenius m n) inferInstance
    (instBorelSpaceMatrixFrobenius m n) _ _ _ _ _ φ
  convert h using 2; ext x; rfl

private lemma rhpgTwoPointGrad_prod_setup
    {ν : Measure Ω₀} [SFinite ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (Kh : Matrix m n ℝ) :
    let e := Matrix.matrixFrobeniusEquiv m n
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let Sω : Ω₀ → Matrix n n ℝ := fun ω₀ ↦ Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)
    let c : Ω₀ → ℝ := fun ω₀ ↦ rhpgStageConst A Q Pnext (Sω ω₀)
    let bE : Ω₀ → EuclideanSpace ℝ (m × n) := fun ω₀ ↦ e (rhpgStageLin A B Pnext (Sω ω₀))
    let HE : Ω₀ → EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (m × n) :=
      fun ω₀ ↦ mkHE B R Pnext (Sω ω₀)
    let F : EuclideanSpace ℝ (m × n) → Ω₀ → ℝ :=
      fun y ω₀ ↦ rhpgStageSampleCost A B Q R QN N Ktail h (e.symm y) (x₀ ω₀)
    let φ : Metric.sphere (0 : Matrix m n ℝ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 :=
      Subtype.map e fun x hx ↦ by simpa [e.norm_map] using hx
    let μ := (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν
    let μE := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))).prod ν
    (∀ y ω₀, F y ω₀ = Optimization.quadFun (c ω₀) (bE ω₀) (HE ω₀) y) ∧
    (∀ ω₀, LinearMap.IsSymmetric ((HE ω₀ : EuclideanSpace ℝ (m × n) →L[ℝ]
      EuclideanSpace ℝ (m × n)) : EuclideanSpace ℝ (m × n) →ₗ[ℝ] EuclideanSpace ℝ (m × n))) ∧
    Integrable bE ν ∧ Integrable HE ν ∧
    ∫ ω₀, bE ω₀ ∂ν = e (rhpgStageLin A B Pnext (vecSecondMoment ν x₀)) ∧
    (∀ K, (∫ ω₀, HE ω₀ ∂ν) (e K) = e (rhpgStageHessian B R Pnext (vecSecondMoment ν x₀) K)) ∧
    Continuous φ ∧ μ.map (Prod.map φ id) = μE ∧
    AEStronglyMeasurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ ↦
      NonsmoothOptimization.twoPointEstimator (fun y ↦ F y q.2) r (e Kh) q.1) μE := by
  classical
  intro e Pnext Sω c bE HE F φ μ μE
  have hPnext := isSymm_rhpgLyap A B hQ hR hQN N Ktail (h + 1)
  obtain ⟨hb_int, hH_int, hb_eq, hH_eq⟩ := stage_integrable_b_H A B R Pnext hx₀
  have hF : ∀ y ω₀, F y ω₀ = Optimization.quadFun (c ω₀) (bE ω₀) (HE ω₀) y := fun y ω₀ ↦ by
    dsimp only [F, c, bE, HE]
    rw [rhpgStageSampleCost_eq_quadFun A B hQ hR hQN hh Ktail (e.symm y) (x₀ ω₀),
      Optimization.quadFun_apply, Optimization.quadFun_apply, mkHE_apply,
      ← matrixFrobeniusEquiv_inner (e.symm y), e.apply_symm_apply y,
      ← matrixFrobeniusEquiv_inner (rhpgStageLin A B Pnext (Sω ω₀)) (e.symm y),
      e.apply_symm_apply y]
  have hsym : ∀ ω₀, LinearMap.IsSymmetric ((HE ω₀ : EuclideanSpace ℝ (m × n) →L[ℝ]
      EuclideanSpace ℝ (m × n)) : EuclideanSpace ℝ (m × n) →ₗ[ℝ] EuclideanSpace ℝ (m × n)) :=
    fun ω₀ ↦ mkHE_isSymmetric B hR hPnext (Matrix.ext fun _ _ ↦ mul_comm _ _)
  have hφ_cont : Continuous φ := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hprod_map : μ.map (Prod.map φ id) = μE := by
    rw [← Measure.map_prod_map _ _ hφ_cont.measurable measurable_id,
      map_sphere_matrixFrobeniusEquiv, Measure.map_id]
  have hg_am : AEStronglyMeasurable
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ ↦
        NonsmoothOptimization.twoPointEstimator (fun y ↦ F y q.2) r (e Kh) q.1) μE := by
    let g := fun ω₀ ↦ Optimization.quadFunGrad (bE ω₀) (HE ω₀) (e Kh)
    have hg : Integrable g ν := hb_int.add (hH_int.apply_continuousLinearMap _)
    have heq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ ↦
        NonsmoothOptimization.twoPointEstimator (fun y ↦ F y q.2) r (e Kh) q.1) =
        fun q ↦ (((Fintype.card m * Fintype.card n : ℕ) : ℝ) *
          ⟪g q.2, (q.1 : EuclideanSpace ℝ (m × n))⟫_ℝ) • (q.1 : EuclideanSpace ℝ (m × n)) := by
      ext q
      have hfun : (fun y ↦ F y q.2) = Optimization.quadFun (c q.2) (bE q.2) (HE q.2) :=
        funext fun y ↦ hF y q.2
      dsimp only [g]
      rw [hfun, NonsmoothOptimization.twoPointEstimator_def,
        Optimization.quadFun_add_sub_quadFun_sub (hsym q.2), finrank_euclideanSpace,
        Fintype.card_prod, smul_smul]
      field_simp
    rw [heq]
    have h1 : AEStronglyMeasurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ ↦
        g q.2) μE := hg.aestronglyMeasurable.comp_snd
    have h2 : AEStronglyMeasurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ ↦
        (q.1 : EuclideanSpace ℝ (m × n))) μE :=
      (continuous_subtype_val.measurable.comp measurable_fst).aestronglyMeasurable
    exact ((h1.inner h2).const_mul (((Fintype.card m * Fintype.card n : ℕ) : ℝ))).smul h2
  exact ⟨hF, hsym, hb_int, hH_int, hb_eq, hH_eq, hφ_cont, hprod_map, hg_am⟩

/-- **Exact unbiasedness of `rhpgTwoPointGrad`** (`appendix2.tex` §C.2). -/
theorem integral_rhpgTwoPointGrad_eq_rhpgStageGrad [Nonempty n] [Nonempty m]
    {ν : Measure Ω₀} [SFinite ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (Kh : Matrix m n ℝ) :
    ∫ p, rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p
        ∂((TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν) =
      rhpgStageGrad A B Q R QN (vecSecondMoment ν x₀) N Ktail h Kh := by
  classical
  let e := Matrix.matrixFrobeniusEquiv m n
  set Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let μ := (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν
  obtain ⟨hF, hsym, hb_int, hH_int, hb_eq, hH_eq, hφ_cont, hprod_map, hgE_am⟩ :=
    rhpgTwoPointGrad_prod_setup hx₀ A B hQ hR hQN hh Ktail hr Kh
  have hE := Optimization.integral_prod_twoPointEstimator_quadFun (E := EuclideanSpace ℝ (m × n))
    _ _ _ _ hF hsym hb_int hH_int hr (e Kh)
  rw [Optimization.quadFunGrad_apply, hb_eq, hH_eq Kh, ← map_add] at hE
  let gE : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ → EuclideanSpace ℝ (m × n) :=
    fun q ↦ NonsmoothOptimization.twoPointEstimator
      (fun y ↦ rhpgStageSampleCost A B Q R QN N Ktail h (e.symm y) (x₀ q.2)) r (e Kh) q.1
  let φ : Metric.sphere (0 : Matrix m n ℝ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 :=
    Subtype.map e fun x hx ↦ by simpa [e.norm_map] using hx
  have hcomp_eq : (fun p ↦ gE (Prod.map φ id p)) =
      fun p ↦ e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p) := funext fun p ↦
    (rhpgTwoPointGrad_equiv A B Q R QN N Ktail h r x₀ Kh p.1 p.2).symm
  have hg_eq_map : ∫ p, e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p) ∂μ =
      ∫ q, gE q
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))).prod ν) := by
    have hmap := integral_map (hφ_cont.measurable.prodMap measurable_id).aemeasurable
      (by rw [hprod_map]; exact hgE_am)
    rw [hprod_map] at hmap
    change ∫ q, gE q
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))).prod ν) =
      ∫ p, gE (Prod.map φ id p) ∂μ at hmap
    exact (hmap.trans (by rw [hcomp_eq])).symm
  have hg_am : AEStronglyMeasurable (fun p ↦ e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p))
      μ := by
    rw [← hcomp_eq]
    have hmp : MeasurePreserving (Prod.map φ id) μ
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))).prod ν) :=
      ⟨hφ_cont.measurable.prodMap measurable_id, hprod_map⟩
    exact hgE_am.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hdom : Integrable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦
      (Fintype.card m * Fintype.card n : ℕ) *
        (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖) *
          ‖Matrix.vecMulVec (x₀ p.2) (x₀ p.2)‖)) μ := by
    let f : Ω₀ → ℝ := fun ω₀ ↦ (Fintype.card m * Fintype.card n : ℕ) *
      (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖) *
        ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖)
    have hf : Integrable f ν := by
      simpa only [f, mul_assoc] using (integrable_vecMulVec_norm hx₀).const_mul
        ((Fintype.card m * Fintype.card n : ℕ) *
          (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖)))
    have : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)) :=
      instIsProbSphereMatrixFrobenius m n
    exact hf.comp_snd (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ))
  have he_int : Integrable (fun p ↦ e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p)) μ :=
    hdom.mono' hg_am (ae_of_all _ fun p ↦ by
      have hbd := norm_rhpgTwoPointGrad_pt_le A B hQ hR hQN hh Ktail hr x₀ Kh p.1 p.2
      rw [← e.norm_map] at hbd; exact hbd)
  have hinv_am : AEStronglyMeasurable (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh) μ := by
    have heq : rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh =
        fun p ↦ e.symm (e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p)) :=
      funext fun p ↦ (e.left_inv _).symm
    rw [heq]; exact inv_frob_continuous.comp_aestronglyMeasurable hg_am
  have hg_int : Integrable (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh) μ :=
    hdom.mono' hinv_am (ae_of_all _ fun p ↦
      norm_rhpgTwoPointGrad_pt_le A B hQ hR hQN hh Ktail hr x₀ Kh p.1 p.2)
  apply @ext_inner_left ℝ (Matrix m n ℝ) _ _ _ _
  intro Z; rw [← integral_inner hg_int Z]
  have hinner_eq : (fun p ↦ ⟪Z, rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p⟫_ℝ) =
      fun p ↦ ⟪e Z, e (rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p)⟫_ℝ :=
    funext fun p ↦ (matrixFrobeniusEquiv_inner Z _).symm
  rw [hinner_eq, integral_inner he_int (e Z), hg_eq_map, hE, matrixFrobeniusEquiv_inner,
    rhpgStageGrad_def, Optimization.quadFunGrad_apply]

/-- **Second-moment bound for `rhpgTwoPointGrad`** (`appendix2.tex` §C.1–C.2). -/
theorem integral_norm_sq_rhpgTwoPointGrad_le [Nonempty n] [Nonempty m]
    {ν : Measure Ω₀} [IsFiniteMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hQN : QN.IsSymm)
    {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (Kh : Matrix m n ℝ) :
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let B_lin := 4 * ‖Bᵀ * Pnext * A‖ ^ 2 * ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
    let B_hess := 4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 *
      ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
    ∫ p, ‖rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p‖ ^ 2
        ∂((TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν) ≤
      2 * (Fintype.card m * Fintype.card n : ℝ) * (B_lin + B_hess * ‖Kh‖ ^ 2) := by
  classical
  intro Pnext B_lin B_hess; let e := Matrix.matrixFrobeniusEquiv m n
  have hx₀2 : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν := fun i ↦ (hx₀ i).mono_exponent (by norm_num)
  obtain ⟨hF, hsym, hb_int, hH_int, _, _, hφ_cont, hprod_map, hgE_am⟩ :=
    rhpgTwoPointGrad_prod_setup hx₀2 A B hQ hR hQN hh Ktail hr Kh
  set Sω : Ω₀ → Matrix n n ℝ := fun ω₀ ↦ Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)
  have hSω2 := integrable_vecMulVec_norm_sq hx₀
  have hb2_int : Integrable (fun ω₀ ↦ ‖e (rhpgStageLin A B Pnext (Sω ω₀))‖ ^ 2) ν := by
    refine (hSω2.const_mul (4 * ‖Bᵀ * Pnext * A‖ ^ 2)).mono'
      (hb_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), e.norm_map]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_rhpgStageLin_le A B Pnext (Sω ω₀)) 2
    linarith [show (2 * ‖Bᵀ * Pnext * A‖ * ‖Sω ω₀‖) ^ 2 =
      4 * ‖Bᵀ * Pnext * A‖ ^ 2 * ‖Sω ω₀‖ ^ 2 by ring]
  have hH2_int : Integrable (fun ω₀ ↦ ‖mkHE B R Pnext (Sω ω₀)‖ ^ 2) ν := by
    refine (hSω2.const_mul (4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2)).mono'
      (hH_int.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_mkHE_le B R Pnext (Sω ω₀)) 2
    linarith [show (2 * ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Sω ω₀‖) ^ 2 =
      4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 * ‖Sω ω₀‖ ^ 2 by ring]
  have hE := Optimization.integral_prod_norm_sq_twoPointEstimator_quadFun_le
    (E := EuclideanSpace ℝ (m × n)) _ _ _ _ hF hsym hb_int hH_int hb2_int hH2_int hr (e Kh)
  rw [finrank_euclideanSpace, Fintype.card_prod, e.norm_map, Nat.cast_mul] at hE
  let gE2 : Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 × Ω₀ → ℝ :=
    fun q ↦ ‖NonsmoothOptimization.twoPointEstimator
      (fun y ↦ rhpgStageSampleCost A B Q R QN N Ktail h (e.symm y) (x₀ q.2)) r (e Kh) q.1‖ ^ 2
  let φ : Metric.sphere (0 : Matrix m n ℝ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (m × n)) 1 :=
    Subtype.map e fun x hx ↦ by simpa [e.norm_map] using hx
  have hcomp_eq : (fun p ↦ gE2 (Prod.map φ id p)) =
      fun p ↦ ‖rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p‖ ^ 2 := funext fun p ↦ by
    dsimp [gE2, Prod.map]; rw [← e.norm_map]
    exact congrArg (fun v ↦ ‖v‖ ^ 2)
      (rhpgTwoPointGrad_equiv A B Q R QN N Ktail h r x₀ Kh p.1 p.2).symm
  have hmap_int : ∫ p, ‖rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh p‖ ^ 2
      ∂((TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν) =
      ∫ q, gE2 q
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))).prod ν) := by
    have hmap := integral_map (hφ_cont.measurable.prodMap measurable_id).aemeasurable
      (by rw [hprod_map]; exact (hgE_am.norm.pow 2))
    rw [hprod_map] at hmap
    change ∫ q, gE2 q
        ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m × n))).prod ν) =
      ∫ p, gE2 (Prod.map φ id p)
        ∂((TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν) at hmap
    exact (hmap.trans (by rw [hcomp_eq])).symm
  rw [← hmap_int] at hE
  have hb_int_le : (∫ ω₀, ‖e (rhpgStageLin A B Pnext (Sω ω₀))‖ ^ 2 ∂ν) ≤ B_lin :=
    (integral_mono hb2_int (hSω2.const_mul (4 * ‖Bᵀ * Pnext * A‖ ^ 2)) fun ω₀ ↦ by
      rw [e.norm_map]; have h := pow_le_pow_left₀ (norm_nonneg _)
        (norm_rhpgStageLin_le A B Pnext (Sω ω₀)) 2; linarith).trans_eq (integral_const_mul _ _)
  have hH_int_le : (∫ ω₀, ‖mkHE B R Pnext (Sω ω₀)‖ ^ 2 ∂ν) ≤ B_hess :=
    (integral_mono hH2_int (hSω2.const_mul (4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2))
      fun ω₀ ↦ by have h := pow_le_pow_left₀ (norm_nonneg _) (norm_mkHE_le B R Pnext (Sω ω₀)) 2
                  linarith).trans_eq (integral_const_mul _ _)
  have hsum_le :
      (∫ ω₀, ‖e (rhpgStageLin A B Pnext (Sω ω₀))‖ ^ 2 ∂ν) +
        (∫ ω₀, ‖mkHE B R Pnext (Sω ω₀)‖ ^ 2 ∂ν) * ‖Kh‖ ^ 2 ≤
      B_lin + B_hess * ‖Kh‖ ^ 2 :=
    add_le_add hb_int_le (mul_le_mul_of_nonneg_right hH_int_le (sq_nonneg ‖Kh‖))
  exact hE.trans (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg two_pos.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

end EstimatorAndMoments
end TwoPointAndLemmaC1
end Papers.arxiv_2302_13144
