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
public import Papers.arxiv_2302_13144.SampleComplexity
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
import TauCeti.Topology.Instances.Matrix

/-!
# Inner-Loop RHPG Process, Filtration, Lemma C.1 & Parametric Stage Bound

Formalization of the stochastic inner-loop zeroth-order policy gradient process, product
probability spaces, canonical stage filtration, Lemma C.1, and all-horizon parametric per-stage
high-probability convergence (`arXiv:2302.13144`, `algorithm.tex` §3.2–3.3 and
`appendix2.tex` §C.1):

1. **Product probability measures, iterates & filtration (`algorithm.tex` Alg. 1, Eq. `(3.3)`)**:
   `rhpgStepMeasure`, `rhpgStageMeasure`, `rhpgMeasure`, `rhpgIterates`, `rhpgAlgorithmBack`,
   `rhpgAlgorithm`, `rhpgStageFiltration`, `stronglyAdapted_rhpgIterates`,
   `stronglyAdapted_rhpgSubopt`, `indep_eval_rhpgStageFiltration`, `integrable_rhpgIterates_sq`,
   `integrable_rhpgSubopt`.
2. **Lemma C.1 conditional expected descent (`appendix2.tex` `\label{lemma:zeroth_descent}`)**:
   `lemma_zeroth_descent` (quadratic bound on `Δ t ≤ M`) and `lemma_zeroth_descent_uncond`
   (unconditional linear-in-suboptimality descent across the entire space).
3. **Parametric stage stepsize, iteration count & all-horizon Frobenius convergence**:
   `rhpgBoundMaxStepsize`, `rhpgBoundMaxStepsize_pos`, `rhpgBoundStageIters`,
   `rhpgBoundStageIters_le`, `prop_sample_of_bounds_frobenius`.

## Main declarations

- `Papers.arxiv_2302_13144.rhpgStepMeasure`,
  `Papers.arxiv_2302_13144.rhpgStageMeasure`,
  `Papers.arxiv_2302_13144.rhpgMeasure`,
  `Papers.arxiv_2302_13144.rhpgIterates`,
  `Papers.arxiv_2302_13144.rhpgAlgorithmBack`,
  `Papers.arxiv_2302_13144.rhpgAlgorithm`,
  `Papers.arxiv_2302_13144.rhpgStageFiltration`.
- `Papers.arxiv_2302_13144.stronglyAdapted_rhpgIterates`,
  `Papers.arxiv_2302_13144.stronglyAdapted_rhpgSubopt`,
  `Papers.arxiv_2302_13144.indep_eval_rhpgStageFiltration`,
  `Papers.arxiv_2302_13144.integrable_rhpgIterates_sq`,
  `Papers.arxiv_2302_13144.integrable_rhpgSubopt`.
- `Papers.arxiv_2302_13144.lemma_zeroth_descent`,
  `Papers.arxiv_2302_13144.lemma_zeroth_descent_uncond`.
- `Papers.arxiv_2302_13144.rhpgBoundMaxStepsize`,
  `Papers.arxiv_2302_13144.rhpgBoundMaxStepsize_pos`,
  `Papers.arxiv_2302_13144.rhpgBoundStageIters`,
  `Papers.arxiv_2302_13144.rhpgBoundStageIters_le`,
  `Papers.arxiv_2302_13144.prop_sample_of_bounds_frobenius`.

## Source correspondence

In `arXiv:2302.13144`:
- `algorithm.tex` (`\label{alg:DP}`, `\label{eqn:PG}` / Eq. `(3.3)`): `rhpgIterates`,
  `rhpgAlgorithmBack`, `rhpgAlgorithm`.
- `appendix2.tex`: `lemma_zeroth_descent`, `lemma_zeroth_descent_uncond`,
  `rhpgBoundMaxStepsize`, `rhpgBoundStageIters`, `prop_sample_of_bounds_frobenius`.

## Formalization Notes

None for Lemma C.1 and the parametric stage descent bound (stage-wise Proposition 3.4 follows in
`Papers.arxiv_2302_13144.RhpgSampleComplexity`, and the end-to-end $N$-stage theorem in
`Papers.arxiv_2302_13144.RhpgConvergence`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2302_13144

/-! ### Section 1: Inner-Loop Zeroth-Order PG Process, Filtration, Lemma C.1 & Frobenius Prop 3.4 -/

section InnerLoopAndLemmaC1

open scoped Matrix.Norms.Frobenius

private lemma frob_smul_eq_stage {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (x : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x = c • x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hs1 := @inner_smul_left ℝ (Matrix m n ℝ) _ _ _ x z c
  have hs2 := Matrix.frobenius_inner_smul_left c x z
  rw [conj_trivial] at hs1
  exact hs1.trans hs2.symm

private noncomputable def frobLinearEquivStage (m n : Type*) [Fintype m] [Fintype n] :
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
        rw [frob_smul_eq_stage, e.map_smul])
    e.symm e.left_inv e.right_inv

/-- Borel space instance on `Matrix m n ℝ` with the scoped Frobenius topology. -/
local instance instBorelSpaceMatrixFrobeniusStage (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] ↦
      BorelSpace E) (E := Matrix m n ℝ) :=
  @Matrix.instBorelSpaceOfCountableOfSecondCountableTopology m n ℝ _ _ _ _ _ _

/-- Finite-dimensional real vector space instance on `Matrix m n ℝ` with the Frobenius norm. -/
local instance instFiniteDimensionalMatrixFrobeniusStage (m n : Type*)
    [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ↦
      FiniteDimensional ℝ E) (E := Matrix m n ℝ) :=
  @LinearEquiv.finiteDimensional ℝ (EuclideanSpace ℝ (m × n)) Real.instDivisionRing
    inferInstance inferInstance (Matrix m n ℝ)
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (frobLinearEquivStage m n).symm inferInstance

/-- Continuous `enorm` instance on `Matrix m n ℝ` with the scoped Frobenius norm. -/
noncomputable local instance instContinuousENormMatrixFrobeniusStage (m n : Type*)
    [Fintype m] [Fintype n] : ContinuousENorm (Matrix m n ℝ) :=
  ⟨ENNReal.continuous_coe.comp continuous_nnNorm⟩

/-- Probability-measure instance for `TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)`. -/
noncomputable local instance instIsProbSphereMatrixFrobeniusStage (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)) :=
  @TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (Matrix m n ℝ) _ _ _ _ _ inferInstance

/-- Single-step product probability measure `(uniformSphereMeasure (Matrix m n ℝ)).prod ν`
governing one two-point spherical gradient sample `(U, ω₀)`. -/
noncomputable def rhpgStepMeasure (m n : Type*) [Fintype m] [Fintype n] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (ν : Measure Ω₀) :
    Measure (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :=
  (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν

/-- Definitional formula for `rhpgStepMeasure`. -/
theorem rhpgStepMeasure_def (m n : Type*) [Fintype m] [Fintype n] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (ν : Measure Ω₀) :
    rhpgStepMeasure m n ν =
      (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)).prod ν := rfl

/-- Infinite-product probability measure over inner-loop PG steps at a single stage. -/
noncomputable def rhpgStageMeasure (m n : Type*) [Fintype m] [Fintype n] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (ν : Measure Ω₀) :
    Measure (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :=
  Measure.infinitePi (fun _ : ℕ ↦ rhpgStepMeasure m n ν)

/-- Definitional formula for `rhpgStageMeasure`. -/
theorem rhpgStageMeasure_def (m n : Type*) [Fintype m] [Fintype n] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (ν : Measure Ω₀) :
    rhpgStageMeasure m n ν = Measure.infinitePi (fun _ : ℕ ↦ rhpgStepMeasure m n ν) := rfl

/-- Infinite-product probability measure across all stages `h : ℕ` of Algorithm 1. -/
noncomputable def rhpgMeasure (m n : Type*) [Fintype m] [Fintype n] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (ν : Measure Ω₀) :
    Measure (ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :=
  Measure.infinitePi (fun _ : ℕ ↦ rhpgStageMeasure m n ν)

/-- Definitional formula for `rhpgMeasure`. -/
theorem rhpgMeasure_def (m n : Type*) [Fintype m] [Fintype n] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (ν : Measure Ω₀) :
    rhpgMeasure m n ν = Measure.infinitePi (fun _ : ℕ ↦ rhpgStageMeasure m n ν) := rfl

/-- Probability-measure instance for `rhpgStepMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgStepMeasureStage (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgStepMeasure m n ν) := by
  rw [rhpgStepMeasure_def]; infer_instance

/-- Probability-measure instance for `rhpgStageMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgStageMeasureStage (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgStageMeasure m n ν) := by
  rw [rhpgStageMeasure_def]; infer_instance

/-- Probability-measure instance for `rhpgMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgMeasureStage (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgMeasure m n ν) := by
  rw [rhpgMeasure_def]; infer_instance

section IteratesAndFiltration

variable {n m Ω₀ : Type*} [Fintype n] [Fintype m]

/-- Inner-loop zeroth-order policy gradient iterates $K_{h,t}$ (`algorithm.tex` Eq. `(3.3)`):
$K_{h,0} = K_{\mathrm{init}}$ and $K_{h,t+1} = K_{h,t} - \eta \tilde{\nabla} J_h(K_{h,t})$. -/
noncomputable def rhpgIterates (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (r η : ℝ) (x₀ : Ω₀ → n → ℝ) (Kinit : Matrix m n ℝ) :
    ℕ → (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → Matrix m n ℝ
  | 0, _ => Kinit
  | t + 1, ω =>
      let Kt := rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω
      Kt - η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kt (ω t)

/-- Recursive characterization of `rhpgIterates`. -/
theorem rhpgIterates_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (r η : ℝ) (x₀ : Ω₀ → n → ℝ) (Kinit : Matrix m n ℝ) (t : ℕ)
    (ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω = match t with
      | 0 => Kinit
      | k + 1 =>
          let Kk := rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k ω
          Kk - η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kk (ω k) := by
  cases t <;> rfl

/-- Initial iterate `rhpgIterates ... 0 ω = Kinit`. -/
@[simp, grind =]
lemma rhpgIterates_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (r η : ℝ) (x₀ : Ω₀ → n → ℝ) (Kinit : Matrix m n ℝ)
    (ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit 0 ω = Kinit := rfl

/-- One-step recursion for `rhpgIterates`. -/
@[simp, grind =]
lemma rhpgIterates_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (r η : ℝ) (x₀ : Ω₀ → n → ℝ) (Kinit : Matrix m n ℝ) (t : ℕ)
    (ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit (t + 1) ω =
      rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω -
        η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω) (ω t) := rfl

/-- Backward dynamic-programming recursion for Algorithm 1 (`algorithm.tex` Alg. 1): runs
stage `s = N - (d + 1)` from `Kinit s` for `T s` zeroth-order PG steps using the tail policies
computed in steps `0, ..., d - 1`. -/
noncomputable def rhpgAlgorithmBack (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    ℕ → ℕ → Matrix m n ℝ
  | 0, s => Kinit s
  | d + 1, s =>
      let Ktail := rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d
      if s = N - (d + 1) then
        rhpgIterates A B Q R QN N Ktail s (r s) (η s) x₀ (Kinit s) (T s) (ω s)
      else Ktail s

/-- Initial step of `rhpgAlgorithmBack`. -/
@[simp, grind =]
lemma rhpgAlgorithmBack_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) (s : ℕ) :
    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω 0 s = Kinit s := rfl

/-- Recursive step of `rhpgAlgorithmBack`. -/
@[simp, grind =]
lemma rhpgAlgorithmBack_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) (d s : ℕ) :
    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) s =
      let Ktail := rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d
      if s = N - (d + 1) then
        rhpgIterates A B Q R QN N Ktail s (r s) (η s) x₀ (Kinit s) (T s) (ω s)
      else Ktail s := rfl

/-- Complete sequence of feedback policies produced by Algorithm 1 over horizon `N`; stage `0`
(`rhpgAlgorithm ... ω 0`) is the returned control policy $K_{0, T_0}$. -/
noncomputable def rhpgAlgorithm (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    ℕ → Matrix m n ℝ :=
  rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω N

/-- Definitional formula for `rhpgAlgorithm`. -/
theorem rhpgAlgorithm_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) :
    rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω =
      rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω N := rfl

/-- Evaluation formula for `rhpgAlgorithm`. -/
@[simp, grind =]
lemma rhpgAlgorithm_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) (s : ℕ) :
    rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω s =
      rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω N s := rfl

end IteratesAndFiltration

/-- Stage filtration `0 ↦ ⊥`, `k + 1 ↦ Filtration.piLE k` on the inner-loop product space. -/
noncomputable def rhpgStageFiltration (m n Ω₀ : Type*) [Fintype m] [Fintype n]
    [MeasurableSpace Ω₀] :
    Filtration ℕ (inferInstance :
      MeasurableSpace (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀)) where
  seq
    | 0 => ⊥
    | k + 1 => MeasureTheory.Filtration.piLE k
  mono' := fun i j hij ↦ by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact MeasureTheory.Filtration.piLE.mono (Nat.succ_le_succ_iff.mp hij)
  le' := fun i ↦ by
    cases i with
    | zero => exact bot_le
    | succ i => exact MeasureTheory.Filtration.piLE.le i

/-- `rhpgStageFiltration` at time `0` is `⊥`. -/
@[simp, grind =]
lemma rhpgStageFiltration_zero (m n Ω₀ : Type*) [Fintype m] [Fintype n] [MeasurableSpace Ω₀] :
    rhpgStageFiltration m n Ω₀ 0 = ⊥ := rfl

/-- `rhpgStageFiltration` at time `k + 1` is `Filtration.piLE k`. -/
@[simp, grind =]
lemma rhpgStageFiltration_succ (m n Ω₀ : Type*) [Fintype m] [Fintype n] [MeasurableSpace Ω₀]
    (k : ℕ) :
    rhpgStageFiltration m n Ω₀ (k + 1) = MeasureTheory.Filtration.piLE k := rfl

section StageProcessMeasurability

variable {n m Ω₀ : Type*} [Fintype n] [Fintype m]

private lemma continuous_closedLoopStateTV_prod (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (s : ℕ) :
    Continuous (fun p : Matrix m n ℝ × (n → ℝ) ↦
      closedLoopStateTV A B (fun t ↦ if t = 0 then p.1 else Ktail (h + t)) p.2 s) := by
  induction s with
  | zero => simp only [closedLoopStateTV_zero]; exact continuous_snd
  | succ s ih =>
    simp only [closedLoopStateTV_succ]
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hK : Continuous (fun p : Matrix m n ℝ × (n → ℝ) ↦
        (A - B * (if s = 0 then p.1 else Ktail (h + s))) i j) := by
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte, Matrix.sub_apply, Matrix.mul_apply]
        exact continuous_const.sub (continuous_finsetSum _ fun k _ ↦
          continuous_const.mul
            ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)))
      · simp only [hs, ↓reduceIte]; exact continuous_const
    exact hK.mul ((continuous_apply j).comp ih)

private lemma continuous_rhpgStageSampleCost_prod (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) :
    Continuous (fun p : Matrix m n ℝ × (n → ℝ) ↦
      rhpgStageSampleCost A B Q R QN N Ktail h p.1 p.2) := by
  simp_rw [rhpgStageSampleCost_apply]
  refine Continuous.add (continuous_finsetSum _ fun s _ ↦ ?_) ?_
  · have hx := continuous_closedLoopStateTV_prod A B Ktail h s
    have hM : Continuous (fun p : Matrix m n ℝ × (n → ℝ) ↦
        Q + (if s = 0 then p.1 else Ktail (h + s))ᵀ * R *
          (if s = 0 then p.1 else Ktail (h + s))) := by
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte]
        refine continuous_const.add ?_
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact continuous_finsetSum _ fun l _ ↦
          (continuous_finsetSum _ fun r _ ↦
            (((continuous_apply i).comp ((continuous_apply r).comp continuous_fst)).mul
              continuous_const)).mul
            ((continuous_apply j).comp ((continuous_apply l).comp continuous_fst))
      · simp only [hs, ↓reduceIte]; exact continuous_const
    refine continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hx).mul ?_
    exact continuous_finsetSum _ fun j _ ↦
      (((continuous_apply j).comp ((continuous_apply i).comp hM)).mul
        ((continuous_apply j).comp hx))
  · have hxN := continuous_closedLoopStateTV_prod A B Ktail h (N - h)
    exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hxN).mul
      (continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hxN))

private lemma continuous_rhpgTwoPointGrad_prod (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (r : ℝ) :
    Continuous (fun q : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
      rhpgTwoPointGrad A B Q R QN N Ktail h r id q.1 (q.2.1, q.2.2)) := by
  have heq : (fun q : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
      rhpgTwoPointGrad A B Q R QN N Ktail h r id q.1 (q.2.1, q.2.2)) =
      fun q ↦ (((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (2 * r) *
        (rhpgStageSampleCost A B Q R QN N Ktail h (q.1 + r • (q.2.1 : Matrix m n ℝ)) q.2.2 -
          rhpgStageSampleCost A B Q R QN N Ktail h (q.1 - r • (q.2.1 : Matrix m n ℝ)) q.2.2)) •
        (q.2.1 : Matrix m n ℝ) := by
    ext q; exact congrFun (congrFun (rhpgTwoPointGrad_eq_formula A B Q R QN N Ktail h r id q.1
      (q.2.1, q.2.2)) _) _
  rw [heq]
  have hcost := continuous_rhpgStageSampleCost_prod A B Q R QN N Ktail h
  have hu : Continuous (fun q : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
      (q.2.1 : Matrix m n ℝ)) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun q : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
      q.2.2) := continuous_snd.comp continuous_snd
  have hr_const : Continuous (fun _ : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
      (r : ℝ)) := continuous_const
  have hplus := hcost.comp ((continuous_fst.add (hr_const.smul hu)).prodMk hx)
  have hminus := hcost.comp ((continuous_fst.sub (hr_const.smul hu)).prodMk hx)
  exact ((continuous_const.mul (hplus.sub hminus)).smul hu)

private lemma stronglyMeasurable_rhpgTwoPointGrad_prod [MeasurableSpace Ω₀] {x₀ : Ω₀ → n → ℝ}
    (hx₀ : Measurable x₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (r : ℝ) :
    StronglyMeasurable (fun q : Matrix m n ℝ × (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) ↦
      rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ q.1 q.2) := by
  have heq : (fun q : Matrix m n ℝ × (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) ↦
      rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ q.1 q.2) =
      (fun p : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
        rhpgTwoPointGrad A B Q R QN N Ktail h r id p.1 (p.2.1, p.2.2)) ∘
      fun q ↦ (q.1, q.2.1, x₀ q.2.2) := by
    ext q i j
    simp only [Function.comp_def, rhpgTwoPointGrad_eq_formula, id_eq]
  rw [heq]
  have hcont := continuous_rhpgTwoPointGrad_prod A B Q R QN N Ktail h r
  have hmeas : Measurable
      (fun p : Matrix m n ℝ × Metric.sphere (0 : Matrix m n ℝ) 1 × (n → ℝ) ↦
        rhpgTwoPointGrad A B Q R QN N Ktail h r id p.1 (p.2.1, p.2.2)) :=
    hcont.measurable
  refine (hmeas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (hx₀.comp (measurable_snd.comp measurable_snd))))).stronglyMeasurable

/-- Strong adaptedness of `rhpgIterates` to `rhpgStageFiltration m n Ω₀` when `x₀` is
measurable. -/
theorem stronglyAdapted_rhpgIterates [MeasurableSpace Ω₀] {x₀ : Ω₀ → n → ℝ} (hx₀ : Measurable x₀)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ) (h : ℕ) (r η : ℝ)
    (Kinit : Matrix m n ℝ) :
    StronglyAdapted (rhpgStageFiltration m n Ω₀)
      (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit) := by
  intro t
  induction t with
  | zero =>
    change StronglyMeasurable[⊥] (fun _ ↦ Kinit)
    exact stronglyMeasurable_const
  | succ k ih =>
    have hgrad_sm := stronglyMeasurable_rhpgTwoPointGrad_prod hx₀ A B Q R QN N Ktail h r
    have hK_sm : StronglyMeasurable[rhpgStageFiltration m n Ω₀ (k + 1)]
        (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k) :=
      ih.mono ((rhpgStageFiltration m n Ω₀).mono (Nat.le_succ k))
    have hK_meas : Measurable[rhpgStageFiltration m n Ω₀ (k + 1)]
        (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k) := hK_sm.measurable
    have hω_meas : Measurable[rhpgStageFiltration m n Ω₀ (k + 1)]
        (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω k) := by
      rw [rhpgStageFiltration_succ]
      exact MeasureTheory.Filtration.adapted_piLE k
    have hg_sm : StronglyMeasurable[rhpgStageFiltration m n Ω₀ (k + 1)]
        (fun ω ↦ rhpgTwoPointGrad A B Q R QN N Ktail h r x₀
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k ω) (ω k)) :=
      StronglyMeasurable.comp_measurable
        (g := fun ω ↦ (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k ω, ω k))
        hgrad_sm (hK_meas.prodMk hω_meas)
    have hsub := hK_sm.sub (hg_sm.const_smul η)
    change StronglyMeasurable[rhpgStageFiltration m n Ω₀ (k + 1)] (fun ω ↦
      rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k ω -
        η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k ω) (ω k))
    exact hsub

/-- Strong adaptedness of the scalar suboptimality process
`Δ t ω := rhpgStageCost ... (K t ω) - rhpgStageCost ... K_h^*` to `rhpgStageFiltration`. -/
theorem stronglyAdapted_rhpgSubopt [MeasurableSpace Ω₀] [DecidableEq m] {x₀ : Ω₀ → n → ℝ}
    (hx₀ : Measurable x₀) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN S₀ : Matrix n n ℝ) (N : ℕ) (Ktail : ℕ → Matrix m n ℝ)
    (h : ℕ) (r η : ℝ) (Kinit : Matrix m n ℝ) :
    StronglyAdapted (rhpgStageFiltration m n Ω₀)
      (fun t ω ↦
        rhpgStageCost A B Q R QN S₀ N Ktail h
            (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω) -
          rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgOptGain A B Q R QN N Ktail h)) := by
  intro t
  have hcost_cont : Continuous (fun K' : Matrix m n ℝ ↦
      rhpgStageCost A B Q R QN S₀ N Ktail h K') := by
    by_cases hh : h < N
    · simp_rw [rhpgStageCost_eq_trace_lyapunovStep A B Q R QN S₀ hh Ktail]
      refine continuous_finsetSum _ fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.lyapunovStep_def]
      refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ continuous_const
      set Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
      have hABK : Continuous (fun K' : Matrix m n ℝ ↦ (A - B * K')) :=
        continuous_const.sub (continuous_pi fun a ↦ continuous_pi fun b ↦
          continuous_finsetSum _ fun c _ ↦
            continuous_const.mul ((continuous_apply b).comp (continuous_apply c)))
      have hterm1 : Continuous (fun K' : Matrix m n ℝ ↦
          ((A - B * K')ᵀ * Pnext * (A - B * K')) i k) :=
        continuous_finsetSum _ fun a _ ↦
          (continuous_finsetSum _ fun b _ ↦
            ((continuous_apply i).comp ((continuous_apply b).comp hABK)).mul
              continuous_const).mul
            ((continuous_apply k).comp ((continuous_apply a).comp hABK))
      have hterm2 : Continuous (fun K' : Matrix m n ℝ ↦ (K'ᵀ * R * K') i k) :=
        continuous_finsetSum _ fun a _ ↦
          (continuous_finsetSum _ fun b _ ↦
            ((continuous_apply i).comp (continuous_apply b)).mul continuous_const).mul
            ((continuous_apply k).comp (continuous_apply a))
      exact (hterm1.add hterm2).add continuous_const
    · have hsub : N - h = 0 := Nat.sub_eq_zero_of_le (Nat.not_lt.mp hh)
      have hconst : (fun K' : Matrix m n ℝ ↦ rhpgStageCost A B Q R QN S₀ N Ktail h K') =
          fun _ ↦ (QN * S₀).trace := funext fun K' ↦ by
        rw [rhpgStageCost_apply, hsub, finiteLqrCost_zero]
      rw [hconst]; exact continuous_const
  have hadp : StronglyMeasurable[rhpgStageFiltration m n Ω₀ t]
      (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t) :=
    stronglyAdapted_rhpgIterates hx₀ A B Q R QN N Ktail h r η Kinit t
  exact (hcost_cont.sub continuous_const).comp_stronglyMeasurable hadp

/-- Independence of step sample `ω t` from `rhpgStageFiltration m n Ω₀ t` under
`rhpgStageMeasure m n ν`. -/
theorem indep_eval_rhpgStageFiltration [Nonempty m] [Nonempty n] [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] (t : ℕ) :
    Indep ((inferInstance :
        MeasurableSpace (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀)).comap (fun ω ↦ ω t))
      (rhpgStageFiltration m n Ω₀ t) (rhpgStageMeasure m n ν) := by
  cases t with
  | zero =>
    rw [rhpgStageFiltration_zero]
    exact ProbabilityTheory.indep_bot_right _
  | succ k =>
    rw [rhpgStageFiltration_succ, MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
    have hdisj : Disjoint ({k + 1} : Set ℕ) (Set.Iic k) := by
      rw [Set.disjoint_singleton_left]; simp
    have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ rhpgStepMeasure m n ν) hdisj
    have hcomp := hind.comp (measurable_pi_apply (⟨k + 1, rfl⟩ : ({k + 1} : Set ℕ)))
      (Measurable.of_eval fun i : Finset.Iic k ↦
        measurable_pi_apply (⟨i.1, Finset.mem_Iic.mp i.2⟩ : Set.Iic k))
    change IndepFun (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω (k + 1))
      (Preorder.frestrictLe k) (rhpgStageMeasure m n ν) at hcomp
    exact hcomp

private lemma integrable_vecMulVec_norm' [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [IsFiniteMeasure ν] {x₀ : Ω₀ → n → ℝ} (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν) :
    Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖) ν := by
  have hx2 : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 2 ν :=
    fun i ↦ (hx₀ i).mono_exponent (by norm_num)
  have hnorm_eq : ∀ x : n → ℝ, ‖Matrix.vecMulVec x x‖ = ∑ i : n, (x i) ^ 2 := fun x ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsq : ∑ i : n, ∑ j : n, ‖Matrix.vecMulVec x x i j‖ ^ (2 : ℝ) =
        (∑ i : n, (x i) ^ 2) ^ 2 := by
      have h1 : ∀ i j : n, ‖Matrix.vecMulVec x x i j‖ ^ (2 : ℝ) = (x i) ^ 2 * (x j) ^ 2 :=
        fun i j ↦ by simp [Matrix.vecMulVec_apply, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hsq, Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp_rw [hnorm_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ by
    simpa only [Real.norm_eq_abs, sq_abs] using (hx2 i).integrable_norm_pow two_ne_zero

/-- Square-norm integrability of every iterate `rhpgIterates ... t` under `rhpgStageMeasure`
when `x₀` is measurable with finite fourth moments. -/
theorem integrable_rhpgIterates_sq [Nonempty m] [Nonempty n] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ} (hx₀_meas : Measurable x₀)
    (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QN : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hQN : QN.IsSymm) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ) {r : ℝ} (hr : r ≠ 0)
    (η : ℝ) (Kinit : Matrix m n ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω‖ ^ 2)
      (rhpgStageMeasure m n ν) := by
  let μ := rhpgStageMeasure m n ν
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let c₀ : ℝ := (Fintype.card m * Fintype.card n : ℕ)
  let c₁ : ℝ := 2 * ‖Bᵀ * Pnext * A‖
  let c₂ : ℝ := 2 * ‖Matrix.lqrControlHessian B R Pnext‖
  let Sω : Ω₀ → Matrix n n ℝ := fun ω₀ ↦ Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)
  have hSω_int : Integrable (fun ω₀ ↦ ‖Sω ω₀‖ ^ 2) ν := integrable_vecMulVec_norm_sq hx₀
  induction t with
  | zero =>
    simp only [rhpgIterates_zero]
    exact integrable_const _
  | succ k ih =>
    let Kk := rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit k
    let gk : (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → Matrix m n ℝ :=
      fun ω ↦ rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ (Kk ω) (ω k)
    let Sk : (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → ℝ :=
      fun ω ↦ ‖Sω (ω k).2‖ ^ 2
    have hSk_meas : Measurable (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦
        ‖Sω p.2‖ ^ 2) := by
      have heq : (fun p : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ‖Sω p.2‖ ^ 2) =
          (fun x : n → ℝ ↦ ‖Matrix.vecMulVec x x‖ ^ 2) ∘ (x₀ ∘ Prod.snd) := rfl
      rw [heq]
      have hcont : Continuous (fun x : n → ℝ ↦ ‖Matrix.vecMulVec x x‖ ^ 2) := by
        refine (Continuous.norm (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)).pow 2
        exact (continuous_apply i).mul (continuous_apply j)
      exact hcont.measurable.comp (hx₀_meas.comp measurable_snd)
    have hSk_int : Integrable Sk μ := by
      have hmp1 : MeasurePreserving (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω k)
          μ (rhpgStepMeasure m n ν) := by
        dsimp only [μ]; rw [rhpgStageMeasure_def]
        exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rhpgStepMeasure m n ν) k
      have hmp2 : MeasurePreserving (Prod.snd : Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ → Ω₀)
          (rhpgStepMeasure m n ν) ν := by
        rw [rhpgStepMeasure_def]
        exact MeasureTheory.measurePreserving_snd
      have hmp : MeasurePreserving (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦
          (ω k).2) μ ν := hmp2.comp hmp1
      exact hmp.integrable_comp_of_integrable hSω_int
    have hind_k : Indep ((inferInstance :
        MeasurableSpace (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀)).comap (fun ω ↦ ω k))
        (rhpgStageFiltration m n Ω₀ k) μ := indep_eval_rhpgStageFiltration ν k
    have hKk_adp : StronglyMeasurable[rhpgStageFiltration m n Ω₀ k] Kk :=
      stronglyAdapted_rhpgIterates hx₀_meas A B Q R QN N Ktail h r η Kinit k
    have hKk1_adp : StronglyMeasurable[rhpgStageFiltration m n Ω₀ (k + 1)]
        (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit (k + 1)) :=
      stronglyAdapted_rhpgIterates hx₀_meas A B Q R QN N Ktail h r η Kinit (k + 1)
    have hKk_meas : Measurable[rhpgStageFiltration m n Ω₀ k] Kk :=
      @StronglyMeasurable.measurable _ _ Kk (rhpgStageFiltration m n Ω₀ k) _ _ _ _ hKk_adp
    have hmeas : Measurable[rhpgStageFiltration m n Ω₀ k] (fun ω ↦ 1 + ‖Kk ω‖ ^ 2) :=
      (measurable_const.add (continuous_norm.pow 2).measurable).comp hKk_meas
    have hind_fun : IndepFun (fun ω ↦ 1 + ‖Kk ω‖ ^ 2) Sk μ :=
      ProbabilityTheory.indep_of_indep_of_le (ProbabilityTheory.Indep.symm hind_k)
        hmeas.comap_le
        (hSk_meas.comp (Measurable.of_comap_le le_rfl)).comap_le
    have hprod_int : Integrable (fun ω ↦ (1 + ‖Kk ω‖ ^ 2) * Sk ω) μ :=
      hind_fun.integrable_mul ((integrable_const 1).add ih) hSk_int
    let Ck : ℝ := 2 * η ^ 2 * c₀ ^ 2 * (2 * c₁ ^ 2 + 2 * c₂ ^ 2)
    have hdom_int : Integrable (fun ω ↦ 2 * ‖Kk ω‖ ^ 2 + Ck * ((1 + ‖Kk ω‖ ^ 2) * Sk ω)) μ :=
      (ih.const_mul 2).add (hprod_int.const_mul Ck)
    have hKk1_sq_am : AEStronglyMeasurable
        (fun ω ↦ ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit (k + 1) ω‖ ^ 2) μ :=
      ((hKk1_adp.mono ((rhpgStageFiltration m n Ω₀).le (k + 1))).aestronglyMeasurable.norm.pow 2)
    refine hdom_int.mono' hKk1_sq_am (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), rhpgIterates_succ]
    have h1 : ‖Kk ω - η • gk ω‖ ^ 2 ≤ 2 * ‖Kk ω‖ ^ 2 + 2 * η ^ 2 * ‖gk ω‖ ^ 2 := by
      have htri : ‖Kk ω - η • gk ω‖ ≤ ‖Kk ω‖ + |η| * ‖gk ω‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le (Kk ω) (η • gk ω)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have habs : |η| ^ 2 = η ^ 2 := sq_abs η
      nlinarith [sq_nonneg (‖Kk ω‖ - |η| * ‖gk ω‖)]
    have hpt := norm_rhpgTwoPointGrad_pt_le A B hQ hR hQN hh Ktail hr x₀ (Kk ω) (ω k).1 (ω k).2
    have hgk_sq : ‖gk ω‖ ^ 2 ≤ c₀ ^ 2 * (2 * c₁ ^ 2 + 2 * c₂ ^ 2) *
        ((1 + ‖Kk ω‖ ^ 2) * Sk ω) := by
      have hpt' : ‖gk ω‖ ≤ c₀ * ((c₁ + c₂ * ‖Kk ω‖) * ‖Sω (ω k).2‖) := by
        simpa only [gk, c₀, c₁, c₂, Pnext, Sω, Prod.mk.eta] using
          hpt.trans_eq (by ring)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt' 2
      have hlin : (c₁ + c₂ * ‖Kk ω‖) ^ 2 ≤ (2 * c₁ ^ 2 + 2 * c₂ ^ 2) * (1 + ‖Kk ω‖ ^ 2) := by
        have h2 : (c₁ + c₂ * ‖Kk ω‖) ^ 2 ≤ 2 * c₁ ^ 2 + 2 * (c₂ * ‖Kk ω‖) ^ 2 := by
          nlinarith [sq_nonneg (c₁ - c₂ * ‖Kk ω‖)]
        have h3 : (c₂ * ‖Kk ω‖) ^ 2 ≤ c₂ ^ 2 * (1 + ‖Kk ω‖ ^ 2) := by
          nlinarith [sq_nonneg c₂]
        nlinarith [sq_nonneg c₁]
      have hS_nn : 0 ≤ Sk ω := sq_nonneg _
      calc ‖gk ω‖ ^ 2 ≤ c₀ ^ 2 * ((c₁ + c₂ * ‖Kk ω‖) ^ 2 * Sk ω) := by
            simpa only [mul_pow, Sk] using hsq
        _ ≤ c₀ ^ 2 * (((2 * c₁ ^ 2 + 2 * c₂ ^ 2) * (1 + ‖Kk ω‖ ^ 2)) * Sk ω) := by gcongr
        _ = c₀ ^ 2 * (2 * c₁ ^ 2 + 2 * c₂ ^ 2) * ((1 + ‖Kk ω‖ ^ 2) * Sk ω) := by ring
    have hη_nn : 0 ≤ 2 * η ^ 2 := by positivity
    have hmul : 2 * η ^ 2 * ‖gk ω‖ ^ 2 ≤ Ck * ((1 + ‖Kk ω‖ ^ 2) * Sk ω) := by
      calc 2 * η ^ 2 * ‖gk ω‖ ^ 2
          ≤ 2 * η ^ 2 * (c₀ ^ 2 * (2 * c₁ ^ 2 + 2 * c₂ ^ 2) * ((1 + ‖Kk ω‖ ^ 2) * Sk ω)) :=
            mul_le_mul_of_nonneg_left hgk_sq hη_nn
        _ = Ck * ((1 + ‖Kk ω‖ ^ 2) * Sk ω) := by dsimp [Ck]; ring
    linarith

/-- Integrability of the suboptimality process `Δ t` under `rhpgStageMeasure`. -/
theorem integrable_rhpgSubopt [Nonempty m] [Nonempty n] [DecidableEq m]
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {r : ℝ} (hr : r ≠ 0) (η : ℝ) (Kinit : Matrix m n ℝ) (t : ℕ) :
    Integrable (fun ω ↦
      rhpgStageCost A B Q R QN (vecSecondMoment ν x₀) N Ktail h
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω) -
        rhpgStageCost A B Q R QN (vecSecondMoment ν x₀) N Ktail h
          (rhpgOptGain A B Q R QN N Ktail h)) (rhpgStageMeasure m n ν) := by
  classical
  let S₀ := vecSecondMoment ν x₀
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let hS := (Matrix.posDef_lqrControlHessian B hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))).posSemidef
  let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
  have hsm := isSmooth_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  have hgrad0 := rhpgStageGrad_rhpgOptGain A B hQ hR hQN S₀ N Ktail h
  let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
  have hK_sq := integrable_rhpgIterates_sq hx₀_meas hx₀ A B
    hQ.isHermitian.isSymm hR.isHermitian.isSymm hQN.isHermitian.isSymm hh Ktail hr η Kinit t
  have hadp : StronglyMeasurable[rhpgStageFiltration m n Ω₀ t] (fun ω ↦
      rhpgStageCost A B Q R QN S₀ N Ktail h
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω) -
        rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h) :=
    stronglyAdapted_rhpgSubopt hx₀_meas A B Q R QN S₀ N Ktail h r η Kinit t
  refine ((hK_sq.const_mul L_h).add (integrable_const (L_h * ‖Kstar_h‖ ^ 2))).mono'
    ((hadp.mono ((rhpgStageFiltration m n Ω₀).le t)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  set Kt := rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω
  have hnn : 0 ≤ rhpgStageCost A B Q R QN S₀ N Ktail h Kt -
      rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h :=
    sub_nonneg.mpr (rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail Kt)
  rw [Real.norm_of_nonneg hnn]
  have hup : rhpgStageCost A B Q R QN S₀ N Ktail h Kt ≤
      rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h + (L_h / 2) * ‖Kt - Kstar_h‖ ^ 2 := by
    have h0 := hsm.apply_le_add_inner_add_div_norm_sq Kstar_h Kt
    rw [hgrad0, inner_zero_left, add_zero] at h0
    exact h0
  have hL_nn : 0 ≤ L_h := hsm.nonneg
  have hnorm_sq : ‖Kt - Kstar_h‖ ^ 2 ≤ 2 * ‖Kt‖ ^ 2 + 2 * ‖Kstar_h‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le Kt Kstar_h) 2
    nlinarith [sq_nonneg (‖Kt‖ - ‖Kstar_h‖)]
  have hmul := mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hL_nn zero_le_two)
  dsimp only [Pi.add_apply] at *
  linarith

/-- **One-step conditional expected descent for RHPG inner loop (`appendix2.tex` Lemma C.1,
quadratic bound)**: on the sublevel event `Δ t ω ≤ M`, for `0 < η ≤ 1 / (2 * L_h)` and `r ≠ 0`,
`μ[Δ (t + 1) | ℱ t] ω ≤ (1 - η * α_h / 2) * Δ t ω + (L_h * η ^ 2 / 2) * G₂`. -/
theorem lemma_zeroth_descent [Nonempty m] [Nonempty n] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {r η M : ℝ} (hr : r ≠ 0) (Kinit : Matrix m n ℝ)
    (hη0 : 0 < η)
    (hηL : η ≤ 1 / (2 * rhpgSmoothness
      (Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))).isHermitian.isSymm
      hS₀.isHermitian.isSymm))
    (t : ℕ) :
    let μ := rhpgStageMeasure m n ν
    let ℱ := rhpgStageFiltration m n Ω₀
    let S₀ := vecSecondMoment ν x₀
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS := Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
    let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
    let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
    let B_lin := 4 * ‖Bᵀ * Pnext * A‖ ^ 2 * ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
    let B_hess := 4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 *
      ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
    let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
    let G₂ := 2 * (Fintype.card m * Fintype.card n : ℝ) *
      (B_lin + B_hess * ((4 / α_h) * M + 2 * ‖Kstar_h‖ ^ 2))
    let Δ : ℕ → (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → ℝ := fun s ω ↦
      rhpgStageCost A B Q R QN S₀ N Ktail h
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit s ω) -
        rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h
    ∀ᵐ ω ∂μ, Δ t ω ≤ M →
      μ[Δ (t + 1) | ℱ t] ω ≤ (1 - η * α_h / 2) * Δ t ω + (L_h * η ^ 2 / 2) * G₂ := by
  intro μ ℱ S₀ Pnext hS α_h L_h B_lin B_hess Kstar_h G₂ Δ
  have _ : CompleteSpace (Matrix m n ℝ) := FiniteDimensional.completeSpace ℝ (Matrix m n ℝ)
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hsc := isStronglyConvex_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  have hsm := isSmooth_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  have hgrad0 := rhpgStageGrad_rhpgOptGain A B hQ hR hQN S₀ N Ktail h
  have hα_pos : 0 < α_h := rhpgStrongConvexity_pos hS hS₀
  let f : Matrix m n ℝ × (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → ℝ := fun q ↦
    rhpgStageCost A B Q R QN S₀ N Ktail h
        (q.1 - η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ q.1 q.2) -
      rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h
  have hf_sm : StronglyMeasurable f := by
    have hcost_cont : Continuous (fun K' : Matrix m n ℝ ↦
        rhpgStageCost A B Q R QN S₀ N Ktail h K') :=
      hsm.continuous
    have hg_sm := stronglyMeasurable_rhpgTwoPointGrad_prod hx₀_meas A B Q R QN N Ktail h r
    have hupd_sm : StronglyMeasurable
        (fun q : Matrix m n ℝ × (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) ↦
          q.1 - η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ q.1 q.2) :=
      (measurable_fst.stronglyMeasurable).sub (hg_sm.const_smul η)
    exact (hcost_cont.sub continuous_const).comp_stronglyMeasurable hupd_sm
  have hX_sm : StronglyMeasurable[ℱ t] (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t) :=
    stronglyAdapted_rhpgIterates hx₀_meas A B Q R QN N Ktail h r η Kinit t
  have hX_meas : Measurable[ℱ t] (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t) :=
    hX_sm.measurable
  have hY_meas : Measurable (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω t) :=
    measurable_pi_apply t
  have hind := indep_eval_rhpgStageFiltration (m := m) (n := n) ν t
  have hint := integrable_rhpgSubopt hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail hr η Kinit (t + 1)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hX_meas hY_meas hind hf_sm hint
  have hmap : μ.map (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω t) =
      rhpgStepMeasure m n ν := by
    simpa only [μ, rhpgStageMeasure_def] using
      MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ rhpgStepMeasure m n ν) t
  rw [hmap] at hce
  filter_upwards [hce] with ω hω hΔ_le
  change (rhpgStageMeasure m n ν)[fun ω ↦
      f (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω, ω t) | ℱ t] ω ≤ _
  rw [hω]
  set Kh := rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω
  have hcost_eq : rhpgStageCost A B Q R QN S₀ N Ktail h =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) := funext fun K' ↦
    rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail K'
  have hsm_q : TauCeti.HasLipschitzGrad L_h
      (Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀))
      (Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀)) := by
    rw [← hcost_eq, show Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) = rhpgStageGrad A B Q R QN S₀ N Ktail h from rfl]
    exact hsm
  have hsc_in : @StrongConvexOn (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace Set.univ α_h
      (rhpgStageCost A B Q R QN S₀ N Ktail h) :=
    strongConvexOn_frobInner_iff.mpr hsc
  have hsc_q : @StrongConvexOn (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace Set.univ α_h
      (Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀)) := by
    rw [← hcost_eq]; exact hsc_in
  have hxStar : ∀ y : Matrix m n ℝ,
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
          (rhpgStageHessian B R Pnext S₀) Kstar_h ≤
        Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
          (rhpgStageHessian B R Pnext S₀) y := fun y ↦ by
    rw [← hcost_eq]; exact rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail y
  let g_Kh := rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh
  have hSω_norm : Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖) ν :=
    integrable_vecMulVec_norm' hx₀
  have hSω_sq : Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2) ν :=
    integrable_vecMulVec_norm_sq hx₀
  have hg_am : AEStronglyMeasurable g_Kh (rhpgStepMeasure m n ν) :=
    (stronglyMeasurable_rhpgTwoPointGrad_prod hx₀_meas A B Q R QN N Ktail h r).comp_measurable
      (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable
  have hg_int : Integrable g_Kh (rhpgStepMeasure m n ν) := by
    let C := ((Fintype.card m * Fintype.card n : ℕ) : ℝ) *
      (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖))
    refine ((hSω_norm.comp_snd (TauCeti.Probability.uniformSphereMeasure
      (Matrix m n ℝ))).const_mul C).mono' hg_am (ae_of_all _ fun p ↦ ?_)
    exact (norm_rhpgTwoPointGrad_pt_le A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hh Ktail hr x₀ Kh p.1 p.2).trans_eq (by
        dsimp only [C, Pnext]; simp only [rhpgLyap_apply]; ring)
  have hg_sq_int : Integrable (fun p ↦ ‖g_Kh p‖ ^ 2) (rhpgStepMeasure m n ν) := by
    let C := ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ^ 2 *
      (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖)) ^ 2
    refine ((hSω_sq.comp_snd (TauCeti.Probability.uniformSphereMeasure
      (Matrix m n ℝ))).const_mul C).mono' (hg_am.norm.pow 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := norm_rhpgTwoPointGrad_pt_le A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hh Ktail hr x₀ Kh p.1 p.2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    refine hsq.trans_eq ?_
    dsimp only [C, Pnext]; simp only [rhpgLyap_apply]; ring
  have hmean : ∫ p, g_Kh p ∂rhpgStepMeasure m n ν =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) Kh := by
    simpa only [g_Kh, rhpgStepMeasure_def, rhpgStageGrad_def] using
      integral_rhpgTwoPointGrad_eq_rhpgStageGrad
        (fun i ↦ (hx₀ i).mono_exponent (by norm_num)) A B hQ.isHermitian.isSymm
        hR.isHermitian.isSymm hQN.isHermitian.isSymm hh Ktail hr Kh
  have hmean' : @integral (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) (Matrix m n ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace.toNormedSpace _
      (rhpgStepMeasure m n ν) g_Kh =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) Kh := by
    refine Eq.trans ?_ hmean
    apply @ext_inner_left ℝ (Matrix m n ℝ) _ _ _ _
    intro Z
    have h1 := @integral_inner (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) _
      (rhpgStepMeasure m n ν) (Matrix m n ℝ) ℝ _ _ Matrix.frobeniusInnerProductSpace
      (by infer_instance) Matrix.frobeniusInnerProductSpace.toNormedSpace g_Kh hg_int Z
    have h2 := @integral_inner (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) _
      (rhpgStepMeasure m n ν) (Matrix m n ℝ) ℝ _ _ Matrix.frobeniusInnerProductSpace
      (by infer_instance) Matrix.frobeniusNormedSpace g_Kh hg_int Z
    exact h1.symm.trans h2
  have hvar : ∫ p, ‖g_Kh p‖ ^ 2 ∂rhpgStepMeasure m n ν ≤
      2 * ‖Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀)
        Kh‖ ^ 2 + G₂ := by
    have hmom := integral_norm_sq_rhpgTwoPointGrad_le hx₀ A B hQ.isHermitian.isSymm
      hR.isHermitian.isSymm hQN.isHermitian.isSymm hh Ktail hr Kh
    have hmin_cost : IsMinOn (rhpgStageCost A B Q R QN S₀ N Ktail h) Set.univ Kstar_h :=
      fun y _ ↦ rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail y
    have hdist_sq : ‖Kh - Kstar_h‖ ^ 2 ≤ (2 / α_h) * Δ t ω :=
      @Optimization.norm_sub_sq_le_of_strongConvexOn (Matrix m n ℝ)
        Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace α_h hα_pos
        (rhpgStageCost A B Q R QN S₀ N Ktail h) hsc_in Kstar_h hmin_cost Kh
    have hKh_sq : ‖Kh‖ ^ 2 ≤ (4 / α_h) * M + 2 * ‖Kstar_h‖ ^ 2 := by
      have htri : ‖Kh‖ ≤ ‖Kh - Kstar_h‖ + ‖Kstar_h‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Kh - Kstar_h) Kstar_h
      have hsq1 : ‖Kh‖ ^ 2 ≤ 2 * ‖Kh - Kstar_h‖ ^ 2 + 2 * ‖Kstar_h‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖Kh - Kstar_h‖ - ‖Kstar_h‖)]
      have hdist_M : ‖Kh - Kstar_h‖ ^ 2 ≤ (2 / α_h) * M :=
        hdist_sq.trans (mul_le_mul_of_nonneg_left hΔ_le (div_nonneg zero_le_two hα_pos.le))
      linarith [show 2 * ((2 / α_h) * M) = (4 / α_h) * M by ring]
    have hB_hess_nn : 0 ≤ B_hess := by dsimp [B_hess]; positivity
    have hG2_le : 2 * (Fintype.card m * Fintype.card n : ℝ) * (B_lin + B_hess * ‖Kh‖ ^ 2) ≤ G₂ := by
      dsimp only [G₂]; gcongr
    have hmom' : ∫ p, ‖g_Kh p‖ ^ 2 ∂rhpgStepMeasure m n ν ≤ G₂ := by
      simpa only [rhpgStepMeasure_def, g_Kh] using hmom.trans hG2_le
    linarith [sq_nonneg ‖Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀)
      (rhpgStageHessian B R Pnext S₀) Kh‖]
  have hdesc := Optimization.zeroth_order_quad_descent_step (rhpgStepMeasure m n ν)
    (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀)
    (E := Matrix m n ℝ) (L := L_h) (α := α_h) (η := η) (G₂ := G₂)
    hsm_q hsc_q hα_pos Kh Kstar_h hxStar hη0 hηL g_Kh hg_int hg_sq_int hmean' hvar
  simp_rw [frob_smul_eq_stage] at hdesc
  simpa only [← hcost_eq, f, g_Kh, Δ, Kh] using hdesc

/-- **Unconditional one-step conditional expected descent for RHPG inner loop (`appendix2.tex`
Lemma C.1)**: using linear-in-suboptimality growth of the two-point second moment
`8 d B_hess / α_h * Δ t ω + G₂₀`, for `0 < η ≤ α_h ^ 2 / (8 * d * L_h * max B_hess 1)` and
`r ≠ 0`, `μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ (1 - η * α_h / 2) * Δ t ω + (L_h * η ^ 2 / 2) * G₂₀`
globally with no stopping threshold `M`. -/
theorem lemma_zeroth_descent_uncond [Nonempty m] [Nonempty n] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QN : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQN : QN.PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {N h : ℕ} (hh : h < N) (Ktail : ℕ → Matrix m n ℝ)
    {r η : ℝ} (hr : r ≠ 0) (Kinit : Matrix m n ℝ) (hη0 : 0 < η)
    (hη_cap : η ≤
      let hS := Matrix.posDef_lqrControlHessian B hR
        (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
      let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
      let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
      let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
      let B_hess := 4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 *
        ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
      α_h ^ 2 / (8 * (Fintype.card m * Fintype.card n : ℝ) * L_h * max B_hess 1))
    (t : ℕ) :
    let μ := rhpgStageMeasure m n ν
    let ℱ := rhpgStageFiltration m n Ω₀
    let S₀ := vecSecondMoment ν x₀
    let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
    let hS := Matrix.posDef_lqrControlHessian B hR
      (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
    let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
    let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
    let B_lin := 4 * ‖Bᵀ * Pnext * A‖ ^ 2 * ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
    let B_hess := 4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 *
      ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
    let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
    let G₂₀ := 2 * (Fintype.card m * Fintype.card n : ℝ) * (B_lin + 2 * B_hess * ‖Kstar_h‖ ^ 2)
    let Δ : ℕ → (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → ℝ := fun s ω ↦
      rhpgStageCost A B Q R QN S₀ N Ktail h
          (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit s ω) -
        rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h
    μ[Δ (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ (1 - η * α_h / 2) * Δ t ω + (L_h * η ^ 2 / 2) * G₂₀ := by
  intro μ ℱ S₀ Pnext hS α_h L_h B_lin B_hess Kstar_h G₂₀ Δ
  have _ : CompleteSpace (Matrix m n ℝ) := FiniteDimensional.completeSpace ℝ (Matrix m n ℝ)
  have hPnext := posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1)
  have hsc := isStronglyConvex_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  have hsm := isSmooth_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail
  have hα_pos : 0 < α_h := rhpgStrongConvexity_pos hS hS₀
  have hL_pos : 0 < L_h := rhpgSmoothness_pos hS hS₀
  let f : Matrix m n ℝ × (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → ℝ := fun q ↦
    rhpgStageCost A B Q R QN S₀ N Ktail h
        (q.1 - η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ q.1 q.2) -
      rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h
  have hf_sm : StronglyMeasurable f := by
    have hg_sm := stronglyMeasurable_rhpgTwoPointGrad_prod hx₀_meas A B Q R QN N Ktail h r
    have hupd_sm : StronglyMeasurable
        (fun q : Matrix m n ℝ × (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) ↦
          q.1 - η • rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ q.1 q.2) :=
      (measurable_fst.stronglyMeasurable).sub (hg_sm.const_smul η)
    exact (hsm.continuous.sub continuous_const).comp_stronglyMeasurable hupd_sm
  have hX_meas : Measurable[ℱ t] (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t) :=
    (stronglyAdapted_rhpgIterates hx₀_meas A B Q R QN N Ktail h r η Kinit t).measurable
  have hY_meas : Measurable (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω t) :=
    measurable_pi_apply t
  have hind := indep_eval_rhpgStageFiltration (m := m) (n := n) ν t
  have hint := integrable_rhpgSubopt hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail hr η Kinit (t + 1)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le t) hX_meas hY_meas hind hf_sm hint
  have hmap : μ.map (fun ω : ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀ ↦ ω t) =
      rhpgStepMeasure m n ν := by
    simpa only [μ, rhpgStageMeasure_def] using
      MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ rhpgStepMeasure m n ν) t
  rw [hmap] at hce
  filter_upwards [hce] with ω hω
  change (rhpgStageMeasure m n ν)[fun ω ↦
      f (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω, ω t) | ℱ t] ω ≤ _
  rw [hω]
  set Kh := rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit t ω
  have hcost_eq : rhpgStageCost A B Q R QN S₀ N Ktail h =
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) := funext fun K' ↦
    rhpgStageCost_eq_quadFun A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hS₀.isHermitian.isSymm hh Ktail K'
  have hsm_q : TauCeti.HasLipschitzGrad L_h
      (Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀))
      (Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀)) := by
    rw [← hcost_eq, show Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) = rhpgStageGrad A B Q R QN S₀ N Ktail h from rfl]
    exact hsm
  have hsc_in : @StrongConvexOn (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace Set.univ α_h
      (rhpgStageCost A B Q R QN S₀ N Ktail h) :=
    strongConvexOn_frobInner_iff.mpr hsc
  have hsc_q : @StrongConvexOn (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup
      Matrix.frobeniusInnerProductSpace.toNormedSpace Set.univ α_h
      (Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀)) := by
    rw [← hcost_eq]; exact hsc_in
  have hxStar : ∀ y : Matrix m n ℝ,
      Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
          (rhpgStageHessian B R Pnext S₀) Kstar_h ≤
        Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
          (rhpgStageHessian B R Pnext S₀) y := fun y ↦ by
    rw [← hcost_eq]; exact rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail y
  let g_Kh := rhpgTwoPointGrad A B Q R QN N Ktail h r x₀ Kh
  have hSω_norm : Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖) ν :=
    integrable_vecMulVec_norm' hx₀
  have hSω_sq : Integrable (fun ω₀ ↦ ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2) ν :=
    integrable_vecMulVec_norm_sq hx₀
  have hg_am : AEStronglyMeasurable g_Kh (rhpgStepMeasure m n ν) :=
    (stronglyMeasurable_rhpgTwoPointGrad_prod hx₀_meas A B Q R QN N Ktail h r).comp_measurable
      (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable
  have hg_int : Integrable g_Kh (rhpgStepMeasure m n ν) := by
    let C := ((Fintype.card m * Fintype.card n : ℕ) : ℝ) *
      (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖))
    refine ((hSω_norm.comp_snd (TauCeti.Probability.uniformSphereMeasure
      (Matrix m n ℝ))).const_mul C).mono' hg_am (ae_of_all _ fun p ↦ ?_)
    exact (norm_rhpgTwoPointGrad_pt_le A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hh Ktail hr x₀ Kh p.1 p.2).trans_eq (by
        dsimp only [C, Pnext]; simp only [rhpgLyap_apply]; ring)
  have hg_sq_int : Integrable (fun p ↦ ‖g_Kh p‖ ^ 2) (rhpgStepMeasure m n ν) := by
    let C := ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ^ 2 *
      (2 * (‖Bᵀ * Pnext * A‖ + ‖Matrix.lqrControlHessian B R Pnext‖ * ‖Kh‖)) ^ 2
    refine ((hSω_sq.comp_snd (TauCeti.Probability.uniformSphereMeasure
      (Matrix m n ℝ))).const_mul C).mono' (hg_am.norm.pow 2) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := norm_rhpgTwoPointGrad_pt_le A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
      hQN.isHermitian.isSymm hh Ktail hr x₀ Kh p.1 p.2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    refine hsq.trans_eq ?_
    dsimp only [C, Pnext]; simp only [rhpgLyap_apply]; ring
  have hmean : ∫ p, g_Kh p ∂rhpgStepMeasure m n ν =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) Kh := by
    simpa only [g_Kh, rhpgStepMeasure_def, rhpgStageGrad_def] using
      integral_rhpgTwoPointGrad_eq_rhpgStageGrad
        (fun i ↦ (hx₀ i).mono_exponent (by norm_num)) A B hQ.isHermitian.isSymm
        hR.isHermitian.isSymm hQN.isHermitian.isSymm hh Ktail hr Kh
  have hmean' : @integral (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) (Matrix m n ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace.toNormedSpace _
      (rhpgStepMeasure m n ν) g_Kh =
      Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀) Kh := by
    refine Eq.trans ?_ hmean
    apply @ext_inner_left ℝ (Matrix m n ℝ) _ _ _ _
    intro Z
    have h1 := @integral_inner (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) _
      (rhpgStepMeasure m n ν) (Matrix m n ℝ) ℝ _ _ Matrix.frobeniusInnerProductSpace
      (by infer_instance) Matrix.frobeniusInnerProductSpace.toNormedSpace g_Kh hg_int Z
    have h2 := @integral_inner (Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) _
      (rhpgStepMeasure m n ν) (Matrix m n ℝ) ℝ _ _ Matrix.frobeniusInnerProductSpace
      (by infer_instance) Matrix.frobeniusNormedSpace g_Kh hg_int Z
    exact h1.symm.trans h2
  let d : ℝ := (Fintype.card m * Fintype.card n : ℝ)
  let C₁ : ℝ := 8 * d * B_hess / α_h
  have hd_pos : 0 < d := by positivity
  have hB_hess_nn : 0 ≤ B_hess := by dsimp [B_hess]; positivity
  have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hCLη : L_h * η * C₁ ≤ α_h := by
    have hden_pos : 0 < 8 * d * L_h * max B_hess 1 := by positivity
    have hmul : η * (8 * d * L_h * max B_hess 1) ≤ α_h ^ 2 :=
      (le_div_iff₀ hden_pos).mp hη_cap
    have h1 : η * (8 * d * L_h * B_hess) ≤ α_h ^ 2 := by
      have hle : η * (8 * d * L_h * B_hess) ≤ η * (8 * d * L_h * max B_hess 1) := by
        gcongr; exact le_max_left _ 1
      exact hle.trans hmul
    have h2 : L_h * η * (8 * d * B_hess / α_h) ≤ α_h := by
      rw [show L_h * η * (8 * d * B_hess / α_h) = (η * (8 * d * L_h * B_hess)) / α_h by ring,
        div_le_iff₀ hα_pos]
      simpa only [sq] using h1
    simpa only [C₁] using h2
  have hvar : ∫ p, ‖g_Kh p‖ ^ 2 ∂rhpgStepMeasure m n ν ≤
      0 * ‖Optimization.quadFunGrad (rhpgStageLin A B Pnext S₀)
        (rhpgStageHessian B R Pnext S₀) Kh‖ ^ 2 +
        C₁ * (Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
            (rhpgStageHessian B R Pnext S₀) Kh -
          Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
            (rhpgStageHessian B R Pnext S₀) Kstar_h) + G₂₀ := by
    have hmom := integral_norm_sq_rhpgTwoPointGrad_le hx₀ A B hQ.isHermitian.isSymm
      hR.isHermitian.isSymm hQN.isHermitian.isSymm hh Ktail hr Kh
    have hmin_cost : IsMinOn (rhpgStageCost A B Q R QN S₀ N Ktail h) Set.univ Kstar_h :=
      fun y _ ↦ rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail y
    have hdist_sq : ‖Kh - Kstar_h‖ ^ 2 ≤ (2 / α_h) * Δ t ω :=
      @Optimization.norm_sub_sq_le_of_strongConvexOn (Matrix m n ℝ)
        Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace α_h hα_pos
        (rhpgStageCost A B Q R QN S₀ N Ktail h) hsc_in Kstar_h hmin_cost Kh
    have hKh_sq : ‖Kh‖ ^ 2 ≤ (4 / α_h) * Δ t ω + 2 * ‖Kstar_h‖ ^ 2 := by
      have htri : ‖Kh‖ ≤ ‖Kh - Kstar_h‖ + ‖Kstar_h‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Kh - Kstar_h) Kstar_h
      have hsq1 : ‖Kh‖ ^ 2 ≤ 2 * ‖Kh - Kstar_h‖ ^ 2 + 2 * ‖Kstar_h‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖Kh - Kstar_h‖ - ‖Kstar_h‖)]
      linarith [show 2 * ((2 / α_h) * Δ t ω) = (4 / α_h) * Δ t ω by ring]
    have hmom_le : 2 * d * (B_lin + B_hess * ‖Kh‖ ^ 2) ≤ C₁ * Δ t ω + G₂₀ := by
      have h1 : 2 * d * (B_lin + B_hess * ‖Kh‖ ^ 2) ≤
          2 * d * (B_lin + B_hess * ((4 / α_h) * Δ t ω + 2 * ‖Kstar_h‖ ^ 2)) := by gcongr
      refine h1.trans_eq ?_
      dsimp only [C₁, G₂₀, d]; ring
    have hΔ_eq : Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
          (rhpgStageHessian B R Pnext S₀) Kh -
        Optimization.quadFun (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀)
          (rhpgStageHessian B R Pnext S₀) Kstar_h = Δ t ω := by
      rw [← hcost_eq]
    rw [zero_mul, zero_add, hΔ_eq]
    have hmom' :
        ∫ p, ‖g_Kh p‖ ^ 2 ∂rhpgStepMeasure m n ν ≤ 2 * d * (B_lin + B_hess * ‖Kh‖ ^ 2) := by
      simpa only [rhpgStepMeasure_def, g_Kh, d] using hmom
    exact hmom'.trans hmom_le
  have hdesc := Optimization.zeroth_order_quad_descent_step_of_linear_var (rhpgStepMeasure m n ν)
    (rhpgStageConst A Q Pnext S₀) (rhpgStageLin A B Pnext S₀) (rhpgStageHessian B R Pnext S₀)
    (E := Matrix m n ℝ) (L := L_h) (α := α_h) (η := η) (c := 0) (C₁ := C₁) (G₂₀ := G₂₀)
    hsm_q hsc_q hα_pos hL_pos hC₁_nn Kh Kstar_h hxStar hη0 (by simp) hCLη
    g_Kh hg_int hg_sq_int hmean' hvar
  simp_rw [frob_smul_eq_stage] at hdesc
  simpa only [← hcost_eq, f, g_Kh, Δ, Kh] using hdesc

end StageProcessMeasurability

section StageStepsizeAndBound

/-- Explicit stepsize cap `rhpgBoundMaxStepsize` as a function of upper/lower stage curvature and
moment bounds (`O(ε^2)` in `ε`). -/
noncomputable def rhpgBoundMaxStepsize (m n : Type*) [Fintype m] [Fintype n]
    (α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi ε δ : ℝ) : ℝ :=
  let ς_lo := ε ^ 2 * α_lo / 2
  let d : ℝ := (Fintype.card m * Fintype.card n : ℝ)
  let G₂₀_hi := 2 * d * (B_lin_hi + 2 * B_hess_hi * Kstar_sq_hi)
  min (1 / (2 * L_hi))
    (min (α_lo ^ 2 / (8 * d * L_hi * max B_hess_hi 1))
      ((α_lo * (ς_lo * δ / 2)) / (L_hi * max G₂₀_hi 1)))

/-- Strict positivity of `rhpgBoundMaxStepsize`. -/
theorem rhpgBoundMaxStepsize_pos (m n : Type*) [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi ε δ : ℝ}
    (hα : 0 < α_lo) (hL : 0 < L_hi) (hε : 0 < ε) (hδ : 0 < δ) :
    0 < rhpgBoundMaxStepsize m n α_lo L_hi B_lin_hi B_hess_hi Kstar_sq_hi ε δ := by
  rw [rhpgBoundMaxStepsize]
  have h1 : 0 < ε ^ 2 * α_lo / 2 := by positivity
  have hd : 0 < (Fintype.card m * Fintype.card n : ℝ) := by positivity
  have hBh : 0 < max B_hess_hi 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hG : 0 < max (2 * (Fintype.card m * Fintype.card n : ℝ) *
      (B_lin_hi + 2 * B_hess_hi * Kstar_sq_hi)) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  exact lt_min (by positivity) (lt_min (div_pos (sq_pos_of_pos hα) (by positivity))
    (div_pos (mul_pos hα (by positivity)) (mul_pos hL hG)))

/-- Sufficient inner-loop iteration count `rhpgBoundStageIters` for `rhpgBoundMaxStepsize`
(`O((η α_lo)⁻¹ log(D₀_hi / (ε^2 α_lo δ)))`). -/
noncomputable def rhpgBoundStageIters (α_lo η D₀_hi ε δ : ℝ) : ℕ :=
  let ς_lo := ε ^ 2 * α_lo / 2
  Nat.ceil (max (Real.log (2 * D₀_hi / (ς_lo * δ)) / Real.log (1 / (1 - η * α_lo / 2))) 0)

/-- Logarithmic upper bound on `rhpgBoundStageIters`. -/
theorem rhpgBoundStageIters_le {α_lo η D₀_hi ε δ : ℝ} (hα : 0 < α_lo) (hη : 0 < η)
    (hηα : η * α_lo < 2) :
    (rhpgBoundStageIters α_lo η D₀_hi ε δ : ℝ) ≤
      (2 / (η * α_lo)) * max (Real.log (2 * D₀_hi / (ε ^ 2 * α_lo / 2 * δ))) 0 + 1 := by
  set ρ := 1 - η * α_lo / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [mul_pos hη hα]
  have hlog_ρ : 1 - ρ ≤ Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos hρ_pos]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have h1ρ_eq : 1 - ρ = η * α_lo / 2 := by dsimp [ρ]; ring
  have hinv_le : 1 / Real.log (1 / ρ) ≤ 2 / (η * α_lo) := by
    calc 1 / Real.log (1 / ρ) ≤ 1 / (1 - ρ) := one_div_le_one_div_of_le h1ρ hlog_ρ
      _ = 2 / (η * α_lo) := by rw [h1ρ_eq]; ring
  set Lnum := Real.log (2 * D₀_hi / (ε ^ 2 * α_lo / 2 * δ))
  have hceil : (Nat.ceil (max (Lnum / Real.log (1 / ρ)) 0) : ℝ) <
      max (Lnum / Real.log (1 / ρ)) 0 + 1 :=
    Nat.ceil_lt_add_one (le_max_right _ 0)
  have hdiv_le : max (Lnum / Real.log (1 / ρ)) 0 ≤ (2 / (η * α_lo)) * max Lnum 0 := by
    rcases le_or_gt Lnum 0 with hL | hL
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hL (Real.log_pos (one_lt_one_div
        hρ_pos hρ_lt)).le), max_eq_right hL, mul_zero]
    · have hlog_inv_pos : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ_pos hρ_lt)
      rw [max_eq_left (div_pos hL hlog_inv_pos).le, max_eq_left hL.le]
      calc Lnum / Real.log (1 / ρ) = (1 / Real.log (1 / ρ)) * Lnum := by ring
        _ ≤ (2 / (η * α_lo)) * Lnum := mul_le_mul_of_nonneg_right hinv_le hL.le
  dsimp only [rhpgBoundStageIters]
  linarith [hceil]

/-- All-horizon high-probability Frobenius-norm convergence for one RHPG stage under deterministic
upper/lower bounds on curvature, second-moment constants, optimal gain norm, and initial
suboptimality, valid for every `T ≥ rhpgBoundStageIters α_lo η D₀_hi ε δ`. -/
theorem prop_sample_of_bounds_frobenius {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [Nonempty m] [Nonempty n] [DecidableEq n] [DecidableEq m]
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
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
    (hBl_hi : 4 * ‖Bᵀ * rhpgLyap A B Q R QN N Ktail (h + 1) * A‖ ^ 2 *
        ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν ≤ B_lin_hi)
    (hBh_hi : 4 * ‖Matrix.lqrControlHessian B R (rhpgLyap A B Q R QN N Ktail (h + 1))‖ ^ 2 *
        ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν ≤ B_hess_hi)
    (hK_hi : ‖rhpgOptGain A B Q R QN N Ktail h‖ ^ 2 ≤ Kstar_sq_hi)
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
  let μ := rhpgStageMeasure m n ν
  let ℱ := rhpgStageFiltration m n Ω₀
  let S₀ := vecSecondMoment ν x₀
  let Kstar_h := rhpgOptGain A B Q R QN N Ktail h
  let Pnext := rhpgLyap A B Q R QN N Ktail (h + 1)
  let hS := Matrix.posDef_lqrControlHessian B hR
    (posSemidef_rhpgLyap A B hQ hR.posSemidef hQN N Ktail (h + 1))
  let B_lin := 4 * ‖Bᵀ * Pnext * A‖ ^ 2 * ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
  let B_hess := 4 * ‖Matrix.lqrControlHessian B R Pnext‖ ^ 2 *
    ∫ ω₀, ‖Matrix.vecMulVec (x₀ ω₀) (x₀ ω₀)‖ ^ 2 ∂ν
  let α_h := rhpgStrongConvexity hS.isHermitian.isSymm hS₀.isHermitian.isSymm
  let L_h := rhpgSmoothness hS.isHermitian.isSymm hS₀.isHermitian.isSymm
  let d : ℝ := (Fintype.card m * Fintype.card n : ℝ)
  let ς_lo : ℝ := ε ^ 2 * α_lo / 2
  let ς : ℝ := ε ^ 2 * α_h / 2
  let G₂₀ : ℝ := 2 * d * (B_lin + 2 * B_hess * ‖Kstar_h‖ ^ 2)
  let G₂₀_hi : ℝ := 2 * d * (B_lin_hi + 2 * B_hess_hi * Kstar_sq_hi)
  let ρ : ℝ := 1 - η * α_h / 2
  let ρ_hi : ℝ := 1 - η * α_lo / 2
  let b : ℝ := (L_h * η ^ 2 / 2) * G₂₀
  let b_hi : ℝ := (L_hi * η ^ 2 / 2) * G₂₀_hi
  let Δ : ℕ → (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀) → ℝ := fun s ω ↦
    rhpgStageCost A B Q R QN S₀ N Ktail h (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit s ω) -
      rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h
  have hαh_pos : 0 < α_h := lt_of_lt_of_le hα_pos hα_lo
  have hLh_pos : 0 < L_h := rhpgSmoothness_pos hS hS₀
  have hα_le_L : α_h ≤ L_h :=
    rhpgStrongConvexity_le_rhpgSmoothness hS.posSemidef hS₀.posSemidef
  have hηL_hi : η ≤ 1 / (2 * L_hi) := hη_le.trans (min_le_left _ _)
  have hηL_h : η ≤ 1 / (2 * L_h) :=
    hηL_hi.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hηα_h : η * α_h ≤ 1 / 2 := by
    calc η * α_h ≤ (1 / (2 * L_h)) * L_h := mul_le_mul hηL_h hα_le_L hαh_pos.le (by positivity)
      _ = 1 / 2 := by field_simp
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [mul_pos hη0 hαh_pos]
  have hρhi_pos : 0 < ρ_hi := by dsimp [ρ_hi]; linarith [mul_le_mul_of_nonneg_left hα_lo hη0.le]
  have hρhi_lt : ρ_hi < 1 := by dsimp [ρ_hi]; linarith [mul_pos hη0 hα_pos]
  have hρ_le_ρhi : ρ ≤ ρ_hi := by dsimp [ρ, ρ_hi]; nlinarith
  have hς_pos : 0 < ς := by dsimp [ς]; positivity
  have hςlo_pos : 0 < ς_lo := by dsimp [ς_lo]; positivity
  have hς_ge : ς_lo ≤ ς := by dsimp [ς_lo, ς]; gcongr
  have hBlin_nn : 0 ≤ B_lin := by dsimp [B_lin]; positivity
  have hBhess_nn : 0 ≤ B_hess := by dsimp [B_hess]; positivity
  have hBhess_hi_nn : 0 ≤ B_hess_hi := hBhess_nn.trans hBh_hi
  have hG₂₀_nn : 0 ≤ G₂₀ := by dsimp [G₂₀]; positivity
  have hG₂₀_le : G₂₀ ≤ G₂₀_hi := by dsimp only [G₂₀, G₂₀_hi]; gcongr
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have hb_le_bhi : b ≤ b_hi := by dsimp only [b, b_hi]; gcongr
  have hη_uncond_hi : η ≤ α_lo ^ 2 / (8 * d * L_hi * max B_hess_hi 1) :=
    (hη_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_uncond : η ≤ α_h ^ 2 / (8 * d * L_h * max B_hess 1) := by
    refine hη_uncond_hi.trans ?_
    have hden_pos : 0 < 8 * d * L_h * max B_hess 1 := by
      have : 0 < max B_hess 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
      positivity
    have hnum_le : α_lo ^ 2 ≤ α_h ^ 2 := by gcongr
    have hden_le : 8 * d * L_h * max B_hess 1 ≤ 8 * d * L_hi * max B_hess_hi 1 := by
      have hmax : max B_hess 1 ≤ max B_hess_hi 1 := max_le_max_right 1 hBh_hi
      have h1 : 0 ≤ max B_hess 1 := le_trans zero_le_one (le_max_right _ 1)
      gcongr
    exact div_le_div₀ (sq_nonneg α_h) hnum_le hden_pos hden_le
  have hη_cap : η ≤ (α_lo * (ς_lo * δ / 2)) / (L_hi * max G₂₀_hi 1) :=
    (hη_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmaxG_pos : 0 < max G₂₀_hi 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hb_hi_cap : b_hi ≤ (1 - ρ_hi) * (ς_lo * δ / 2) := by
    have hmul : η * (L_hi * max G₂₀_hi 1) ≤ α_lo * (ς_lo * δ / 2) :=
      (le_div_iff₀ (mul_pos hL_pos hmaxG_pos)).mp hη_cap
    have hmul2 : (L_hi * η ^ 2 / 2) * max G₂₀_hi 1 ≤ (η * α_lo / 2) * (ς_lo * δ / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hmul (div_nonneg hη0.le zero_le_two)
      nlinarith
    have hG_le_max : G₂₀_hi ≤ max G₂₀_hi 1 := le_max_left _ 1
    have hbh_le : b_hi ≤ (L_hi * η ^ 2 / 2) * max G₂₀_hi 1 := by dsimp only [b_hi]; gcongr
    have h1ρ_eq : 1 - ρ_hi = η * α_lo / 2 := by dsimp [ρ_hi]; ring
    rw [h1ρ_eq]; exact hbh_le.trans hmul2
  have hb_le : b ≤ (1 - ρ) * (ς * (δ / 2)) := by
    have h1 : (1 - ρ_hi) * (ς_lo * δ / 2) ≤ (1 - ρ) * (ς * (δ / 2)) := by
      have hmin1 : ς_lo * δ / 2 ≤ ς * (δ / 2) := by
        linarith [mul_le_mul_of_nonneg_right hς_ge (div_nonneg hδ.le zero_le_two)]
      exact mul_le_mul (by linarith) hmin1 (by positivity) (sub_nonneg.mpr hρ_lt.le)
    exact hb_le_bhi.trans (hb_hi_cap.trans h1)
  have hΔ_adp := stronglyAdapted_rhpgSubopt hx₀_meas A B Q R QN S₀ N Ktail h r η Kinit
  have hΔ_int : ∀ s, Integrable (Δ s) μ := fun s ↦
    integrable_rhpgSubopt hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail hr η Kinit s
  have hΔ_nn : ∀ s, 0 ≤ᵐ[μ] Δ s := fun s ↦ ae_of_all _ fun ω ↦
    sub_nonneg.mpr (rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail _)
  have hstep : ∀ s < T, μ[Δ (s + 1) | ℱ s] ≤ᵐ[μ] fun ω ↦ ρ * Δ s ω + b := fun s _ ↦
    lemma_zeroth_descent_uncond hx₀_meas hx₀ A B hQ hR hQN hS₀ hh Ktail
      hr Kinit hη0 hη_uncond s
  have hΔ0_int : ∫ ω, Δ 0 ω ∂μ =
      rhpgStageCost A B Q R QN S₀ N Ktail h Kinit -
        rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h := by
    have hconst : Δ 0 = fun _ ↦
        rhpgStageCost A B Q R QN S₀ N Ktail h Kinit -
          rhpgStageCost A B Q R QN S₀ N Ktail h Kstar_h := by
      ext ω; simp [Δ]
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hΔ0_le : ∫ ω, Δ 0 ω ∂μ ≤ D₀_hi := hΔ0_int.symm ▸ hΔ₀_hi
  have hT_le : ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ς * (δ / 2) := by
    have hlog_pos : 0 < Real.log (1 / ρ_hi) := Real.log_pos (one_lt_one_div hρhi_pos hρhi_lt)
    have hT_cast : Real.log (2 * D₀_hi / (ς_lo * δ)) / Real.log (1 / ρ_hi) ≤ (T : ℝ) := by
      have hceil : Real.log (2 * D₀_hi / (ς_lo * δ)) / Real.log (1 / ρ_hi) ≤
          (rhpgBoundStageIters α_lo η D₀_hi ε δ : ℝ) :=
        (le_max_left _ 0).trans (Nat.le_ceil _)
      exact hceil.trans (Nat.cast_le.mpr hT_lo)
    have hlog_le : Real.log (2 * D₀_hi / (ς_lo * δ)) ≤ (T : ℝ) * Real.log (1 / ρ_hi) :=
      (div_le_iff₀ hlog_pos).mp hT_cast
    rw [← Real.log_rpow (by positivity : 0 < 1 / ρ_hi), Real.rpow_natCast] at hlog_le
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity), one_div, inv_pow] at hexp
    have h1 : 2 * D₀_hi / (ς_lo * δ) * ρ_hi ^ T ≤ 1 := by
      calc 2 * D₀_hi / (ς_lo * δ) * ρ_hi ^ T ≤ (ρ_hi ^ T)⁻¹ * ρ_hi ^ T :=
            mul_le_mul_of_nonneg_right hexp (pow_nonneg hρhi_pos.le T)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero T hρhi_pos.ne')
    have h2 : ρ_hi ^ T * D₀_hi ≤ ς_lo * (δ / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ς_lo * δ)
      have halg : ς_lo * δ * (2 * D₀_hi / (ς_lo * δ) * ρ_hi ^ T) = 2 * (ρ_hi ^ T * D₀_hi) := by
        field_simp
      linarith
    have hρ_pow : ρ ^ T ≤ ρ_hi ^ T := pow_le_pow_left₀ hρ_pos.le hρ_le_ρhi T
    have hΔ_int_nn : 0 ≤ ∫ ω, Δ 0 ω ∂μ := integral_nonneg_of_ae (hΔ_nn 0)
    calc ρ ^ T * (∫ ω, Δ 0 ω ∂μ) ≤ ρ_hi ^ T * D₀_hi :=
          mul_le_mul hρ_pow hΔ0_le hΔ_int_nn (pow_nonneg hρhi_pos.le T)
      _ ≤ ς_lo * (δ / 2) := h2
      _ ≤ ς * (δ / 2) := mul_le_mul_of_nonneg_right hς_ge (div_nonneg hδ.le zero_le_two)
  have hprob := Optimization.one_sub_le_prob_subopt_lt_of_uncond_steps hΔ_adp hΔ_int hΔ_nn
    hρ_pos.le hρ_lt hb_nn hς_pos T hstep hT_le hb_le
  have hsc := strongConvexOn_frobInner_iff.mpr
    (isStronglyConvex_rhpgStageCost A B hQ hR hQN hS₀ hh Ktail)
  have hmin_cost : IsMinOn (rhpgStageCost A B Q R QN S₀ N Ktail h) Set.univ Kstar_h :=
    fun y _ ↦ rhpgStageCost_opt_le A B hQ hR hQN hS₀.posSemidef hh Ktail y
  have hsub : {ω | Δ T ω < ς} ⊆
      {ω | ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω - Kstar_h‖ ≤ ε} := by
    intro ω hω
    change ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω - Kstar_h‖ ≤ ε
    have hsq := @Optimization.norm_sub_sq_le_of_strongConvexOn (Matrix m n ℝ)
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace α_h hαh_pos
      (rhpgStageCost A B Q R QN S₀ N Ktail h) hsc Kstar_h hmin_cost
      (rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω)
    have hlt : ‖rhpgIterates A B Q R QN N Ktail h r η x₀ Kinit T ω - Kstar_h‖ ^ 2 < ε ^ 2 := by
      have hmul : (2 / α_h) * Δ T ω < (2 / α_h) * ς :=
        mul_lt_mul_of_pos_left hω (div_pos two_pos hαh_pos)
      have halg : (2 / α_h) * ς = ε ^ 2 := by dsimp [ς]; field_simp
      linarith
    exact le_of_sq_le_sq hlt.le hε.le
  exact hprob.trans (measureReal_mono hsub)

end StageStepsizeAndBound
end InnerLoopAndLemmaC1
end Papers.arxiv_2302_13144
