module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohan Zhao, Kirill Serkh, "A Continuation
   Method for Fitting a Bandlimited Curve to Points in the Plane", arXiv:2301.04241v1,
   https://arxiv.org/abs/2301.04241v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04241.BezierClosed
public import Papers.arxiv_2301_04241.ChebyshevSpectral
public import Papers.arxiv_2301_04241.ContinuationLoop
public import Papers.arxiv_2301_04241.FourierFilter
public import Papers.arxiv_2301_04241.SpectralFeedback

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# End-to-End Spectral Gaussian Continuation Pipeline (§3.1–§3.8)

Concrete end-to-end integration of the entire curve-fitting continuation algorithm of *A
Continuation Method for Fitting a Bandlimited Curve to Points in the Plane* (`arXiv:2301.04241v1`)
in Lean with standard Lean axioms and zero abstract filter-callback parameters:

1. **Initial $C^2$ Cubic Bézier States & Canonical Angle Lifts (§3.1–§3.2)**:
   `initialOpenSplineState` and `initialClosedSplineState` initialize `ContinuationState` directly
   from `openCubicBezierSpline` (`L = n`) and `closedCubicBezierSpline` (`L = n + 1`) using
   `curveOpenAngleLift` and `curveClosedAngleLift`, unconditionally satisfying $C^2$ regularity,
   knot interpolation, and periodicity (in the closed case), and yielding $C^1$ continuous /
   quasi-periodic tangential-angle lifts whenever the initial spline is regular.
2. **Concrete Spectral Filters, Spline-Initialized Pipelines & Discrete Closure (§3.1–§3.8)**:
   `openChebFilterOp`, `closedFourierSpeedFilterOp`, and `closedFourierAngleFilterOp` certify
   unconditional `C^∞` regularity and periodicity/quasi-periodicity; `openSplinePipeline_spec`,
   `openSplinePipeline_knots_spec`, `closedSplinePipeline_spec`, and
   `closedSplinePipeline_knots_spec` wire `initialOpenSplineState` / `initialClosedSplineState`
   directly into `openContinuationIterate` / `closedContinuationIterate`; and
   `concreteDiscreteClosedStep` captures the discrete Step 5 → Step 6 trapezoidal Gram–Schmidt
   projection (`filteredClosedSpeedSamples` + `filteredClosedAngleSamples` → `closeCurveSpeed`).
3. **Non-Triviality Dependence Witness (`§3.8`)**:
   `openSpectralContinuationStep_depends_on_curve_sigma_C` proves that
   `openSpectralContinuationStep` genuinely depends on its input curve `γ` at step 1 AND on the
   Gaussian width parameter `σ` and target vertices `C` at step 2.
4. **End-to-End Multi-Step & Closed-Loop Algorithm Benchmarks (§3.1–§3.8)**:
   `ellipse_closed_pipeline_benchmark`, `ellipse_spline_closed_pipeline_benchmark`,
   `open_spline_pipeline_benchmark`, `open_spectral_algorithm_benchmark`, and
   `ellipse_closed_spectral_algorithm_benchmark` instantiate `openContinuationIterate`,
   `closedContinuationIterate`, `runOpenAlgorithmBounded`, `runClosedAlgorithmBounded`,
   `runOpenContinuationBounded`, and `runClosedContinuationBounded` on non-circular planar
   benchmarks.

## Main declarations

* `initialOpenSplineState`, `initialOpenSplineState_spec`,
  `isContinuousAngleLift_initialOpenSplineState`, `initialClosedSplineState`,
  `initialClosedSplineState_spec`, `isContinuousAngleLift_initialClosedSplineState`.
* `openChebFilterOp`, `closedFourierSpeedFilterOp`, `closedFourierAngleFilterOp`,
  `concreteDiscreteClosedStep`, `concreteDiscreteClosedStep_spec`,
  `openSplinePipeline_spec`, `openSplinePipeline_knots_spec`, `closedSplinePipeline_spec`,
  `closedSplinePipeline_knots_spec`.
* `openSpectralContinuationStep_depends_on_curve_sigma_C`.
* `ellipse_closed_pipeline_benchmark`, `ellipse_spline_closed_pipeline_benchmark`,
  `open_spline_pipeline_benchmark`, `open_spectral_algorithm_benchmark`,
  `ellipse_closed_spectral_algorithm_benchmark`.

## Source correspondence

From `test131.tex` (`arXiv:2301.04241v1`):
* §3.1 (`sec:initialinterp`, lines 1049–1073): `initialOpenSplineState`,
  `initialClosedSplineState`.
* §3.2–§3.8 (lines 1076–1582): `openChebFilterOp`, `closedFourierSpeedFilterOp`,
  `closedFourierAngleFilterOp`, `concreteDiscreteClosedStep`, `openSplinePipeline_spec`,
  `closedSplinePipeline_spec`, `openSpectralContinuationStep_depends_on_curve_sigma_C`, and
  bounded closed-loop algorithm benchmarks.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Function Set Polynomial
open scoped ContDiff Real Matrix

namespace Papers.arxiv_2301_04241

/-! ### Section 1: Initial Cubic Bézier States and Canonical Angle Lifts -/

section InitialSplineStates

/-- Concrete initial continuation state constructed from the open clamped $C^2$ cubic Bézier
spline interpolating `C : Fin (n + 1) → ℝ²` with endpoint slopes `cLeft` and `cRight`. -/
def initialOpenSplineState (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (cLeft cRight : EuclideanSpace ℝ (Fin 2)) : ContinuationState :=
  let S := openCubicBezierSpline n hn C cLeft cRight
  { theta := curveOpenAngleLift S (n : ℝ)
    speed := curveSpeed S
    curve := S }

theorem initialOpenSplineState_def (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (cLeft cRight : EuclideanSpace ℝ (Fin 2)) :
    initialOpenSplineState n hn C cLeft cRight =
      let S := openCubicBezierSpline n hn C cLeft cRight
      { theta := curveOpenAngleLift S (n : ℝ)
        speed := curveSpeed S
        curve := S } := by rfl

@[simp, grind =]
theorem initialOpenSplineState_curve (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (cLeft cRight : EuclideanSpace ℝ (Fin 2)) :
    (initialOpenSplineState n hn C cLeft cRight).curve =
      openCubicBezierSpline n hn C cLeft cRight := by rfl

/-- Step 1 invariants for `initialOpenSplineState`: global $C^2$ regularity (hence $C^2$ on
`[0, n]`), exact knot interpolation `st₀.curve i = C i`, and prescribed endpoint tangents. -/
theorem initialOpenSplineState_spec (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (cLeft cRight : EuclideanSpace ℝ (Fin 2)) :
    let st₀ := initialOpenSplineState n hn C cLeft cRight
    ContDiff ℝ 2 st₀.curve ∧
      ContDiffOn ℝ 2 st₀.curve (Set.Icc 0 (n : ℝ)) ∧
      (∀ i : Fin (n + 1), st₀.curve (i.val : ℝ) = C i) ∧
      derivWithin st₀.curve (Set.Icc 0 (n : ℝ)) 0 = cLeft ∧
      derivWithin st₀.curve (Set.Icc 0 (n : ℝ)) (n : ℝ) = cRight := by
  dsimp only
  rw [initialOpenSplineState_curve]
  exact ⟨openCubicBezierSpline_contDiff n hn C cLeft cRight,
    openCubicBezierSpline_contDiffOn n hn C cLeft cRight,
    fun i ↦ openCubicBezierSpline_knot n hn C cLeft cRight i,
    (openCubicBezierSpline_deriv_zero n hn C cLeft cRight).2,
    (openCubicBezierSpline_deriv_last n hn C cLeft cRight).2⟩

/-- When the initial open cubic Bézier spline is regular on `[0, n]`, `initialOpenSplineState`
carries a $C^1$ continuous tangential-angle lift on `[0, n]`. -/
theorem isContinuousAngleLift_initialOpenSplineState (n : ℕ) (hn : 1 ≤ n)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (cLeft cRight : EuclideanSpace ℝ (Fin 2))
    (hreg : ∀ t ∈ Set.Icc 0 (n : ℝ),
      tangentVec (openCubicBezierSpline n hn C cLeft cRight) t ≠ 0) :
    let st₀ := initialOpenSplineState n hn C cLeft cRight
    IsContinuousAngleLift st₀.curve 0 (n : ℝ) st₀.theta ∧
      ContDiffOn ℝ 1 st₀.theta (Set.Icc 0 (n : ℝ)) := by
  dsimp only
  have hcd : ContDiff ℝ 2 (openCubicBezierSpline n hn C cLeft cRight) :=
    openCubicBezierSpline_contDiff n hn C cLeft cRight
  have hcont : ContinuousOn (tangentVec (openCubicBezierSpline n hn C cLeft cRight))
      (Set.Icc 0 (n : ℝ)) := by
    rw [funext (tangentVec_def _)]; exact (hcd.continuous_deriv (by norm_num)).continuousOn
  have hlift := (curveOpenAngleLift_of_regular (Nat.cast_nonneg n) hcont hreg).1
  have hcd1 : ContDiffOn ℝ 1
      (curveOpenAngleLift (openCubicBezierSpline n hn C cLeft cRight) (n : ℝ))
      (Set.Icc 0 (n : ℝ)) :=
    contDiffOn_curveOpenAngleLift_of_contDiff (Nat.cast_nonneg n) hcd hreg
  exact ⟨hlift, hcd1⟩

/-- Concrete initial continuation state constructed from the closed periodic $C^2$ cubic Bézier
spline interpolating `C : Fin (n + 1) → ℝ²` with period `n + 1`. -/
def initialClosedSplineState (n : ℕ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    ContinuationState :=
  let S := closedCubicBezierSpline n C
  let L : ℝ := ((n + 1 : ℕ) : ℝ)
  { theta := curveClosedAngleLift S L
    speed := curveSpeed S
    curve := S }

theorem initialClosedSplineState_def (n : ℕ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    initialClosedSplineState n C =
      let S := closedCubicBezierSpline n C
      let L : ℝ := ((n + 1 : ℕ) : ℝ)
      { theta := curveClosedAngleLift S L
        speed := curveSpeed S
        curve := S } := by rfl

@[simp, grind =]
theorem initialClosedSplineState_curve (n : ℕ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    (initialClosedSplineState n C).curve = closedCubicBezierSpline n C := by rfl

/-- Step 1 invariants for `initialClosedSplineState`: global $C^2$ regularity,
`(n + 1)`-periodicity, exact knot interpolation `st₀.curve i = C i`, and periodic $C^1$/$C^2$
endpoint closure. -/
theorem initialClosedSplineState_spec (n : ℕ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    let st₀ := initialClosedSplineState n C
    st₀.curve = closedCubicBezierSpline n C ∧
      ContDiff ℝ 2 st₀.curve ∧
      Function.Periodic st₀.curve ((n + 1 : ℕ) : ℝ) ∧
      (∀ i : Fin (n + 1), st₀.curve (i.val : ℝ) = C i) ∧
      deriv st₀.curve 0 = deriv st₀.curve ((n + 1 : ℕ) : ℝ) ∧
      iteratedDeriv 2 st₀.curve 0 = iteratedDeriv 2 st₀.curve ((n + 1 : ℕ) : ℝ) := by
  dsimp only
  rw [initialClosedSplineState_curve]
  exact ⟨rfl,
    closedCubicBezierSpline_contDiff n C,
    closedCubicBezierSpline_periodic n C,
    fun i ↦ closedCubicBezierSpline_knot n C i,
    closedCubicBezierSpline_deriv_closure n C,
    closedCubicBezierSpline_secondDeriv_closure n C⟩

/-- When the initial closed periodic cubic Bézier spline is regular on `[0, n + 1]`,
`initialClosedSplineState` carries a $C^1$ continuous tangential-angle lift on `[0, n + 1]` and a
globally quasi-periodic angle function with unique integer winding jump `2π w`. -/
theorem isContinuousAngleLift_initialClosedSplineState (n : ℕ)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2))
    (hreg : ∀ t ∈ Set.Icc 0 ((n + 1 : ℕ) : ℝ),
      tangentVec (closedCubicBezierSpline n C) t ≠ 0) :
    let st₀ := initialClosedSplineState n C
    let L : ℝ := ((n + 1 : ℕ) : ℝ)
    IsContinuousAngleLift st₀.curve 0 L st₀.theta ∧
      ContDiffOn ℝ 1 st₀.theta (Set.Icc 0 L) ∧
      (∃! w : ℤ, IsQuasiPeriodic st₀.theta (2 * Real.pi * (w : ℝ)) L) ∧
      Function.Periodic (fun t ↦ unitVec (st₀.theta t)) L := by
  dsimp only
  set S := closedCubicBezierSpline n C
  set L : ℝ := ((n + 1 : ℕ) : ℝ)
  have hL : 0 < L := by positivity
  have hcd : ContDiff ℝ 2 S := closedCubicBezierSpline_contDiff n C
  have hperS : Function.Periodic S L := closedCubicBezierSpline_periodic n C
  obtain ⟨hlift, huniq, hper_u⟩ :=
    curveClosedAngleLift_of_regular hL (hcd.of_le (by simp)) hperS hreg
  have hcd1 : ContDiffOn ℝ 1 (curveClosedAngleLift S L) (Set.Icc 0 L) :=
    (contDiffOn_curveOpenAngleLift_of_contDiff hL.le hcd hreg).congr fun x hx ↦ by
      rw [curveClosedAngleLift_def]; exact quasiPeriodicExtend_eqOn hL hx
  exact ⟨hlift, hcd1, huniq, hper_u⟩

end InitialSplineStates

/-! ### Section 2: Concrete Spectral Filters, Spline-Initialized Pipelines & Discrete Closure -/

section ConcretePipelines

/-- Concrete Chebyshev-Lobatto Gaussian spectral filter operator on `[0, L]`: samples `f` at the
`N` practical Chebyshev-Gauss-Lobatto nodes `cglNodeInterval L N`, computes its discrete Chebyshev
coefficients, attenuates them by `exp(-π k^2 / a^2)`, and evaluates the resulting Chebyshev
expansion on `ℝ`. -/
def openChebFilterOp (L a : ℝ) (N : ℕ) (hN : 2 ≤ N) (f : ℝ → ℝ) : ℝ → ℝ :=
  filteredOpenFunction L a (discreteChebyshevCoeff hN (fun j ↦ f (cglNodeInterval L N j)))

theorem openChebFilterOp_def (L a : ℝ) (N : ℕ) (hN : 2 ≤ N) (f : ℝ → ℝ) :
    openChebFilterOp L a N hN f =
      filteredOpenFunction L a (discreteChebyshevCoeff hN (fun j ↦ f (cglNodeInterval L N j))) := by
  rfl

@[simp]
theorem openChebFilterOp_cglNodeInterval {L : ℝ} (hL : L ≠ 0) (a : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (f : ℝ → ℝ) (j : Fin N) :
    openChebFilterOp L a N hN f (cglNodeInterval L N j) =
      filteredOpenSamples a (discreteChebyshevCoeff hN (fun m ↦ f (cglNodeInterval L N m))) j := by
  rw [openChebFilterOp_def, filteredOpenFunction_cglNodeInterval hL]

/-- Unconditional global `C^∞` regularity of `openChebFilterOp` for every `f : ℝ → ℝ`. -/
@[fun_prop]
theorem contDiff_openChebFilterOp (L a : ℝ) (N : ℕ) (hN : 2 ≤ N) (f : ℝ → ℝ) :
    ContDiff ℝ ∞ (openChebFilterOp L a N hN f) :=
  contDiff_filteredOpenFunction L a _ ∞

/-- Concrete Fourier Gaussian filter operator on `L`-periodic speed functions sampled at the `N`
equispaced nodes `fourierNode L N`. -/
def closedFourierSpeedFilterOp (L a : ℝ) (N : ℕ) (s : ℝ → ℝ) : ℝ → ℝ :=
  filteredClosedSpeed L a (fun j ↦ s (fourierNode L N j))

theorem closedFourierSpeedFilterOp_def (L a : ℝ) (N : ℕ) (s : ℝ → ℝ) :
    closedFourierSpeedFilterOp L a N s =
      filteredClosedSpeed L a (fun j ↦ s (fourierNode L N j)) := by rfl

@[simp]
theorem closedFourierSpeedFilterOp_fourierNode {L : ℝ} (hL : L ≠ 0) (a : ℝ) (N : ℕ)
    (s : ℝ → ℝ) (j : Fin N) :
    closedFourierSpeedFilterOp L a N s (fourierNode L N j) =
      filteredClosedSpeedSamples a (fun m ↦ s (fourierNode L N m)) j := by
  rw [closedFourierSpeedFilterOp_def, filteredClosedSpeed_fourierNode hL]

/-- Unconditional `C^∞` regularity of `closedFourierSpeedFilterOp` for every `s : ℝ → ℝ`. -/
@[fun_prop]
theorem contDiff_closedFourierSpeedFilterOp (L a : ℝ) (N : ℕ) (s : ℝ → ℝ) :
    ContDiff ℝ ∞ (closedFourierSpeedFilterOp L a N s) := by
  rw [closedFourierSpeedFilterOp_def]
  exact contDiff_filteredClosedSpeed L a _ ∞

/-- Unconditional `L`-periodicity of `closedFourierSpeedFilterOp` for `L ≠ 0`. -/
theorem periodic_closedFourierSpeedFilterOp {L : ℝ} (hL : L ≠ 0) (a : ℝ) (N : ℕ)
    (s : ℝ → ℝ) : Function.Periodic (closedFourierSpeedFilterOp L a N s) L := by
  rw [closedFourierSpeedFilterOp_def]
  exact periodic_filteredClosedSpeed hL a _

/-- Concrete Fourier Gaussian filter operator on quasi-periodic tangent angles with integer winding
number `w : ℤ` (linear jump `2π w`), detrending at `fourierNode L N`, filtering, and retrending. -/
def closedFourierAngleFilterOp (L : ℝ) (w : ℤ) (a : ℝ) (N : ℕ) (θ : ℝ → ℝ) : ℝ → ℝ :=
  filteredClosedAngle L (2 * Real.pi * (w : ℝ)) a (fun j ↦ θ (fourierNode L N j))

theorem closedFourierAngleFilterOp_def (L : ℝ) (w : ℤ) (a : ℝ) (N : ℕ) (θ : ℝ → ℝ) :
    closedFourierAngleFilterOp L w a N θ =
      filteredClosedAngle L (2 * Real.pi * (w : ℝ)) a (fun j ↦ θ (fourierNode L N j)) := by rfl

@[simp]
theorem closedFourierAngleFilterOp_fourierNode {L : ℝ} (hL : L ≠ 0) (w : ℤ) (a : ℝ) (N : ℕ)
    (θ : ℝ → ℝ) (j : Fin N) :
    closedFourierAngleFilterOp L w a N θ (fourierNode L N j) =
      filteredClosedAngleSamples L (2 * Real.pi * (w : ℝ)) a
        (fun m ↦ θ (fourierNode L N m)) j := by
  rw [closedFourierAngleFilterOp_def, filteredClosedAngle_fourierNode hL]

/-- Unconditional `C^∞` regularity of `closedFourierAngleFilterOp` for every `θ : ℝ → ℝ`. -/
@[fun_prop]
theorem contDiff_closedFourierAngleFilterOp (L : ℝ) (w : ℤ) (a : ℝ) (N : ℕ) (θ : ℝ → ℝ) :
    ContDiff ℝ ∞ (closedFourierAngleFilterOp L w a N θ) := by
  rw [closedFourierAngleFilterOp_def]
  exact contDiff_filteredClosedAngle L (2 * Real.pi * (w : ℝ)) a _ ∞

/-- Unconditional quasi-periodicity of `closedFourierAngleFilterOp` with shift `2π w` over `L`. -/
theorem quasiPeriodic_closedFourierAngleFilterOp {L : ℝ} (hL : L ≠ 0) (w : ℤ) (a : ℝ) (N : ℕ)
    (θ : ℝ → ℝ) :
    IsQuasiPeriodic (closedFourierAngleFilterOp L w a N θ) (2 * Real.pi * (w : ℝ)) L := by
  rw [closedFourierAngleFilterOp_def]
  exact quasiPeriodic_filteredClosedAngle hL (2 * Real.pi * (w : ℝ)) a _

/-- Unconditional `L`-periodicity of the filtered unit tangent field `unitVec ∘ θ_filt`. -/
theorem periodic_unitVec_closedFourierAngleFilterOp {L : ℝ} (hL : L ≠ 0) (w : ℤ) (a : ℝ) (N : ℕ)
    (θ : ℝ → ℝ) :
    Function.Periodic (fun t ↦ unitVec (closedFourierAngleFilterOp L w a N θ t)) L := by
  intro t; dsimp only
  have hqp := (isQuasiPeriodic_def _ _ _).mp (quasiPeriodic_closedFourierAngleFilterOp hL w a N θ) t
  rw [hqp, unitVec_add_int_mul_two_pi]

/-- Complete open-curve pipeline initialized at `initialOpenSplineState` (`L = n`, `1 ≤ n`):
at `k = 0`, the curve is the $C^2$ clamped cubic Bézier spline interpolating `C i` at `(i.val : ℝ)`;
for every `k ≥ 1`, `openContinuationIterate` yields a globally `C^∞` curve interpolating `C i` at
`t0 i`. -/
theorem openSplinePipeline_spec {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) {t0 : Fin (n + 1) → ℝ} (ht : Function.Injective t0)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (cLeft cRight : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    let st₀ := initialOpenSplineState n hn C cLeft cRight
    let stk := openContinuationIterate (n : ℝ) σ aSched N hN t0 C k st₀
    (k = 0 →
      ContDiffOn ℝ 2 stk.curve (Set.Icc 0 (n : ℝ)) ∧
        (∀ i : Fin (n + 1), stk.curve (i.val : ℝ) = C i)) ∧
      (1 ≤ k →
        ContDiff ℝ ∞ stk.curve ∧
          stk.speed = curveSpeed stk.curve ∧
          stk.theta = curveOpenAngleLift stk.curve (n : ℝ) ∧
          (∀ i : Fin (n + 1), stk.curve (t0 i) = C i)) := by
  dsimp only
  have hinit := initialOpenSplineState_spec n hn C cLeft cRight
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_⟩
  · subst hk0; rw [openContinuationIterate_zero]; exact ⟨hinit.2.1, hinit.2.2.1⟩
  · exact openContinuationIterate_spec hn_nonneg hn0 hσ aSched N hN ht C _ hk1

/-- Uniform-knot specialization of `openSplinePipeline_spec` (`t0 i = i`): every iterate `k : ℕ`
interpolates `C i` at `(i.val : ℝ)`, with `C^2` regularity at `k = 0` and `C^∞` regularity for
every `k ≥ 1`. -/
theorem openSplinePipeline_knots_spec {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (cLeft cRight : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) :
    let t0 : Fin (n + 1) → ℝ := fun i ↦ (i.val : ℝ)
    let st₀ := initialOpenSplineState n hn C cLeft cRight
    let stk := openContinuationIterate (n : ℝ) σ aSched N hN t0 C k st₀
    ContDiffOn ℝ 2 stk.curve (Set.Icc 0 (n : ℝ)) ∧
      (∀ i : Fin (n + 1), stk.curve (i.val : ℝ) = C i) ∧
      (1 ≤ k → ContDiff ℝ ∞ stk.curve) := by
  intro t0 st₀ stk
  have ht_inj : Function.Injective t0 := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hspec := openSplinePipeline_spec hn hσ aSched N hN ht_inj C cLeft cRight k
  dsimp only at hspec
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact ⟨(hspec.1 rfl).1, (hspec.1 rfl).2, fun hk ↦ by omega⟩
  · have hk1 := hspec.2 hkpos
    exact ⟨hk1.1.contDiffOn.of_le (by norm_num), hk1.2.2.2, fun _ ↦ hk1.1⟩

/-- Complete closed-curve pipeline initialized at `initialClosedSplineState` (`L = n + 1`):
at `k = 0`, the curve is `closedCubicBezierSpline n C`, `C^2`, `(n + 1)`-periodic, and interpolates
`C i` at `(i.val : ℝ)`; at every `k ≥ 1`, `closedContinuationIterate` is `C^∞`, `(n + 1)`-periodic,
closed, and interpolates `C i` at `t0 i`. -/
theorem closedSplinePipeline_spec (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (aSched : ℕ → ℝ) (N : ℕ)
    {t0 : Fin (n + 1) → ℝ}
    (ht_mod : ∀ i j : Fin (n + 1), i ≠ j → ∀ m : ℤ,
      (t0 i - t0 j) / ((n + 1 : ℕ) : ℝ) ≠ (m : ℝ))
    (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let L : ℝ := ((n + 1 : ℕ) : ℝ)
    let st₀ := initialClosedSplineState n C
    let stk := closedContinuationIterate L σ aSched N t0 C k st₀
    (k = 0 →
      stk.curve = closedCubicBezierSpline n C ∧
        ContDiff ℝ 2 stk.curve ∧
        Function.Periodic stk.curve L ∧
        (∀ i : Fin (n + 1), stk.curve (i.val : ℝ) = C i)) ∧
      (1 ≤ k →
        ContDiff ℝ ∞ stk.curve ∧
          Function.Periodic stk.curve L ∧
          stk.curve 0 = stk.curve L ∧
          stk.speed = curveSpeed stk.curve ∧
          Function.Periodic stk.speed L ∧
          stk.theta = curveClosedAngleLift stk.curve L ∧
          (∀ i : Fin (n + 1), stk.curve (t0 i) = C i)) := by
  dsimp only
  have hL : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hinit := initialClosedSplineState_spec n C
  refine ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_⟩
  · subst hk0; rw [closedContinuationIterate_zero]
    exact ⟨hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1⟩
  · exact closedContinuationIterate_spec hL hσ aSched N ht_mod C _ hk1

private lemma natCast_distinct_mod (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) (m : ℤ) :
    ((i.val : ℝ) - (j.val : ℝ)) / ((n + 1 : ℕ) : ℝ) ≠ (m : ℝ) := by
  intro hm
  have hL : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul : (i.val : ℝ) - (j.val : ℝ) = (m : ℝ) * ((n + 1 : ℕ) : ℝ) := (div_eq_iff hL).mp hm
  have hint : (i.val : ℤ) - (j.val : ℤ) = m * ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hmul
  have hm0 : m = 0 := by
    have hi0 : (0 : ℤ) ≤ i.val := Int.natCast_nonneg _
    have hj0 : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
    have hi : (i.val : ℤ) ≤ n := Int.ofNat_le.mpr (Nat.le_of_lt_succ i.isLt)
    have hj : (j.val : ℤ) ≤ n := Int.ofNat_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hn1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hle : m ≤ -1 := by omega
      nlinarith
    · rfl
    · have hge : 1 ≤ m := by omega
      nlinarith
  subst hm0
  simp only [zero_mul, sub_eq_zero] at hint
  exact hij (Fin.ext (by omega))

/-- Uniform-knot specialization of `closedSplinePipeline_spec` (`t0 i = i`): every iterate
`k : ℕ` is `(n + 1)`-periodic and interpolates `C i` at `(i.val : ℝ)`, with `C^2` regularity at
`k = 0` and `C^∞` regularity for every `k ≥ 1`. -/
theorem closedSplinePipeline_knots_spec (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (aSched : ℕ → ℝ) (N : ℕ) (C : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let L : ℝ := ((n + 1 : ℕ) : ℝ)
    let t0 : Fin (n + 1) → ℝ := fun i ↦ (i.val : ℝ)
    let st₀ := initialClosedSplineState n C
    let stk := closedContinuationIterate L σ aSched N t0 C k st₀
    ContDiff ℝ 2 stk.curve ∧
      Function.Periodic stk.curve L ∧
      stk.curve 0 = stk.curve L ∧
      (∀ i : Fin (n + 1), stk.curve (i.val : ℝ) = C i) ∧
      (1 ≤ k → ContDiff ℝ ∞ stk.curve) := by
  intro L t0 st₀ stk
  have hspec := closedSplinePipeline_spec n hσ aSched N (natCast_distinct_mod n) C k
  dsimp only at hspec
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h0 := hspec.1 rfl
    have h0L : stk.curve 0 = stk.curve L := by
      have hp := h0.2.2.1 0; rw [zero_add] at hp; exact hp.symm
    exact ⟨h0.2.1, h0.2.2.1, h0L, h0.2.2.2, fun hk ↦ by omega⟩
  · have hk1 := hspec.2 hkpos
    exact ⟨hk1.1.of_le (by norm_num), hk1.2.1, hk1.2.2.1, hk1.2.2.2.2.2.2, fun _ ↦ hk1.1⟩

/-- Concrete discrete closed-curve Step 5 → Step 6 pipeline: applies `filteredClosedAngleSamples`
and `filteredClosedSpeedSamples`, then projects the filtered speeds via two-step trapezoidal
Gram–Schmidt orthogonalization `closeCurveSpeed`. -/
def concreteDiscreteClosedStep (L : ℝ) (w : ℤ) (a : ℝ) {N : ℕ}
    (θ sPrime : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let θf := filteredClosedAngleSamples L (2 * Real.pi * (w : ℝ)) a θ
  let sf := filteredClosedSpeedSamples a sPrime
  (θf, closeCurveSpeed θf sf)

theorem concreteDiscreteClosedStep_def (L : ℝ) (w : ℤ) (a : ℝ) {N : ℕ}
    (θ sPrime : Fin N → ℝ) :
    concreteDiscreteClosedStep L w a θ sPrime =
      (filteredClosedAngleSamples L (2 * Real.pi * (w : ℝ)) a θ,
        closeCurveSpeed (filteredClosedAngleSamples L (2 * Real.pi * (w : ℝ)) a θ)
          (filteredClosedSpeedSamples a sPrime)) := by rfl

/-- Exact discrete closure and $L^2$-optimality for `concreteDiscreteClosedStep`, plus exact
reality of the filtered IDFT speed samples for every `N ≥ 1`. -/
theorem concreteDiscreteClosedStep_spec (L : ℝ) (w : ℤ) (a : ℝ) {N : ℕ} (hN : 0 < N)
    (θ sPrime : Fin N → ℝ) :
    let res := concreteDiscreteClosedStep L w a θ sPrime
    res.1 = filteredClosedAngleSamples L (2 * Real.pi * (w : ℝ)) a θ ∧
      IsDiscreteClosedSpeed res.1 res.2 ∧
      ((L / (N : ℝ)) * ∑ j : Fin N, res.2 j * Real.cos (res.1 j) = 0 ∧
        (L / (N : ℝ)) * ∑ j : Fin N, res.2 j * Real.sin (res.1 j) = 0) ∧
      trapInner res.2 (fun j ↦ Real.cos (res.1 j)) = 0 ∧
      trapInner res.2 (fun j ↦ Real.sin (res.1 j)) = 0 ∧
      IsLeast
        {d : ℝ | ∃ v : Fin N → ℝ, IsDiscreteClosedSpeed res.1 v ∧
          d = ∑ j : Fin N, (v j - filteredClosedSpeedSamples a sPrime j) ^ 2}
        (∑ j : Fin N, (res.2 j - filteredClosedSpeedSamples a sPrime j) ^ 2) ∧
      (∀ j : Fin N, (filteredClosedSpeedSamples a sPrime j : ℂ) =
        centeredIDFT N (fourierGaussianFilter a (centeredDFT (fun m ↦ (sPrime m : ℂ)))) j) := by
  dsimp only
  rw [concreteDiscreteClosedStep_def]
  refine ⟨rfl, isDiscreteClosedSpeed_closeCurveSpeed _ _, quadrature_closeCurveSpeed_eq_zero L _ _,
    trapInner_closeCurveSpeed_cos _ _, trapInner_closeCurveSpeed_sin _ _,
    isLeast_closeCurveSpeed_l2 _ _, fun j ↦ ?_⟩
  apply Complex.ext
  · rw [Complex.ofReal_re, filteredClosedSpeedSamples_def]
  · exact (im_centeredIDFT_fourierGaussianFilter_real_eq_zero hN a sPrime j).symm

/-- Agreement between continuous filtering (`closedFourierAngleFilterOp`,
`closedFourierSpeedFilterOp`) sampled at `fourierNode L N` and `concreteDiscreteClosedStep`. -/
theorem concreteDiscreteClosedStep_eq_fourierNode {L : ℝ} (hL : L ≠ 0) (w : ℤ) (a : ℝ) (N : ℕ)
    (θ s : ℝ → ℝ) :
    concreteDiscreteClosedStep L w a (fun j ↦ θ (fourierNode L N j))
        (fun j ↦ s (fourierNode L N j)) =
      (fun j ↦ closedFourierAngleFilterOp L w a N θ (fourierNode L N j),
        closeCurveSpeed (fun j ↦ closedFourierAngleFilterOp L w a N θ (fourierNode L N j))
          (fun j ↦ closedFourierSpeedFilterOp L a N s (fourierNode L N j))) := by
  rw [concreteDiscreteClosedStep_def]
  have hθ : filteredClosedAngleSamples L (2 * Real.pi * (w : ℝ)) a
      (fun j ↦ θ (fourierNode L N j)) =
      fun j ↦ closedFourierAngleFilterOp L w a N θ (fourierNode L N j) := by
    ext j; rw [closedFourierAngleFilterOp_fourierNode hL]
  have hs : filteredClosedSpeedSamples a (fun j ↦ s (fourierNode L N j)) =
      fun j ↦ closedFourierSpeedFilterOp L a N s (fourierNode L N j) := by
    ext j; rw [closedFourierSpeedFilterOp_fourierNode hL]
  rw [hθ, hs]

end ConcretePipelines

/-! ### Section 3: Non-Triviality Dependence Witness for `openSpectralContinuationStep` -/

section DependenceWitness

private lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_three : Real.exp 1 < (3 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_neg_inv_bounds : (1 / 3 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 10 / 27 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 1 < 3 := exp_one_lt_three
  rw [Real.exp_neg]
  have hlo : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (Real.exp_pos 1)]; linarith
  have hhi : (Real.exp 1)⁻¹ < 10 / 27 := by
    rw [← one_div, div_lt_iff₀ (Real.exp_pos 1)]; linarith
  exact ⟨hlo, hhi⟩

private lemma exp_neg_sq_le_half_pow (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  rw [show -(k : ℝ) = (k : ℕ) * (-1 : ℝ) by ring, Real.exp_nat_mul, Real.exp_neg]
  have h : (Real.exp 1)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr
    (by linarith [exp_one_gt_two])
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le) h k

private lemma openGaussian2_half_sol (σ d : ℝ) (hσ : 0 < σ) :
    (gaussianCollocationMatrix (fun j ↦ openGaussianBasis 1 σ ((![0, 1 / 2] : Fin 2 → ℝ) j))
        (![0, 1 / 2] : Fin 2 → ℝ))⁻¹ *ᵥ ![d, -d] =
      ![d / (1 - Real.exp (-σ / 4)), -d / (1 - Real.exp (-σ / 4))] := by
  let t0 : Fin 2 → ℝ := ![0, 1 / 2]
  let G := gaussianCollocationMatrix (fun j ↦ openGaussianBasis 1 σ (t0 j)) t0
  let e := Real.exp (-σ / 4)
  change G⁻¹ *ᵥ ![d, -d] = ![d / (1 - e), -d / (1 - e)]
  have h1e : 1 - e ≠ 0 := by
    have : e < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have ht_inj : Function.Injective t0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢
  have huG : IsUnit G := by
    change IsUnit (gaussianCollocationMatrix (fun j ↦ openGaussianBasis 1 σ (t0 j)) t0)
    rw [← openGaussianMatrix_def]; exact isUnit_openGaussianMatrix one_ne_zero hσ ht_inj
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp huG
  have hmul : G *ᵥ ![d / (1 - e), -d / (1 - e)] = ![d, -d] := by
    ext i; fin_cases i
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      dsimp only [G]
      rw [gaussianCollocationMatrix_apply, gaussianCollocationMatrix_apply]
      simp only [t0, Matrix.cons_val_zero, Matrix.cons_val_one, openGaussianBasis_def, div_one]
      rw [show (![0, 1 / 2] : Fin 2 → ℝ) ⟨0, by omega⟩ = 0 from rfl,
        show (![d, -d] : Fin 2 → ℝ) ⟨0, by omega⟩ = d from rfl,
        show -σ * (0 - 0 : ℝ) ^ 2 = 0 by ring, Real.exp_zero,
        show -σ * (0 - 1 / 2 : ℝ) ^ 2 = -σ / 4 by ring, show Real.exp (-σ / 4) = e from rfl]
      field_simp [h1e]; ring
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      dsimp only [G]
      rw [gaussianCollocationMatrix_apply, gaussianCollocationMatrix_apply]
      simp only [t0, Matrix.cons_val_zero, Matrix.cons_val_one, openGaussianBasis_def, div_one]
      rw [show (![0, 1 / 2] : Fin 2 → ℝ) ⟨1, by omega⟩ = 1 / 2 from rfl,
        show (![d, -d] : Fin 2 → ℝ) ⟨1, by omega⟩ = -d from rfl,
        show -σ * (1 / 2 - 0 : ℝ) ^ 2 = -σ / 4 by ring, show Real.exp (-σ / 4) = e from rfl,
        show -σ * (1 / 2 - 1 / 2 : ℝ) ^ 2 = 0 by ring, Real.exp_zero]
      field_simp [h1e]; ring
  calc G⁻¹ *ᵥ ![d, -d] = G⁻¹ *ᵥ (G *ᵥ ![d / (1 - e), -d / (1 - e)]) := by rw [hmul]
    _ = (G⁻¹ * G) *ᵥ ![d / (1 - e), -d / (1 - e)] := Matrix.mulVec_mulVec _ _ _
    _ = ![d / (1 - e), -d / (1 - e)] := by rw [Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]

private lemma openSpectral_linear_step1_half (σ α : ℝ) (hσ : 0 < σ) (hα : 0 < α) :
    openSpectralContinuationStep 1 σ 1 3 (by omega)
        (![0, 1 / 2] : Fin 2 → ℝ) ![planarPoint 0 0, planarPoint 1 0]
        (fun t ↦ planarPoint (α * t) 0) =
      fun t ↦ planarPoint
        (α * t + (2 - α) / 4 -
          ((2 - α) / 4) * (Real.exp (-σ * t ^ 2) - Real.exp (-σ * (t - 1 / 2) ^ 2)) /
            (1 - Real.exp (-σ / 4))) 0 := by
  let t0 : Fin 2 → ℝ := ![0, 1 / 2]
  let C : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarPoint 0 0, planarPoint 1 0]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint (α * t) 0
  change openSpectralContinuationStep 1 σ 1 3 (by omega) t0 C γ = _
  have hPx : (Polynomial.C α * Polynomial.X).natDegree < 3 :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
  have hPy : (0 : ℝ[X]).natDegree < 3 := by simp
  have hder : ∀ j : Fin 3, openSpectralDerivSamples 1 (N := 3) (by omega) γ j = (α, 0) := fun j ↦ by
    have hd := openSpectralDerivSamples_eq_of_polynomial one_ne_zero (by omega : 2 ≤ 3)
      (γ := γ) (Polynomial.C α * Polynomial.X) (0 : ℝ[X]) hPx hPy
      (fun t ↦ by dsimp only [γ]; simp [coordX_planarPoint])
      (fun t ↦ by dsimp only [γ]; simp [coordY_planarPoint]) j
    rw [hd.1]
    have htan : tangentVec γ (cglNodeInterval 1 3 j) = planarPoint α 0 := by
      have hdx : HasDerivAt (fun τ : ℝ ↦ α * τ) α (cglNodeInterval 1 3 j) := by
        simpa using (hasDerivAt_id' _).const_mul α
      have hdy : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (cglNodeInterval 1 3 j) := hasDerivAt_const _ _
      rw [tangentVec_def]; exact (hasDerivAt_planarPoint hdx hdy).deriv
    rw [htan, coordX_planarPoint, coordY_planarPoint]
  have hsp : openSpectralSpeedSamples 1 (N := 3) (by omega) γ = fun _ ↦ α := funext fun j ↦ by
    rw [openSpectralSpeedSamples_def, hder j]; simp [hα.le]
  have hang : openSpectralAngleSamples 1 (N := 3) (by omega) γ = fun _ ↦ 0 := by
    have hat : atan2Real 0 α = 0 := by
      simpa using atan2Real_smul_sin_cos hα ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    rw [openSpectralAngleSamples_def]
    apply unwrapAngles_eq_of_small_steps (by omega)
    · rw [hder ⟨0, by omega⟩]; exact hat.symm
    · intro j; rw [hder j]; exact ⟨0, by simp [hat]⟩
    · intro m hm; simp [Real.pi_pos]
  have hconst_cheb : ∀ v : ℝ,
      filteredOpenFunction 1 1 (discreteChebyshevCoeff (by omega : 2 ≤ 3) (fun _ : Fin 3 ↦ v)) =
        fun _ ↦ v := fun v ↦ by
    have hc : discreteChebyshevCoeff (by omega : 2 ≤ 3) (fun _ : Fin 3 ↦ v) = ![v, 0, 0] := by
      symm; apply discreteChebyshevCoeff_eq_of_collocation (by omega)
      intro i; rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three]; simp
    have hfo : ∀ t, filteredOpenFunction 1 1
        (discreteChebyshevCoeff (by omega : 2 ≤ 3) (fun _ : Fin 3 ↦ v)) t =
        chebyshevExpansionInterval 1 (chebyshevGaussianFilter 1
          (discreteChebyshevCoeff (by omega : 2 ≤ 3) (fun _ : Fin 3 ↦ v))) t :=
      fun t ↦ filteredOpenFunction_def 1 1 _ t
    ext t
    rw [hfo, hc, chebyshevExpansionInterval_def, chebyshevExpansion_eq_sum, Fin.sum_univ_three]
    simp
  have hγRaw : filteredOpenCurve (C 0) 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ).2
      (openSpectralTangent 1 (N := 3) (by omega) γ).1 = γ := by
    have hfc : ∀ (p₀ : EuclideanSpace ℝ (Fin 2)) (c2 c1 : Fin 3 → ℝ) (t : ℝ),
        filteredOpenCurve p₀ 1 1 c2 c1 t =
          reconstructCurve p₀ 0 (filteredOpenFunction 1 1 c2) (filteredOpenFunction 1 1 c1) t :=
      fun p₀ c2 c1 t ↦ filteredOpenCurve_def p₀ 1 1 c2 c1 t
    funext t
    rw [hfc, openSpectralTangent_def]
    dsimp only
    rw [hsp, hang, hconst_cheb α, hconst_cheb 0, reconstructCurve_eq_planarPoint
      ((continuous_const.mul (Real.continuous_cos.comp continuous_const)).intervalIntegrable _ _)
      ((continuous_const.mul (Real.continuous_sin.comp continuous_const)).intervalIntegrable _ _)]
    simp [C, γ, mul_comm]
  rw [openSpectralContinuationStep_def, hγRaw, gaussianRepositionStep_def]
  dsimp only
  set pSamples : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ γ (t0 i)
  have hp0 : pSamples 0 = planarPoint 0 0 := by simp [pSamples, t0, γ]
  have hp1 : pSamples 1 = planarPoint (α / 2) 0 := by simp [pSamples, t0, γ, div_eq_mul_inv]
  have hpBar : pointCentroid pSamples = planarPoint (α / 4) 0 := by
    rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid, Fin.sum_univ_two,
      Fin.sum_univ_two, hp0, hp1]; simp; ring
  have hcBar : pointCentroid C = planarPoint (1 / 2) 0 := by
    rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp [C]; ring
  have hψ : repositionOptAngle C pSamples = 0 := by
    have hcos : repositionCrossCos C pSamples = α / 4 := by
      rw [repositionCrossCos_def, Fin.sum_univ_two, hp0, hp1, hpBar, hcBar]
      simp [inner_eq_coord, C]; ring
    have hsin : repositionCrossSin C pSamples = 0 := by
      rw [repositionCrossSin_def, Fin.sum_univ_two, hp0, hp1, hpBar, hcBar]
      simp [C]
    rw [repositionOptAngle_def, hsin, hcos]
    simpa using atan2Real_smul_sin_cos (by positivity : 0 < α / 4)
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hΔ : repositionOptShift C pSamples = planarPoint ((2 - α) / 4) 0 := by
    rw [repositionOptShift_def, hpBar, hcBar, planarPoint_ext_iff]
    simp; ring
  have hrep : ∀ t : ℝ, repositionPoint (pointCentroid pSamples) (repositionOptShift C pSamples)
      (repositionOptAngle C pSamples) (γ t) = planarPoint (α * t + (2 - α) / 4) 0 := fun t ↦ by
    rw [repositionPoint_def, hψ, rotateVec_zero_angle, hpBar, hΔ, planarPoint_ext_iff]
    simp [γ]; ring
  have hdx : (fun i : Fin 2 ↦ coordX (C i - repositionPoint (pointCentroid pSamples)
      (repositionOptShift C pSamples) (repositionOptAngle C pSamples) (γ (t0 i)))) =
      ![-(2 - α) / 4, (2 - α) / 4] := by
    ext i; fin_cases i
    · rw [hrep]; simp [t0, C]; ring
    · rw [hrep]; simp [t0, C]; ring
  have hdy : (fun i : Fin 2 ↦ coordY (C i - repositionPoint (pointCentroid pSamples)
      (repositionOptShift C pSamples) (repositionOptAngle C pSamples) (γ (t0 i)))) = ![0, 0] := by
    ext i; fin_cases i <;> rw [hrep] <;> simp [t0, C]
  let da := -(2 - α) / 4
  have hcx := openGaussian2_half_sol σ da hσ
  rw [show ![da, -da] = ![-(2 - α) / 4, (2 - α) / 4] from
    congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons (by dsimp [da]; ring) rfl)] at hcx
  let d0 : ℝ := 0
  have hcy := openGaussian2_half_sol σ d0 hσ
  rw [show ![d0, -d0] = ![0, 0] by ext i; fin_cases i <;> simp [d0]] at hcy
  funext t; rw [planarPoint_ext_iff]; constructor
  · rw [coordX_perturbedPlanarCurve, hrep t, Fin.sum_univ_two, hdx, hcx, coordX_planarPoint]
    simp [t0, openGaussianBasis_def, da]; ring
  · rw [coordY_perturbedPlanarCurve, hrep t, Fin.sum_univ_two, hdy, hcy, coordY_planarPoint]
    simp [d0]

private lemma step2_separation_ineq {B4 B32 E₁ : ℝ}
    (hB4 : 3 / 8 < B4 ∧ B4 < 3 / 5) (hB32 : 0 < B32 ∧ B32 < 1 / 64)
    (hE1 : 0 < E₁ ∧ E₁ < 1 / 8) :
    (7 - B4) / 2 - (1 - E₁) * (3 - B4) * (1 + B4) / 8 ≠
      (7 - B32) / 2 - (1 - E₁) * (3 - B32) * (1 + B32) / 8 := by
  have hp1 : (36 / 10 : ℝ) < (3 - B4) * (1 + B4) := by nlinarith [hB4.1, hB4.2]
  have hm1 : 3 / 8 < (1 - E₁) * ((3 - B4) * (1 + B4)) / 8 := by nlinarith [hp1, hE1.1, hE1.2]
  have hlt3 : (7 - B4) / 2 - (1 - E₁) * (3 - B4) * (1 + B4) / 8 < 3 := by
    rw [mul_assoc (1 - E₁)]; linarith [hB4.1]
  have hp2 : (3 - B32) * (1 + B32) < 31 / 10 := by nlinarith [hB32.1, hB32.2]
  have hm2 : (1 - E₁) * ((3 - B32) * (1 + B32)) / 8 < 2 / 5 := by nlinarith [hp2, hE1.1, hE1.2]
  have hgt3 : 3 < (7 - B32) / 2 - (1 - E₁) * (3 - B32) * (1 + B32) / 8 := by
    rw [mul_assoc (1 - E₁)]; linarith [hB32.2]
  linarith

/-- Concrete non-equality witness proving `openSpectralContinuationStep` genuinely depends on its
input curve `γ` at step 1 AND on `(σ, C)` at step 2. -/
theorem openSpectralContinuationStep_depends_on_curve_sigma_C :
    let t0 : Fin 2 → ℝ := ![0, 1 / 2]
    let C₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarPoint 0 0, planarPoint 1 0]
    let C₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarPoint 0 0, planarPoint 2 0]
    let γ_a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint t 0
    let γ_b : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ planarPoint (4 * t) 0
    (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_a ≠
      openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b) ∧
    (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁
        (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b) ≠
      openSpectralContinuationStep 1 32 1 3 (by omega) t0 C₁
        (openSpectralContinuationStep 1 32 1 3 (by omega) t0 C₁ γ_b)) ∧
    (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁
        (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b) ≠
      openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₂
        (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₂ γ_b)) := by
  intro t0 C₁ C₂ γ_a γ_b
  have hB4 : let B := (Real.exp (-1) - Real.exp (-4)) / (1 - Real.exp (-1))
      3 / 8 < B ∧ B < 3 / 5 := by
    intro B
    have he4 : Real.exp (-4 : ℝ) ≤ 1 / 16 :=
      calc Real.exp (-4 : ℝ) = Real.exp (-(4 : ℕ)) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ 4 := exp_neg_sq_le_half_pow 4
        _ = 1 / 16 := by norm_num
    have h1 := exp_neg_inv_bounds.1; have h2 := exp_neg_inv_bounds.2
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.exp_pos (-4 : ℝ)])⟩
  have hB32 : let B := (Real.exp (-8) - Real.exp (-32)) / (1 - Real.exp (-8))
      0 < B ∧ B < 1 / 64 := by
    intro B
    have hpos : 0 < Real.exp (-8 : ℝ) - Real.exp (-32 : ℝ) := by
      linarith [Real.exp_lt_exp.mpr (by norm_num : (-32 : ℝ) < -8)]
    have he8 : Real.exp (-8 : ℝ) ≤ 1 / 256 :=
      calc Real.exp (-8 : ℝ) = Real.exp (-(8 : ℕ)) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ 8 := exp_neg_sq_le_half_pow 8
        _ = 1 / 256 := by norm_num
    exact ⟨div_pos hpos (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.exp_pos (-32 : ℝ)])⟩
  have h1a := openSpectral_linear_step1_half 4 1 (by norm_num) one_pos
  have h1b := openSpectral_linear_step1_half 4 4 (by norm_num) (by norm_num)
  have ht0 : t0 = ![0, 1 / 2] := by rfl
  have hc1 : C₁ = ![planarPoint 0 0, planarPoint 1 0] := by rfl
  have hga : γ_a = fun t ↦ planarPoint (1 * t) 0 := funext fun t ↦ by simp [γ_a]
  have hgb : γ_b = fun t ↦ planarPoint ((4 : ℝ) * t) 0 := by rfl
  have hdep_γ : openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_a ≠
      openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b := by
    intro heq
    have hpt := congrArg (fun f ↦ coordX (f 1)) heq
    have ha : coordX (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_a 1) < 2 := by
      rw [ht0, hc1, hga, h1a, coordX_planarPoint]
      have hq : (Real.exp (-4 * (1 : ℝ) ^ 2) - Real.exp (-4 * ((1 : ℝ) - 1 / 2) ^ 2)) /
          (1 - Real.exp (-4 / 4)) =
          -((Real.exp (-1) - Real.exp (-4)) / (1 - Real.exp (-1))) := by norm_num; ring
      rw [mul_div_assoc ((2 - 1) / 4), hq]
      linarith [hB4.1, hB4.2]
    have hb : 2 < coordX (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b 1) := by
      rw [ht0, hc1, hgb, h1b, coordX_planarPoint]
      have hq : (Real.exp (-4 * (1 : ℝ) ^ 2) - Real.exp (-4 * ((1 : ℝ) - 1 / 2) ^ 2)) /
          (1 - Real.exp (-4 / 4)) =
          -((Real.exp (-1) - Real.exp (-4)) / (1 - Real.exp (-1))) := by norm_num; ring
      rw [mul_div_assoc ((2 - 4) / 4), hq]
      linarith [hB4.1, hB4.2]
    linarith
  have hdep_C : openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁
        (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b) ≠
      openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₂
        (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₂ γ_b) := by
    intro heq
    have ht_inj : Function.Injective t0 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [t0] at hij ⊢
    have hsp1 := (openSpectralContinuationStep_spec one_ne_zero (by norm_num : (0 : ℝ) < 4) 1 3
      (by omega) ht_inj C₁ (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b)).2 1
    have hsp2 := (openSpectralContinuationStep_spec one_ne_zero (by norm_num : (0 : ℝ) < 4) 1 3
      (by omega) ht_inj C₂ (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₂ γ_b)).2 1
    have hpt := congrArg (fun f ↦ coordX (f (t0 1))) heq
    rw [hsp1, hsp2] at hpt; simp [C₁, C₂] at hpt
  have hdep_σ : openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁
        (openSpectralContinuationStep 1 4 1 3 (by omega) t0 C₁ γ_b) ≠
      openSpectralContinuationStep 1 32 1 3 (by omega) t0 C₁
        (openSpectralContinuationStep 1 32 1 3 (by omega) t0 C₁ γ_b) := by
    have step2_half : ∀ σ : ℝ, 0 < σ →
        let B := (Real.exp (-σ / 4) - Real.exp (-σ)) / (1 - Real.exp (-σ / 4))
        let E₁ := Real.exp (-Real.pi)
        B ∈ Set.Ioo 0 1 →
        coordX (openSpectralContinuationStep 1 σ 1 3 (by omega) t0 C₁
          (openSpectralContinuationStep 1 σ 1 3 (by omega) t0 C₁ γ_b) 1) =
          (7 - B) / 2 - (1 - E₁) * (3 - B) * (1 + B) / 8 := by
      intro σ hσ B E₁ hB
      have h1 := openSpectral_linear_step1_half σ 4 hσ (by norm_num)
      set γ₁ := openSpectralContinuationStep 1 σ 1 3 (by omega) t0 C₁ γ_b
      have hcgl3 := Polynomial.Chebyshev.cglNode_three_eq.1
      have hnodes3 : cglNodeInterval 1 3 = ![0, 1 / 2, 1] := by
        ext j; rw [cglNodeInterval_apply, hcgl3]; fin_cases j <;> norm_num
      have hγ₁_eq : ∀ t : ℝ, γ₁ t = planarPoint (4 * t - 1 / 2 +
          (1 / 2) * (Real.exp (-σ * t ^ 2) - Real.exp (-σ * (t - 1 / 2) ^ 2)) /
            (1 - Real.exp (-σ / 4))) 0 := fun t ↦ by
        rw [h1]
        simp only [planarPoint_ext_iff, coordX_planarPoint, coordY_planarPoint]
        exact ⟨by ring, trivial⟩
      have hγ₁_eval :
          coordX (γ₁ 0) = 0 ∧ coordX (γ₁ (1 / 2)) = 1 ∧ coordX (γ₁ 1) = (7 - B) / 2 := by
        set r := Real.exp (-σ / 4)
        have h1e : 1 - r ≠ 0 := by
          have : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        have hrr : Real.exp (-σ / 4) = r := by rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hγ₁_eq 0, coordX_planarPoint, show -σ * (0 : ℝ) ^ 2 = 0 by ring,
            show -σ * ((0 : ℝ) - 1 / 2) ^ 2 = -σ / 4 by ring, Real.exp_zero, hrr]
          field_simp [h1e]; ring
        · rw [hγ₁_eq (1 / 2), coordX_planarPoint, show -σ * (1 / 2 : ℝ) ^ 2 = -σ / 4 by ring,
            show -σ * ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 0 by ring, Real.exp_zero, hrr]
          field_simp [h1e]; ring
        · rw [hγ₁_eq 1, coordX_planarPoint, show -σ * (1 : ℝ) ^ 2 = -σ by ring,
            show -σ * ((1 : ℝ) - 1 / 2) ^ 2 = -σ / 4 by ring]
          dsimp [B]; rw [hrr]; field_simp [h1e]; ring
      have hxHat : openSpectralXCoeffs 1 (N := 3) (by omega) γ₁ =
          ![(11 - B) / 8, (7 - B) / 4, (3 - B) / 8] := by
        rw [openSpectralXCoeffs_def]; symm
        apply discreteChebyshevCoeff_eq_of_collocation (by omega)
        intro i; rw [chebyshevExpansion_eq_sum, Fin.sum_univ_three, hcgl3]
        fin_cases i
        · rw [show cglNodeInterval 1 3 ⟨0, by omega⟩ = 0 by rw [hnodes3]; rfl, hγ₁_eval.1]
          simp [Polynomial.Chebyshev.T_two]; ring
        · rw [show cglNodeInterval 1 3 ⟨1, by omega⟩ = 1 / 2 by rw [hnodes3]; rfl, hγ₁_eval.2.1]
          simp [Polynomial.Chebyshev.T_two]; ring
        · rw [show cglNodeInterval 1 3 ⟨2, by omega⟩ = 1 by rw [hnodes3]; rfl, hγ₁_eval.2.2]
          simp [Polynomial.Chebyshev.T_two]; ring
      have hyHat : openSpectralYCoeffs 1 (N := 3) (by omega) γ₁ = 0 := by
        rw [openSpectralYCoeffs_def]; symm
        apply discreteChebyshevCoeff_eq_of_collocation (by omega)
        intro i; rw [chebyshevExpansion_zero, hγ₁_eq]; simp
      have hdxHat : (2 / 1 : ℝ) •
          chebyshevDiffCoeffs (openSpectralXCoeffs 1 (N := 3) (by omega) γ₁) =
          ![(7 - B) / 2, 3 - B, 0] := by
        rw [hxHat]; ext k; fin_cases k
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
          rw [chebyshevDiffCoeffs_def]; split_ifs with h
          · rw [chebyshevDiffAux_lt _ (by decide), chebyshevDiffAux_ge _ (by decide)]; simp; ring
          · exact absurd rfl h
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
          rw [chebyshevDiffCoeffs_def]; split_ifs with h
          · exact absurd h (by decide)
          · rw [chebyshevDiffAux_lt _ (by decide), chebyshevDiffAux_ge _ (by decide)]; simp; ring
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
          rw [chebyshevDiffCoeffs_def]; split_ifs with h
          · exact absurd h (by decide)
          · rw [chebyshevDiffAux_ge _ (by decide)]; simp
      have hdyHat : (2 / 1 : ℝ) •
          chebyshevDiffCoeffs (openSpectralYCoeffs 1 (N := 3) (by omega) γ₁) = 0 := by
        rw [hyHat]; ext k; fin_cases k
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
          rw [chebyshevDiffCoeffs_def]; split_ifs with h
          · rw [chebyshevDiffAux_lt _ (by decide), chebyshevDiffAux_ge _ (by decide)]; simp
          · exact absurd rfl h
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
          rw [chebyshevDiffCoeffs_def]; split_ifs with h
          · exact absurd h (by decide)
          · rw [chebyshevDiffAux_lt _ (by decide), chebyshevDiffAux_ge _ (by decide)]; simp
        · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue]
          rw [chebyshevDiffCoeffs_def]; split_ifs with h
          · exact absurd h (by decide)
          · rw [chebyshevDiffAux_ge _ (by decide)]; simp
      have hder1 : ∀ j : Fin 3, openSpectralDerivSamples 1 (N := 3) (by omega) γ₁ j =
          (![(1 + B) / 2, (7 - B) / 2, (13 - 3 * B) / 2] j, 0) := fun j ↦ by
        rw [openSpectralDerivSamples_def, hdxHat, hdyHat, chebyshevExpansion_zero,
          chebyshevExpansion_eq_sum, Fin.sum_univ_three, hcgl3]
        fin_cases j <;> simp <;> ring
      have hd_pos : ∀ j : Fin 3,
          0 < (openSpectralDerivSamples 1 (N := 3) (by omega) γ₁ j).1 := fun j ↦ by
        rw [hder1 j]; fin_cases j <;> simp <;> linarith [hB.1, hB.2]
      have hsp1 : openSpectralSpeedSamples 1 (N := 3) (by omega) γ₁ =
          ![(1 + B) / 2, (7 - B) / 2, (13 - 3 * B) / 2] := by
        ext j; have hpos := hd_pos j
        rw [openSpectralSpeedSamples_def, hder1 j]
        rw [hder1 j] at hpos
        simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero]; exact Real.sqrt_sq (by linarith)
      have hang1 : openSpectralAngleSamples 1 (N := 3) (by omega) γ₁ = 0 := by
        rw [openSpectralAngleSamples_def]; apply unwrapAngles_eq_of_small_steps (by omega)
        · have h0 := hder1 ⟨0, by omega⟩
          have hp0 : 0 < (1 + B) / 2 := by linarith [hB.1, hB.2]
          rw [h0]; simp only [Pi.zero_apply]
          simpa using (atan2Real_smul_sin_cos hp0 (θ := 0)
            ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).symm
        · intro j
          have hj := hder1 j
          have hpj : 0 < ![(1 + B) / 2, (7 - B) / 2, (13 - 3 * B) / 2] j := by
            fin_cases j <;> simp <;> linarith [hB.1, hB.2]
          rw [hj]
          exact ⟨0, by
            simpa using (atan2Real_smul_sin_cos hpj (θ := 0)
              ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).symm⟩
        · intro m hm; simp [Real.pi_pos]
      have hsHat1 : (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 =
          ![(7 - B) / 2, 3 - B, 0] := by
        rw [openSpectralTangent_def]; dsimp only; symm
        apply discreteChebyshevCoeff_eq_of_collocation (by omega)
        intro i; rw [hsp1, chebyshevExpansion_eq_sum, Fin.sum_univ_three, hcgl3]
        fin_cases i <;> simp <;> ring
      have hθHat1 : (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 = 0 := by
        rw [openSpectralTangent_def]; dsimp only; symm
        apply discreteChebyshevCoeff_eq_of_collocation (by omega)
        intro i; rw [hang1]; simp
      have hfo : ∀ a (c : Fin 3 → ℝ) (t : ℝ),
          filteredOpenFunction 1 a c t =
            chebyshevExpansionInterval 1 (chebyshevGaussianFilter a c) t :=
        fun a c t ↦ filteredOpenFunction_def 1 a c t
      have hfc : ∀ p₀ a (c2 c1 : Fin 3 → ℝ) (t : ℝ),
          filteredOpenCurve p₀ 1 a c2 c1 t =
            reconstructCurve p₀ 0 (filteredOpenFunction 1 a c2) (filteredOpenFunction 1 a c1) t :=
        fun p₀ a c2 c1 t ↦ filteredOpenCurve_def p₀ 1 a c2 c1 t
      have hθFilt1 :
          filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 = 0 := by
        have hf0 : chebyshevGaussianFilter 1 (0 : Fin 3 → ℝ) = 0 := by
          ext k; simp [chebyshevGaussianFilter_apply]
        ext t
        rw [hfo, hθHat1, chebyshevExpansionInterval_def, hf0, chebyshevExpansion_zero]; rfl
      have hsFilt1 : ∀ t : ℝ,
          filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 t =
            (7 - B) / 2 + E₁ * (3 - B) * (2 * t - 1) := fun t ↦ by
        rw [hfo, hsHat1, chebyshevExpansionInterval_def,
          chebyshevExpansion_eq_sum, Fin.sum_univ_three, toUnitInterval_def]
        simp [chebyshevGaussianFilter_apply, E₁]
      have hraw : ∀ t : ℝ,
          filteredOpenCurve (C₁ 0) 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2
            (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 t =
          planarPoint (((7 - B) / 2) * t + E₁ * (3 - B) * (t ^ 2 - t)) 0 := fun t ↦ by
        have hcx : IntervalIntegrable (fun τ : ℝ ↦
            filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 τ *
              Real.cos
                (filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 τ))
            MeasureTheory.volume 0 t :=
          ((contDiff_filteredOpenFunction 1 1 _ 0).continuous.mul
            (Real.continuous_cos.comp
              (contDiff_filteredOpenFunction 1 1 _ 0).continuous)).intervalIntegrable _ _
        have hsy : IntervalIntegrable (fun τ : ℝ ↦
            filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 τ *
              Real.sin
                (filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 τ))
            MeasureTheory.volume 0 t :=
          ((contDiff_filteredOpenFunction 1 1 _ 0).continuous.mul
            (Real.continuous_sin.comp
              (contDiff_filteredOpenFunction 1 1 _ 0).continuous)).intervalIntegrable _ _
        rw [hfc, reconstructCurve_eq_planarPoint hcx hsy]
        have hx_int : (∫ τ in (0 : ℝ)..t,
            filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 τ *
              Real.cos
                (filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 τ)) =
            ((7 - B) / 2) * t + E₁ * (3 - B) * (t ^ 2 - t) := by
          have hfn : (fun τ : ℝ ↦
              filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 τ *
                Real.cos
                  (filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 τ)) =
              fun τ ↦ (7 - B) / 2 + E₁ * (3 - B) * (2 * τ - 1) := by
            ext τ; rw [hθFilt1]; simp [hsFilt1 τ]
          rw [hfn]
          have hder_P : ∀ τ : ℝ, HasDerivAt
              (fun z : ℝ ↦ ((7 - B) / 2) * z + E₁ * (3 - B) * (z ^ 2 - z))
              ((7 - B) / 2 + E₁ * (3 - B) * (2 * τ - 1)) τ := fun τ ↦ by
            have hd := ((hasDerivAt_id' τ).const_mul ((7 - B) / 2)).add
              ((((hasDerivAt_id' τ).pow 2).sub (hasDerivAt_id' τ)).const_mul (E₁ * (3 - B)))
            exact hd.congr_deriv (by ring)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
            (fun τ _ ↦ hder_P τ) (hcx.congr (fun τ _ ↦ congrFun hfn τ))
          simpa using hftc
        have hy_int : (∫ τ in (0 : ℝ)..t,
            filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2 τ *
              Real.sin
                (filteredOpenFunction 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).1 τ)) =
            0 := by simp [hθFilt1]
        rw [hx_int, hy_int]; simp [C₁]
      set γRaw := filteredOpenCurve (C₁ 0) 1 1 (openSpectralTangent 1 (N := 3) (by omega) γ₁).2
        (openSpectralTangent 1 (N := 3) (by omega) γ₁).1
      set L₁ : ℝ := (7 - B) / 4 - E₁ * (3 - B) / 4
      have hL1_pos : 0 < L₁ := by
        have he3 : Real.exp (-3 : ℝ) ≤ 1 / 8 :=
          calc Real.exp (-3 : ℝ) = Real.exp (-(3 : ℕ)) := by norm_num
            _ ≤ (1 / 2 : ℝ) ^ 3 := exp_neg_sq_le_half_pow 3
            _ = 1 / 8 := by norm_num
        have hE : 0 < E₁ ∧ E₁ < 1 / 4 := ⟨Real.exp_pos _,
          (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three] : -Real.pi < -3)).trans_le
            (by linarith)⟩
        dsimp [L₁]; nlinarith [hB.1, hB.2, hE.1, hE.2]
      rw [openSpectralContinuationStep_def, gaussianRepositionStep_def]
      dsimp only
      set pSamples : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ γRaw (t0 i)
      have hp0 : pSamples 0 = planarPoint 0 0 := by simp [pSamples, t0, hraw 0]
      have hp1 : pSamples 1 = planarPoint L₁ 0 := by
        rw [planarPoint_ext_iff]
        simp only [pSamples, t0, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hraw (1 / 2)]; simp only [coordX_planarPoint, coordY_planarPoint]
        exact ⟨by dsimp [L₁]; ring, trivial⟩
      have hpBar : pointCentroid pSamples = planarPoint (L₁ / 2) 0 := by
        rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid, Fin.sum_univ_two,
          Fin.sum_univ_two, hp0, hp1]; simp; ring
      have hcBar : pointCentroid C₁ = planarPoint (1 / 2) 0 := by
        rw [planarPoint_ext_iff, coordX_pointCentroid, coordY_pointCentroid, Fin.sum_univ_two,
          Fin.sum_univ_two]; simp [C₁]; ring
      have hψ : repositionOptAngle C₁ pSamples = 0 := by
        have hcos : repositionCrossCos C₁ pSamples = L₁ / 2 := by
          rw [repositionCrossCos_def, Fin.sum_univ_two, hp0, hp1, hpBar, hcBar]
          simp [inner_eq_coord, C₁]; ring
        have hsin : repositionCrossSin C₁ pSamples = 0 := by
          rw [repositionCrossSin_def, Fin.sum_univ_two, hp0, hp1, hpBar, hcBar]
          simp [C₁]
        rw [repositionOptAngle_def, hsin, hcos]
        simpa using atan2Real_smul_sin_cos (by positivity : 0 < L₁ / 2)
          ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      have hΔ : repositionOptShift C₁ pSamples = planarPoint ((1 - L₁) / 2) 0 := by
        rw [repositionOptShift_def, hpBar, hcBar, planarPoint_ext_iff]
        simp; ring
      have hrep : ∀ t : ℝ, repositionPoint (pointCentroid pSamples) (repositionOptShift C₁ pSamples)
          (repositionOptAngle C₁ pSamples) (γRaw t) =
          planarPoint (coordX (γRaw t) + (1 - L₁) / 2) 0 := fun t ↦ by
        rw [repositionPoint_def, hψ, rotateVec_zero_angle, hpBar, hΔ, planarPoint_ext_iff]
        have hy0 : coordY (γRaw t) = 0 := by rw [hraw t, coordY_planarPoint]
        simp [hy0]; ring
      have hdx : (fun i : Fin 2 ↦ coordX (C₁ i - repositionPoint (pointCentroid pSamples)
          (repositionOptShift C₁ pSamples) (repositionOptAngle C₁ pSamples) (γRaw (t0 i)))) =
          ![-(1 - L₁) / 2, (1 - L₁) / 2] := by
        ext i; fin_cases i
        · rw [hrep]; simp [t0, C₁, hraw 0]; ring
        · rw [hrep]
          change coordX (planarPoint 1 0 - planarPoint (coordX (γRaw (1 / 2)) + (1 - L₁) / 2) 0) =
            (1 - L₁) / 2
          rw [hraw (1 / 2), coordX_planarPoint]; simp [L₁]; ring
      let d := -(1 - L₁) / 2
      have hcx0 := openGaussian2_half_sol σ d hσ
      rw [show ![d, -d] = ![-(1 - L₁) / 2, (1 - L₁) / 2] from
        congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons (by dsimp [d]; ring) rfl)] at hcx0
      have hcx : (gaussianCollocationMatrix (fun j ↦ openGaussianBasis 1 σ (t0 j)) t0)⁻¹ *ᵥ
          ![-(1 - L₁) / 2, (1 - L₁) / 2] =
          ![d / (1 - Real.exp (-σ / 4)), -d / (1 - Real.exp (-σ / 4))] := by
        rw [ht0]; exact hcx0
      rw [coordX_perturbedPlanarCurve]
      have hrep1 := hrep 1
      change coordX (repositionPoint (pointCentroid pSamples) (repositionOptShift C₁ pSamples)
          (repositionOptAngle C₁ pSamples) (γRaw 1)) +
        ∑ j : Fin 2, (((gaussianCollocationMatrix (fun j ↦ openGaussianBasis 1 σ (t0 j))
          t0)⁻¹ *ᵥ (fun i ↦ coordX (C₁ i - repositionPoint (pointCentroid pSamples)
            (repositionOptShift C₁ pSamples) (repositionOptAngle C₁ pSamples)
            (γRaw (t0 i))))) j) * openGaussianBasis 1 σ (t0 j) 1 = _
      rw [hrep1, Fin.sum_univ_two, hdx, hcx]
      simp only [t0, Matrix.cons_val_zero, Matrix.cons_val_one, openGaussianBasis_def,
        coordX_planarPoint]
      rw [hraw 1, coordX_planarPoint, show -σ * ((1 - 0 : ℝ) / 1) ^ 2 = -σ by ring,
        show -σ * ((1 - 1 / 2 : ℝ) / 1) ^ 2 = -σ / 4 by ring]
      have h1e : 1 - Real.exp (-σ / 4) ≠ 0 := by
        have : Real.exp (-σ / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      dsimp [L₁, B, d]
      field_simp [h1e]; ring
    have h4 := step2_half 4 (by norm_num) ⟨by linarith [hB4.1], by linarith [hB4.2]⟩
    have h32_arg : (Real.exp (-32 / 4) - Real.exp (-32)) / (1 - Real.exp (-32 / 4)) ∈
        Set.Ioo 0 1 := by
      have hm : (-32 : ℝ) / 4 = -8 := by norm_num
      rw [hm]
      exact ⟨hB32.1, by linarith [hB32.2]⟩
    have h32 := step2_half 32 (by norm_num) h32_arg
    have he3 : Real.exp (-3 : ℝ) ≤ 1 / 8 :=
      calc Real.exp (-3 : ℝ) = Real.exp (-(3 : ℕ)) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ 3 := exp_neg_sq_le_half_pow 3
        _ = 1 / 8 := by norm_num
    have hE1 : 0 < Real.exp (-Real.pi) ∧ Real.exp (-Real.pi) < 1 / 8 := ⟨Real.exp_pos _,
      (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])).trans_le he3⟩
    intro heq
    have hpt := congrArg (fun f ↦ coordX (f 1)) heq
    have h4_eq : (-4 : ℝ) / 4 = -1 := by norm_num
    have h32_eq1 : (-32 : ℝ) / 4 = -8 := by norm_num
    rw [h4_eq] at h4; rw [h32_eq1] at h32
    rw [h4, h32] at hpt
    exact step2_separation_ineq hB4 hB32 hE1 hpt
  exact ⟨hdep_γ, hdep_σ, hdep_C⟩

end DependenceWitness

/-! ### Section 4: Concrete Multi-Step & Closed-Loop Algorithm Benchmarks (§3.1–§3.8) -/

section ConcreteBenchmarks

private lemma ellipse_t0_distinct_mod :
    let t0 : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, (t0 i - t0 j) / 1 ≠ (m : ℝ) := by
  intro t0 i j hij m hm
  rw [div_one] at hm
  fin_cases i <;> fin_cases j <;> simp [t0] at hij hm
  all_goals
    have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < (1 : ℤ) := by exact_mod_cast h2
    have hm0 : m = 0 := by omega
    subst hm0
    norm_num at hm

/-- Multi-step concrete closed-curve benchmark on the non-circular 4-point ellipse `ellipseCurve`
with `L = 1`, `N = 8`, `σ = 4`, decreasing positive schedule `aSched m = 4 / (m + 1)`, `k = 2`
continuation iterations via `closedContinuationIterate`, and exact discrete Step 5 → Step 6
trapezoidal closure at `N = 8`, proved unconditionally with zero callback binders. -/
theorem ellipse_closed_pipeline_benchmark :
    let t0 : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ellipseCurve (t0 i)
    let aSched : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 1)
    let st₀ : ContinuationState :=
      { theta := ellipseAngle
        speed := fun t ↦ ‖tangentVec ellipseCurve t‖
        curve := ellipseCurve }
    let st₂ := closedContinuationIterate 1 4 aSched 8 t0 C 2 st₀
    let disc := concreteDiscreteClosedStep 1 1 4
      (fun j : Fin 8 ↦ ellipseAngle (fourierNode 1 8 j))
      (fun j : Fin 8 ↦ ‖tangentVec ellipseCurve (fourierNode 1 8 j)‖)
    (∀ m : ℕ, 0 < aSched m) ∧
      aSched 0 = 4 ∧ aSched 1 = 2 ∧
      ‖tangentVec ellipseCurve 0‖ ≠ ‖tangentVec ellipseCurve (1 / 4)‖ ∧
      C 0 ≠ C 1 ∧
      ContDiff ℝ ∞ st₂.curve ∧
      Function.Periodic st₂.curve 1 ∧
      st₂.curve 0 = st₂.curve 1 ∧
      st₂.speed = curveSpeed st₂.curve ∧
      Function.Periodic st₂.speed 1 ∧
      st₂.theta = curveClosedAngleLift st₂.curve 1 ∧
      (∀ i : Fin 4, st₂.curve (t0 i) = C i) ∧
      IsDiscreteClosedSpeed disc.1 disc.2 := by
  intro t0 C aSched st₀ st₂ disc
  have ha_pos : ∀ m : ℕ, 0 < aSched m := fun m ↦ by dsimp [aSched]; positivity
  have ha0 : aSched 0 = 4 := by dsimp [aSched]; norm_num
  have ha1 : aSched 1 = 2 := by dsimp [aSched]; norm_num
  have hspeed_ne : ‖tangentVec ellipseCurve 0‖ ≠ ‖tangentVec ellipseCurve (1 / 4)‖ := by
    rw [norm_tangentVec_ellipseCurve_0, norm_tangentVec_ellipseCurve_quarter]
    intro h; linarith [Real.pi_pos]
  have hC0 : C 0 = planarPoint 2 0 := by simp [C, t0, ellipseCurve_def]
  have hC1 : C 1 = planarPoint 0 1 := by
    rw [show C 1 = ellipseCurve (1 / 4) from rfl, ellipseCurve_def,
      show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero]
  have hC_ne : C 0 ≠ C 1 := by rw [hC0, hC1, ne_eq, planarPoint_inj]; norm_num
  have hspec := closedContinuationIterate_spec (L := 1) (σ := 4) zero_lt_one (by norm_num)
    aSched 8 ellipse_t0_distinct_mod C st₀ (k := 2) (by omega)
  have hdisc := (concreteDiscreteClosedStep_spec 1 1 4 (by omega : 0 < 8)
    (fun j : Fin 8 ↦ ellipseAngle (fourierNode 1 8 j))
    (fun j : Fin 8 ↦ ‖tangentVec ellipseCurve (fourierNode 1 8 j)‖)).2.1
  exact ⟨ha_pos, ha0, ha1, hspeed_ne, hC_ne, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
    hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2, hdisc⟩

/-- End-to-end spline-initialized closed-curve benchmark on the 4-point ellipse vertices
`(2, 0), (0, 1), (-2, 0), (0, -1)` (`n = 3, L = 4, N = 8, σ = 4, aSched m = 4 / (m + 1)`):
proves `C^2` periodic knot interpolation at `k = 0` (`initialClosedSplineState`) and `C^∞`
periodic knot interpolation at `k = 2`. -/
theorem ellipse_spline_closed_pipeline_benchmark :
    let t0 : Fin 4 → ℝ := fun i ↦ (i.val : ℝ)
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ ellipseCurve ((![0, 1 / 4, 1 / 2, 3 / 4] : Fin 4 → ℝ) i)
    let aSched : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 1)
    let st₀ := initialClosedSplineState 3 C
    let st₂ := closedContinuationIterate 4 4 aSched 8 t0 C 2 st₀
    ContDiff ℝ 2 st₀.curve ∧
      Function.Periodic st₀.curve 4 ∧
      (∀ i : Fin 4, st₀.curve (i.val : ℝ) = C i) ∧
      ContDiff ℝ ∞ st₂.curve ∧
      Function.Periodic st₂.curve 4 ∧
      st₂.curve 0 = st₂.curve 4 ∧
      (∀ i : Fin 4, st₂.curve (i.val : ℝ) = C i) ∧
      st₂.curve 0 ≠ st₂.curve 1 := by
  intro t0 C aSched st₀ st₂
  have h0 := closedSplinePipeline_knots_spec 3 (by norm_num : (0 : ℝ) < 4) aSched 8 C 0
  have h2 := closedSplinePipeline_knots_spec 3 (by norm_num : (0 : ℝ) < 4) aSched 8 C 2
  dsimp only at h0 h2
  have h4 : ((3 + 1 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4] at h0 h2
  rw [closedContinuationIterate_zero] at h0
  have hC0 : C 0 = planarPoint 2 0 := by simp [C, ellipseCurve_def]
  have hC1 : C 1 = planarPoint 0 1 := by
    rw [show C 1 = ellipseCurve (1 / 4) from rfl, ellipseCurve_def,
      show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero]
  have hne : st₂.curve 0 ≠ st₂.curve 1 := by
    have ha := h2.2.2.2.1 0
    have hb := h2.2.2.2.1 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at ha hb
    change st₂.curve 0 = C 0 at ha
    change st₂.curve 1 = C 1 at hb
    rw [ha, hb, hC0, hC1, ne_eq, planarPoint_inj]
    norm_num
  exact ⟨h0.1, h0.2.1, h0.2.2.2.1, h2.2.2.2.2 (by omega), h2.2.1, h2.2.2.1, h2.2.2.2.1, hne⟩

/-- End-to-end spline-initialized open-curve benchmark on the 3-point data
`(0, 0), (1, 1), (2, 0)` with boundary slopes `(0, 3)` and `(0, -3)` (`n = 2, L = 2, N = 8,
σ = 4, aSched m = 4 / (m + 1)`): proves `C^2` clamped cubic Bézier interpolation at `k = 0` and
globally `C^∞` knot interpolation at `k = 2`. -/
theorem open_spline_pipeline_benchmark :
    let C : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![planarPoint 0 0, planarPoint 1 1, planarPoint 2 0]
    let cLeft : EuclideanSpace ℝ (Fin 2) := planarPoint 0 3
    let cRight : EuclideanSpace ℝ (Fin 2) := planarPoint 0 (-3)
    let aSched : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 1)
    let t0 : Fin 3 → ℝ := fun i ↦ (i.val : ℝ)
    let st₀ := initialOpenSplineState 2 (by omega) C cLeft cRight
    let st₂ := openContinuationIterate 2 4 aSched 8 (by omega) t0 C 2 st₀
    ContDiffOn ℝ 2 st₀.curve (Set.Icc 0 2) ∧
      (∀ i : Fin 3, st₀.curve (i.val : ℝ) = C i) ∧
      ContDiff ℝ ∞ st₂.curve ∧
      (∀ i : Fin 3, st₂.curve (i.val : ℝ) = C i) ∧
      st₂.curve 1 ≠ st₂.curve 0 := by
  intro C cLeft cRight aSched t0 st₀ st₂
  have h0 := openSplinePipeline_knots_spec (n := 2) (by omega) (by norm_num : (0 : ℝ) < 4)
    aSched 8 (by omega) C cLeft cRight 0
  have h2 := openSplinePipeline_knots_spec (n := 2) (by omega) (by norm_num : (0 : ℝ) < 4)
    aSched 8 (by omega) C cLeft cRight 2
  dsimp only at h0 h2
  have h2n : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2n] at h0 h2
  rw [openContinuationIterate_zero] at h0
  have hne : st₂.curve 1 ≠ st₂.curve 0 := by
    have ha := h2.2.1 1
    have hb := h2.2.1 0
    simp only [Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero] at ha hb
    change st₂.curve 1 = C 1 at ha
    change st₂.curve 0 = C 0 at hb
    rw [ha, hb]
    simp [C, planarPoint_inj]
  exact ⟨h0.1, h0.2.1, h2.2.2 (by omega), h2.2.1, hne⟩

/-- End-to-end open-curve spectral-feedback algorithm benchmark running `runOpenAlgorithmBounded`
(Steps 1–4 via `openSpectralContinuationStep`, `openCurveSatisfiesTermination`, and
`truncateOpenCurveCoeffs`) on the 3-point curved open cubic Bézier spline (`L = 2, N = 8,
nCoefs = 4, eps = 1e-4, nIters = 2`). -/
theorem open_spectral_algorithm_benchmark :
    let C : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![planarPoint 0 0, planarPoint 1 1, planarPoint 2 0]
    let γ₀ := openCubicBezierSpline 2 (by omega) C (planarPoint 0 3) (planarPoint 0 (-3))
    let t0 : Fin 3 → ℝ := fun i ↦ (i.val : ℝ)
    let aSched : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 1)
    let res := runOpenAlgorithmBounded 2 4 aSched (1 / 10000) 4 8 (by omega) t0 C 2 γ₀
    res.1 ≤ 2 ∧
      res.2.1 = openSpectralContinuationIterate 2 4 aSched 8 (by omega) t0 C res.1 γ₀ ∧
      res.2.2 = truncateOpenCurveCoeffs 4 2 (N := 8) (by omega) res.2.1 ∧
      (@openCurveSatisfiesTermination (1 / 10000) 4 2 8 (by omega) res.2.1 ∨ res.1 = 2) ∧
      ContDiff ℝ 2 res.2.1 ∧
      (∀ i : Fin 3, res.2.1 (i.val : ℝ) = C i) ∧
      res.2.1 1 ≠ res.2.1 0 := by
  intro C γ₀ t0 aSched res
  have ht_inj : Function.Injective t0 := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hspec := runOpenAlgorithmBounded_spec (L := 2) (σ := 4) (by norm_num) (by norm_num)
    aSched (1 / 10000) 4 8 (by omega) ht_inj C 2 γ₀
  have hcd : ContDiff ℝ 2 res.2.1 := by
    rcases Nat.eq_zero_or_pos res.1 with h0 | h1
    · rw [hspec.2.1, h0, openSpectralContinuationIterate_zero]
      exact openCubicBezierSpline_contDiff 2 (by omega) C _ _
    · exact (hspec.2.2.2.2 h1).1.of_le (by norm_num)
  have hknot : ∀ i : Fin 3, res.2.1 (i.val : ℝ) = C i := by
    rcases Nat.eq_zero_or_pos res.1 with h0 | h1
    · intro i; rw [hspec.2.1, h0, openSpectralContinuationIterate_zero]
      exact openCubicBezierSpline_knot 2 (by omega) C _ _ i
    · exact (hspec.2.2.2.2 h1).2
  have hne : res.2.1 1 ≠ res.2.1 0 := by
    have ha := hknot 1; have hb := hknot 0
    simp only [Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero] at ha hb
    rw [ha, hb]; simp [C, planarPoint_inj]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hcd, hknot, hne⟩

/-- End-to-end closed-curve spectral-feedback algorithm benchmark running
`runClosedAlgorithmBounded` (Steps 1–4 via `closedSpectralContinuationStep`,
`closedSpectralJump`, `closedCurveSatisfiesTermination`, and `truncateClosedCurveCoeffs`) on the
non-circular 4-point ellipse `ellipseCurve` (`L = 1, N = 8, nCoefs = 4, eps = 1e-4, nIters = 2`):
certifies automatic winding detection `closedSpectralJump 1 8 _ ellipseCurve = 2π`,
`1`-periodicity, `C^∞` regularity, exact interpolation, and distinct vertices. -/
theorem ellipse_closed_spectral_algorithm_benchmark :
    let t0 : Fin 4 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4]
    let C : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ellipseCurve (t0 i)
    let aSched : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 1)
    let res := runClosedAlgorithmBounded 1 4 aSched (1 / 10000) 4 8 (by omega) t0 C 2 ellipseCurve
    closedSpectralJump 1 8 (by omega) ellipseCurve = 2 * Real.pi ∧
      res.1 ≤ 2 ∧
      res.2.1 = closedSpectralContinuationIterate 1 4 aSched 8 (by omega) t0 C res.1 ellipseCurve ∧
      res.2.2 = truncateClosedCurveCoeffs 4 1 8 res.2.1 ∧
      (@closedCurveSatisfiesTermination (1 / 10000) 4 1 8 (by omega) res.2.1 ∨ res.1 = 2) ∧
      ContDiff ℝ ∞ res.2.1 ∧
      Function.Periodic res.2.1 1 ∧
      res.2.1 0 = res.2.1 1 ∧
      (∀ i : Fin 4, res.2.1 (t0 i) = C i) ∧
      res.2.1 0 ≠ res.2.1 (1 / 4) := by
  intro t0 C aSched res
  have hw := (closedSpectral_ellipseCurve_witness (N := 8) (by omega)).2
  have hspec := runClosedAlgorithmBounded_spec (L := 1) (σ := 4) zero_lt_one (by norm_num)
    aSched (1 / 10000) 4 8 (by omega) ellipse_t0_distinct_mod C 2 ellipseCurve
  have hcd : ContDiff ℝ ∞ res.2.1 := by
    rcases Nat.eq_zero_or_pos res.1 with h0 | h1
    · rw [hspec.2.1, h0, closedSpectralContinuationIterate_zero]; exact contDiff_ellipseCurve
    · exact (hspec.2.2.2.2 h1).1
  have hper : Function.Periodic res.2.1 1 := by
    rcases Nat.eq_zero_or_pos res.1 with h0 | h1
    · rw [hspec.2.1, h0, closedSpectralContinuationIterate_zero]; exact periodic_ellipseCurve
    · exact (hspec.2.2.2.2 h1).2.1
  have h01 : res.2.1 0 = res.2.1 1 := by
    have hp := hper 0; rw [zero_add] at hp; exact hp.symm
  have hknot : ∀ i : Fin 4, res.2.1 (t0 i) = C i := by
    rcases Nat.eq_zero_or_pos res.1 with h0 | h1
    · intro i; rw [hspec.2.1, h0, closedSpectralContinuationIterate_zero]
    · exact (hspec.2.2.2.2 h1).2.2.2
  have hne : res.2.1 0 ≠ res.2.1 (1 / 4) := by
    have ha := hknot 0; have hb := hknot 1
    simp only [t0, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    rw [ha, hb, show C 0 = ellipseCurve 0 from rfl, show C 1 = ellipseCurve (1 / 4) from rfl,
      ellipseCurve_def, ellipseCurve_def, show 2 * Real.pi * (0 : ℝ) = 0 by ring,
      show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, ne_eq, planarPoint_inj]
    norm_num
  exact ⟨hw, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hcd, hper, h01, hknot, hne⟩

end ConcreteBenchmarks

end Papers.arxiv_2301_04241
