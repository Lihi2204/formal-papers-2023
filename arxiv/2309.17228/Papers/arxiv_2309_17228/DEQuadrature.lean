module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoya Miyashita, Shuhei Kudo, Yusaku
   Yamamoto, "Roundoff error analysis of the double exponential formula-based method for the
   matrix sign function", arXiv:2309.17228, https://arxiv.org/abs/2309.17228. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.GammaFactor
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Double-Exponential Quadrature and Roundoff Error Decomposition for the Matrix Sign Function

This module formalizes Section 2 (Eq. (4)) and Section 3.1 (Eqs. (5)–(8)) of Miyashita, Kudo, and
Yamamoto on the double-exponential (DE) formula-based method for the matrix sign function, proved
under standard Lean axioms.

## Main definitions and results

- **Double-exponential transform**: `Papers.arxiv_2309_17228.deTransform`
  ($\phi(x) = \exp(\frac{\pi}{2}\sinh x)$) and `Papers.arxiv_2309_17228.deTransformDeriv`
  ($\phi'(x) = \frac{\pi}{2}\exp(\frac{\pi}{2}\sinh x)\cosh x$), together with positivity,
  differentiability, strict monotonicity, asymptotic limits as $x \to -\infty$ and $x \to +\infty$,
  and surjectivity onto $(0, \infty)$.
- **Bochner change of variables on $(0, \infty)$** (Eq. (4a)):
  `Papers.arxiv_2309_17228.integral_deTransformDeriv_smul_comp_eq_integral_Ioi`, equating
  $\int_{-\infty}^{\infty} \phi'(x) f(\phi(x))\,dx$ with $\int_0^{\infty} f(t)\,dt$ for any
  Banach-space-valued function $f$.
- **Real matrix resolvent integrand and DE quadrature sum** (Eq. (4b)):
  `Papers.arxiv_2309_17228.realResolventIntegrand` ($Y(t) = (t^2 I + A^2)^{-1} A$) and
  `Papers.arxiv_2309_17228.deQuadratureSum`
  ($\frac{2}{\pi} h \sum_{k=N^-}^{N^+} \phi'(kh) Y(\phi(kh))$).
- **Roundoff error decomposition** (Section 3.1, Eqs. (5)–(8), and Eq. (22) first step):
  `Papers.arxiv_2309_17228.trueRoundoffError` ($E_{\mathrm{true}}$),
  `Papers.arxiv_2309_17228.simplifiedRoundoffError` ($E$),
  `Papers.arxiv_2309_17228.termwiseErrorMatrix` ($E_1$), and
  `Papers.arxiv_2309_17228.summationErrorMatrix` ($E_2$), together with the exact-scalar
  reduction `trueRoundoffError_eq_simplifiedRoundoffError_of_exact_scalar`, the algebraic
  splitting `simplifiedRoundoffError_eq_add`, and the Frobenius norm bounds
  `frobenius_weighted_termwise_error_le` and `frobenius_termwiseErrorMatrix_le`.
-/

public section

namespace Papers.arxiv_2309_17228

open scoped Matrix.Norms.Frobenius

/-! ### Double-exponential variable transformation -/

section DETransform

/-- The double-exponential change-of-variables map `ϕ(x) = exp((π / 2) * sinh x)` mapping `ℝ`
bijectively onto `(0, ∞)`. -/
noncomputable def deTransform (x : ℝ) : ℝ :=
  Real.exp (Real.pi / 2 * Real.sinh x)

/-- The derivative `ϕ'(x) = (π / 2) * exp((π / 2) * sinh x) * cosh x` of `deTransform`. -/
noncomputable def deTransformDeriv (x : ℝ) : ℝ :=
  Real.pi / 2 * Real.exp (Real.pi / 2 * Real.sinh x) * Real.cosh x

/-- Definitional expansion of `deTransform`. -/
theorem deTransform_def (x : ℝ) :
    deTransform x = Real.exp (Real.pi / 2 * Real.sinh x) := by
  rfl

/-- Definitional expansion of `deTransformDeriv`. -/
theorem deTransformDeriv_def (x : ℝ) :
    deTransformDeriv x = Real.pi / 2 * Real.exp (Real.pi / 2 * Real.sinh x) * Real.cosh x := by
  rfl

/-- `deTransform x` is strictly positive for every `x : ℝ`. -/
theorem deTransform_pos (x : ℝ) : 0 < deTransform x :=
  Real.exp_pos _

/-- `deTransformDeriv x` is strictly positive for every `x : ℝ`. -/
theorem deTransformDeriv_pos (x : ℝ) : 0 < deTransformDeriv x := by
  rw [deTransformDeriv_def]
  have hpi : 0 < Real.pi / 2 := by positivity
  exact mul_pos (mul_pos hpi (Real.exp_pos _)) (Real.cosh_pos x)

/-- `deTransform` has derivative `deTransformDeriv x` at every `x : ℝ`. -/
theorem hasDerivAt_deTransform (x : ℝ) :
    HasDerivAt deTransform (deTransformDeriv x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * Real.sinh t)
      (Real.pi / 2 * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul (Real.pi / 2)
  have h2 : HasDerivAt deTransform
      (Real.exp (Real.pi / 2 * Real.sinh x) * (Real.pi / 2 * Real.cosh x)) x :=
    h1.exp
  convert h2 using 1
  rw [deTransformDeriv_def]
  ring

/-- `deTransform` is strictly monotone on `ℝ`. -/
theorem strictMono_deTransform : StrictMono deTransform := by
  have hpi : 0 < Real.pi / 2 := by positivity
  exact Real.exp_strictMono.comp (Real.sinhOrderIso.strictMono.const_mul hpi)

/-- As `x → -∞`, `deTransform x` tends to `0` from the right (`𝓝[>] 0`). -/
theorem tendsto_deTransform_atBot :
    Filter.Tendsto deTransform Filter.atBot (nhdsWithin 0 (Set.Ioi 0)) := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have harg : Filter.Tendsto (fun x : ℝ ↦ Real.pi / 2 * Real.sinh x) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot hpi Real.sinhOrderIso.tendsto_atBot
  have hexp : Filter.Tendsto deTransform Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp harg
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hexp
    (Filter.Eventually.of_forall deTransform_pos)

/-- As `x → +∞`, `deTransform x` tends to `+∞`. -/
theorem tendsto_deTransform_atTop :
    Filter.Tendsto deTransform Filter.atTop Filter.atTop := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have harg : Filter.Tendsto (fun x : ℝ ↦ Real.pi / 2 * Real.sinh x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hpi Real.sinhOrderIso.tendsto_atTop
  exact Real.tendsto_exp_atTop.comp harg

/-- The range of `deTransform` is the open positive half-line `(0, ∞)`. -/
theorem range_deTransform_eq_Ioi : Set.range deTransform = Set.Ioi 0 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact deTransform_pos x
  · intro t ht
    refine ⟨Real.arsinh (2 / Real.pi * Real.log t), ?_⟩
    rw [deTransform_def, Real.sinh_arsinh]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hmul : Real.pi / 2 * (2 / Real.pi * Real.log t) = Real.log t := by
      field_simp [hpi]
    rw [hmul, Real.exp_log ht]

end DETransform

/-! ### Double-exponential change of variables for Bochner integrals -/

section DEIntegral

/-- Integrability of `x ↦ deTransformDeriv x • f (deTransform x)` on `ℝ` is equivalent to
integrability of `f` on `(0, ∞)`. -/
theorem integrable_deTransformDeriv_smul_comp_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    MeasureTheory.Integrable (fun x : ℝ ↦ deTransformDeriv x • f (deTransform x)) ↔
      MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
  rw [← MeasureTheory.integrableOn_univ, ← range_deTransform_eq_Ioi, ← Set.image_univ]
  symm
  have h := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_deTransform x).hasDerivWithinAt)
    strictMono_deTransform.injective.injOn
    f
  simpa only [abs_of_pos (deTransformDeriv_pos _)] using h

/-- Exact double-exponential change-of-variables formula for Bochner integrals on `(0, ∞)`:
`∫ x : ℝ, deTransformDeriv x • f (deTransform x) = ∫ t in Set.Ioi 0, f t`. -/
theorem integral_deTransformDeriv_smul_comp_eq_integral_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MeasureTheory.IntegrableOn f (Set.Ioi 0)) :
    (∫ x : ℝ, deTransformDeriv x • f (deTransform x)) = ∫ t in Set.Ioi (0 : ℝ), f t := by
  let _ := hf
  symm
  rw [← range_deTransform_eq_Ioi, ← Set.image_univ]
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ
    (fun x _ ↦ (hasDerivAt_deTransform x).hasDerivWithinAt)
    strictMono_deTransform.injective.injOn
    f
  simpa only [MeasureTheory.Measure.restrict_univ, abs_of_pos (deTransformDeriv_pos _)] using h

end DEIntegral

/-! ### Real matrix resolvent integrand and discrete DE quadrature sum -/

section ResolventAndQuadrature

/-- The real matrix resolvent integrand `Y(t) = (t ^ 2 • I + A ^ 2)⁻¹ * A`. -/
noncomputable def realResolventIntegrand {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  (t ^ 2 • (1 : Matrix n n ℝ) + A ^ 2)⁻¹ * A

/-- Definitional expansion of `realResolventIntegrand`. -/
theorem realResolventIntegrand_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    realResolventIntegrand A t = (t ^ 2 • (1 : Matrix n n ℝ) + A ^ 2)⁻¹ * A := by
  rfl

/-- `realResolventIntegrand A` is an even function of the real parameter `t`. -/
theorem realResolventIntegrand_neg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    realResolventIntegrand A (-t) = realResolventIntegrand A t := by
  simp [realResolventIntegrand_def]

/-- For the zero matrix `A = 0`, `realResolventIntegrand 0 t` vanishes identically. -/
@[simp] theorem realResolventIntegrand_zero_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) :
    realResolventIntegrand (0 : Matrix n n ℝ) t = 0 := by
  simp [realResolventIntegrand_def]

/-- Truncated double-exponential quadrature approximation
`(2 / π * h) • ∑ k ∈ Icc N_minus N_plus, deTransformDeriv (k * h) • Y (deTransform (k * h))`
to `(2 / π) • ∫ t in Ioi 0, Y t`. -/
noncomputable def deQuadratureSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ) : Matrix n n ℝ :=
  (2 / Real.pi * h) • ∑ k ∈ Finset.Icc N_minus N_plus,
    deTransformDeriv ((k : ℝ) * h) • realResolventIntegrand A (deTransform ((k : ℝ) * h))

/-- Definitional expansion of `deQuadratureSum`. -/
theorem deQuadratureSum_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ) :
    deQuadratureSum A h N_minus N_plus =
      (2 / Real.pi * h) • ∑ k ∈ Finset.Icc N_minus N_plus,
        deTransformDeriv ((k : ℝ) * h) • realResolventIntegrand A (deTransform ((k : ℝ) * h)) := by
  rfl

/-- At step size `h = 0`, `deQuadratureSum` vanishes. -/
@[simp] theorem deQuadratureSum_zero_step {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (N_minus N_plus : ℤ) :
    deQuadratureSum A 0 N_minus N_plus = 0 := by
  simp [deQuadratureSum_def]

end ResolventAndQuadrature

/-! ### Roundoff error definitions and algebraic decomposition -/

section RoundoffError

/-- The true floating-point roundoff error `E_true` of the DE-based matrix sign computation,
parameterized by floating-point evaluators `flY`, `flPhi`, `flPhiDeriv`, `flTerm`, `flSumMat`,
and `flOuterScale`. -/
noncomputable def trueRoundoffError {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ)
    (flPhi flPhiDeriv : ℝ → ℝ)
    (flTerm : Matrix n n ℝ → ℝ → Matrix n n ℝ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ)
    (flOuterScale : ℝ → Matrix n n ℝ → Matrix n n ℝ) : Matrix n n ℝ :=
  flOuterScale (2 / Real.pi * h)
      (flSumMat fun k ↦
        flTerm (flY (flPhi ((k : ℝ) * h))) (flPhiDeriv ((k : ℝ) * h))) -
    deQuadratureSum A h N_minus N_plus

/-- Definitional expansion of `trueRoundoffError`. -/
theorem trueRoundoffError_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ)
    (flPhi flPhiDeriv : ℝ → ℝ)
    (flTerm : Matrix n n ℝ → ℝ → Matrix n n ℝ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ)
    (flOuterScale : ℝ → Matrix n n ℝ → Matrix n n ℝ) :
    trueRoundoffError A h N_minus N_plus flY flPhi flPhiDeriv flTerm flSumMat flOuterScale =
      flOuterScale (2 / Real.pi * h)
          (flSumMat fun k ↦
            flTerm (flY (flPhi ((k : ℝ) * h))) (flPhiDeriv ((k : ℝ) * h))) -
        deQuadratureSum A h N_minus N_plus := by
  rfl

/-- The simplified total roundoff error `E` obtained when scalar functions `ϕ`, `ϕ'` and scalar
multiplications are exact. -/
noncomputable def simplifiedRoundoffError {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ) : Matrix n n ℝ :=
  (2 / Real.pi * h) •
      (flSumMat fun k ↦
        deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))) -
    deQuadratureSum A h N_minus N_plus

/-- Definitional expansion of `simplifiedRoundoffError`. -/
theorem simplifiedRoundoffError_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ) :
    simplifiedRoundoffError A h N_minus N_plus flY flSumMat =
      (2 / Real.pi * h) •
          (flSumMat fun k ↦
            deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))) -
        deQuadratureSum A h N_minus N_plus := by
  rfl

/-- When `flPhi`, `flPhiDeriv`, `flTerm`, and `flOuterScale` are exact, `trueRoundoffError`
reduces identically to `simplifiedRoundoffError`. -/
theorem trueRoundoffError_eq_simplifiedRoundoffError_of_exact_scalar
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ)
    (flPhi flPhiDeriv : ℝ → ℝ)
    (flTerm : Matrix n n ℝ → ℝ → Matrix n n ℝ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ)
    (flOuterScale : ℝ → Matrix n n ℝ → Matrix n n ℝ)
    (hPhi : ∀ x, flPhi x = deTransform x)
    (hPhiDeriv : ∀ x, flPhiDeriv x = deTransformDeriv x)
    (hTerm : ∀ Y d, flTerm Y d = d • Y)
    (hOuter : ∀ c M, flOuterScale c M = c • M) :
    trueRoundoffError A h N_minus N_plus flY flPhi flPhiDeriv flTerm flSumMat flOuterScale =
      simplifiedRoundoffError A h N_minus N_plus flY flSumMat := by
  rw [trueRoundoffError_def, simplifiedRoundoffError_def]
  simp only [hOuter, hTerm, hPhi, hPhiDeriv]

/-- Algebraic decomposition of `simplifiedRoundoffError` into the matrix summation rounding
error term plus the quadrature-weighted termwise resolvent error term. -/
theorem simplifiedRoundoffError_eq_add
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ) :
    simplifiedRoundoffError A h N_minus N_plus flY flSumMat =
      (2 / Real.pi * h) •
        (flSumMat (fun k ↦
            deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))) -
          ∑ k ∈ Finset.Icc N_minus N_plus,
            deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))) +
      (2 / Real.pi * h) •
        ∑ k ∈ Finset.Icc N_minus N_plus,
          deTransformDeriv ((k : ℝ) * h) •
            (flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h))) := by
  rw [simplifiedRoundoffError_def, deQuadratureSum_def, ← smul_sub, ← smul_add]
  congr 1
  have hsum :
      (∑ k ∈ Finset.Icc N_minus N_plus,
          deTransformDeriv ((k : ℝ) * h) •
            (flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h)))) =
        (∑ k ∈ Finset.Icc N_minus N_plus,
            deTransformDeriv ((k : ℝ) * h) • flY (deTransform ((k : ℝ) * h))) -
          ∑ k ∈ Finset.Icc N_minus N_plus,
            deTransformDeriv ((k : ℝ) * h) •
              realResolventIntegrand A (deTransform ((k : ℝ) * h)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hsum, sub_add_sub_cancel]

/-- The majorizing termwise error matrix `E_1`, formed by summing the entrywise absolute
resolvent errors `|flY(ϕ(kh)) - Y(ϕ(kh))|` weighted by `(2 / π) * h * ϕ'(kh)`. -/
noncomputable def termwiseErrorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ) : Matrix n n ℝ :=
  (2 / Real.pi * h) • ∑ k ∈ Finset.Icc N_minus N_plus,
    deTransformDeriv ((k : ℝ) * h) •
      Matrix.entryAbs
        (flY (deTransform ((k : ℝ) * h)) -
          realResolventIntegrand A (deTransform ((k : ℝ) * h)))

/-- Definitional expansion of `termwiseErrorMatrix`. -/
theorem termwiseErrorMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ) :
    termwiseErrorMatrix A h N_minus N_plus flY =
      (2 / Real.pi * h) • ∑ k ∈ Finset.Icc N_minus N_plus,
        deTransformDeriv ((k : ℝ) * h) •
          Matrix.entryAbs
            (flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h))) := by
  rfl

/-- The summation roundoff error matrix `E_2` evaluated on the exact quadrature summands
`ϕ'(kh) • Y(ϕ(kh))`. -/
noncomputable def summationErrorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ) : Matrix n n ℝ :=
  (2 / Real.pi * h) •
    (flSumMat (fun k ↦
        deTransformDeriv ((k : ℝ) * h) •
          realResolventIntegrand A (deTransform ((k : ℝ) * h))) -
      ∑ k ∈ Finset.Icc N_minus N_plus,
        deTransformDeriv ((k : ℝ) * h) •
          realResolventIntegrand A (deTransform ((k : ℝ) * h)))

/-- Definitional expansion of `summationErrorMatrix`. -/
theorem summationErrorMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ℝ) (N_minus N_plus : ℤ)
    (flSumMat : (ℤ → Matrix n n ℝ) → Matrix n n ℝ) :
    summationErrorMatrix A h N_minus N_plus flSumMat =
      (2 / Real.pi * h) •
        (flSumMat (fun k ↦
            deTransformDeriv ((k : ℝ) * h) •
              realResolventIntegrand A (deTransform ((k : ℝ) * h))) -
          ∑ k ∈ Finset.Icc N_minus N_plus,
            deTransformDeriv ((k : ℝ) * h) •
              realResolventIntegrand A (deTransform ((k : ℝ) * h))) := by
  rfl

private lemma frobenius_norm_entryAbs {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    ‖Matrix.entryAbs M‖ = ‖M‖ := by
  have heq : Matrix.entryAbs M = M.map abs := by
    ext i j
    simp [Matrix.entryAbs_apply]
  rw [heq]
  exact Matrix.frobenius_norm_map_eq M abs abs_abs

/-- Entrywise majorization of the quadrature-weighted termwise resolvent error sum by
`termwiseErrorMatrix` when `0 ≤ h`. -/
theorem entryAbs_weighted_termwise_error_le_termwiseErrorMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {h : ℝ} (hh : 0 ≤ h) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ) (i j : n) :
    Matrix.entryAbs ((2 / Real.pi * h) •
        ∑ k ∈ Finset.Icc N_minus N_plus,
          deTransformDeriv ((k : ℝ) * h) •
            (flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h)))) i j ≤
      termwiseErrorMatrix A h N_minus N_plus flY i j := by
  have hc_nn : 0 ≤ 2 / Real.pi * h := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [termwiseErrorMatrix_def, Matrix.entryAbs_smul, abs_of_nonneg hc_nn]
  simp only [Matrix.smul_apply, Matrix.entryAbs_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_of_pos (deTransformDeriv_pos _)]

/-- Frobenius norm bound on the quadrature-weighted termwise resolvent error sum. -/
theorem frobenius_weighted_termwise_error_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {h : ℝ} (hh : 0 ≤ h) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ) :
    ‖(2 / Real.pi * h) •
        ∑ k ∈ Finset.Icc N_minus N_plus,
          deTransformDeriv ((k : ℝ) * h) •
            (flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h)))‖ ≤
      (2 / Real.pi * h) *
        ∑ k ∈ Finset.Icc N_minus N_plus,
          ‖flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
            deTransformDeriv ((k : ℝ) * h) := by
  have hc_nn : 0 ≤ 2 / Real.pi * h := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (deTransformDeriv_pos _), mul_comm]

/-- Frobenius norm bound on the majorizing termwise error matrix `termwiseErrorMatrix`:
`‖E_1‖_F ≤ (2 / π) * h * ∑ k ∈ Icc N_minus N_plus, ‖flY(ϕ(kh)) - Y(ϕ(kh))‖_F * ϕ'(kh)`. -/
theorem frobenius_termwiseErrorMatrix_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {h : ℝ} (hh : 0 ≤ h) (N_minus N_plus : ℤ)
    (flY : ℝ → Matrix n n ℝ) :
    ‖termwiseErrorMatrix A h N_minus N_plus flY‖ ≤
      (2 / Real.pi * h) *
        ∑ k ∈ Finset.Icc N_minus N_plus,
          ‖flY (deTransform ((k : ℝ) * h)) -
              realResolventIntegrand A (deTransform ((k : ℝ) * h))‖ *
            deTransformDeriv ((k : ℝ) * h) := by
  rw [termwiseErrorMatrix_def]
  have hc_nn : 0 ≤ 2 / Real.pi * h := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (deTransformDeriv_pos _),
    frobenius_norm_entryAbs, mul_comm]

end RoundoffError

end Papers.arxiv_2309_17228
