module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2302_06343.MultipleScales

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dynamic Swift--Hohenberg Equation, Turing Bifurcation, and Real Ginzburg--Landau Modulation

Formalization of Section 3.1 (`\label{sub:case_i_dynamic_proper_Turing_bifurcation}`, model `(M1)`)
and Section 5.1 (`\label{sec:sh}`, `(M1)` Modulation equations) of Samuel Jelbart and Christian
Kuehn, *A Formal Geometric Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_06343.coord1`, `multiIndexDeriv_dim_one`, `multiIndexDeriv_coord1`:
  one-dimensional coordinate embedding and unconditional bridge to `iteratedDeriv`.
- `Papers.arxiv_2302_06343.swiftHohenbergDiffOp`, `swiftHohenbergPDE`, `swiftHohenbergEig`,
  `shNeutralMinus`, `shNeutralPlus`, `isStaticBifurcationType_swiftHohenberg`,
  `isDynamicBifurcationType_swiftHohenberg`: Swift--Hohenberg PDE, linearized spectrum, neutral
  band asymptotics (`\eqref{eq:xi_pm_sh}`, Remark 3.4), and Turing bifurcation classification.
- `Papers.arxiv_2302_06343.shNeutralField`, `solvesMatchingEqn_sh_order0`,
  `solvesMatchingEqn_sh_order1`, `fourier_solvability_iff_coeff_one_eq_zero`,
  `integral_shOp_mul_exp_neg_I_eq_zero`: neutral mode ansatz, orders `ν = 0, 1`, and `2π`-periodic
  self-adjoint Fredholm orthogonality.
- `Papers.arxiv_2302_06343.IsRealGLModulation`, `thm_modulation_equations_sh`,
  `realGL_chartK1`, `realGL_chartK2`, `realGL_chartK3`, `IsAutonomousChartK1SH`,
  `isAutonomousChartK1SH_iff`, `shChartK1Dispersion`, `chartK1_trivialBranch_spectralGap`,
  `exists_nonzero_swiftHohenberg_hierarchy`: modulation theorem, chart `K₁`/`K₂`/`K₃` equations,
  autonomous transformation, entry-chart spectral gap, and joint non-vacuity witness across
  `ν ∈ {0, 1, 2}`.

## Source correspondence

- `\eqref{eq:dynamic_sh}`--`\eqref{eq:modulation_eqn_static_sh}`, `\label{rem:scaling}`
  (`arXiv_version.tex` L440--496): `swiftHohenbergDiffOp`, `swiftHohenbergPDE`,
  `swiftHohenbergEig`, `shNeutralMinus`, `shNeutralPlus`,
  `isStaticBifurcationType_swiftHohenberg`, `isDynamicBifurcationType_swiftHohenberg`.
- `\label{thm:modulation_equations_sh}`, `\eqref{eq:modulation_eqn_global_i}`--
  `\eqref{eq:modulation_eqn_i_charts}`, `\eqref{eq:K1_sh}` (Remark 5.2),
  `\label{rem:hyperbolicity}` (Remark 5.4) (L1458--1604): `shNeutralField`,
  `solvesMatchingEqn_sh_order0`, `solvesMatchingEqn_sh_order1`,
  `integral_shOp_mul_exp_neg_I_eq_zero`, `IsRealGLModulation`, `thm_modulation_equations_sh`,
  `realGL_chartK1`--`realGL_chartK3`, `IsAutonomousChartK1SH`, `isAutonomousChartK1SH_iff`,
  `chartK1_trivialBranch_spectralGap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-! ### Section 3.1: Dynamic Swift--Hohenberg PDE and Turing Bifurcation -/

section TuringBifurcation

/-- Embeds a scalar coordinate `x : ℝ` into `TauCeti.CoordinateSpace 1`. -/
noncomputable def coord1 (x : ℝ) : TauCeti.CoordinateSpace 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm (fun _ ↦ x)

/-- Coordinate evaluation of `coord1 x`. -/
@[simp, grind =] theorem coord1_apply (x : ℝ) (i : Fin 1) : coord1 x i = x := rfl

/-- Reconstructing `y : CoordinateSpace 1` from its `0`-th coordinate. -/
@[simp] theorem coord1_eq_self (y : TauCeti.CoordinateSpace 1) : coord1 (y 0) = y := by
  ext i; rw [Fin.eq_zero i]; rfl

private noncomputable def coord1CLM : ℝ →L[ℝ] TauCeti.CoordinateSpace 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

/-- Smoothness of `coord1` at every order. -/
theorem contDiff_coord1 {N : WithTop ℕ∞} : ContDiff ℝ N coord1 := coord1CLM.contDiff

private lemma fderiv_comp_eval_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) (y : TauCeti.CoordinateSpace 1) :
    fderiv ℝ (fun z : TauCeti.CoordinateSpace 1 ↦ h (z 0)) y (EuclideanSpace.single 0 1) =
      deriv h (y 0) := by
  by_cases hd : DifferentiableAt ℝ h (y 0)
  · have hp : HasFDerivAt (fun z : TauCeti.CoordinateSpace 1 ↦ z 0)
        (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ).hasFDerivAt
    have hcomp : HasFDerivAt (fun z : TauCeti.CoordinateSpace 1 ↦ h (z 0))
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (deriv h (y 0))).comp
          (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ)) y :=
      hd.hasDerivAt.hasFDerivAt.comp y hp
    rw [hcomp.fderiv]; simp [EuclideanSpace.single]
  · have hnd : ¬ DifferentiableAt ℝ (fun z : TauCeti.CoordinateSpace 1 ↦ h (z 0)) y := fun hd' ↦ by
      have hy : coord1CLM (y 0) = y := coord1_eq_self y
      have hd_at : DifferentiableAt ℝ (fun z : TauCeti.CoordinateSpace 1 ↦ h (z 0))
          (coord1CLM (y 0)) := hy ▸ hd'
      have hc := DifferentiableAt.comp (y 0) hd_at coord1CLM.differentiableAt
      exact hd (by simpa [Function.comp_def, coord1CLM] using hc)
    rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]; simp

private lemma multiIndexCoordList_dim_one (d : ℕ) :
    multiIndexCoordList (fun _ : Fin 1 ↦ d) = List.replicate d 0 :=
  List.eq_replicate_iff.mpr ⟨by simp [MultiIndex.degree_def], fun i _ ↦ Fin.eq_zero i⟩

/-- Bridge between one-dimensional `multiIndexDeriv` and `iteratedDeriv` at any `y`. -/
theorem multiIndexDeriv_dim_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (g : ℝ → E) (y : TauCeti.CoordinateSpace 1) :
    multiIndexDeriv (fun _ : Fin 1 ↦ d) (fun z ↦ g (z 0)) y = iteratedDeriv d g (y 0) := by
  rw [multiIndexDeriv_def, multiIndexCoordList_dim_one]
  induction d generalizing y with
  | zero => simp [TauCeti.coordinateDeriv_nil]
  | succ d ih =>
    rw [List.replicate_succ, TauCeti.coordinateDeriv_cons, funext ih, fderiv_comp_eval_zero,
      iteratedDeriv_succ]

/-- Evaluation of one-dimensional `multiIndexDeriv` at `coord1 x` as `iteratedDeriv`. -/
@[simp] theorem multiIndexDeriv_coord1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (g : ℝ → E) (x : ℝ) :
    multiIndexDeriv (fun _ : Fin 1 ↦ d) (fun y ↦ g (y 0)) (coord1 x) = iteratedDeriv d g x :=
  multiIndexDeriv_dim_one d g (coord1 x)

/-- Fourth-order Swift--Hohenberg linear differential operator `-(1 + ∂_x^2)^2`. -/
noncomputable def swiftHohenbergDiffOp : LinearDiffOp 1 4 1 where
  coeffs _ α _ := if α 0 = 0 then -1 else if α 0 = 2 then -2 else if α 0 = 4 then -1 else 0
  order_le _ α hdeg := by
    ext x; have h0 : α.degree = α 0 := by rw [MultiIndex.degree_def, Fin.sum_univ_one]
    rw [h0] at hdeg
    simp [show α 0 ≠ 0 by omega, show α 0 ≠ 2 by omega, show α 0 ≠ 4 by omega]
  coeffs_smooth _ _ := by split_ifs <;> exact contDiff_const

/-- Evaluation of `swiftHohenbergDiffOp.apply` as `-(u + 2 u'' + u'''')` at `coord1 x`. -/
theorem swiftHohenbergDiffOp_apply_eq (u : ℝ → ℝ) (x : ℝ) :
    swiftHohenbergDiffOp.apply (fun y _ ↦ u (y 0)) (coord1 x) 0 =
      -(u x + 2 * iteratedDeriv 2 u x + iteratedDeriv 4 u x) := by
  rw [apply_dim_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, multiIndexDeriv_coord1,
    iteratedDeriv_zero, swiftHohenbergDiffOp]
  norm_num; ring

private def shConstIdx : ℕ ↪ MultiIndex 1 := ⟨fun d _ ↦ d, fun _ _ h ↦ congrFun h 0⟩
@[simp] private lemma shConstIdx_apply (d : ℕ) (i : Fin 1) : shConstIdx d i = d := rfl

/-- Fourier symbol `-(1 - ξ^2)^2` of `swiftHohenbergDiffOp`. -/
theorem swiftHohenbergDiffOp_symbol (x ξ : TauCeti.CoordinateSpace 1) :
    swiftHohenbergDiffOp.symbol x ξ 0 0 = -((1 - (ξ 0 : ℂ) ^ 2) ^ 2) := by
  have hmap : multiIndexDegreeLeFinset 1 4 = (Finset.range 5).map shConstIdx := by
    ext α; simp only [mem_multiIndexDegreeLeFinset, Finset.mem_map, Finset.mem_range,
      MultiIndex.degree_def, Fin.sum_univ_one]
    exact ⟨fun h ↦ ⟨α 0, by omega, funext fun i ↦ by rw [Fin.eq_zero i, shConstIdx_apply]⟩,
      by rintro ⟨d, hd, rfl⟩; simp; omega⟩
  rw [LinearDiffOp.symbol_def, Matrix.diagonal_apply_eq, hmap, Finset.sum_map]
  simp only [Fin.prod_univ_one, shConstIdx_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, swiftHohenbergDiffOp, ↓reduceIte, OfNat.ofNat_ne_zero]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-2 * (ξ 0 : ℂ) ^ 2 - (Complex.I ^ 2 - 1) * (ξ 0 : ℂ) ^ 4) * hI2

/-- Dynamic cubic Swift--Hohenberg PDE `∂_t u = -(1 + ∂_x^2)^2 u + μ u - u^3`. -/
noncomputable def swiftHohenbergPDE : PatternPDE 1 4 1 where
  unboundedDim := 1
  unboundedDim_pos := le_rfl
  unboundedDim_le := le_rfl
  constMat := 0
  diffOp := swiftHohenbergDiffOp
  nonlin u μ _ x := fun _ ↦ μ * u x 0 - (u x 0) ^ 3
  nonlin_zero _ := by ext; simp

@[simp] theorem swiftHohenbergPDE_unboundedDim : swiftHohenbergPDE.unboundedDim = 1 := rfl
@[simp] theorem swiftHohenbergPDE_constMat : swiftHohenbergPDE.constMat = 0 := rfl
@[simp] theorem swiftHohenbergPDE_diffOp : swiftHohenbergPDE.diffOp = swiftHohenbergDiffOp := rfl
@[simp] theorem swiftHohenbergPDE_nonlin (u : TauCeti.CoordinateSpace 1 → Fin 1 → ℝ) (μ ε : ℝ)
    (x : TauCeti.CoordinateSpace 1) (j : Fin 1) :
    swiftHohenbergPDE.nonlin u μ ε x j = μ * u x 0 - (u x 0) ^ 3 := rfl

/-- Right-hand side of `swiftHohenbergPDE` evaluated on a scalar profile `u : ℝ → ℝ`. -/
theorem swiftHohenbergPDE_rhs_eq (u : ℝ → ℝ) (μ ε x : ℝ) :
    swiftHohenbergPDE.rhs (fun y _ ↦ u (y 0)) μ ε (coord1 x) 0 =
      -(u x + 2 * iteratedDeriv 2 u x + iteratedDeriv 4 u x) + μ * u x - (u x) ^ 3 := by
  simp only [PatternPDE.rhs_def, swiftHohenbergPDE_constMat, swiftHohenbergPDE_diffOp,
    swiftHohenbergPDE_nonlin, Matrix.zero_mulVec, zero_add, Pi.add_apply,
    swiftHohenbergDiffOp_apply_eq, coord1_apply]; ring

/-- Static subsystem of `swiftHohenbergPDE` evaluated on a scalar profile `u : ℝ → ℝ`. -/
theorem staticSubsystem_swiftHohenberg_rhs_eq (u : ℝ → ℝ) (μ x : ℝ) :
    (staticSubsystem swiftHohenbergPDE).rhs (fun y _ ↦ u (y 0)) μ 0 (coord1 x) 0 =
      -(u x + 2 * iteratedDeriv 2 u x + iteratedDeriv 4 u x) + μ * u x - (u x) ^ 3 := by
  simp only [PatternPDE.rhs_def, staticSubsystem_constMat, staticSubsystem_diffOp,
    staticSubsystem_nonlin, swiftHohenbergPDE_constMat, swiftHohenbergPDE_diffOp,
    swiftHohenbergPDE_nonlin, Matrix.zero_mulVec, zero_add, Pi.add_apply,
    swiftHohenbergDiffOp_apply_eq, coord1_apply]; ring

/-- Linearized dispersion relation `λ(ξ, μ) = -(1 - ξ^2)^2 + μ`. -/
noncomputable def swiftHohenbergEig (ξ μ : ℝ) : ℂ := ((-(1 - ξ ^ 2) ^ 2 + μ : ℝ) : ℂ)

/-- Real part of `swiftHohenbergEig`. -/
@[simp] theorem swiftHohenbergEig_re (ξ μ : ℝ) :
    (swiftHohenbergEig ξ μ).re = -(1 - ξ ^ 2) ^ 2 + μ := Complex.ofReal_re _

/-- Imaginary part of `swiftHohenbergEig`. -/
@[simp] theorem swiftHohenbergEig_im (ξ μ : ℝ) :
    (swiftHohenbergEig ξ μ).im = 0 := Complex.ofReal_im _

private lemma hasLinearizedEigenvalueProblem_swiftHohenberg_on {I : Set ℝ}
    (hI : (0 : ℝ) ∈ interior I) :
    HasLinearizedEigenvalueProblem (staticSubsystem swiftHohenbergPDE) I
      (fun _ ξ_ub _ μ ↦ swiftHohenbergEig (ξ_ub ⟨0, by decide⟩) μ) := by
  refine ⟨hI, fun μ v x _ ↦ μ * v x 0, fun μ _ _ ↦ Matrix.diagonal (fun _ ↦ (μ : ℂ)),
    fun _ _ _ _ _ _ ↦ 1, ?_, ?_, ?_, ?_⟩
  · intro μ _ v x; refine hasDerivAt_pi.mpr fun j ↦ ?_
    have hnonlin : ∀ s : ℝ, (staticSubsystem swiftHohenbergPDE).nonlin (s • v) μ 0 x j =
        μ * (s * v x 0) - (s * v x 0) ^ 3 := fun s ↦ by simp [staticSubsystem_nonlin]
    rw [funext hnonlin]
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (v x 0)).const_mul μ).fun_sub
      (((hasDerivAt_id (0 : ℝ)).mul_const (v x 0)).fun_pow 3))
  · intro μ _ x ξ v; ext i; rw [Fin.eq_zero i]
    simp only [Matrix.mulVec_diagonal]; push_cast
    rw [show (μ : ℂ) * ((planeWave ξ v x 0).re : ℂ) +
        Complex.I * ((μ : ℂ) * ((planeWave ξ v x 0).im : ℂ)) =
      (μ : ℂ) * (((planeWave ξ v x 0).re : ℂ) + ((planeWave ξ v x 0).im : ℂ) * Complex.I) by ring,
      Complex.re_add_im]
  · intro μ _ _ x ξ_ub ξ_b
    refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    ext i; rw [Fin.eq_zero i]
    have hi : ((0 : Fin 1) : ℕ) < (staticSubsystem swiftHohenbergPDE).unboundedDim := by
      simp [staticSubsystem_unboundedDim]
    have hξ : waveVector (staticSubsystem swiftHohenbergPDE).unboundedDim
        (staticSubsystem swiftHohenbergPDE).unboundedDim_le ξ_ub ξ_b 0 = ξ_ub ⟨0, hi⟩ := by
      rw [waveVector_apply, dite_eq_left_of_eq_true (eq_true hi)]; rfl
    simp only [PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
      swiftHohenbergPDE_constMat, swiftHohenbergPDE_diffOp, Matrix.map_zero _ Complex.ofReal_zero,
      zero_add, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [swiftHohenbergDiffOp_symbol, hξ, swiftHohenbergEig]; push_cast; ring
  · dsimp only; intro μ _ x ξ_ub ξ_b z hz
    refine ⟨0, ?_⟩
    have hi : ((0 : Fin 1) : ℕ) < (staticSubsystem swiftHohenbergPDE).unboundedDim := by
      simp [staticSubsystem_unboundedDim]
    have hξ : waveVector (staticSubsystem swiftHohenbergPDE).unboundedDim
        (staticSubsystem swiftHohenbergPDE).unboundedDim_le ξ_ub ξ_b 0 = ξ_ub ⟨0, hi⟩ := by
      rw [waveVector_apply, dite_eq_left_of_eq_true (eq_true hi)]; rfl
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_one] at hz
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
      swiftHohenbergPDE_constMat, swiftHohenbergPDE_diffOp, Matrix.map_zero _ Complex.ofReal_zero,
      zero_add, Matrix.add_apply] at hz
    rw [swiftHohenbergDiffOp_symbol, hξ, sub_eq_zero] at hz
    rw [hz, swiftHohenbergEig]; push_cast; ring

/-- Verification of `HasLinearizedEigenvalueProblem` for the static Swift--Hohenberg PDE. -/
theorem hasLinearizedEigenvalueProblem_swiftHohenberg :
    HasLinearizedEigenvalueProblem (staticSubsystem swiftHohenbergPDE) Set.univ
      (fun _ ξ_ub _ μ ↦ swiftHohenbergEig (ξ_ub ⟨0, by decide⟩) μ) :=
  hasLinearizedEigenvalueProblem_swiftHohenberg_on (by simp)

/-- Verification of `IsIsotropicOrderedSpectrum` for the static Swift--Hohenberg PDE. -/
theorem isIsotropicOrderedSpectrum_swiftHohenberg :
    IsIsotropicOrderedSpectrum (staticSubsystem swiftHohenbergPDE) Set.univ
      (fun _ ξ_ub _ μ ↦ swiftHohenbergEig (ξ_ub ⟨0, by decide⟩) μ) (fun _ ↦ swiftHohenbergEig) := by
  refine ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ by simp [swiftHohenbergEig],
    fun _ _ _ ↦ by change swiftHohenbergEig 0 _ = _; rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Lower neutral wave-number branch `ξ_-(δ) = √(1 - δ)`. -/
noncomputable def shNeutralMinus (δ : ℝ) : ℝ := Real.sqrt (1 - δ)

/-- Upper neutral wave-number branch `ξ_+(δ) = √(1 + δ)`. -/
noncomputable def shNeutralPlus (δ : ℝ) : ℝ := Real.sqrt (1 + δ)

private lemma abs_sqrt_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.sqrt (1 + t) - (1 + t / 2)| ≤ t ^ 2 := by
  have ht' := abs_le.mp ht
  have hsum : 3 / 4 ≤ Real.sqrt (1 + t) + (1 + t / 2) := by
    have hnn := Real.sqrt_nonneg (1 + t); linarith
  have hpos_sum : 0 ≤ Real.sqrt (1 + t) + (1 + t / 2) := by linarith
  have hprod : (Real.sqrt (1 + t) - (1 + t / 2)) *
      (Real.sqrt (1 + t) + (1 + t / 2)) = -(t ^ 2 / 4) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + t)]
  have habs : |Real.sqrt (1 + t) - (1 + t / 2)| * (Real.sqrt (1 + t) + (1 + t / 2)) =
      t ^ 2 / 4 := by
    have h1 := congrArg abs hprod
    rw [abs_mul, abs_of_nonneg hpos_sum, abs_neg,
      abs_of_nonneg (div_nonneg (sq_nonneg t) (by norm_num))] at h1
    exact h1
  have hle : |Real.sqrt (1 + t) - (1 + t / 2)| * (3 / 4) ≤
      |Real.sqrt (1 + t) - (1 + t / 2)| * (Real.sqrt (1 + t) + (1 + t / 2)) :=
    mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  linarith [sq_nonneg t]

/-- Quadratic remainder bound `|ξ_+(δ) - (1 + δ/2)| ≤ δ^2` for `|δ| ≤ 1/2`. -/
theorem abs_shNeutralPlus_sub_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |shNeutralPlus δ - (1 + δ / 2)| ≤ δ ^ 2 := abs_sqrt_one_add_sub_le hδ

/-- Quadratic remainder bound `|ξ_-(δ) - (1 - δ/2)| ≤ δ^2` for `|δ| ≤ 1/2`. -/
theorem abs_shNeutralMinus_sub_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |shNeutralMinus δ - (1 - δ / 2)| ≤ δ ^ 2 := by
  simpa [shNeutralMinus, sub_eq_add_neg, neg_div] using
    abs_sqrt_one_add_sub_le (t := -δ) (by simpa using hδ)

/-- Neutral band-width scaling `(ξ_+(δ) - ξ_-(δ)) / δ → 1` as `δ → 0` (`γ = 1`). -/
theorem tendsto_shNeutral_band_width :
    Tendsto (fun δ ↦ (shNeutralPlus δ - shNeutralMinus δ) / δ) (𝓝[≠] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((continuous_abs.const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with
    δ hδ0 hball
  have hδ : |δ| ≤ 1 / 2 := (by simpa [Real.ball_eq_Ioo, abs_lt] using hball : |δ| < 1 / 2).le
  have hnum : |(shNeutralPlus δ - (1 + δ / 2)) - (shNeutralMinus δ - (1 - δ / 2))| ≤
      2 * |δ| ^ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_shNeutralPlus_sub_le hδ)
      (abs_shNeutralMinus_sub_le hδ)).trans_eq (by rw [sq_abs]; ring))
  rw [Real.norm_eq_abs, div_sub_one hδ0, show shNeutralPlus δ - shNeutralMinus δ - δ =
      (shNeutralPlus δ - (1 + δ / 2)) - (shNeutralMinus δ - (1 - δ / 2)) by ring, abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hδ0)).mpr (by nlinarith)

/-- Critical growth-rate scaling `Re λ(1, δ^2) = δ^2` (`β = 2`). -/
theorem swiftHohenbergEig_crit_scaling (δ : ℝ) :
    (swiftHohenbergEig 1 (δ ^ 2)).re = δ ^ 2 := by simp

/-- Verification of `HasSpectralBifurcationAtZero` for `swiftHohenbergEig` at `ξ_c = 1`. -/
theorem hasSpectralBifurcationAtZero_swiftHohenberg :
    HasSpectralBifurcationAtZero swiftHohenbergEig 1 (Set.Ioo (-1) 1) := by
  refine ⟨by rw [interior_Ioo]; norm_num, fun μ _ hμ ξ ↦ ?_, ⟨by simp, by simp, fun ξ hξ ↦ ?_⟩,
    1, zero_lt_one, Subset.rfl, shNeutralMinus, shNeutralPlus,
    (continuous_const.sub continuous_id).sqrt.continuousOn,
    (continuous_const.add continuous_id).sqrt.continuousOn,
    by simp [shNeutralMinus, shNeutralPlus], fun μ hμ0 hμ1 ↦ ?_⟩
  · simp only [swiftHohenbergEig_re]; nlinarith [sq_nonneg (1 - ξ ^ 2)]
  · simp only [swiftHohenbergEig_re, add_zero, neg_lt_zero]
    have hsq : ξ ^ 2 ≠ 1 := fun h ↦ hξ (by rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_one, abs_one])
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hsq.symm)
  · set δ := Real.sqrt μ
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr hμ0
    have hδsq : δ ^ 2 = μ := Real.sq_sqrt hμ0.le
    have hδ1 : δ < 1 := by nlinarith
    have hm_sq : shNeutralMinus δ ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    have hp_sq : shNeutralPlus δ ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
    have hm_nn : 0 ≤ shNeutralMinus δ := Real.sqrt_nonneg _
    have hp_nn : 0 ≤ shNeutralPlus δ := Real.sqrt_nonneg _
    refine ⟨Real.sqrt_le_sqrt (by linarith), fun ξ hlo hhi ↦ ?_, ?_, ?_, fun ξ hnot ↦ ?_⟩
    · simp only [swiftHohenbergEig_re]
      have h1 : 1 - δ < ξ ^ 2 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
      have h2 : ξ ^ 2 < 1 + δ := by nlinarith [abs_nonneg ξ, sq_abs ξ]
      nlinarith
    · simp only [swiftHohenbergEig_re, hm_sq]; nlinarith
    · simp only [swiftHohenbergEig_re, hp_sq]; nlinarith
    · simp only [swiftHohenbergEig_re]
      rcases lt_or_ge |ξ| (shNeutralMinus δ) with hlt | hge
      · have h1 : ξ ^ 2 < 1 - δ := by nlinarith [abs_nonneg ξ, sq_abs ξ]
        nlinarith
      · have hgt : shNeutralPlus δ < |ξ| := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
        have h2 : 1 + δ < ξ ^ 2 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
        nlinarith

/-- The static Swift--Hohenberg PDE undergoes a Turing bifurcation with `ξ_c = 1` at `μ = 0`. -/
theorem isStaticBifurcationType_swiftHohenberg :
    IsStaticBifurcationType (staticSubsystem swiftHohenbergPDE) .turing 1 (Set.Ioo (-1) 1) := by
  have hIso := isIsotropicOrderedSpectrum_swiftHohenberg
  exact ⟨⟨coord1 1, by simp⟩, ⟨coord1 (-1), by simp⟩, _, _,
    hasLinearizedEigenvalueProblem_swiftHohenberg_on (by rw [interior_Ioo]; norm_num),
    ⟨fun μ _ ↦ hIso.1 μ trivial, fun μ _ ↦ hIso.2.1 μ trivial, fun μ _ ↦ hIso.2.2.1 μ trivial,
      fun μ _ ↦ hIso.2.2.2.1 μ trivial, fun hp μ _ ↦ hIso.2.2.2.2 hp μ trivial⟩,
    hasSpectralBifurcationAtZero_swiftHohenberg, one_ne_zero, by simp⟩

/-- The dynamic Swift--Hohenberg PDE undergoes a dynamic Turing bifurcation with critical modes
`±1` at `μ = 0`. -/
theorem isDynamicBifurcationType_swiftHohenberg :
    IsDynamicBifurcationType swiftHohenbergPDE .turing 1 (Set.Ioo (-1) 1) :=
  isStaticBifurcationType_swiftHohenberg

end TuringBifurcation

/-! ### Section 5.1: Multiple-Scales Operators, Fredholm Solvability, and Real GL Equation -/

section ModulationEquations

private lemma clm_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (d : ℕ) {f : ℝ → E}
    (hf : ContDiff ℝ d f) (x : ℝ) :
    iteratedDeriv d (fun y ↦ T (f y)) x = T (iteratedDeriv d f x) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have hd := (hf.differentiable_iteratedDeriv d (Nat.cast_lt.mpr (Nat.lt_succ_self d))) x
    rw [iteratedDeriv_succ, funext (ih (hf.of_le (Nat.cast_le.mpr (Nat.le_succ d))))]
    simpa [Function.comp_def, iteratedDeriv_succ] using
      (T.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

private lemma iteratedDeriv_comm_twoScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : ℝ → ℝ → E} (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) (k l : ℕ) (x xbar : ℝ) :
    iteratedDeriv k (fun z ↦ iteratedDeriv l (fun xb ↦ Ψ z xb) xbar) x =
      iteratedDeriv l (fun xb ↦ iteratedDeriv k (fun z ↦ Ψ z xb) x) xbar := by
  let G : TauCeti.CoordinateSpace 1 × TauCeti.CoordinateSpace 1 → E := fun p ↦ Ψ (p.1 0) (p.2 0)
  have hG : ContDiff ℝ ∞ G := hΨ.comp (((EuclideanSpace.proj (0 : Fin 1)).contDiff.comp
    contDiff_fst).prodMk ((EuclideanSpace.proj (0 : Fin 1)).contDiff.comp contDiff_snd))
  have hL : iteratedDeriv k (fun z ↦ iteratedDeriv l (fun xb ↦ Ψ z xb) xbar) x =
      TauCeti.coordinateDeriv (multiIndexCoordList (fun _ : Fin 1 ↦ k))
        (fun y ↦ TauCeti.coordinateDeriv (multiIndexCoordList (fun _ : Fin 1 ↦ l))
          (fun yb ↦ G (y, yb)) (coord1 xbar)) (coord1 x) := by
    rw [← multiIndexDeriv_def, ← multiIndexDeriv_coord1 k]
    congr 1; ext y; rw [← multiIndexDeriv_def, ← multiIndexDeriv_coord1 l]
  have hR : iteratedDeriv l (fun xb ↦ iteratedDeriv k (fun z ↦ Ψ z xb) x) xbar =
      TauCeti.coordinateDeriv (multiIndexCoordList (fun _ : Fin 1 ↦ l))
        (fun yb ↦ TauCeti.coordinateDeriv (multiIndexCoordList (fun _ : Fin 1 ↦ k))
          (fun y ↦ G (y, yb)) (coord1 x)) (coord1 xbar) := by
    rw [← multiIndexDeriv_def, ← multiIndexDeriv_coord1 l]
    congr 1; ext yb; rw [← multiIndexDeriv_def, ← multiIndexDeriv_coord1 k]
  rw [hL, hR]
  exact (TauCeti.coordinateDeriv_coordinateDeriv_comm hG
    (multiIndexCoordList (fun _ : Fin 1 ↦ k)) (multiIndexCoordList (fun _ : Fin 1 ↦ l))
    (coord1 x) (coord1 xbar)).symm

/-- Order-`1` multi-scale Swift--Hohenberg operator `L^(1) = -4 ∂_{x̄} ∂_x (1 + ∂_x^2)`. -/
theorem multiScaleDiffOp_swiftHohenberg_one {Ψ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) (x xbar : ℝ) :
    multiScaleDiffOp swiftHohenbergDiffOp le_rfl 1 (fun y yb _ ↦ Ψ (y 0) (yb 0))
        (coord1 x) (coord1 xbar) 0 =
      -4 * deriv (fun xb ↦ deriv (fun z ↦ Ψ z xb + iteratedDeriv 2 (fun w ↦ Ψ w xb) z) x)
        xbar := by
  have hsum (xb : ℝ) : deriv (fun z ↦ Ψ z xb + iteratedDeriv 2 (fun w ↦ Ψ w xb) z) x =
      deriv (fun z ↦ Ψ z xb) x + iteratedDeriv 3 (fun z ↦ Ψ z xb) x := by
    have hs : ContDiff ℝ 3 (fun z ↦ Ψ z xb) :=
      (hΨ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hd1 := (hs.differentiable (by decide)) x
    have hd2 := (hs.differentiable_iteratedDeriv 2 (by norm_cast)) x
    simpa [iteratedDeriv_succ] using (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv
  rw [multiScaleDiffOp_dim_one, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, not_false_eq_true, or_self, Finset.sum_singleton, multiIndexDeriv_dim_one,
    iteratedDeriv_one, swiftHohenbergDiffOp]; norm_num
  have hterm1 : multiIndexDeriv (fun _ : Fin 1 ↦ 1) (fun y ↦ deriv (Ψ (y 0)) xbar) (coord1 x) =
      deriv (fun z ↦ deriv (fun xb ↦ Ψ z xb) xbar) x := by
    simpa [iteratedDeriv_one] using multiIndexDeriv_coord1 1 (fun z ↦ deriv (Ψ z) xbar) x
  have hterm3 : multiIndexDeriv (fun _ : Fin 1 ↦ 3) (fun y ↦ deriv (Ψ (y 0)) xbar) (coord1 x) =
      iteratedDeriv 3 (fun z ↦ deriv (fun xb ↦ Ψ z xb) xbar) x :=
    multiIndexDeriv_coord1 3 (fun z ↦ deriv (Ψ z) xbar) x
  have hc1 := iteratedDeriv_comm_twoScale hΨ 1 1 x xbar
  have hc3 := iteratedDeriv_comm_twoScale hΨ 3 1 x xbar
  simp only [iteratedDeriv_one] at hc1 hc3
  have hΨ_swap : ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace 1 × ℝ ↦ Ψ (p.1 0) p.2) :=
    hΨ.comp (((EuclideanSpace.proj (0 : Fin 1)).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hd_xb (k : ℕ) : DifferentiableAt ℝ (fun xb ↦ iteratedDeriv k (fun z ↦ Ψ z xb) x) xbar := by
    have h := (hΨ_swap.comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd
      (multiIndexCoordList (fun _ : Fin 1 ↦ k))
    have heq : (fun xb ↦ iteratedDeriv k (fun z ↦ Ψ z xb) x) =
        fun xb ↦ multiIndexDeriv (fun _ : Fin 1 ↦ k) (fun y ↦ Ψ (y 0) xb) (coord1 x) :=
      funext fun _ ↦ (multiIndexDeriv_coord1 k _ x).symm
    rw [heq]
    exact ((h.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) xbar
  have hd1 : DifferentiableAt ℝ (fun xb ↦ deriv (fun z ↦ Ψ z xb) x) xbar := by
    simpa using hd_xb 1
  rw [funext hsum, (hd1.hasDerivAt.fun_add (hd_xb 3).hasDerivAt).deriv, hterm1, hterm3, hc1, hc3]
  ring

/-- Order-`2` multi-scale Swift--Hohenberg operator `L^(2) = -2 ∂_{x̄}^2 (1 + 3 ∂_x^2)`. -/
theorem multiScaleDiffOp_swiftHohenberg_two {Ψ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) (x xbar : ℝ) :
    multiScaleDiffOp swiftHohenbergDiffOp le_rfl 2 (fun y yb _ ↦ Ψ (y 0) (yb 0))
        (coord1 x) (coord1 xbar) 0 =
      -2 * iteratedDeriv 2 (fun xb ↦ Ψ x xb + 3 * iteratedDeriv 2 (fun z ↦ Ψ z xb) x) xbar := by
  rw [multiScaleDiffOp_dim_one, show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, or_self, Finset.sum_singleton, multiIndexDeriv_dim_one,
    swiftHohenbergDiffOp]; norm_num
  have hterm0 : multiIndexDeriv (fun _ : Fin 1 ↦ 0)
      (fun y ↦ iteratedDeriv 2 (Ψ (y 0)) xbar) (coord1 x) =
      iteratedDeriv 2 (fun xb ↦ Ψ x xb) xbar := by
    simpa [iteratedDeriv_zero] using
      multiIndexDeriv_coord1 0 (fun z ↦ iteratedDeriv 2 (Ψ z) xbar) x
  have hterm2 : multiIndexDeriv (fun _ : Fin 1 ↦ 2)
      (fun y ↦ iteratedDeriv 2 (Ψ (y 0)) xbar) (coord1 x) =
      iteratedDeriv 2 (fun z ↦ iteratedDeriv 2 (fun xb ↦ Ψ z xb) xbar) x :=
    multiIndexDeriv_coord1 2 (fun z ↦ iteratedDeriv 2 (Ψ z) xbar) x
  have hc2 := iteratedDeriv_comm_twoScale hΨ 2 2 x xbar
  have hc0 : ContDiff ℝ 2 (fun xb ↦ Ψ x xb) :=
    (hΨ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hΨ_swap : ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace 1 × ℝ ↦ Ψ (p.1 0) p.2) :=
    hΨ.comp (((EuclideanSpace.proj (0 : Fin 1)).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hc_d2 : ContDiff ℝ 2 (fun xb ↦ iteratedDeriv 2 (fun z ↦ Ψ z xb) x) := by
    have h := (hΨ_swap.comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd
      (multiIndexCoordList (fun _ : Fin 1 ↦ 2))
    rw [show (fun xb ↦ iteratedDeriv 2 (fun z ↦ Ψ z xb) x) =
      fun xb ↦ multiIndexDeriv (fun _ : Fin 1 ↦ 2) (fun y ↦ Ψ (y 0) xb) (coord1 x) from
      funext fun _ ↦ (multiIndexDeriv_coord1 2 _ x).symm]
    exact (h.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  let Llin := ContinuousLinearMap.fst ℝ ℝ ℝ + (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hadd := clm_iteratedDeriv_comp Llin 2 (hc0.prodMk hc_d2) xbar
  have hp1 := clm_iteratedDeriv_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (hc0.prodMk hc_d2) xbar
  have hp2 := clm_iteratedDeriv_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (hc0.prodMk hc_d2) xbar
  have hadd' : iteratedDeriv 2 (fun xb ↦ Ψ x xb + 3 * iteratedDeriv 2 (fun z ↦ Ψ z xb) x) xbar =
      iteratedDeriv 2 (fun xb ↦ Ψ x xb) xbar +
        3 * iteratedDeriv 2 (fun xb ↦ iteratedDeriv 2 (fun z ↦ Ψ z xb) x) xbar := by
    have hLapp : ∀ p : ℝ × ℝ, Llin p =
        ContinuousLinearMap.fst ℝ ℝ ℝ p + 3 * ContinuousLinearMap.snd ℝ ℝ ℝ p :=
      fun _ ↦ by simp [Llin]
    have hres := hadd.trans (by rw [hLapp, ← hp1, ← hp2])
    exact hres
  have hc42 : ((Nat.choose 4 2 : ℕ) : ℝ) = 6 := by
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  rw [hterm0, hterm2, hadd', hc2, hc42]; ring

/-- Cubic nonlinearity scaling `N(r ψ, r^2 μ̄, r^4 ε̄) = r^3 (μ̄ ψ - ψ^3)` under the geometric
blow-up weights `(1, 2, 4)`. -/
theorem swiftHohenberg_nonlin_blowUp (ψ : TauCeti.CoordinateSpace 1 → Fin 1 → ℝ)
    (r μbar εbar : ℝ) (x : TauCeti.CoordinateSpace 1) :
    swiftHohenbergPDE.nonlin (fun y ↦ r • ψ y) (r ^ 2 * μbar) (r ^ 4 * εbar) x 0 =
      r ^ 3 * (μbar * ψ x 0 - (ψ x 0) ^ 3) := by
  simp only [swiftHohenbergPDE_nonlin, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def harmonicMode (c : ℂ) (k : ℤ) (x : ℝ) : ℝ :=
  2 * (c * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re

private noncomputable def harmonicCLM (k : ℤ) (z : ℝ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • Complex.reCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
    (Complex.exp (Complex.I * (k : ℂ) * (z : ℂ)))).restrictScalars ℝ)

@[simp] private lemma harmonicCLM_apply (k : ℤ) (z : ℝ) (w : ℂ) :
    harmonicCLM k z w = harmonicMode w k z := by simp [harmonicCLM, harmonicMode]

private lemma hasDerivAt_exp_I_int_mul (c : ℂ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)))
      (Complex.I * (k : ℂ) * c * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x := by
  have hphase : HasDerivAt (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (k : ℂ))
  exact ((Complex.hasDerivAt_exp _).comp x hphase).const_mul c |>.congr_deriv (by ring)

private lemma contDiff_exp_I_int_mul (c : ℂ) (k : ℤ) (N : WithTop ℕ∞) :
    ContDiff ℝ N (fun y : ℝ ↦ c * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) :=
  contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ) (n := N)).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff))

private lemma iteratedDeriv_exp_I_int_mul (d : ℕ) (c : ℂ) (k : ℤ) (x : ℝ) :
    iteratedDeriv d (fun y : ℝ ↦ c * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      (Complex.I * (k : ℂ)) ^ d * c * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ, funext ih,
      (hasDerivAt_exp_I_int_mul ((Complex.I * (k : ℂ)) ^ d * c) k x).deriv]; ring

private lemma iteratedDeriv_harmonicMode (d : ℕ) (c : ℂ) (k : ℤ) (x : ℝ) :
    iteratedDeriv d (harmonicMode c k) x =
      2 * ((Complex.I * (k : ℂ)) ^ d * c * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re := by
  have h := clm_iteratedDeriv_comp ((2 : ℝ) • Complex.reCLM) d (contDiff_exp_I_int_mul c k d) x
  rw [iteratedDeriv_exp_I_int_mul] at h
  exact h

private lemma swiftHohenbergDiffOp_harmonicMode_one (c : ℂ) (x : ℝ) :
    swiftHohenbergDiffOp.apply (fun y _ ↦ harmonicMode c 1 (y 0)) (coord1 x) 0 = 0 := by
  rw [swiftHohenbergDiffOp_apply_eq, iteratedDeriv_harmonicMode 2, iteratedDeriv_harmonicMode 4,
    harmonicMode]
  have h2 : (Complex.I * ((1 : ℤ) : ℂ)) ^ 2 = -1 := by norm_num [Complex.I_sq]
  have h4 : (Complex.I * ((1 : ℤ) : ℂ)) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num
  rw [h2, h4]; simp; ring

private lemma swiftHohenbergDiffOp_harmonicMode_three (c : ℂ) (x : ℝ) :
    swiftHohenbergDiffOp.apply (fun y _ ↦ harmonicMode c 3 (y 0)) (coord1 x) 0 =
      -64 * harmonicMode c 3 x := by
  rw [swiftHohenbergDiffOp_apply_eq, iteratedDeriv_harmonicMode 2, iteratedDeriv_harmonicMode 4,
    harmonicMode]
  have h2 : (Complex.I * ((3 : ℤ) : ℂ)) ^ 2 = -((9 : ℝ) : ℂ) := by
    push_cast; norm_num [mul_pow, Complex.I_sq]
  have h4 : (Complex.I * ((3 : ℤ) : ℂ)) ^ 4 = ((81 : ℝ) : ℂ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; push_cast; norm_num
  rw [h2, h4]
  simp only [neg_mul, Complex.neg_re, mul_assoc, Complex.re_ofReal_mul]; ring

/-- Neutral mode ansatz `ψ^(0)(x, x̄, t̄) = A(x̄, t̄) e^{ix} + c.c.`. -/
noncomputable def shNeutralField (A : ℝ → ℝ → ℂ) : TwoScaleField 1 1 1 :=
  fun x _ xbar tbar _ ↦ 2 * (A (xbar 0) tbar * Complex.exp (Complex.I * (x 0 : ℂ))).re

/-- Evaluation of `shNeutralField`. -/
@[simp] theorem shNeutralField_apply (A : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) (j : Fin 1) :
    shNeutralField A x t xbar tbar j =
      2 * (A (xbar 0) tbar * Complex.exp (Complex.I * (x 0 : ℂ))).re := rfl

private lemma shNeutralField_eq_harmonicMode (A : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1)
    (t : ℝ) (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) (j : Fin 1) :
    shNeutralField A x t xbar tbar j = harmonicMode (A (xbar 0) tbar) 1 (x 0) := by
  simp [shNeutralField, harmonicMode]

/-- `shNeutralField A` solves the homogeneous `ν = 0` matching equation. -/
theorem solvesMatchingEqn_sh_order0 (A : ℝ → ℝ → ℂ) (inv_r_dr : ℝ → ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField 1 1 1) (hψ0 : ψ 0 = shNeutralField A) :
    SolvesMatchingEqn 0 swiftHohenbergDiffOp le_rfl 2 inv_r_dr ψ nonlinTerm 0 := by
  intro x t xbar tbar; ext j; rw [Fin.eq_zero j]
  have hdt : deriv (fun τ ↦ shNeutralField A x τ xbar tbar) t = 0 :=
    deriv_const t (shNeutralField A x 0 xbar tbar)
  rw [matchingRHS_zero, Pi.zero_apply, hψ0, matchingLHS_def, hdt, Matrix.zero_mulVec,
    sub_zero, zero_sub, multiScaleDiffOp_zero, Pi.neg_apply, neg_eq_zero, ← coord1_eq_self x]
  have hfun : (fun y : TauCeti.CoordinateSpace 1 ↦ shNeutralField A y t xbar tbar) =
      fun y _ ↦ harmonicMode (A (xbar 0) tbar) 1 (y 0) := by
    ext y i; exact shNeutralField_eq_harmonicMode A y t xbar tbar i
  rw [hfun, swiftHohenbergDiffOp_harmonicMode_one]

/-- `L^(1)` annihilates `shNeutralField A` whenever `A` is differentiable in `x̄`. -/
theorem multiScaleDiffOp_one_shNeutralField {A : ℝ → ℝ → ℂ}
    (hA : ∀ tbar, Differentiable ℝ (fun xb ↦ A xb tbar)) (t tbar : ℝ) :
    multiScaleDiffOp swiftHohenbergDiffOp le_rfl 1
      (fun y yb ↦ shNeutralField A y t yb tbar) = 0 := by
  ext x xbar j; rw [Fin.eq_zero j, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
    multiScaleDiffOp_dim_one, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
  have hslow (z : ℝ) : deriv (fun xb ↦ harmonicCLM 1 z (A xb tbar)) (xbar 0) =
      harmonicMode (deriv (fun xb ↦ A xb tbar) (xbar 0)) 1 z := by
    have hd := ((harmonicCLM 1 z).hasFDerivAt.comp_hasDerivAt (xbar 0)
      (hA tbar (xbar 0)).hasDerivAt).deriv
    simpa [Function.comp_def] using hd
  have hmid (y : TauCeti.CoordinateSpace 1) :
      multiIndexDeriv (fun _ : Fin 1 ↦ 1) (fun yb ↦ shNeutralField A y t yb tbar 0) xbar =
        harmonicMode (deriv (fun xb ↦ A xb tbar) (xbar 0)) 1 (y 0) := by
    have hfn : (fun yb ↦ shNeutralField A y t yb tbar 0) =
        fun yb ↦ harmonicCLM 1 (y 0) (A (yb 0) tbar) :=
      funext fun yb ↦ by rw [shNeutralField_eq_harmonicMode, harmonicCLM_apply]
    rw [hfn, multiIndexDeriv_dim_one 1 (fun xb ↦ harmonicCLM 1 (y 0) (A xb tbar)) xbar,
      iteratedDeriv_one, hslow]
  have hfun1 : (fun y : TauCeti.CoordinateSpace 1 ↦
      multiIndexDeriv (fun _ : Fin 1 ↦ 1) (fun yb ↦ shNeutralField A y t yb tbar 0) xbar) =
      fun y ↦ harmonicMode (deriv (fun xb ↦ A xb tbar) (xbar 0)) 1 (y 0) := funext hmid
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, not_false_eq_true, or_self, Finset.sum_singleton, swiftHohenbergDiffOp,
    ↓reduceIte, zero_mul, zero_add]
  rw [hfun1, multiIndexDeriv_dim_one 1 (harmonicMode _ 1) x,
    multiIndexDeriv_dim_one 3 (harmonicMode _ 1) x,
    iteratedDeriv_harmonicMode 1, iteratedDeriv_harmonicMode 3]
  have h1 : (Complex.I * ((1 : ℤ) : ℂ)) ^ 1 = Complex.I := by norm_num
  have h3 : (Complex.I * ((1 : ℤ) : ℂ)) ^ 3 = -Complex.I := by
    rw [show 3 = 2 + 1 from rfl, pow_add]; norm_num [Complex.I_sq]
  have hc21 : ((Nat.choose 2 1 : ℕ) : ℝ) = 2 := by
    rw [show Nat.choose 2 1 = 2 by decide]; norm_num
  have hc41 : ((Nat.choose 4 1 : ℕ) : ℝ) = 4 := by
    rw [show Nat.choose 4 1 = 4 by decide]; norm_num
  rw [h1, h3, hc21, hc41]; simp; ring

/-- At order `ν = 1`, the right-hand side vanishes and `ψ 1 = shNeutralField A₁` solves the
`ν = 1` matching equation. -/
theorem solvesMatchingEqn_sh_order1 {A : ℝ → ℝ → ℂ} (A₁ : ℝ → ℝ → ℂ)
    (hA : ∀ tbar, Differentiable ℝ (fun xb ↦ A xb tbar)) (inv_r_dr : ℝ → ℝ)
    (ψ nonlinTerm : ℕ → TwoScaleField 1 1 1) (hψ0 : ψ 0 = shNeutralField A)
    (hψ1 : ψ 1 = shNeutralField A₁) (hN1 : nonlinTerm 1 = 0) :
    (∀ x t xbar tbar,
      matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 1 x t xbar tbar = 0) ∧
    SolvesMatchingEqn 0 swiftHohenbergDiffOp le_rfl 2 inv_r_dr ψ nonlinTerm 1 := by
  have hB1 (x t xbar tbar) :
      matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 1 x t xbar tbar = 0 :=
    by rw [matchingRHS_of_pos_of_lt _ _ le_rfl (by omega),
         show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, Nat.sub_self, hψ0, hN1,
         multiScaleDiffOp_one_shNeutralField hA]; simp
  refine ⟨hB1, fun x t xbar tbar ↦ ?_⟩
  rw [hB1, ← matchingRHS_zero swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar)
    (fun _ ↦ shNeutralField A₁) nonlinTerm x t xbar tbar]
  simpa [hψ1] using solvesMatchingEqn_sh_order0 A₁ inv_r_dr (fun _ ↦ shNeutralField A₁)
    nonlinTerm rfl x t xbar tbar

private lemma multiScaleDiffOp_two_shNeutralField {A : ℝ → ℝ → ℂ}
    (hA : ∀ tbar, ContDiff ℝ 2 (fun xb ↦ A xb tbar)) (x t xbar tbar : ℝ) :
    multiScaleDiffOp swiftHohenbergDiffOp le_rfl 2
        (fun y yb ↦ shNeutralField A y t yb tbar) (coord1 x) (coord1 xbar) 0 =
      harmonicMode (4 * iteratedDeriv 2 (fun xb ↦ A xb tbar) xbar) 1 x := by
  rw [multiScaleDiffOp_dim_one, show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide]
  have hslow (z : ℝ) : iteratedDeriv 2 (fun xb ↦ harmonicCLM 1 z (A xb tbar)) xbar =
      harmonicMode (iteratedDeriv 2 (fun xb ↦ A xb tbar) xbar) 1 z := by
    have hc := clm_iteratedDeriv_comp (harmonicCLM 1 z) 2 (hA tbar) xbar
    simpa using hc
  have hmid (y : TauCeti.CoordinateSpace 1) :
      multiIndexDeriv (fun _ : Fin 1 ↦ 2) (fun yb ↦ shNeutralField A y t yb tbar 0) (coord1 xbar) =
        harmonicMode (iteratedDeriv 2 (fun xb ↦ A xb tbar) xbar) 1 (y 0) := by
    have hfn : (fun yb ↦ shNeutralField A y t yb tbar 0) =
        fun yb ↦ harmonicCLM 1 (y 0) (A (yb 0) tbar) :=
      funext fun yb ↦ by rw [shNeutralField_eq_harmonicMode, harmonicCLM_apply]
    rw [hfn, multiIndexDeriv_coord1 2 (fun xb ↦ harmonicCLM 1 (y 0) (A xb tbar)) xbar, hslow]
  have hfun2 : (fun y : TauCeti.CoordinateSpace 1 ↦
      multiIndexDeriv (fun _ : Fin 1 ↦ 2) (fun yb ↦ shNeutralField A y t yb tbar 0) (coord1 xbar)) =
      fun y ↦ harmonicMode (iteratedDeriv 2 (fun xb ↦ A xb tbar) xbar) 1 (y 0) := funext hmid
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    not_false_eq_true, or_self, Finset.sum_singleton, swiftHohenbergDiffOp, ↓reduceIte, zero_mul,
    zero_add]
  rw [hfun2, multiIndexDeriv_coord1 0 (harmonicMode _ 1) x,
    multiIndexDeriv_coord1 2 (harmonicMode _ 1) x,
    iteratedDeriv_zero, iteratedDeriv_harmonicMode 2, harmonicMode]
  have h2 : (Complex.I * ((1 : ℤ) : ℂ)) ^ 2 = -1 := by norm_num [Complex.I_sq]
  have hc22 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by simp
  have hc42 : ((Nat.choose 4 2 : ℕ) : ℝ) = 6 := by
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  rw [h2, hc22, hc42]; simp [harmonicMode]; ring

/-- Orthogonality of complex exponentials `e^{i m x}` over `[0, 2π]` for `m : ℤ`. -/
theorem integral_exp_I_int_mul_two_pi (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    change (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (m : ℂ)) * (x : ℂ))) = 0
    rw [integral_exp_mul_complex hc, show (Complex.I * (m : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, zero_div]

private lemma intervalIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ k ∈ s, Continuous (f k)) (a b : ℝ) :
    ∫ x in a..b, (∑ k ∈ s, f k x) = ∑ k ∈ s, ∫ x in a..b, f k x := by
  classical
  have hcont : ∀ (t : Finset ι), (∀ k ∈ t, Continuous (f k)) →
      Continuous (fun x ↦ ∑ k ∈ t, f k x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | insert j u hj ihu =>
      intro hfu
      simp_rw [Finset.sum_insert hj]
      exact (hfu j (Finset.mem_insert_self j u)).add
        (ihu fun k hk ↦ hfu k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hc_s := hcont s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      (hc_s.intervalIntegrable a b), ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma integral_fourier_sum_mul_exp_neg_I (s : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ s, c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
          Complex.exp (-Complex.I * (x : ℂ)) =
      if (1 : ℤ) ∈ s then (2 * Real.pi : ℂ) * c 1 else 0 := by
  have hterm (k : ℤ) (x : ℝ) :
      c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) =
        c k * Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (x : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [Finset.sum_mul, hterm]
  rw [intervalIntegral_finset_sum_continuous s
    (fun k _ ↦ (contDiff_exp_I_int_mul (c k) (k - 1) 0).continuous)]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul_two_pi, sub_eq_zero]
  by_cases h1 : (1 : ℤ) ∈ s
  · simp only [h1, ↓reduceIte]
    rw [Finset.sum_eq_single 1 (fun k _ hk1 ↦ by simp [hk1]) (fun h ↦ (h h1).elim)]
    simp [mul_comm]
  · simp only [h1, ↓reduceIte]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ 1 from fun h ↦ h1 (h ▸ hk)]

/-- For a finite Fourier sum `B(x) = ∑_{k ∈ s} c_k e^{ikx}` (`1 ∈ s`), orthogonality against
`e^{-ix}` over `[0, 2π]` is equivalent to `c_1 = 0`. -/
theorem fourier_solvability_iff_coeff_one_eq_zero {s : Finset ℤ} (h1 : (1 : ℤ) ∈ s)
    (c : ℤ → ℂ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        (∑ k ∈ s, c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
          Complex.exp (-Complex.I * (x : ℂ)) = 0) ↔
      c 1 = 0 := by
  rw [integral_fourier_sum_mul_exp_neg_I]
  simp only [h1, ↓reduceIte]
  rw [mul_eq_zero]
  exact or_iff_right (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

private lemma periodic_iteratedDeriv {w : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic w T) (k : ℕ) :
    Function.Periodic (iteratedDeriv k w) T := by
  induction k with
  | zero => simpa using hper
  | succ k ih => intro x; rw [iteratedDeriv_succ, ← deriv_comp_add_const, funext ih]

/-- Self-adjoint `2π`-periodic Fredholm orthogonality: `(1 + ∂_x^2)^2 w` is orthogonal to `e^{-ix}`
over `[0, 2π]` for every `2π`-periodic `C^4` function `w : ℝ → ℝ`. -/
theorem integral_shOp_mul_exp_neg_I_eq_zero {w : ℝ → ℝ} (hw : ContDiff ℝ 4 w)
    (hper : Function.Periodic w (2 * Real.pi)) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      ((w x + 2 * iteratedDeriv 2 w x + iteratedDeriv 4 w x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ)) = 0 := by
  let P : ℝ → ℂ := fun x ↦ ((iteratedDeriv 3 w x : ℝ) : ℂ) +
    Complex.I * ((iteratedDeriv 2 w x : ℝ) : ℂ) +
    ((iteratedDeriv 1 w x : ℝ) : ℂ) + Complex.I * (w x : ℂ)
  let F : ℝ → ℂ := fun x ↦ P x * Complex.exp (-Complex.I * (x : ℂ))
  have hd (k : ℕ) (hk : k < 4) (x : ℝ) :
      HasDerivAt (fun y ↦ ((iteratedDeriv k w y : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) w x : ℝ) : ℂ) x := by
    have hdk := (hw.differentiable_iteratedDeriv k (Nat.cast_lt.mpr hk) x).hasDerivAt
    rw [← iteratedDeriv_succ] at hdk
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdk
  have hderiv (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) (2 * Real.pi)) :
      HasDerivAt F (((w x + 2 * iteratedDeriv 2 w x + iteratedDeriv 4 w x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ))) x := by
    have h0 : HasDerivAt (fun y ↦ (w y : ℂ)) ((iteratedDeriv 1 w x : ℝ) : ℂ) x := by
      simpa using hd 0 (by omega) x
    have hP : HasDerivAt P (((iteratedDeriv 4 w x : ℝ) : ℂ) +
        Complex.I * ((iteratedDeriv 3 w x : ℝ) : ℂ) +
        ((iteratedDeriv 2 w x : ℝ) : ℂ) + Complex.I * ((iteratedDeriv 1 w x : ℝ) : ℂ)) x :=
      (((hd 3 (by omega) x).fun_add ((hd 2 (by omega) x).const_mul Complex.I)).fun_add
        (hd 1 (by omega) x)).fun_add (h0.const_mul Complex.I)
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-Complex.I * (y : ℂ)))
        (-Complex.I * Complex.exp (-Complex.I * (x : ℂ))) x := by
      simpa using hasDerivAt_exp_I_int_mul 1 (-1) x
    refine (hP.fun_mul hexp).congr_deriv ?_
    dsimp only [P]; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (-((iteratedDeriv 2 w x : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) -
        (w x : ℂ) * Complex.exp (-Complex.I * (x : ℂ))) * hI2
  have hcont : Continuous (fun x : ℝ ↦
      ((w x + 2 * iteratedDeriv 2 w x + iteratedDeriv 4 w x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ))) :=
    (Complex.continuous_ofReal.comp ((hw.continuous.add
      (continuous_const.mul (hw.continuous_iteratedDeriv 2 (by norm_num)))).add
      (hw.continuous_iteratedDeriv 4 (by norm_num)))).mul
      (by simpa using (contDiff_exp_I_int_mul 1 (-1) 0).continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hp (k : ℕ) : iteratedDeriv k w (2 * Real.pi) = iteratedDeriv k w 0 := by
    simpa using periodic_iteratedDeriv hper k 0
  have hPper : P (2 * Real.pi) = P 0 := by
    dsimp only [P]; rw [hp 3, hp 2, hp 1, show w (2 * Real.pi) = w 0 by simpa using hper 0]
  have hexpper : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
      ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  dsimp only [F]; rw [hPper, hexpper]; simp

/-- Global blown-up real Ginzburg--Landau modulation equation on smooth complex envelopes `A`. -/
def IsRealGLModulation (μbar inv_r_dr : ℝ → ℝ) (A : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry A) ∧
    ∀ xbar tbar, deriv (fun s ↦ A xbar s) tbar =
      4 * iteratedDeriv 2 (fun y ↦ A y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A xbar tbar -
        3 * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ)

/-- Unfolding equivalence for `IsRealGLModulation`. -/
@[simp, grind =] theorem isRealGLModulation_iff (μbar inv_r_dr : ℝ → ℝ) (A : ℝ → ℝ → ℂ) :
    IsRealGLModulation μbar inv_r_dr A ↔
      ContDiff ℝ ∞ (Function.uncurry A) ∧
        ∀ xbar tbar, deriv (fun s ↦ A xbar s) tbar =
          4 * iteratedDeriv 2 (fun y ↦ A y tbar) xbar +
            ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A xbar tbar -
            3 * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ) := Iff.rfl

/-- Static specialization `(μ̄ ≡ 1, r⁻¹ ∂_{t̄} r ≡ 0)` of `IsRealGLModulation` recovers the static
real Ginzburg--Landau equation. -/
theorem isRealGLModulation_static_iff (A : ℝ → ℝ → ℂ) :
    IsRealGLModulation (fun _ ↦ 1) (fun _ ↦ 0) A ↔
      ContDiff ℝ ∞ (Function.uncurry A) ∧
        ∀ X T, deriv (fun s ↦ A X s) T =
          4 * iteratedDeriv 2 (fun y ↦ A y T) X + A X T -
            3 * A X T * (Complex.normSq (A X T) : ℂ) := by simp [IsRealGLModulation]

private lemma harmonicMode_one_cube (c : ℂ) (x : ℝ) :
    (harmonicMode c 1 x) ^ 3 =
      harmonicMode (c ^ 3) 3 x + harmonicMode (3 * c * (Complex.normSq c : ℂ)) 1 x := by
  let e : ℂ := Complex.exp (Complex.I * (x : ℂ))
  let z : ℂ := c * e
  have he3 : (c * e) ^ 3 = c ^ 3 * Complex.exp (Complex.I * ((3 : ℤ) : ℂ) * (x : ℂ)) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hnorm_z : Complex.normSq z = Complex.normSq c := by
    rw [map_mul, Complex.normSq_eq_norm_sq e, Complex.norm_exp_I_mul_ofReal]; simp
  have hcube : (2 * z.re) ^ 3 = 2 * (z ^ 3).re + 2 * (3 * z * (Complex.normSq z : ℂ)).re := by
    simp [Complex.normSq_apply, pow_three]; ring
  simpa [harmonicMode, z, e, he3, hnorm_z, mul_assoc, mul_left_comm, mul_comm] using hcube

private lemma ofReal_harmonicMode (c : ℂ) (k : ℤ) (x : ℝ) :
    (harmonicMode c k x : ℂ) =
      c * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
        starRingEnd ℂ c * Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by
  have hre (w : ℂ) : ((2 * w.re : ℝ) : ℂ) = w + starRingEnd ℂ w :=
    Complex.ext (by simp; ring) (by simp)
  rw [harmonicMode, hre, map_mul, ← Complex.exp_conj]; congr 2; simp [mul_assoc]

private lemma matchingRHS_sh_order2_eq {μbar inv_r_dr : ℝ → ℝ} {A A₁ : ℝ → ℝ → ℂ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁))
    {ψ nonlinTerm : ℕ → TwoScaleField 1 1 1} (hψ0 : ψ 0 = shNeutralField A)
    (hψ1 : ψ 1 = shNeutralField A₁)
    (hN2 : ∀ x t xbar tbar, nonlinTerm 2 x t xbar tbar 0 =
      μbar tbar * ψ 0 x t xbar tbar 0 - (ψ 0 x t xbar tbar 0) ^ 3)
    (x t xbar tbar : ℝ) :
    matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
        (coord1 x) t (coord1 xbar) tbar 0 =
      harmonicMode (-deriv (fun s ↦ A xbar s) tbar +
        4 * iteratedDeriv 2 (fun y ↦ A y tbar) xbar +
        ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A xbar tbar -
        3 * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ)) 1 x +
      harmonicMode (-(A xbar tbar ^ 3)) 3 x := by
  have hd_tbar : DifferentiableAt ℝ (fun s ↦ A xbar s) tbar :=
    ((hA.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) tbar
  have hdt_hd : HasDerivAt (fun s ↦ shNeutralField A (coord1 x) t (coord1 xbar) s 0)
      (harmonicMode (deriv (fun s ↦ A xbar s) tbar) 1 x) tbar := by
    have h1 := (harmonicCLM 1 x).hasFDerivAt.comp_hasDerivAt tbar hd_tbar.hasDerivAt
    have hfn : (fun s ↦ shNeutralField A (coord1 x) t (coord1 xbar) s 0) =
        fun s ↦ harmonicCLM 1 x (A xbar s) :=
      funext fun s ↦ by rw [shNeutralField_eq_harmonicMode, harmonicCLM_apply]; simp
    rw [hfn]; exact h1
  have hd_vec : deriv (fun s ↦ shNeutralField A (coord1 x) t (coord1 xbar) s) tbar 0 =
      harmonicMode (deriv (fun s ↦ A xbar s) tbar) 1 x := by
    have hpi : HasDerivAt (fun s ↦ shNeutralField A (coord1 x) t (coord1 xbar) s)
        (fun _ : Fin 1 ↦ harmonicMode (deriv (fun s ↦ A xbar s) tbar) 1 x) tbar :=
      hasDerivAt_pi.mpr fun i ↦ by rw [Fin.eq_zero i]; exact hdt_hd
    exact congrFun hpi.deriv 0
  have hA₁_diff : ∀ s, Differentiable ℝ (fun xb ↦ A₁ xb s) :=
    fun s ↦ (hA₁.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hA_c2 : ∀ s, ContDiff ℝ 2 (fun xb ↦ A xb s) :=
    fun s ↦ (hA.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  rw [matchingRHS_beta _ _ (by omega), show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_insert,
    Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_singleton, hψ0, hψ1,
    hN2]
  rw [hd_vec, multiScaleDiffOp_one_shNeutralField hA₁_diff,
    multiScaleDiffOp_two_shNeutralField hA_c2, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply,
    zero_add, shNeutralField_eq_harmonicMode, coord1_apply, coord1_apply, harmonicMode_one_cube]
  have hre_add (z₁ z₂ : ℂ) (k : ℤ) :
      harmonicMode (z₁ + z₂) k x = harmonicMode z₁ k x + harmonicMode z₂ k x := by
    simp [harmonicMode, add_mul]; ring
  have hre_sub (z₁ z₂ : ℂ) (k : ℤ) :
      harmonicMode (z₁ - z₂) k x = harmonicMode z₁ k x - harmonicMode z₂ k x := by
    simp [harmonicMode, sub_mul]; ring
  have hre_neg (z : ℂ) (k : ℤ) : harmonicMode (-z) k x = -harmonicMode z k x := by
    simp [harmonicMode]; ring
  have hre_real (r : ℝ) (z : ℂ) (k : ℤ) :
      harmonicMode ((r : ℂ) * z) k x = r * harmonicMode z k x := by
    simp [harmonicMode, mul_assoc]; ring
  rw [hre_sub, hre_add, hre_add, hre_neg, hre_neg, hre_real]
  ring

/-- For the blown-up Swift--Hohenberg matching hierarchy (`β = 2`), both the Fredholm integral
solvability condition at `ν = 2` and the existence of a fast-time-stationary `2π`-periodic `C^4`
solution `ψ₂` at `ν = 2` hold if and only if `A` satisfies `IsRealGLModulation μbar inv_r_dr A`. -/
theorem thm_modulation_equations_sh {μbar inv_r_dr : ℝ → ℝ} {A A₁ : ℝ → ℝ → ℂ}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (hA₁ : ContDiff ℝ ∞ (Function.uncurry A₁))
    {ψ nonlinTerm : ℕ → TwoScaleField 1 1 1} (hψ0 : ψ 0 = shNeutralField A)
    (hψ1 : ψ 1 = shNeutralField A₁)
    (hN2 : ∀ x t xbar tbar, nonlinTerm 2 x t xbar tbar 0 =
      μbar tbar * ψ 0 x t xbar tbar 0 - (ψ 0 x t xbar tbar 0) ^ 3) :
    ((∀ t xbar tbar,
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
              (coord1 x) t (coord1 xbar) tbar 0 : ℂ) *
            Complex.exp (-Complex.I * (x : ℂ)) = 0) ↔
      IsRealGLModulation μbar inv_r_dr A) ∧
    ((∃ ψ₂ : TwoScaleField 1 1 1,
        (∀ x t xbar tbar, ψ₂ x t xbar tbar = ψ₂ x 0 xbar tbar) ∧
        (∀ t xbar tbar,
          ContDiff ℝ 4 (fun x : ℝ ↦ ψ₂ (coord1 x) t xbar tbar 0) ∧
          Function.Periodic (fun x : ℝ ↦ ψ₂ (coord1 x) t xbar tbar 0) (2 * Real.pi)) ∧
        ∀ x t xbar tbar,
          matchingLHS 0 swiftHohenbergDiffOp le_rfl ψ₂ x t xbar tbar =
            matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
              x t xbar tbar) ↔
      IsRealGLModulation μbar inv_r_dr A) := by
  let G (xbar tbar : ℝ) : ℂ := -deriv (fun s ↦ A xbar s) tbar +
    4 * iteratedDeriv 2 (fun y ↦ A y tbar) xbar +
    ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A xbar tbar -
    3 * A xbar tbar * (Complex.normSq (A xbar tbar) : ℂ)
  have hint_eq (t xbar tbar : ℝ) :
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
            (coord1 x) t (coord1 xbar) tbar 0 : ℂ) *
          Complex.exp (-Complex.I * (x : ℂ)) = (2 * Real.pi : ℂ) * G xbar tbar := by
    let c : ℤ → ℂ := fun k ↦ if k = 1 then G xbar tbar else if k = -1 then starRingEnd ℂ
      (G xbar tbar) else if k = 3 then -(A xbar tbar ^ 3) else if k = -3 then
      starRingEnd ℂ (-(A xbar tbar ^ 3)) else 0
    have hsum (x : ℝ) : (matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
        (coord1 x) t (coord1 xbar) tbar 0 : ℂ) =
        ∑ k ∈ ({1, -1, 3, -3} : Finset ℤ), c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
      rw [matchingRHS_sh_order2_eq hA hA₁ hψ0 hψ1 hN2, Complex.ofReal_add,
        ofReal_harmonicMode (G xbar tbar) 1 x, ofReal_harmonicMode (-(A xbar tbar ^ 3)) 3 x]
      simp only [c, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg,
        Int.reduceEq, not_false_eq_true, or_self, Finset.sum_singleton, ↓reduceIte]; ring
    simp_rw [hsum]
    simpa [c] using integral_fourier_sum_mul_exp_neg_I ({1, -1, 3, -3} : Finset ℤ) c
  have hpart1 : (∀ t xbar tbar,
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (matchingRHS swiftHohenbergDiffOp le_rfl 2 (inv_r_dr tbar) ψ nonlinTerm 2
            (coord1 x) t (coord1 xbar) tbar 0 : ℂ) *
          Complex.exp (-Complex.I * (x : ℂ)) = 0) ↔
      IsRealGLModulation μbar inv_r_dr A := by
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hmul_zero (z : ℂ) : (2 * (Real.pi : ℂ)) * z = 0 ↔ z = 0 :=
      ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hpi, fun h ↦ by rw [h, mul_zero]⟩
    simp_rw [hint_eq, hmul_zero]
    refine ⟨fun h ↦ ⟨hA, fun xbar tbar ↦ ?_⟩, fun h _ xbar tbar ↦ ?_⟩
    · have h0 := h 0 xbar tbar; dsimp only [G] at h0; linear_combination -h0
    · dsimp only [G]; rw [h.2 xbar tbar]; ring
  refine ⟨hpart1, ⟨?_, ?_⟩⟩
  · rintro ⟨ψ₂, hstat, hreg, hmatch⟩
    refine hpart1.mp fun t xbar tbar ↦ ?_
    let w : ℝ → ℝ := fun x ↦ ψ₂ (coord1 x) 0 (coord1 xbar) tbar 0
    have hlhs (x : ℝ) : matchingLHS 0 swiftHohenbergDiffOp le_rfl ψ₂
        (coord1 x) t (coord1 xbar) tbar 0 = w x + 2 * iteratedDeriv 2 w x + iteratedDeriv 4 w x :=
      by have hdt : deriv (fun τ ↦ ψ₂ (coord1 x) τ (coord1 xbar) tbar) t = 0 := by
           rw [funext fun τ ↦ hstat (coord1 x) τ (coord1 xbar) tbar]; exact deriv_const t _
         have hw_eq : (fun y : TauCeti.CoordinateSpace 1 ↦ ψ₂ y t (coord1 xbar) tbar) =
             fun y _ ↦ w (y 0) := by ext y i; rw [Fin.eq_zero i, hstat]; dsimp only [w]; simp
         rw [matchingLHS_def, hdt, Matrix.zero_mulVec, sub_zero, zero_sub, multiScaleDiffOp_zero,
           hw_eq, Pi.neg_apply, swiftHohenbergDiffOp_apply_eq, neg_neg]
    simp_rw [← fun x ↦ congrFun (hmatch (coord1 x) t (coord1 xbar) tbar) 0, hlhs]
    exact integral_shOp_mul_exp_neg_I_eq_zero (hreg 0 (coord1 xbar) tbar).1
      (hreg 0 (coord1 xbar) tbar).2
  · intro hGL
    refine ⟨fun x _ xbar tbar _ ↦ -(1 / 64 : ℝ) * harmonicMode (A (xbar 0) tbar ^ 3) 3 (x 0),
      fun _ _ _ _ ↦ rfl, fun _ xbar tbar ↦ ⟨?_, ?_⟩, fun x t xbar tbar ↦ ?_⟩
    · change ContDiff ℝ 4 (fun x : ℝ ↦ -(1 / 64 : ℝ) *
        (((2 : ℝ) • Complex.reCLM) (A (xbar 0) tbar ^ 3 *
          Complex.exp (Complex.I * ((3 : ℤ) : ℂ) * (x : ℂ)))))
      exact contDiff_const.mul ((((2 : ℝ) • Complex.reCLM).contDiff).comp
        (contDiff_exp_I_int_mul _ 3 4))
    · intro x; dsimp only [harmonicMode, coord1_apply]
      rw [show Complex.I * ((3 : ℤ) : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * ((3 : ℤ) : ℂ) * (x : ℂ) + (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    · ext j; rw [Fin.eq_zero j]
      have hG0 : -deriv (fun s ↦ A (xbar 0) s) tbar +
          4 * iteratedDeriv 2 (fun y ↦ A y tbar) (xbar 0) +
          ((μbar tbar - inv_r_dr tbar : ℝ) : ℂ) * A (xbar 0) tbar -
          3 * A (xbar 0) tbar * (Complex.normSq (A (xbar 0) tbar) : ℂ) = 0 := by
        rw [hGL.2 (xbar 0) tbar]; ring
      let ψ₂fn : TwoScaleField 1 1 1 := fun x _ xbar tbar _ ↦
        -(1 / 64 : ℝ) * harmonicMode (A (xbar 0) tbar ^ 3) 3 (x 0)
      have hdt : deriv (fun τ ↦ ψ₂fn (coord1 (x 0)) τ (coord1 (xbar 0)) tbar) t = 0 :=
        deriv_const t _
      change matchingLHS 0 swiftHohenbergDiffOp le_rfl ψ₂fn x t xbar tbar 0 = _
      rw [← coord1_eq_self x, ← coord1_eq_self xbar,
        matchingRHS_sh_order2_eq hA hA₁ hψ0 hψ1 hN2, hG0,
        show harmonicMode 0 1 (x 0) = 0 by simp [harmonicMode], zero_add, matchingLHS_def,
        hdt, Matrix.zero_mulVec, sub_zero, zero_sub, multiScaleDiffOp_zero, Pi.neg_apply]
      have hop : swiftHohenbergDiffOp.apply
          (fun y _ ↦ -(1 / 64 : ℝ) * harmonicMode (A ((coord1 (xbar 0)) 0) tbar ^ 3) 3 (y 0))
          (coord1 (x 0)) 0 =
          -(1 / 64 : ℝ) * (-64 * harmonicMode (A (xbar 0) tbar ^ 3) 3 (x 0)) := by
        have hfn : (fun (y : TauCeti.CoordinateSpace 1) (_ : Fin 1) ↦
            -(1 / 64 : ℝ) * harmonicMode (A ((coord1 (xbar 0)) 0) tbar ^ 3) 3 (y 0)) =
            (-(1 / 64 : ℝ)) • (fun (y : TauCeti.CoordinateSpace 1) (_ : Fin 1) ↦
              harmonicMode (A (xbar 0) tbar ^ 3) 3 (y 0)) :=
          funext fun y ↦ funext fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul]
        rw [hfn]
        exact (congrFun (swiftHohenbergDiffOp.apply_smul (-(1 / 64 : ℝ))
          (fun y _ ↦ harmonicMode (A (xbar 0) tbar ^ 3) 3 (y 0)) (coord1 (x 0))) 0).trans
          (congrArg (-(1 / 64 : ℝ) * ·)
            (swiftHohenbergDiffOp_harmonicMode_three (A (xbar 0) tbar ^ 3) (x 0)))
      dsimp only [ψ₂fn]; rw [hop]; simp [harmonicMode]; ring

/-! ### Chart Equations (`K₁`, `K₂`, `K₃`), Autonomous `K₁` Dynamics, and Spectral Gap -/

/-- Entry chart `K₁` (`μ̄ = -1`, `β = 2`) specialization of the dynamic real Ginzburg--Landau
modulation equation and drift coefficient. -/
theorem realGL_chartK1 {r₀ ε₀ : ℝ} (hr₀ : 0 < r₀) {A₁ : ℝ → ℝ → ℂ}
    (hGL : IsRealGLModulation (fun _ ↦ -1)
      (fun t₁ ↦ (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁) A₁)
    (x₁ : ℝ) {t₁ : ℝ} (hpos : 0 < 2 - 4 * ε₀ * t₁) :
    ((-1 : ℝ) - (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁ = chartK1DriftCoeff 2 ε₀ t₁ ∧
      chartK1DriftCoeff 2 ε₀ t₁ = -1 + eps1Sol 2 ε₀ t₁ / 2) ∧
    deriv (fun s ↦ A₁ x₁ s) t₁ =
      4 * iteratedDeriv 2 (fun y ↦ A₁ y t₁) x₁ +
        ((-1 + eps1Sol 2 ε₀ t₁ / 2 : ℝ) : ℂ) * A₁ x₁ t₁ -
        3 * A₁ x₁ t₁ * (Complex.normSq (A₁ x₁ t₁) : ℂ) := by
  have hpos' : 0 < 2 - (2 + (2 : ℕ) : ℝ) * ε₀ * t₁ := by push_cast; linarith
  have hdr : (-1 : ℝ) - (r1Sol 2 r₀ ε₀ t₁)⁻¹ * deriv (r1Sol 2 r₀ ε₀) t₁ =
      -1 + eps1Sol 2 ε₀ t₁ / 2 := by
    rw [(hasDerivAt_r1Sol 2 r₀ ε₀ t₁ hpos').deriv, chartK1DriftCoeff_eq 2 hr₀ hpos']
    rfl
  exact ⟨⟨hdr, rfl⟩, (hGL.2 x₁ t₁).trans (by rw [hdr])⟩

/-- Rescaling chart `K₂` (`ε̄ = 1`, `ṙ₂ = 0`) specialization of the dynamic real Ginzburg--Landau
modulation equation. -/
theorem realGL_chartK2 (μ₀ : ℝ) (A₂ : ℝ → ℝ → ℂ) :
    IsRealGLModulation (mu2Sol μ₀) (fun _ ↦ 0) A₂ ↔
      ContDiff ℝ ∞ (Function.uncurry A₂) ∧
        ∀ x₂ t₂, deriv (fun s ↦ A₂ x₂ s) t₂ =
          4 * iteratedDeriv 2 (fun y ↦ A₂ y t₂) x₂ +
            (chartK2DriftCoeff μ₀ t₂ : ℂ) * A₂ x₂ t₂ -
            3 * A₂ x₂ t₂ * (Complex.normSq (A₂ x₂ t₂) : ℂ) := by
  simp [IsRealGLModulation]

/-- Exit chart `K₃` (`μ̄ = 1`, `β = 2`) specialization of the dynamic real Ginzburg--Landau
modulation equation and drift coefficient. -/
theorem realGL_chartK3 {r₀ ε₀ : ℝ} (hr₀ : 0 < r₀) {A₃ : ℝ → ℝ → ℂ}
    (hGL : IsRealGLModulation (fun _ ↦ 1)
      (fun t₃ ↦ (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃) A₃)
    (x₃ : ℝ) {t₃ : ℝ} (hpos : 0 < 2 + 4 * ε₀ * t₃) :
    ((1 : ℝ) - (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃ = chartK3DriftCoeff 2 ε₀ t₃ ∧
      chartK3DriftCoeff 2 ε₀ t₃ = 1 - eps3Sol 2 ε₀ t₃ / 2) ∧
    deriv (fun s ↦ A₃ x₃ s) t₃ =
      4 * iteratedDeriv 2 (fun y ↦ A₃ y t₃) x₃ +
        ((1 - eps3Sol 2 ε₀ t₃ / 2 : ℝ) : ℂ) * A₃ x₃ t₃ -
        3 * A₃ x₃ t₃ * (Complex.normSq (A₃ x₃ t₃) : ℂ) := by
  have hpos' : 0 < 2 + (2 + (2 : ℕ) : ℝ) * ε₀ * t₃ := by push_cast; linarith
  have hdr : (1 : ℝ) - (r3Sol 2 r₀ ε₀ t₃)⁻¹ * deriv (r3Sol 2 r₀ ε₀) t₃ =
      1 - eps3Sol 2 ε₀ t₃ / 2 := by
    rw [(hasDerivAt_r3Sol 2 r₀ ε₀ t₃ hpos').deriv, chartK3DriftCoeff_eq 2 hr₀ hpos']
    rfl
  exact ⟨⟨hdr, rfl⟩, (hGL.2 x₃ t₃).trans (by rw [hdr])⟩

/-- Autonomous chart `K₁` Swift--Hohenberg modulation system (`β = 2`). -/
def IsAutonomousChartK1SH (J : Set ℝ) (A₁ : ℝ → ℝ → ℂ) (r₁ ε₁ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry A₁) ∧
    (∀ x₁, ∀ t₁ ∈ J, deriv (fun s ↦ A₁ x₁ s) t₁ =
      4 * iteratedDeriv 2 (fun y ↦ A₁ y t₁) x₁ + ((-1 + ε₁ t₁ / 2 : ℝ) : ℂ) * A₁ x₁ t₁ -
        3 * A₁ x₁ t₁ * (Complex.normSq (A₁ x₁ t₁) : ℂ)) ∧
    (∀ t₁ ∈ J, HasDerivAt r₁ (-(1 / 2 : ℝ) * r₁ t₁ * ε₁ t₁) t₁) ∧
    ∀ t₁ ∈ J, HasDerivAt ε₁ (2 * (ε₁ t₁) ^ 2) t₁

/-- Equivalence on an open convex interval `J ∋ 0` between `IsAutonomousChartK1SH` and the
non-autonomous chart `K₁` real Ginzburg--Landau equation coupled with `(r1Sol 2, eps1Sol 2)`. -/
theorem isAutonomousChartK1SH_iff {r₀ ε₀ : ℝ} {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J) (hpos : ∀ t₁ ∈ J, 0 < 2 - 4 * ε₀ * t₁)
    (A₁ : ℝ → ℝ → ℂ) (r₁ ε₁ : ℝ → ℝ) :
    (IsAutonomousChartK1SH J A₁ r₁ ε₁ ∧ r₁ 0 = r₀ ∧ ε₁ 0 = ε₀) ↔
      ContDiff ℝ ∞ (Function.uncurry A₁) ∧
        (∀ x₁, ∀ t₁ ∈ J, deriv (fun s ↦ A₁ x₁ s) t₁ =
          4 * iteratedDeriv 2 (fun y ↦ A₁ y t₁) x₁ + (chartK1DriftCoeff 2 ε₀ t₁ : ℂ) * A₁ x₁ t₁ -
            3 * A₁ x₁ t₁ * (Complex.normSq (A₁ x₁ t₁) : ℂ)) ∧
        ∀ t₁ ∈ J, r₁ t₁ = r1Sol 2 r₀ ε₀ t₁ ∧ ε₁ t₁ = eps1Sol 2 ε₀ t₁ := by
  have hpos' : ∀ t₁ ∈ J, 0 < 2 - (2 + (2 : ℕ) : ℝ) * ε₀ * t₁ :=
    fun t₁ ht₁ ↦ by push_cast; linarith [hpos t₁ ht₁]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hAs, hAeq, hr, hε⟩, hr0, hε0⟩
    have hsol := r1Sol_eps1Sol_unique (β := 2) hJ h0 hpos' hr0 hε0 hr fun t₁ ht₁ ↦
      (hε t₁ ht₁).congr_deriv (by norm_num)
    exact ⟨hAs, fun x₁ t₁ ht₁ ↦ by rw [hAeq x₁ t₁ ht₁, (hsol t₁ ht₁).2, chartK1DriftCoeff_apply],
      hsol⟩
  · rintro ⟨hAs, hAeq, hsol⟩
    refine ⟨⟨hAs, fun x₁ t₁ ht₁ ↦ by rw [hAeq x₁ t₁ ht₁, (hsol t₁ ht₁).2, chartK1DriftCoeff_apply],
      fun t₁ ht₁ ↦ ?_, fun t₁ ht₁ ↦ ?_⟩,
      (hsol 0 h0).1.trans (r1Sol_zero 2 r₀ ε₀), (hsol 0 h0).2.trans (eps1Sol_zero 2 ε₀)⟩
    · rw [(hsol t₁ ht₁).1, (hsol t₁ ht₁).2]
      exact (hasDerivAt_r1Sol 2 r₀ ε₀ t₁ (hpos' t₁ ht₁)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hJ_open.mem_nhds ht₁) fun s hs ↦ (hsol s hs).1)
    · rw [(hsol t₁ ht₁).2]
      exact ((hasDerivAt_eps1Sol 2 ε₀ t₁ (hpos' t₁ ht₁)).congr_deriv
        (by norm_num)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hJ_open.mem_nhds ht₁) fun s hs ↦ (hsol s hs).2)

/-- Jacobian matrix of `(ṙ₁, ε̇₁) = (-(1/2) r₁ ε₁, 2 ε₁^2)` along the trivial steady-state branch
`{A₁ = 0, ε₁ = 0, r₁ = r₀}`. -/
noncomputable def chartK1ParamJacobian (r₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -(1 / 2 : ℝ) * r₀], ![0, 0]]

/-- Continuous essential spectrum curve `λ_{A₁}(ξ) = -1 - 4 ξ^2` along `{A₁ = 0, ε₁ = 0}` in
chart `K₁`. -/
noncomputable def shChartK1Dispersion (ξ : ℝ) : ℝ := -1 - 4 * ξ ^ 2

/-- Uniform spectral gap bound `λ_{A₁}(ξ) ≤ -1` for all `ξ ∈ ℝ`. -/
theorem shChartK1Dispersion_le_neg_one (ξ : ℝ) : shChartK1Dispersion ξ ≤ -1 := by
  rw [shChartK1Dispersion]; nlinarith [sq_nonneg ξ]

/-- Hyperbolicity and spectral gap along `{A₁ = 0, ε₁ = 0, r₁ = r₀}` in chart `K₁`: `(0, r₀, 0)`
solves the autonomous chart `K₁` system, the `(r₁, ε₁)` linearization has double zero eigenvalue
(`charpoly = X^2`), and the linearized `A₁` operator `4 ∂_{x₁}^2 - 1` has plane-wave spectrum
`shChartK1Dispersion ξ = -1 - 4 ξ^2 ≤ -1 < 0`. -/
theorem chartK1_trivialBranch_spectralGap (r₀ : ℝ) :
    IsAutonomousChartK1SH Set.univ (fun _ _ ↦ 0) (fun _ ↦ r₀) (fun _ ↦ 0) ∧
      HasFDerivAt (fun p : ℝ × ℝ ↦ (-(1 / 2 : ℝ) * p.1 * p.2, 2 * p.2 ^ 2))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((-(1 / 2 : ℝ) * r₀, (0 : ℝ)))) (r₀, 0) ∧
      (chartK1ParamJacobian r₀).charpoly = Polynomial.X ^ 2 ∧
      ∀ ξ x₁ : ℝ,
        4 * iteratedDeriv 2 (fun y : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) x₁ -
            Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) =
          (shChartK1Dispersion ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) := by
  refine ⟨⟨contDiff_const, fun _ _ _ ↦ by simp, fun t _ ↦ by simpa using hasDerivAt_const t r₀,
    fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩, ?_, ?_, fun ξ x₁ ↦ ?_⟩
  · have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * p.1 * p.2)
        ((-(1 / 2 : ℝ) * r₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, 0) := by
      simpa using (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, 0))).const_mul
        (-(1 / 2 : ℝ))).fun_mul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, 0))))
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.2 ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (r₀, 0) := by
      have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (r₀, 0) := by
        simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, 0))).fun_mul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, 0)))
      simpa [sq] using hsq.const_mul 2
    refine (h1.prodMk h2).congr_fderiv ?_; ext <;> simp [mul_comm]
  · ext k; rw [Matrix.charpoly, Matrix.det_fin_two]; simp [chartK1ParamJacobian, sq]
  · have hd1 (y : ℝ) : HasDerivAt (fun z : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)))
        (Complex.I * (ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) y := by
      have hphase : HasDerivAt (fun z : ℝ ↦ Complex.I * (ξ : ℂ) * (z : ℂ))
          (Complex.I * (ξ : ℂ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (ξ : ℂ))
      exact ((Complex.hasDerivAt_exp _).comp y hphase).congr_deriv (by ring)
    have hd2 : deriv (fun y : ℝ ↦ Complex.I * (ξ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) x₁ =
        -(ξ : ℂ) ^ 2 * Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) :=
      (((hd1 x₁).const_mul (Complex.I * (ξ : ℂ))).congr_deriv (by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (ξ : ℂ) ^ 2 * Complex.exp (Complex.I * (ξ : ℂ) * (x₁ : ℂ)) * hI2)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun y ↦ (hd1 y).deriv, hd2,
      shChartK1Dispersion]
    push_cast; ring

/-- Non-vacuity witness: an explicit smooth spatially non-constant modulation profile `A` and
radius `r(t̄) = e^{-t̄}` (`r > 0`, `r' ≠ 0`) simultaneously satisfying `IsRealGLModulation`, the
Swift--Hohenberg cubic nonlinear matching terms, `2π`-periodic `C^4` regularity of `ψ 2`, and all
matching equations `SolvesMatchingEqn` for `ν ∈ {0, 1, 2}`. -/
theorem exists_nonzero_swiftHohenberg_hierarchy :
    ∃ (μbar r inv_r_dr : ℝ → ℝ) (A : ℝ → ℝ → ℂ) (ψ nonlinTerm : ℕ → TwoScaleField 1 1 1),
      A 0 0 ≠ 0 ∧ iteratedDeriv 2 (fun y ↦ A y 0) 0 ≠ 0 ∧
      (∀ tbar, 0 < r tbar ∧ deriv r tbar ≠ 0 ∧ (r tbar)⁻¹ * deriv r tbar = inv_r_dr tbar) ∧
      ψ 0 = shNeutralField A ∧ ψ 1 = shNeutralField 0 ∧ nonlinTerm 1 = 0 ∧
      (∀ x t xbar tbar, nonlinTerm 2 x t xbar tbar 0 =
        μbar tbar * ψ 0 x t xbar tbar 0 - (ψ 0 x t xbar tbar 0) ^ 3) ∧
      (∀ x t xbar tbar, ψ 2 x t xbar tbar = ψ 2 x 0 xbar tbar) ∧
      (∀ t xbar tbar, ContDiff ℝ 4 (fun x : ℝ ↦ ψ 2 (coord1 x) t xbar tbar 0) ∧
        Function.Periodic (fun x : ℝ ↦ ψ 2 (coord1 x) t xbar tbar 0) (2 * Real.pi)) ∧
      IsRealGLModulation μbar inv_r_dr A ∧
      ∀ ν ≤ 2, SolvesMatchingEqn 0 swiftHohenbergDiffOp le_rfl 2 inv_r_dr ψ nonlinTerm ν := by
  let c₀ : ℂ := ((Real.sqrt (1 / 3 : ℝ) : ℝ) : ℂ)
  let A : ℝ → ℝ → ℂ := fun xbar _ ↦ c₀ * Complex.exp (Complex.I * ((xbar : ℂ) / 2))
  let μbar : ℝ → ℝ := fun _ ↦ 1
  let r : ℝ → ℝ := fun tbar ↦ Real.exp (-tbar)
  let inv_r_dr : ℝ → ℝ := fun _ ↦ -1
  let nonlinTerm : ℕ → TwoScaleField 1 1 1 := fun ν x t xbar tbar ↦
    if ν = 2 then fun _ ↦ μbar tbar * shNeutralField A x t xbar tbar 0 -
      (shNeutralField A x t xbar tbar 0) ^ 3 else 0
  have hc₀_ne : c₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hA_smooth : ContDiff ℝ ∞ (Function.uncurry A) :=
    contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).div_const 2)))
  have hA_d1 (y tbar : ℝ) : HasDerivAt (fun z ↦ A z tbar) (Complex.I / 2 * A y tbar) y := by
    have hp : HasDerivAt (fun z : ℝ ↦ Complex.I * ((z : ℂ) / 2)) (Complex.I / 2) y :=
      (((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).div_const (2 : ℂ)).const_mul
        Complex.I).congr_deriv (by simp; ring)
    exact (((Complex.hasDerivAt_exp _).comp y hp).const_mul c₀).congr_deriv (by dsimp [A]; ring)
  have hA_d2 (y tbar : ℝ) : iteratedDeriv 2 (fun z ↦ A z tbar) y = -(1 / 4 : ℂ) * A y tbar := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun z ↦ (hA_d1 z tbar).deriv,
      ((hA_d1 y tbar).const_mul (Complex.I / 2)).deriv]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 4 : ℂ) * A y tbar * hI2
  have hA00 : A 0 0 ≠ 0 := by simpa [A] using hc₀_ne
  have hGL : IsRealGLModulation μbar inv_r_dr A := by
    refine ⟨hA_smooth, fun xbar tbar ↦ ?_⟩
    have hnorm : Complex.normSq (A xbar tbar) = 1 / 3 := by
      dsimp only [A, c₀]
      have hexp_eq : Complex.I * ((xbar : ℂ) / 2) = Complex.I * ((xbar / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num),
        hexp_eq, Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_I_mul_ofReal]
      norm_num
    have hdt : deriv (fun s ↦ A xbar s) tbar = 0 := deriv_const tbar (A xbar 0)
    rw [hdt, hA_d2 xbar tbar, hnorm]
    dsimp only [μbar, inv_r_dr]; push_cast; ring
  obtain ⟨ψ₂, hψ₂_stat, hψ₂_reg, h2_base⟩ := (thm_modulation_equations_sh hA_smooth contDiff_const
    (ψ := fun ν ↦ if ν = 0 then shNeutralField A else shNeutralField 0)
    (nonlinTerm := nonlinTerm) rfl rfl fun _ _ _ _ ↦ rfl).2.mpr hGL
  let ψ : ℕ → TwoScaleField 1 1 1 := fun ν ↦
    if ν = 0 then shNeutralField A else if ν = 1 then shNeutralField 0 else ψ₂
  have hr_prop (tbar : ℝ) :
      0 < r tbar ∧ deriv r tbar ≠ 0 ∧ (r tbar)⁻¹ * deriv r tbar = inv_r_dr tbar := by
    have hdr : deriv r tbar = -Real.exp (-tbar) := by
      simpa [r, Function.comp_def] using
        ((Real.hasDerivAt_exp (-tbar)).comp tbar (hasDerivAt_neg tbar)).deriv
    exact ⟨Real.exp_pos _, by rw [hdr]; exact neg_ne_zero.mpr (Real.exp_ne_zero _),
      by rw [hdr]; dsimp [r, inv_r_dr]; field_simp [Real.exp_ne_zero (-tbar)]⟩
  have h0 := solvesMatchingEqn_sh_order0 A inv_r_dr ψ nonlinTerm rfl
  have h1 := (solvesMatchingEqn_sh_order1 0 (fun tbar y ↦ (hA_d1 y tbar).differentiableAt)
    inv_r_dr ψ nonlinTerm rfl rfl rfl).2
  have h2 : SolvesMatchingEqn 0 swiftHohenbergDiffOp le_rfl 2 inv_r_dr ψ nonlinTerm 2 := by
    intro x t xbar tbar
    have hbase := h2_base x t xbar tbar
    rw [matchingRHS_beta _ _ (by omega), show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
      at hbase ⊢
    simpa [ψ] using hbase
  refine ⟨μbar, r, inv_r_dr, A, ψ, nonlinTerm, hA00, ?_, hr_prop, rfl, rfl,
    by ext; simp [nonlinTerm], fun _ _ _ _ ↦ rfl, hψ₂_stat, hψ₂_reg, hGL, fun ν hν ↦ ?_⟩
  · rw [hA_d2 0 0]; exact mul_ne_zero (by norm_num) hA00
  · interval_cases ν <;> assumption

end ModulationEquations

end Papers.arxiv_2302_06343
