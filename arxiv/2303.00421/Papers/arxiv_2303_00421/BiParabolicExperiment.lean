module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. N. Vabishchevich, "Operator-difference
   schemes on non-uniform grids for second-order evolutionary equations", arXiv:2303.00421 (v1),
   https://arxiv.org/abs/2303.00421v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Papers.arxiv_2303_00421.FirstOrderSystem
public import Papers.arxiv_2303_00421.NonuniformSchemes
public import Papers.arxiv_2303_00421.UniformThreeLevel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bi-Parabolic Model Problem, 1D Finite-Difference Realization, and Errata Witnesses

Formalization of the bi-parabolic generalized heat conduction Cauchy problem, its exact
operator-exponential solution, the factored step operator at weight `1 / 2`, the one-dimensional
finite-difference Dirichlet Laplacian on the weighted grid Hilbert space `DiscreteL2Space`,
random non-uniform step-ratio bounds, concrete intended-domain instantiations, and explicit
counterexamples for source discrepancies, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_00421.biParabolicC`, `Papers.arxiv_2303_00421.biParabolicB`,
  `Papers.arxiv_2303_00421.biParabolicA`: operator coefficients `C = α I`, `B = I + 2 α D`, and
  `A = D + α D^2` for the bi-parabolic equation, with self-adjointness, coercivity, and strict
  positivity lemmas.
- `Papers.arxiv_2303_00421.biParabolicSol`: exact operator-exponential solution
  `u(t) = (I + α (1 - exp (-t / α)) D) exp (-t D) u₀`, with derivatives `biParabolicSolDeriv` and
  `biParabolicSolSecondDeriv`, factored bi-parabolic identity `biParabolicSol_factored_eq`, and
  `biParabolicSol_isSecondOrderEvolutionSol`.
- `Papers.arxiv_2303_00421.biParabolicStepOp_half_factorization`: factored operator identity
  `R = (p D + I) (α p D + (p + α) I)` with `p = τ / 2` and strict positivity of both factors.
- `Papers.arxiv_2303_00421.dirichletLaplacian1DCLM`: 1D finite-difference Dirichlet Laplacian on
  `NumericalAnalysis.DiscreteL2Space (Fin m) h`, with zero-extended stencil identity,
  self-adjointness, exact DST-I uniform coercivity, strict positivity, and weighted `L^2` error
  norm identity `norm_sub_eq_gridL2Error`.
- `Papers.arxiv_2303_00421.biParabolicInitialGrid`, `Papers.arxiv_2303_00421.biParabolicV0`,
  `Papers.arxiv_2303_00421.randomTimeStep`: piecewise-linear spatial initial condition, coupled
  initial datum `v₀ = u₀ + 2 α D u₀`, and random non-uniform step ratio bound `τ_n / τ_k ≤ 5 / 3`.
- `Papers.arxiv_2303_00421.biParabolic_finTwo_nonuniform_stability`: concrete non-degenerate
  intended-domain instantiation on a two-node spatial grid with non-uniform time steps.
- `Papers.arxiv_2303_00421.vectorTwoLevel_inner_sub_counterexample`,
  `Papers.arxiv_2303_00421.biParabolic_unparenthesized_exp_counterexample`: explicit
  counterexamples to unconditional monotonicity in the two-level proof step and to the
  unparenthesized operator-exponential formula.

## Source correspondence

- `nonunifrm.tex` (`arXiv:2303.00421v1`, Section 5, `\label{sec:5}`:
  Eqs. `\eqref{5.1}`--`\eqref{5.3}` and discrete spatial/temporal setup; Section 4,
  lines 397--398).

## Formalization Notes

- In `arXiv:2303.00421v1` (`nonunifrm.tex`, Section 4, lines 397--398), the intermediate inequality
  `(B (y^{n+1} - y^n), y^{n+σ}) ≥ (‖y^{n+1}‖_B - ‖y^n‖_B) ‖y^{n+σ}‖_B` is stated without the
  condition `‖y^n‖_B ≤ ‖y^{n+1}‖_B`; `vectorTwoLevel_inner_sub_counterexample` refutes it along a
  Crank–Nicolson (`σ = 1 / 2`) trajectory when `‖y^{n+1}‖_B < ‖y^n‖_B`.
- In `arXiv:2303.00421v1` (`nonunifrm.tex`, Section 5, Eq. `\eqref{5.3}`, line 530), the scalar
  factor `1 - exp(-t / α)` omits its closing parenthesis before `D`;
  `biParabolic_unparenthesized_exp_counterexample` shows that the unparenthesized grouping fails
  `u(0) = u₀`, while `biParabolicSol_isSecondOrderEvolutionSol` verifies the parenthesized formula.
- See `NonuniformSchemes.lean` (`vectorTwoLevel_fixedStepSum_counterexample`) for the fixed-index
  step `τ_{n+1}` in Eq. `\eqref{4.3}`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_00421

section BiParabolicOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Leading second-order operator `C = α • 1` for the bi-parabolic equation. -/
noncomputable def biParabolicC (α : ℝ) : H →L[ℝ] H :=
  α • (1 : H →L[ℝ] H)

/-- Definitional unfolding of `biParabolicC`. -/
theorem biParabolicC_def (α : ℝ) : biParabolicC (H := H) α = α • (1 : H →L[ℝ] H) :=
  rfl

/-- Pointwise evaluation of `biParabolicC`. -/
@[simp, grind =]
theorem biParabolicC_apply (α : ℝ) (x : H) : biParabolicC α x = α • x :=
  rfl

/-- First-order damping operator `B = 1 + (2 * α) • D` for the bi-parabolic equation. -/
noncomputable def biParabolicB (D : H →L[ℝ] H) (α : ℝ) : H →L[ℝ] H :=
  (1 : H →L[ℝ] H) + (2 * α) • D

/-- Definitional unfolding of `biParabolicB`. -/
theorem biParabolicB_def (D : H →L[ℝ] H) (α : ℝ) :
    biParabolicB D α = (1 : H →L[ℝ] H) + (2 * α) • D :=
  rfl

/-- Pointwise evaluation of `biParabolicB`. -/
@[simp, grind =]
theorem biParabolicB_apply (D : H →L[ℝ] H) (α : ℝ) (x : H) :
    biParabolicB D α x = x + (2 * α) • D x :=
  rfl

/-- Zero-order elliptic operator `A = D + α • (D ∘L D)` for the bi-parabolic equation. -/
noncomputable def biParabolicA (D : H →L[ℝ] H) (α : ℝ) : H →L[ℝ] H :=
  D + α • (D ∘L D)

/-- Definitional unfolding of `biParabolicA`. -/
theorem biParabolicA_def (D : H →L[ℝ] H) (α : ℝ) :
    biParabolicA D α = D + α • (D ∘L D) :=
  rfl

/-- Pointwise evaluation of `biParabolicA`. -/
@[simp, grind =]
theorem biParabolicA_apply (D : H →L[ℝ] H) (α : ℝ) (x : H) :
    biParabolicA D α x = D x + α • D (D x) :=
  rfl

/-- Coupled second initial datum `v₀ = u₀ + (2 * α) • D u₀` when `u'(0) = 0`. -/
noncomputable def biParabolicV0 (D : H →L[ℝ] H) (α : ℝ) (u0 : H) : H :=
  u0 + (2 * α) • D u0

/-- Definitional unfolding of `biParabolicV0`. -/
theorem biParabolicV0_def (D : H →L[ℝ] H) (α : ℝ) (u0 : H) :
    biParabolicV0 D α u0 = u0 + (2 * α) • D u0 :=
  rfl

/-- Evaluation formula for `biParabolicV0`. -/
@[simp, grind =]
theorem biParabolicV0_apply (D : H →L[ℝ] H) (α : ℝ) (u0 : H) :
    biParabolicV0 D α u0 = u0 + (2 * α) • D u0 :=
  rfl

/-- Verification that `C 0 + B u₀ = v₀` for the bi-parabolic initial velocity `u'(0) = 0`. -/
theorem biParabolicC_zero_add_biParabolicB (D : H →L[ℝ] H) (α : ℝ) (u0 : H) :
    biParabolicC α 0 + biParabolicB D α u0 = biParabolicV0 D α u0 := by
  simp only [biParabolicC_apply, smul_zero, biParabolicB_apply, zero_add, biParabolicV0_apply]

/-- Coercivity lower bound `α * ‖x‖ ^ 2 ≤ ⟪biParabolicC α x, x⟫_ℝ`. -/
theorem biParabolicC_coercive (α : ℝ) (x : H) :
    α * ‖x‖ ^ 2 ≤ ⟪biParabolicC α x, x⟫_ℝ := by
  rw [biParabolicC_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]

/-- Uniform coercivity lower bound `(1 + 2 * α * ν_D) * ‖x‖ ^ 2 ≤ ⟪biParabolicB D α x, x⟫_ℝ`
for `α ≥ 0` and uniformly coercive `D`. -/
theorem biParabolicB_coercive {D : H →L[ℝ] H} {α ν_D : ℝ} (hα : 0 ≤ α)
    (hD : ∀ x : H, ν_D * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) (x : H) :
    (1 + 2 * α * ν_D) * ‖x‖ ^ 2 ≤ ⟪biParabolicB D α x, x⟫_ℝ := by
  rw [biParabolicB_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  have h2α : 0 ≤ 2 * α := by positivity
  have hterm : (2 * α) * (ν_D * ‖x‖ ^ 2) ≤ (2 * α) * ⟪D x, x⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hD x) h2α
  linarith

variable [CompleteSpace H]

/-- `biParabolicC α` is self-adjoint for every real `α`. -/
theorem isSelfAdjoint_biParabolicC (α : ℝ) : IsSelfAdjoint (biParabolicC (H := H) α) := by
  rw [biParabolicC_def, IsSelfAdjoint, star_smul, star_one, star_trivial]

/-- `biParabolicB D α` is self-adjoint whenever `D` is self-adjoint. -/
theorem isSelfAdjoint_biParabolicB {D : H →L[ℝ] H} (hD : IsSelfAdjoint D) (α : ℝ) :
    IsSelfAdjoint (biParabolicB D α) := by
  rw [biParabolicB_def, IsSelfAdjoint, star_add, star_one, star_smul, hD.star_eq, star_trivial]

/-- `biParabolicA D α` is self-adjoint whenever `D` is self-adjoint. -/
theorem isSelfAdjoint_biParabolicA {D : H →L[ℝ] H} (hD : IsSelfAdjoint D) (α : ℝ) :
    IsSelfAdjoint (biParabolicA D α) := by
  rw [biParabolicA_def, ← ContinuousLinearMap.mul_def, IsSelfAdjoint, star_add, star_smul,
    star_trivial α, star_mul, hD.star_eq]

/-- Uniform coercivity lower bound `(ν_D + α * ν_D ^ 2) * ‖x‖ ^ 2 ≤ ⟪biParabolicA D α x, x⟫_ℝ`
for `α ≥ 0`, `ν_D ≥ 0`, and self-adjoint uniformly coercive `D`. -/
theorem biParabolicA_coercive {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D) {α ν_D : ℝ}
    (hα : 0 ≤ α) (hν : 0 ≤ ν_D) (hD : ∀ x : H, ν_D * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) (x : H) :
    (ν_D + α * ν_D ^ 2) * ‖x‖ ^ 2 ≤ ⟪biParabolicA D α x, x⟫_ℝ := by
  rw [biParabolicA_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hDD : ⟪D (D x), x⟫_ℝ = ‖D x‖ ^ 2 := by
    rw [inner_selfAdjoint_comm hD_sa (D x) x, real_inner_self_eq_norm_sq]
  have hnorm_sq : ν_D ^ 2 * ‖x‖ ^ 2 ≤ ‖D x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcs : ⟪D x, x⟫_ℝ ≤ ‖D x‖ * ‖x‖ := real_inner_le_norm (D x) x
      have hle : ν_D * ‖x‖ ≤ ‖D x‖ := by
        nlinarith [hD x, hcs]
      have hnonneg : 0 ≤ ν_D * ‖x‖ := mul_nonneg hν hx_pos.le
      calc ν_D ^ 2 * ‖x‖ ^ 2 = (ν_D * ‖x‖) ^ 2 := by ring
        _ ≤ ‖D x‖ ^ 2 := pow_le_pow_left₀ hnonneg hle 2
  have hterm : α * (ν_D ^ 2 * ‖x‖ ^ 2) ≤ α * ⟪D (D x), x⟫_ℝ := by
    rw [hDD]
    exact mul_le_mul_of_nonneg_left hnorm_sq hα
  linarith [hD x]

/-- Strict positivity of `biParabolicC α` for `0 < α`. -/
theorem isStrictlyPositive_biParabolicC {α : ℝ} (hα : 0 < α) :
    IsStrictlyPositive (biParabolicC (H := H) α) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_biParabolicC α) hα (biParabolicC_coercive α)

/-- Strict positivity of `biParabolicB D α` for `0 ≤ α`, `0 ≤ ν_D`, and self-adjoint
`ν_D`-coercive `D`. -/
theorem isStrictlyPositive_biParabolicB {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    {α ν_D : ℝ} (hα : 0 ≤ α) (hν : 0 ≤ ν_D) (hD : ∀ x : H, ν_D * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) :
    IsStrictlyPositive (biParabolicB D α) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_biParabolicB hD_sa α) (by positivity)
    (biParabolicB_coercive hα hD)

/-- Strict positivity of `biParabolicA D α` for `0 ≤ α`, `0 < ν_D`, and self-adjoint
`ν_D`-coercive `D`. -/
theorem isStrictlyPositive_biParabolicA {D : H →L[ℝ] H} (hD_sa : IsSelfAdjoint D)
    {α ν_D : ℝ} (hα : 0 ≤ α) (hν : 0 < ν_D) (hD : ∀ x : H, ν_D * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) :
    IsStrictlyPositive (biParabolicA D α) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_biParabolicA hD_sa α) (by positivity)
    (biParabolicA_coercive hD_sa hα hν.le hD)

end BiParabolicOperators

section BiParabolicExactSolutionDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact operator-exponential solution of the homogeneous bi-parabolic Cauchy problem:
`u(t) = (I + α (1 - exp (-t / α)) D) exp (-t D) u₀`. -/
noncomputable def biParabolicSol (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) : H :=
  ((1 : H →L[ℝ] H) + (α * (1 - Real.exp (-t / α))) • D) (NormedSpace.exp (-(t • D)) u0)

/-- Definitional unfolding of `biParabolicSol`. -/
theorem biParabolicSol_def (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) :
    biParabolicSol D α u0 t =
      ((1 : H →L[ℝ] H) + (α * (1 - Real.exp (-t / α))) • D) (NormedSpace.exp (-(t • D)) u0) :=
  rfl

/-- Evaluation formula for `biParabolicSol`. -/
@[simp, grind =]
theorem biParabolicSol_apply (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) :
    biParabolicSol D α u0 t =
      NormedSpace.exp (-(t • D)) u0 +
        (α * (1 - Real.exp (-t / α))) • D (NormedSpace.exp (-(t • D)) u0) :=
  rfl

/-- First time derivative of `biParabolicSol D α u0`:
`u'(t) = -D u(t) + exp (-t / α) • D (exp (-t D) u₀)`. -/
noncomputable def biParabolicSolDeriv (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) : H :=
  -D (biParabolicSol D α u0 t) + Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0)

/-- Definitional unfolding of `biParabolicSolDeriv`. -/
theorem biParabolicSolDeriv_def (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) :
    biParabolicSolDeriv D α u0 t =
      -D (biParabolicSol D α u0 t) + Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0) :=
  rfl

/-- Evaluation formula for `biParabolicSolDeriv`. -/
@[simp, grind =]
theorem biParabolicSolDeriv_apply (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) :
    biParabolicSolDeriv D α u0 t =
      -D (biParabolicSol D α u0 t) + Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0) :=
  rfl

/-- Second time derivative of `biParabolicSol D α u0`:
`u''(t) = (-1 / α) • exp (-t / α) • D (exp (-t D) u₀) - exp (-t / α) • D (D (exp (-t D) u₀)) -`
`D (u'(t))`. -/
noncomputable def biParabolicSolSecondDeriv (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) : H :=
  ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0) -
    Real.exp (-t / α) • D (D (NormedSpace.exp (-(t • D)) u0)) -
    D (biParabolicSolDeriv D α u0 t)

/-- Definitional unfolding of `biParabolicSolSecondDeriv`. -/
theorem biParabolicSolSecondDeriv_def (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) :
    biParabolicSolSecondDeriv D α u0 t =
      ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0) -
        Real.exp (-t / α) • D (D (NormedSpace.exp (-(t • D)) u0)) -
        D (biParabolicSolDeriv D α u0 t) :=
  rfl

/-- Evaluation formula for `biParabolicSolSecondDeriv`. -/
@[simp, grind =]
theorem biParabolicSolSecondDeriv_apply (D : H →L[ℝ] H) (α : ℝ) (u0 : H) (t : ℝ) :
    biParabolicSolSecondDeriv D α u0 t =
      ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0) -
        Real.exp (-t / α) • D (D (NormedSpace.exp (-(t • D)) u0)) -
        D (biParabolicSolDeriv D α u0 t) :=
  rfl

/-- Initial value `u(0) = u₀` for `biParabolicSol`. -/
theorem biParabolicSol_zero (D : H →L[ℝ] H) (α : ℝ) (u0 : H) :
    biParabolicSol D α u0 0 = u0 := by
  simp

/-- Initial velocity `u'(0) = 0` for `biParabolicSol`. -/
theorem biParabolicSolDeriv_zero (D : H →L[ℝ] H) (α : ℝ) (u0 : H) :
    biParabolicSolDeriv D α u0 0 = 0 := by
  simp

end BiParabolicExactSolutionDefs

section BiParabolicExactSolutionDerivs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_neg_exp_smul (D : H →L[ℝ] H) (v : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • D)) v)
      (-D (NormedSpace.exp (-(t • D)) v)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-D)))
      ((-D) * NormedSpace.exp (t • (-D))) t :=
    hasDerivAt_exp_smul_const' (-D) t
  have happ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-D)) v)
      ((-D * NormedSpace.exp (t • (-D))) v) t := by
    simpa only [map_zero, add_zero] using hexp.clm_apply (hasDerivAt_const t v)
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-D)) v) =
      fun s : ℝ ↦ NormedSpace.exp (-(s • D)) v := by
    ext s
    rw [smul_neg]
  have hval : ((-D) * NormedSpace.exp (t • (-D))) v = -D (NormedSpace.exp (-(t • D)) v) := by
    rw [smul_neg, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply]
  rwa [hfun, hval] at happ

private lemma hasDerivAt_scalar_factor {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ α * (1 - Real.exp (-s / α))) (Real.exp (-t / α)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / α) (-1 / α) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-1 / α) * s) (-1 / α) t := by
      simpa using (hasDerivAt_id t).const_mul (-1 / α)
    have hfun : (fun s : ℝ ↦ (-1 / α) * s) = fun s : ℝ ↦ -s / α := by
      ext s; ring
    rwa [hfun] at h1
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / α))
      (Real.exp (-t / α) * (-1 / α)) t :=
    hlin.exp
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s / α))
      (-(Real.exp (-t / α) * (-1 / α))) t :=
    hexp.const_sub 1
  have hmul : HasDerivAt (fun s : ℝ ↦ α * (1 - Real.exp (-s / α)))
      (α * -(Real.exp (-t / α) * (-1 / α))) t :=
    hsub.const_mul α
  have hval : α * -(Real.exp (-t / α) * (-1 / α)) = Real.exp (-t / α) := by
    field_simp [hα]
  rwa [hval] at hmul

/-- First time differentiability of `biParabolicSol D α u0` on all of `ℝ` when `α ≠ 0`. -/
theorem hasDerivAt_biParabolicSol (D : H →L[ℝ] H) {α : ℝ} (hα : α ≠ 0) (u0 : H) (t : ℝ) :
    HasDerivAt (biParabolicSol D α u0) (biParabolicSolDeriv D α u0 t) t := by
  have hE : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-(s • D)) u0)
      (-D (NormedSpace.exp (-(t • D)) u0)) t :=
    hasDerivAt_neg_exp_smul D u0 t
  have hDE : HasDerivAt (fun s : ℝ ↦ D (NormedSpace.exp (-(s • D)) u0))
      (D (-D (NormedSpace.exp (-(t • D)) u0))) t :=
    D.hasFDerivAt.comp_hasDerivAt t hE
  have hf : HasDerivAt (fun s : ℝ ↦ α * (1 - Real.exp (-s / α))) (Real.exp (-t / α)) t :=
    hasDerivAt_scalar_factor hα t
  have hprod : HasDerivAt
      (fun s : ℝ ↦ (α * (1 - Real.exp (-s / α))) • D (NormedSpace.exp (-(s • D)) u0))
      ((α * (1 - Real.exp (-t / α))) • D (-D (NormedSpace.exp (-(t • D)) u0)) +
        Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0)) t :=
    hf.smul hDE
  have hsum : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (-(s • D)) u0 +
        (α * (1 - Real.exp (-s / α))) • D (NormedSpace.exp (-(s • D)) u0))
      (-D (NormedSpace.exp (-(t • D)) u0) +
        ((α * (1 - Real.exp (-t / α))) • D (-D (NormedSpace.exp (-(t • D)) u0)) +
          Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0))) t :=
    hE.add hprod
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (-(s • D)) u0 +
      (α * (1 - Real.exp (-s / α))) • D (NormedSpace.exp (-(s • D)) u0)) =
      biParabolicSol D α u0 := by
    ext s
    exact (biParabolicSol_apply D α u0 s).symm
  have hval : -D (NormedSpace.exp (-(t • D)) u0) +
      ((α * (1 - Real.exp (-t / α))) • D (-D (NormedSpace.exp (-(t • D)) u0)) +
        Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0)) =
      biParabolicSolDeriv D α u0 t := by
    rw [biParabolicSolDeriv_apply, biParabolicSol_apply, map_add, map_smul, map_neg]
    module
  rwa [hfun, hval] at hsum

/-- Second time differentiability of `biParabolicSol D α u0` on all of `ℝ` when `α ≠ 0`. -/
theorem hasDerivAt_biParabolicSolDeriv (D : H →L[ℝ] H) {α : ℝ} (hα : α ≠ 0) (u0 : H) (t : ℝ) :
    HasDerivAt (biParabolicSolDeriv D α u0) (biParabolicSolSecondDeriv D α u0 t) t := by
  have hu : HasDerivAt (biParabolicSol D α u0) (biParabolicSolDeriv D α u0 t) t :=
    hasDerivAt_biParabolicSol D hα u0 t
  have hDu : HasDerivAt (fun s : ℝ ↦ -D (biParabolicSol D α u0 s))
      (-D (biParabolicSolDeriv D α u0 t)) t :=
    (D.hasFDerivAt.comp_hasDerivAt t hu).neg
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / α) (-1 / α) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-1 / α) * s) (-1 / α) t := by
      simpa using (hasDerivAt_id t).const_mul (-1 / α)
    have hfun : (fun s : ℝ ↦ (-1 / α) * s) = fun s : ℝ ↦ -s / α := by
      ext s; ring
    rwa [hfun] at h1
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / α))
      ((-1 / α) * Real.exp (-t / α)) t := by
    have h1 := hlin.exp
    rwa [mul_comm (Real.exp (-t / α)) (-1 / α)] at h1
  have hDE : HasDerivAt (fun s : ℝ ↦ D (NormedSpace.exp (-(s • D)) u0))
      (-D (D (NormedSpace.exp (-(t • D)) u0))) t := by
    have h1 := D.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_neg_exp_smul D u0 t)
    rwa [map_neg] at h1
  have hprod : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-s / α) • D (NormedSpace.exp (-(s • D)) u0))
      (Real.exp (-t / α) • (-D (D (NormedSpace.exp (-(t • D)) u0))) +
        ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0)) t :=
    hexp.smul hDE
  have hsum : HasDerivAt
      (fun s : ℝ ↦ -D (biParabolicSol D α u0 s) +
        Real.exp (-s / α) • D (NormedSpace.exp (-(s • D)) u0))
      (-D (biParabolicSolDeriv D α u0 t) +
        (Real.exp (-t / α) • (-D (D (NormedSpace.exp (-(t • D)) u0))) +
          ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0))) t :=
    hDu.add hprod
  have hfun : (fun s : ℝ ↦ -D (biParabolicSol D α u0 s) +
      Real.exp (-s / α) • D (NormedSpace.exp (-(s • D)) u0)) =
      biParabolicSolDeriv D α u0 := by
    ext s
    exact (biParabolicSolDeriv_apply D α u0 s).symm
  have hval : -D (biParabolicSolDeriv D α u0 t) +
      (Real.exp (-t / α) • (-D (D (NormedSpace.exp (-(t • D)) u0))) +
        ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0)) =
      biParabolicSolSecondDeriv D α u0 t := by
    rw [biParabolicSolSecondDeriv_apply, smul_neg]
    module
  rwa [hfun, hval] at hsum

omit [CompleteSpace H] in
/-- Factored bi-parabolic differential identity:
`(u'(t) + D u(t)) + α • (w'(t) + D w(t)) = 0` where `w(t) = u'(t) + D u(t)` and
`w'(t) = u''(t) + D u'(t)`. -/
theorem biParabolicSol_factored_eq (D : H →L[ℝ] H) {α : ℝ} (hα : α ≠ 0) (u0 : H) (t : ℝ) :
    (biParabolicSolDeriv D α u0 t + D (biParabolicSol D α u0 t)) +
      α • ((biParabolicSolSecondDeriv D α u0 t + D (biParabolicSolDeriv D α u0 t)) +
        D (biParabolicSolDeriv D α u0 t + D (biParabolicSol D α u0 t))) = 0 := by
  have hw : biParabolicSolDeriv D α u0 t + D (biParabolicSol D α u0 t) =
      Real.exp (-t / α) • D (NormedSpace.exp (-(t • D)) u0) := by
    rw [biParabolicSolDeriv_apply]
    module
  have hw' : biParabolicSolSecondDeriv D α u0 t + D (biParabolicSolDeriv D α u0 t) =
      ((-1 / α) * Real.exp (-t / α)) • D (NormedSpace.exp (-(t • D)) u0) -
        Real.exp (-t / α) • D (D (NormedSpace.exp (-(t • D)) u0)) := by
    rw [biParabolicSolSecondDeriv_apply]
    module
  rw [hw, hw', map_smul, smul_add, smul_sub, smul_smul, smul_smul]
  have hcancel : α * ((-1 / α) * Real.exp (-t / α)) = -Real.exp (-t / α) := by
    field_simp [hα]
  rw [hcancel]
  module

/-- Verification that `biParabolicSol D α u0` solves the homogeneous second-order evolutionary
Cauchy problem with operators `C = α I`, `B = I + 2 α D`, `A = D + α D^2`, zero forcing, and
initial conditions `u(0) = u₀`, `u'(0) = 0`. -/
theorem biParabolicSol_isSecondOrderEvolutionSol (D : H →L[ℝ] H) {α : ℝ} (hα : α ≠ 0) (u0 : H) :
    IsSecondOrderEvolutionSol (biParabolicC α) (biParabolicB D α) (biParabolicA D α)
      (fun _ ↦ 0) (biParabolicSol D α u0) (biParabolicSolDeriv D α u0)
      (biParabolicSolSecondDeriv D α u0) u0 0 := by
  refine (isSecondOrderEvolutionSol_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨biParabolicSol_zero D α u0, biParabolicSolDeriv_zero D α u0,
      fun t _ ↦ (hasDerivAt_biParabolicSol D hα u0 t).hasDerivWithinAt,
      fun t _ ↦ (hasDerivAt_biParabolicSolDeriv D hα u0 t).hasDerivWithinAt, fun t _ ↦ ?_⟩
  have hfact := biParabolicSol_factored_eq D hα u0 t
  have hexpand :
      biParabolicC α (biParabolicSolSecondDeriv D α u0 t) +
        biParabolicB D α (biParabolicSolDeriv D α u0 t) +
        biParabolicA D α (biParabolicSol D α u0 t) =
      (biParabolicSolDeriv D α u0 t + D (biParabolicSol D α u0 t)) +
        α • ((biParabolicSolSecondDeriv D α u0 t + D (biParabolicSolDeriv D α u0 t)) +
          D (biParabolicSolDeriv D α u0 t + D (biParabolicSol D α u0 t))) := by
    simp only [biParabolicC_apply, biParabolicB_apply, biParabolicA_apply, map_add, smul_add]
    module
  rw [hexpand, hfact]

end BiParabolicExactSolutionDerivs

section FactoredStepOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact operator factorization of the step operator at weight `σ = 1 / 2`:
`R = (p • D + 1) ∘L ((α * p) • D + (p + α) • 1)` with `p = τ / 2`. -/
theorem biParabolicStepOp_half_factorization (D : H →L[ℝ] H) (α τ : ℝ) :
    twoLevelStepOp (biParabolicC α) (biParabolicB D α) (biParabolicA D α) τ (1 / 2) =
      ((τ / 2) • D + (1 : H →L[ℝ] H)) ∘L
        ((α * (τ / 2)) • D + (τ / 2 + α) • (1 : H →L[ℝ] H)) := by
  ext x
  simp only [twoLevelStepOp_apply, biParabolicC_apply, biParabolicB_apply, biParabolicA_apply,
    ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
    smul_add, smul_smul]
  rw [show (1 / 2 : ℝ) ^ 2 * τ ^ 2 * α = α * (τ / 2) * (τ / 2) by ring,
    show (1 / 2 : ℝ) * τ * (2 * α) = α * (τ / 2) + α * (τ / 2) by ring,
    show (1 / 2 : ℝ) ^ 2 * τ ^ 2 = (τ / 2) * (τ / 2) by ring,
    show (1 / 2 : ℝ) * τ = τ / 2 by ring]
  simp only [add_smul]
  module

/-- Strict positivity of each affine factor `a • D + b • 1` when `D` is self-adjoint and
nonnegative (`0 ≤ D`) and `a ≥ 0`, `b > 0`. -/
theorem isStrictlyPositive_smul_add_smul_one [CompleteSpace H] {D : H →L[ℝ] H}
    (hD_sa : IsSelfAdjoint D) (hD_nonneg : 0 ≤ D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    IsStrictlyPositive (a • D + b • (1 : H →L[ℝ] H)) := by
  have hsa : IsSelfAdjoint (a • D + b • (1 : H →L[ℝ] H)) := by
    simp only [IsSelfAdjoint, star_add, star_smul, hD_sa.star_eq, star_one, star_trivial]
  refine isStrictlyPositive_of_coercive hsa hb fun x ↦ ?_
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hDx : 0 ≤ ⟪D x, x⟫_ℝ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hD_nonneg).inner_nonneg_left x
  nlinarith

end FactoredStepOperator

section FiniteDifferenceSpatialProblem

/-- Minimal spectral coercivity constant `(4 / h ^ 2) * sin(π / (2 * (m + 1))) ^ 2` of the 1D
finite-difference Dirichlet Laplacian on a grid with `m` interior points and spacing `h`. -/
noncomputable def dirichletLaplacian1DCoercivityConst (m : ℕ) (h : ℝ) : ℝ :=
  (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2

/-- Definitional unfolding of `dirichletLaplacian1DCoercivityConst`. -/
theorem dirichletLaplacian1DCoercivityConst_def (m : ℕ) (h : ℝ) :
    dirichletLaplacian1DCoercivityConst m h =
      (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 :=
  rfl

/-- Strict positivity of `dirichletLaplacian1DCoercivityConst m h` whenever `h ≠ 0`. -/
theorem dirichletLaplacian1DCoercivityConst_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    0 < dirichletLaplacian1DCoercivityConst m h := by
  rw [dirichletLaplacian1DCoercivityConst_def]
  have hpos : 0 < Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
  have hlt : Real.pi / (2 * ((m : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) :=
    Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hhsq : 0 < h ^ 2 := sq_pos_iff.mpr hh
  positivity

/-- Continuous linear operator on `NumericalAnalysis.DiscreteL2Space (Fin m) h` given by the
1D finite-difference Dirichlet Laplacian `Matrix.dirichletLaplacian1D m h`. -/
noncomputable def dirichletLaplacian1DCLM (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    NumericalAnalysis.DiscreteL2Space (Fin m) h →L[ℝ]
      NumericalAnalysis.DiscreteL2Space (Fin m) h :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨Matrix.dirichletLaplacian1D m h *ᵥ u⟩
      map_add' := fun u v ↦ by
        ext i
        change (Matrix.dirichletLaplacian1D m h *ᵥ (⇑u + ⇑v)) i =
          (Matrix.dirichletLaplacian1D m h *ᵥ u) i +
            (Matrix.dirichletLaplacian1D m h *ᵥ v) i
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r u ↦ by
        ext i
        change (Matrix.dirichletLaplacian1D m h *ᵥ (r • ⇑u)) i =
          r * (Matrix.dirichletLaplacian1D m h *ᵥ u) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

/-- Definitional unfolding of `dirichletLaplacian1DCLM`. -/
theorem dirichletLaplacian1DCLM_def (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    dirichletLaplacian1DCLM m h =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ ⟨Matrix.dirichletLaplacian1D m h *ᵥ u⟩
          map_add' := fun u v ↦ by
            ext i
            change (Matrix.dirichletLaplacian1D m h *ᵥ (⇑u + ⇑v)) i =
              (Matrix.dirichletLaplacian1D m h *ᵥ u) i +
                (Matrix.dirichletLaplacian1D m h *ᵥ v) i
            rw [Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun r u ↦ by
            ext i
            change (Matrix.dirichletLaplacian1D m h *ᵥ (r • ⇑u)) i =
              r * (Matrix.dirichletLaplacian1D m h *ᵥ u) i
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] } :=
  rfl

/-- Coordinate action of `dirichletLaplacian1DCLM` via matrix-vector multiplication. -/
@[simp, grind =]
theorem dirichletLaplacian1DCLM_apply (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) (i : Fin m) :
    dirichletLaplacian1DCLM m h u i = (Matrix.dirichletLaplacian1D m h *ᵥ u) i :=
  rfl

private lemma dite_ite_neg_eq_zero {P : Prop} [Decidable P] {Q : P → Prop}
    [∀ h, Decidable (Q h)] (x : ℝ) (hnot : ∀ h, ¬ Q h) :
    (if h : P then if Q h then x else 0 else 0) = 0 := by
  split_ifs with h hq
  · exact (hnot h hq).elim
  · rfl
  · rfl

private lemma dite_ite_neg_eq_self {P : Prop} [Decidable P] {Q : P → Prop}
    [∀ h, Decidable (Q h)] (x : ℝ) (hp : P) (hq : Q hp) :
    (if h : P then if Q h then x else 0 else 0) = x := by
  split_ifs
  · rfl

/-- Three-point zero-extended finite-difference stencil identity:
`(D u)_i = -(1 / h ^ 2) * (u_{i+1} - 2 u_i + u_{i-1})` with homogeneous Dirichlet boundary
values `0` outside the interior grid `Fin m`. -/
theorem dirichletLaplacian1DCLM_apply_eq_stencil (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) (i : Fin m) :
    dirichletLaplacian1DCLM m h u i =
      -(1 / h ^ 2) *
        ((if hR : i.1 + 1 < m then u ⟨i.1 + 1, hR⟩ else 0) - 2 * u i +
          (if hL : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0)) := by
  rw [dirichletLaplacian1DCLM_apply]
  change (∑ j : Fin m, Matrix.dirichletLaplacian1D m h i j * u j) = _
  have hentry : ∀ j : Fin m,
      Matrix.poissonTridiag m i j * u j =
        (if j = i then 2 * u j else 0) +
          (if hR : i.1 + 1 < m then if j = ⟨i.1 + 1, hR⟩ then -u j else 0 else 0) +
          (if hL : 0 < i.1 then if j = ⟨i.1 - 1, by omega⟩ then -u j else 0 else 0) := by
    intro j
    rw [Matrix.poissonTridiag_apply]
    by_cases hij : i.1 = j.1
    · have hji : j = i := Fin.ext hij.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hij).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hji).elim),
        dite_ite_neg_eq_zero (-u j) fun _ h ↦ by
          have hv : j.1 = i.1 + 1 := congrArg Fin.val h; omega,
        dite_ite_neg_eq_zero (-u j) fun _ h ↦ by
          have hv : j.1 = i.1 - 1 := congrArg Fin.val h; omega]
      ring
    · have hji : j ≠ i := fun h ↦ hij (congrArg Fin.val h).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hji h).elim)]
      by_cases hR : i.1 + 1 = j.1
      · have hRm : i.1 + 1 < m := hR ▸ j.isLt
        have hjR : j = ⟨i.1 + 1, hRm⟩ := Fin.ext hR.symm
        rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl hR)).elim),
          dite_ite_neg_eq_self (-u j) hRm hjR,
          dite_ite_neg_eq_zero (-u j) fun _ h ↦ by
            have hv : j.1 = i.1 - 1 := congrArg Fin.val h; omega]
        ring
      · by_cases hL : j.1 + 1 = i.1
        · have hL0 : 0 < i.1 := by omega
          have hjL : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (Nat.eq_sub_of_add_eq hL)
          rw [ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr hL)).elim),
            dite_ite_neg_eq_zero (-u j) fun _ h ↦ by
              have hv : j.1 = i.1 + 1 := congrArg Fin.val h; omega,
            dite_ite_neg_eq_self (-u j) hL0 hjL]
          ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ (not_or.mpr ⟨hR, hL⟩ h).elim),
            dite_ite_neg_eq_zero (-u j) fun _ h ↦ by
              have hv : j.1 = i.1 + 1 := congrArg Fin.val h; exact absurd hv.symm hR,
            dite_ite_neg_eq_zero (-u j) fun _ h ↦ by
              have hv : j.1 = i.1 - 1 := congrArg Fin.val h; omega]
          ring
  have hsum : (∑ j : Fin m, Matrix.poissonTridiag m i j * u j) =
      2 * u i +
        (if hR : i.1 + 1 < m then -u ⟨i.1 + 1, hR⟩ else 0) +
        (if hL : 0 < i.1 then -u ⟨i.1 - 1, by omega⟩ else 0) := by
    simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    · congr 1
      split_ifs <;> simp
    · split_ifs <;> simp
  calc (∑ j : Fin m, Matrix.dirichletLaplacian1D m h i j * u j)
      = ∑ j : Fin m, (1 / h ^ 2) * (Matrix.poissonTridiag m i j * u j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.dirichletLaplacian1D_apply, mul_assoc]
    _ = (1 / h ^ 2) * ∑ j : Fin m, Matrix.poissonTridiag m i j * u j :=
          (Finset.mul_sum _ _ _).symm
    _ = -(1 / h ^ 2) *
          ((if hR : i.1 + 1 < m then u ⟨i.1 + 1, hR⟩ else 0) - 2 * u i +
            (if hL : 0 < i.1 then u ⟨i.1 - 1, by omega⟩ else 0)) := by
          rw [hsum]
          split_ifs <;> ring

/-- `dirichletLaplacian1DCLM m h` is self-adjoint on
`NumericalAnalysis.DiscreteL2Space (Fin m) h`. -/
theorem isSelfAdjoint_dirichletLaplacian1DCLM (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    IsSelfAdjoint (dirichletLaplacian1DCLM m h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  rw [NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct,
    NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct]
  congr 1
  change dotProduct (Matrix.dirichletLaplacian1D m h *ᵥ u) v =
    dotProduct u (Matrix.dirichletLaplacian1D m h *ᵥ v)
  have hsym : (Matrix.dirichletLaplacian1D m h)ᵀ = Matrix.dirichletLaplacian1D m h :=
    (Matrix.isSymm_dirichletLaplacian1D m h).eq
  calc dotProduct (Matrix.dirichletLaplacian1D m h *ᵥ u) v
      = dotProduct (v : Fin m → ℝ) (Matrix.dirichletLaplacian1D m h *ᵥ u) :=
          dotProduct_comm _ _
    _ = dotProduct ((v : Fin m → ℝ) ᵥ* Matrix.dirichletLaplacian1D m h) u :=
          Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct ((v : Fin m → ℝ) ᵥ* (Matrix.dirichletLaplacian1D m h)ᵀ) u := by
          rw [hsym]
    _ = dotProduct (Matrix.dirichletLaplacian1D m h *ᵥ v) u := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct u (Matrix.dirichletLaplacian1D m h *ᵥ v) :=
          dotProduct_comm _ _

private lemma dotProduct_dirichletLaplacian1D_ge_local (m : ℕ) (h : ℝ) (x : Fin m → ℝ) :
    dirichletLaplacian1DCoercivityConst m h * dotProduct x x ≤
      dotProduct x (Matrix.dirichletLaplacian1D m h *ᵥ x) := by
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.dstOneMatrix m
  let d : Fin m → ℝ := fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig m k
  have hQx : x ᵥ* Q = Q *ᵥ x := by
    calc x ᵥ* Q = x ᵥ* Qᵀ := by rw [(Matrix.isSymm_dstOneMatrix m).eq]
      _ = Q *ᵥ x := Matrix.vecMul_transpose Q x
  have hquad : dotProduct x (Matrix.dirichletLaplacian1D m h *ᵥ x) =
      ∑ k : Fin m, d k * (Q *ᵥ x) k ^ 2 := by
    rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
    change dotProduct x ((Q * Matrix.diagonal d * Q) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hQx]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hnorm : dotProduct x x = ∑ k : Fin m, (Q *ᵥ x) k ^ 2 := by
    have hyy : dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct x x := by
      calc dotProduct (Q *ᵥ x) (Q *ᵥ x)
          = dotProduct (x ᵥ* Q) (Q *ᵥ x) := by rw [hQx]
        _ = dotProduct ((x ᵥ* Q) ᵥ* Q) x := Matrix.dotProduct_mulVec (x ᵥ* Q) Q x
        _ = dotProduct (x ᵥ* (Q * Q)) x := by rw [Matrix.vecMul_vecMul]
        _ = dotProduct x x := by rw [Matrix.dstOneMatrix_mul_self m, Matrix.vecMul_one]
    rw [← hyy]
    simp only [dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have ha0 : 0 ≤ Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
  have hak :
      Real.pi / (2 * ((m : ℝ) + 1)) ≤ ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.pi_pos, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]
  have hkm : ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hk_nat : k.1 + 1 ≤ m + 1 := Nat.le_succ_of_le (Nat.succ_le_of_lt k.isLt)
    have hk : (k.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast hk_nat
    nlinarith [Real.pi_pos]
  have hsin_le :
      Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ≤
        Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hkm hak
  have hsin0 : 0 ≤ Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [hak.trans hkm, Real.pi_pos])
  have hsin_sq :
      Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 ≤
        Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 :=
    pow_le_pow_left₀ hsin0 hsin_le 2
  have hd_le : dirichletLaplacian1DCoercivityConst m h ≤ d k := by
    rw [dirichletLaplacian1DCoercivityConst_def]
    dsimp [d]
    rw [Matrix.poissonTridiagEig_def]
    have hcoeff : 0 ≤ 4 / h ^ 2 := by positivity
    calc (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2
        ≤ (4 / h ^ 2) * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsin_sq hcoeff
      _ = (1 / h ^ 2) *
            (4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2) := by
          ring
  exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)

/-- Exact DST-I uniform coercivity bound for `dirichletLaplacian1DCLM m h`:
`dirichletLaplacian1DCoercivityConst m h * ‖u‖ ^ 2 ≤ ⟪dirichletLaplacian1DCLM m h u, u⟫_ℝ`. -/
theorem inner_dirichletLaplacian1DCLM_ge (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) :
    dirichletLaplacian1DCoercivityConst m h * ‖u‖ ^ 2 ≤
      ⟪dirichletLaplacian1DCLM m h u, u⟫_ℝ := by
  have hw : 0 ≤ h := (Fact.out : 0 < h).le
  rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum,
    NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct]
  have hdot : (∑ i : Fin m, u i ^ 2) = dotProduct u u := by
    simp only [dotProduct, sq]
  rw [hdot]
  have hle := dotProduct_dirichletLaplacian1D_ge_local m h u
  change _ ≤ h * dotProduct (Matrix.dirichletLaplacian1D m h *ᵥ u) u
  rw [dotProduct_comm (Matrix.dirichletLaplacian1D m h *ᵥ u) u]
  nlinarith [mul_le_mul_of_nonneg_left hle hw]

/-- `dirichletLaplacian1DCLM m h` is strictly positive (`IsStrictlyPositive`). -/
theorem isStrictlyPositive_dirichletLaplacian1DCLM (m : ℕ) (h : ℝ) [Fact (0 < h)] :
    IsStrictlyPositive (dirichletLaplacian1DCLM m h) :=
  isStrictlyPositive_of_coercive (isSelfAdjoint_dirichletLaplacian1DCLM m h)
    (dirichletLaplacian1DCoercivityConst_pos m (Fact.out : 0 < h).ne')
    (inner_dirichletLaplacian1DCLM_ge m h)

/-- Identification of the Hilbert-space distance `‖y - u‖` on `DiscreteL2Space (Fin m) h` with the
discrete `L_2(ω)` error norm `(∑ i, (y i - u i) ^ 2 * h) ^ (1 / 2)`. -/
theorem norm_sub_eq_gridL2Error (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (y u : NumericalAnalysis.DiscreteL2Space (Fin m) h) :
    ‖y - u‖ = Real.sqrt (∑ i : Fin m, (y i - u i) ^ 2 * h) := by
  have hsq : ‖y - u‖ ^ 2 = ∑ i : Fin m, (y i - u i) ^ 2 * h := by
    rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [NumericalAnalysis.DiscreteL2Space.sub_apply]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (y - u)), hsq]

/-- Spatial initial profile on interior grid nodes `x_i = (i + 1) * h`:
`u₀(x) = x` for `x ≤ 1 / 2` and `0` for `1 / 2 < x`. -/
noncomputable def biParabolicInitialGrid (m : ℕ) (h : ℝ) :
    NumericalAnalysis.DiscreteL2Space (Fin m) h where
  toFun i :=
    let x : ℝ := ((i.1 : ℝ) + 1) * h
    if x ≤ 1 / 2 then x else 0

/-- Definitional unfolding of `biParabolicInitialGrid`. -/
theorem biParabolicInitialGrid_def (m : ℕ) (h : ℝ) :
    biParabolicInitialGrid m h =
      ⟨fun i ↦ let x : ℝ := ((i.1 : ℝ) + 1) * h; if x ≤ 1 / 2 then x else 0⟩ :=
  rfl

/-- Pointwise evaluation of `biParabolicInitialGrid`. -/
@[simp, grind =]
theorem biParabolicInitialGrid_apply (m : ℕ) (h : ℝ) (i : Fin m) :
    biParabolicInitialGrid m h i =
      if ((i.1 : ℝ) + 1) * h ≤ 1 / 2 then ((i.1 : ℝ) + 1) * h else 0 :=
  rfl

/-- Randomly perturbed non-uniform time step `τ_n = τ̄ * (1 + q * (ξ_n - 1 / 2))`. -/
noncomputable def randomTimeStep (τBar q : ℝ) (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  τBar * (1 + q * (ξ n - 1 / 2))

/-- Definitional unfolding of `randomTimeStep`. -/
theorem randomTimeStep_def (τBar q : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    randomTimeStep τBar q ξ n = τBar * (1 + q * (ξ n - 1 / 2)) :=
  rfl

/-- Evaluation formula for `randomTimeStep`. -/
@[simp, grind =]
theorem randomTimeStep_apply (τBar q : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    randomTimeStep τBar q ξ n = τBar * (1 + q * (ξ n - 1 / 2)) :=
  rfl

/-- Two-sided step bounds and `5 / 3` maximum step-ratio bound for `randomTimeStep` with
perturbation amplitude `q = 1 / 2` and uniform draws `ξ_n ∈ [0, 1]`. -/
theorem randomTimeStep_bounds {τBar : ℝ} (hτ : 0 < τBar) {ξ : ℕ → ℝ}
    (hξ : ∀ n : ℕ, ξ n ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    (3 / 4 : ℝ) * τBar ≤ randomTimeStep τBar (1 / 2) ξ n ∧
      randomTimeStep τBar (1 / 2) ξ n ≤ (5 / 4 : ℝ) * τBar ∧
      0 < randomTimeStep τBar (1 / 2) ξ n ∧
      randomTimeStep τBar (1 / 2) ξ n / randomTimeStep τBar (1 / 2) ξ k ≤ 5 / 3 := by
  have hn0 : 0 ≤ ξ n := (hξ n).1
  have hn1 : ξ n ≤ 1 := (hξ n).2
  have hk0 : 0 ≤ ξ k := (hξ k).1
  have hk1 : ξ k ≤ 1 := (hξ k).2
  have hlo_n : (3 / 4 : ℝ) * τBar ≤ randomTimeStep τBar (1 / 2) ξ n := by
    rw [randomTimeStep_apply]
    nlinarith
  have hhi_n : randomTimeStep τBar (1 / 2) ξ n ≤ (5 / 4 : ℝ) * τBar := by
    rw [randomTimeStep_apply]
    nlinarith
  have hpos_n : 0 < randomTimeStep τBar (1 / 2) ξ n := by linarith
  have hlo_k : (3 / 4 : ℝ) * τBar ≤ randomTimeStep τBar (1 / 2) ξ k := by
    rw [randomTimeStep_apply]
    nlinarith
  have hpos_k : 0 < randomTimeStep τBar (1 / 2) ξ k := by linarith
  have hratio : randomTimeStep τBar (1 / 2) ξ n / randomTimeStep τBar (1 / 2) ξ k ≤ 5 / 3 := by
    rw [div_le_iff₀ hpos_k]
    nlinarith
  exact ⟨hlo_n, hhi_n, hpos_n, hratio⟩

end FiniteDifferenceSpatialProblem

section IntendedDomainWitnesses

/-- Concrete intended-domain non-vacuity witness on a two-node spatial grid
`DiscreteL2Space (Fin 2) (1 / 3)` (`x₁ = 1 / 3`, `x₂ = 2 / 3`) for the bi-parabolic model with
`α = 1 / 100` and alternating non-uniform time steps achieving the maximal `5 / 3` step ratio:
1. the continuous problem has a global solution `biParabolicSol` satisfying
   `IsSecondOrderEvolutionSol`;
2. the non-uniform coupled scheme at `σ = 1 / 2` admits a unique solution `(y, w)` satisfying both
   `componentTwoLevel_stability` and `nonuniformThreeLevel_stability`;
3. the uniform three-level scheme at `σ = 1 / 4` admits a unique solution satisfying
   `uniformThreeLevel_stability`. -/
theorem biParabolic_finTwo_nonuniform_stability :
    let h : ℝ := 1 / 3
    let _inst : Fact (0 < h) := ⟨by norm_num⟩
    let D := dirichletLaplacian1DCLM 2 h
    let α : ℝ := 1 / 100
    let C := biParabolicC (H := NumericalAnalysis.DiscreteL2Space (Fin 2) h) α
    let B := biParabolicB D α
    let A := biParabolicA D α
    let u0 := biParabolicInitialGrid 2 h
    let v0 := biParabolicV0 D α u0
    let τ : ℕ → ℝ := randomTimeStep (1 / 10) (1 / 2) (fun k ↦ if Even k then 0 else 1)
    IsSecondOrderEvolutionSol C B A (fun _ ↦ 0) (biParabolicSol D α u0)
      (biParabolicSolDeriv D α u0) (biParabolicSolSecondDeriv D α u0) u0 0 ∧
    (∃! sol : (ℕ → NumericalAnalysis.DiscreteL2Space (Fin 2) h) ×
        (ℕ → NumericalAnalysis.DiscreteL2Space (Fin 2) h),
      IsComponentTwoLevelSol C B A τ (1 / 2) u0 v0 (fun _ ↦ 0) sol.1 sol.2 ∧
      (∀ n : ℕ,
        Real.sqrt (C.deformedNorm (sol.1 (n + 1)) ^ 2 +
            (Ring.inverse A).deformedNorm (sol.2 (n + 1)) ^ 2) ≤
          Real.sqrt (C.deformedNorm u0 ^ 2 + (Ring.inverse A).deformedNorm v0 ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n → IsNonuniformThreeLevelEq C B A τ (fun _ ↦ 0) sol.1 n)) ∧
    (∃ yUnif : ℕ → NumericalAnalysis.DiscreteL2Space (Fin 2) h,
      IsUniformThreeLevelSol C B A (1 / 10) (1 / 4) u0 u0 (fun _ ↦ 0) yUnif ∧
      ∀ n : ℕ, 1 ≤ n →
        (shiftedThreeLevelOp C A (1 / 10) (1 / 4)).deformedNorm
            (((1 / 10 : ℝ)⁻¹) • (yUnif (n + 1) - yUnif n)) ^ 2 +
          A.deformedNorm ((1 / 2 : ℝ) • (yUnif (n + 1) + yUnif n)) ^ 2 ≤
        (shiftedThreeLevelOp C A (1 / 10) (1 / 4)).deformedNorm
            (((1 / 10 : ℝ)⁻¹) • (u0 - u0)) ^ 2 +
          A.deformedNorm ((1 / 2 : ℝ) • (u0 + u0)) ^ 2) := by
  let h : ℝ := 1 / 3
  let _inst : Fact (0 < h) := ⟨by norm_num⟩
  let D := dirichletLaplacian1DCLM 2 h
  let α : ℝ := 1 / 100
  let C := biParabolicC (H := NumericalAnalysis.DiscreteL2Space (Fin 2) h) α
  let B := biParabolicB D α
  let A := biParabolicA D α
  let u0 := biParabolicInitialGrid 2 h
  let v0 := biParabolicV0 D α u0
  let ξ : ℕ → ℝ := fun k ↦ if Even k then 0 else 1
  let τ : ℕ → ℝ := randomTimeStep (1 / 10) (1 / 2) ξ
  have hα_pos : (0 : ℝ) < α := by norm_num [α]
  have hD_sa : IsSelfAdjoint D := isSelfAdjoint_dirichletLaplacian1DCLM 2 h
  let ν_D : ℝ := dirichletLaplacian1DCoercivityConst 2 h
  have hν_pos : 0 < ν_D := dirichletLaplacian1DCoercivityConst_pos 2 (by norm_num [h])
  have hD_coer : ∀ x, ν_D * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ := inner_dirichletLaplacian1DCLM_ge 2 h
  have hC_sa : IsSelfAdjoint C := isSelfAdjoint_biParabolicC α
  have hB_sa : IsSelfAdjoint B := isSelfAdjoint_biParabolicB hD_sa α
  have hA_sa : IsSelfAdjoint A := isSelfAdjoint_biParabolicA hD_sa α
  have hC_coer : ∀ x, α * ‖x‖ ^ 2 ≤ ⟪C x, x⟫_ℝ := biParabolicC_coercive α
  have hB_coer : ∀ x, (1 + 2 * α * ν_D) * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ :=
    biParabolicB_coercive hα_pos.le hD_coer
  have hA_coer : ∀ x, (ν_D + α * ν_D ^ 2) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ :=
    biParabolicA_coercive hD_sa hα_pos.le hν_pos.le hD_coer
  have hC : IsStrictlyPositive C := isStrictlyPositive_biParabolicC hα_pos
  have hB : IsStrictlyPositive B :=
    isStrictlyPositive_biParabolicB hD_sa hα_pos.le hν_pos.le hD_coer
  have hA : IsStrictlyPositive A :=
    isStrictlyPositive_biParabolicA hD_sa hα_pos.le hν_pos hD_coer
  have hB_nn : ∀ z, 0 ≤ ⟪B z, z⟫_ℝ := fun z ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB.nonneg).inner_nonneg_left z
  have hA_nn : ∀ z, 0 ≤ ⟪A z, z⟫_ℝ := fun z ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA.nonneg).inner_nonneg_left z
  have hξ : ∀ k : ℕ, ξ k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    dsimp [ξ]
    split_ifs <;> simp
  have hτ : ∀ k : ℕ, 1 ≤ k → 0 < τ k := fun k _ ↦
    (randomTimeStep_bounds (by norm_num) hξ k 0).2.2.1
  refine ⟨biParabolicSol_isSecondOrderEvolutionSol D hα_pos.ne' u0, ?_, ?_⟩
  · obtain ⟨⟨y, w⟩, hsol, huniq⟩ := existsUnique_componentTwoLevelSol hC hB_sa hB_nn hA_sa hA_nn
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ u0 v0 (fun _ ↦ 0)
    refine ⟨(y, w), ⟨hsol, fun n ↦ ?_, fun n hn ↦
      componentTwoLevel_implies_nonuniformThreeLevel hτ hsol hn⟩, ?_⟩
    · have hest := componentTwoLevel_stability hC hB_nn hA (le_refl (1 / 2 : ℝ)) hτ hsol n
      simpa [C, B, A, u0, v0, h, D, α] using hest
    · rintro ⟨y', w'⟩ ⟨hsol', _, _⟩
      exact huniq (y', w') hsol'
  · obtain ⟨yUnif, hUnif, _⟩ := existsUnique_uniformThreeLevelSol
      hA_sa (by positivity) hA_coer
      hB_sa (by positivity) hB_coer
      hC_sa hα_pos hC_coer
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 4) u0 u0 (fun _ ↦ 0)
    refine ⟨yUnif, hUnif, fun n _ ↦ ?_⟩
    have hest := uniformThreeLevel_stability
      hA_sa (by positivity) hA_coer
      hB_sa (by positivity) hB_coer
      hC_sa hα_pos hC_coer
      (by norm_num : (0 : ℝ) < 1 / 10) (le_refl (1 / 4 : ℝ)) hUnif n
    simpa [C, B, A, u0, h, D, α] using hest

end IntendedDomainWitnesses

section ErrataCounterexamples

/-- Counterexample showing that the two-level inner-product lower bound
`(Bop (y^{n+1} - y^n), y^{n+σ}) ≥ (‖y^{n+1}‖_{Bop} - ‖y^n‖_{Bop}) ‖y^{n+σ}‖_{Bop}` fails when
`‖y^{n+1}‖_{Bop} < ‖y^n‖_{Bop}`, even along an actual Crank–Nicolson (`σ = 1 / 2`) trajectory of
the coupled two-level scheme with self-adjoint `1`-coercive operators `A = B = C = 1`. -/
theorem vectorTwoLevel_inner_sub_counterexample :
    ∃ (C B A : ℝ →L[ℝ] ℝ) (τ : ℕ → ℝ) (u0 v0 : ℝ) (f y w : ℕ → ℝ),
      IsSelfAdjoint A ∧ (∀ x : ℝ, 1 * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) ∧
      IsSelfAdjoint B ∧ (∀ x : ℝ, 1 * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ) ∧
      IsSelfAdjoint C ∧ (∀ x : ℝ, 1 * ‖x‖ ^ 2 ≤ ⟪C x, x⟫_ℝ) ∧
      (∀ k, 1 ≤ k → 0 < τ k) ∧
      IsComponentTwoLevelSol C B A τ (1 / 2) u0 v0 f y w ∧
      IsVectorTwoLevelSol (blockDiagOp C A) (blockStateOp B) τ (1 / 2)
        (WithLp.toLp 2 (u0, v0)) (fun k ↦ blockForcing A (f k))
        (fun k ↦ WithLp.toLp 2 (y k, w k)) ∧
      let Bop := blockDiagOp C A
      let yVec : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦ WithLp.toLp 2 (y k, w k)
      ⟪Bop (yVec 1 - yVec 0), twoLevelWeight (1 / 2) (yVec 0) (yVec 1)⟫_ℝ <
        (Bop.deformedNorm (yVec 1) - Bop.deformedNorm (yVec 0)) *
          Bop.deformedNorm (twoLevelWeight (1 / 2) (yVec 0) (yVec 1)) := by
  let I : ℝ →L[ℝ] ℝ := 1
  have hI_sa : IsSelfAdjoint I := by rw [IsSelfAdjoint, star_one]
  have hI_coer : ∀ x : ℝ, 1 * ‖x‖ ^ 2 ≤ ⟪I x, x⟫_ℝ := fun x ↦ by simp [I]
  have hI_nn : ∀ x : ℝ, 0 ≤ ⟪I x, x⟫_ℝ := fun x ↦
    (mul_nonneg zero_le_one (sq_nonneg ‖x‖)).trans (hI_coer x)
  have hI_sp : IsStrictlyPositive I := isStrictlyPositive_one
  let τ : ℕ → ℝ := fun _ ↦ 2
  have hτ : ∀ k : ℕ, 1 ≤ k → 0 < τ k := fun _ _ ↦ by norm_num [τ]
  let f : ℕ → ℝ := fun _ ↦ 3 / 2
  obtain ⟨⟨y, w⟩, hcomp, _⟩ := existsUnique_componentTwoLevelSol hI_sp hI_sa hI_nn hI_sa hI_nn
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hτ 0 (-2) f
  have hvec : IsVectorTwoLevelSol (blockDiagOp I I) (blockStateOp I) τ (1 / 2)
      (WithLp.toLp 2 (0, -2)) (fun k ↦ blockForcing I (f k))
      (fun k ↦ WithLp.toLp 2 (y k, w k)) :=
    (componentTwoLevel_iff_vectorTwoLevel hI_sp τ
      (fun k hk ↦ (hτ k hk).ne') (1 / 2) 0 (-2) f y w).mp hcomp
  refine ⟨I, I, I, τ, 0, -2, f, y, w, hI_sa, hI_coer, hI_sa, hI_coer, hI_sa, hI_coer, hτ,
    hcomp, hvec, ?_⟩
  rcases (isComponentTwoLevelSol_iff I I I τ (1 / 2) 0 (-2) f y w).mp hcomp with ⟨hy0, hw0, heq⟩
  have h0 := heq 0
  simp only [I, τ, f, hy0, hw0, one_apply_eq_self, twoLevelWeight_apply, smul_eq_mul] at h0
  have hy1 : y 1 = -1 / 3 := by linarith [h0.1, h0.2]
  have hw1 : w 1 = 4 / 3 := by linarith [h0.1, h0.2]
  let Bop := blockDiagOp I I
  let yVec : ℕ → WithLp 2 (ℝ × ℝ) := fun k ↦ WithLp.toLp 2 (y k, w k)
  change ⟪Bop (yVec 1 - yVec 0), twoLevelWeight (1 / 2) (yVec 0) (yVec 1)⟫_ℝ <
    (Bop.deformedNorm (yVec 1) - Bop.deformedNorm (yVec 0)) *
      Bop.deformedNorm (twoLevelWeight (1 / 2) (yVec 0) (yVec 1))
  have hinv : Ring.inverse I = 1 := Ring.inverse_one _
  have hinner :
      ⟪Bop (yVec 1 - yVec 0), twoLevelWeight (1 / 2) (yVec 0) (yVec 1)⟫_ℝ = -19 / 18 := by
    simp only [Bop, yVec, twoLevelWeight_apply, blockDiagOp_apply, hinv, I, one_apply_eq_self,
      WithLp.prod_inner_apply, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      RCLike.inner_apply, conj_trivial, hy0, hw0, hy1, hw1]
    norm_num
  have hnorm0 : Bop.deformedNorm (yVec 0) = 2 := by
    rw [blockDiagOp_deformedNorm hI_sp hI_sp]
    simp only [yVec, WithLp.toLp_fst, WithLp.toLp_snd, hinv, I,
      ContinuousLinearMap.deformedNorm_one, Real.norm_eq_abs, hy0, hw0]
    rw [show |(0 : ℝ)| ^ 2 + |(-2 : ℝ)| ^ 2 = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hnorm1 : (4 / 3 : ℝ) ≤ Bop.deformedNorm (yVec 1) := by
    rw [blockDiagOp_deformedNorm hI_sp hI_sp]
    simp only [yVec, WithLp.toLp_fst, WithLp.toLp_snd, hinv, I,
      ContinuousLinearMap.deformedNorm_one, Real.norm_eq_abs, hy1, hw1]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  have hnorm_w_nn : 0 ≤ Bop.deformedNorm (twoLevelWeight (1 / 2) (yVec 0) (yVec 1)) :=
    ContinuousLinearMap.deformedNorm_nonneg _ _
  have hnorm_w_le : Bop.deformedNorm (twoLevelWeight (1 / 2) (yVec 0) (yVec 1)) ≤ 1 / 2 := by
    rw [blockDiagOp_deformedNorm hI_sp hI_sp]
    simp only [yVec, twoLevelWeight_apply, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul, hinv, I,
      ContinuousLinearMap.deformedNorm_one, Real.norm_eq_abs, hy0, hw0, hy1, hw1]
    rw [Real.sqrt_le_iff]
    norm_num
  rw [hinner, hnorm0]
  nlinarith

/-- Counterexample showing that the unparenthesized operator-exponential formula
`(1 + α • (1 - exp (-t / α) • D)) (exp (-t • D) u₀)` fails the initial condition `u(0) = u₀`:
on `H = ℝ`, `D = 2 • 1`, `α = 1`, `u₀ = 1`, evaluating at `t = 0` yields `0 ≠ 1`. -/
theorem biParabolic_unparenthesized_exp_counterexample :
    ∃ (D : ℝ →L[ℝ] ℝ) (α : ℝ) (u0 : ℝ),
      IsSelfAdjoint D ∧ (∀ x : ℝ, 2 * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ) ∧ 0 < α ∧
      ((1 : ℝ →L[ℝ] ℝ) + α • ((1 : ℝ →L[ℝ] ℝ) - Real.exp (-(0 : ℝ) / α) • D))
        (NormedSpace.exp (-((0 : ℝ) • D)) u0) ≠ u0 := by
  let D : ℝ →L[ℝ] ℝ := (2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)
  have hD_sa : IsSelfAdjoint D := by
    rw [IsSelfAdjoint, star_smul, star_one, star_trivial]
  have hD_coer : ∀ x : ℝ, 2 * ‖x‖ ^ 2 ≤ ⟪D x, x⟫_ℝ := fun x ↦ by
    simp only [D, smul_apply, one_apply_eq_self, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, le_refl]
  refine ⟨D, 1, 1, hD_sa, hD_coer, zero_lt_one, ?_⟩
  simp only [D, add_apply, smul_apply, sub_apply, one_apply_eq_self, neg_zero, zero_div,
    Real.exp_zero, zero_smul, NormedSpace.exp_zero]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2303_00421
