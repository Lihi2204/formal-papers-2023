module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob C. Vandenberg, Mark B. Flegg, "Turing
   pattern or system heterogeneity? A numerical continuation approach to assessing the role of
   Turing instabilities in heterogeneous reaction-diffusion systems", arXiv:2301.08373 (v1),
   https://arxiv.org/abs/2301.08373v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NeumannBVP.Composition
public import PaperLib.Analysis.ODE.NeumannBVP.Spectral
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2301_08373.IntervalBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Base State Continuation, Linearized Invertibility, and Fredholm Obstructions

Formalization of the combined Neumann steady-state operator $\Phi(\theta, \mathbf{u})$, its
large-$\gamma$ reaction-residual bound, its linearized Jacobian operator
$\bar{\mathbf{J}}_\theta(\mathbf{u})$ and strict Fréchet differentiability, Fourier cosine modal
invertibility via $\mathsf{A}_m$, local existence, uniqueness, and tangent formula via the
Banach-space Implicit Function Theorem, the forward-Euler continuation predictor, Fredholm
alternative solvability obstructions, and the two Section 2.1 source-errata witnesses from
Vandenberg and Flegg (`arXiv:2301.08373v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08373.steadyStateCombinedOp`,
  `steadyStateCombinedOp_zero_constL_eq_zero_iff`,
  `isParameterizedSteadyState_of_steadyStateCombinedOp_eq_zero`,
  `reactionResidual_eq_of_isParameterizedSteadyState`,
  `norm_reactionResidual_le_of_isParameterizedSteadyState`.
* `Papers.arxiv_2301_08373.steadyStateJacobianOp`, `steadyStateParamDeriv`,
  `steadyStateCombinedFDeriv`, `hasStrictFDerivAt_steadyStateCombinedOp`,
  `hasFDerivAt_steadyStateCombinedOp`, `hasStrictFDerivAt_steadyStateCombinedOp_snd`,
  `hasStrictDerivAt_steadyStateCombinedOp_fst`.
* `Papers.arxiv_2301_08373.steadyStateJacobianOp_zero_cosineMode`,
  `steadyStateJacobianOp_zero_cosineMode_eigenvector`,
  `not_isInvertible_steadyStateJacobianOp_zero_of_det_eq_zero`,
  `isInvertible_steadyStateJacobianOp_zero_iff`,
  `det_ne_zero_of_isInvertible_steadyStateJacobianOp_zero`.
* `Papers.arxiv_2301_08373.exists_local_baseState_continuation`,
  `exists_local_parameterizedSteadyState_continuation_intervalDomain`,
  `steadyStateJacobianOp_apply_deriv_add_paramDeriv_eq_zero`,
  `deriv_eq_neg_symm_of_steadyStateCombinedOp_eq_zero`, `eulerContinuationStep`,
  `eulerContinuationStep_eq_add_deriv`, `hasDerivAt_sub_eulerContinuationStep`.
* `Papers.arxiv_2301_08373.integral_dotProduct_het_eq_zero_of_continuation`,
  `turingBaseStateBranch_tendsto_zero`, `exists_discontinuous_at_zero_branch_counterexample`,
  `not_isInvertible_steadyStateJacobianOp_zero_homReaction`,
  `not_exists_hasDerivAt_continuation_zero_homReaction_of_integral_ne_zero`,
  `exists_turingBaseState_with_zero_homReaction`.

## Source correspondence

* – (`main.tex:228–239`) and large-$\gamma$ leading-order
  reaction balance (`main.tex:648`): `steadyStateCombinedOp`,
  `steadyStateCombinedOp_zero_constL_eq_zero_iff`,
  `isParameterizedSteadyState_of_steadyStateCombinedOp_eq_zero`,
  `reactionResidual_eq_of_isParameterizedSteadyState`,
  `norm_reactionResidual_le_of_isParameterizedSteadyState`,
  `reactionResidual_eq_of_steadyStateCombinedOp_eq_zero`,
  `norm_reactionResidual_le_of_steadyStateCombinedOp_eq_zero`.
*  (`main.tex:251–263`): `steadyStateJacobianOp`, `steadyStateParamDeriv`,
  `steadyStateCombinedFDeriv`, `hasStrictFDerivAt_steadyStateCombinedOp`,
  `hasStrictFDerivAt_steadyStateCombinedOp_snd`, `hasStrictDerivAt_steadyStateCombinedOp_fst`.
* Modal action and invertibility of $\bar{\mathbf{J}}_0(\mathbf{u}_0)$ (`main.tex:261–263,
  346–360`): `steadyStateJacobianOp_zero_cosineMode`,
  `steadyStateJacobianOp_zero_cosineMode_eigenvector`,
  `not_isInvertible_steadyStateJacobianOp_zero_of_det_eq_zero`,
  `isInvertible_steadyStateJacobianOp_zero_iff`,
  `det_ne_zero_of_isInvertible_steadyStateJacobianOp_zero`.
* Banach-space IFT local continuation (`main.tex:243–245, 261–263`) and forward-Euler predictor
   (`main.tex:596–602`): `exists_local_baseState_continuation`,
  `exists_local_parameterizedSteadyState_continuation_intervalDomain`,
  `steadyStateJacobianOp_apply_deriv_add_paramDeriv_eq_zero`,
  `deriv_eq_neg_symm_of_steadyStateCombinedOp_eq_zero`, `eulerContinuationStep`,
  `eulerContinuationStep_eq_add_deriv`, `hasDerivAt_sub_eulerContinuationStep`.
* Fredholm alternative solvability condition (`main.tex:362–368`):
  `integral_dotProduct_het_eq_zero_of_continuation`.

## Formalization Notes

* Continuity at $\theta = 0$ in  (`main.tex:279–284` vs. `main.tex:233,
  241`): `turingBaseStateBranch_tendsto_zero` and
  `exists_discontinuous_at_zero_branch_counterexample` (`README.md#formalization-notes`).
* Solvability under the naive decomposition $\hat{\mathbf{F}} = \mathbf{0}, \mathbf{G} =
  \mathbf{F}$ (`main.tex:288`): `not_isInvertible_steadyStateJacobianOp_zero_homReaction`,
  `not_exists_hasDerivAt_continuation_zero_homReaction_of_integral_ne_zero`, and
  `exists_turingBaseState_with_zero_homReaction` (`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08373

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Matrix Real Topology

/-! ### 1. Combined steady-state operator $\Phi(\theta, \mathbf{u})$ and large-$\gamma$ residual -/

section CombinedOperator

/-- Combined interior-and-boundary steady-state operator
$\Phi(\theta, \mathbf{u}) = (\mathsf{D}\mathbf{u}'' + \gamma(\hat{\mathbf{F}}(\mathbf{u}) +
\theta \mathbf{G}(\mathbf{u}, x)), \mathbf{u}'(a), \mathbf{u}'(b))$ on
$\mathbb{R} \times C^2([a, b], \mathbb{R}^{N_s})$. -/
def steadyStateCombinedOp (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)) (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (qu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ)) :
    C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ) :=
  (⟨fun x i ↦ D i * qu.2.secondDerivMap x i,
      continuous_pi fun i ↦
        continuous_const.mul ((continuous_apply i).comp qu.2.secondDerivMap.continuous)⟩ +
      γ • ODE.nemytskiiMap
        (fun (q : ℝ × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦ Fhat q.2 + q.1 • G q.2 x)
        (qu.1, qu.2.toContinuousMap),
    ODE.C2Interval.neumannBCL hab qu.2)

theorem steadyStateCombinedOp_def (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)) (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (qu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ)) :
    steadyStateCombinedOp a b hab Ns D γ Fhat G qu =
      (⟨fun x i ↦ D i * qu.2.secondDerivMap x i,
          continuous_pi fun i ↦
            continuous_const.mul ((continuous_apply i).comp qu.2.secondDerivMap.continuous)⟩ +
          γ • ODE.nemytskiiMap
            (fun (q : ℝ × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦ Fhat q.2 + q.1 • G q.2 x)
            (qu.1, qu.2.toContinuousMap),
        ODE.C2Interval.neumannBCL hab qu.2) := by rfl

@[simp, grind =]
theorem steadyStateCombinedOp_snd (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)) (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (qu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ)) :
    (steadyStateCombinedOp a b hab Ns D γ Fhat G qu).2 =
      ODE.C2Interval.neumannBCL hab qu.2 := by rfl

/-- Pointwise evaluation of the interior component of `steadyStateCombinedOp` when the reaction
composite along `u` is continuous on `[a, b]`. -/
@[simp]
theorem steadyStateCombinedOp_fst_apply (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ)
    (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)) (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (θ : ℝ) (u : ODE.C2Interval a b (Fin Ns → ℝ))
    (hcont : Continuous (fun x : Set.Icc a b ↦ Fhat (u x) + θ • G (u x) x)) (x : Set.Icc a b) :
    (steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u)).1 x =
      fun i ↦ D i * u.secondDerivMap x i + γ * (Fhat (u x) i + θ * G (u x) x i) := by
  have hn := ODE.nemytskiiMap_apply
    (Φ := fun (q : ℝ × (Fin Ns → ℝ)) (y : Set.Icc a b) ↦ Fhat q.2 + q.1 • G q.2 y)
    (q := (θ, u.toContinuousMap)) hcont x
  ext i
  simp only [steadyStateCombinedOp_def, ContinuousMap.add_apply, ContinuousMap.coe_mk,
    ContinuousMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hn]; rfl

/-- Every homogeneous steady state $\mathbf{u}_0$ ($\hat{\mathbf{F}}(\mathbf{u}_0) = \mathbf{0}$)
satisfies $\Phi(0, \mathbf{u}_0) = \mathbf{0}$. -/
theorem steadyStateCombinedOp_zero_constL_of_isHomogeneousSteadyState {a b : ℝ} (hab : a ≤ b)
    {Ns : ℕ} (D : Fin Ns → ℝ) (γ : ℝ) {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) {u0 : Fin Ns → ℝ}
    (hu0 : IsHomogeneousSteadyState Fhat u0) :
    steadyStateCombinedOp a b hab Ns D γ Fhat G (0, ODE.C2Interval.constL u0) = 0 := by
  have hcont : Continuous (fun x : Set.Icc a b ↦
      Fhat (ODE.C2Interval.constL u0 x) + (0 : ℝ) • G (ODE.C2Interval.constL u0 x) x) := by
    simpa [zero_smul] using (continuous_const : Continuous fun _ : Set.Icc a b ↦ Fhat u0)
  rw [isHomogeneousSteadyState_iff] at hu0
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (by simp [ODE.C2Interval.neumannBCL_apply])
  rw [steadyStateCombinedOp_fst_apply a b hab Ns D γ Fhat G 0 (ODE.C2Interval.constL u0) hcont]
  ext i; simp [hu0]

/-- At $\theta = 0$ and a constant profile $\mathbf{u}_0$ (with $a \le b$ and $\gamma \ne 0$),
$\Phi(0, \mathbf{u}_0) = \mathbf{0}$ if and only if $\hat{\mathbf{F}}(\mathbf{u}_0) =
\mathbf{0}$. -/
theorem steadyStateCombinedOp_zero_constL_eq_zero_iff {a b : ℝ} (hab : a ≤ b) {Ns : ℕ}
    (D : Fin Ns → ℝ) {γ : ℝ} (hγ : γ ≠ 0) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (u0 : Fin Ns → ℝ) :
    steadyStateCombinedOp a b hab Ns D γ Fhat G (0, ODE.C2Interval.constL u0) = 0 ↔
      IsHomogeneousSteadyState Fhat u0 := by
  have hcont : Continuous (fun x : Set.Icc a b ↦
      Fhat (ODE.C2Interval.constL u0 x) + (0 : ℝ) • G (ODE.C2Interval.constL u0 x) x) := by
    simpa [zero_smul] using (continuous_const : Continuous fun _ : Set.Icc a b ↦ Fhat u0)
  refine ⟨fun h ↦ ?_, steadyStateCombinedOp_zero_constL_of_isHomogeneousSteadyState hab D γ G⟩
  rw [isHomogeneousSteadyState_iff]
  have hx := congrArg (fun p ↦ p.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) h
  rw [steadyStateCombinedOp_fst_apply a b hab Ns D γ Fhat G 0 (ODE.C2Interval.constL u0) hcont]
    at hx
  ext i
  have hi := congrFun hx i
  simp only [ODE.C2Interval.secondDerivMap_constL, ContinuousMap.zero_apply, Pi.zero_apply,
    mul_zero, zero_add, ODE.C2Interval.constL_apply, zero_mul, add_zero, Prod.fst_zero,
    mul_eq_zero] at hi
  exact hi.resolve_left hγ

/-- Any zero `(θ, u)` of `steadyStateCombinedOp` on `[0, 1]` whose reaction composite is
continuous extends via `c2IntervalExtend1D` to a genuine `IsParameterizedSteadyState` on
`TauCeti.PDE.intervalDomain 0 1`. -/
theorem isParameterizedSteadyState_of_steadyStateCombinedOp_eq_zero {Ns : ℕ}
    (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
    (G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ)) (θ : ℝ)
    (u : ODE.C2Interval 0 1 (Fin Ns → ℝ))
    (hcont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      Fhat (u x) + θ • G (u x) (lineEquiv1D (x : ℝ))))
    (hsol : steadyStateCombinedOp 0 1 zero_le_one Ns D γ Fhat
      (fun v x ↦ G v (lineEquiv1D (x : ℝ))) (θ, u) = 0) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D D γ Fhat G θ
      (c2IntervalExtend1D u) := by
  refine isParameterizedSteadyState_c2IntervalExtend1D_of_eq D γ Fhat G θ u (fun s i ↦ ?_)
    (congrArg Prod.snd hsol)
  have hs := congrFun (congrArg (fun p ↦ p.1 s) hsol) i
  rwa [steadyStateCombinedOp_fst_apply 0 1 zero_le_one Ns D γ Fhat
    (fun v x ↦ G v (lineEquiv1D (x : ℝ))) θ u hcont s] at hs

/-- Exact reaction-residual identity for any parameterized steady state with $\gamma \ne 0$:
$\hat{F}_i(\mathbf{u}(\mathbf{x})) + \theta G_i(\mathbf{u}(\mathbf{x}), \mathbf{x}) =
-\gamma^{-1} D_i \Delta u_i(\mathbf{x})$. -/
theorem reactionResidual_eq_of_isParameterizedSteadyState {d Ns : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Fin Ns → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} {θ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hu : IsParameterizedSteadyState Ω n D γ Fhat G θ u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _)) (i : Fin Ns) :
    Fhat (u x) i + θ * G (u x) x i = -γ⁻¹ * (D i * Δ (fun y ↦ u y i) x) := by
  have hpde := ((isParameterizedSteadyState_iff Ω n D γ Fhat G θ u).mp hu).2.1 x hx i
  exact eq_of_sub_eq_zero (by field_simp [hγ]; linarith)

/-- Large-$\gamma$ $O(|\gamma|^{-1})$ reaction-residual bound: for any parameterized steady state
with $\gamma \ne 0$, if $|D_i \Delta u_i(\mathbf{x})| \le C$ across species, then
$\|\hat{\mathbf{F}}(\mathbf{u}(\mathbf{x})) + \theta \mathbf{G}(\mathbf{u}(\mathbf{x}),
\mathbf{x})\|_\infty \le |\gamma|^{-1} C$. -/
theorem norm_reactionResidual_le_of_isParameterizedSteadyState {d Ns : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Fin Ns → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)} {θ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hu : IsParameterizedSteadyState Ω n D γ Fhat G θ u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _))
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ i : Fin Ns, |D i * Δ (fun y ↦ u y i) x| ≤ C) :
    ‖Fhat (u x) + θ • G (u x) x‖ ≤ |γ|⁻¹ * C := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg γ)) hC)]
  intro i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    reactionResidual_eq_of_isParameterizedSteadyState hγ hu hx i, abs_mul (-γ⁻¹), abs_neg, abs_inv]
  exact mul_le_mul_of_nonneg_left (hbdd i) (inv_nonneg.mpr (abs_nonneg γ))

/-- Exact reaction-residual identity on `[a, b]` for any zero `(θ, u)` of
`steadyStateCombinedOp` with $\gamma \ne 0$. -/
theorem reactionResidual_eq_of_steadyStateCombinedOp_eq_zero {a b : ℝ} (hab : a ≤ b) {Ns : ℕ}
    {D : Fin Ns → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)} {θ : ℝ}
    {u : ODE.C2Interval a b (Fin Ns → ℝ)}
    (hcont : Continuous (fun x : Set.Icc a b ↦ Fhat (u x) + θ • G (u x) x))
    (hsol : steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u) = 0)
    (x : Set.Icc a b) (i : Fin Ns) :
    Fhat (u x) i + θ * G (u x) x i = -γ⁻¹ * (D i * u.secondDerivMap x i) := by
  have hx := congrFun (congrArg (fun p ↦ p.1 x) hsol) i
  rw [steadyStateCombinedOp_fst_apply a b hab Ns D γ Fhat G θ u hcont x] at hx
  simp only [Prod.fst_zero, ContinuousMap.zero_apply, Pi.zero_apply] at hx
  exact eq_of_sub_eq_zero (by field_simp [hγ]; linarith)

/-- Large-$\gamma$ $O(|\gamma|^{-1})$ reaction-residual bound on `[a, b]` for any zero `(θ, u)` of
`steadyStateCombinedOp`: if $|D_i u''_i(x)| \le C$ for all $i$, then
$\|\hat{\mathbf{F}}(\mathbf{u}(x)) + \theta \mathbf{G}(\mathbf{u}(x), x)\|_\infty \le
|\gamma|^{-1} C$. -/
theorem norm_reactionResidual_le_of_steadyStateCombinedOp_eq_zero {a b : ℝ} (hab : a ≤ b) {Ns : ℕ}
    {D : Fin Ns → ℝ} {γ : ℝ} (hγ : γ ≠ 0) {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)} {θ : ℝ}
    {u : ODE.C2Interval a b (Fin Ns → ℝ)}
    (hcont : Continuous (fun x : Set.Icc a b ↦ Fhat (u x) + θ • G (u x) x))
    (hsol : steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u) = 0)
    (x : Set.Icc a b) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ i : Fin Ns, |D i * u.secondDerivMap x i| ≤ C) :
    ‖Fhat (u x) + θ • G (u x) x‖ ≤ |γ|⁻¹ * C := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg γ)) hC)]
  intro i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    reactionResidual_eq_of_steadyStateCombinedOp_eq_zero hab hγ hcont hsol x i, abs_mul (-γ⁻¹),
    abs_neg, abs_inv]
  exact mul_le_mul_of_nonneg_left (hbdd i) (inv_nonneg.mpr (abs_nonneg γ))

end CombinedOperator

/-! ### 2. Linearized Jacobian operator $\bar{\mathbf{J}}_\theta(\mathbf{u})$ and strict Fréchet
differentiability -/

section LinearizedJacobian

private lemma continuous_mulVecLin_toCLM (Ns : ℕ) :
    Continuous (fun M : Matrix (Fin Ns) (Fin Ns) ℝ ↦
      (Matrix.mulVecLin M).toContinuousLinearMap) := by
  let L : Matrix (Fin Ns) (Fin Ns) ℝ →ₗ[ℝ] ((Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) :=
    { toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp }
  exact L.continuous_of_finiteDimensional

/-- Linearized steady-state Jacobian operator $\bar{\mathbf{J}}_\theta(\mathbf{u})$ on
$C^2([a, b], \mathbb{R}^{N_s})$, acting by
$\delta\mathbf{u} \mapsto (\mathsf{D}\delta\mathbf{u}'' + \gamma(\mathbf{j}_{\hat{\mathbf{F}}}
(\mathbf{u}) + \theta \mathbf{j}_{\mathbf{G}}(\mathbf{u}, x))\delta\mathbf{u},
\delta\mathbf{u}'(a), \delta\mathbf{u}'(b))$ whenever the spatial coupling matrix is continuous
along $\mathbf{u}$. -/
def steadyStateJacobianOp (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (θ : ℝ) (u : ODE.C2Interval a b (Fin Ns → ℝ)) :
    ODE.C2Interval a b (Fin Ns → ℝ) →L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ) :=
  ODE.neumannLinearOp a b hab Ns D 0 +
    (ContinuousLinearMap.inl ℝ C(Set.Icc a b, Fin Ns → ℝ) ((Fin Ns → ℝ) × (Fin Ns → ℝ))).comp
      ((ODE.nemytskiiDerivCLM
        (fun (q : ℝ × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦
          ((Matrix.mulVecLin (γ • (JFhat q.2 + q.1 • JG q.2 x))).toContinuousLinearMap).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ)))
        θ u.toContinuousMap).comp
        ((ContinuousLinearMap.inr ℝ ℝ C(Set.Icc a b, Fin Ns → ℝ)).comp
          ODE.C2Interval.toContinuousMapL))

theorem steadyStateJacobianOp_def (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (θ : ℝ) (u : ODE.C2Interval a b (Fin Ns → ℝ)) :
    steadyStateJacobianOp a b hab Ns D γ JFhat JG θ u =
      ODE.neumannLinearOp a b hab Ns D 0 +
        (ContinuousLinearMap.inl ℝ C(Set.Icc a b, Fin Ns → ℝ)
          ((Fin Ns → ℝ) × (Fin Ns → ℝ))).comp
          ((ODE.nemytskiiDerivCLM
            (fun (q : ℝ × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦
              ((Matrix.mulVecLin (γ • (JFhat q.2 + q.1 • JG q.2 x))).toContinuousLinearMap).comp
                (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ)))
            θ u.toContinuousMap).comp
            ((ContinuousLinearMap.inr ℝ ℝ C(Set.Icc a b, Fin Ns → ℝ)).comp
              ODE.C2Interval.toContinuousMapL)) := by rfl

@[simp, grind =]
theorem steadyStateJacobianOp_snd_apply (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (θ : ℝ) (u δu : ODE.C2Interval a b (Fin Ns → ℝ)) :
    (steadyStateJacobianOp a b hab Ns D γ JFhat JG θ u δu).2 =
      ODE.C2Interval.neumannBCL hab δu := by
  simp [steadyStateJacobianOp_def, ODE.C2Interval.neumannBCL_apply]

/-- Pointwise evaluation of the interior differential component of `steadyStateJacobianOp` when
the spatial Jacobian matrix along `u` is continuous on `[a, b]`. -/
theorem steadyStateJacobianOp_fst_apply (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (θ : ℝ) (u : ODE.C2Interval a b (Fin Ns → ℝ))
    (hcont : Continuous (fun x : Set.Icc a b ↦ γ • (JFhat (u x) + θ • JG (u x) x)))
    (δu : ODE.C2Interval a b (Fin Ns → ℝ)) (x : Set.Icc a b) :
    (steadyStateJacobianOp a b hab Ns D γ JFhat JG θ u δu).1 x =
      fun i ↦ D i * δu.secondDerivMap x i +
        ((γ • (JFhat (u x) + θ • JG (u x) x)) *ᵥ δu x) i := by
  let DΦ : ℝ × (Fin Ns → ℝ) → Set.Icc a b → (ℝ × (Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) :=
    fun q y ↦ ((Matrix.mulVecLin (γ • (JFhat q.2 + q.1 • JG q.2 y))).toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))
  have hclm : Continuous (fun y : Set.Icc a b ↦ DΦ (θ, u.toContinuousMap y) y) := by
    let compSnd : ((Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) →L[ℝ]
        (ℝ × (Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) :=
      ContinuousLinearMap.compL ℝ (ℝ × (Fin Ns → ℝ)) (Fin Ns → ℝ) (Fin Ns → ℝ)
        |>.flip (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))
    exact compSnd.continuous.comp ((continuous_mulVecLin_toCLM Ns).comp hcont)
  have hn := ODE.nemytskiiDerivCLM_apply (DΦ := DΦ) (p₀ := θ) (u₀ := u.toContinuousMap) hclm
    (0, δu.toContinuousMap) x
  ext i
  rw [steadyStateJacobianOp_def, add_apply, Prod.fst_add, ContinuousMap.add_apply,
    Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ODE.C2Interval.toContinuousMapL_apply, ContinuousLinearMap.inr_apply,
    ODE.neumannLinearOp_fst_apply, Matrix.zero_mulVec]
  dsimp only
  rw [Pi.zero_apply, add_zero]
  change D i * δu.secondDerivMap x i +
      (ODE.nemytskiiDerivCLM DΦ θ u.toContinuousMap (0, δu.toContinuousMap) x) i = _
  rw [hn]; rfl

/-- At $\theta = 0$ and a constant profile $\mathbf{u}_0$, `steadyStateJacobianOp` reduces to the
constant-coefficient linear Neumann operator `ODE.neumannLinearOp` with coupling matrix
$\gamma \mathbf{j}_{\hat{\mathbf{F}}}(\mathbf{u}_0)$. -/
@[simp]
theorem steadyStateJacobianOp_zero_constL (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ)
    (γ : ℝ) (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ) (u0 : Fin Ns → ℝ) :
    steadyStateJacobianOp a b hab Ns D γ JFhat JG 0 (ODE.C2Interval.constL u0) =
      ODE.neumannLinearOp a b hab Ns D (γ • JFhat u0) := by
  have hcont : Continuous (fun x : Set.Icc a b ↦
      γ • (JFhat (ODE.C2Interval.constL u0 x) +
        (0 : ℝ) • JG (ODE.C2Interval.constL u0 x) x)) := by
    simpa [zero_smul] using (continuous_const : Continuous fun _ : Set.Icc a b ↦ γ • JFhat u0)
  ext δu : 1
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (by simp [ODE.C2Interval.neumannBCL_apply])
  rw [steadyStateJacobianOp_fst_apply a b hab Ns D γ JFhat JG 0 (ODE.C2Interval.constL u0) hcont]
  ext i; simp [zero_smul]

/-- Parameter partial derivative $\frac{\partial \Phi}{\partial \theta}(\theta, \mathbf{u}) =
(\gamma \mathbf{G}(\mathbf{u}(\cdot), \cdot), \mathbf{0}, \mathbf{0})$ on `[a, b]`. -/
def steadyStateParamDeriv (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (u : ODE.C2Interval a b (Fin Ns → ℝ)) :
    C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ) :=
  (γ • ODE.nemytskiiMap (fun (q : Unit × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦ G q.2 x)
    ((), u.toContinuousMap), (0, 0))

theorem steadyStateParamDeriv_def (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (u : ODE.C2Interval a b (Fin Ns → ℝ)) :
    steadyStateParamDeriv a b Ns γ G u =
      (γ • ODE.nemytskiiMap (fun (q : Unit × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦ G q.2 x)
        ((), u.toContinuousMap), (0, 0)) := by rfl

@[simp, grind =]
theorem steadyStateParamDeriv_snd (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (u : ODE.C2Interval a b (Fin Ns → ℝ)) :
    (steadyStateParamDeriv a b Ns γ G u).2 = (0, 0) := by rfl

@[simp]
theorem steadyStateParamDeriv_fst_apply (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (u : ODE.C2Interval a b (Fin Ns → ℝ))
    (hcont : Continuous (fun x : Set.Icc a b ↦ G (u x) x)) (x : Set.Icc a b) :
    (steadyStateParamDeriv a b Ns γ G u).1 x = γ • G (u x) x := by
  have hn := ODE.nemytskiiMap_apply
    (Φ := fun (q : Unit × (Fin Ns → ℝ)) (y : Set.Icc a b) ↦ G q.2 y)
    (q := ((), u.toContinuousMap)) hcont x
  simp only [steadyStateParamDeriv_def, ContinuousMap.smul_apply, hn]

/-- Explicit ContinuousMap representation of `steadyStateParamDeriv` when `x ↦ G (u x) x` is
continuous. -/
theorem steadyStateParamDeriv_eq_of_continuous (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (u : ODE.C2Interval a b (Fin Ns → ℝ))
    (hcont : Continuous (fun x : Set.Icc a b ↦ G (u x) x)) :
    steadyStateParamDeriv a b Ns γ G u = (γ • ⟨fun x ↦ G (u x) x, hcont⟩, (0, 0)) := by
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) rfl
  rw [steadyStateParamDeriv_fst_apply a b Ns γ G u hcont x]; rfl

/-- Total Fréchet derivative operator $D\Phi(\theta_0, \mathbf{u}_0)(\delta\theta,
\delta\mathbf{u}) = \bar{\mathbf{J}}_{\theta_0}(\mathbf{u}_0)\delta\mathbf{u} +
\delta\theta \, \frac{\partial \Phi}{\partial \theta}(\theta_0, \mathbf{u}_0)$. -/
def steadyStateCombinedFDeriv (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (θ0 : ℝ) (u0 : ODE.C2Interval a b (Fin Ns → ℝ)) :
    (ℝ × ODE.C2Interval a b (Fin Ns → ℝ)) →L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ) :=
  (steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 u0).comp
      (ContinuousLinearMap.snd ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ))) +
    (ContinuousLinearMap.fst ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ))).smulRight
      (steadyStateParamDeriv a b Ns γ G u0)

theorem steadyStateCombinedFDeriv_def (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (θ0 : ℝ) (u0 : ODE.C2Interval a b (Fin Ns → ℝ)) :
    steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G θ0 u0 =
      (steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 u0).comp
          (ContinuousLinearMap.snd ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ))) +
        (ContinuousLinearMap.fst ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ))).smulRight
          (steadyStateParamDeriv a b Ns γ G u0) := by rfl

@[simp, grind =]
theorem steadyStateCombinedFDeriv_apply (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (θ0 : ℝ) (u0 : ODE.C2Interval a b (Fin Ns → ℝ))
    (δqu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ)) :
    steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G θ0 u0 δqu =
      steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 u0 δqu.2 +
        δqu.1 • steadyStateParamDeriv a b Ns γ G u0 := by rfl

@[simp]
theorem steadyStateCombinedFDeriv_comp_inr (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ)
    (γ : ℝ) (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (θ0 : ℝ) (u0 : ODE.C2Interval a b (Fin Ns → ℝ)) :
    (steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G θ0 u0).comp
        (ContinuousLinearMap.inr ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ))) =
      steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 u0 := by
  ext δu : 1; simp

theorem steadyStateCombinedFDeriv_comp_inl_apply (a b : ℝ) (hab : a ≤ b) (Ns : ℕ) (D : Fin Ns → ℝ)
    (γ : ℝ) (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (θ0 : ℝ) (u0 : ODE.C2Interval a b (Fin Ns → ℝ)) (δθ : ℝ) :
    ((steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G θ0 u0).comp
        (ContinuousLinearMap.inl ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ)))) δθ =
      δθ • steadyStateParamDeriv a b Ns γ G u0 := by simp

private lemma steadyStateCombinedOp_eq_linear_add_nemytskii (a b : ℝ) (hab : a ≤ b) (Ns : ℕ)
    (D : Fin Ns → ℝ) (γ : ℝ) (Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ))
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    (qu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ)) :
    steadyStateCombinedOp a b hab Ns D γ Fhat G qu =
      ODE.neumannLinearOp a b hab Ns D 0 qu.2 +
        ContinuousLinearMap.inl ℝ C(Set.Icc a b, Fin Ns → ℝ) ((Fin Ns → ℝ) × (Fin Ns → ℝ))
          (γ • ODE.nemytskiiMap
            (fun (q : ℝ × (Fin Ns → ℝ)) (x : Set.Icc a b) ↦ Fhat q.2 + q.1 • G q.2 x)
            (qu.1, qu.2.toContinuousMap)) := by
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_)
    (by simp [steadyStateCombinedOp_def, ODE.C2Interval.neumannBCL_apply])
  ext i; simp [steadyStateCombinedOp_def]

section StrictDifferentiability

variable {a b : ℝ} (hab : a ≤ b) {Ns : ℕ} (D : Fin Ns → ℝ) (γ : ℝ)
  {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)} {G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)}
  {JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ}
  {JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ}
  {U : Set (Fin Ns → ℝ)}

/-- Strict Fréchet differentiability of `steadyStateCombinedOp` at `(θ0, u0)` on any open state
domain $U \subseteq \mathbb{R}^{N_s}$ where $\hat{\mathbf{F}}$ and $\mathbf{G}$ have continuous
state Jacobians `JFhat` and `JG`. -/
theorem hasStrictFDerivAt_steadyStateCombinedOp (hU : IsOpen U)
    (hFhat_deriv : ∀ v ∈ U, HasFDerivAt Fhat (Matrix.mulVecLin (JFhat v)).toContinuousLinearMap v)
    (hJFhat_cont : ContinuousOn JFhat U)
    (hG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2) (U ×ˢ Set.univ))
    (hG_deriv : ∀ v ∈ U, ∀ x : Set.Icc a b,
      HasFDerivAt (fun w ↦ G w x) (Matrix.mulVecLin (JG v x)).toContinuousLinearMap v)
    (hJG_cont :
      ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ JG vx.1 vx.2) (U ×ˢ Set.univ))
    (θ0 : ℝ) {u0 : ODE.C2Interval a b (Fin Ns → ℝ)}
    (hu0 : ∀ x : Set.Icc a b, u0 x ∈ U) :
    HasStrictFDerivAt (steadyStateCombinedOp a b hab Ns D γ Fhat G)
      (steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G θ0 u0) (θ0, u0) := by
  let K := Set.Icc a b
  let U' : Set (ℝ × (Fin Ns → ℝ)) := Set.univ ×ˢ U
  have hU' : IsOpen U' := isOpen_univ.prod hU
  have hFhat_cont : ContinuousOn Fhat U :=
    fun v hv ↦ (hFhat_deriv v hv).continuousAt.continuousWithinAt
  let Φ : ℝ × (Fin Ns → ℝ) → K → (Fin Ns → ℝ) := fun q x ↦ Fhat q.2 + q.1 • G q.2 x
  let DΦ : ℝ × (Fin Ns → ℝ) → K → (ℝ × (Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) :=
    fun q x ↦ ((Matrix.mulVecLin (JFhat q.2 + q.1 • JG q.2 x)).toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ)) +
      (ContinuousLinearMap.fst ℝ ℝ (Fin Ns → ℝ)).smulRight (G q.2 x)
  have hmap_U : MapsTo (fun qx : (ℝ × (Fin Ns → ℝ)) × K ↦ qx.1.2) (U' ×ˢ Set.univ) U :=
    fun _ hqx ↦ hqx.1.2
  have hmap_UK : MapsTo (fun qx : (ℝ × (Fin Ns → ℝ)) × K ↦ (qx.1.2, qx.2))
      (U' ×ˢ Set.univ) (U ×ˢ Set.univ) := fun _ hqx ↦ ⟨hqx.1.2, hqx.2⟩
  have hΦ_cont : ContinuousOn (fun qx : (ℝ × (Fin Ns → ℝ)) × K ↦ Φ qx.1 qx.2)
      (U' ×ˢ Set.univ) :=
    (hFhat_cont.comp (continuous_snd.comp continuous_fst).continuousOn hmap_U).add
      ((continuous_fst.comp continuous_fst).continuousOn.smul
        (hG_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
          hmap_UK))
  have hDΦ_cont : ContinuousOn (fun qx : (ℝ × (Fin Ns → ℝ)) × K ↦ DΦ qx.1 qx.2)
      (U' ×ˢ Set.univ) := by
    let compSnd : ((Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) →L[ℝ]
        (ℝ × (Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) :=
      ContinuousLinearMap.compL ℝ (ℝ × (Fin Ns → ℝ)) (Fin Ns → ℝ) (Fin Ns → ℝ)
        |>.flip (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))
    let smulFst : (Fin Ns → ℝ) →L[ℝ] (ℝ × (Fin Ns → ℝ) →L[ℝ] (Fin Ns → ℝ)) :=
      ContinuousLinearMap.smulRightL ℝ (ℝ × (Fin Ns → ℝ)) (Fin Ns → ℝ)
        (ContinuousLinearMap.fst ℝ ℝ (Fin Ns → ℝ))
    have hmat : ContinuousOn
        (fun qx : (ℝ × (Fin Ns → ℝ)) × K ↦ JFhat qx.1.2 + qx.1.1 • JG qx.1.2 qx.2)
        (U' ×ˢ Set.univ) :=
      (hJFhat_cont.comp (continuous_snd.comp continuous_fst).continuousOn hmap_U).add
        ((continuous_fst.comp continuous_fst).continuousOn.smul
          (hJG_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
            hmap_UK))
    exact ((compSnd.continuous.comp (continuous_mulVecLin_toCLM Ns)).comp_continuousOn hmat).add
      (smulFst.continuous.comp_continuousOn
        (hG_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
          hmap_UK))
  have hΦ_deriv : ∀ q ∈ U', ∀ x : K, HasFDerivAt (fun v : ℝ × (Fin Ns → ℝ) ↦ Φ v x) (DΦ q x) q := by
    rintro ⟨θ, v⟩ hv x
    have hd1 : HasFDerivAt (fun q : ℝ × (Fin Ns → ℝ) ↦ Fhat q.2)
        (((Matrix.mulVecLin (JFhat v)).toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))) (θ, v) :=
      (hFhat_deriv v hv.2).comp (θ, v) hasFDerivAt_snd
    have hdG : HasFDerivAt (fun q : ℝ × (Fin Ns → ℝ) ↦ G q.2 x)
        (((Matrix.mulVecLin (JG v x)).toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))) (θ, v) :=
      show HasFDerivAt ((fun w : Fin Ns → ℝ ↦ G w x) ∘ Prod.snd)
          (((Matrix.mulVecLin (JG v x)).toContinuousLinearMap).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))) (θ, v) from
        (hG_deriv v hv.2 x).comp (θ, v)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin Ns → ℝ) (p := (θ, v)))
    have hd2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Fin Ns → ℝ) (p := (θ, v))).smul hdG
    have heq :
        ((Matrix.mulVecLin (JFhat v)).toContinuousLinearMap).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ)) +
          ((θ, v).1 •
            (((Matrix.mulVecLin (JG v x)).toContinuousLinearMap).comp
              (ContinuousLinearMap.snd ℝ ℝ (Fin Ns → ℝ))) +
            (ContinuousLinearMap.fst ℝ ℝ (Fin Ns → ℝ)).smulRight (G (θ, v).2 x)) =
        DΦ (θ, v) x := by
      refine ContinuousLinearMap.ext fun ⟨δθ, δv⟩ ↦ ?_
      simp [DΦ, add_assoc]
    exact (hd1.add hd2).congr_fderiv heq
  have hp₀ : ∀ x : K, (θ0, u0.toContinuousMap x) ∈ U' := fun x ↦ ⟨Set.mem_univ θ0, hu0 x⟩
  have hnem := ODE.hasStrictFDerivAt_nemytskiiMap hU' hΦ_cont hDΦ_cont hΦ_deriv hp₀
  let projPair : ℝ × ODE.C2Interval a b (Fin Ns → ℝ) →L[ℝ] ℝ × C(K, Fin Ns → ℝ) :=
    ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ) ODE.C2Interval.toContinuousMapL
  let inlScale : C(K, Fin Ns → ℝ) →L[ℝ] C(K, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ) :=
    (ContinuousLinearMap.inl ℝ C(K, Fin Ns → ℝ) ((Fin Ns → ℝ) × (Fin Ns → ℝ))).comp
      (γ • ContinuousLinearMap.id ℝ C(K, Fin Ns → ℝ))
  let linPart : ℝ × ODE.C2Interval a b (Fin Ns → ℝ) →L[ℝ]
      C(K, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ) :=
    (ODE.neumannLinearOp a b hab Ns D 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ)))
  have hcomp : HasStrictFDerivAt
      (fun qu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ) ↦
        linPart qu + inlScale (ODE.nemytskiiMap Φ (projPair qu)))
      (linPart + inlScale.comp ((ODE.nemytskiiDerivCLM DΦ θ0 u0.toContinuousMap).comp projPair))
      (θ0, u0) :=
    linPart.hasStrictFDerivAt.add
      (inlScale.hasStrictFDerivAt.comp (θ0, u0) (hnem.comp (θ0, u0) projPair.hasStrictFDerivAt))
  rw [show (fun qu : ℝ × ODE.C2Interval a b (Fin Ns → ℝ) ↦
        linPart qu + inlScale (ODE.nemytskiiMap Φ (projPair qu))) =
      steadyStateCombinedOp a b hab Ns D γ Fhat G from
    funext fun qu ↦ (steadyStateCombinedOp_eq_linear_add_nemytskii a b hab Ns D γ Fhat G qu).symm]
    at hcomp
  have hG_u0 : Continuous (fun x : K ↦ G (u0 x) x) :=
    hG_cont.comp_continuous (u0.toContinuousMap.continuous.prodMk continuous_id)
      fun x ↦ ⟨hu0 x, Set.mem_univ x⟩
  have hJ_u0 : Continuous (fun x : K ↦ γ • (JFhat (u0 x) + θ0 • JG (u0 x) x)) :=
    ((hJFhat_cont.comp_continuous u0.toContinuousMap.continuous hu0).add
      ((hJG_cont.comp_continuous (u0.toContinuousMap.continuous.prodMk continuous_id)
        fun x ↦ ⟨hu0 x, Set.mem_univ x⟩).const_smul θ0)).const_smul γ
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨δθ, δu⟩ ↦ ?_)
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) ?_
  · have hn := ODE.nemytskiiDerivCLM_apply_of_continuousOn hDΦ_cont hp₀ (δθ, δu.toContinuousMap) x
    have hproj : projPair (δθ, δu) = (δθ, δu.toContinuousMap) := rfl
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      steadyStateCombinedFDeriv_apply]
    dsimp only [K, linPart, inlScale]
    simp only [hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
      id_eq, Prod.fst_add, Prod.smul_fst, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ODE.neumannLinearOp_fst_apply,
      steadyStateJacobianOp_fst_apply a b hab Ns D γ JFhat JG θ0 u0 hJ_u0 δu x]
    rw [hn, steadyStateParamDeriv_fst_apply a b Ns γ G u0 hG_u0 x]
    ext i
    simp [DΦ, Matrix.add_mulVec, Matrix.smul_mulVec]
    ring
  · dsimp only [K, linPart, inlScale]
    simp

variable (hU : IsOpen U)
  (hFhat_deriv : ∀ v ∈ U, HasFDerivAt Fhat (Matrix.mulVecLin (JFhat v)).toContinuousLinearMap v)
  (hJFhat_cont : ContinuousOn JFhat U)
  (hG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2) (U ×ˢ Set.univ))
  (hG_deriv : ∀ v ∈ U, ∀ x : Set.Icc a b,
    HasFDerivAt (fun w ↦ G w x) (Matrix.mulVecLin (JG v x)).toContinuousLinearMap v)
  (hJG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ JG vx.1 vx.2) (U ×ˢ Set.univ))

include hU hFhat_deriv hJFhat_cont hG_cont hG_deriv hJG_cont

/-- Fréchet differentiability of `steadyStateCombinedOp` at `(θ0, u0)` on open state domains. -/
theorem hasFDerivAt_steadyStateCombinedOp (θ0 : ℝ) {u0 : ODE.C2Interval a b (Fin Ns → ℝ)}
    (hu0 : ∀ x : Set.Icc a b, u0 x ∈ U) :
    HasFDerivAt (steadyStateCombinedOp a b hab Ns D γ Fhat G)
      (steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G θ0 u0) (θ0, u0) :=
  (hasStrictFDerivAt_steadyStateCombinedOp hab D γ hU hFhat_deriv hJFhat_cont hG_cont hG_deriv
    hJG_cont θ0 hu0).hasFDerivAt

/-- Partial Fréchet derivative with respect to $\mathbf{u}$:
$\frac{\partial \Phi}{\partial \mathbf{u}}(\theta_0, \mathbf{u}_0) =
\bar{\mathbf{J}}_{\theta_0}(\mathbf{u}_0)$. -/
theorem hasStrictFDerivAt_steadyStateCombinedOp_snd (θ0 : ℝ)
    {u0 : ODE.C2Interval a b (Fin Ns → ℝ)} (hu0 : ∀ x : Set.Icc a b, u0 x ∈ U) :
    HasStrictFDerivAt (fun u ↦ steadyStateCombinedOp a b hab Ns D γ Fhat G (θ0, u))
      (steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 u0) u0 := by
  have htot := hasStrictFDerivAt_steadyStateCombinedOp hab D γ hU hFhat_deriv hJFhat_cont
    hG_cont hG_deriv hJG_cont θ0 hu0
  have hinr : HasStrictFDerivAt (fun u ↦ (θ0, u))
      (ContinuousLinearMap.inr ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ))) u0 :=
    (hasStrictFDerivAt_const θ0 u0).prodMk (hasStrictFDerivAt_id u0)
  exact (htot.comp u0 hinr).congr_fderiv
    (steadyStateCombinedFDeriv_comp_inr a b hab Ns D γ JFhat JG G θ0 u0)

/-- Partial derivative with respect to $\theta$:
$\frac{\partial \Phi}{\partial \theta}(\theta_0, \mathbf{u}_0) =
(\gamma \mathbf{G}(\mathbf{u}_0(\cdot), \cdot), \mathbf{0}, \mathbf{0})$. -/
theorem hasStrictDerivAt_steadyStateCombinedOp_fst (θ0 : ℝ)
    {u0 : ODE.C2Interval a b (Fin Ns → ℝ)} (hu0 : ∀ x : Set.Icc a b, u0 x ∈ U) :
    HasStrictDerivAt (fun θ ↦ steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u0))
      (steadyStateParamDeriv a b Ns γ G u0) θ0 := by
  have htot := hasStrictFDerivAt_steadyStateCombinedOp hab D γ hU hFhat_deriv hJFhat_cont
    hG_cont hG_deriv hJG_cont θ0 hu0
  have hinl : HasStrictDerivAt (fun θ : ℝ ↦ (θ, u0)) (1, 0) θ0 :=
    (hasStrictDerivAt_id θ0).prodMk (hasStrictDerivAt_const θ0 u0)
  refine (htot.comp_hasStrictDerivAt θ0 hinl).congr_deriv ?_
  simp

end StrictDifferentiability

end LinearizedJacobian

/-! ### 3. Modal action and invertibility of $\bar{\mathbf{J}}_0(\mathbf{u}_0)$ -/

section ModalInvertibility

/-- Action of $\bar{\mathbf{J}}_0(\mathbf{u}_0)$ on a Fourier cosine mode
$\cos(m \pi (x - a) / (b - a)) \mathbf{c}$. -/
theorem steadyStateJacobianOp_zero_cosineMode {a b : ℝ} {hab : a ≤ b} (hab_lt : a < b)
    (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ) (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (u0 : Fin Ns → ℝ) (m : ℕ) (c : Fin Ns → ℝ) :
    steadyStateJacobianOp a b hab Ns D γ JFhat JG 0 (ODE.C2Interval.constL u0)
        (ODE.C2Interval.cosineMode a b hab_lt m c) =
      ((ODE.C2Interval.cosineMode a b hab_lt m
          (ODE.neumannModeMatrix a b Ns D (γ • JFhat u0) m *ᵥ c)).toContinuousMap, 0, 0) := by
  rw [steadyStateJacobianOp_zero_constL]
  exact ODE.neumannLinearOp_cosineMode hab_lt Ns D (γ • JFhat u0) m c

/-- Modal eigenvector identity: if $\mathsf{A}_m \mathbf{c} = \lambda \mathbf{c}$, then
$\bar{\mathbf{J}}_0(\mathbf{u}_0)(\mathbf{c}\hat{w}_m) = (\lambda \mathbf{c}\hat{w}_m, 0, 0)$. -/
theorem steadyStateJacobianOp_zero_cosineMode_eigenvector {a b : ℝ} {hab : a ≤ b}
    (hab_lt : a < b) (Ns : ℕ) (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (u0 : Fin Ns → ℝ) (m : ℕ) {c : Fin Ns → ℝ} {lam : ℝ}
    (hc : ODE.neumannModeMatrix a b Ns D (γ • JFhat u0) m *ᵥ c = lam • c) :
    steadyStateJacobianOp a b hab Ns D γ JFhat JG 0 (ODE.C2Interval.constL u0)
        (ODE.C2Interval.cosineMode a b hab_lt m c) =
      (lam • (ODE.C2Interval.cosineMode a b hab_lt m c).toContinuousMap, 0, 0) := by
  rw [steadyStateJacobianOp_zero_constL]
  exact ODE.neumannLinearOp_cosineMode_of_mulVec_eq_smul hab_lt Ns D (γ • JFhat u0) m hc

/-- If any modal matrix $\mathsf{A}_m$ is singular ($\det \mathsf{A}_m = 0$), then
$\bar{\mathbf{J}}_0(\mathbf{u}_0)$ is not invertible. -/
theorem not_isInvertible_steadyStateJacobianOp_zero_of_det_eq_zero {a b : ℝ} {hab : a ≤ b}
    (hab_lt : a < b) {Ns : ℕ} (D : Fin Ns → ℝ) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ)
    (u0 : Fin Ns → ℝ) {m : ℕ}
    (hdet : (ODE.neumannModeMatrix a b Ns D (γ • JFhat u0) m).det = 0) :
    ¬ (steadyStateJacobianOp a b hab Ns D γ JFhat JG 0
      (ODE.C2Interval.constL u0)).IsInvertible := by
  rw [steadyStateJacobianOp_zero_constL]
  intro hinv
  have hker : LinearMap.ker (ODE.neumannLinearOp a b hab_lt.le Ns D (γ • JFhat u0) :
      ODE.C2Interval a b (Fin Ns → ℝ) →ₗ[ℝ]
        C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinv.injective
  exact (ODE.ker_neumannLinearOp_eq_bot_iff hab_lt Ns D (γ • JFhat u0)).mp hker m hdet

/-- Complete modal invertibility equivalence for $\bar{\mathbf{J}}_0(\mathbf{u}_0)$: for $a < b$
and $D_i \ne 0$, $\bar{\mathbf{J}}_0(\mathbf{u}_0)$ is continuously invertible if and only if
$\det \mathsf{A}_m \ne 0$ for every $m \in \mathbb{N}$. -/
theorem isInvertible_steadyStateJacobianOp_zero_iff {a b : ℝ} {hab : a ≤ b} (hab_lt : a < b)
    (Ns : ℕ) {D : Fin Ns → ℝ} (hD : ∀ i, D i ≠ 0) (γ : ℝ)
    (JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ) (u0 : Fin Ns → ℝ) :
    (steadyStateJacobianOp a b hab Ns D γ JFhat JG 0 (ODE.C2Interval.constL u0)).IsInvertible ↔
      ∀ m : ℕ, (ODE.neumannModeMatrix a b Ns D (γ • JFhat u0) m).det ≠ 0 := by
  rw [steadyStateJacobianOp_zero_constL]
  exact ODE.isInvertible_neumannLinearOp_iff hab_lt Ns D hD (γ • JFhat u0)

/-- Necessity of a nonsingular homogeneous reaction Jacobian: whenever $a < b$ and
$\bar{\mathbf{J}}_0(\mathbf{u}_0)$ is invertible, $\det \mathbf{j}_{\hat{\mathbf{F}}}
(\mathbf{u}_0) \ne 0$. -/
theorem det_ne_zero_of_isInvertible_steadyStateJacobianOp_zero {a b : ℝ} {hab : a ≤ b}
    (hab_lt : a < b) {Ns : ℕ} {D : Fin Ns → ℝ} {γ : ℝ}
    {JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ}
    {JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ} {u0 : Fin Ns → ℝ}
    (hinv : (steadyStateJacobianOp a b hab Ns D γ JFhat JG 0
      (ODE.C2Interval.constL u0)).IsInvertible) :
    (JFhat u0).det ≠ 0 := by
  by_contra hdet0
  refine not_isInvertible_steadyStateJacobianOp_zero_of_det_eq_zero hab_lt D γ JFhat JG u0
    (m := 0) ?_ hinv
  rw [ODE.neumannModeMatrix_zero, Matrix.det_smul, Fintype.card_fin, hdet0, mul_zero]

end ModalInvertibility

/-! ### 4. Banach-space IFT local continuation and forward-Euler predictor -/

section LocalContinuationAndEuler

/-- **Local existence, continuity, and uniqueness of the heterogeneous base-state branch**:
under $a < b$, nonzero diffusion $D_i \ne 0$, a homogeneous steady state $\mathbf{u}_0 \in U$ in an
open domain $U \subseteq \mathbb{R}^{N_s}$ with $C^1$ reaction kinetics, and non-resonance
$\det \mathsf{A}_m \ne 0$ for all $m \in \mathbb{N}$, the Banach-space Implicit Function Theorem
yields $\eta > 0$, an open neighborhood $V \subseteq C^2([a, b], \mathbb{R}^{N_s})$ of the constant
profile $\mathbf{u}_0$, and a continuous curve $\theta \mapsto \mathbf{u}^\star(\theta)$ on
$(-\eta, \eta)$ anchored at $\mathbf{u}_0$ that uniquely solves $\Phi(\theta, \mathbf{u}) = 0$ in
$V$. -/
theorem exists_local_baseState_continuation {a b : ℝ} {hab : a ≤ b} (hab_lt : a < b) {Ns : ℕ}
    {D : Fin Ns → ℝ} (hD : ∀ i, D i ≠ 0) (γ : ℝ)
    {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)} {G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)}
    {JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ}
    {JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ}
    {U : Set (Fin Ns → ℝ)} (hU : IsOpen U) {u0 : Fin Ns → ℝ} (hu0_U : u0 ∈ U)
    (hu0_ss : IsHomogeneousSteadyState Fhat u0)
    (hFhat_deriv : ∀ v ∈ U,
      HasFDerivAt Fhat (Matrix.mulVecLin (JFhat v)).toContinuousLinearMap v)
    (hJFhat_cont : ContinuousOn JFhat U)
    (hG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2) (U ×ˢ Set.univ))
    (hG_deriv : ∀ v ∈ U, ∀ x : Set.Icc a b,
      HasFDerivAt (fun w ↦ G w x) (Matrix.mulVecLin (JG v x)).toContinuousLinearMap v)
    (hJG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ JG vx.1 vx.2) (U ×ˢ Set.univ))
    (hdet : ∀ m : ℕ, (ODE.neumannModeMatrix a b Ns D (γ • JFhat u0) m).det ≠ 0) :
    ∃ (η : ℝ) (V : Set (ODE.C2Interval a b (Fin Ns → ℝ)))
      (uStar : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)),
      0 < η ∧ IsOpen V ∧ ODE.C2Interval.constL u0 ∈ V ∧
      uStar 0 = ODE.C2Interval.constL u0 ∧ ContinuousOn uStar (Set.Ioo (-η) η) ∧
      (∀ θ ∈ Set.Ioo (-η) η,
        steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, uStar θ) = 0 ∧
        (∀ x : Set.Icc a b, uStar θ x ∈ U)) ∧
      (∀ θ ∈ Set.Ioo (-η) η, ∀ w ∈ V,
        steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, w) = 0 → w = uStar θ) := by
  let c0 : ODE.C2Interval a b (Fin Ns → ℝ) := ODE.C2Interval.constL u0
  have hdfu := hasStrictFDerivAt_steadyStateCombinedOp hab D γ hU hFhat_deriv hJFhat_cont
    hG_cont hG_deriv hJG_cont 0 (u0 := c0) fun _ ↦ hu0_U
  have hinv_J : (steadyStateJacobianOp a b hab Ns D γ JFhat JG 0 c0).IsInvertible :=
    (isInvertible_steadyStateJacobianOp_zero_iff hab_lt Ns hD γ JFhat JG u0).mpr hdet
  have hif₂u :
      ((steadyStateCombinedFDeriv a b hab Ns D γ JFhat JG G 0 c0).comp
        (ContinuousLinearMap.inr ℝ ℝ (ODE.C2Interval a b (Fin Ns → ℝ)))).IsInvertible := by
    rwa [steadyStateCombinedFDeriv_comp_inr]
  let uStar : ℝ → ODE.C2Interval a b (Fin Ns → ℝ) := hdfu.implicitFunctionOfProdDomain hif₂u
  have hf0 : steadyStateCombinedOp a b hab Ns D γ Fhat G (0, c0) = 0 :=
    steadyStateCombinedOp_zero_constL_of_isHomogeneousSteadyState hab D γ G hu0_ss
  have hev_iff := hdfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif₂u
  have huStar0 : uStar 0 = c0 := hev_iff.self_of_nhds.mp rfl
  let φ := hdfu.implicitFunctionDataOfProdDomain hif₂u
  let S_cont : Set ℝ :=
    (fun θ : ℝ ↦ (steadyStateCombinedOp a b hab Ns D γ Fhat G (0, c0), θ)) ⁻¹'
      φ.toOpenPartialHomeomorph.target
  have hS_open : IsOpen S_cont :=
    φ.toOpenPartialHomeomorph.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0_S : (0 : ℝ) ∈ S_cont := by
    simpa [S_cont, φ] using φ.map_pt_mem_toOpenPartialHomeomorph_target
  have huStar_eq : uStar = fun θ ↦
      (φ.toOpenPartialHomeomorph.symm
        (steadyStateCombinedOp a b hab Ns D γ Fhat G (0, c0), θ)).2 := by
    ext θ : 1
    rw [show uStar = hdfu.implicitFunctionOfProdDomain hif₂u from rfl,
      HasStrictFDerivAt.implicitFunctionOfProdDomain_def]
    dsimp only
    rw [ImplicitFunctionData.implicitFunction_apply]
  have huStar_contOn : ContinuousOn uStar S_cont := by
    rw [huStar_eq]
    exact continuous_snd.comp_continuousOn
      (φ.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hθ ↦ hθ)
  have huStar_tendsto : Tendsto uStar (𝓝 0) (𝓝 c0) :=
    hdfu.tendsto_implicitFunctionOfProdDomain hif₂u
  let U_C2 : Set (ODE.C2Interval a b (Fin Ns → ℝ)) :=
    ODE.C2Interval.toContinuousMapL ⁻¹' {g : C(Set.Icc a b, Fin Ns → ℝ) | Set.range g ⊆ U}
  have hU_C2_open : IsOpen U_C2 :=
    (ContinuousMap.isOpen_setOfPred_range_subset hU).preimage
      ODE.C2Interval.toContinuousMapL.continuous
  have hc0_U_C2 : c0 ∈ U_C2 := by rintro _ ⟨x, rfl⟩; exact hu0_U
  rw [nhds_prod_eq] at hev_iff
  obtain ⟨W₁_raw, hW₁_nhds, V_raw, hV_nhds, hprod_iff⟩ := Filter.mem_prod_iff.mp hev_iff
  obtain ⟨V, hV_sub, hV_open, hc0_V⟩ := mem_nhds_iff.mp hV_nhds
  have hnhds_0 : W₁_raw ∩ S_cont ∩ (uStar ⁻¹' U_C2) ∩ (uStar ⁻¹' V) ∈ 𝓝 (0 : ℝ) :=
    Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem hW₁_nhds (hS_open.mem_nhds h0_S))
        (huStar_tendsto (hU_C2_open.mem_nhds hc0_U_C2)))
      (huStar_tendsto (hV_open.mem_nhds hc0_V))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnhds_0
  have hmem_ball {θ : ℝ} (hθ : θ ∈ Set.Ioo (-η) η) : θ ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hθ
  refine ⟨η, V, uStar, hη, hV_open, hc0_V, huStar0,
    huStar_contOn.mono fun θ hθ ↦ (hball (hmem_ball hθ)).1.1.2,
    fun θ hθ ↦ ?_, fun θ hθ w hw hfw ↦ ?_⟩
  · have hm := hball (hmem_ball hθ)
    have hiff := hprod_iff (Set.mk_mem_prod hm.1.1.1 (hV_sub hm.2))
    rw [hf0] at hiff
    exact ⟨hiff.mpr rfl, fun x ↦ hm.1.2 ⟨x, rfl⟩⟩
  · have hm := hball (hmem_ball hθ)
    have hiff := hprod_iff (Set.mk_mem_prod hm.1.1.1 (hV_sub hw))
    rw [hf0] at hiff
    exact (hiff.mp hfw).symm

/-- Specialization of `exists_local_baseState_continuation` to `TauCeti.PDE.intervalDomain 0 1`,
producing genuine Euclidean `IsParameterizedSteadyState` solutions for all $\theta \in (-\eta,
\eta)$ via `c2IntervalExtend1D`. -/
theorem exists_local_parameterizedSteadyState_continuation_intervalDomain {Ns : ℕ}
    {D : Fin Ns → ℝ} (hD : ∀ i, D i ≠ 0) (γ : ℝ)
    {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ)}
    {JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ}
    {JG : (Fin Ns → ℝ) → Set.Icc (0 : ℝ) 1 → Matrix (Fin Ns) (Fin Ns) ℝ}
    {U : Set (Fin Ns → ℝ)} (hU : IsOpen U) {u0 : Fin Ns → ℝ} (hu0_U : u0 ∈ U)
    (hu0_ss : IsHomogeneousSteadyState Fhat u0)
    (hFhat_deriv : ∀ v ∈ U,
      HasFDerivAt Fhat (Matrix.mulVecLin (JFhat v)).toContinuousLinearMap v)
    (hJFhat_cont : ContinuousOn JFhat U)
    (hG_cont : ContinuousOn
      (fun vx : (Fin Ns → ℝ) × Set.Icc (0 : ℝ) 1 ↦ G vx.1 (lineEquiv1D (vx.2 : ℝ)))
      (U ×ˢ Set.univ))
    (hG_deriv : ∀ v ∈ U, ∀ x : Set.Icc (0 : ℝ) 1,
      HasFDerivAt (fun w ↦ G w (lineEquiv1D (x : ℝ)))
        (Matrix.mulVecLin (JG v x)).toContinuousLinearMap v)
    (hJG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc (0 : ℝ) 1 ↦ JG vx.1 vx.2)
      (U ×ˢ Set.univ))
    (hdet : ∀ m : ℕ, (ODE.neumannModeMatrix 0 1 Ns D (γ • JFhat u0) m).det ≠ 0) :
    ∃ (η : ℝ) (uStar : ℝ → ODE.C2Interval 0 1 (Fin Ns → ℝ)),
      0 < η ∧ uStar 0 = ODE.C2Interval.constL u0 ∧ ContinuousOn uStar (Set.Ioo (-η) η) ∧
      ∀ θ ∈ Set.Ioo (-η) η,
        IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D D γ Fhat G θ
          (c2IntervalExtend1D (uStar θ)) := by
  obtain ⟨η, _, uStar, hη, _, _, hu0_eq, hcont_br, hsol, _⟩ :=
    exists_local_baseState_continuation (hab := zero_le_one) zero_lt_one hD γ hU hu0_U hu0_ss
      hFhat_deriv hJFhat_cont hG_cont hG_deriv hJG_cont hdet
  have hFhat_cont : ContinuousOn Fhat U :=
    fun v hv ↦ (hFhat_deriv v hv).continuousAt.continuousWithinAt
  refine ⟨η, uStar, hη, hu0_eq, hcont_br, fun θ hθ ↦ ?_⟩
  rcases hsol θ hθ with ⟨hf_zero, hmem_U⟩
  have hcomp_cont : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦
      Fhat (uStar θ x) + θ • G (uStar θ x) (lineEquiv1D (x : ℝ))) :=
    (hFhat_cont.comp_continuous (uStar θ).toContinuousMap.continuous hmem_U).add
      ((hG_cont.comp_continuous ((uStar θ).toContinuousMap.continuous.prodMk continuous_id)
        fun x ↦ ⟨hmem_U x, Set.mem_univ x⟩).const_smul θ)
  exact isParameterizedSteadyState_of_steadyStateCombinedOp_eq_zero D γ Fhat G θ (uStar θ)
    hcomp_cont hf_zero

/-- Forward-Euler numerical continuation predictor
$\mathbf{u}_\theta - \Delta\theta \, \bar{\mathbf{J}}_\theta^{-1}\frac{\partial \Phi_\theta}
{\partial \theta}$. -/
def eulerContinuationStep (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (uθ : ODE.C2Interval a b (Fin Ns → ℝ))
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))
    (Δθ : ℝ) : ODE.C2Interval a b (Fin Ns → ℝ) :=
  uθ - Δθ • L.symm (steadyStateParamDeriv a b Ns γ G uθ)

theorem eulerContinuationStep_def (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (uθ : ODE.C2Interval a b (Fin Ns → ℝ))
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))
    (Δθ : ℝ) :
    eulerContinuationStep a b Ns γ G uθ L Δθ =
      uθ - Δθ • L.symm (steadyStateParamDeriv a b Ns γ G uθ) := by rfl

@[simp, grind =]
theorem eulerContinuationStep_zero (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (uθ : ODE.C2Interval a b (Fin Ns → ℝ))
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ)) :
    eulerContinuationStep a b Ns γ G uθ L 0 = uθ := by simp [eulerContinuationStep_def]

/-- Explicit representation of `eulerContinuationStep` when `x ↦ G (uθ x) x` is continuous. -/
theorem eulerContinuationStep_eq_of_continuous (a b : ℝ) (Ns : ℕ) (γ : ℝ)
    (G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)) (uθ : ODE.C2Interval a b (Fin Ns → ℝ))
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))
    (hcont : Continuous (fun x : Set.Icc a b ↦ G (uθ x) x)) (Δθ : ℝ) :
    eulerContinuationStep a b Ns γ G uθ L Δθ =
      uθ - Δθ • L.symm (γ • ⟨fun x ↦ G (uθ x) x, hcont⟩, (0, 0)) := by
  rw [eulerContinuationStep_def, steadyStateParamDeriv_eq_of_continuous a b Ns γ G uθ hcont]

section TangentAndEuler

variable {a b : ℝ} (hab : a ≤ b) {Ns : ℕ} (D : Fin Ns → ℝ) (γ : ℝ)
  {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)} {G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)}
  {JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ}
  {JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ}
  {U : Set (Fin Ns → ℝ)} (hU : IsOpen U)
  (hFhat_deriv : ∀ v ∈ U, HasFDerivAt Fhat (Matrix.mulVecLin (JFhat v)).toContinuousLinearMap v)
  (hJFhat_cont : ContinuousOn JFhat U)
  (hG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2) (U ×ˢ Set.univ))
  (hG_deriv : ∀ v ∈ U, ∀ x : Set.Icc a b,
    HasFDerivAt (fun w ↦ G w x) (Matrix.mulVecLin (JG v x)).toContinuousLinearMap v)
  (hJG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ JG vx.1 vx.2) (U ×ˢ Set.univ))

include hU hFhat_deriv hJFhat_cont hG_cont hG_deriv hJG_cont

/-- Implicit tangent equation along a differentiable solution curve $\theta \mapsto \mathbf{u}
(\theta)$ of $\Phi(\theta, \mathbf{u}(\theta)) = \mathbf{0}$:
$\bar{\mathbf{J}}_{\theta_0}(\mathbf{u}(\theta_0))\mathbf{u}' +
\frac{\partial \Phi}{\partial \theta}(\theta_0, \mathbf{u}(\theta_0)) = \mathbf{0}$. -/
theorem steadyStateJacobianOp_apply_deriv_add_paramDeriv_eq_zero
    {u : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)} {u' : ODE.C2Interval a b (Fin Ns → ℝ)}
    {θ0 : ℝ} (hu_U : ∀ x : Set.Icc a b, u θ0 x ∈ U) (hu : HasDerivAt u u' θ0)
    (hsol : ∀ᶠ θ in 𝓝 θ0, steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u θ) = 0) :
    steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 (u θ0) u' +
      steadyStateParamDeriv a b Ns γ G (u θ0) = 0 := by
  have hdf := hasFDerivAt_steadyStateCombinedOp hab D γ hU hFhat_deriv hJFhat_cont hG_cont
    hG_deriv hJG_cont θ0 hu_U
  have hpair : HasFDerivAt (fun θ : ℝ ↦ (θ, u θ))
      ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ u')) θ0 :=
    (hasFDerivAt_id θ0).prodMk hu.hasFDerivAt
  have hcomp := (hdf.comp θ0 hpair).hasDerivAt
  have hzero := (hasDerivAt_const θ0
    (0 : C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))).congr_of_eventuallyEq hsol
  simpa using hcomp.unique hzero

/-- Explicit tangent vector formula $\mathbf{u}'(\theta_0) =
-\bar{\mathbf{J}}_{\theta_0}(\mathbf{u}(\theta_0))^{-1}\frac{\partial \Phi}{\partial \theta}
(\theta_0, \mathbf{u}(\theta_0))$ when $\bar{\mathbf{J}}_{\theta_0}(\mathbf{u}(\theta_0))$ is
represented by a continuous linear equivalence `L`. -/
theorem deriv_eq_neg_symm_of_steadyStateCombinedOp_eq_zero
    {u : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)} {u' : ODE.C2Interval a b (Fin Ns → ℝ)}
    {θ0 : ℝ} (hu_U : ∀ x : Set.Icc a b, u θ0 x ∈ U) (hu : HasDerivAt u u' θ0)
    (hsol : ∀ᶠ θ in 𝓝 θ0, steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u θ) = 0)
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))
    (hL : (L : ODE.C2Interval a b (Fin Ns → ℝ) →L[ℝ]
        C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ)) =
      steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 (u θ0)) :
    u' = -L.symm (steadyStateParamDeriv a b Ns γ G (u θ0)) := by
  have htan := steadyStateJacobianOp_apply_deriv_add_paramDeriv_eq_zero hab D γ hU hFhat_deriv
    hJFhat_cont hG_cont hG_deriv hJG_cont hu_U hu hsol
  rw [← hL] at htan
  have hLu' : L u' = -steadyStateParamDeriv a b Ns γ G (u θ0) := eq_neg_of_add_eq_zero_left htan
  calc u' = L.symm (L u') := (L.symm_apply_apply u').symm
    _ = -L.symm (steadyStateParamDeriv a b Ns γ G (u θ0)) := by rw [hLu', map_neg]

/-- Along any differentiable steady-state branch, `eulerContinuationStep` equals the first-order
tangent predictor $\mathbf{u}(\theta_0) + \Delta\theta \, \mathbf{u}'(\theta_0)$. -/
theorem eulerContinuationStep_eq_add_deriv
    {u : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)} {u' : ODE.C2Interval a b (Fin Ns → ℝ)}
    {θ0 : ℝ} (hu_U : ∀ x : Set.Icc a b, u θ0 x ∈ U) (hu : HasDerivAt u u' θ0)
    (hsol : ∀ᶠ θ in 𝓝 θ0, steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u θ) = 0)
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))
    (hL : (L : ODE.C2Interval a b (Fin Ns → ℝ) →L[ℝ]
        C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ)) =
      steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 (u θ0)) (Δθ : ℝ) :
    eulerContinuationStep a b Ns γ G (u θ0) L Δθ = u θ0 + Δθ • u' := by
  have hu' := deriv_eq_neg_symm_of_steadyStateCombinedOp_eq_zero hab D γ hU hFhat_deriv hJFhat_cont
    hG_cont hG_deriv hJG_cont hu_U hu hsol L hL
  rw [eulerContinuationStep_def, hu', smul_neg, sub_eq_add_neg]

/-- First-order tangent accuracy of `eulerContinuationStep`: the truncation error
$\mathbf{u}(\theta_0 + \Delta\theta) - \mathbf{u}_{\mathrm{Euler}}(\Delta\theta)$ has zero
derivative at $\Delta\theta = 0$. -/
theorem hasDerivAt_sub_eulerContinuationStep
    {u : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)} {u' : ODE.C2Interval a b (Fin Ns → ℝ)}
    {θ0 : ℝ} (hu_U : ∀ x : Set.Icc a b, u θ0 x ∈ U) (hu : HasDerivAt u u' θ0)
    (hsol : ∀ᶠ θ in 𝓝 θ0, steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u θ) = 0)
    (L : ODE.C2Interval a b (Fin Ns → ℝ) ≃L[ℝ]
      C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ))
    (hL : (L : ODE.C2Interval a b (Fin Ns → ℝ) →L[ℝ]
        C(Set.Icc a b, Fin Ns → ℝ) × (Fin Ns → ℝ) × (Fin Ns → ℝ)) =
      steadyStateJacobianOp a b hab Ns D γ JFhat JG θ0 (u θ0)) :
    HasDerivAt
      (fun Δθ ↦ u (θ0 + Δθ) - eulerContinuationStep a b Ns γ G (u θ0) L Δθ) 0 0 := by
  have hu0' : HasDerivAt u u' (θ0 + 0) := by rwa [add_zero]
  have hu_shift : HasDerivAt (fun Δθ ↦ u (θ0 + Δθ)) u' 0 :=
    (hu0'.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ0)).congr_deriv (one_smul ℝ u')
  have heuler_eq : (fun Δθ ↦ eulerContinuationStep a b Ns γ G (u θ0) L Δθ) =
      fun Δθ : ℝ ↦ u θ0 + Δθ • u' :=
    funext (eulerContinuationStep_eq_add_deriv hab D γ hU hFhat_deriv hJFhat_cont hG_cont hG_deriv
      hJG_cont hu_U hu hsol L hL)
  have heuler : HasDerivAt (fun Δθ ↦ eulerContinuationStep a b Ns γ G (u θ0) L Δθ) u' 0 := by
    rw [heuler_eq]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const u').const_add (u θ0)).congr_deriv (one_smul ℝ u')
  exact (hu_shift.sub heuler).congr_deriv (sub_self u')

end TangentAndEuler

end LocalContinuationAndEuler

/-! ### 5. Fredholm alternative solvability and Section 2.1 errata witnesses -/

section FredholmAndErrata

private lemma hasDerivAt_id_mul_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun θ : ℝ ↦ θ * g θ) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [mem_compl_singleton_iff] at ht
  simp [smul_eq_mul, inv_mul_cancel_left₀ ht]

/-- **Fredholm alternative continuation necessity**: along any differentiable branch
$\theta \mapsto \mathbf{u}(\theta)$ anchored at $\mathbf{u}(0) = \mathbf{u}_0$ that solves
$\Phi(\theta, \mathbf{u}(\theta)) = \mathbf{0}$ near $\theta = 0$ with $\gamma \ne 0$, the
heterogeneous perturbation $\mathbf{G}(\mathbf{u}_0, \cdot)$ is $L^2$-orthogonal on $[a, b]$ to
every adjoint nullvector $\mathbf{v} \in \ker(\mathsf{D}\frac{\mathrm{d}^2}{\mathrm{d}x^2} +
\gamma \mathbf{j}_{\hat{\mathbf{F}}}(\mathbf{u}_0)^\top)$. -/
theorem integral_dotProduct_het_eq_zero_of_continuation {a b : ℝ} {hab : a ≤ b} (hab_lt : a < b)
    {Ns : ℕ} (D : Fin Ns → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)} {G : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ)}
    {JFhat : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ}
    {U : Set (Fin Ns → ℝ)} (hU : IsOpen U) {u0 : Fin Ns → ℝ} (hu0_U : u0 ∈ U)
    (hFhat_cont : ContinuousOn Fhat U)
    (hFhat_deriv : HasFDerivAt Fhat (Matrix.mulVecLin (JFhat u0)).toContinuousLinearMap u0)
    (hG_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2) (U ×ˢ Set.univ))
    {v : ODE.C2Interval a b (Fin Ns → ℝ)}
    (hv : ODE.neumannLinearOp a b hab Ns D (γ • JFhat u0)ᵀ v = 0)
    {u : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)} {u' : ODE.C2Interval a b (Fin Ns → ℝ)}
    (hu : HasDerivAt u u' 0) (hu0 : u 0 = ODE.C2Interval.constL u0)
    (hsol : ∀ᶠ θ in 𝓝 (0 : ℝ), steadyStateCombinedOp a b hab Ns D γ Fhat G (θ, u θ) = 0) :
    ∫ x in a..b,
      dotProduct (G u0 (Set.projIcc a b hab x)) (v (Set.projIcc a b hab x)) = 0 := by
  have hu'_bc : ODE.C2Interval.neumannBCL hab u' = (0, 0) :=
    ((ODE.C2Interval.neumannBCL (E := Fin Ns → ℝ) hab).hasFDerivAt.comp_hasDerivAt 0 hu).unique
      ((hasDerivAt_const (0 : ℝ) ((0, 0) : (Fin Ns → ℝ) × (Fin Ns → ℝ))).congr_of_eventuallyEq
        (hsol.mono fun _ hθ ↦ congrArg Prod.snd hθ))
  let U_C2 : Set (ODE.C2Interval a b (Fin Ns → ℝ)) :=
    ODE.C2Interval.toContinuousMapL ⁻¹' {g : C(Set.Icc a b, Fin Ns → ℝ) | Set.range g ⊆ U}
  have hU_C2_open : IsOpen U_C2 :=
    (ContinuousMap.isOpen_setOfPred_range_subset hU).preimage
      ODE.C2Interval.toContinuousMapL.continuous
  have hu0_C2 : u 0 ∈ U_C2 := by rw [hu0]; rintro _ ⟨x, rfl⟩; exact hu0_U
  have hev_U : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ x : Set.Icc a b, u θ x ∈ U :=
    (hu.continuousAt.eventually (hU_C2_open.mem_nhds hu0_C2)).mono fun _ hθ x ↦ hθ ⟨x, rfl⟩
  have hev_pde : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (x : Set.Icc a b) (i : Fin Ns),
      D i * (u θ).secondDerivMap x i + γ * (Fhat (u θ x) i + θ * G (u θ x) x i) = 0 := by
    filter_upwards [hsol, hev_U] with θ hθ hθU x i
    have hcont_θ : Continuous (fun y : Set.Icc a b ↦ Fhat (u θ y) + θ • G (u θ y) y) :=
      (hFhat_cont.comp_continuous (u θ).toContinuousMap.continuous hθU).add
        ((hG_cont.comp_continuous ((u θ).toContinuousMap.continuous.prodMk continuous_id)
          fun y ↦ ⟨hθU y, Set.mem_univ y⟩).const_smul θ)
    have hx := congrFun (congrArg (fun p ↦ p.1 x) hθ) i
    rwa [steadyStateCombinedOp_fst_apply a b hab Ns D γ Fhat G θ (u θ) hcont_θ x] at hx
  have hlin_eq : ∀ x : Set.Icc a b,
      (ODE.neumannLinearOp a b hab Ns D (γ • JFhat u0) u').1 x = -(γ • G u0 x) := by
    intro x; ext i
    have hdd : HasDerivAt (fun θ ↦ (u θ).secondDerivMap x i) (u'.secondDerivMap x i) 0 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ) i).comp
        (ContinuousMap.evalCLM ℝ x)).comp
          (ODE.C2Interval.secondDerivL (a := a) (b := b)
            (E := Fin Ns → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hu
    have heval : HasDerivAt (fun θ ↦ u θ x) (u' x) 0 :=
      (ODE.C2Interval.evalCLM (a := a) (b := b) (E := Fin Ns → ℝ) x).hasFDerivAt.comp_hasDerivAt
        0 hu
    have hu0_x : u 0 x = u0 := by rw [hu0]; rfl
    have hF_der : HasDerivAt (fun θ ↦ Fhat (u θ x) i) ((JFhat u0 *ᵥ u' x) i) 0 := by
      have hF0 : HasFDerivAt Fhat (Matrix.mulVecLin (JFhat u0)).toContinuousLinearMap (u 0 x) :=
        hu0_x.symm ▸ hFhat_deriv
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Ns ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt 0 (hF0.comp_hasDerivAt 0 heval)
    have hG_at0 : ContinuousAt (fun θ : ℝ ↦ G (u θ x) x i) 0 := by
      have hG_at_pt : ContinuousAt (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2)
          (u 0 x, x) :=
        hG_cont.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hu0_x.symm ▸ hu0_U, Set.mem_univ x⟩)
      have harg : ContinuousAt (fun θ : ℝ ↦ (u θ x, x)) 0 :=
        heval.continuousAt.prodMk_nhds (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ x) 0)
      have hG_comp : ContinuousAt (fun θ : ℝ ↦ G (u θ x) x) 0 :=
        ContinuousAt.comp (g := fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ G vx.1 vx.2)
          (f := fun θ : ℝ ↦ (u θ x, x)) hG_at_pt harg
      exact ContinuousAt.comp (g := fun v : Fin Ns → ℝ ↦ v i)
        (f := fun θ : ℝ ↦ G (u θ x) x) (continuous_apply i).continuousAt hG_comp
    have hθG_der : HasDerivAt (fun θ : ℝ ↦ θ * G (u θ x) x i) (G u0 x i) 0 := by
      simpa [hu0_x] using hasDerivAt_id_mul_of_continuousAt hG_at0
    have htot_der : HasDerivAt
        (fun θ ↦ D i * (u θ).secondDerivMap x i + γ * (Fhat (u θ x) i + θ * G (u θ x) x i))
        (D i * u'.secondDerivMap x i + γ * ((JFhat u0 *ᵥ u' x) i + G u0 x i)) 0 :=
      (hdd.const_mul (D i)).add ((hF_der.add hθG_der).const_mul γ)
    have hzero_der := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hev_pde.mono fun θ hθ ↦ hθ x i)
    have hid := htot_der.unique hzero_der
    simp only [ODE.neumannLinearOp_fst_apply, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith
  have horth := ODE.integral_dotProduct_neumannLinearOp_eq_zero hab_lt D (γ • JFhat u0) hv hu'_bc
  have hrew : ∫ x in a..b,
        dotProduct ((ODE.neumannLinearOp a b hab_lt.le Ns D (γ • JFhat u0) u').1
          (Set.projIcc a b hab_lt.le x)) (v (Set.projIcc a b hab_lt.le x)) =
      (-γ) * ∫ x in a..b,
        dotProduct (G u0 (Set.projIcc a b hab x)) (v (Set.projIcc a b hab x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change dotProduct ((ODE.neumannLinearOp a b hab Ns D (γ • JFhat u0) u').1
        (Set.projIcc a b hab x)) (v (Set.projIcc a b hab x)) = _
    rw [hlin_eq (Set.projIcc a b hab x), neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
  rw [hrew, mul_eq_zero] at horth
  exact horth.resolve_left (neg_ne_zero.mpr hγ)

/-- Pointwise convergence $\mathbf{u}^\star_\theta(\mathbf{x}) \to \mathbf{u}_0$ as $\theta \to
0^+$ in $[0, 1]$ for every `IsTuringBaseStateBranch` and every $\mathbf{x} \in \Omega$. -/
theorem turingBaseStateBranch_tendsto_zero {d Ns : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {D : Fin Ns → ℝ} {γ : ℝ} {Fhat : (Fin Ns → ℝ) → (Fin Ns → ℝ)}
    {G : (Fin Ns → ℝ) → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    {u0 : Fin Ns → ℝ} {uBranch : ℝ → EuclideanSpace ℝ (Fin d) → (Fin Ns → ℝ)}
    (hb : IsTuringBaseStateBranch Ω n D γ Fhat G u0 uBranch)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (Ω : Set _)) :
    Tendsto (fun θ ↦ uBranch θ x) (𝓝[Set.Icc 0 1] 0) (𝓝 u0) := by
  rw [isTuringBaseStateBranch_iff] at hb
  have hcont : ContinuousOn (fun θ : ℝ ↦ uBranch θ x) (Set.Icc 0 1) :=
    hb.2.1.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hx, hθ⟩
  have hcwa := hcont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)
  rwa [ContinuousWithinAt, hb.2.2.2.2 x hx] at hcwa

/-- Counterexample showing why continuity at $\theta = 0$ is indispensable in `IsTuringBaseState`:
on `(0, 1)` with $D = 1$, $\gamma = 1$, $\hat{F}(u) = -u(1 - u)$, and $G = 0$, the piecewise
branch setting $u^\star_0 = 0$ and $u^\star_\theta = 1$ for $\theta \in (0, 1]$ satisfies $C^1$
regularity on $\Omega \times (0, 1]$, steady-state satisfaction on $(0, 1]$, and anchoring
$u^\star_0 = 0$, yet jumps discontinuously to the unrelated steady state $u^\star_1 = 1$ and is
rejected by `IsTuringBaseStateBranch`. -/
theorem exists_discontinuous_at_zero_branch_counterexample :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let Fhat : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u ↦ ![-u 0 * (1 - u 0)]
    let G : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    ∃ uBranch : ℝ → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ),
      IsHomogeneousSteadyState Fhat ![0] ∧
      ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ uBranch p.2 p.1)
        ((Ω : Set _) ×ˢ Set.Ioc (0 : ℝ) 1) ∧
      (∀ θ ∈ Set.Ioc (0 : ℝ) 1,
        IsParameterizedSteadyState Ω outwardNormal1D ![1] 1 Fhat G θ (uBranch θ)) ∧
      (∀ x ∈ (Ω : Set _), uBranch 0 x = ![0]) ∧
      uBranch 1 = (fun _ ↦ ![1]) ∧ uBranch 1 ≠ (fun _ ↦ ![0]) ∧
      ¬ IsTuringBaseStateBranch Ω outwardNormal1D ![1] 1 Fhat G ![0] uBranch := by
  intro Ω Fhat G
  let uBranch : ℝ → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
    fun θ _ ↦ if θ = 0 then ![0] else ![1]
  refine ⟨uBranch, ?_, ?_, ?_, fun _ _ ↦ by simp [uBranch], ?_, ?_, ?_⟩
  · rw [isHomogeneousSteadyState_iff]; ext i; fin_cases i; simp [Fhat]
  · exact (contDiffOn_const (c := (![1] : Fin 1 → ℝ))).congr fun p hp ↦ by
      simp [uBranch, hp.2.1.ne']
  · intro θ hθ
    have hbr : uBranch θ = fun _ ↦ ![1] :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ.1.ne'
    rw [hbr, isParameterizedSteadyState_iff]
    refine ⟨fun _ ↦ contDiffOn_const, fun _ _ i ↦ ?_,
      fun _ _ _ ↦ ⟨differentiableAt_const _, by simp⟩⟩
    fin_cases i; simp [Fhat, G]
  · ext x i; fin_cases i; simp [uBranch]
  · intro heq
    have hval := congrFun (congrFun heq 0) 0
    simp [uBranch] at hval
  · intro hb
    let x₀ : EuclideanSpace ℝ (Fin 1) := lineEquiv1D (1 / 2)
    have hx₀ : x₀ ∈ (Ω : Set _) := by
      rw [SetLike.mem_coe, TauCeti.PDE.mem_intervalDomain, lineEquiv1D_apply_zero]; norm_num
    have ht0 : Tendsto (fun θ ↦ uBranch θ x₀ 0) (𝓝[Set.Ioc 0 1] 0) (𝓝 0) :=
      (((continuous_apply (0 : Fin 1)).tendsto (![0] : Fin 1 → ℝ)).comp
        (turingBaseStateBranch_tendsto_zero hb hx₀)).mono_left
        (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
    have ht1 : Tendsto (fun θ ↦ uBranch θ x₀ 0) (𝓝[Set.Ioc 0 1] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hne : θ ≠ 0 := hθ.1.ne'
      simp [uBranch, hne]
    have hclos : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
      rw [closure_Ioc zero_ne_one]; exact Set.left_mem_Icc.mpr zero_le_one
    have hneBot : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclos
    exact zero_ne_one (tendsto_nhds_unique ht0 ht1)

/-- Unconditional non-invertibility of $\bar{\mathbf{J}}_0(\mathbf{u}_0)$ under the naive
decomposition $\hat{\mathbf{F}} = \mathbf{0}$ ($\mathbf{j}_{\hat{\mathbf{F}}} = 0$) whenever
$a \le b$ and $N_s > 0$: nonzero constant profiles lie in the kernel of
$\bar{\mathbf{J}}_0(\mathbf{u}_0)$. -/
theorem not_isInvertible_steadyStateJacobianOp_zero_homReaction {a b : ℝ} (hab : a ≤ b) {Ns : ℕ}
    (hNs : 0 < Ns) (D : Fin Ns → ℝ) (γ : ℝ)
    (JG : (Fin Ns → ℝ) → Set.Icc a b → Matrix (Fin Ns) (Fin Ns) ℝ) (u0 : Fin Ns → ℝ) :
    ¬ (steadyStateJacobianOp a b hab Ns D γ 0 JG 0 (ODE.C2Interval.constL u0)).IsInvertible := by
  rw [steadyStateJacobianOp_zero_constL]
  intro hinv
  let w : ODE.C2Interval a b (Fin Ns → ℝ) := ODE.C2Interval.constL (fun _ ↦ (1 : ℝ))
  have hw_ker : ODE.neumannLinearOp a b hab Ns D (γ • (0 : (Fin Ns → ℝ) →
      Matrix (Fin Ns) (Fin Ns) ℝ) u0) w =
      ODE.neumannLinearOp a b hab Ns D (γ • (0 : (Fin Ns → ℝ) →
        Matrix (Fin Ns) (Fin Ns) ℝ) u0) 0 := by
    refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (by simp [w])
    ext i; simp [w]
  have hval := congrArg (fun u : ODE.C2Interval a b (Fin Ns → ℝ) ↦
    u ⟨a, Set.left_mem_Icc.mpr hab⟩ ⟨0, hNs⟩) (hinv.injective hw_ker)
  simp [w] at hval

/-- Sharp Fredholm obstruction under the naive decomposition $\hat{\mathbf{F}} = \mathbf{0},
\mathbf{G} = \mathbf{F}$: whenever $a < b$, $\gamma \ne 0$, and at least one species has nonzero
spatial integral $\int_a^b F_i(\mathbf{u}_0, x)\,\mathrm{d}x \ne 0$, no differentiable steady-state
branch anchored at $\mathbf{u}_0$ exists near $\theta = 0$. -/
theorem not_exists_hasDerivAt_continuation_zero_homReaction_of_integral_ne_zero {a b : ℝ}
    {hab : a ≤ b} (hab_lt : a < b) {Ns : ℕ} (D : Fin Ns → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    (F : (Fin Ns → ℝ) → Set.Icc a b → (Fin Ns → ℝ))
    {U : Set (Fin Ns → ℝ)} (hU : IsOpen U) {u0 : Fin Ns → ℝ} (hu0_U : u0 ∈ U)
    (hF_cont : ContinuousOn (fun vx : (Fin Ns → ℝ) × Set.Icc a b ↦ F vx.1 vx.2) (U ×ˢ Set.univ))
    (hint : ∃ i : Fin Ns, (∫ x in a..b, F u0 (Set.projIcc a b hab x) i) ≠ 0) :
    ¬ ∃ (u : ℝ → ODE.C2Interval a b (Fin Ns → ℝ)) (u' : ODE.C2Interval a b (Fin Ns → ℝ)),
      HasDerivAt u u' 0 ∧ u 0 = ODE.C2Interval.constL u0 ∧
      ∀ᶠ θ in 𝓝 (0 : ℝ), steadyStateCombinedOp a b hab Ns D γ (fun _ ↦ 0) F (θ, u θ) = 0 := by
  rintro ⟨u, u', hu, hu0, hsol⟩
  rcases hint with ⟨i, hi⟩
  let v : ODE.C2Interval a b (Fin Ns → ℝ) := ODE.C2Interval.constL (Pi.single i (1 : ℝ))
  have hv : ODE.neumannLinearOp a b hab Ns D
      (γ • (0 : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ) u0)ᵀ v = 0 := by
    refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (by simp [v])
    ext j; simp [v]
  have hFhat_der : HasFDerivAt (fun _ : Fin Ns → ℝ ↦ (0 : Fin Ns → ℝ))
      (Matrix.mulVecLin ((0 : (Fin Ns → ℝ) → Matrix (Fin Ns) (Fin Ns) ℝ)
        u0)).toContinuousLinearMap u0 := by
    simpa [Matrix.mulVecLin_zero] using hasFDerivAt_const (𝕜 := ℝ) (0 : Fin Ns → ℝ) u0
  have hFhat_cont : ContinuousOn (fun _ : Fin Ns → ℝ ↦ (0 : Fin Ns → ℝ)) U := continuousOn_const
  have horth := integral_dotProduct_het_eq_zero_of_continuation hab_lt D hγ hU hu0_U
    hFhat_cont hFhat_der hF_cont hv hu hu0 hsol
  have hcongr : (∫ x in a..b,
        dotProduct (F u0 (Set.projIcc a b hab x)) (v (Set.projIcc a b hab x))) =
      ∫ x in a..b, F u0 (Set.projIcc a b hab x) i :=
    intervalIntegral.integral_congr fun x _ ↦ by simp [v]
  exact hi (hcongr ▸ horth)

/-- Counterexample showing that smooth continuation across $[0, 1]$ can still succeed under the
naive decomposition $\hat{\mathbf{F}} = \mathbf{0}, \mathbf{G} = \mathbf{F}$ when the Fredholm
orthogonality condition holds at $\mathbf{u}_0$: on `(0, 1)` with $D = 1$, $\gamma = 1$, and
$F(u, x) = -u + \pi^2 \cos(\pi x)$, the average reaction $\hat{F}(u) = -u$ is nonzero and
$\bar{\mathbf{J}}_0$ is singular under $\hat{F}_{\mathrm{naive}} = 0$, yet the smooth family
$u^\star_\theta(x) = \frac{\theta \pi^2}{\pi^2 + \theta}\cos(\pi x)$ satisfies
`IsTuringBaseStateBranch` and reaches $u^\star_1(x) = \frac{\pi^2}{\pi^2 + 1}\cos(\pi x)$. -/
theorem exists_turingBaseState_with_zero_homReaction :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let F : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
      fun u x ↦ ![-u 0 + π ^ 2 * Real.cos (π * x 0)]
    let uBranch : ℝ → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
      fun θ x ↦ ![θ * π ^ 2 / (π ^ 2 + θ) * Real.cos (π * x 0)]
    avgReaction Ω F = (fun u ↦ ![-u 0]) ∧
    ¬ (steadyStateJacobianOp 0 1 zero_le_one 1 ![1] 1 0
        (fun _ _ ↦ Matrix.of ![![(-1 : ℝ)]]) 0 (ODE.C2Interval.constL ![0])).IsInvertible ∧
    IsTuringBaseStateBranch Ω outwardNormal1D ![1] 1 (fun _ ↦ 0) F ![0] uBranch ∧
    IsTuringBaseState Ω outwardNormal1D ![1] 1 (fun _ ↦ 0) F ![0]
      (fun x ↦ ![π ^ 2 / (π ^ 2 + 1) * Real.cos (π * x 0)]) := by
  intro Ω F uBranch
  have havg : avgReaction Ω F = fun u ↦ ![-u 0] :=
    funext fun u ↦ by
      simpa [F, add_zero] using (avgReaction_affineCosine_intervalDomain 0 (π ^ 2) u).1
  have hnot_inv : ¬ (steadyStateJacobianOp 0 1 zero_le_one 1 ![1] 1 0
      (fun _ _ ↦ Matrix.of ![![(-1 : ℝ)]]) 0 (ODE.C2Interval.constL ![0])).IsInvertible :=
    not_isInvertible_steadyStateJacobianOp_zero_homReaction zero_le_one zero_lt_one ![1] 1 _ ![0]
  have hpi2_pos : 0 < π ^ 2 := pow_pos Real.pi_pos 2
  let S : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := Set.univ ×ˢ Set.Ioi (-(π ^ 2))
  have hsub_Icc : (Ω : Set _) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ S := by
    rintro ⟨x, θ⟩ ⟨_, hθ⟩
    refine ⟨Set.mem_univ x, ?_⟩
    change -(π ^ 2) < θ
    linarith [hθ.1, hpi2_pos]
  have hcd_S : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ uBranch p.2 p.1) S := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    have hcoord : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0) := by
      rw [show (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.1 0) = lineEquiv1D.symm ∘ Prod.fst from
        funext fun _ ↦ by simp]
      exact lineEquiv1D.symm.contDiff.comp contDiff_fst
    have hcos_p : ContDiffOn ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ Real.cos (π * p.1 0)) S :=
      (Real.contDiff_cos.comp (contDiff_const.mul hcoord)).contDiffOn
    have hden_ne : ∀ p ∈ S, π ^ 2 + p.2 ≠ 0 := fun p hp ↦ by
      have hlt : -(π ^ 2) < p.2 := hp.2; linarith
    exact (((contDiff_snd.mul contDiff_const).contDiffOn).div
      (contDiff_const.add contDiff_snd).contDiffOn hden_ne).mul hcos_p
  have hbranch : IsTuringBaseStateBranch Ω outwardNormal1D ![1] 1 (fun _ ↦ 0) F ![0] uBranch := by
    rw [isTuringBaseStateBranch_iff]
    refine ⟨by rw [isHomogeneousSteadyState_iff], hcd_S.continuousOn.mono hsub_Icc,
      (hcd_S.of_le le_top).mono ((Set.prod_mono_right Set.Ioc_subset_Icc_self).trans hsub_Icc),
      fun θ hθ ↦ ?_, fun x _ ↦ by ext i; fin_cases i; simp [uBranch]⟩
    let c : ℝ := θ * π ^ 2 / (π ^ 2 + θ)
    have hden : π ^ 2 + θ ≠ 0 := by linarith [hθ.1]
    have hcos : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.cos (π * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hd1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.cos (π * s)) (-π * Real.sin (π * t)) t := by
      convert ((hasDerivAt_id' t).const_mul π).cos using 1; ring
    have hd2 (s : ℝ) : iteratedDeriv 2 (fun y : ℝ ↦ c * Real.cos (π * y)) s =
        -(π ^ 2) * (c * Real.cos (π * s)) := by
      have h' : HasDerivAt (fun y : ℝ ↦ -π * Real.sin (π * y))
          (-(π ^ 2) * Real.cos (π * s)) s := by
        convert (((hasDerivAt_id' s).const_mul π).sin).const_mul (-π) using 1; ring
      have hcos2 : iteratedDeriv 2 (fun y : ℝ ↦ Real.cos (π * y)) s =
          -(π ^ 2) * Real.cos (π * s) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (fun y : ℝ ↦ Real.cos (π * y)) = fun y ↦ -π * Real.sin (π * y) from
            funext fun y ↦ (hd1 y).deriv, h'.deriv]
      change iteratedDeriv 2 (c • fun y ↦ Real.cos (π * y)) s = _
      rw [iteratedDeriv_const_smul (by fun_prop), hcos2, smul_eq_mul]; ring
    change IsParameterizedSteadyState Ω outwardNormal1D ![1] 1 (fun _ ↦ 0) F θ
      (fun x ↦ ![c * Real.cos (π * x 0)])
    refine (isParameterizedSteadyState_intervalDomain_iff ![1] 1 (fun _ ↦ 0) F θ
      (fun s ↦ ![c * Real.cos (π * s)])).mpr ⟨fun i ↦ ?_, fun s _ i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; exact ((contDiff_const.mul hcos).contDiffOn).of_le le_top
    · fin_cases i
      dsimp only [F]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply, zero_add, one_mul,
        lineEquiv1D_apply_zero]
      rw [hd2 s]
      dsimp only [c]
      field_simp [hden]
      ring
    · fin_cases i
      refine ⟨(hcos.differentiable (by simp) 0).const_mul c, ?_,
        (hcos.differentiable (by simp) 1).const_mul c, ?_⟩
      · simp [deriv_const_mul _ (hcos.differentiable (by simp) 0), (hd1 0).deriv]
      · simp [deriv_const_mul _ (hcos.differentiable (by simp) 1), (hd1 1).deriv]
  refine ⟨havg, hnot_inv, hbranch,
    (isTuringBaseState_iff Ω outwardNormal1D ![1] 1 (fun _ ↦ 0) F ![0] _).mpr
      ⟨uBranch, hbranch, ?_⟩⟩
  ext x i; fin_cases i; simp [uBranch]

end FredholmAndErrata

end Papers.arxiv_2301_08373
