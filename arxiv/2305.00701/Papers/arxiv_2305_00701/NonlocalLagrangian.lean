module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "First integrals of
   nonlinear differential equations from nonlocal constants", arXiv:2305.00701 (v1),
   https://arxiv.org/abs/2305.00701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.Variational.NullLagrangian
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Constants for Euler–Lagrange and Jacobi-Type Equations

This module formalizes the foundational Lagrangian and nonlocal-constant framework from Section 1
of Mattia Scomparin's *"First integrals of nonlinear differential equations from nonlocal
constants"* (`arXiv:2305.00701v1`):

1. **Euler–Lagrange operator and Gorni–Zampieri nonlocal constant**: Given a time-dependent
   Lagrangian `L : ℝ → ℝ × ℝ → ℝ` (mapping `(t, (x, v))` to `L(t, x, v)`) and a smooth
   one-parameter family of perturbed motions `xFamily : ℝ → ℝ → ℝ` with `xFamily 0 = x`, the
   Gorni–Zampieri nonlocal constant is conserved along every solution of the Euler–Lagrange
   equation, and agrees up to an initial gauge term with `TauCeti.noetherCharge` when the
   infinitesimal variation is a total time derivative.
2. **Jacobi-type second-order ODE and Nucci–Tamizhmani Lagrangian**: A second-order ODE in
   Jacobi-type form `x'' + (1 / 2) ∂_x φ(t, x) x'² + ∂_t φ(t, x) x' + B(t, x) = 0` is equivalent
   to the Euler–Lagrange equation of `L(t, x, v) = (1 / 2) exp(φ(t, x)) v² + δ₁(t, x) v + δ₂(t, x)`
   whenever `∂_t δ₁ - ∂_x δ₂ = exp(φ) B`.

## Main declarations

* `lagrangianVelPart`, `lagrangianPosPart`, `eulerLagrangeResidual`,
  `eulerLagrangeResidual_eq_eulerLagrange1D`, `IsEulerLagrangeSolOn`: partial derivatives of
  `L(t, x, v)`, definitional bridge to `TauCeti.eulerLagrange1D`, and the pointwise / interval
  Euler–Lagrange equation.
* `isActionStationary_of_isEulerLagrangeSolOn`, `isEulerLagrangeSolOn_iff_isActionStationary`:
  equivalence between `IsEulerLagrangeSolOn` and Hamilton's principle `TauCeti.IsActionStationary`
  on compact subintervals.
* `perturbedVariation`, `gorniZampieriNonlocalConst`, `gorniZampieriNonlocalConst_eq_of_zero_eq`:
  the infinitesimal variation of `L` along a one-parameter perturbed motion and the Gorni–Zampieri
  nonlocal constant.
* `hasDerivAt_gorniZampieriNonlocalConst`, `gorniZampieriNonlocalConst_eq_const`: conservation of
  the Gorni–Zampieri nonlocal constant along Euler–Lagrange solutions.
* `gorniZampieriNonlocalConst_eq_noetherCharge_sub`: comparison with `TauCeti.noetherCharge` under a
  gauge-symmetry condition.
* `expShiftFamily`, `hasDerivAt_expShiftFamily_param`, `contDiffOn_expShiftFamily`: the
  exponential-shift one-parameter perturbed motion family, its infinitesimal parameter derivative,
  and its `C²` regularity on open intervals.
* `jacobiResidual`, `IsJacobiSolOn`, `nucciLagrangian`: Jacobi-type second-order ODE and the
  Nucci–Tamizhmani Lagrangian.
* `eulerLagrangeResidual_nucciLagrangian`,
  `isEulerLagrangeSolOn_nucciLagrangian_iff_isJacobiSolOn`: exact Euler–Lagrange reduction to the
  Jacobi-type ODE.
* `nucciLagrangian_compatibility_witness`, `isJacobiSolOn_exp_witness`,
  `gorniZampieriNonlocalConst_witness`, `gorniZampieriNonlocalConst_noetherCharge_witness`:
  concrete non-vacuity witnesses on genuine smooth functions.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`, Section 1):
  * `\eqref{eq:E-L}` (line 58): `eulerLagrangeResidual`, `IsEulerLagrangeSolOn`.
  * Theorem `\ref{teo:nonloconst}`, `\eqref{eq:nonlocGZ}` (lines 68–74):
    `perturbedVariation`, `gorniZampieriNonlocalConst`,
    `hasDerivAt_gorniZampieriNonlocalConst`, `gorniZampieriNonlocalConst_eq_const`.
  * `\eqref{eq:J}` (line 81): `jacobiResidual`, `IsJacobiSolOn`.
  * `\eqref{eq:Nucci}`, `\eqref{eq:constrLL}` (lines 97–99, 262): `nucciLagrangian`,
    `eulerLagrangeResidual_nucciLagrangian`,
    `isEulerLagrangeSolOn_nucciLagrangian_iff_isJacobiSolOn`.
  * `\eqref{eq:pert}`, `\eqref{eq:pertx}` (lines 140, 278): `expShiftFamily`,
    `hasDerivAt_expShiftFamily_param`, `contDiffOn_expShiftFamily`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Euler–Lagrange Equation and Gorni–Zampieri Nonlocal Constant -/

section NonlocalConstant

/-- Velocity partial derivative `∂_v L(t, x, v)` of a time-dependent Lagrangian
`L : ℝ → ℝ × ℝ → ℝ` at `(t, x, v)`. Takes `0` if non-differentiable in `v`. -/
noncomputable def lagrangianVelPart (L : ℝ → ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  partialSnd (L t) (x, v)

/-- Definitional unfolding of `lagrangianVelPart`. -/
theorem lagrangianVelPart_def (L : ℝ → ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagrangianVelPart L t x v = partialSnd (L t) (x, v) := rfl

/-- Pointwise evaluation of `lagrangianVelPart`. -/
@[simp, grind =]
theorem lagrangianVelPart_apply (L : ℝ → ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagrangianVelPart L t x v = deriv (fun w ↦ L t (x, w)) v :=
  partialSnd_def (L t) (x, v)

/-- Position partial derivative `∂_x L(t, x, v)` of a time-dependent Lagrangian
`L : ℝ → ℝ × ℝ → ℝ` at `(t, x, v)`. Takes `0` if non-differentiable in `x`. -/
noncomputable def lagrangianPosPart (L : ℝ → ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  partialFst (L t) (x, v)

/-- Definitional unfolding of `lagrangianPosPart`. -/
theorem lagrangianPosPart_def (L : ℝ → ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagrangianPosPart L t x v = partialFst (L t) (x, v) := rfl

/-- Pointwise evaluation of `lagrangianPosPart`. -/
@[simp, grind =]
theorem lagrangianPosPart_apply (L : ℝ → ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagrangianPosPart L t x v = deriv (fun q ↦ L t (q, v)) x :=
  partialFst_def (L t) (x, v)

/-- Pointwise Euler–Lagrange residual `d/dt [∂_v L(t, x(t), x'(t))] - ∂_x L(t, x(t), x'(t))`,
defined directly via `TauCeti.eulerLagrange1D`. -/
noncomputable def eulerLagrangeResidual (L : ℝ → ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  TauCeti.eulerLagrange1D (fun (v, q, s) ↦ L s (q, v)) x t

/-- Definitional unfolding of `eulerLagrangeResidual`. -/
theorem eulerLagrangeResidual_def (L : ℝ → ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeResidual L x t =
      deriv (fun s ↦ lagrangianVelPart L s (x s) (deriv x s)) t -
        lagrangianPosPart L t (x t) (deriv x t) := rfl

/-- Definitional bridge identifying `eulerLagrangeResidual` with `TauCeti.eulerLagrange1D`. -/
theorem eulerLagrangeResidual_eq_eulerLagrange1D (L : ℝ → ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeResidual L x t = TauCeti.eulerLagrange1D (fun (v, q, s) ↦ L s (q, v)) x t := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a `C²` solution of the Euler–Lagrange equation for `L`
on a time domain `J : Set ℝ`. -/
def IsEulerLagrangeSolOn (L : ℝ → ℝ × ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, eulerLagrangeResidual L x t = 0

/-- Characterizes `IsEulerLagrangeSolOn` in terms of `C²` regularity and pointwise vanishing of
`eulerLagrangeResidual`. -/
@[simp, grind =]
theorem isEulerLagrangeSolOn_iff (L : ℝ → ℝ × ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsEulerLagrangeSolOn L x J ↔ ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, eulerLagrangeResidual L x t = 0 :=
  Iff.rfl

/-- **Hamilton's principle (forward direction)**: every `C²` Euler–Lagrange solution `x` on an
open time set `J` whose 1-jet lies in an open domain `W` where `L` is `C²` is stationary for the
action functional (`TauCeti.IsActionStationary 2 L x a b`) on every compact subinterval
`uIcc a b ⊆ J`. -/
theorem isActionStationary_of_isEulerLagrangeSolOn {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hmap : ∀ s ∈ J, (s, x s, deriv x s) ∈ W)
    (hsol : IsEulerLagrangeSolOn L x J) {a b : ℝ} (hab : uIcc a b ⊆ J) :
    TauCeti.IsActionStationary 2 L x a b := by
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 x t :=
    fun t ht ↦ hsol.1.contDiffAt (hJ.mem_nhds (hab ht))
  have hLt : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (t, x t, deriv x t) :=
    fun t ht ↦ hL.contDiffAt (hW.mem_nhds (hmap t (hab ht)))
  refine (TauCeti.isActionStationary_iff_eulerLagrange1D
    (L := fun (v, q, s) ↦ L s (q, v)) le_rfl (by simp) hq hLt).mpr fun t ht ↦ ?_
  exact hsol.2 t (hab (uIoo_subset_uIcc_self ht))

/-- **Characterization of Euler–Lagrange solutions via stationary action**: on an open time set
`J`, when `L` is `C²` on an open domain `W` containing `(s, x s, deriv x s)` for all `s ∈ J`,
`x` is a `C²` Euler–Lagrange solution on `J` if and only if `x` is `C²` on `J` and stationary
for the action (`TauCeti.IsActionStationary 2 L x a b`) on every compact subinterval
`uIcc a b ⊆ J`. -/
theorem isEulerLagrangeSolOn_iff_isActionStationary {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hmap : ∀ s ∈ J, (s, x s, deriv x s) ∈ W) :
    IsEulerLagrangeSolOn L x J ↔
      ContDiffOn ℝ 2 x J ∧ ∀ a b : ℝ, uIcc a b ⊆ J → TauCeti.IsActionStationary 2 L x a b := by
  refine ⟨fun hsol ↦ ⟨hsol.1, fun _ _ hab ↦
      isActionStationary_of_isEulerLagrangeSolOn hW hL hJ hmap hsol hab⟩,
    fun ⟨hx, hstat⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds ht)
  set ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hab : uIcc (t - ε) (t + ε) ⊆ J := by
    rw [uIcc_of_le (by linarith)]
    intro s hs
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]
    dsimp [ε] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hq : ∀ s ∈ uIcc (t - ε) (t + ε), ContDiffAt ℝ 2 x s :=
    fun s hs ↦ hx.contDiffAt (hJ.mem_nhds (hab hs))
  have hLt : ∀ s ∈ uIcc (t - ε) (t + ε),
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, x s, deriv x s) :=
    fun s hs ↦ hL.contDiffAt (hW.mem_nhds (hmap s (hab hs)))
  have hEL := (TauCeti.isActionStationary_iff_eulerLagrange1D
    (L := fun (v, q, s) ↦ L s (q, v)) le_rfl (by simp) hq hLt).mp (hstat (t - ε) (t + ε) hab)
  have ht_mem : t ∈ uIoo (t - ε) (t + ε) := by
    rw [uIoo_of_lt (by linarith)]
    exact ⟨by linarith, by linarith⟩
  exact hEL t ht_mem

/-- Infinitesimal Lagrangian variation `∂_ε L(s, x_ε(s), x'_ε(s)) |_{ε = 0}` along a one-parameter
family of perturbed motions `xFamily : ℝ → ℝ → ℝ`. -/
noncomputable def perturbedVariation (L : ℝ → ℝ × ℝ → ℝ) (xFamily : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv (fun ε ↦ L s (xFamily ε s, deriv (xFamily ε) s)) 0

/-- Definitional unfolding of `perturbedVariation`. -/
theorem perturbedVariation_def (L : ℝ → ℝ × ℝ → ℝ) (xFamily : ℝ → ℝ → ℝ) (s : ℝ) :
    perturbedVariation L xFamily s =
      deriv (fun ε ↦ L s (xFamily ε s, deriv (xFamily ε) s)) 0 := rfl

/-- Gorni–Zampieri nonlocal constant
`∂_v L(t, x_0(t), x'_0(t)) * ∂_ε x_ε(t)|_{ε = 0} - ∫_{t₀}^t ∂_ε L(s, x_ε(s), x'_ε(s))|_{ε = 0} ds`
associated to a Lagrangian `L` and a one-parameter family of perturbed motions `xFamily`. -/
noncomputable def gorniZampieriNonlocalConst (L : ℝ → ℝ × ℝ → ℝ) (xFamily : ℝ → ℝ → ℝ)
    (t₀ t : ℝ) : ℝ :=
  lagrangianVelPart L t (xFamily 0 t) (deriv (xFamily 0) t) *
      deriv (fun ε ↦ xFamily ε t) 0 -
    ∫ s in t₀..t, perturbedVariation L xFamily s

/-- Definitional unfolding of `gorniZampieriNonlocalConst`. -/
theorem gorniZampieriNonlocalConst_def (L : ℝ → ℝ × ℝ → ℝ) (xFamily : ℝ → ℝ → ℝ)
    (t₀ t : ℝ) :
    gorniZampieriNonlocalConst L xFamily t₀ t =
      lagrangianVelPart L t (xFamily 0 t) (deriv (xFamily 0) t) *
          deriv (fun ε ↦ xFamily ε t) 0 -
        ∫ s in t₀..t, perturbedVariation L xFamily s := rfl

/-- Rewrites `gorniZampieriNonlocalConst` directly in terms of the unperturbed curve `x` and its
derivative `deriv x` when `xFamily 0 = x` on an open set `J` containing `t`. -/
theorem gorniZampieriNonlocalConst_eq_of_zero_eq {L : ℝ → ℝ × ℝ → ℝ}
    {xFamily : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hx₀ : ∀ s ∈ J, xFamily 0 s = x s) (t₀ : ℝ) {t : ℝ} (ht : t ∈ J) :
    gorniZampieriNonlocalConst L xFamily t₀ t =
      lagrangianVelPart L t (x t) (deriv x t) * deriv (fun ε ↦ xFamily ε t) 0 -
        ∫ s in t₀..t, perturbedVariation L xFamily s := by
  have hxt_eq : xFamily 0 =ᶠ[𝓝 t] x := Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) hx₀
  rw [gorniZampieriNonlocalConst_def, hx₀ t ht, hxt_eq.deriv_eq]

private lemma hasDerivAt_comp_triple_jet {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F W) {x v : ℝ → ℝ} {x' v' s : ℝ}
    (hp : (s, x s, v s) ∈ W) (hx : HasDerivAt x x' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun τ ↦ F (τ, x τ, v τ))
      (fderiv ℝ F (s, x s, v s) (1, x', v')) s := by
  have hFd : HasFDerivAt F (fderiv ℝ F (s, x s, v s)) (s, x s, v s) :=
    ((hF.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  exact hFd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hx.prodMk hv))

private lemma hasDerivAt_L_slice_pos {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {s q v : ℝ} (hp : (s, q, v) ∈ W) :
    HasDerivAt (fun y ↦ L s (y, v))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, q, v) (0, 1, 0)) q := by
  have hFd : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, q, v)) (s, q, v) :=
    ((hL.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  exact hFd.comp_hasDerivAt q
    ((hasDerivAt_const q s).prodMk ((hasDerivAt_id q).prodMk (hasDerivAt_const q v)))

private lemma hasDerivAt_L_slice_vel {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {s q v : ℝ} (hp : (s, q, v) ∈ W) :
    HasDerivAt (fun w ↦ L s (q, w))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, q, v) (0, 0, 1)) v := by
  have hFd : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, q, v)) (s, q, v) :=
    ((hL.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  exact hFd.comp_hasDerivAt v
    ((hasDerivAt_const v s).prodMk ((hasDerivAt_const v q).prodMk (hasDerivAt_id v)))

private lemma lagrangianPosPart_eq_fderiv {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {s q v : ℝ} (hp : (s, q, v) ∈ W) :
    lagrangianPosPart L s q v =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, q, v) (0, 1, 0) := by
  rw [lagrangianPosPart_apply]
  exact (hasDerivAt_L_slice_pos hW hL hp).deriv

private lemma lagrangianVelPart_eq_fderiv {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {s q v : ℝ} (hp : (s, q, v) ∈ W) :
    lagrangianVelPart L s q v =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, q, v) (0, 0, 1) := by
  rw [lagrangianVelPart_apply]
  exact (hasDerivAt_L_slice_vel hW hL hp).deriv

private lemma perturbedVariation_eq_of_contDiffOn {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {I₀ J : Set ℝ} (hI₀ : IsOpen I₀) (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ I₀)
    {xFamily : ℝ → ℝ → ℝ} (hxFam : ContDiffOn ℝ 2 (Function.uncurry xFamily) (I₀ ×ˢ J))
    {s : ℝ} (hs : s ∈ J) (hmap : (s, xFamily 0 s, deriv (xFamily 0) s) ∈ W) :
    perturbedVariation L xFamily s =
      lagrangianPosPart L s (xFamily 0 s) (deriv (xFamily 0) s) *
          deriv (fun ε ↦ xFamily ε s) 0 +
        lagrangianVelPart L s (xFamily 0 s) (deriv (xFamily 0) s) *
          deriv (fun τ ↦ deriv (fun ε ↦ xFamily ε τ) 0) s := by
  let u : ℝ × ℝ → ℝ := Function.uncurry xFamily
  have hΩ : IsOpen (I₀ ×ˢ J) := hI₀.prod hJ
  have hu2 : ContDiffOn ℝ 1 (partialSnd u) (I₀ ×ˢ J) := hxFam.partialSnd hΩ
  have hL3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W := hL.of_le one_le_two
  have hq : HasDerivAt (fun ε ↦ u (ε, s)) (partialFst u (0, s)) 0 := by
    rw [partialFst_def]
    exact (hxFam.differentiableAt_fst hΩ one_le_two (p := (0, s)) ⟨h0, hs⟩).hasDerivAt
  have hv : HasDerivAt (fun ε ↦ partialSnd u (ε, s)) (partialFst (partialSnd u) (0, s)) 0 := by
    rw [partialFst_def]
    exact (hu2.differentiableAt_fst hΩ le_rfl (p := (0, s)) ⟨h0, hs⟩).hasDerivAt
  have hL3d : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, u (0, s), partialSnd u (0, s)))
      (s, u (0, s), partialSnd u (0, s)) :=
    ((hL3.contDiffAt (hW.mem_nhds hmap)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasDerivAt (fun ε ↦ L s (u (ε, s), partialSnd u (ε, s)))
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) (s, u (0, s), partialSnd u (0, s))
        (0, partialFst u (0, s), partialFst (partialSnd u) (0, s))) 0 := by
    simpa [Function.comp_def] using
      hL3d.comp_hasDerivAt 0 ((hasDerivAt_const 0 s).prodMk (hq.prodMk hv))
  have hfun : (fun ε ↦ L s (xFamily ε s, deriv (xFamily ε) s)) =
      fun ε ↦ L s (u (ε, s), partialSnd u (ε, s)) := by
    ext ε
    rfl
  have hvec : ((0 : ℝ), partialFst u (0, s), partialFst (partialSnd u) (0, s)) =
      partialFst u (0, s) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        partialFst (partialSnd u) (0, s) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hsymm : partialFst (partialSnd u) (0, s) = partialSnd (partialFst u) (0, s) :=
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hxFam ⟨h0, hs⟩
  have hp : (s, u (0, s), partialSnd u (0, s)) = (s, xFamily 0 s, deriv (xFamily 0) s) := rfl
  rw [perturbedVariation_def, hfun, hcomp.deriv, hvec, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, hp, ← lagrangianPosPart_eq_fderiv hW hL3 hmap,
    ← lagrangianVelPart_eq_fderiv hW hL3 hmap, hsymm]
  have hf1 : partialFst u (0, s) = deriv (fun ε ↦ xFamily ε s) 0 := partialFst_def u (0, s)
  have hf2 : partialSnd (partialFst u) (0, s) =
      deriv (fun τ ↦ deriv (fun ε ↦ xFamily ε τ) 0) s := by
    rw [partialSnd_def]
    rfl
  rw [hf1, hf2, mul_comm (lagrangianPosPart _ _ _ _), mul_comm (lagrangianVelPart _ _ _ _)]

/-- **Pointwise Gorni–Zampieri derivative identity**: along a `C²` solution `x` of the
Euler–Lagrange equation on an open interval `J` and a `C²` perturbed family `xFamily` with
`xFamily 0 = x`, the time derivative of `gorniZampieriNonlocalConst L xFamily t₀` at `t ∈ J` is
identically `0`. -/
theorem hasDerivAt_gorniZampieriNonlocalConst {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {I₀ J : Set ℝ} (hI₀ : IsOpen I₀) (hJ : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ I₀)
    {xFamily : ℝ → ℝ → ℝ} (hxFam : ContDiffOn ℝ 2 (Function.uncurry xFamily) (I₀ ×ˢ J))
    {x : ℝ → ℝ} (hx₀ : ∀ s ∈ J, xFamily 0 s = x s) (hsol : IsEulerLagrangeSolOn L x J)
    (hmap : ∀ s ∈ J, (s, xFamily 0 s, deriv (xFamily 0) s) ∈ W)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (gorniZampieriNonlocalConst L xFamily t₀) 0 t := by
  let u : ℝ × ℝ → ℝ := Function.uncurry xFamily
  have hΩ : IsOpen (I₀ ×ˢ J) := hI₀.prod hJ
  have hu1 : ContDiffOn ℝ 1 (partialFst u) (I₀ ×ˢ J) := hxFam.partialFst hΩ
  have hu2 : ContDiffOn ℝ 1 (partialSnd u) (I₀ ×ˢ J) := hxFam.partialSnd hΩ
  have hL3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W := hL.of_le one_le_two
  let df : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2))
  have hdf_cd : ContDiffOn ℝ 1 df W := hL.fderiv_of_isOpen hW le_rfl
  have hjet_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ (s, u (0, s), partialSnd u (0, s))) J :=
    contDiffOn_id.prodMk (((hxFam.of_le one_le_two).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ ⟨h0, hs⟩).prodMk
      (hu2.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ ⟨h0, hs⟩))
  have hvel_cd : ContDiffOn ℝ 1
      (fun s : ℝ ↦ lagrangianVelPart L s (xFamily 0 s) (deriv (xFamily 0) s)) J := by
    have hconst : ContDiffOn ℝ 1 (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ), (1 : ℝ))) J :=
      contDiffOn_const
    refine ((hdf_cd.comp hjet_cd hmap).clm_apply hconst).congr fun s hs ↦ ?_
    exact lagrangianVelPart_eq_fderiv hW hL3 (hmap s hs)
  have hpos_cont : ContinuousOn
      (fun s : ℝ ↦ lagrangianPosPart L s (xFamily 0 s) (deriv (xFamily 0) s)) J := by
    have hconst : ContinuousOn (fun _ : ℝ ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ))) J :=
      continuousOn_const
    refine ((hdf_cd.continuousOn.comp hjet_cd.continuousOn hmap).clm_apply
      hconst).congr fun s hs ↦ ?_
    exact lagrangianPosPart_eq_fderiv hW hL3 (hmap s hs)
  have hvar_eq : ∀ s ∈ J, deriv (fun ε ↦ xFamily ε s) 0 = partialFst u (0, s) :=
    fun s _ ↦ partialFst_def u (0, s)
  have hvar_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ deriv (fun ε ↦ xFamily ε s) 0) J :=
    (hu1.comp (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ ⟨h0, hs⟩).congr hvar_eq
  have hd_var : HasDerivAt (fun s : ℝ ↦ deriv (fun ε ↦ xFamily ε s) 0)
      (deriv (fun τ ↦ deriv (fun ε ↦ xFamily ε τ) 0) t) t :=
    ((hvar_cd.contDiffAt (hJ.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hev : (fun s ↦ lagrangianVelPart L s (x s) (deriv x s)) =ᶠ[𝓝 t]
      fun s ↦ lagrangianVelPart L s (xFamily 0 s) (deriv (xFamily 0) s) := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    have hxeq : xFamily 0 =ᶠ[𝓝 s] x := Filter.eventuallyEq_of_mem (hJ.mem_nhds hs) hx₀
    rw [hx₀ s hs, hxeq.deriv_eq]
  have hd_vel_x : HasDerivAt (fun s ↦ lagrangianVelPart L s (x s) (deriv x s))
      (lagrangianPosPart L t (x t) (deriv x t)) t := by
    have hd0 := ((hvel_cd.contDiffAt (hJ.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 := hd0.congr_of_eventuallyEq hev
    have hEL : deriv (fun s ↦ lagrangianVelPart L s (x s) (deriv x s)) t =
        lagrangianPosPart L t (x t) (deriv x t) :=
      sub_eq_zero.mp (hsol.2 t ht)
    rwa [← hev.deriv_eq, hEL] at hd1
  have hxt_eq : xFamily 0 =ᶠ[𝓝 t] x := Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) hx₀
  have hd_vel : HasDerivAt (fun s ↦ lagrangianVelPart L s (xFamily 0 s) (deriv (xFamily 0) s))
      (lagrangianPosPart L t (xFamily 0 t) (deriv (xFamily 0) t)) t := by
    rw [hx₀ t ht, hxt_eq.deriv_eq]
    exact hd_vel_x.congr_of_eventuallyEq hev.symm
  have hpert_cont : ContinuousOn (perturbedVariation L xFamily) J := by
    have hcont : ContinuousOn
        (fun s : ℝ ↦
          lagrangianPosPart L s (xFamily 0 s) (deriv (xFamily 0) s) *
              deriv (fun ε ↦ xFamily ε s) 0 +
            lagrangianVelPart L s (xFamily 0 s) (deriv (xFamily 0) s) *
              deriv (fun τ ↦ deriv (fun ε ↦ xFamily ε τ) 0) s) J := by
      refine (hpos_cont.mul hvar_cd.continuousOn).add (hvel_cd.continuousOn.mul ?_)
      have hcd2 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (partialFst u) p (0, 1)) (I₀ ×ˢ J) :=
        (hu1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
      refine (hcd2.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨h0, hs⟩).congr fun s hs ↦ ?_
      have heq : deriv (fun τ ↦ deriv (fun ε ↦ xFamily ε τ) 0) s =
          partialSnd (partialFst u) (0, s) := by
        rw [partialSnd_def]
        rfl
      exact heq.trans (hu1.partialSnd_eq_fderiv hΩ le_rfl ⟨h0, hs⟩)
    refine hcont.congr fun s hs ↦ ?_
    exact perturbedVariation_eq_of_contDiffOn hW hL hI₀ hJ h0 hxFam hs (hmap s hs)
  have hd_int : HasDerivAt (fun s ↦ ∫ τ in t₀..s, perturbedVariation L xFamily τ)
      (perturbedVariation L xFamily t) t := by
    refine intervalIntegral.integral_hasDerivAt_right
      ((hpert_cont.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hpert_cont.stronglyMeasurableAtFilter hJ t ht)
      (hpert_cont.continuousAt (hJ.mem_nhds ht))
  have hprod := (hd_vel.fun_mul hd_var).fun_sub hd_int
  have hfun_eq : (fun s ↦
      lagrangianVelPart L s (xFamily 0 s) (deriv (xFamily 0) s) *
          deriv (fun ε ↦ xFamily ε s) 0 -
        ∫ τ in t₀..s, perturbedVariation L xFamily τ) =
      gorniZampieriNonlocalConst L xFamily t₀ := rfl
  rw [hfun_eq] at hprod
  refine hprod.congr_deriv ?_
  rw [perturbedVariation_eq_of_contDiffOn hW hL hI₀ hJ h0 hxFam ht (hmap t ht)]
  ring

/-- **Gorni–Zampieri nonlocal constant theorem**: along a `C²` solution `x` of the
Euler–Lagrange equation on an open convex interval `J` and a `C²` perturbed family `xFamily` with
`xFamily 0 = x`, the Gorni–Zampieri nonlocal constant takes the same value for all `t₁, t₂ ∈ J`. -/
theorem gorniZampieriNonlocalConst_eq_const {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {L : ℝ → ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) W)
    {I₀ J : Set ℝ} (hI₀ : IsOpen I₀) (hJ : IsOpen J) (hJc : Convex ℝ J) (h0 : (0 : ℝ) ∈ I₀)
    {xFamily : ℝ → ℝ → ℝ} (hxFam : ContDiffOn ℝ 2 (Function.uncurry xFamily) (I₀ ×ˢ J))
    {x : ℝ → ℝ} (hx₀ : ∀ s ∈ J, xFamily 0 s = x s) (hsol : IsEulerLagrangeSolOn L x J)
    (hmap : ∀ s ∈ J, (s, xFamily 0 s, deriv (xFamily 0) s) ∈ W)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    gorniZampieriNonlocalConst L xFamily t₀ t₁ = gorniZampieriNonlocalConst L xFamily t₀ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (gorniZampieriNonlocalConst L xFamily t₀) 0 t :=
    fun t ht ↦ hasDerivAt_gorniZampieriNonlocalConst hW hL hI₀ hJ hJc h0 hxFam hx₀ hsol hmap ht₀ ht
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Comparison with `TauCeti.noetherCharge`**: when the infinitesimal variation along `xFamily`
is the total time derivative `d/ds [B(s, x(s))]` of a gauge function `B : ℝ × ℝ → ℝ` on an open
convex interval `J`, the Gorni–Zampieri nonlocal constant equals `TauCeti.noetherCharge` evaluated
at the generator `ξ(s, q) = ∂_ε x_ε(s)|_{ε = 0}` plus the boundary gauge value `B(t₀, x(t₀))`. -/
theorem gorniZampieriNonlocalConst_eq_noetherCharge_sub
    {L : ℝ → ℝ × ℝ → ℝ} {xFamily : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {B : ℝ × ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hB : ContDiffOn ℝ 1 (fun s ↦ B (s, x s)) J)
    (hx₀ : ∀ s ∈ J, xFamily 0 s = x s)
    (hL_diff : ∀ t ∈ J, DifferentiableAt ℝ (fun u ↦ L t (x t, u)) (deriv x t))
    (hgauge : ∀ s ∈ J, perturbedVariation L xFamily s = deriv (fun τ ↦ B (τ, x τ)) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    gorniZampieriNonlocalConst L xFamily t₀ t =
      TauCeti.noetherCharge L (fun p ↦ deriv (fun ε ↦ xFamily ε p.1) 0) B t (x t, deriv x t) +
        B (t₀, x t₀) := by
  have hsub : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
  have hint_eq : (∫ s in t₀..t, perturbedVariation L xFamily s) = B (t, x t) - B (t₀, x t₀) := by
    rw [intervalIntegral.integral_congr fun s hs ↦ hgauge s (hsub hs)]
    have hderiv : ∀ s ∈ Set.uIcc t₀ t,
        HasDerivAt (fun τ ↦ B (τ, x τ)) (deriv (fun τ ↦ B (τ, x τ)) s) s := fun s hs ↦
      ((hB.contDiffAt (hJ.mem_nhds (hsub hs))).differentiableAt one_ne_zero).hasDerivAt
    have hcont : ContinuousOn (deriv (fun τ ↦ B (τ, x τ))) J := by
      have hconst : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) J := continuousOn_const
      refine ((hB.continuousOn_fderiv_of_isOpen hJ le_rfl).clm_apply hconst).congr fun s hs ↦ ?_
      have hfd := ((hB.contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hfd.comp_hasDerivAt s (hasDerivAt_id s)).deriv.symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.mono hsub).intervalIntegrable
  have hxt_eq : xFamily 0 =ᶠ[𝓝 t] x := Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) hx₀
  have hvel_eq : lagrangianVelPart L t (xFamily 0 t) (deriv (xFamily 0) t) =
      fderiv ℝ (fun u ↦ L t (x t, u)) (deriv x t) 1 := by
    rw [hx₀ t ht, hxt_eq.deriv_eq, lagrangianVelPart_apply]
    exact ((hL_diff t ht).hasFDerivAt.comp_hasDerivAt (deriv x t)
      (hasDerivAt_id (deriv x t))).deriv
  have hcharge : TauCeti.noetherCharge L (fun p ↦ deriv (fun ε ↦ xFamily ε p.1) 0) B t
      (x t, deriv x t) =
      fderiv ℝ (fun u ↦ L t (x t, u)) (deriv x t) 1 * deriv (fun ε ↦ xFamily ε t) 0 -
        B (t, x t) := by
    rw [TauCeti.noetherCharge_apply]
    have h1 : (fderiv ℝ (fun u ↦ L t (x t, u)) (deriv x t)) (deriv (fun ε ↦ xFamily ε t) 0) =
        deriv (fun ε ↦ xFamily ε t) 0 * (fderiv ℝ (fun u ↦ L t (x t, u)) (deriv x t)) 1 := by
      have hsmul : deriv (fun ε ↦ xFamily ε t) 0 = deriv (fun ε ↦ xFamily ε t) 0 • (1 : ℝ) := by
        simp
      conv_lhs => rw [hsmul]
      rw [map_smul, smul_eq_mul]
    rw [h1, mul_comm]
  rw [gorniZampieriNonlocalConst_def, hint_eq, hvel_eq, hcharge]
  ring

/-- Exponential-shift one-parameter perturbed motion family
`x_ε(t) = x(t) + ε a(t, x(t)) exp(σ ∫_{t₀}^t b(τ, x(τ)) dτ)`. -/
noncomputable def expShiftFamily (a b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ : ℝ) (ε t : ℝ) : ℝ :=
  x t + ε * a (t, x t) * Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ))

/-- Definitional unfolding of `expShiftFamily`. -/
theorem expShiftFamily_def (a b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ : ℝ) :
    expShiftFamily a b x t₀ σ =
      fun ε t ↦ x t + ε * a (t, x t) * Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ)) := rfl

/-- Pointwise evaluation of `expShiftFamily`. -/
@[simp, grind =]
theorem expShiftFamily_apply (a b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ ε t : ℝ) :
    expShiftFamily a b x t₀ σ ε t =
      x t + ε * a (t, x t) * Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ)) := rfl

/-- At parameter `ε = 0`, `expShiftFamily` recovers the unperturbed curve `x`. -/
@[simp]
theorem expShiftFamily_zero (a b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ : ℝ) :
    expShiftFamily a b x t₀ σ 0 = x := by
  ext t
  simp

/-- Infinitesimal parameter derivative `∂_ε (expShiftFamily a b x t₀ σ ε t)` at `ε = 0`. -/
theorem hasDerivAt_expShiftFamily_param (a b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    HasDerivAt (fun ε ↦ expShiftFamily a b x t₀ σ ε t)
      (a (t, x t) * Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ))) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (a (t, x t))).mul_const
    (Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ)))
  simpa [expShiftFamily_apply] using h.const_add (x t)

/-- Value of the parameter derivative `∂_ε (expShiftFamily a b x t₀ σ ε t)` at `ε = 0`. -/
theorem deriv_expShiftFamily_param (a b : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    deriv (fun ε ↦ expShiftFamily a b x t₀ σ ε t) 0 =
      a (t, x t) * Real.exp (σ * ∫ τ in t₀..t, b (τ, x τ)) :=
  (hasDerivAt_expShiftFamily_param a b x t₀ σ t).deriv

/-- `C²` regularity of the exponential-shift perturbed family `expShiftFamily a b x t₀ σ` on
`univ ×ˢ J` when `a` is `C²` and `b` is `C¹` on a planar domain `Ω` containing the graph of a `C²`
curve `x` on an open convex interval `J` with `t₀ ∈ J`. -/
theorem contDiffOn_expShiftFamily_of_contDiffOn_one {Ω : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 2 a Ω) (hb : ContDiffOn ℝ 1 b Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hx : ContDiffOn ℝ 2 x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (σ : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (expShiftFamily a b x t₀ σ)) (univ ×ˢ J) := by
  let g : ℝ → ℝ := fun τ ↦ b (τ, x τ)
  let G : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, g τ
  have hg : ContDiffOn ℝ 1 g J :=
    hb.comp (contDiffOn_id.prodMk (hx.of_le one_le_two)) fun s hs ↦ hmap s hs
  have hG_fderiv : ∀ t ∈ J, HasFDerivAt G (g t • ContinuousLinearMap.id ℝ ℝ) t := by
    intro t ht
    have hd : HasDerivAt G (g t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg.continuousOn.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
        (hg.continuousOn.stronglyMeasurableAtFilter hJ t ht)
        (hg.continuousOn.continuousAt (hJ.mem_nhds ht))
    convert hd.hasFDerivAt using 1
    ext
    simp
  have hG : ContDiffOn ℝ 2 G J := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1 : ℕ∞) by rfl, WithTop.coe_add, WithTop.coe_one,
      contDiffOn_succ_iff_fderiv_of_isOpen hJ]
    refine ⟨fun t ht ↦ (hG_fderiv t ht).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    exact (hg.smul contDiffOn_const).congr fun t ht ↦ (hG_fderiv t ht).fderiv
  have hx_prod : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ x p.2) (univ ×ˢ J) :=
    hx.comp contDiffOn_snd fun _ hp ↦ hp.2
  have ha_prod : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ a (p.2, x p.2)) (univ ×ˢ J) :=
    ha.comp (contDiffOn_snd.prodMk hx_prod) fun _ hp ↦ hmap _ hp.2
  have hG_prod : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ G p.2) (univ ×ˢ J) :=
    hG.comp contDiffOn_snd fun _ hp ↦ hp.2
  have hexp_prod : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (σ * G p.2)) (univ ×ˢ J) :=
    (contDiffOn_const.mul hG_prod).exp
  exact hx_prod.add ((contDiffOn_fst.mul ha_prod).mul hexp_prod)

/-- `C²` regularity of the exponential-shift perturbed family `expShiftFamily a b x t₀ σ` on
`univ ×ˢ J` when `a, b` are `C²` on a planar domain `Ω` containing the graph of a `C²` curve `x`
on an open convex interval `J` with `t₀ ∈ J`. -/
theorem contDiffOn_expShiftFamily {Ω : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 2 a Ω) (hb : ContDiffOn ℝ 2 b Ω)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hx : ContDiffOn ℝ 2 x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (σ : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (expShiftFamily a b x t₀ σ)) (univ ×ˢ J) :=
  contDiffOn_expShiftFamily_of_contDiffOn_one ha (hb.of_le one_le_two) hJ hJc hx hmap ht₀ σ

end NonlocalConstant

/-! ### 2. Jacobi-Type Equation and Nucci–Tamizhmani Lagrangian -/

section JacobiNucci

/-- Pointwise residual of the second-order Jacobi-type ODE
`x''(t) + (1 / 2) ∂_x φ(t, x(t)) x'(t)² + ∂_t φ(t, x(t)) x'(t) + B(t, x(t))`.
Note that `φ, B : ℝ × ℝ → ℝ` take `(t, x)` as `(p.1, p.2)`, so `partialFst` is `∂_t` and
`partialSnd` is `∂_x`. -/
noncomputable def jacobiResidual (φ B : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (1 / 2) * partialSnd φ (t, x t) * deriv x t ^ 2 +
    partialFst φ (t, x t) * deriv x t + B (t, x t)

/-- Definitional unfolding of `jacobiResidual`. -/
theorem jacobiResidual_def (φ B : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    jacobiResidual φ B x t =
      deriv (deriv x) t + (1 / 2) * partialSnd φ (t, x t) * deriv x t ^ 2 +
        partialFst φ (t, x t) * deriv x t + B (t, x t) := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a `C²` solution of the Jacobi-type ODE with parameters
`φ, B : ℝ × ℝ → ℝ` on `J : Set ℝ`. -/
def IsJacobiSolOn (φ B : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, jacobiResidual φ B x t = 0

/-- Characterizes `IsJacobiSolOn` in terms of `C²` regularity and pointwise vanishing of
`jacobiResidual`. -/
@[simp, grind =]
theorem isJacobiSolOn_iff (φ B : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsJacobiSolOn φ B x J ↔ ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, jacobiResidual φ B x t = 0 :=
  Iff.rfl

/-- Nucci–Tamizhmani Lagrangian
`L(t, x, v) = (1 / 2) exp(φ(t, x)) v² + δ₁(t, x) v + δ₂(t, x)` associated to the Jacobi-type
equation. -/
noncomputable def nucciLagrangian (φ δ₁ δ₂ : ℝ × ℝ → ℝ) (t : ℝ) (xv : ℝ × ℝ) : ℝ :=
  (1 / 2) * Real.exp (φ (t, xv.1)) * xv.2 ^ 2 + δ₁ (t, xv.1) * xv.2 + δ₂ (t, xv.1)

/-- Definitional unfolding of `nucciLagrangian`. -/
theorem nucciLagrangian_def (φ δ₁ δ₂ : ℝ × ℝ → ℝ) (t : ℝ) (xv : ℝ × ℝ) :
    nucciLagrangian φ δ₁ δ₂ t xv =
      (1 / 2) * Real.exp (φ (t, xv.1)) * xv.2 ^ 2 + δ₁ (t, xv.1) * xv.2 + δ₂ (t, xv.1) := rfl

/-- Pointwise evaluation of `nucciLagrangian`. -/
@[simp, grind =]
theorem nucciLagrangian_apply (φ δ₁ δ₂ : ℝ × ℝ → ℝ) (t x v : ℝ) :
    nucciLagrangian φ δ₁ δ₂ t (x, v) =
      (1 / 2) * Real.exp (φ (t, x)) * v ^ 2 + δ₁ (t, x) * v + δ₂ (t, x) := rfl

/-- Velocity partial derivative of `nucciLagrangian φ δ₁ δ₂` at `(t, x, v)`. -/
theorem lagrangianVelPart_nucciLagrangian (φ δ₁ δ₂ : ℝ × ℝ → ℝ) (t x v : ℝ) :
    lagrangianVelPart (nucciLagrangian φ δ₁ δ₂) t x v =
      Real.exp (φ (t, x)) * v + δ₁ (t, x) := by
  rw [lagrangianVelPart_apply]
  have hd : HasDerivAt (fun w ↦ nucciLagrangian φ δ₁ δ₂ t (x, w))
      (Real.exp (φ (t, x)) * v + δ₁ (t, x)) v := by
    simp only [nucciLagrangian_apply]
    have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2) * Real.exp (φ (t, x)) * w ^ 2)
        (Real.exp (φ (t, x)) * v) v := by
      convert ((hasDerivAt_pow 2 v).const_mul ((1 / 2) * Real.exp (φ (t, x)))) using 1
      ring
    have h2 : HasDerivAt (fun w : ℝ ↦ δ₁ (t, x) * w) (δ₁ (t, x)) v := by
      simpa using (hasDerivAt_id v).const_mul (δ₁ (t, x))
    exact ((h1.add h2).add_const (δ₂ (t, x)))
  exact hd.deriv

/-- Position partial derivative of `nucciLagrangian φ δ₁ δ₂` at `(t, x, v)` for `C¹` functions
`φ, δ₁, δ₂` on an open planar domain `Ω`. -/
theorem lagrangianPosPart_nucciLagrangian {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ δ₁ δ₂ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hδ₁ : ContDiffOn ℝ 1 δ₁ Ω)
    (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω) {t x v : ℝ} (hp : (t, x) ∈ Ω) :
    lagrangianPosPart (nucciLagrangian φ δ₁ δ₂) t x v =
      (1 / 2) * Real.exp (φ (t, x)) * partialSnd φ (t, x) * v ^ 2 +
        partialSnd δ₁ (t, x) * v + partialSnd δ₂ (t, x) := by
  rw [lagrangianPosPart_apply]
  have hφy : HasDerivAt (fun q ↦ φ (t, q)) (partialSnd φ (t, x)) x :=
    (hφ.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  have hδ₁y : HasDerivAt (fun q ↦ δ₁ (t, q)) (partialSnd δ₁ (t, x)) x :=
    (hδ₁.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  have hδ₂y : HasDerivAt (fun q ↦ δ₂ (t, q)) (partialSnd δ₂ (t, x)) x :=
    (hδ₂.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  have hd : HasDerivAt (fun q ↦ nucciLagrangian φ δ₁ δ₂ t (q, v))
      ((1 / 2) * Real.exp (φ (t, x)) * partialSnd φ (t, x) * v ^ 2 +
        partialSnd δ₁ (t, x) * v + partialSnd δ₂ (t, x)) x := by
    simp only [nucciLagrangian_apply]
    have h1 : HasDerivAt (fun q ↦ (1 / 2) * Real.exp (φ (t, q)) * v ^ 2)
        ((1 / 2) * Real.exp (φ (t, x)) * partialSnd φ (t, x) * v ^ 2) x := by
      convert ((hφy.exp.const_mul (1 / 2)).mul_const (v ^ 2)) using 1
      ring
    have h2 : HasDerivAt (fun q ↦ δ₁ (t, q) * v) (partialSnd δ₁ (t, x) * v) x :=
      hδ₁y.mul_const v
    exact (h1.add h2).add hδ₂y
  exact hd.deriv

/-- **Euler–Lagrange residual of the Nucci–Tamizhmani Lagrangian**: under the compatibility
relation `∂_t δ₁ - ∂_x δ₂ = exp(φ) B`, the Euler–Lagrange residual of `nucciLagrangian φ δ₁ δ₂`
equals `exp(φ(t, x(t))) * jacobiResidual φ B x t`. -/
theorem eulerLagrangeResidual_nucciLagrangian {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B δ₁ δ₂ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hδ₁ : ContDiffOn ℝ 1 δ₁ Ω)
    (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω)
    (hcompat : ∀ p ∈ Ω, partialFst δ₁ p - partialSnd δ₂ p = Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hx : ContDiffOn ℝ 2 x J)
    (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t : ℝ} (ht : t ∈ J) :
    eulerLagrangeResidual (nucciLagrangian φ δ₁ δ₂) x t =
      Real.exp (φ (t, x t)) * jacobiResidual φ B x t := by
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t :=
    (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hφt : HasDerivAt (fun s ↦ φ (s, x s))
      (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hφ (hmap t ht) hx1
  have hδ₁t : HasDerivAt (fun s ↦ δ₁ (s, x s))
      (partialFst δ₁ (t, x t) + partialSnd δ₁ (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hδ₁ (hmap t ht) hx1
  have hmom : HasDerivAt (fun s ↦ lagrangianVelPart (nucciLagrangian φ δ₁ δ₂) s (x s) (deriv x s))
      ((Real.exp (φ (t, x t)) * (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t)) *
          deriv x t +
        Real.exp (φ (t, x t)) * deriv (deriv x) t +
        (partialFst δ₁ (t, x t) + partialSnd δ₁ (t, x t) * deriv x t)) t := by
    have heq : (fun s ↦ lagrangianVelPart (nucciLagrangian φ δ₁ δ₂) s (x s) (deriv x s)) =
        fun s ↦ Real.exp (φ (s, x s)) * deriv x s + δ₁ (s, x s) := by
      ext s
      exact lagrangianVelPart_nucciLagrangian φ δ₁ δ₂ s (x s) (deriv x s)
    rw [heq]
    exact (hφt.exp.fun_mul hx2).fun_add hδ₁t
  have hc := hcompat (t, x t) (hmap t ht)
  rw [eulerLagrangeResidual_def, hmom.deriv,
    lagrangianPosPart_nucciLagrangian hΩ hφ hδ₁ hδ₂ (hmap t ht), jacobiResidual_def]
  linear_combination hc

/-- **Nucci–Tamizhmani variational equivalence**: on an open planar domain `Ω` where
`∂_t δ₁ - ∂_x δ₂ = exp(φ) B`, a `C²` curve `x` on an open interval `J` mapping into `Ω` solves
the Euler–Lagrange equation for `nucciLagrangian φ δ₁ δ₂` if and only if it solves the Jacobi-type
equation with parameters `φ` and `B`. -/
theorem isEulerLagrangeSolOn_nucciLagrangian_iff_isJacobiSolOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B δ₁ δ₂ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ Ω) (hδ₁ : ContDiffOn ℝ 1 δ₁ Ω)
    (hδ₂ : ContDiffOn ℝ 1 δ₂ Ω)
    (hcompat : ∀ p ∈ Ω, partialFst δ₁ p - partialSnd δ₂ p = Real.exp (φ p) * B p)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) :
    IsEulerLagrangeSolOn (nucciLagrangian φ δ₁ δ₂) x J ↔ IsJacobiSolOn φ B x J := by
  rw [isEulerLagrangeSolOn_iff, isJacobiSolOn_iff]
  refine ⟨fun ⟨hx, hEL⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩, fun ⟨hx, hJac⟩ ↦ ⟨hx, fun t ht ↦ ?_⟩⟩
  · have h := hEL t ht
    rw [eulerLagrangeResidual_nucciLagrangian hΩ hφ hδ₁ hδ₂ hcompat hJ hx hmap ht] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)
  · rw [eulerLagrangeResidual_nucciLagrangian hΩ hφ hδ₁ hδ₂ hcompat hJ hx hmap ht,
      hJac t ht, mul_zero]

/-! ### 3. Concrete Non-Vacuity Witnesses -/

/-- Concrete intended-domain witness for the Nucci–Tamizhmani compatibility relation: for
`φ(t, x) = t + x`, `B(t, x) = exp(-(t + x) / 2)`, `δ₁(t, x) = 2 exp((t + x) / 2)`, and
`δ₂(t, x) = 0`, we have `∂_t δ₁ - ∂_x δ₂ = exp(φ) B` everywhere on `ℝ × ℝ`. -/
theorem nucciLagrangian_compatibility_witness (p : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ 2 * Real.exp ((q.1 + q.2) / 2)) p -
        partialSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p =
      Real.exp (p.1 + p.2) * Real.exp (-(p.1 + p.2) / 2) := by
  rw [partialSnd_const, sub_zero, partialFst_def]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp ((t + p.2) / 2))
      (Real.exp ((p.1 + p.2) / 2)) p.1 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t + p.2) / 2) (1 / 2) p.1 := by
      simpa using ((hasDerivAt_id p.1).add_const p.2).div_const 2
    convert (hlin.exp.const_mul 2) using 1
    ring
  rw [hd.deriv, ← Real.exp_add]
  congr 1
  ring

/-- Concrete intended-domain witness for `IsJacobiSolOn` and `IsEulerLagrangeSolOn`: the curve
`x(t) = 2 t` solves the Jacobi-type equation with `φ(t, x) = x` and `B(t, x) = -2`, and hence
solves the Euler–Lagrange equation of the corresponding Nucci–Tamizhmani Lagrangian on `ℝ`. -/
theorem isJacobiSolOn_exp_witness :
    IsJacobiSolOn (fun p : ℝ × ℝ ↦ p.2) (fun _ : ℝ × ℝ ↦ (-2 : ℝ)) (fun t : ℝ ↦ 2 * t) univ ∧
      IsEulerLagrangeSolOn
        (nucciLagrangian (fun p : ℝ × ℝ ↦ p.2) (fun _ : ℝ × ℝ ↦ (0 : ℝ))
          (fun p : ℝ × ℝ ↦ 2 * Real.exp p.2))
        (fun t : ℝ ↦ 2 * t) univ := by
  have hx : ContDiffOn ℝ 2 (fun t : ℝ ↦ 2 * t) univ :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hd1 : deriv (fun t : ℝ ↦ 2 * t) = fun _ : ℝ ↦ (2 : ℝ) := by
    ext t
    simp
  have hjac : IsJacobiSolOn (fun p : ℝ × ℝ ↦ p.2) (fun _ : ℝ × ℝ ↦ (-2 : ℝ))
      (fun t : ℝ ↦ 2 * t) univ := by
    refine ⟨hx, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, hd1, partialSnd_snd, partialFst_snd, deriv_const]
    norm_num
  refine ⟨hjac, (isEulerLagrangeSolOn_nucciLagrangian_iff_isJacobiSolOn isOpen_univ
    (contDiff_snd (E := ℝ) (F := ℝ)).contDiffOn contDiffOn_const
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_snd (E := ℝ) (F := ℝ)))).contDiffOn
    (fun p _ ↦ ?_) isOpen_univ fun _ _ ↦ mem_univ _).mpr hjac⟩
  rw [partialFst_const, zero_sub, partialSnd_def]
  dsimp only [Function.comp_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp y) (2 * Real.exp p.2) p.2 := by
    simpa using (Real.hasDerivAt_exp p.2).const_mul 2
  rw [hd.deriv]
  ring

/-- Concrete joint-hypothesis witness for `gorniZampieriNonlocalConst_eq_const` on the genuine
Euler–Lagrange solution `x(t) = 2 t` of `nucciLagrangian` (`φ(t, x) = x`, `δ₁ = 0`,
`δ₂(t, x) = 2 exp(x)`) and the `C²` exponential-shift family
`x_ε(t) = 2 t + ε exp(-t)`. -/
theorem gorniZampieriNonlocalConst_witness :
    let L := nucciLagrangian (fun p : ℝ × ℝ ↦ p.2) (fun _ ↦ (0 : ℝ))
      (fun p : ℝ × ℝ ↦ 2 * Real.exp p.2)
    let x : ℝ → ℝ := fun t ↦ 2 * t
    let xFamily := expShiftFamily (fun p : ℝ × ℝ ↦ Real.exp (-p.2 / 2)) (fun _ ↦ (0 : ℝ)) x 0 1
    IsEulerLagrangeSolOn L x univ ∧
      ContDiffOn ℝ 2 (Function.uncurry xFamily) (univ ×ˢ univ) ∧
      (∀ s : ℝ, xFamily 0 s = x s) ∧
      gorniZampieriNonlocalConst L xFamily 0 0 = gorniZampieriNonlocalConst L xFamily 0 1 := by
  intro L x xFamily
  have hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ L p.1 (p.2.1, p.2.2)) univ := by
    have hp21 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hp22 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
      contDiff_snd.comp contDiff_snd
    exact (((contDiff_const.mul hp21.exp).mul (hp22.pow 2)).add
      (contDiff_const.mul hp22)).add (contDiff_const.mul hp21.exp) |>.contDiffOn
  have ha : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (-p.2 / 2)) univ :=
    ((contDiff_snd (E := ℝ) (F := ℝ)).neg.div_const 2).exp.contDiffOn
  have hx : ContDiffOn ℝ 2 x univ := (contDiff_const.mul contDiff_id).contDiffOn
  have hxFam : ContDiffOn ℝ 2 (Function.uncurry xFamily) (univ ×ˢ univ) :=
    contDiffOn_expShiftFamily ha contDiffOn_const isOpen_univ convex_univ hx
      (fun _ _ ↦ mem_univ _) (mem_univ 0) 1
  have hsol : IsEulerLagrangeSolOn L x univ := isJacobiSolOn_exp_witness.2
  have hx₀ : ∀ s ∈ (univ : Set ℝ), xFamily 0 s = x s := fun s _ ↦ by
    simp [xFamily]
  refine ⟨hsol, hxFam, fun s ↦ hx₀ s (mem_univ s),
    gorniZampieriNonlocalConst_eq_const isOpen_univ hL isOpen_univ isOpen_univ convex_univ
      (mem_univ 0) hxFam hx₀ hsol (fun _ _ ↦ mem_univ _) (mem_univ 0) (mem_univ 0)
      (mem_univ 1)⟩

/-- Concrete non-vacuity witness for `gorniZampieriNonlocalConst_eq_noetherCharge_sub` with a
non-zero gauge function `B_gauge(t, x) = -exp((x - t) / 2)`: on `J = univ`, the curve `x(t) = t`
solves the Euler–Lagrange equation of `nucciLagrangian` (`φ(t, x) = x`, `δ₁ = 0`,
`δ₂(t, x) = (1 / 2) exp(x)`), the exponential-shift family with `a(t, x) = exp(-x / 2)` and
`b(t, x) = -1 / 2` satisfies the gauge condition
`perturbedVariation L xFamily s = d/ds B_gauge(s, x(s))`, and
`gorniZampieriNonlocalConst L xFamily 0 1` equals `TauCeti.noetherCharge` plus
`B_gauge(0, x(0))`. -/
theorem gorniZampieriNonlocalConst_noetherCharge_witness :
    let L := nucciLagrangian (fun p : ℝ × ℝ ↦ p.2) (fun _ ↦ (0 : ℝ))
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.exp p.2)
    let x : ℝ → ℝ := fun t ↦ t
    let xFamily := expShiftFamily (fun q : ℝ × ℝ ↦ Real.exp (-q.2 / 2))
      (fun _ : ℝ × ℝ ↦ -(1 / 2 : ℝ)) x 0 1
    let B_gauge : ℝ × ℝ → ℝ := fun p ↦ -Real.exp ((p.2 - p.1) / 2)
    IsEulerLagrangeSolOn L x univ ∧
      ContDiffOn ℝ 1 (fun s ↦ B_gauge (s, x s)) univ ∧
      (∀ s : ℝ, xFamily 0 s = x s) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L t (x t, u)) (deriv x t)) ∧
      (∀ s : ℝ, perturbedVariation L xFamily s = deriv (fun τ ↦ B_gauge (τ, x τ)) s) ∧
      B_gauge (0, x 0) ≠ 0 ∧
      gorniZampieriNonlocalConst L xFamily 0 1 =
        TauCeti.noetherCharge L (fun p ↦ deriv (fun ε ↦ xFamily ε p.1) 0) B_gauge 1
            (x 1, deriv x 1) +
          B_gauge (0, x 0) := by
  intro L x xFamily B_gauge
  have hx : ContDiffOn ℝ 2 x univ := contDiff_id.contDiffOn
  have hd1 : deriv x = fun _ : ℝ ↦ (1 : ℝ) := by
    ext t
    simp [x]
  have hjac : IsJacobiSolOn (fun p : ℝ × ℝ ↦ p.2) (fun _ : ℝ × ℝ ↦ -(1 / 2 : ℝ)) x univ := by
    refine ⟨hx, fun t _ ↦ ?_⟩
    rw [jacobiResidual_def, hd1, partialSnd_snd, partialFst_snd, deriv_const]
    simp
  have hcompat : ∀ p ∈ (univ : Set (ℝ × ℝ)),
      partialFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p -
          partialSnd (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * Real.exp q.2) p =
        Real.exp p.2 * (-(1 / 2 : ℝ)) := by
    intro p _
    rw [partialFst_const, zero_sub, partialSnd_def]
    dsimp only [Function.comp_apply]
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp y)
      ((1 / 2 : ℝ) * Real.exp p.2) p.2 := by
      simpa using (Real.hasDerivAt_exp p.2).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]
    ring
  have hsol : IsEulerLagrangeSolOn L x univ :=
    (isEulerLagrangeSolOn_nucciLagrangian_iff_isJacobiSolOn isOpen_univ
      (contDiff_snd (E := ℝ) (F := ℝ)).contDiffOn contDiffOn_const
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_snd (E := ℝ) (F := ℝ)))).contDiffOn
      hcompat isOpen_univ fun _ _ ↦ mem_univ _).mpr hjac
  have hBx_eq : (fun s ↦ B_gauge (s, x s)) = fun _ : ℝ ↦ (-1 : ℝ) := by
    ext s
    simp [B_gauge, x]
  have hB : ContDiffOn ℝ 1 (fun s ↦ B_gauge (s, x s)) univ := by
    rw [hBx_eq]
    exact contDiffOn_const
  have hx₀ : ∀ s ∈ (univ : Set ℝ), xFamily 0 s = x s := fun s _ ↦ by
    simp [xFamily]
  have hL_diff : ∀ t : ℝ, DifferentiableAt ℝ (fun u ↦ L t (x t, u)) (deriv x t) := by
    intro t
    dsimp [L, nucciLagrangian]
    fun_prop
  have hxFam_eq : ∀ ε τ : ℝ, xFamily ε τ = τ + ε * Real.exp (-τ) := by
    intro ε τ
    simp only [xFamily, expShiftFamily_apply, x, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, one_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  have hdxFam : ∀ ε s : ℝ, deriv (xFamily ε) s = 1 - ε * Real.exp (-s) := by
    intro ε s
    have hd : HasDerivAt (fun τ : ℝ ↦ τ + ε * Real.exp (-τ)) (1 - ε * Real.exp (-s)) s := by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      exact ((hasDerivAt_id s).add (hexp.const_mul ε)).congr_deriv (by ring)
    have heq : xFamily ε = fun τ ↦ τ + ε * Real.exp (-τ) := funext (hxFam_eq ε)
    rw [heq]
    exact hd.deriv
  have hgauge : ∀ s : ℝ, perturbedVariation L xFamily s = deriv (fun τ ↦ B_gauge (τ, x τ)) s := by
    intro s
    rw [hBx_eq, deriv_const, perturbedVariation_def]
    have hL_fam : (fun ε ↦ L s (xFamily ε s, deriv (xFamily ε) s)) =
        fun ε ↦ (1 / 2 : ℝ) * Real.exp (s + ε * Real.exp (-s)) *
          ((1 - ε * Real.exp (-s)) ^ 2 + 1) := by
      ext ε
      rw [hxFam_eq, hdxFam]
      simp only [L, nucciLagrangian_apply]
      ring
    rw [hL_fam]
    have hq : HasDerivAt (fun ε : ℝ ↦ s + ε * Real.exp (-s)) (Real.exp (-s)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (-s))).const_add s
    have h1 : HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * Real.exp (s + ε * Real.exp (-s)))
        ((1 / 2 : ℝ) * Real.exp s * Real.exp (-s)) 0 := by
      refine (hq.exp.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp [mul_assoc]
    have hv : HasDerivAt (fun ε : ℝ ↦ 1 - ε * Real.exp (-s)) (-Real.exp (-s)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.exp (-s))).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun ε : ℝ ↦ (1 - ε * Real.exp (-s)) ^ 2 + 1)
        (2 * (1 - (0 : ℝ) * Real.exp (-s)) ^ 1 * (-Real.exp (-s))) 0 := by
      convert ((hv.pow 2).add_const (1 : ℝ)) using 1
    have hprod := h1.fun_mul h2
    rw [hprod.deriv]
    simp
    ring
  refine ⟨hsol, hB, fun s ↦ hx₀ s (mem_univ s), hL_diff, hgauge, by simp [B_gauge, x],
    gorniZampieriNonlocalConst_eq_noetherCharge_sub isOpen_univ convex_univ hB hx₀
      (fun t _ ↦ hL_diff t) (fun s _ ↦ hgauge s) (mem_univ 0) (mem_univ 1)⟩

end JacobiNucci

end Papers.arxiv_2305_00701
