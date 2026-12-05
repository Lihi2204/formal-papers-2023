module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu,
   "Galerkin-Koornwinder approximations of delay differential equations for physicists",
   arXiv:2304.02228, https://arxiv.org/abs/2304.02228. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun and Honghu Liu,
"Galerkin-Koornwinder approximations of delay differential equations for physicists",
arXiv:2304.02228, https://arxiv.org/abs/2304.02228.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2304_02228/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Koornwinder.HilbertBasis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Space-Time Transport Representation and Galerkin-Koornwinder Ansatz for Scalar DDEs

This module formalizes Section I (lines 222–340) of Mickaël D. Chekroun and Honghu Liu,
*"Galerkin-Koornwinder approximations of delay differential equations for physicists"*
(`arXiv:2304.02228`), covering:

1. **Scalar nonlinear delay differential equations**: the right-hand side operator
   `Papers.arxiv_2304_02228.ddeRhs`
   and classical forward solution predicate `Papers.arxiv_2304_02228.IsScalarDdeSolution` for
   $$\frac{\mathrm{d}x(t)}{\mathrm{d}t}
     = a x(t) + b x(t - \tau) + c \int_{t - \tau}^{t} x(s)\,\mathrm{d}s
       + F\!\left(x(t),\, x(t - \tau),\, \int_{t - \tau}^{t} x(s)\,\mathrm{d}s\right).$$
2. **Koornwinder and rescaled Koornwinder basis properties**: paper-level identities connecting
   `Polynomial.koornwinderReal`, `Polynomial.koornwinderAugmented`,
   `Polynomial.KoornwinderProductSpace`, `Polynomial.koornwinderProductHilbertBasis`,
   `Polynomial.rescaledKoornwinder`, `Polynomial.rescaledKoornwinderAugmented`,
   `Polynomial.RescaledKoornwinderSpace`, and `Polynomial.rescaledKoornwinderHilbertBasis` to the
   Legendre differential formula, point-mass orthogonality, closed-form product-space norm, and
   rescaled $[-\tau, 0]$ normalization and isometric norm invariance.
3. **Space-time transport reformulation**: the history-segment map
   $u(t, \theta) = x(t + \theta)$ (`Papers.arxiv_2304_02228.ddeHistorySegment`), the linear
   transport PDE
   $\partial_t u = \partial_\theta u$ on $[0, \infty) \times [-\tau, 0)$
   (`Papers.arxiv_2304_02228.IsDdeTransportSolution`), the nonlocal nonlinear boundary condition
   at $\theta = 0$
   (`Papers.arxiv_2304_02228.IsDdeBoundarySolution`), the forward theorem showing that any
   differentiable scalar DDE
   solution induces a solution of the transport-boundary problem, the converse characteristic
   reconstruction theorem recovering $u(t, \theta) = x(t + \theta)$ and the scalar DDE from joint
   differentiability and the transport-boundary equations via
   `Papers.arxiv_2304_02228.ddeCharacteristicTrace`, and a
   concrete non-degenerate exponential witness with active linear, delayed, integral, and
   nonlinear terms.
4. **Galerkin-Koornwinder finite-dimensional ansatz**: the degree-indexed approximations
   $u_N(t, \theta) = \sum_{j=0}^{N-1} y_j(t) K_j^\tau(\theta)$
   (`Papers.arxiv_2304_02228.gkHistoryApprox`) and
   $x_N(t) = \sum_{j=0}^{N-1} y_j(t)$ (`Papers.arxiv_2304_02228.gkStateApprox`), boundary
   evaluations at $\theta = 0$
   and $\theta = -\tau$, exact history integrals over $[-\tau, 0]$, spatial $\theta$-derivative
   expansion in lower-degree rescaled Koornwinder polynomials, and representation in
   `Polynomial.RescaledKoornwinderSpace`.

## Main declarations

- Scalar DDE formulation: `Papers.arxiv_2304_02228.ddeRhs`,
  `Papers.arxiv_2304_02228.ddeRhs_zero_F`, `Papers.arxiv_2304_02228.IsScalarDdeSolution`,
  `Papers.arxiv_2304_02228.IsScalarDdeSolution.continuousOn`,
  `Papers.arxiv_2304_02228.IsScalarDdeSolution.hasDerivWithinAt`,
  `Papers.arxiv_2304_02228.IsScalarDdeSolution.derivWithin`,
  `Papers.arxiv_2304_02228.IsScalarDdeSolution.hasDerivAt`,
  `Papers.arxiv_2304_02228.IsScalarDdeSolution.deriv_eq`.
- Koornwinder and rescaled Koornwinder identities:
  `Papers.arxiv_2304_02228.koornwinder_legendre_formula`,
  `Papers.arxiv_2304_02228.koornwinder_pointMass_orthogonality`,
  `Papers.arxiv_2304_02228.koornwinderProductSpace_inner_eq`,
  `Papers.arxiv_2304_02228.koornwinderAugmented_norm_eq`,
  `Papers.arxiv_2304_02228.koornwinderProductHilbertBasis_eq_norm_inv_smul`,
  `Papers.arxiv_2304_02228.rescaledKoornwinder_orthogonality`,
  `Papers.arxiv_2304_02228.rescaledKoornwinder_eval_zero`,
  `Papers.arxiv_2304_02228.rescaledKoornwinderAugmented_norm_eq`,
  `Papers.arxiv_2304_02228.rescaledKoornwinderHilbertBasis_eq_norm_inv_smul`.
- Space-time transport representation and equivalence:
  `Papers.arxiv_2304_02228.ddeHistorySegment`,
  `Papers.arxiv_2304_02228.ddeHistorySegment_zero_right`,
  `Papers.arxiv_2304_02228.ddeHistorySegment_neg_delay`,
  `Papers.arxiv_2304_02228.integral_ddeHistorySegment`,
  `Papers.arxiv_2304_02228.integral_ddeHistorySegment_zero_right`,
  `Papers.arxiv_2304_02228.IsDdeTransportSolution`,
  `Papers.arxiv_2304_02228.IsDdeTransportSolution.derivWithin_eq`,
  `Papers.arxiv_2304_02228.IsDdeBoundarySolution`,
  `Papers.arxiv_2304_02228.IsDdeBoundarySolution.derivWithin_eq`,
  `Papers.arxiv_2304_02228.isDdeTransportSolution_ddeHistorySegment`,
  `Papers.arxiv_2304_02228.isDdeBoundarySolution_ddeHistorySegment`,
  `Papers.arxiv_2304_02228.ddeCharacteristicTrace`,
  `Papers.arxiv_2304_02228.eq_ddeHistorySegment_ddeCharacteristicTrace`,
  `Papers.arxiv_2304_02228.continuousOn_ddeCharacteristicTrace`,
  `Papers.arxiv_2304_02228.isScalarDdeSolution_ddeCharacteristicTrace`,
  `Papers.arxiv_2304_02228.isScalarDdeSolution_exp_witness`.
- Galerkin-Koornwinder ansatz: `Papers.arxiv_2304_02228.gkHistoryApprox`,
  `Papers.arxiv_2304_02228.gkStateApprox`,
  `Papers.arxiv_2304_02228.gkHistoryApprox_zero_right`,
  `Papers.arxiv_2304_02228.gkHistoryApprox_neg_delay`,
  `Papers.arxiv_2304_02228.integral_gkHistoryApprox`,
  `Papers.arxiv_2304_02228.integral_gkHistoryApprox_succ`,
  `Papers.arxiv_2304_02228.hasDerivAt_gkHistoryApprox_theta`,
  `Papers.arxiv_2304_02228.deriv_gkHistoryApprox_theta`,
  `Papers.arxiv_2304_02228.gkAugmentedApprox_snd`,
  `Papers.arxiv_2304_02228.coeFn_gkAugmentedApprox_fst`.

## Source correspondence

- `GK_Tutorial_v2.tex` (`arXiv:2304.02228`, Section I):
  - Scalar nonlinear DDE (`\label{Eq_DDE}`, lines 224–230): `Papers.arxiv_2304_02228.ddeRhs`,
    `Papers.arxiv_2304_02228.IsScalarDdeSolution`.
  - Subsection I.A, Koornwinder and rescaled Koornwinder basis (`\label{eq:Pn}`, lines 238–297):
    `Papers.arxiv_2304_02228.koornwinder_legendre_formula`,
    `Papers.arxiv_2304_02228.koornwinder_pointMass_orthogonality`,
    `Papers.arxiv_2304_02228.koornwinderProductSpace_inner_eq`,
    `Papers.arxiv_2304_02228.koornwinderAugmented_norm_eq`,
    `Papers.arxiv_2304_02228.koornwinderProductHilbertBasis_eq_norm_inv_smul`,
    `Papers.arxiv_2304_02228.rescaledKoornwinder_orthogonality`,
    `Papers.arxiv_2304_02228.rescaledKoornwinder_eval_zero`,
    `Papers.arxiv_2304_02228.rescaledKoornwinderAugmented_norm_eq`,
    `Papers.arxiv_2304_02228.rescaledKoornwinderHilbertBasis_eq_norm_inv_smul`.
  - Subsection I.B, Space-time transport representation (`\label{lin_PDE}`,
    lines 300–314): `Papers.arxiv_2304_02228.ddeHistorySegment`,
    `Papers.arxiv_2304_02228.IsDdeTransportSolution`,
    `Papers.arxiv_2304_02228.IsDdeBoundarySolution`,
    `Papers.arxiv_2304_02228.isDdeTransportSolution_ddeHistorySegment`,
    `Papers.arxiv_2304_02228.isDdeBoundarySolution_ddeHistorySegment`,
    `Papers.arxiv_2304_02228.ddeCharacteristicTrace`,
    `Papers.arxiv_2304_02228.eq_ddeHistorySegment_ddeCharacteristicTrace`,
    `Papers.arxiv_2304_02228.isScalarDdeSolution_ddeCharacteristicTrace`.
  - Subsection I.B, Galerkin-Koornwinder ansatz (`\label{Eq_App1}`,
    lines 325–335): `Papers.arxiv_2304_02228.gkHistoryApprox`,
    `Papers.arxiv_2304_02228.gkStateApprox`,
    `Papers.arxiv_2304_02228.gkHistoryApprox_zero_right`,
    `Papers.arxiv_2304_02228.gkHistoryApprox_neg_delay`,
    `Papers.arxiv_2304_02228.integral_gkHistoryApprox`,
    `Papers.arxiv_2304_02228.integral_gkHistoryApprox_succ`,
    `Papers.arxiv_2304_02228.deriv_gkHistoryApprox_theta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_02228

open MeasureTheory PaperLib
open scoped InnerProductSpace

/-! ### 1. Scalar Nonlinear Delay Differential Equation -/

section ScalarDde

/-- Right-hand side functional
$a u_0 + b u_{\mathrm{delay}} + c u_{\mathrm{int}} + F(u_0, u_{\mathrm{delay}}, u_{\mathrm{int}})$
of a scalar nonlinear delay differential equation with linear coefficients `a, b, c` and
nonlinearity `F`. -/
def ddeRhs (a b c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u₀ uDelay uInt : ℝ) : ℝ :=
  a * u₀ + b * uDelay + c * uInt + F u₀ uDelay uInt

/-- Definitional equation for `Papers.arxiv_2304_02228.ddeRhs`. -/
theorem ddeRhs_def (a b c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u₀ uDelay uInt : ℝ) :
    ddeRhs a b c F u₀ uDelay uInt = a * u₀ + b * uDelay + c * uInt + F u₀ uDelay uInt :=
  rfl

/-- When the nonlinear term `F` vanishes identically, `ddeRhs` reduces to the linear combination
`a * u₀ + b * uDelay + c * uInt`. -/
@[simp, grind =]
theorem ddeRhs_zero_F (a b c u₀ uDelay uInt : ℝ) :
    ddeRhs a b c 0 u₀ uDelay uInt = a * u₀ + b * uDelay + c * uInt := by
  simp [ddeRhs_def]

/-- Predicate asserting that `x : ℝ → ℝ` is a classical forward solution on `[0, ∞)` (with
continuous history on `[-τ, ∞)`) of the scalar delay differential equation
`x'(t) = a x(t) + b x(t - τ) + c ∫_{t - τ}^t x(s) ds + F(x(t), x(t - τ), ∫_{t - τ}^t x(s) ds)`. -/
def IsScalarDdeSolution (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (-τ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x
        (ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s))
        (Set.Ici (0 : ℝ)) t

/-- Definitional equation for `Papers.arxiv_2304_02228.IsScalarDdeSolution`. -/
theorem isScalarDdeSolution_def (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    IsScalarDdeSolution a b c τ F x =
      (ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s))
            (Set.Ici (0 : ℝ)) t) :=
  rfl

@[simp, grind =]
theorem isScalarDdeSolution_iff {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ} :
    IsScalarDdeSolution a b c τ F x ↔
      ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x
            (ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s))
            (Set.Ici (0 : ℝ)) t :=
  Iff.rfl

/-- Any scalar DDE solution `x` is continuous on `[-τ, ∞)`. -/
theorem IsScalarDdeSolution.continuousOn {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsScalarDdeSolution a b c τ F x) :
    ContinuousOn x (Set.Ici (-τ)) :=
  hx.1

/-- Right-sided `HasDerivWithinAt` characterization of a scalar DDE solution for `t ∈ [0, ∞)`. -/
theorem IsScalarDdeSolution.hasDerivWithinAt {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsScalarDdeSolution a b c τ F x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt x
      (ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s))
      (Set.Ici (0 : ℝ)) t :=
  hx.2 t ht

/-- Right-sided `derivWithin` equation satisfied by any scalar DDE solution for `t ∈ [0, ∞)`. -/
theorem IsScalarDdeSolution.derivWithin {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsScalarDdeSolution a b c τ F x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    _root_.derivWithin x (Set.Ici (0 : ℝ)) t =
      ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s) :=
  (hx.hasDerivWithinAt ht).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)

/-- Two-sided `HasDerivAt` characterization of a scalar DDE solution at strictly positive times
`0 < t`. -/
theorem IsScalarDdeSolution.hasDerivAt {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsScalarDdeSolution a b c τ F x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Pointwise `deriv` equation satisfied by a scalar DDE solution at strictly positive times
`0 < t`. -/
theorem IsScalarDdeSolution.deriv_eq {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hx : IsScalarDdeSolution a b c τ F x) {t : ℝ} (ht : 0 < t) :
    deriv x t = ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s) :=
  (hx.hasDerivAt ht).deriv

end ScalarDde

/-! ### 2. Koornwinder and Rescaled Koornwinder Basis Identities -/

section KoornwinderIdentities

/-- Differential definition of the $n$-th Koornwinder polynomial in terms of the classical
Legendre polynomial $L_n$:
$K_n(s) = -(1 + s) L_n'(s) + (n^2 + n + 1) L_n(s)$. -/
theorem koornwinder_legendre_formula (n : ℕ) (s : ℝ) :
    (Polynomial.koornwinderReal n).eval s =
      -(1 + s) * deriv (fun r : ℝ ↦ Polynomial.aeval r (Polynomial.legendre n)) s +
        ((n : ℝ) ^ 2 + n + 1) * Polynomial.aeval s (Polynomial.legendre n) :=
  Polynomial.eval_koornwinderReal n s

/-- Point-mass orthogonality of Koornwinder polynomials on `[-1, 1]` for distinct degrees
`n ≠ p`:
`(1 / 2) ∫_{-1}^1 Kₙ(s) Kₚ(s) ds + Kₙ(1) Kₚ(1) = 0`. -/
theorem koornwinder_pointMass_orthogonality {n p : ℕ} (hnp : n ≠ p) :
    (1 / 2 : ℝ) *
        (∫ s in (-1 : ℝ)..1,
          (Polynomial.koornwinderReal n).eval s * (Polynomial.koornwinderReal p).eval s) +
      (Polynomial.koornwinderReal n).eval 1 * (Polynomial.koornwinderReal p).eval 1 = 0 := by
  rw [Polynomial.half_integral_eval_koornwinderReal_mul_add_eval_one,
    ite_eq_right hnp]

/-- Inner product formula on the augmented product space
$\mathcal{E} = L^2([-1, 1); \mathbb{R}) \times \mathbb{R}$ (`Polynomial.KoornwinderProductSpace`):
$\langle (f, a), (g, b) \rangle_{\mathcal{E}} = \frac{1}{2}\int_{[-1, 1)} f(s)g(s)\,\mathrm{d}s
+ ab$. -/
theorem koornwinderProductSpace_inner_eq (u v : Polynomial.KoornwinderProductSpace) :
    ⟪u, v⟫_ℝ =
      (1 / 2 : ℝ) *
          (∫ s in Set.Ico (-1 : ℝ) 1, (u.ofLp.1 : ℝ → ℝ) s * (v.ofLp.1 : ℝ → ℝ) s) +
        u.ofLp.2 * v.ofLp.2 :=
  Polynomial.inner_koornwinderProductSpace_eq u v

/-- Closed-form norm of the augmented Koornwinder vector $\mathcal{K}_n = (K_n, K_n(1))$ in
$\mathcal{E}$:
$\|\mathcal{K}_n\|_{\mathcal{E}} = \sqrt{\frac{(n^2 + 1)((n + 1)^2 + 1)}{2n + 1}}$. -/
theorem koornwinderAugmented_norm_eq (n : ℕ) :
    ‖Polynomial.koornwinderAugmented n‖ =
      Real.sqrt (((n : ℝ) ^ 2 + 1) * (((n : ℝ) + 1) ^ 2 + 1) / (2 * (n : ℝ) + 1)) := by
  rw [Polynomial.norm_koornwinderAugmented, Polynomial.koornwinderNormSq_def]

/-- The $n$-th vector of the complete orthonormal Hilbert basis
`Polynomial.koornwinderProductHilbertBasis` of $\mathcal{E}$ equals
$\|\mathcal{K}_n\|_{\mathcal{E}}^{-1} \mathcal{K}_n$. -/
theorem koornwinderProductHilbertBasis_eq_norm_inv_smul (n : ℕ) :
    Polynomial.koornwinderProductHilbertBasis n =
      ‖Polynomial.koornwinderAugmented n‖⁻¹ • Polynomial.koornwinderAugmented n := by
  rw [Polynomial.koornwinderProductHilbertBasis_apply, Polynomial.norm_koornwinderAugmented]

/-- Point-mass orthogonality of the rescaled Koornwinder polynomials $K_n^\tau$ on `[-\tau, 0]`
for `0 < τ` and distinct degrees `n ≠ p`:
`(1 / τ) ∫_{-τ}^0 Kₙ^τ(θ) Kₚ^τ(θ) dθ + Kₙ^τ(0) Kₚ^τ(0) = 0`. -/
theorem rescaledKoornwinder_orthogonality {τ : ℝ} (hτ : 0 < τ) {n p : ℕ} (hnp : n ≠ p) :
    (1 / τ) *
        (∫ θ in (-τ)..0,
          Polynomial.rescaledKoornwinder τ n θ * Polynomial.rescaledKoornwinder τ p θ) +
      Polynomial.rescaledKoornwinder τ n 0 * Polynomial.rescaledKoornwinder τ p 0 = 0 := by
  rw [Polynomial.inv_mul_integral_rescaledKoornwinder_mul hτ, ite_eq_right hnp,
    Polynomial.rescaledKoornwinder_zero_right, Polynomial.rescaledKoornwinder_zero_right]
  ring

/-- Right-endpoint normalization $K_n^\tau(0) = 1$ of the rescaled Koornwinder polynomials. -/
theorem rescaledKoornwinder_eval_zero (τ : ℝ) (n : ℕ) :
    Polynomial.rescaledKoornwinder τ n 0 = 1 :=
  Polynomial.rescaledKoornwinder_zero_right τ n

/-- Delay-invariant norm equality $\|\mathcal{K}_n^\tau\|_{\mathcal{H}_\tau} =
\|\mathcal{K}_n\|_{\mathcal{E}}$ for `0 < τ`. -/
theorem rescaledKoornwinderAugmented_norm_eq {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ‖Polynomial.rescaledKoornwinderAugmented hτ n‖ = ‖Polynomial.koornwinderAugmented n‖ :=
  Polynomial.norm_rescaledKoornwinderAugmented_eq hτ n

/-- The $n$-th vector of the complete orthonormal Hilbert basis
`Polynomial.rescaledKoornwinderHilbertBasis hτ` of
$\mathcal{H}_\tau = L^2([-\tau, 0); \mathbb{R}) \times \mathbb{R}$
(`Polynomial.RescaledKoornwinderSpace τ`) equals
$\|\mathcal{K}_n\|_{\mathcal{E}}^{-1} \mathcal{K}_n^\tau$. -/
theorem rescaledKoornwinderHilbertBasis_eq_norm_inv_smul {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Polynomial.rescaledKoornwinderHilbertBasis hτ n =
      ‖Polynomial.koornwinderAugmented n‖⁻¹ • Polynomial.rescaledKoornwinderAugmented hτ n := by
  rw [Polynomial.rescaledKoornwinderHilbertBasis_apply, Polynomial.norm_koornwinderAugmented]

end KoornwinderIdentities

/-! ### 3. Space-Time Transport Representation and Characteristic Reconstruction -/

section SpaceTime

/-- Space-time history-segment map $u(t, \theta) = x(t + \theta)$ associated with a scalar
trajectory `x : ℝ → ℝ`. -/
def ddeHistorySegment (x : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  x (t + θ)

/-- Definitional equation for `Papers.arxiv_2304_02228.ddeHistorySegment`. -/
theorem ddeHistorySegment_def (x : ℝ → ℝ) (t θ : ℝ) :
    ddeHistorySegment x t θ = x (t + θ) :=
  rfl

/-- Evaluating `ddeHistorySegment x t` at the current-time boundary `θ = 0` recovers `x t`. -/
@[simp, grind =]
theorem ddeHistorySegment_zero_right (x : ℝ → ℝ) (t : ℝ) :
    ddeHistorySegment x t 0 = x t := by
  simp [ddeHistorySegment_def]

/-- Evaluating `ddeHistorySegment x t` at the delayed boundary `θ = -τ` recovers `x (t - τ)`. -/
theorem ddeHistorySegment_neg_delay (x : ℝ → ℝ) (t τ : ℝ) :
    ddeHistorySegment x t (-τ) = x (t - τ) := by
  rw [ddeHistorySegment_def, sub_eq_add_neg]

/-- Integrating the history segment `θ ↦ ddeHistorySegment x t θ` over `[-τ, 0]` equals the time
integral `∫ s in (t - τ)..t, x s`. -/
theorem integral_ddeHistorySegment (τ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    ∫ θ in (-τ)..0, ddeHistorySegment x t θ = ∫ s in (t - τ)..t, x s := by
  simp_rw [ddeHistorySegment_def]
  rw [intervalIntegral.integral_comp_add_left x t, add_zero, ← sub_eq_add_neg]

/-- Integrating the right-boundary trace `s ↦ ddeHistorySegment x s 0` over `[t - τ, t]` equals
`∫ s in (t - τ)..t, x s`. -/
theorem integral_ddeHistorySegment_zero_right (τ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    ∫ s in (t - τ)..t, ddeHistorySegment x s 0 = ∫ s in (t - τ)..t, x s := by
  simp only [ddeHistorySegment_zero_right]

/-- Predicate asserting that `u : ℝ → ℝ → ℝ` satisfies the linear transport equation
$\partial_t u = \partial_\theta u$ for $t \in [0, \infty)$ and $\theta \in [-\tau, 0)$, with
common one-sided partial derivative `v` within `[0, ∞)` in `t` and within `[-τ, 0]` in `θ`. -/
def IsDdeTransportSolution (τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), ∀ θ ∈ Set.Ico (-τ) 0,
    ∃ v : ℝ,
      HasDerivWithinAt (fun s ↦ u s θ) v (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt (u t) v (Set.Icc (-τ) 0) θ

/-- Definitional equation for `Papers.arxiv_2304_02228.IsDdeTransportSolution`. -/
theorem isDdeTransportSolution_def (τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsDdeTransportSolution τ u =
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ θ ∈ Set.Ico (-τ) 0,
        ∃ v : ℝ,
          HasDerivWithinAt (fun s ↦ u s θ) v (Set.Ici (0 : ℝ)) t ∧
          HasDerivWithinAt (u t) v (Set.Icc (-τ) 0) θ) :=
  rfl

@[simp, grind =]
theorem isDdeTransportSolution_iff {τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsDdeTransportSolution τ u ↔
      ∀ t ∈ Set.Ici (0 : ℝ), ∀ θ ∈ Set.Ico (-τ) 0,
        ∃ v : ℝ,
          HasDerivWithinAt (fun s ↦ u s θ) v (Set.Ici (0 : ℝ)) t ∧
          HasDerivWithinAt (u t) v (Set.Icc (-τ) 0) θ :=
  Iff.rfl

/-- Equality of `derivWithin` partial derivatives $\partial_t u(t, \theta) =
\partial_\theta u(t, \theta)$ for any solution of `IsDdeTransportSolution τ u` at
`t ∈ [0, ∞)` and `θ ∈ [-τ, 0)`. -/
theorem IsDdeTransportSolution.derivWithin_eq {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsDdeTransportSolution τ u) {t θ : ℝ}
    (ht : t ∈ Set.Ici (0 : ℝ)) (hθ : θ ∈ Set.Ico (-τ) 0) :
    derivWithin (fun s ↦ u s θ) (Set.Ici (0 : ℝ)) t =
      derivWithin (u t) (Set.Icc (-τ) 0) θ := by
  obtain ⟨v, hvt, hvθ⟩ := hu t ht θ hθ
  have hneg : -τ < 0 := lt_of_le_of_lt hθ.1 hθ.2
  rw [hvt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht),
    hvθ.derivWithin (uniqueDiffOn_Icc hneg θ (Set.Ico_subset_Icc_self hθ))]

/-- Predicate asserting that `u : ℝ → ℝ → ℝ` has continuous right-endpoint trace
$s \mapsto u(s, 0)$ on $[-\tau, \infty)$ and satisfies the nonlocal nonlinear boundary condition
$\partial_\theta u(t, 0) = a u(t, 0) + b u(t, -\tau) + c \int_{t - \tau}^t u(s, 0)\,\mathrm{d}s
+ F(u(t, 0), u(t, -\tau), \int_{t - \tau}^t u(s, 0)\,\mathrm{d}s)$ for all $t \ge 0$. -/
def IsDdeBoundarySolution (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun s ↦ u s 0) (Set.Ici (-τ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (u t)
        (ddeRhs a b c F (u t 0) (u t (-τ)) (∫ s in (t - τ)..t, u s 0))
        (Set.Icc (-τ) 0) 0

/-- Definitional equation for `Papers.arxiv_2304_02228.IsDdeBoundarySolution`. -/
theorem isDdeBoundarySolution_def (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsDdeBoundarySolution a b c τ F u =
      (ContinuousOn (fun s ↦ u s 0) (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (u t)
            (ddeRhs a b c F (u t 0) (u t (-τ)) (∫ s in (t - τ)..t, u s 0))
            (Set.Icc (-τ) 0) 0) :=
  rfl

@[simp, grind =]
theorem isDdeBoundarySolution_iff {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsDdeBoundarySolution a b c τ F u ↔
      ContinuousOn (fun s ↦ u s 0) (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (u t)
            (ddeRhs a b c F (u t 0) (u t (-τ)) (∫ s in (t - τ)..t, u s 0))
            (Set.Icc (-τ) 0) 0 :=
  Iff.rfl

/-- Explicit `derivWithin` boundary equation at `θ = 0` for any solution of
`IsDdeBoundarySolution a b c τ F u` when `0 < τ`. -/
theorem IsDdeBoundarySolution.derivWithin_eq {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hτ : 0 < τ) (hu : IsDdeBoundarySolution a b c τ F u) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    derivWithin (u t) (Set.Icc (-τ) 0) 0 =
      ddeRhs a b c F (u t 0) (u t (-τ)) (∫ s in (t - τ)..t, u s 0) :=
  (hu.2 t ht).derivWithin
    (uniqueDiffOn_Icc (neg_lt_zero.mpr hτ) 0 (Set.right_mem_Icc.mpr (neg_nonpos.mpr hτ.le)))

/-- **Forward Space-Time Transport Theorem**: if `x` is differentiable on `[-τ, ∞)`, then its
history segment `u(t, θ) = x(t + θ)` satisfies the linear transport PDE
`∂_t u = ∂_θ u` on `[0, ∞) × [-τ, 0)`. -/
theorem isDdeTransportSolution_ddeHistorySegment {τ : ℝ} {x : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ x (Set.Ici (-τ))) :
    IsDdeTransportSolution τ (ddeHistorySegment x) := by
  intro t ht θ hθ
  have ht0 : 0 ≤ t := ht
  have hθ_ge : -τ ≤ θ := hθ.1
  have hmem : t + θ ∈ Set.Ici (-τ) := by
    simp only [Set.mem_Ici]
    linarith
  refine ⟨derivWithin x (Set.Ici (-τ)) (t + θ), ?_, ?_⟩
  · have h_outer : HasDerivWithinAt x (derivWithin x (Set.Ici (-τ)) (t + θ))
        (Set.Ici (-τ)) ((fun s : ℝ ↦ s + θ) t) :=
      (hdiff (t + θ) hmem).hasDerivWithinAt
    have h_inner : HasDerivWithinAt (fun s : ℝ ↦ s + θ) 1 (Set.Ici (0 : ℝ)) t := by
      simpa using (hasDerivWithinAt_id t (Set.Ici (0 : ℝ))).add_const θ
    have h_maps : Set.MapsTo (fun s : ℝ ↦ s + θ) (Set.Ici (0 : ℝ)) (Set.Ici (-τ)) := by
      intro s hs
      simp only [Set.mem_Ici] at hs ⊢
      linarith
    have hcomp := HasDerivWithinAt.comp t h_outer h_inner h_maps
    rw [mul_one] at hcomp
    exact hcomp
  · have h_outer : HasDerivWithinAt x (derivWithin x (Set.Ici (-τ)) (t + θ))
        (Set.Ici (-τ)) ((fun ϑ : ℝ ↦ t + ϑ) θ) :=
      (hdiff (t + θ) hmem).hasDerivWithinAt
    have h_inner : HasDerivWithinAt (fun ϑ : ℝ ↦ t + ϑ) 1 (Set.Icc (-τ) 0) θ := by
      simpa using (hasDerivWithinAt_id θ (Set.Icc (-τ) 0)).const_add t
    have h_maps : Set.MapsTo (fun ϑ : ℝ ↦ t + ϑ) (Set.Icc (-τ) 0) (Set.Ici (-τ)) := by
      intro ϑ hϑ
      simp only [Set.mem_Icc, Set.mem_Ici] at hϑ ⊢
      linarith [hϑ.1]
    have hcomp := HasDerivWithinAt.comp θ h_outer h_inner h_maps
    rw [mul_one] at hcomp
    exact hcomp

/-- **Forward Space-Time Boundary Theorem**: if `0 < τ`, `x` solves the scalar DDE
`IsScalarDdeSolution a b c τ F x`, and `x` is differentiable on `[-τ, ∞)`, then its history
segment `ddeHistorySegment x` satisfies the nonlocal boundary condition
`IsDdeBoundarySolution a b c τ F (ddeHistorySegment x)`. -/
theorem isDdeBoundarySolution_ddeHistorySegment {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hτ : 0 < τ) (hx : IsScalarDdeSolution a b c τ F x)
    (hdiff : DifferentiableOn ℝ x (Set.Ici (-τ))) :
    IsDdeBoundarySolution a b c τ F (ddeHistorySegment x) := by
  refine ⟨by simpa [ddeHistorySegment_zero_right] using hx.continuousOn, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ici (-τ) := Set.Ici_subset_Ici.mpr (by linarith)
  have hmem : t ∈ Set.Ici (-τ) := hsub ht
  have hd_full : HasDerivWithinAt x (derivWithin x (Set.Ici (-τ)) t) (Set.Ici (-τ)) t :=
    (hdiff t hmem).hasDerivWithinAt
  have hd_eq : derivWithin x (Set.Ici (-τ)) t =
      ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s) :=
    (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv (Set.Ici (0 : ℝ))
      (hd_full.mono hsub) (hx.hasDerivWithinAt ht)
  rw [hd_eq] at hd_full
  have h_outer : HasDerivWithinAt x
      (ddeRhs a b c F (x t) (x (t - τ)) (∫ s in (t - τ)..t, x s))
      (Set.Ici (-τ)) ((fun ϑ : ℝ ↦ t + ϑ) 0) := by
    simpa only [add_zero] using hd_full
  have h_inner : HasDerivWithinAt (fun ϑ : ℝ ↦ t + ϑ) 1 (Set.Icc (-τ) 0) 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (-τ) 0)).const_add t
  have h_maps : Set.MapsTo (fun ϑ : ℝ ↦ t + ϑ) (Set.Icc (-τ) 0) (Set.Ici (-τ)) := by
    intro ϑ hϑ
    simp only [Set.mem_Icc, Set.mem_Ici] at hϑ ⊢
    linarith [hϑ.1]
  have hcomp := HasDerivWithinAt.comp (0 : ℝ) h_outer h_inner h_maps
  rw [mul_one] at hcomp
  have hfn : x ∘ (fun ϑ : ℝ ↦ t + ϑ) = ddeHistorySegment x t := by
    ext ϑ; rfl
  rw [hfn] at hcomp
  simpa only [ddeHistorySegment_def, add_zero, sub_eq_add_neg] using hcomp

/-- Characteristic trace reconstructing a scalar trajectory `x : ℝ → ℝ` from a space-time field
`u : ℝ → ℝ → ℝ` via the boundary trace `u t 0` for `t ≥ 0` and the initial history `u 0 t` for
`t < 0`. -/
noncomputable def ddeCharacteristicTrace (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then u t 0 else u 0 t

/-- Definitional equation for `Papers.arxiv_2304_02228.ddeCharacteristicTrace`. -/
theorem ddeCharacteristicTrace_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    ddeCharacteristicTrace u t = if 0 ≤ t then u t 0 else u 0 t :=
  rfl

/-- On `[0, ∞)`, `ddeCharacteristicTrace u t` coincides with the boundary trace `u t 0`. -/
theorem ddeCharacteristicTrace_of_nonneg (u : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ddeCharacteristicTrace u t = u t 0 := by
  simp [ddeCharacteristicTrace_def, ht]

/-- On `(-∞, 0]`, `ddeCharacteristicTrace u t` coincides with the initial profile `u 0 t`. -/
theorem ddeCharacteristicTrace_of_nonpos (u : ℝ → ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    ddeCharacteristicTrace u t = u 0 t := by
  rw [ddeCharacteristicTrace_def]
  split_ifs with h
  · have h0 : t = 0 := le_antisymm ht h
    subst h0
    rfl
  · rfl

private theorem const_along_characteristic {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0))
    (htrans : IsDdeTransportSolution τ u) {c₀ : ℝ}
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc (max 0 c₀) (c₀ + τ))
    (hs₂ : s₂ ∈ Set.Icc (max 0 c₀) (c₀ + τ)) :
    u s₁ (c₀ - s₁) = u s₂ (c₀ - s₂) := by
  set g : ℝ → ℝ := fun r ↦ u r (c₀ - r)
  have hmaps : Set.MapsTo (fun r : ℝ ↦ (r, c₀ - r))
      (Set.Icc (max 0 c₀) (c₀ + τ)) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) := by
    intro r hr
    simp only [Set.mem_Icc, max_le_iff] at hr
    refine ⟨hr.1.1, ⟨by linarith, by linarith⟩⟩
  have hg_cont : ContinuousOn g (Set.Icc (max 0 c₀) (c₀ + τ)) := by
    have hpath : Continuous (fun r : ℝ ↦ (r, c₀ - r)) := by fun_prop
    exact hdiff.continuousOn.comp hpath.continuousOn hmaps
  have hg_deriv : ∀ r ∈ Set.Ioo (max 0 c₀) (c₀ + τ), HasDerivAt g 0 r := by
    intro r hr
    simp only [Set.mem_Ioo, max_lt_iff] at hr
    have hr_pos : 0 < r := hr.1.1
    have hθ_lt : c₀ - r < 0 := by linarith [hr.1.2]
    have hθ_gt : -τ < c₀ - r := by linarith [hr.2]
    have hnhds : Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0 ∈ nhds (r, c₀ - r) :=
      prod_mem_nhds (Ici_mem_nhds hr_pos) (Icc_mem_nhds hθ_gt hθ_lt)
    have hfderiv : DifferentiableAt ℝ (Function.uncurry u) (r, c₀ - r) :=
      (hdiff (r, c₀ - r) ⟨hr_pos.le, ⟨hθ_gt.le, hθ_lt.le⟩⟩).differentiableAt hnhds
    set L := fderiv ℝ (Function.uncurry u) (r, c₀ - r)
    have hL : HasFDerivAt (Function.uncurry u) L (r, c₀ - r) := hfderiv.hasFDerivAt
    have hd_t : HasDerivAt (fun s ↦ u s (c₀ - r)) (L (1, 0)) r := by
      have hp : HasDerivAt (fun s : ℝ ↦ (s, c₀ - r)) (1, 0) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r (c₀ - r))
      exact hL.comp_hasDerivAt r hp
    have hd_θ : HasDerivAt (u r) (L (0, 1)) (c₀ - r) := by
      have hp : HasDerivAt (fun ϑ : ℝ ↦ (r, ϑ)) (0, 1) (c₀ - r) :=
        (hasDerivAt_const (c₀ - r) r).prodMk (hasDerivAt_id (c₀ - r))
      exact hL.comp_hasDerivAt (c₀ - r) hp
    obtain ⟨v, hvt, hvθ⟩ := htrans r hr_pos.le (c₀ - r) ⟨hθ_gt.le, hθ_lt⟩
    have hneg : -τ < 0 := by linarith
    have hL1 : L (1, 0) = v :=
      (uniqueDiffOn_Ici (0 : ℝ) r hr_pos.le).eq_deriv (Set.Ici (0 : ℝ))
        hd_t.hasDerivWithinAt hvt
    have hL2 : L (0, 1) = v :=
      (uniqueDiffOn_Icc hneg (c₀ - r) ⟨hθ_gt.le, hθ_lt.le⟩).eq_deriv (Set.Icc (-τ) 0)
        hd_θ.hasDerivWithinAt hvθ
    have hpath : HasDerivAt (fun s : ℝ ↦ (s, c₀ - s)) (1, -1) r := by
      have hsub : HasDerivAt (fun s : ℝ ↦ c₀ - s) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub c₀
      exact (hasDerivAt_id r).prodMk hsub
    have hcomp : HasDerivAt g (L (1, -1)) r := by
      have hfn : Function.uncurry u ∘ (fun s : ℝ ↦ (s, c₀ - s)) = g := rfl
      rw [← hfn]
      exact hL.comp_hasDerivAt r hpath
    have hzero : L (1, -1) = 0 := by
      have hsplit : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by ext <;> norm_num
      rw [hsplit, map_sub, hL1, hL2, sub_self]
    rwa [hzero] at hcomp
  have haux : ∀ a b : ℝ, a ∈ Set.Icc (max 0 c₀) (c₀ + τ) →
      b ∈ Set.Icc (max 0 c₀) (c₀ + τ) → a < b → g a = g b := by
    intro a b ha hb hab
    have hsub_cc : Set.Icc a b ⊆ Set.Icc (max 0 c₀) (c₀ + τ) :=
      Set.Icc_subset_Icc ha.1 hb.2
    have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (max 0 c₀) (c₀ + τ) :=
      Set.Ioo_subset_Ioo ha.1 hb.2
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun r ↦ (0 : ℝ)) hab
      (hg_cont.mono hsub_cc) (fun r hr ↦ hg_deriv r (hsub_oo hr))
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hsub0 : g b - g a = 0 := (div_eq_zero_iff.mp hξ.symm).resolve_right hne
    exact (sub_eq_zero.mp hsub0).symm
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact haux s₁ s₂ hs₁ hs₂ hlt
  · rfl
  · exact (haux s₂ s₁ hs₂ hs₁ hgt).symm

/-- **Characteristic Reconstruction Theorem**: if `0 < τ`, `u` is jointly differentiable on
`[0, ∞) × [-τ, 0]`, and `u` satisfies `IsDdeTransportSolution τ u`, then on all of
`[0, ∞) × [-τ, 0]`, `u(t, θ)` coincides with the history segment
`ddeHistorySegment (ddeCharacteristicTrace u) t θ`. -/
theorem eq_ddeHistorySegment_ddeCharacteristicTrace {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hτ : 0 < τ)
    (hdiff : DifferentiableOn ℝ (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0))
    (htrans : IsDdeTransportSolution τ u)
    {t θ : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) (hθ : θ ∈ Set.Icc (-τ) 0) :
    u t θ = ddeHistorySegment (ddeCharacteristicTrace u) t θ := by
  set c₀ := t + θ
  have ht0 : 0 ≤ t := ht
  have hθ1 : -τ ≤ θ := hθ.1
  have hθ2 : θ ≤ 0 := hθ.2
  have hs_t : t ∈ Set.Icc (max 0 c₀) (c₀ + τ) := by
    simp only [Set.mem_Icc, max_le_iff, c₀]
    exact ⟨⟨ht0, by linarith⟩, by linarith⟩
  have hs_0 : max 0 c₀ ∈ Set.Icc (max 0 c₀) (c₀ + τ) := by
    simp only [Set.mem_Icc, le_refl, max_le_iff, true_and, c₀]
    exact ⟨by linarith, by linarith⟩
  have hconst := const_along_characteristic hdiff htrans hs_t hs_0
  have hθ_eq : c₀ - t = θ := by ring
  rw [hθ_eq] at hconst
  rw [hconst, ddeHistorySegment_def]
  by_cases hc : 0 ≤ c₀
  · rw [max_eq_right hc, sub_self, ddeCharacteristicTrace_of_nonneg u hc]
  · push Not at hc
    rw [max_eq_left hc.le, sub_zero, ddeCharacteristicTrace_of_nonpos u hc.le]

/-- Joint differentiability of `u` on `[0, ∞) × [-τ, 0]` (`0 < τ`) implies continuity of
`ddeCharacteristicTrace u` on `[-τ, ∞)`. -/
theorem continuousOn_ddeCharacteristicTrace {τ : ℝ} {u : ℝ → ℝ → ℝ}
    (hτ : 0 < τ)
    (hdiff : DifferentiableOn ℝ (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0)) :
    ContinuousOn (ddeCharacteristicTrace u) (Set.Ici (-τ)) := by
  have hu_cont := hdiff.continuousOn
  have h_pos : ContinuousOn (fun t : ℝ ↦ u t 0) (Set.Ici (0 : ℝ)) := by
    have hmaps : Set.MapsTo (fun t : ℝ ↦ (t, (0 : ℝ)))
        (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) :=
      fun t ht ↦ ⟨ht, ⟨by linarith, le_refl 0⟩⟩
    exact hu_cont.comp (Continuous.continuousOn (by fun_prop)) hmaps
  have h_neg : ContinuousOn (fun t : ℝ ↦ u 0 t) (Set.Icc (-τ) 0) := by
    have hmaps : Set.MapsTo (fun t : ℝ ↦ ((0 : ℝ), t))
        (Set.Icc (-τ) 0) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) :=
      fun t ht ↦ ⟨le_refl 0, ht⟩
    exact hu_cont.comp (Continuous.continuousOn (by fun_prop)) hmaps
  intro s hs
  simp only [Set.mem_Ici] at hs
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hnhds : Set.Icc (-τ) 0 ∈ nhdsWithin s (Set.Ici (-τ)) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio 0, isOpen_Iio, hlt, fun r ⟨hr1, hr2⟩ ↦ ⟨hr2, le_of_lt hr1⟩⟩
    have hcongr : ddeCharacteristicTrace u =ᶠ[nhdsWithin s (Set.Ici (-τ))] fun r ↦ u 0 r := by
      filter_upwards [hnhds] with r hr
      exact ddeCharacteristicTrace_of_nonpos u hr.2
    exact ((h_neg s ⟨hs, hlt.le⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hcongr
      (ddeCharacteristicTrace_of_nonpos u hlt.le)
  · rw [ContinuousWithinAt]
    have h1 : Filter.Tendsto (ddeCharacteristicTrace u) (nhdsWithin 0 (Set.Icc (-τ) 0))
        (nhds (ddeCharacteristicTrace u 0)) := by
      have hcongr : ddeCharacteristicTrace u =ᶠ[nhdsWithin 0 (Set.Icc (-τ) 0)] fun r ↦ u 0 r := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact ddeCharacteristicTrace_of_nonpos u hr.2
      rw [ddeCharacteristicTrace_of_nonpos u le_rfl]
      exact (h_neg 0 ⟨by linarith, le_rfl⟩).tendsto.congr' hcongr.symm
    have h2 : Filter.Tendsto (ddeCharacteristicTrace u) (nhdsWithin 0 (Set.Ici (0 : ℝ)))
        (nhds (ddeCharacteristicTrace u 0)) := by
      have hcongr : ddeCharacteristicTrace u =ᶠ[nhdsWithin 0 (Set.Ici (0 : ℝ))] fun r ↦ u r 0 := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact ddeCharacteristicTrace_of_nonneg u hr
      rw [ddeCharacteristicTrace_of_nonneg u le_rfl]
      exact (h_pos 0 (Set.mem_Ici.mpr le_rfl)).tendsto.congr' hcongr.symm
    have hunion : Set.Ici (-τ) = Set.Icc (-τ) 0 ∪ Set.Ici (0 : ℝ) := by
      ext r
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      constructor
      · intro hr
        rcases le_total r 0 with hr0 | hr0
        · exact Or.inl ⟨hr, hr0⟩
        · exact Or.inr hr0
      · rintro (⟨hr, _⟩ | hr) <;> linarith
    rw [hunion, nhdsWithin_union]
    exact Filter.Tendsto.sup h1 h2
  · have hnhds : Set.Ici (0 : ℝ) ∈ nhdsWithin s (Set.Ici (-τ)) :=
      nhdsWithin_le_nhds (Ici_mem_nhds hgt)
    have hcongr : ddeCharacteristicTrace u =ᶠ[nhdsWithin s (Set.Ici (-τ))] fun r ↦ u r 0 := by
      filter_upwards [hnhds] with r hr
      exact ddeCharacteristicTrace_of_nonneg u hr
    exact ((h_pos s hgt.le).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hcongr
      (ddeCharacteristicTrace_of_nonneg u hgt.le)

/-- **Converse Space-Time to Scalar DDE Theorem**: if `0 < τ`, `u` is jointly differentiable on
`[0, ∞) × [-τ, 0]`, satisfies the transport equation `IsDdeTransportSolution τ u` and the
boundary condition `IsDdeBoundarySolution a b c τ F u`, and its pre-initial boundary trace agrees
with its initial history (`∀ θ ∈ [-τ, 0), u θ 0 = u 0 θ`), then `ddeCharacteristicTrace u` is a
classical solution of the scalar DDE `IsScalarDdeSolution a b c τ F (ddeCharacteristicTrace u)`. -/
theorem isScalarDdeSolution_ddeCharacteristicTrace {a b c τ : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hτ : 0 < τ)
    (hdiff : DifferentiableOn ℝ (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0))
    (htrans : IsDdeTransportSolution τ u)
    (hbc : IsDdeBoundarySolution a b c τ F u)
    (hinit : ∀ θ ∈ Set.Ico (-τ) 0, u θ 0 = u 0 θ) :
    IsScalarDdeSolution a b c τ F (ddeCharacteristicTrace u) := by
  refine ⟨continuousOn_ddeCharacteristicTrace hτ hdiff, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hx_eq_u0 : ∀ s ∈ Set.Ici (-τ), ddeCharacteristicTrace u s = u s 0 := by
    intro s hs
    by_cases hs0 : 0 ≤ s
    · exact ddeCharacteristicTrace_of_nonneg u hs0
    · push Not at hs0
      rw [ddeCharacteristicTrace_of_nonpos u hs0.le, (hinit s ⟨hs, hs0⟩).symm]
  have hfderiv : DifferentiableWithinAt ℝ (Function.uncurry u)
      (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) (t, 0) :=
    hdiff (t, 0) ⟨ht, ⟨by linarith, le_refl 0⟩⟩
  set L := fderivWithin ℝ (Function.uncurry u) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) (t, 0)
  have hL : HasFDerivWithinAt (Function.uncurry u) L
      (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) (t, 0) := hfderiv.hasFDerivWithinAt
  have hdiag_const : ∀ h ∈ Set.Icc (0 : ℝ) τ, u (t + h) (-h) = u t 0 := by
    intro h hh
    have h1 := eq_ddeHistorySegment_ddeCharacteristicTrace hτ hdiff htrans
      (show t + h ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith [hh.1])
      (show -h ∈ Set.Icc (-τ) 0 by exact ⟨by linarith [hh.2], by linarith [hh.1]⟩)
    rw [h1, ddeHistorySegment_def, add_neg_cancel_right, ddeCharacteristicTrace_of_nonneg u ht0]
  have hdiag_deriv1 : HasDerivWithinAt (fun h : ℝ ↦ u (t + h) (-h)) (L (1, -1))
      (Set.Icc (0 : ℝ) τ) 0 := by
    have hp : HasDerivWithinAt (fun h : ℝ ↦ (t + h, -h)) (1, -1) (Set.Icc (0 : ℝ) τ) 0 := by
      have hp1 : HasDerivWithinAt (fun h : ℝ ↦ t + h) 1 (Set.Icc (0 : ℝ) τ) 0 := by
        simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) τ)).const_add t
      have hp2 : HasDerivWithinAt (fun h : ℝ ↦ -h) (-1) (Set.Icc (0 : ℝ) τ) 0 := by
        have hneg : HasDerivWithinAt (fun h : ℝ ↦ (-1 : ℝ) * h) (-1) (Set.Icc (0 : ℝ) τ) 0 := by
          simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) τ)).const_mul (-1 : ℝ)
        simpa only [neg_one_mul] using hneg
      exact hp1.prodMk hp2
    have hmaps : Set.MapsTo (fun h : ℝ ↦ (t + h, -h))
        (Set.Icc (0 : ℝ) τ) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) := by
      intro h hh
      exact ⟨by simp only [Set.mem_Ici]; linarith [hh.1],
        ⟨by linarith [hh.2], by linarith [hh.1]⟩⟩
    have h0_eq : (t + (0 : ℝ), -(0 : ℝ)) = (t, 0) := by ext <;> simp
    rw [← h0_eq] at hL
    exact hL.comp_hasDerivWithinAt 0 hp hmaps
  have hdiag_deriv0 : HasDerivWithinAt (fun h : ℝ ↦ u (t + h) (-h)) 0 (Set.Icc (0 : ℝ) τ) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) τ) (u t 0)).congr hdiag_const
      (by simp)
  have hL_diff : L (1, -1) = 0 :=
    (uniqueDiffOn_Icc hτ 0 (Set.left_mem_Icc.mpr hτ.le)).eq_deriv (Set.Icc (0 : ℝ) τ)
      hdiag_deriv1 hdiag_deriv0
  have hL_eq : L (1, 0) = L (0, 1) := by
    have hsplit : ((1 : ℝ), (0 : ℝ)) - (0, 1) = (1, -1) := by ext <;> norm_num
    exact sub_eq_zero.mp (by rw [← map_sub, hsplit, hL_diff])
  have hd_θ : HasDerivWithinAt (u t) (L (0, 1)) (Set.Icc (-τ) 0) 0 := by
    have hp : HasDerivWithinAt (fun ϑ : ℝ ↦ (t, ϑ)) (0, 1) (Set.Icc (-τ) 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-τ) 0) t).prodMk
        (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (-τ) 0))
    have hmaps : Set.MapsTo (fun ϑ : ℝ ↦ (t, ϑ))
        (Set.Icc (-τ) 0) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) :=
      fun ϑ hϑ ↦ ⟨ht, hϑ⟩
    exact hL.comp_hasDerivWithinAt 0 hp hmaps
  have hL01 : L (0, 1) = ddeRhs a b c F (u t 0) (u t (-τ)) (∫ s in (t - τ)..t, u s 0) :=
    (uniqueDiffOn_Icc (neg_lt_zero.mpr hτ) 0
      (Set.right_mem_Icc.mpr (neg_nonpos.mpr hτ.le))).eq_deriv (Set.Icc (-τ) 0)
      hd_θ (hbc.2 t ht)
  have hd_t : HasDerivWithinAt (fun s : ℝ ↦ u s 0) (L (1, 0)) (Set.Ici (0 : ℝ)) t := by
    have hp : HasDerivWithinAt (fun s : ℝ ↦ (s, (0 : ℝ))) (1, 0) (Set.Ici (0 : ℝ)) t :=
      (hasDerivWithinAt_id t (Set.Ici (0 : ℝ))).prodMk
        (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) 0)
    have hmaps : Set.MapsTo (fun s : ℝ ↦ (s, (0 : ℝ)))
        (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Icc (-τ) 0) :=
      fun s hs ↦ ⟨hs, ⟨by linarith, le_refl 0⟩⟩
    exact hL.comp_hasDerivWithinAt t hp hmaps
  have hd_x : HasDerivWithinAt (ddeCharacteristicTrace u) (L (1, 0)) (Set.Ici (0 : ℝ)) t :=
    hd_t.congr (fun s hs ↦ ddeCharacteristicTrace_of_nonneg u hs)
      (ddeCharacteristicTrace_of_nonneg u ht0)
  have hxt : u t 0 = ddeCharacteristicTrace u t := (ddeCharacteristicTrace_of_nonneg u ht0).symm
  have hxdelay : u t (-τ) = ddeCharacteristicTrace u (t - τ) := by
    have h := eq_ddeHistorySegment_ddeCharacteristicTrace hτ hdiff htrans ht
      (show -τ ∈ Set.Icc (-τ) 0 by exact ⟨le_rfl, by linarith⟩)
    rwa [ddeHistorySegment_neg_delay] at h
  have hint_eq : (∫ s in (t - τ)..t, u s 0) = ∫ s in (t - τ)..t, ddeCharacteristicTrace u s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith : t - τ ≤ t)] at hs
    exact (hx_eq_u0 s (by simp only [Set.mem_Ici]; linarith [hs.1])).symm
  rw [hL_eq, hL01, hxt, hxdelay, hint_eq] at hd_x
  exact hd_x

/-- Concrete non-degenerate classical witness: `x(t) = exp t` satisfies `IsScalarDdeSolution`
with delay `τ = 1 > 0`, nonzero linear coefficients `a = 1`, `b = 1 - exp 1`, `c = 1`, and
genuine quadratic nonlinearity `F(u₀, u₁, _) = u₀² - exp 1 * u₀ * u₁`, and its history segment
simultaneously satisfies `IsDdeTransportSolution` and `IsDdeBoundarySolution`. -/
theorem isScalarDdeSolution_exp_witness :
    let F : ℝ → ℝ → ℝ → ℝ := fun u₀ u₁ _ ↦ u₀ ^ 2 - Real.exp 1 * u₀ * u₁
    IsScalarDdeSolution 1 (1 - Real.exp 1) 1 1 F Real.exp ∧
      IsDdeTransportSolution 1 (ddeHistorySegment Real.exp) ∧
      IsDdeBoundarySolution 1 (1 - Real.exp 1) 1 1 F (ddeHistorySegment Real.exp) := by
  intro F
  have hsol : IsScalarDdeSolution 1 (1 - Real.exp 1) 1 1 F Real.exp := by
    refine ⟨Real.continuous_exp.continuousOn, fun t _ ↦ ?_⟩
    have hint : ∫ s in (t - 1)..t, Real.exp s = Real.exp t - Real.exp (t - 1) :=
      integral_exp
    have hexp_shift : Real.exp 1 * Real.exp (t - 1) = Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hrhs : ddeRhs 1 (1 - Real.exp 1) 1 F
        (Real.exp t) (Real.exp (t - 1)) (∫ s in (t - 1)..t, Real.exp s) = Real.exp t := by
      rw [ddeRhs_def, hint]
      dsimp [F]
      linear_combination (-(1 + Real.exp t)) * hexp_shift
    rw [hrhs]
    exact (Real.hasDerivAt_exp t).hasDerivWithinAt
  have hdiff : DifferentiableOn ℝ Real.exp (Set.Ici (-1 : ℝ)) :=
    Real.differentiable_exp.differentiableOn
  exact ⟨hsol, isDdeTransportSolution_ddeHistorySegment hdiff,
    isDdeBoundarySolution_ddeHistorySegment one_pos hsol hdiff⟩

end SpaceTime

/-! ### 4. Galerkin-Koornwinder Finite-Dimensional Ansatz -/

section GkAnsatz

/-- Finite-dimensional Galerkin-Koornwinder history approximation
$u_N(t, \theta) = \sum_{j=0}^{N-1} y_j(t) K_j^\tau(\theta)$ indexed by polynomial degree
`j : Fin N`. -/
noncomputable def gkHistoryApprox (τ : ℝ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t θ : ℝ) : ℝ :=
  ∑ j : Fin N, y t j * Polynomial.rescaledKoornwinder τ (j : ℕ) θ

/-- Definitional equation for `Papers.arxiv_2304_02228.gkHistoryApprox`. -/
theorem gkHistoryApprox_def (τ : ℝ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t θ : ℝ) :
    gkHistoryApprox τ y t θ =
      ∑ j : Fin N, y t j * Polynomial.rescaledKoornwinder τ (j : ℕ) θ :=
  rfl

/-- Finite-dimensional Galerkin-Koornwinder current-state approximation
$x_N(t) = \sum_{j=0}^{N-1} y_j(t)$. -/
def gkStateApprox {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin N, y t j

/-- Definitional equation for `Papers.arxiv_2304_02228.gkStateApprox`. -/
theorem gkStateApprox_def {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    gkStateApprox y t = ∑ j : Fin N, y t j :=
  rfl

/-- Right-endpoint consistency of the Galerkin-Koornwinder ansatz at `θ = 0`:
$u_N(t, 0) = x_N(t) = \sum_{j=0}^{N-1} y_j(t)$, using $K_j^\tau(0) = 1$. -/
@[simp, grind =]
theorem gkHistoryApprox_zero_right (τ : ℝ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    gkHistoryApprox τ y t 0 = gkStateApprox y t := by
  simp [gkHistoryApprox_def, gkStateApprox_def]

/-- Delayed left-endpoint evaluation of the Galerkin-Koornwinder ansatz at `θ = -τ` (`τ ≠ 0`):
$u_N(t, -\tau) = \sum_{j=0}^{N-1} y_j(t) K_j(-1)$. -/
theorem gkHistoryApprox_neg_delay {τ : ℝ} (hτ : τ ≠ 0) {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    gkHistoryApprox τ y t (-τ) =
      ∑ j : Fin N, y t j * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) := by
  rw [gkHistoryApprox_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.rescaledKoornwinder_neg_self hτ]

/-- Exact history integral of `gkHistoryApprox τ y t` over `[-τ, 0]` for `0 < τ`:
$\int_{-\tau}^0 u_N(t, \theta)\,\mathrm{d}\theta = \sum_{n=0}^{N-1} \tau(2\delta_{n,0} - 1)
y_n(t)$. -/
theorem integral_gkHistoryApprox {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    ∫ θ in (-τ)..0, gkHistoryApprox τ y t θ =
      ∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y t n := by
  simp_rw [gkHistoryApprox_def]
  have hint : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable
        (fun θ : ℝ ↦ y t n * Polynomial.rescaledKoornwinder τ (n : ℕ) θ)
        volume (-τ) 0 := by
    intro n _
    have hcont : Continuous (Polynomial.rescaledKoornwinder τ (n : ℕ)) := by
      have hfun : Polynomial.rescaledKoornwinder τ (n : ℕ) =
          fun θ : ℝ ↦ (Polynomial.koornwinderReal (n : ℕ)).eval (1 + 2 * θ / τ) :=
        funext (Polynomial.rescaledKoornwinder_def τ (n : ℕ))
      rw [hfun]
      exact (Polynomial.continuous (Polynomial.koornwinderReal (n : ℕ))).comp (by fun_prop)
    exact (hcont.const_mul (y t n)).intervalIntegrable (-τ) 0
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, Polynomial.integral_rescaledKoornwinder hτ (n : ℕ),
    mul_comm]

/-- Split form of the history integral of `gkHistoryApprox τ y t` for nonempty dimension `M + 1`:
$\int_{-\tau}^0 u_{M+1}(t, \theta)\,\mathrm{d}\theta
  = \tau y_0(t) - \tau \sum_{n=1}^{M} y_n(t)$. -/
theorem integral_gkHistoryApprox_succ {τ : ℝ} (hτ : 0 < τ) {M : ℕ}
    (y : ℝ → Fin (M + 1) → ℝ) (t : ℝ) :
    ∫ θ in (-τ)..0, gkHistoryApprox τ y t θ =
      τ * y t 0 - τ * ∑ n ∈ Finset.univ.erase (0 : Fin (M + 1)), y t n := by
  rw [integral_gkHistoryApprox hτ y t, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte]
  have hrest :
      ∑ n : Fin M, (if ((n.succ : Fin (M + 1)) : ℕ) = 0 then τ else -τ) * y t n.succ =
        -(τ * ∑ n ∈ Finset.univ.erase (0 : Fin (M + 1)), y t n) := by
    have hsum_erase :
        ∑ n ∈ Finset.univ.erase (0 : Fin (M + 1)), y t n = ∑ n : Fin M, y t n.succ := by
      apply add_left_cancel (a := y t 0)
      rw [Finset.add_sum_erase Finset.univ (fun j : Fin (M + 1) ↦ y t j) (Finset.mem_univ 0),
        Fin.sum_univ_succ]
    rw [hsum_erase, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Fin.val_succ, neg_mul]
  rw [hrest, sub_eq_add_neg]

/-- Pointwise `HasDerivAt` formula for the spatial $\theta$-derivative of `gkHistoryApprox τ y t`
for `0 < τ` in terms of `Polynomial.koornwinderDerivCoeff`. -/
theorem hasDerivAt_gkHistoryApprox_theta {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : ℝ → Fin N → ℝ) (t θ : ℝ) :
    HasDerivAt (gkHistoryApprox τ y t)
      ((2 / τ) * ∑ n : Fin N, y t n *
        ∑ k : Fin (n : ℕ),
          Polynomial.koornwinderDerivCoeff (n : ℕ) k *
            Polynomial.rescaledKoornwinder τ (k : ℕ) θ) θ := by
  have hsum : HasDerivAt
      (fun ϑ : ℝ ↦ ∑ n : Fin N, y t n * Polynomial.rescaledKoornwinder τ (n : ℕ) ϑ)
      (∑ n : Fin N, y t n *
        ((2 / τ) * ∑ k : Fin (n : ℕ),
          Polynomial.koornwinderDerivCoeff (n : ℕ) k *
            Polynomial.rescaledKoornwinder τ (k : ℕ) θ)) θ :=
    HasDerivAt.fun_sum fun (n : Fin N) _ ↦
      (Polynomial.hasDerivAt_rescaledKoornwinder hτ (n : ℕ) θ).const_mul (y t n)
  have hfun : (fun ϑ : ℝ ↦ ∑ n : Fin N, y t n * Polynomial.rescaledKoornwinder τ (n : ℕ) ϑ) =
      gkHistoryApprox τ y t :=
    funext fun ϑ ↦ (gkHistoryApprox_def τ y t ϑ).symm
  rw [hfun] at hsum
  convert hsum using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Spatial $\theta$-derivative expansion of the Galerkin-Koornwinder history approximation for
`0 < τ`:
$\partial_\theta u_N(t, \theta) = \frac{2}{\tau} \sum_{n=0}^{N-1} y_n(t) \sum_{k=0}^{n-1}
a_{n,k} K_k^\tau(\theta)$. -/
theorem deriv_gkHistoryApprox_theta {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : ℝ → Fin N → ℝ) (t θ : ℝ) :
    deriv (gkHistoryApprox τ y t) θ =
      (2 / τ) * ∑ n : Fin N, y t n *
        ∑ k : Fin (n : ℕ),
          Polynomial.koornwinderDerivCoeff (n : ℕ) k *
            Polynomial.rescaledKoornwinder τ (k : ℕ) θ :=
  (hasDerivAt_gkHistoryApprox_theta hτ y t θ).deriv

/-- Augmented Galerkin-Koornwinder vector
$\sum_{j=0}^{N-1} y_j(t) \mathcal{K}_j^\tau \in \mathcal{H}_\tau$
in `Polynomial.RescaledKoornwinderSpace τ` for `0 < τ`. -/
noncomputable def gkAugmentedApprox {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : ℝ → Fin N → ℝ) (t : ℝ) : Polynomial.RescaledKoornwinderSpace τ :=
  ∑ j : Fin N, y t j • Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)

/-- Definitional equation for `Papers.arxiv_2304_02228.gkAugmentedApprox`. -/
theorem gkAugmentedApprox_def {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : ℝ → Fin N → ℝ) (t : ℝ) :
    gkAugmentedApprox hτ y t =
      ∑ j : Fin N, y t j • Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ) :=
  rfl

/-- The scalar right-endpoint coordinate of `gkAugmentedApprox hτ y t` equals
`gkStateApprox y t`. -/
@[simp, grind =]
theorem gkAugmentedApprox_snd {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    (gkAugmentedApprox hτ y t).snd = gkStateApprox y t := by
  rw [← WithLp.ofLp_snd, gkAugmentedApprox_def, gkStateApprox_def]
  let sndMap : Polynomial.RescaledKoornwinderSpace τ →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ (Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ)) ℝ).comp
      (WithLp.linearEquiv 2 ℝ
        (Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ) × ℝ)).toLinearMap
  change sndMap (∑ j : Fin N, y t j • Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)) =
    ∑ j : Fin N, y t j
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  have hsnd : sndMap (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)) = 1 := by
    change (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.2 = 1
    rw [WithLp.ofLp_snd, Polynomial.rescaledKoornwinderAugmented_snd]
  rw [hsnd, mul_one]

/-- The history component of `gkAugmentedApprox hτ y t` agrees almost everywhere on `[-τ, 0)` with
`gkHistoryApprox τ y t`. -/
theorem coeFn_gkAugmentedApprox_fst {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    ((gkAugmentedApprox hτ y t).ofLp.1 : ℝ → ℝ) =ᵐ[Polynomial.rescaledDelayIcoMeasure τ]
      gkHistoryApprox τ y t := by
  rw [gkAugmentedApprox_def]
  let fstMap : Polynomial.RescaledKoornwinderSpace τ →ₗ[ℝ]
      Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ) :=
    (LinearMap.fst ℝ (Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ)) ℝ).comp
      (WithLp.linearEquiv 2 ℝ
        (Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ) × ℝ)).toLinearMap
  have hfst :
      ((∑ j : Fin N, y t j • Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.1) =
        ∑ j : Fin N, y t j • (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.1 := by
    change fstMap (∑ j : Fin N, y t j • Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)) =
      ∑ j : Fin N, y t j • fstMap (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul fstMap _ _
  rw [hfst]
  have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin N))
    (fun j : Fin N ↦ y t j • (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.1)
  have hall : ∀ j : Fin N,
      ((y t j • (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.1 :
          Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ)) : ℝ → ℝ)
        =ᵐ[Polynomial.rescaledDelayIcoMeasure τ]
          fun θ ↦ y t j * Polynomial.rescaledKoornwinder τ (j : ℕ) θ := by
    intro j
    filter_upwards [Lp.coeFn_smul (y t j)
        (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.1,
      Polynomial.coeFn_rescaledKoornwinderAugmented_fst hτ (j : ℕ)] with θ h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hfin_ae :
      (fun θ ↦ ∑ j : Fin N,
        ((y t j • (Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)).ofLp.1 :
          Lp ℝ 2 (Polynomial.rescaledDelayIcoMeasure τ)) : ℝ → ℝ) θ)
        =ᵐ[Polynomial.rescaledDelayIcoMeasure τ]
          fun θ ↦ ∑ j : Fin N, y t j * Polynomial.rescaledKoornwinder τ (j : ℕ) θ := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    choose S hS_mem hS_eq using fun j ↦ Filter.eventuallyEq_iff_exists_mem.mp (hall j)
    refine ⟨⋂ j : Fin N, S j, Filter.iInter_mem.mpr hS_mem, fun θ hθ ↦ ?_⟩
    exact Finset.sum_congr rfl fun j _ ↦ hS_eq j (Set.mem_iInter.mp hθ j)
  exact hsum_ae.trans (hfin_ae.trans (Filter.Eventually.of_forall fun θ ↦
    (gkHistoryApprox_def τ y t θ).symm))

end GkAnsatz

end Papers.arxiv_2304_02228
