module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. S. C. Prentice, "Determining the Rolle function in Hermite interpolatory approximation by
solving an appropriate differential equation", arXiv:2303.04882 (2023-03-08),
https://arxiv.org/abs/2303.04882v1 (DOI: 10.17654/0972087126094; Far East J. Math. Sci. 143(5),
2026, 1623-1633). Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.ODE.PicardLindelof

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# General Theory of the Rolle Function Differential Equation in Hermite Interpolation

This module formalizes the general mathematical theory of the Rolle function $\xi(x)$ in Hermite
interpolatory approximation from Sections 2, 3, and 5.1 of J. S. C. Prentice,
`arXiv:2303.04882 (2023-03-08)`, for an arbitrary node tuple
$x : \mathrm{Fin}(n + 1) \to \mathbb{R}$, target function $f : \mathbb{R} \to \mathbb{R}$, and
polynomial $H \in \mathbb{R}[X]$.

Given the Hermite pointwise error relation
$$f(t) - H(t) = \frac{f^{(2n+2)}(\xi(t))}{(2n+2)!} Q_n(t)^2, \qquad
  Q_n(t) = \prod_{k=0}^{n} (t - x_k),$$
differentiating with respect to $t$ yields the first-order ordinary differential equation
$$\frac{d\xi}{dt} = \frac{(2n+2)!\,(f'(t) - H'(t)) - 2 f^{(2n+2)}(\xi)\,Q_n(t)\,Q_n'(t)}{
  Q_n(t)^2\,f^{(2n+3)}(\xi)}.$$

## Main declarations

* `Papers.arxiv_2303_04882.nodalPoly`: the nodal polynomial
  $Q_n(X) = \prod_{k=0}^{n} (X - x_k)$.
* `Papers.arxiv_2303_04882.IsHermiteRolleResidual`: the pointwise Hermite Rolle error relation
  $f(t) - H(t) = \frac{f^{(2n+2)}(\xi(t))}{(2n+2)!} Q_n(t)^2$.
* `Papers.arxiv_2303_04882.rolleODEVectorField`: the Section 3 right-hand side vector field
  for $\xi'(t)$.
* `Papers.arxiv_2303_04882.cleared_rolle_ode_of_isHermiteRolleResidual`,
  `Papers.arxiv_2303_04882.hasDerivAt_rolle_eq_rolleODEVectorField`: forward differentiation of
  the Hermite Rolle error identity (both cleared-denominator and explicit ODE forms).
* `Papers.arxiv_2303_04882.isHermiteRolleResidual_of_ode_ivp`,
  `Papers.arxiv_2303_04882.isHermiteRolleResidual_of_ode_ivp_within`: backward initial-value
  problem reconstruction proving that any solution of the Rolle ODE satisfying the initial residual
  relation at $t_0 \in I$ satisfies `IsHermiteRolleResidual` across the entire node-free interval
  $I = [a, b]$.
* `Papers.arxiv_2303_04882.isPicardLindelof_rolleODEVectorField`,
  `Papers.arxiv_2303_04882.rolle_ode_solution_unique_on_Icc`,
  `Papers.arxiv_2303_04882.exists_local_rolle_ode_solution`: local Picard--Lindelöf existence,
  Grönwall uniqueness, and residual reconstruction for the Rolle initial-value problem off the
  interpolation nodes.
* `Papers.arxiv_2303_04882.normalizedHermiteError`,
  `Papers.arxiv_2303_04882.existsUnique_rolle_branch_of_strictMonoOn`,
  `Papers.arxiv_2303_04882.existsUnique_rolle_branch_of_strictAntiOn`: global existence,
  uniqueness, continuity, and ODE differentiability of the Rolle function branch on any node-free
  interval where $f^{(2n+2)}$ is strictly monotone or strictly antitone on $[\alpha, \beta]$.
* `Papers.arxiv_2303_04882.augmentedErrorTerm`, `Papers.arxiv_2303_04882.augmentedErrorPoly`,
  `Papers.arxiv_2303_04882.hermite_augmented_interp_eq`,
  `Papers.arxiv_2303_04882.hermite_augmented_deriv_eq`,
  `Papers.arxiv_2303_04882.natDegree_augmentedErrorPoly_le`,
  `Papers.arxiv_2303_04882.natDegree_add_augmentedErrorPoly_le`,
  `Papers.arxiv_2303_04882.abs_sub_hermite_augmented_eq`: Section 5.1 preservation of Hermite
  nodal values and derivatives under error-term augmentation, polynomial degree bounds, and exact
  pointwise residual factorization.

## Source correspondence

* Section 2, equations `\label{interp prop f}`, and `\label{delta}`:
  `Papers.arxiv_2303_04882.nodalPoly`, `Papers.arxiv_2303_04882.IsHermiteRolleResidual`.
* Section 3 (unnumbered Rolle ODE and initial-value problem):
  `Papers.arxiv_2303_04882.rolleODEVectorField`,
  `Papers.arxiv_2303_04882.cleared_rolle_ode_of_isHermiteRolleResidual`,
  `Papers.arxiv_2303_04882.hasDerivAt_rolle_eq_rolleODEVectorField`,
  `Papers.arxiv_2303_04882.isHermiteRolleResidual_of_ode_ivp`,
  `Papers.arxiv_2303_04882.isHermiteRolleResidual_of_ode_ivp_within`,
  `Papers.arxiv_2303_04882.isPicardLindelof_rolleODEVectorField`,
  `Papers.arxiv_2303_04882.rolle_ode_solution_unique_on_Icc`,
  `Papers.arxiv_2303_04882.exists_local_rolle_ode_solution`,
  `Papers.arxiv_2303_04882.normalizedHermiteError`,
  `Papers.arxiv_2303_04882.existsUnique_rolle_branch_of_strictMonoOn`,
  `Papers.arxiv_2303_04882.existsUnique_rolle_branch_of_strictAntiOn`.
* Section 5 & Section 5.1 (error-polynomial augmentation and preservation of Hermite conditions):
  `Papers.arxiv_2303_04882.augmentedErrorTerm`,
  `Papers.arxiv_2303_04882.augmentedErrorPoly`,
  `Papers.arxiv_2303_04882.hermite_augmented_interp_eq`,
  `Papers.arxiv_2303_04882.hermite_augmented_deriv_eq`,
  `Papers.arxiv_2303_04882.natDegree_augmentedErrorPoly_le`,
  `Papers.arxiv_2303_04882.natDegree_add_augmentedErrorPoly_le`,
  `Papers.arxiv_2303_04882.abs_sub_hermite_augmented_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_04882

open Filter Function Metric Polynomial Set
open scoped Nat NNReal Topology

section NodalAndDefs

variable {n : ℕ}

/-- The nodal polynomial $Q_n(X) = \prod_{k=0}^{n} (X - x_k)$ associated with the interpolation
nodes $x : \mathrm{Fin}(n + 1) \to \mathbb{R}$. -/
noncomputable def nodalPoly (x : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (x k))

lemma nodalPoly_def (x : Fin (n + 1) → ℝ) :
    nodalPoly x = ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (x k)) := by
  rfl

private lemma nodalPoly_eq_lagrangeNodal (x : Fin (n + 1) → ℝ) :
    nodalPoly x = Lagrange.nodal Finset.univ x :=
  rfl

@[simp, grind =]
lemma eval_nodalPoly (x : Fin (n + 1) → ℝ) (t : ℝ) :
    (nodalPoly x).eval t = ∏ k : Fin (n + 1), (t - x k) := by
  rw [nodalPoly_eq_lagrangeNodal, Lagrange.eval_nodal]

lemma eval_nodalPoly_at_node (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (nodalPoly x).eval (x k) = 0 := by
  rw [nodalPoly_eq_lagrangeNodal]
  exact Lagrange.eval_nodal_at_node (Finset.mem_univ k)

lemma eval_nodalPoly_ne_zero_iff (x : Fin (n + 1) → ℝ) (t : ℝ) :
    (nodalPoly x).eval t ≠ 0 ↔ t ∉ Set.range x := by
  rw [eval_nodalPoly, Finset.prod_ne_zero_iff]
  simp [sub_ne_zero, eq_comm]

lemma eval_nodalPoly_ne_zero (x : Fin (n + 1) → ℝ) {t : ℝ} (ht : t ∉ Set.range x) :
    (nodalPoly x).eval t ≠ 0 :=
  (eval_nodalPoly_ne_zero_iff x t).mpr ht

@[simp, grind =]
lemma natDegree_nodalPoly (x : Fin (n + 1) → ℝ) :
    (nodalPoly x).natDegree = n + 1 := by
  rw [nodalPoly_eq_lagrangeNodal, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]

lemma nodalPoly_monic (x : Fin (n + 1) → ℝ) : (nodalPoly x).Monic := by
  rw [nodalPoly_eq_lagrangeNodal]
  exact Lagrange.nodal_monic

lemma nodalPoly_ne_zero (x : Fin (n + 1) → ℝ) : nodalPoly x ≠ 0 :=
  (nodalPoly_monic x).ne_zero

/-- The pointwise Hermite Rolle residual relation at $t \in \mathbb{R}$:
$$f(t) - H(t) = \frac{f^{(2n+2)}(\xi(t))}{(2n+2)!}\,Q_n(t)^2.$$ -/
def IsHermiteRolleResidual (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (ξ : ℝ → ℝ)
    (t : ℝ) : Prop :=
  f t - H.eval t =
    (iteratedDeriv (2 * n + 2) f (ξ t) / ((2 * n + 2).factorial : ℝ)) *
      ((nodalPoly x).eval t) ^ 2

lemma isHermiteRolleResidual_def (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (ξ : ℝ → ℝ)
    (t : ℝ) :
    IsHermiteRolleResidual x f H ξ t =
      (f t - H.eval t =
        (iteratedDeriv (2 * n + 2) f (ξ t) / ((2 * n + 2).factorial : ℝ)) *
          ((nodalPoly x).eval t) ^ 2) := by
  rfl

@[simp, grind =]
lemma isHermiteRolleResidual_iff (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (ξ : ℝ → ℝ)
    (t : ℝ) :
    IsHermiteRolleResidual x f H ξ t ↔
      f t - H.eval t =
        (iteratedDeriv (2 * n + 2) f (ξ t) / ((2 * n + 2).factorial : ℝ)) *
          ((nodalPoly x).eval t) ^ 2 :=
  Iff.rfl

/-- Cleared-factorial form of `IsHermiteRolleResidual`:
$$(2n+2)!\,(f(t) - H(t)) = f^{(2n+2)}(\xi(t))\,Q_n(t)^2.$$ -/
lemma isHermiteRolleResidual_iff_cleared (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X])
    (ξ : ℝ → ℝ) (t : ℝ) :
    IsHermiteRolleResidual x f H ξ t ↔
      ((2 * n + 2).factorial : ℝ) * (f t - H.eval t) =
        iteratedDeriv (2 * n + 2) f (ξ t) * ((nodalPoly x).eval t) ^ 2 := by
  have hfac : ((2 * n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [isHermiteRolleResidual_iff]
  constructor <;> intro h
  · rw [h]
    field_simp [hfac]
  · calc
      f t - H.eval t = (((2 * n + 2).factorial : ℝ) * (f t - H.eval t)) /
          ((2 * n + 2).factorial : ℝ) := by field_simp [hfac]
      _ = (iteratedDeriv (2 * n + 2) f (ξ t) / ((2 * n + 2).factorial : ℝ)) *
          ((nodalPoly x).eval t) ^ 2 := by rw [h]; ring

/-- At any interpolation node $x_k$ where $H(x_k) = f(x_k)$, the Hermite Rolle residual relation
holds unconditionally for every value of $\xi(x_k)$. -/
lemma isHermiteRolleResidual_at_node (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (ξ : ℝ → ℝ)
    (k : Fin (n + 1)) (hH : H.eval (x k) = f (x k)) :
    IsHermiteRolleResidual x f H ξ (x k) := by
  rw [isHermiteRolleResidual_iff, hH, eval_nodalPoly_at_node]
  ring

/-- The right-hand side vector field of the Section 3 Rolle ordinary differential equation:
$$F(t, u) = \frac{(2n+2)!\,(f'(t) - H'(t)) - 2 f^{(2n+2)}(u)\,Q_n(t)\,Q_n'(t)}{
  Q_n(t)^2\,f^{(2n+3)}(u)}.$$ -/
noncomputable def rolleODEVectorField (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X])
    (t u : ℝ) : ℝ :=
  (((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) -
      2 * iteratedDeriv (2 * n + 2) f u * (nodalPoly x).eval t *
        (nodalPoly x).derivative.eval t) /
    (((nodalPoly x).eval t) ^ 2 * iteratedDeriv (2 * n + 3) f u)

lemma rolleODEVectorField_def (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (t u : ℝ) :
    rolleODEVectorField x f H t u =
      (((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) -
          2 * iteratedDeriv (2 * n + 2) f u * (nodalPoly x).eval t *
            (nodalPoly x).derivative.eval t) /
        (((nodalPoly x).eval t) ^ 2 * iteratedDeriv (2 * n + 3) f u) := by
  rfl

@[simp, grind =]
lemma rolleODEVectorField_apply (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (t u : ℝ) :
    rolleODEVectorField x f H t u =
      (((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) -
          2 * iteratedDeriv (2 * n + 2) f u * (nodalPoly x).eval t *
            (nodalPoly x).derivative.eval t) /
        (((nodalPoly x).eval t) ^ 2 * iteratedDeriv (2 * n + 3) f u) := by
  rfl

end NodalAndDefs

section ForwardAndBackwardODE

variable {n : ℕ}

private lemma hasDerivAt_nodalPoly_sq (x : Fin (n + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ ((nodalPoly x).eval s) ^ 2)
      (2 * (nodalPoly x).eval t * (nodalPoly x).derivative.eval t) t := by
  have hp := (nodalPoly x).hasDerivAt t
  have hmul : HasDerivAt (fun s ↦ (nodalPoly x).eval s * (nodalPoly x).eval s)
      ((nodalPoly x).derivative.eval t * (nodalPoly x).eval t +
        (nodalPoly x).eval t * (nodalPoly x).derivative.eval t) t := hp.mul hp
  have hfn : (fun s ↦ ((nodalPoly x).eval s) ^ 2) =
      fun s ↦ (nodalPoly x).eval s * (nodalPoly x).eval s := by
    ext s; exact sq _
  have hval : (nodalPoly x).derivative.eval t * (nodalPoly x).eval t +
      (nodalPoly x).eval t * (nodalPoly x).derivative.eval t =
      2 * (nodalPoly x).eval t * (nodalPoly x).derivative.eval t := by ring
  rwa [← hfn, hval] at hmul

private lemma hasDerivAt_iteratedDeriv_succ {m : ℕ} {f : ℝ → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ (iteratedDeriv m f) u) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f u) u := by
  rw [iteratedDeriv_succ]
  exact hf.hasDerivAt

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {m k : ℕ} {f : ℝ → ℝ} {u : ℝ}
    (hf : ContDiffAt ℝ k f u) (hmk : m + 1 ≤ k) :
    DifferentiableAt ℝ (iteratedDeriv m f) u := by
  induction m generalizing f k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (hf.of_le (by exact_mod_cast (Nat.one_le_of_lt hmk))).differentiableAt one_ne_zero
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [iteratedDeriv_succ']
      have hderiv : ContDiffAt ℝ k (deriv f) u :=
        hf.derivWithin (m := k) (by exact_mod_cast le_rfl)
      exact ih hderiv (by omega)

/-- If $\Phi : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$ and has derivative $0$ at
every point of $(a, b)$, then $\Phi$ is constant on $[a, b]$. -/
private lemma eqOn_const_Icc_of_hasDerivAt_zero {Φ : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hcont : ContinuousOn Φ (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt Φ 0 s) :
    ∀ t ∈ Icc a b, Φ t = Φ t₀ := by
  suffices hleft : ∀ s ∈ Icc a b, Φ s = Φ a by
    intro t ht
    exact (hleft t ht).trans (hleft t₀ ht₀).symm
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun _ ↦ (0 : ℝ)) hlt
      (hcont.mono (Icc_subset_Icc_right hs.2))
      (fun τ hτ ↦ hderiv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩)
    have hsub : Φ s - Φ a = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    exact sub_eq_zero.mp hsub

/-- **Cleared-denominator Rolle ODE identity (Section 3):** if the Hermite Rolle error relation
holds in a neighborhood of $t$, $f$ is differentiable at $t$, $f^{(2n+2)}$ is differentiable at
$\xi(t)$, and $\xi$ has derivative $\xi'$ at $t$, then
$$Q_n(t)^2\,f^{(2n+3)}(\xi(t))\,\xi' = (2n+2)!\,(f'(t) - H'(t)) -
  2 f^{(2n+2)}(\xi(t))\,Q_n(t)\,Q_n'(t).$$ -/
theorem cleared_rolle_ode_of_isHermiteRolleResidual {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    {H : ℝ[X]} {ξ : ℝ → ℝ} {t ξ' : ℝ}
    (hf_t : DifferentiableAt ℝ f t)
    (hf_ξ : DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) f) (ξ t))
    (hξ : HasDerivAt ξ ξ' t)
    (hres : ∀ᶠ s in 𝓝 t, IsHermiteRolleResidual x f H ξ s) :
    ((nodalPoly x).eval t) ^ 2 * iteratedDeriv (2 * n + 3) f (ξ t) * ξ' =
      ((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) -
        2 * iteratedDeriv (2 * n + 2) f (ξ t) * (nodalPoly x).eval t *
          (nodalPoly x).derivative.eval t := by
  have hlhs : HasDerivAt (fun s ↦ ((2 * n + 2).factorial : ℝ) * (f s - H.eval s))
      (((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t)) t :=
    (hf_t.hasDerivAt.sub (H.hasDerivAt t)).const_mul ((2 * n + 2).factorial : ℝ)
  have hcomp : HasDerivAt (fun s ↦ iteratedDeriv (2 * n + 2) f (ξ s))
      (iteratedDeriv (2 * n + 3) f (ξ t) * ξ') t :=
    (hasDerivAt_iteratedDeriv_succ hf_ξ).comp t hξ
  have hrhs : HasDerivAt
      (fun s ↦ iteratedDeriv (2 * n + 2) f (ξ s) * ((nodalPoly x).eval s) ^ 2)
      ((iteratedDeriv (2 * n + 3) f (ξ t) * ξ') * ((nodalPoly x).eval t) ^ 2 +
        iteratedDeriv (2 * n + 2) f (ξ t) *
          (2 * (nodalPoly x).eval t * (nodalPoly x).derivative.eval t)) t :=
    hcomp.mul (hasDerivAt_nodalPoly_sq x t)
  have heq :
      (fun s ↦ ((2 * n + 2).factorial : ℝ) * (f s - H.eval s)) =ᶠ[𝓝 t]
        (fun s ↦ iteratedDeriv (2 * n + 2) f (ξ s) * ((nodalPoly x).eval s) ^ 2) :=
    hres.mono fun s hs ↦ (isHermiteRolleResidual_iff_cleared x f H ξ s).mp hs
  have hderiv_eq := (hlhs.congr_of_eventuallyEq heq.symm).unique hrhs
  linarith

/-- **Forward derivation of the Rolle differential equation (Section 3):** if the Hermite Rolle
residual identity holds in a neighborhood of $t$, $f$ is differentiable at $t$, $f^{(2n+2)}$ is
differentiable at $\xi(t)$, $\xi$ has derivative $\xi'$ at $t$, $Q_n(t) \ne 0$, and
$f^{(2n+3)}(\xi(t)) \ne 0$, then $\xi' = \mathrm{rolleODEVectorField}(x, f, H, t, \xi(t))$. -/
theorem hasDerivAt_rolle_eq_rolleODEVectorField {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    {H : ℝ[X]} {ξ : ℝ → ℝ} {t ξ' : ℝ}
    (hf_t : DifferentiableAt ℝ f t)
    (hf_ξ : DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) f) (ξ t))
    (hξ : HasDerivAt ξ ξ' t)
    (hres : ∀ᶠ s in 𝓝 t, IsHermiteRolleResidual x f H ξ s)
    (hQ : (nodalPoly x).eval t ≠ 0)
    (hf3 : iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0) :
    ξ' = rolleODEVectorField x f H t (ξ t) := by
  have hcleared := cleared_rolle_ode_of_isHermiteRolleResidual hf_t hf_ξ hξ hres
  have hden : ((nodalPoly x).eval t) ^ 2 * iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hQ) hf3
  rw [rolleODEVectorField_apply, eq_div_iff hden]
  linarith

/-- Variant of `hasDerivAt_rolle_eq_rolleODEVectorField` under $C^{2n+3}$ regularity of $f$ on an
open neighborhood of $\xi(t)$. -/
theorem hasDerivAt_rolle_eq_rolleODEVectorField_of_contDiffOn {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    {H : ℝ[X]} {ξ : ℝ → ℝ} {U : Set ℝ} {t ξ' : ℝ}
    (hU : IsOpen U) (hfU : ContDiffOn ℝ (2 * n + 3) f U) (hξU : ξ t ∈ U)
    (hf_t : DifferentiableAt ℝ f t) (hξ : HasDerivAt ξ ξ' t)
    (hres : ∀ᶠ s in 𝓝 t, IsHermiteRolleResidual x f H ξ s)
    (hQ : (nodalPoly x).eval t ≠ 0)
    (hf3 : iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0) :
    ξ' = rolleODEVectorField x f H t (ξ t) := by
  have hf_ξ : DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) f) (ξ t) :=
    differentiableAt_iteratedDeriv_of_contDiffAt (hfU.contDiffAt (hU.mem_nhds hξU)) le_rfl
  exact hasDerivAt_rolle_eq_rolleODEVectorField hf_t hf_ξ hξ hres hQ hf3

/-- **Backward IVP reconstruction theorem (Section 3):** if $[a, b]$ ($a \le b$) contains no
interpolation nodes, $\xi$ is continuous on $[a, b]$ and solves the Rolle ODE on $(a, b)$ with
$f^{(2n+3)}(\xi(t)) \ne 0$, $f$ is continuous on $[a, b]$ and differentiable on $(a, b)$,
$f$ is $C^{2n+3}$ on an open neighborhood $U$ of $\xi([a, b])$, and the Hermite Rolle residual
relation holds at one initial point $t_0 \in [a, b]$, then `IsHermiteRolleResidual x f H ξ t`
holds for every $t \in [a, b]$. -/
theorem isHermiteRolleResidual_of_ode_ivp {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {ξ : ℝ → ℝ} {a b t₀ : ℝ} {U : Set ℝ}
    (hnode : Disjoint (Icc a b) (Set.range x))
    (ht₀ : t₀ ∈ Icc a b)
    (hU : IsOpen U)
    (hfU : ContDiffOn ℝ (2 * n + 3) f U)
    (hξU : MapsTo ξ (Icc a b) U)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hξ_cont : ContinuousOn ξ (Icc a b))
    (hξ_ode : ∀ t ∈ Ioo a b, HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t)
    (hf3_ne : ∀ t ∈ Ioo a b, iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0)
    (hinit : IsHermiteRolleResidual x f H ξ t₀) :
    ∀ t ∈ Icc a b, IsHermiteRolleResidual x f H ξ t := by
  let Φ : ℝ → ℝ := fun s ↦
    ((2 * n + 2).factorial : ℝ) * (f s - H.eval s) -
      iteratedDeriv (2 * n + 2) f (ξ s) * ((nodalPoly x).eval s) ^ 2
  have hΦ_zero : ∀ t ∈ Icc a b, Φ t = Φ t₀ := by
    have hcont_iter : ContinuousOn (iteratedDeriv (2 * n + 2) f) U := by
      intro u hu
      have hcd : ContDiffAt ℝ (2 * n + 3 : ℕ) f u := hfU.contDiffAt (hU.mem_nhds hu)
      have hdiff := differentiableAt_iteratedDeriv_of_contDiffAt hcd le_rfl
      exact hdiff.continuousAt.continuousWithinAt
    have hΦ_cont : ContinuousOn Φ (Icc a b) := by
      refine ((hf_cont.sub H.continuous.continuousOn).const_mul _).sub ?_
      exact (hcont_iter.comp hξ_cont hξU).mul ((nodalPoly x).continuous.pow 2).continuousOn
    refine eqOn_const_Icc_of_hasDerivAt_zero ht₀ hΦ_cont fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    have hs_not_node : s ∉ Set.range x := Disjoint.notMem_of_mem_left hnode hs_Icc
    have hQ : (nodalPoly x).eval s ≠ 0 := eval_nodalPoly_ne_zero x hs_not_node
    have hden : ((nodalPoly x).eval s) ^ 2 * iteratedDeriv (2 * n + 3) f (ξ s) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hQ) (hf3_ne s hs)
    have hf_ξ : DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) f) (ξ s) :=
      differentiableAt_iteratedDeriv_of_contDiffAt
        (hfU.contDiffAt (hU.mem_nhds (hξU hs_Icc))) le_rfl
    have hlhs : HasDerivAt (fun τ ↦ ((2 * n + 2).factorial : ℝ) * (f τ - H.eval τ))
        (((2 * n + 2).factorial : ℝ) * (deriv f s - H.derivative.eval s)) s :=
      ((hf_diff s hs).hasDerivAt.sub (H.hasDerivAt s)).const_mul ((2 * n + 2).factorial : ℝ)
    have hcomp : HasDerivAt (fun τ ↦ iteratedDeriv (2 * n + 2) f (ξ τ))
        (iteratedDeriv (2 * n + 3) f (ξ s) * rolleODEVectorField x f H s (ξ s)) s :=
      (hasDerivAt_iteratedDeriv_succ hf_ξ).comp s (hξ_ode s hs)
    have hrhs : HasDerivAt
        (fun τ ↦ iteratedDeriv (2 * n + 2) f (ξ τ) * ((nodalPoly x).eval τ) ^ 2)
        ((iteratedDeriv (2 * n + 3) f (ξ s) * rolleODEVectorField x f H s (ξ s)) *
            ((nodalPoly x).eval s) ^ 2 +
          iteratedDeriv (2 * n + 2) f (ξ s) *
            (2 * (nodalPoly x).eval s * (nodalPoly x).derivative.eval s)) s :=
      hcomp.mul (hasDerivAt_nodalPoly_sq x s)
    have hval :
        ((2 * n + 2).factorial : ℝ) * (deriv f s - H.derivative.eval s) -
          ((iteratedDeriv (2 * n + 3) f (ξ s) * rolleODEVectorField x f H s (ξ s)) *
              ((nodalPoly x).eval s) ^ 2 +
            iteratedDeriv (2 * n + 2) f (ξ s) *
              (2 * (nodalPoly x).eval s * (nodalPoly x).derivative.eval s)) = 0 := by
      rw [rolleODEVectorField_apply]
      have hmul :
          (((2 * n + 2).factorial : ℝ) * (deriv f s - H.derivative.eval s) -
              2 * iteratedDeriv (2 * n + 2) f (ξ s) * (nodalPoly x).eval s *
                (nodalPoly x).derivative.eval s) /
            (((nodalPoly x).eval s) ^ 2 * iteratedDeriv (2 * n + 3) f (ξ s)) *
            (((nodalPoly x).eval s) ^ 2 * iteratedDeriv (2 * n + 3) f (ξ s)) =
          ((2 * n + 2).factorial : ℝ) * (deriv f s - H.derivative.eval s) -
            2 * iteratedDeriv (2 * n + 2) f (ξ s) * (nodalPoly x).eval s *
              (nodalPoly x).derivative.eval s :=
        div_mul_cancel₀ _ hden
      linear_combination -hmul
    have hsub_deriv := hlhs.sub hrhs
    rw [hval] at hsub_deriv
    exact hsub_deriv
  have hΦ_t0 : Φ t₀ = 0 :=
    sub_eq_zero.mpr ((isHermiteRolleResidual_iff_cleared x f H ξ t₀).mp hinit)
  intro t ht
  rw [isHermiteRolleResidual_iff_cleared]
  exact sub_eq_zero.mp ((hΦ_zero t ht).trans hΦ_t0)

/-- Closed-interval `HasDerivWithinAt` version of `isHermiteRolleResidual_of_ode_ivp`, matching
the output format of `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`. -/
theorem isHermiteRolleResidual_of_ode_ivp_within {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {ξ : ℝ → ℝ} {a b t₀ : ℝ} {U : Set ℝ}
    (hnode : Disjoint (Icc a b) (Set.range x))
    (ht₀ : t₀ ∈ Icc a b)
    (hU : IsOpen U)
    (hfU : ContDiffOn ℝ (2 * n + 3) f U)
    (hξU : MapsTo ξ (Icc a b) U)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hξ_ode : ∀ t ∈ Icc a b, HasDerivWithinAt ξ (rolleODEVectorField x f H t (ξ t)) (Icc a b) t)
    (hf3_ne : ∀ t ∈ Ioo a b, iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0)
    (hinit : IsHermiteRolleResidual x f H ξ t₀) :
    ∀ t ∈ Icc a b, IsHermiteRolleResidual x f H ξ t := by
  have hξ_cont : ContinuousOn ξ (Icc a b) :=
    fun t ht ↦ (hξ_ode t ht).continuousWithinAt
  have hξ_ioo : ∀ t ∈ Ioo a b, HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t :=
    fun t ht ↦ (hξ_ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact isHermiteRolleResidual_of_ode_ivp hnode ht₀ hU hfU hξU hf_cont hf_diff hξ_cont hξ_ioo
    hf3_ne hinit

end ForwardAndBackwardODE

section LocalPicardAndUniqueness

variable {n : ℕ}

private lemma contDiffAt_iteratedDeriv_of_contDiffAt {r m k : ℕ} {f : ℝ → ℝ} {u : ℝ}
    (hf : ContDiffAt ℝ k f u) (hm : r + m ≤ k) :
    ContDiffAt ℝ r (iteratedDeriv m f) u := by
  induction m generalizing f k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.of_le (by exact_mod_cast hm)
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [iteratedDeriv_succ']
      have hderiv : ContDiffAt ℝ k (deriv f) u :=
        hf.derivWithin (m := k) (by exact_mod_cast le_rfl)
      exact ih hderiv (by omega)

/-- Uniform spatial Lipschitz bound and time continuity for `rolleODEVectorField` on any node-free
compact time interval $[a, b]$ and spatial closed ball $\overline{B}(u_0, \rho)$ on which
$f^{(2n+3)}$ is nonvanishing and $f$ is $C^{2n+4}$ on an open neighborhood $U$. -/
private lemma exists_lipschitz_and_bound_rolleODEVectorField {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    {H : ℝ[X]} {a b u₀ : ℝ} {ρ : ℝ≥0} {U : Set ℝ}
    (hnode : Disjoint (Icc a b) (Set.range x))
    (hU : IsOpen U) (hfU : ContDiffOn ℝ (2 * n + 4) f U)
    (hballU : closedBall u₀ ρ ⊆ U)
    (hf_deriv_cont : ContinuousOn (deriv f) (Icc a b))
    (hf3_ne : ∀ u ∈ closedBall u₀ ρ, iteratedDeriv (2 * n + 3) f u ≠ 0) :
    ∃ K L : ℝ≥0,
      (∀ t ∈ Icc a b, LipschitzOnWith K (rolleODEVectorField x f H t) (closedBall u₀ ρ)) ∧
      (∀ u ∈ closedBall u₀ ρ, ContinuousOn (rolleODEVectorField x f H · u) (Icc a b)) ∧
      (∀ t ∈ Icc a b, ∀ u ∈ closedBall u₀ ρ, ‖rolleODEVectorField x f H t u‖ ≤ L) := by
  let g₁ : ℝ → ℝ := fun u ↦ (iteratedDeriv (2 * n + 3) f u)⁻¹
  let g₂ : ℝ → ℝ := fun u ↦ iteratedDeriv (2 * n + 2) f u / iteratedDeriv (2 * n + 3) f u
  let A : ℝ → ℝ := fun t ↦
    ((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) / ((nodalPoly x).eval t) ^ 2
  let B : ℝ → ℝ := fun t ↦
    2 * (nodalPoly x).eval t * (nodalPoly x).derivative.eval t / ((nodalPoly x).eval t) ^ 2
  have hdecomp : ∀ t u, rolleODEVectorField x f H t u = A t * g₁ u - B t * g₂ u := by
    intro t u
    simp only [rolleODEVectorField_apply, A, B, g₁, g₂]
    ring
  have hQ_ne : ∀ t ∈ Icc a b, ((nodalPoly x).eval t) ^ 2 ≠ 0 := fun t ht ↦
    pow_ne_zero 2 (eval_nodalPoly_ne_zero x (Disjoint.notMem_of_mem_left hnode ht))
  have hA_cont : ContinuousOn A (Icc a b) :=
    (((hf_deriv_cont.sub H.derivative.continuous.continuousOn).const_mul _).div
      ((nodalPoly x).continuous.pow 2).continuousOn hQ_ne)
  have hB_cont : ContinuousOn B (Icc a b) :=
    (((continuous_const.mul (nodalPoly x).continuous).mul
      (nodalPoly x).derivative.continuous).continuousOn.div
      ((nodalPoly x).continuous.pow 2).continuousOn hQ_ne)
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  let CA' : ℝ≥0 := ⟨max CA 0, le_max_right _ _⟩
  let CB' : ℝ≥0 := ⟨max CB 0, le_max_right _ _⟩
  have hA_le : ∀ t ∈ Icc a b, ‖A t‖ ≤ CA' := fun t ht ↦ (hCA t ht).trans (le_max_left _ _)
  have hB_le : ∀ t ∈ Icc a b, ‖B t‖ ≤ CB' := fun t ht ↦ (hCB t ht).trans (le_max_left _ _)
  have h24 : 1 + (2 * n + 2) ≤ 2 * n + 4 := by omega
  have h34 : 1 + (2 * n + 3) ≤ 2 * n + 4 := by omega
  have hg₁_cd : ContDiffOn ℝ 1 g₁ (closedBall u₀ ρ) := by
    intro u hu
    have hcd : ContDiffAt ℝ (2 * n + 4 : ℕ) f u := hfU.contDiffAt (hU.mem_nhds (hballU hu))
    have h3 : ContDiffAt ℝ 1 (iteratedDeriv (2 * n + 3) f) u :=
      contDiffAt_iteratedDeriv_of_contDiffAt hcd h34
    exact (h3.inv (hf3_ne u hu)).contDiffWithinAt
  have hg₂_cd : ContDiffOn ℝ 1 g₂ (closedBall u₀ ρ) := by
    intro u hu
    have hcd : ContDiffAt ℝ (2 * n + 4 : ℕ) f u := hfU.contDiffAt (hU.mem_nhds (hballU hu))
    have h2 : ContDiffAt ℝ 1 (iteratedDeriv (2 * n + 2) f) u :=
      contDiffAt_iteratedDeriv_of_contDiffAt hcd h24
    have h3 : ContDiffAt ℝ 1 (iteratedDeriv (2 * n + 3) f) u :=
      contDiffAt_iteratedDeriv_of_contDiffAt hcd h34
    exact (h2.div h3 (hf3_ne u hu)).contDiffWithinAt
  obtain ⟨K₁, hK₁⟩ := hg₁_cd.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall u₀ ρ) (isCompact_closedBall u₀ ρ)
  obtain ⟨K₂, hK₂⟩ := hg₂_cd.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall u₀ ρ) (isCompact_closedBall u₀ ρ)
  obtain ⟨Cg₁, hCg₁⟩ := (isCompact_closedBall u₀ ρ).exists_bound_of_continuousOn hg₁_cd.continuousOn
  obtain ⟨Cg₂, hCg₂⟩ := (isCompact_closedBall u₀ ρ).exists_bound_of_continuousOn hg₂_cd.continuousOn
  let Cg₁' : ℝ≥0 := ⟨max Cg₁ 0, le_max_right _ _⟩
  let Cg₂' : ℝ≥0 := ⟨max Cg₂ 0, le_max_right _ _⟩
  let K : ℝ≥0 := CA' * K₁ + CB' * K₂
  let L : ℝ≥0 := CA' * Cg₁' + CB' * Cg₂'
  refine ⟨K, L, ?_, ?_, ?_⟩
  · intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hdecomp t u₁, hdecomp t u₂]
    have hsub :
        (A t * g₁ u₁ - B t * g₂ u₁) - (A t * g₁ u₂ - B t * g₂ u₂) =
          A t * (g₁ u₁ - g₁ u₂) - B t * (g₂ u₁ - g₂ u₂) := by ring
    rw [hsub]
    have hd₁ : ‖g₁ u₁ - g₁ u₂‖ ≤ K₁ * ‖u₁ - u₂‖ := by
      simpa [dist_eq_norm] using hK₁.dist_le_mul u₁ hu₁ u₂ hu₂
    have hd₂ : ‖g₂ u₁ - g₂ u₂‖ ≤ K₂ * ‖u₁ - u₂‖ := by
      simpa [dist_eq_norm] using hK₂.dist_le_mul u₁ hu₁ u₂ hu₂
    calc
      ‖A t * (g₁ u₁ - g₁ u₂) - B t * (g₂ u₁ - g₂ u₂)‖
          ≤ ‖A t * (g₁ u₁ - g₁ u₂)‖ + ‖B t * (g₂ u₁ - g₂ u₂)‖ := norm_sub_le _ _
      _ = ‖A t‖ * ‖g₁ u₁ - g₁ u₂‖ + ‖B t‖ * ‖g₂ u₁ - g₂ u₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ (CA' : ℝ) * ((K₁ : ℝ) * ‖u₁ - u₂‖) + (CB' : ℝ) * ((K₂ : ℝ) * ‖u₁ - u₂‖) := by
            gcongr
            · exact hA_le t ht
            · exact hB_le t ht
      _ = (K : ℝ) * ‖u₁ - u₂‖ := by
            simp only [K, NNReal.coe_add, NNReal.coe_mul]
            ring
  · intro u _
    have hcongr : EqOn (rolleODEVectorField x f H · u) (fun t ↦ A t * g₁ u - B t * g₂ u)
        (Icc a b) := fun t _ ↦ hdecomp t u
    exact ((hA_cont.mul continuousOn_const).sub (hB_cont.mul continuousOn_const)).congr hcongr
  · intro t ht u hu
    rw [hdecomp t u]
    have hg₁_le : ‖g₁ u‖ ≤ Cg₁' := (hCg₁ u hu).trans (le_max_left _ _)
    have hg₂_le : ‖g₂ u‖ ≤ Cg₂' := (hCg₂ u hu).trans (le_max_left _ _)
    calc
      ‖A t * g₁ u - B t * g₂ u‖ ≤ ‖A t * g₁ u‖ + ‖B t * g₂ u‖ := norm_sub_le _ _
      _ = ‖A t‖ * ‖g₁ u‖ + ‖B t‖ * ‖g₂ u‖ := by rw [norm_mul, norm_mul]
      _ ≤ (CA' : ℝ) * (Cg₁' : ℝ) + (CB' : ℝ) * (Cg₂' : ℝ) := by
            gcongr
            · exact hA_le t ht
            · exact hB_le t ht
      _ = (L : ℝ) := by simp [L]

/-- **Local `IsPicardLindelof` verification for the Rolle ODE:** around any non-nodal initial time
$x_z \notin \mathrm{range}(x)$ and initial state $\xi_z$ with $f^{(2n+3)}(\xi_z) \ne 0$, if $f$ is
$C^1$ near $x_z$ and $C^{2n+4}$ near $\xi_z$, there exist $\delta > 0$ and Picard--Lindelöf
parameters $(\rho, L, K)$ with $\rho > 0$ such that `rolleODEVectorField x f H` satisfies
`IsPicardLindelof` on $[x_z - \delta, x_z + \delta] \times \overline{B}(\xi_z, \rho)$, and
$f^{(2n+3)}$ remains nonvanishing throughout $\overline{B}(\xi_z, \rho)$. -/
theorem isPicardLindelof_rolleODEVectorField {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {xz ξz : ℝ} {V U : Set ℝ}
    (hxz : xz ∉ Set.range x)
    (hV : IsOpen V) (hxzV : xz ∈ V) (hfV : ContDiffOn ℝ 1 f V)
    (hU : IsOpen U) (hξzU : ξz ∈ U) (hfU : ContDiffOn ℝ (2 * n + 4) f U)
    (hf3 : iteratedDeriv (2 * n + 3) f ξz ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (ρ L K : ℝ≥0), 0 < ρ ∧
      Disjoint (Icc (xz - δ) (xz + δ)) (Set.range x) ∧
      Icc (xz - δ) (xz + δ) ⊆ V ∧
      closedBall ξz ρ ⊆ U ∧
      (∀ u ∈ closedBall ξz ρ, iteratedDeriv (2 * n + 3) f u ≠ 0) ∧
      IsPicardLindelof (rolleODEVectorField x f H)
        (tmin := xz - δ) (tmax := xz + δ) ⟨xz, ⟨by linarith, by linarith⟩⟩ ξz ρ 0 L K := by
  have hrange_closed : IsClosed (Set.range x) := (Set.finite_range x).isClosed
  have hW_open : IsOpen (V \ Set.range x) := hV.sdiff hrange_closed
  have hxzW : xz ∈ V \ Set.range x := ⟨hxzV, hxz⟩
  obtain ⟨εt, hεt_pos, hballW⟩ := Metric.isOpen_iff.mp hW_open xz hxzW
  let δ₀ : ℝ := εt / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hεt_pos
  have hIccW : Icc (xz - δ₀) (xz + δ₀) ⊆ V \ Set.range x := by
    intro t ht
    apply hballW
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : δ₀ < εt := half_lt_self hεt_pos
    constructor <;> linarith [ht.1, ht.2]
  have hnode₀ : Disjoint (Icc (xz - δ₀) (xz + δ₀)) (Set.range x) :=
    Set.disjoint_left.mpr fun t ht htx ↦ (hIccW ht).2 htx
  have hsubV₀ : Icc (xz - δ₀) (xz + δ₀) ⊆ V := fun t ht ↦ (hIccW ht).1
  have h34 : 1 + (2 * n + 3) ≤ 2 * n + 4 := by omega
  have hcd_ξz : ContDiffAt ℝ (2 * n + 4 : ℕ) f ξz := hfU.contDiffAt (hU.mem_nhds hξzU)
  have hcont3 : ContinuousAt (iteratedDeriv (2 * n + 3) f) ξz :=
    (contDiffAt_iteratedDeriv_of_contDiffAt hcd_ξz h34).continuousAt
  have hne_nhds : ∀ᶠ u in 𝓝 ξz, iteratedDeriv (2 * n + 3) f u ≠ 0 :=
    hcont3.eventually_ne hf3
  obtain ⟨εu, hεu_pos, hballU_ne⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hξzU) hne_nhds)
  let ρ : ℝ≥0 := ⟨εu / 2, (half_pos hεu_pos).le⟩
  have hρ_pos : 0 < ρ := by exact_mod_cast half_pos hεu_pos
  have hball_sub : closedBall ξz ρ ⊆ ball ξz εu :=
    closedBall_subset_ball (half_lt_self hεu_pos)
  have hballU : closedBall ξz ρ ⊆ U := fun u hu ↦ (hballU_ne (hball_sub hu)).1
  have hf3_ball : ∀ u ∈ closedBall ξz ρ, iteratedDeriv (2 * n + 3) f u ≠ 0 :=
    fun u hu ↦ (hballU_ne (hball_sub hu)).2
  have hf_deriv_cont₀ : ContinuousOn (deriv f) (Icc (xz - δ₀) (xz + δ₀)) := by
    have hderiv_on : ContinuousOn (derivWithin f V) V :=
      hfV.continuousOn_derivWithin hV.uniqueDiffOn le_rfl
    have hderiv_V : ContinuousOn (deriv f) V :=
      hderiv_on.congr fun t ht ↦ (derivWithin_of_isOpen hV ht).symm
    exact hderiv_V.mono hsubV₀
  obtain ⟨K, L, hLip, hCont, hBound⟩ :=
    exists_lipschitz_and_bound_rolleODEVectorField hnode₀ hU hfU hballU hf_deriv_cont₀ hf3_ball
  let δ : ℝ := min δ₀ ((ρ : ℝ) / ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos (by exact_mod_cast hρ_pos) (by positivity))
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hIcc_sub : Icc (xz - δ) (xz + δ) ⊆ Icc (xz - δ₀) (xz + δ₀) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨δ, hδ_pos, ρ, L, K, hρ_pos, hnode₀.mono_left hIcc_sub, hIcc_sub.trans hsubV₀,
    hballU, hf3_ball, ?_⟩
  refine
    { lipschitzOnWith := fun t ht ↦ hLip t (hIcc_sub ht)
      continuousOn := fun u hu ↦ (hCont u hu).mono hIcc_sub
      norm_le := fun t ht u hu ↦ hBound t (hIcc_sub ht) u hu
      mul_max_le := ?_ }
  simp only [NNReal.coe_zero, sub_zero]
  have hmax : max (xz + δ - xz) (xz - (xz - δ)) = δ := by
    have h1 : xz + δ - xz = δ := by ring
    have h2 : xz - (xz - δ) = δ := by ring
    simp [h1, h2]
  rw [hmax]
  calc
    (L : ℝ) * δ ≤ (L : ℝ) * ((ρ : ℝ) / ((L : ℝ) + 1)) := by
      gcongr
      exact min_le_right _ _
    _ = ((L : ℝ) / ((L : ℝ) + 1)) * (ρ : ℝ) := by ring
    _ ≤ 1 * (ρ : ℝ) := by
      gcongr
      rw [div_le_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
      linarith
    _ = (ρ : ℝ) := one_mul _

/-- **Grönwall uniqueness for the Rolle initial-value problem:** on any closed interval $[a, b]$
disjoint from the interpolation nodes (with $t_0 \in (a, b)$) and any closed ball
$\overline{B}(u_0, \rho)$ inside an open $C^{2n+4}$ domain $U$ of $f$ on which $f^{(2n+3)}$ is
nonvanishing, any two continuous curves solving the Rolle ODE on $(a, b)$ that remain in
$\overline{B}(u_0, \rho)$ and agree at $t_0$ coincide on all of $[a, b]$. -/
theorem rolle_ode_solution_unique_on_Icc {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {ξ₁ ξ₂ : ℝ → ℝ} {a b t₀ u₀ : ℝ} {ρ : ℝ≥0} {U : Set ℝ}
    (hnode : Disjoint (Icc a b) (Set.range x))
    (ht₀ : t₀ ∈ Ioo a b)
    (hU : IsOpen U) (hfU : ContDiffOn ℝ (2 * n + 4) f U)
    (hballU : closedBall u₀ ρ ⊆ U)
    (hf_deriv_cont : ContinuousOn (deriv f) (Icc a b))
    (hf3_ne : ∀ u ∈ closedBall u₀ ρ, iteratedDeriv (2 * n + 3) f u ≠ 0)
    (hξ₁_cont : ContinuousOn ξ₁ (Icc a b))
    (hξ₁_ode : ∀ t ∈ Ioo a b, HasDerivAt ξ₁ (rolleODEVectorField x f H t (ξ₁ t)) t)
    (hξ₁_mem : ∀ t ∈ Ioo a b, ξ₁ t ∈ closedBall u₀ ρ)
    (hξ₂_cont : ContinuousOn ξ₂ (Icc a b))
    (hξ₂_ode : ∀ t ∈ Ioo a b, HasDerivAt ξ₂ (rolleODEVectorField x f H t (ξ₂ t)) t)
    (hξ₂_mem : ∀ t ∈ Ioo a b, ξ₂ t ∈ closedBall u₀ ρ)
    (hinit : ξ₁ t₀ = ξ₂ t₀) :
    EqOn ξ₁ ξ₂ (Icc a b) := by
  obtain ⟨K, _, hLip, _, _⟩ :=
    exists_lipschitz_and_bound_rolleODEVectorField hnode hU hfU hballU hf_deriv_cont hf3_ne
  exact ODE_solution_unique_of_mem_Icc
    (s := fun _ ↦ closedBall u₀ ρ)
    (fun t ht ↦ hLip t (Ioo_subset_Icc_self ht))
    ht₀ hξ₁_cont hξ₁_ode hξ₁_mem hξ₂_cont hξ₂_ode hξ₂_mem hinit

/-- **Local Picard--Lindelöf existence, uniqueness, and residual reconstruction for the Rolle IVP
(Section 3):** given a non-nodal point $x_z \notin \mathrm{range}(x)$ and an initial value $\xi_z$
satisfying $f^{(2n+3)}(\xi_z) \ne 0$ and the cleared Hermite residual equation
$$(2n+2)!\,(f(x_z) - H(x_z)) = f^{(2n+2)}(\xi_z)\,Q_n(x_z)^2,$$
with $f$ $C^1$ near $x_z$ and $C^{2n+4}$ near $\xi_z$, there exist $\delta > 0$, $\rho > 0$, and a
curve $\xi : \mathbb{R} \to \mathbb{R}$ such that:
1. $\xi(x_z) = \xi_z$ and $\xi([x_z - \delta, x_z + \delta]) \subseteq \overline{B}(\xi_z, \rho)$;
2. $\xi$ solves `HasDerivWithinAt ξ (rolleODEVectorField x f H t (ξ t)) [x_z - δ, x_z + δ] t` for
   all $t \in [x_z - \delta, x_z + \delta]$;
3. `IsHermiteRolleResidual x f H ξ t` holds for all $t \in [x_z - \delta, x_z + \delta]$;
4. Any continuous curve $\tilde{\xi}$ on $[x_z - \delta, x_z + \delta]$ with
   $\tilde{\xi}(x_z) = \xi_z$, mapping $(x_z - \delta, x_z + \delta)$ into
   $\overline{B}(\xi_z, \rho)$ and solving the Rolle ODE on $(x_z - \delta, x_z + \delta)$,
   agrees with $\xi$ throughout $[x_z - \delta, x_z + \delta]$. -/
theorem exists_local_rolle_ode_solution {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {xz ξz : ℝ} {V U : Set ℝ}
    (hxz : xz ∉ Set.range x)
    (hV : IsOpen V) (hxzV : xz ∈ V) (hfV : ContDiffOn ℝ 1 f V)
    (hU : IsOpen U) (hξzU : ξz ∈ U) (hfU : ContDiffOn ℝ (2 * n + 4) f U)
    (hf3 : iteratedDeriv (2 * n + 3) f ξz ≠ 0)
    (hinit_eq : ((2 * n + 2).factorial : ℝ) * (f xz - H.eval xz) =
      iteratedDeriv (2 * n + 2) f ξz * ((nodalPoly x).eval xz) ^ 2) :
    ∃ (δ : ℝ) (_ : 0 < δ) (ρ : ℝ≥0) (_ : 0 < ρ) (ξ : ℝ → ℝ),
      ξ xz = ξz ∧
      MapsTo ξ (Icc (xz - δ) (xz + δ)) (closedBall ξz ρ) ∧
      (∀ t ∈ Icc (xz - δ) (xz + δ),
        HasDerivWithinAt ξ (rolleODEVectorField x f H t (ξ t)) (Icc (xz - δ) (xz + δ)) t) ∧
      (∀ t ∈ Icc (xz - δ) (xz + δ), IsHermiteRolleResidual x f H ξ t) ∧
      (∀ ξ' : ℝ → ℝ,
        ContinuousOn ξ' (Icc (xz - δ) (xz + δ)) →
        (∀ t ∈ Ioo (xz - δ) (xz + δ),
          HasDerivAt ξ' (rolleODEVectorField x f H t (ξ' t)) t) →
        (∀ t ∈ Ioo (xz - δ) (xz + δ), ξ' t ∈ closedBall ξz ρ) →
        ξ' xz = ξz →
        EqOn ξ' ξ (Icc (xz - δ) (xz + δ))) := by
  obtain ⟨δ, hδ, ρ, L, K, hρ, hnode, hsubV, hballU, hf3_ball, hpl⟩ :=
    isPicardLindelof_rolleODEVectorField (H := H) hxz hV hxzV hfV hU hξzU hfU hf3
  obtain ⟨ξ, hξ_xz, hξ_ode⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hξ_cont : ContinuousOn ξ (Icc (xz - δ) (xz + δ)) :=
    fun t ht ↦ (hξ_ode t ht).continuousWithinAt
  have hxz_mem : xz ∈ Icc (xz - δ) (xz + δ) := ⟨by linarith, by linarith⟩
  have hball_nhds : closedBall ξz ρ ∈ 𝓝 (ξ xz) := by
    rw [hξ_xz]
    exact closedBall_mem_nhds ξz (by exact_mod_cast hρ)
  have hpre : ξ ⁻¹' closedBall ξz ρ ∈ 𝓝[Icc (xz - δ) (xz + δ)] xz :=
    (hξ_cont xz hxz_mem).preimage_mem_nhdsWithin hball_nhds
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨ε₃, hε₃_pos, hε₃_sub⟩ := hpre
  let δ₃ : ℝ := min δ (ε₃ / 2)
  have hδ₃_pos : 0 < δ₃ := lt_min hδ (half_pos hε₃_pos)
  have hδ₃_le : δ₃ ≤ δ := min_le_left _ _
  have hIcc₃_sub : Icc (xz - δ₃) (xz + δ₃) ⊆ Icc (xz - δ) (xz + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hmaps₃ : MapsTo ξ (Icc (xz - δ₃) (xz + δ₃)) (closedBall ξz ρ) := by
    intro t ht
    apply hε₃_sub
    refine ⟨?_, hIcc₃_sub ht⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt : δ₃ < ε₃ := (min_le_right _ _).trans_lt (half_lt_self hε₃_pos)
    constructor <;> linarith [ht.1, ht.2]
  have hξ_ode₃ : ∀ t ∈ Icc (xz - δ₃) (xz + δ₃),
      HasDerivWithinAt ξ (rolleODEVectorField x f H t (ξ t)) (Icc (xz - δ₃) (xz + δ₃)) t :=
    fun t ht ↦ (hξ_ode t (hIcc₃_sub ht)).mono hIcc₃_sub
  have hnode₃ : Disjoint (Icc (xz - δ₃) (xz + δ₃)) (Set.range x) := hnode.mono_left hIcc₃_sub
  have hsubV₃ : Icc (xz - δ₃) (xz + δ₃) ⊆ V := hIcc₃_sub.trans hsubV
  have h34_le : ((2 * n + 3 : ℕ) : WithTop ℕ∞) ≤ ((2 * n + 4 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (2 * n + 3)
  have hfU₃ : ContDiffOn ℝ (2 * n + 3) f U := hfU.of_le h34_le
  have hf_cont₃ : ContinuousOn f (Icc (xz - δ₃) (xz + δ₃)) := hfV.continuousOn.mono hsubV₃
  have hf_diff₃ : ∀ t ∈ Ioo (xz - δ₃) (xz + δ₃), DifferentiableAt ℝ f t := fun t ht ↦
    (hfV.contDiffAt (hV.mem_nhds (hsubV₃ (Ioo_subset_Icc_self ht)))).differentiableAt one_ne_zero
  have hinit_res : IsHermiteRolleResidual x f H ξ xz := by
    rw [isHermiteRolleResidual_iff_cleared, hξ_xz]
    exact hinit_eq
  have hres₃ : ∀ t ∈ Icc (xz - δ₃) (xz + δ₃), IsHermiteRolleResidual x f H ξ t :=
    isHermiteRolleResidual_of_ode_ivp_within hnode₃ ⟨by linarith, by linarith⟩
      hU hfU₃ (hmaps₃.mono_right hballU) hf_cont₃ hf_diff₃ hξ_ode₃
      (fun t ht ↦ hf3_ball (ξ t) (hmaps₃ (Ioo_subset_Icc_self ht))) hinit_res
  refine ⟨δ₃, hδ₃_pos, ρ, hρ, ξ, hξ_xz, hmaps₃, hξ_ode₃, hres₃, ?_⟩
  intro ξ' hξ'_cont hξ'_ode hξ'_mem hξ'_xz
  have hf_deriv_cont₃ : ContinuousOn (deriv f) (Icc (xz - δ₃) (xz + δ₃)) := by
    have hderiv_on : ContinuousOn (derivWithin f V) V :=
      hfV.continuousOn_derivWithin hV.uniqueDiffOn le_rfl
    exact (hderiv_on.congr fun t ht ↦ (derivWithin_of_isOpen hV ht).symm).mono hsubV₃
  have hξ_cont₃ : ContinuousOn ξ (Icc (xz - δ₃) (xz + δ₃)) :=
    fun t ht ↦ (hξ_ode₃ t ht).continuousWithinAt
  have hξ_ioo₃ : ∀ t ∈ Ioo (xz - δ₃) (xz + δ₃),
      HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t :=
    fun t ht ↦ (hξ_ode₃ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact rolle_ode_solution_unique_on_Icc hnode₃ ⟨by linarith, by linarith⟩
    hU hfU hballU hf_deriv_cont₃ hf3_ball
    hξ'_cont hξ'_ode hξ'_mem hξ_cont₃ hξ_ioo₃
    (fun t ht ↦ hmaps₃ (Ioo_subset_Icc_self ht)) (hξ'_xz.trans hξ_xz.symm)

end LocalPicardAndUniqueness

section GlobalMonotoneBranch

variable {n : ℕ}

/-- The normalized Hermite interpolation error off the nodes:
$$g(t) = \frac{(2n+2)!\,(f(t) - H(t))}{Q_n(t)^2}.$$
At any non-nodal point $t \notin \mathrm{range}(x)$, `IsHermiteRolleResidual x f H ξ t` holds if
and only if $f^{(2n+2)}(\xi(t)) = \mathrm{normalizedHermiteError}(x, f, H, t)$. -/
noncomputable def normalizedHermiteError (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X])
    (t : ℝ) : ℝ :=
  ((2 * n + 2).factorial : ℝ) * (f t - H.eval t) / ((nodalPoly x).eval t) ^ 2

lemma normalizedHermiteError_def (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (t : ℝ) :
    normalizedHermiteError x f H t =
      ((2 * n + 2).factorial : ℝ) * (f t - H.eval t) / ((nodalPoly x).eval t) ^ 2 := by
  rfl

@[simp, grind =]
lemma normalizedHermiteError_apply (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (H : ℝ[X]) (t : ℝ) :
    normalizedHermiteError x f H t =
      ((2 * n + 2).factorial : ℝ) * (f t - H.eval t) / ((nodalPoly x).eval t) ^ 2 := by
  rfl

/-- Off the interpolation nodes, `IsHermiteRolleResidual x f H ξ t` is equivalent to
$f^{(2n+2)}(\xi(t)) = \mathrm{normalizedHermiteError}(x, f, H, t)$. -/
lemma isHermiteRolleResidual_iff_iteratedDeriv_eq_normalizedHermiteError
    {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]} {ξ : ℝ → ℝ} {t : ℝ}
    (ht : t ∉ Set.range x) :
    IsHermiteRolleResidual x f H ξ t ↔
      iteratedDeriv (2 * n + 2) f (ξ t) = normalizedHermiteError x f H t := by
  have hQ2 : ((nodalPoly x).eval t) ^ 2 ≠ 0 := pow_ne_zero 2 (eval_nodalPoly_ne_zero x ht)
  rw [isHermiteRolleResidual_iff_cleared, normalizedHermiteError_apply, eq_div_iff hQ2, eq_comm]

private lemma continuousAt_inv_of_strictMonoOn_Icc {F ψ : ℝ → ℝ} {α β u : ℝ}
    (hαβ : α < β) (hu : u ∈ Ioo α β)
    (hmono : StrictMonoOn F (Icc α β))
    (hinv : ∀ y ∈ Ioo (F α) (F β), ψ y ∈ Ioo α β ∧ F (ψ y) = y)
    (hψ_u : ψ (F u) = u) :
    ContinuousAt ψ (F u) := by
  have hFu_mem : F u ∈ Ioo (F α) (F β) :=
    ⟨hmono (left_mem_Icc.mpr hαβ.le) (Ioo_subset_Icc_self hu) hu.1,
     hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr hαβ.le) hu.2⟩
  have hmono_ψ : StrictMonoOn ψ (Ioo (F α) (F β)) := by
    intro y₁ hy₁ y₂ hy₂ hylt
    obtain ⟨h₁, heq₁⟩ := hinv y₁ hy₁
    obtain ⟨h₂, heq₂⟩ := hinv y₂ hy₂
    by_contra! hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq₁, ← heq₂, heq] at hylt
      exact lt_irrefl _ hylt
    · have := hmono (Ioo_subset_Icc_self h₂) (Ioo_subset_Icc_self h₁) hlt
      rw [heq₂, heq₁] at this
      exact not_lt_of_gt hylt this
  have hnhds : Ioo (F α) (F β) ∈ 𝓝 (F u) := Ioo_mem_nhds hFu_mem.1 hFu_mem.2
  refine hmono_ψ.continuousAt_of_image_mem_nhds hnhds ?_
  have hsub : Ioo α β ⊆ ψ '' Ioo (F α) (F β) := by
    intro v hv
    have hFv : F v ∈ Ioo (F α) (F β) :=
      ⟨hmono (left_mem_Icc.mpr hαβ.le) (Ioo_subset_Icc_self hv) hv.1,
       hmono (Ioo_subset_Icc_self hv) (right_mem_Icc.mpr hαβ.le) hv.2⟩
    refine ⟨F v, hFv, ?_⟩
    have hv' := (hinv (F v) hFv)
    exact hmono.injOn (Ioo_subset_Icc_self hv'.1) (Ioo_subset_Icc_self hv) hv'.2
  rw [hψ_u]
  exact Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2) hsub

/-- **Global Rolle branch existence, uniqueness, continuity, and ODE differentiability under strict
monotonicity:** suppose $\alpha < \beta$, $f^{(2n+2)}$ is continuous and strictly increasing on
$[\alpha, \beta]$, and $I \subseteq \mathbb{R}$ is a set disjoint from the interpolation nodes
$\mathrm{range}(x)$ such that the normalized Hermite error
$g(t) = (2n+2)!\,(f(t) - H(t)) / Q_n(t)^2$ maps $I$ into
$(f^{(2n+2)}(\alpha), f^{(2n+2)}(\beta))$. Then:
1. For every $t \in I$ there exists a **unique** $u \in [\alpha, \beta]$ satisfying the Hermite
   Rolle residual equation at $t$, and this unique value lies strictly inside $(\alpha, \beta)$;
2. There exists a function $\xi : \mathbb{R} \to \mathbb{R}$ mapping $I$ into $(\alpha, \beta)$
   such that `IsHermiteRolleResidual x f H ξ t` holds for all $t \in I$, $\xi$ is continuous on $I$
   whenever $f$ is continuous on $I$, and at every interior point $t \in \mathrm{interior}(I)$
   where $f$ is differentiable at $t$, $f^{(2n+2)}$ is differentiable at $\xi(t)$, and
   $f^{(2n+3)}(\xi(t)) \ne 0$, $\xi$ is differentiable at $t$ with
   `HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t`. -/
theorem existsUnique_rolle_branch_of_strictMonoOn {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    {H : ℝ[X]} {I : Set ℝ} {α β : ℝ}
    (hαβ : α < β)
    (hnode : Disjoint I (Set.range x))
    (hcont2 : ContinuousOn (iteratedDeriv (2 * n + 2) f) (Icc α β))
    (hmono : StrictMonoOn (iteratedDeriv (2 * n + 2) f) (Icc α β))
    (hrange : ∀ t ∈ I,
      normalizedHermiteError x f H t ∈
        Ioo (iteratedDeriv (2 * n + 2) f α) (iteratedDeriv (2 * n + 2) f β)) :
    (∀ t ∈ I, ∃! u, u ∈ Icc α β ∧
      f t - H.eval t =
        (iteratedDeriv (2 * n + 2) f u / ((2 * n + 2).factorial : ℝ)) *
          ((nodalPoly x).eval t) ^ 2) ∧
    ∃ ξ : ℝ → ℝ,
      MapsTo ξ I (Ioo α β) ∧
      (∀ t ∈ I, IsHermiteRolleResidual x f H ξ t) ∧
      (ContinuousOn f I → ContinuousOn ξ I) ∧
      (∀ t ∈ interior I,
        DifferentiableAt ℝ f t →
        DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) f) (ξ t) →
        iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0 →
        HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t) := by
  classical
  let F := iteratedDeriv (2 * n + 2) f
  let g := normalizedHermiteError x f H
  have himg : F '' Ioo α β = Ioo (F α) (F β) :=
    ContinuousOn.image_Ioo_of_strictMonoOn hαβ.le hcont2 hmono
  have hexists_inv : ∀ y, y ∈ Ioo (F α) (F β) → ∃ u ∈ Ioo α β, F u = y := by
    intro y hy
    rw [← himg] at hy
    rcases hy with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  let ψ : ℝ → ℝ := fun y ↦ if hy : y ∈ Ioo (F α) (F β) then (hexists_inv y hy).choose else α
  have hψ_spec : ∀ y (hy : y ∈ Ioo (F α) (F β)), ψ y ∈ Ioo α β ∧ F (ψ y) = y := by
    intro y hy
    simp only [ψ, dite_eq_left hy]
    exact (hexists_inv y hy).choose_spec
  have hψ_left : ∀ u ∈ Ioo α β, ψ (F u) = u := by
    intro u hu
    have hFu : F u ∈ Ioo (F α) (F β) :=
      ⟨hmono (left_mem_Icc.mpr hαβ.le) (Ioo_subset_Icc_self hu) hu.1,
       hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr hαβ.le) hu.2⟩
    obtain ⟨hψ_mem, hψ_eq⟩ := hψ_spec (F u) hFu
    exact hmono.injOn (Ioo_subset_Icc_self hψ_mem) (Ioo_subset_Icc_self hu) hψ_eq
  refine ⟨?_, ?_⟩
  · intro t ht
    have ht_not_node : t ∉ Set.range x := Disjoint.notMem_of_mem_left hnode ht
    obtain ⟨hu_ioo, hu_eq⟩ := hψ_spec (g t) (hrange t ht)
    refine ⟨ψ (g t), ⟨Ioo_subset_Icc_self hu_ioo, ?_⟩, ?_⟩
    · exact (isHermiteRolleResidual_iff_iteratedDeriv_eq_normalizedHermiteError
        (ξ := fun _ ↦ ψ (g t)) ht_not_node).mpr hu_eq
    · rintro v ⟨hv_icc, hv_eq⟩
      have hv_res : IsHermiteRolleResidual x f H (fun _ ↦ v) t := hv_eq
      have hv_F : F v = g t :=
        (isHermiteRolleResidual_iff_iteratedDeriv_eq_normalizedHermiteError ht_not_node).mp hv_res
      exact hmono.injOn hv_icc (Ioo_subset_Icc_self hu_ioo) (hv_F.trans hu_eq.symm)
  · let ξ : ℝ → ℝ := fun t ↦ ψ (g t)
    have hξ_maps : MapsTo ξ I (Ioo α β) := fun t ht ↦ (hψ_spec (g t) (hrange t ht)).1
    have hξ_res : ∀ t ∈ I, IsHermiteRolleResidual x f H ξ t := by
      intro t ht
      have ht_not_node : t ∉ Set.range x := Disjoint.notMem_of_mem_left hnode ht
      rw [isHermiteRolleResidual_iff_iteratedDeriv_eq_normalizedHermiteError ht_not_node]
      exact (hψ_spec (g t) (hrange t ht)).2
    have hψ_cont_at : ∀ u ∈ Ioo α β, ContinuousAt ψ (F u) := fun u hu ↦
      continuousAt_inv_of_strictMonoOn_Icc hαβ hu hmono hψ_spec (hψ_left u hu)
    refine ⟨ξ, hξ_maps, hξ_res, ?_, ?_⟩
    · intro hf_cont t ht
      have hQ_ne : ∀ s ∈ I, ((nodalPoly x).eval s) ^ 2 ≠ 0 := fun s hs ↦
        pow_ne_zero 2 (eval_nodalPoly_ne_zero x (Disjoint.notMem_of_mem_left hnode hs))
      have hg_cont : ContinuousOn g I :=
        ((hf_cont.sub H.continuous.continuousOn).const_mul _).div
          ((nodalPoly x).continuous.pow 2).continuousOn hQ_ne
      have hu : ξ t ∈ Ioo α β := hξ_maps ht
      have hF_ξ : F (ξ t) = g t := (hψ_spec (g t) (hrange t ht)).2
      have hψ_at_gt : ContinuousAt ψ (g t) := hF_ξ ▸ hψ_cont_at (ξ t) hu
      exact hψ_at_gt.comp_continuousWithinAt (hg_cont t ht)
    · intro t ht_int hf_t hf_ξ hf3
      have ht_I : t ∈ I := interior_subset ht_int
      have hI_nhds : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht_int
      have ht_not_node : t ∉ Set.range x := Disjoint.notMem_of_mem_left hnode ht_I
      have hQ_t : (nodalPoly x).eval t ≠ 0 := eval_nodalPoly_ne_zero x ht_not_node
      have hQ2_t : ((nodalPoly x).eval t) ^ 2 ≠ 0 := pow_ne_zero 2 hQ_t
      have hg_deriv : HasDerivAt g
          ((((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) *
              ((nodalPoly x).eval t) ^ 2 -
            ((2 * n + 2).factorial : ℝ) * (f t - H.eval t) *
              (2 * (nodalPoly x).eval t * (nodalPoly x).derivative.eval t)) /
            (((nodalPoly x).eval t) ^ 2) ^ 2) t :=
        (((hf_t.hasDerivAt.sub (H.hasDerivAt t)).const_mul _).div
          (hasDerivAt_nodalPoly_sq x t) hQ2_t)
      have hu : ξ t ∈ Ioo α β := hξ_maps ht_I
      have hF_ξ : F (ξ t) = g t := (hψ_spec (g t) (hrange t ht_I)).2
      have hψ_at_gt : ContinuousAt ψ (g t) := hF_ξ ▸ hψ_cont_at (ξ t) hu
      have hF_deriv : HasDerivAt F (iteratedDeriv (2 * n + 3) f (ψ (g t))) (ψ (g t)) :=
        hasDerivAt_iteratedDeriv_succ hf_ξ
      have hev_inv : ∀ᶠ y in 𝓝 (g t), F (ψ y) = y := by
        have hopen_nhds : Ioo (F α) (F β) ∈ 𝓝 (g t) :=
          Ioo_mem_nhds (hrange t ht_I).1 (hrange t ht_I).2
        exact Filter.Eventually.mono hopen_nhds fun y hy ↦ (hψ_spec y hy).2
      have hψ_deriv : HasDerivAt ψ (iteratedDeriv (2 * n + 3) f (ξ t))⁻¹ (g t) :=
        HasDerivAt.of_local_left_inverse hψ_at_gt hF_deriv hf3 hev_inv
      have hξ_diff : DifferentiableAt ℝ ξ t :=
        (hψ_deriv.comp t hg_deriv).differentiableAt
      have hev_res : ∀ᶠ s in 𝓝 t, IsHermiteRolleResidual x f H ξ s :=
        Filter.Eventually.mono hI_nhds fun s hs ↦ hξ_res s hs
      have hderiv_val :=
        hasDerivAt_rolle_eq_rolleODEVectorField hf_t hf_ξ hξ_diff.hasDerivAt hev_res hQ_t hf3
      exact hderiv_val ▸ hξ_diff.hasDerivAt

/-- **Global Rolle branch existence, uniqueness, continuity, and ODE differentiability under strict
antitonicity:** dual of `existsUnique_rolle_branch_of_strictMonoOn` when $f^{(2n+2)}$ is continuous
and strictly decreasing on $[\alpha, \beta]$ (as in Section 4 of `arXiv:2303.04882` on intervals
where $f^{(5)} < 0$). -/
theorem existsUnique_rolle_branch_of_strictAntiOn {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    {H : ℝ[X]} {I : Set ℝ} {α β : ℝ}
    (hαβ : α < β)
    (hnode : Disjoint I (Set.range x))
    (hcont2 : ContinuousOn (iteratedDeriv (2 * n + 2) f) (Icc α β))
    (hanti : StrictAntiOn (iteratedDeriv (2 * n + 2) f) (Icc α β))
    (hrange : ∀ t ∈ I,
      normalizedHermiteError x f H t ∈
        Ioo (iteratedDeriv (2 * n + 2) f β) (iteratedDeriv (2 * n + 2) f α)) :
    (∀ t ∈ I, ∃! u, u ∈ Icc α β ∧
      f t - H.eval t =
        (iteratedDeriv (2 * n + 2) f u / ((2 * n + 2).factorial : ℝ)) *
          ((nodalPoly x).eval t) ^ 2) ∧
    ∃ ξ : ℝ → ℝ,
      MapsTo ξ I (Ioo α β) ∧
      (∀ t ∈ I, IsHermiteRolleResidual x f H ξ t) ∧
      (ContinuousOn f I → ContinuousOn ξ I) ∧
      (∀ t ∈ interior I,
        DifferentiableAt ℝ f t →
        DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) f) (ξ t) →
        iteratedDeriv (2 * n + 3) f (ξ t) ≠ 0 →
        HasDerivAt ξ (rolleODEVectorField x f H t (ξ t)) t) := by
  have hiter_neg : ∀ m, iteratedDeriv m (fun s ↦ -f s) = fun s ↦ -iteratedDeriv m f s := by
    intro m
    ext s
    exact iteratedDeriv_neg m f s
  have hcont2' : ContinuousOn (iteratedDeriv (2 * n + 2) (fun s ↦ -f s)) (Icc α β) := by
    rw [hiter_neg]
    exact hcont2.neg
  have hmono' : StrictMonoOn (iteratedDeriv (2 * n + 2) (fun s ↦ -f s)) (Icc α β) := by
    rw [hiter_neg]
    exact hanti.neg
  have hnorm_neg : ∀ t,
      normalizedHermiteError x (fun s ↦ -f s) (-H) t = -normalizedHermiteError x f H t := by
    intro t
    simp only [normalizedHermiteError_apply, eval_neg]
    ring
  have hrange' : ∀ t ∈ I,
      normalizedHermiteError x (fun s ↦ -f s) (-H) t ∈
        Ioo (iteratedDeriv (2 * n + 2) (fun s ↦ -f s) α)
          (iteratedDeriv (2 * n + 2) (fun s ↦ -f s) β) := by
    intro t ht
    rw [hnorm_neg, hiter_neg]
    exact ⟨neg_lt_neg (hrange t ht).2, neg_lt_neg (hrange t ht).1⟩
  obtain ⟨huniq', ξ, hξ_maps, hξ_res', hξ_cont', hξ_deriv'⟩ :=
    existsUnique_rolle_branch_of_strictMonoOn (H := -H) hαβ hnode hcont2' hmono' hrange'
  have hres_iff : ∀ (ζ : ℝ → ℝ) (t : ℝ),
      IsHermiteRolleResidual x (fun s ↦ -f s) (-H) ζ t ↔ IsHermiteRolleResidual x f H ζ t := by
    intro ζ t
    simp only [isHermiteRolleResidual_iff, hiter_neg, eval_neg]
    constructor <;> intro h <;> linear_combination -h
  have hvec_eq : ∀ t u,
      rolleODEVectorField x (fun s ↦ -f s) (-H) t u = rolleODEVectorField x f H t u := by
    intro t u
    simp only [rolleODEVectorField_apply, hiter_neg, derivative_neg, eval_neg]
    have hderiv_neg : deriv (fun s ↦ -f s) t = -deriv f t := deriv.neg
    rw [hderiv_neg]
    have hnum :
        ((2 * n + 2).factorial : ℝ) * (-deriv f t - -H.derivative.eval t) -
            2 * -iteratedDeriv (2 * n + 2) f u * (nodalPoly x).eval t *
              (nodalPoly x).derivative.eval t =
          -(((2 * n + 2).factorial : ℝ) * (deriv f t - H.derivative.eval t) -
              2 * iteratedDeriv (2 * n + 2) f u * (nodalPoly x).eval t *
                (nodalPoly x).derivative.eval t) := by ring
    have hden :
        ((nodalPoly x).eval t) ^ 2 * -iteratedDeriv (2 * n + 3) f u =
          -(((nodalPoly x).eval t) ^ 2 * iteratedDeriv (2 * n + 3) f u) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  refine ⟨?_, ξ, hξ_maps, fun t ht ↦ (hres_iff ξ t).mp (hξ_res' t ht),
    fun hf_cont ↦ hξ_cont' hf_cont.neg, ?_⟩
  · intro t ht
    obtain ⟨u, ⟨hu_mem, hu_eq⟩, hu_uniq⟩ := huniq' t ht
    refine ⟨u, ⟨hu_mem, ?_⟩, ?_⟩
    · simp only [hiter_neg, eval_neg] at hu_eq
      linear_combination -hu_eq
    · rintro v ⟨hv_mem, hv_eq⟩
      apply hu_uniq v ⟨hv_mem, ?_⟩
      simp only [hiter_neg, eval_neg]
      linear_combination -hv_eq
  · intro t ht_int hf_t hf_ξ hf3
    have hf_t' : DifferentiableAt ℝ (fun s ↦ -f s) t := hf_t.neg
    have hf_ξ' : DifferentiableAt ℝ (iteratedDeriv (2 * n + 2) (fun s ↦ -f s)) (ξ t) := by
      rw [hiter_neg]
      exact hf_ξ.neg
    have hf3' : iteratedDeriv (2 * n + 3) (fun s ↦ -f s) (ξ t) ≠ 0 := by
      rw [hiter_neg]
      exact neg_ne_zero.mpr hf3
    have hd := hξ_deriv' t ht_int hf_t' hf_ξ' hf3'
    rwa [hvec_eq] at hd

end GlobalMonotoneBranch

section ErrorPolynomialAugmentation

variable {n : ℕ}

/-- The Section 5 augmented error term associated with an approximation $H_\xi : \mathbb{R} \to
\mathbb{R}$ (such as a least-squares polynomial or clamped cubic spline) to
$t \mapsto f^{(2n+2)}(\xi(t))$:
$$E(t) = \frac{H_\xi(t)}{(2n+2)!}\,Q_n(t)^2.$$ -/
noncomputable def augmentedErrorTerm (x : Fin (n + 1) → ℝ) (Hξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Hξ t / ((2 * n + 2).factorial : ℝ)) * ((nodalPoly x).eval t) ^ 2

lemma augmentedErrorTerm_def (x : Fin (n + 1) → ℝ) (Hξ : ℝ → ℝ) (t : ℝ) :
    augmentedErrorTerm x Hξ t =
      (Hξ t / ((2 * n + 2).factorial : ℝ)) * ((nodalPoly x).eval t) ^ 2 := by
  rfl

@[simp, grind =]
lemma augmentedErrorTerm_apply (x : Fin (n + 1) → ℝ) (Hξ : ℝ → ℝ) (t : ℝ) :
    augmentedErrorTerm x Hξ t =
      (Hξ t / ((2 * n + 2).factorial : ℝ)) * ((nodalPoly x).eval t) ^ 2 := by
  rfl

lemma augmentedErrorTerm_at_node (x : Fin (n + 1) → ℝ) (Hξ : ℝ → ℝ) (k : Fin (n + 1)) :
    augmentedErrorTerm x Hξ (x k) = 0 := by
  rw [augmentedErrorTerm_apply, eval_nodalPoly_at_node]
  ring

/-- Derivative of `augmentedErrorTerm` at any point $t$ where $H_\xi$ has derivative $H_\xi'$:
$$E'(t) = \frac{H_\xi'}{(2n+2)!}\,Q_n(t)^2 +
  \frac{H_\xi(t)}{(2n+2)!}\,(2 Q_n(t) Q_n'(t)).$$ -/
theorem hasDerivAt_augmentedErrorTerm {x : Fin (n + 1) → ℝ} {Hξ : ℝ → ℝ} {t Hξ' : ℝ}
    (hHξ : HasDerivAt Hξ Hξ' t) :
    HasDerivAt (augmentedErrorTerm x Hξ)
      ((Hξ' / ((2 * n + 2).factorial : ℝ)) * ((nodalPoly x).eval t) ^ 2 +
        (Hξ t / ((2 * n + 2).factorial : ℝ)) *
          (2 * (nodalPoly x).eval t * (nodalPoly x).derivative.eval t)) t := by
  exact (hHξ.div_const ((2 * n + 2).factorial : ℝ)).mul (hasDerivAt_nodalPoly_sq x t)

/-- At every interpolation node $x_k$, the derivative of `augmentedErrorTerm` vanishes whenever
$H_\xi$ is differentiable at $x_k$. -/
theorem hasDerivAt_augmentedErrorTerm_at_node {x : Fin (n + 1) → ℝ} {Hξ : ℝ → ℝ}
    (k : Fin (n + 1)) (hHξ : DifferentiableAt ℝ Hξ (x k)) :
    HasDerivAt (augmentedErrorTerm x Hξ) 0 (x k) := by
  have h := hasDerivAt_augmentedErrorTerm (x := x) hHξ.hasDerivAt
  have h0 :
      (deriv Hξ (x k) / ((2 * n + 2).factorial : ℝ)) * ((nodalPoly x).eval (x k)) ^ 2 +
        (Hξ (x k) / ((2 * n + 2).factorial : ℝ)) *
          (2 * (nodalPoly x).eval (x k) * (nodalPoly x).derivative.eval (x k)) = 0 := by
    rw [eval_nodalPoly_at_node]
    ring
  rwa [h0] at h

/-- **Invariance of Hermite function-value interpolation under error augmentation (Section 5.1):**
if $H(x_k) = f(x_k)$, then $H(x_k) + E(x_k) = f(x_k)$ for any function $H_\xi : \mathbb{R} \to
\mathbb{R}$. -/
theorem hermite_augmented_interp_eq {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    (Hξ : ℝ → ℝ) (k : Fin (n + 1)) (hH : H.eval (x k) = f (x k)) :
    H.eval (x k) + augmentedErrorTerm x Hξ (x k) = f (x k) := by
  rw [augmentedErrorTerm_at_node, add_zero, hH]

/-- **Invariance of Hermite derivative interpolation under error augmentation (Section 5.1):**
if $H'(x_k) = f'(x_k)$ and $H_\xi$ is differentiable at $x_k$, then $t \mapsto H(t) + E(t)$ has
derivative $f'(x_k)$ at $x_k$. -/
theorem hermite_augmented_deriv_eq {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {Hξ : ℝ → ℝ} (k : Fin (n + 1))
    (hH' : H.derivative.eval (x k) = deriv f (x k))
    (hHξ : DifferentiableAt ℝ Hξ (x k)) :
    HasDerivAt (fun t ↦ H.eval t + augmentedErrorTerm x Hξ t) (deriv f (x k)) (x k) := by
  have h := (H.hasDerivAt (x k)).add (hasDerivAt_augmentedErrorTerm_at_node (x := x) k hHξ)
  rw [hH', add_zero] at h
  exact h

/-- `deriv` form of `hermite_augmented_deriv_eq` at an interpolation node $x_k$. -/
theorem deriv_hermite_augmented_at_node {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {Hξ : ℝ → ℝ} (k : Fin (n + 1))
    (hH' : H.derivative.eval (x k) = deriv f (x k))
    (hHξ : DifferentiableAt ℝ Hξ (x k)) :
    deriv (fun t ↦ H.eval t + augmentedErrorTerm x Hξ t) (x k) = deriv f (x k) :=
  (hermite_augmented_deriv_eq k hH' hHξ).deriv

/-- **Exact pointwise error factorization for the augmented approximation (Section 5.1):**
whenever `IsHermiteRolleResidual x f H ξ t` holds, the error of the augmented approximation
$H(t) + E(t)$ equals
$$|f(t) - (H(t) + E(t))| = \frac{Q_n(t)^2}{(2n+2)!}\,|f^{(2n+2)}(\xi(t)) - H_\xi(t)|.$$ -/
theorem abs_sub_hermite_augmented_eq {x : Fin (n + 1) → ℝ} {f : ℝ → ℝ} {H : ℝ[X]}
    {ξ Hξ : ℝ → ℝ} {t : ℝ}
    (hres : IsHermiteRolleResidual x f H ξ t) :
    |f t - (H.eval t + augmentedErrorTerm x Hξ t)| =
      (((nodalPoly x).eval t) ^ 2 / ((2 * n + 2).factorial : ℝ)) *
        |iteratedDeriv (2 * n + 2) f (ξ t) - Hξ t| := by
  have hdiff :
      f t - (H.eval t + augmentedErrorTerm x Hξ t) =
        (((nodalPoly x).eval t) ^ 2 / ((2 * n + 2).factorial : ℝ)) *
          (iteratedDeriv (2 * n + 2) f (ξ t) - Hξ t) := by
    calc
      f t - (H.eval t + augmentedErrorTerm x Hξ t)
          = (f t - H.eval t) - augmentedErrorTerm x Hξ t := by ring
      _ = (iteratedDeriv (2 * n + 2) f (ξ t) / ((2 * n + 2).factorial : ℝ)) *
            ((nodalPoly x).eval t) ^ 2 -
          (Hξ t / ((2 * n + 2).factorial : ℝ)) * ((nodalPoly x).eval t) ^ 2 := by
            rw [(isHermiteRolleResidual_iff x f H ξ t).mp hres, augmentedErrorTerm_apply]
      _ = (((nodalPoly x).eval t) ^ 2 / ((2 * n + 2).factorial : ℝ)) *
            (iteratedDeriv (2 * n + 2) f (ξ t) - Hξ t) := by ring
  have hnonneg : 0 ≤ ((nodalPoly x).eval t) ^ 2 / ((2 * n + 2).factorial : ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [hdiff, abs_mul, abs_of_nonneg hnonneg]

/-- The polynomial error term $E(X) = \frac{1}{(2n+2)!}\,P_\xi(X)\,Q_n(X)^2 \in \mathbb{R}[X]$
obtained when $H_\xi(t) = P_\xi(t)$ is a polynomial. -/
noncomputable def augmentedErrorPoly (x : Fin (n + 1) → ℝ) (Pξ : ℝ[X]) : ℝ[X] :=
  Polynomial.C (((2 * n + 2).factorial : ℝ)⁻¹) * Pξ * (nodalPoly x) ^ 2

lemma augmentedErrorPoly_def (x : Fin (n + 1) → ℝ) (Pξ : ℝ[X]) :
    augmentedErrorPoly x Pξ =
      Polynomial.C (((2 * n + 2).factorial : ℝ)⁻¹) * Pξ * (nodalPoly x) ^ 2 := by
  rfl

@[simp, grind =]
lemma eval_augmentedErrorPoly (x : Fin (n + 1) → ℝ) (Pξ : ℝ[X]) (t : ℝ) :
    (augmentedErrorPoly x Pξ).eval t = augmentedErrorTerm x (fun s ↦ Pξ.eval s) t := by
  simp only [augmentedErrorPoly_def, augmentedErrorTerm_apply, eval_mul, eval_C, eval_pow,
    div_eq_mul_inv]
  ring

/-- **Exact degree identity for nonzero polynomial error augmentation (Section 5.1):** if
$P_\xi \ne 0$, then $\deg(E) = 2n + 2 + \deg(P_\xi)$ (so for $n = 1$, $\deg(E) = 4 + \deg(P_\xi)$).
-/
theorem natDegree_augmentedErrorPoly_eq (x : Fin (n + 1) → ℝ) {Pξ : ℝ[X]} (hPξ : Pξ ≠ 0) :
    (augmentedErrorPoly x Pξ).natDegree = 2 * n + 2 + Pξ.natDegree := by
  have hfac_inv : (((2 * n + 2).factorial : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hC_ne : Polynomial.C (((2 * n + 2).factorial : ℝ)⁻¹) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hfac_inv
  have hCP_ne : Polynomial.C (((2 * n + 2).factorial : ℝ)⁻¹) * Pξ ≠ 0 :=
    mul_ne_zero hC_ne hPξ
  have hQ2_ne : (nodalPoly x) ^ 2 ≠ 0 := pow_ne_zero 2 (nodalPoly_ne_zero x)
  rw [augmentedErrorPoly_def, Polynomial.natDegree_mul hCP_ne hQ2_ne,
    Polynomial.natDegree_mul hC_ne hPξ, Polynomial.natDegree_C, zero_add,
    Polynomial.natDegree_pow, natDegree_nodalPoly]
  omega

/-- **Degree upper bound for polynomial error augmentation (Section 5.1):** if
$\deg(P_\xi) \le d$, then $\deg(E) \le 2n + 2 + d$. -/
theorem natDegree_augmentedErrorPoly_le (x : Fin (n + 1) → ℝ) {Pξ : ℝ[X]} {d : ℕ}
    (hdeg : Pξ.natDegree ≤ d) :
    (augmentedErrorPoly x Pξ).natDegree ≤ 2 * n + 2 + d := by
  by_cases hPξ : Pξ = 0
  · subst hPξ
    simp [augmentedErrorPoly_def]
  · rw [natDegree_augmentedErrorPoly_eq x hPξ]
    omega

/-- **Degree upper bound for the augmented Hermite polynomial $H + E$ (Section 5.1):** if
$\deg(P_\xi) \le d$, then $\deg(H + E) \le \max(\deg(H),\,2n + 2 + d)$. -/
theorem natDegree_add_augmentedErrorPoly_le (x : Fin (n + 1) → ℝ) (H : ℝ[X]) {Pξ : ℝ[X]} {d : ℕ}
    (hdeg : Pξ.natDegree ≤ d) :
    (H + augmentedErrorPoly x Pξ).natDegree ≤ max H.natDegree (2 * n + 2 + d) :=
  (Polynomial.natDegree_add_le H _).trans
    (max_le_max le_rfl (natDegree_augmentedErrorPoly_le x hdeg))

end ErrorPolynomialAugmentation

end Papers.arxiv_2303_04882
