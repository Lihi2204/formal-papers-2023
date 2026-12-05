module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_00701.InertialAveraging

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Open-Loop Nesterov-Type Specializations and Quadratic Witnesses

Open-loop Nesterov-type specializations ($\alpha > 3$) and explicit quadratic intended-domain
witnesses for the time-scaled damped inertial gradient system `IsInertialTimeScaled` defined in
`Papers/arxiv_2301_00701/InertialAveraging.lean`.

## Main declarations

- `Papers.arxiv_2301_00701.isInertialTimeScaled_openLoop_iff`: exact equivalence between
  `IsInertialTimeScaled` with $\gamma = (\alpha - 1)/2$ and $\tau(t) = t^2 / (2(\alpha - 1))$
  and the unit-gradient-coefficient open-loop Nesterov-type ODE with implicit Hessian-driven
  damping.
- `Papers.arxiv_2301_00701.openLoop_implicitHessian_convergence`: $o(t^{-2})$ objective value
  decay and weak convergence to a global minimizer for $\tau(t) = t^2 / (2(\alpha - 1))$ when
  $\alpha > 3$ and $t_0 > 0$.
- `Papers.arxiv_2301_00701.isInertialTimeScaled_openLoop_quarter_iff`: exact equivalence between
  `IsInertialTimeScaled` with $\gamma = (\alpha - 1)/2$ and $\tau(t) = t^2 / 4$ and the
  open-loop Nesterov-type ODE with gradient coefficient $(\alpha - 1)/2$.
- `Papers.arxiv_2301_00701.openLoop_quarter_implicitHessian_convergence`: $o(t^{-2})$ objective
  value decay and weak convergence to a global minimizer for $\tau(t) = t^2 / 4$ when $\alpha > 3$
  and $t_0 > 0$.
- `Papers.arxiv_2301_00701.isInertialTimeScaled_half_norm_sq_exp_gamma_two`: concrete quadratic
  intended-domain witness for $f(x) = \frac{1}{2}\|x\|^2$, $\tau(t) = t$, and $\gamma = 2 > 1$.
- `Papers.arxiv_2301_00701.isInertialTimeScaled_half_norm_sq_exp_gamma_one`: concrete quadratic
  intended-domain witness for $f(x) = \frac{1}{2}\|x\|^2$, $\tau(t) = t$, and $\gamma = 1$.

## Source correspondence

Anchored to `ABN-closed-loop-january-2-2023.tex`
(`arXiv:2301.00701v1`):

- Open-loop Nesterov-type remarks (lines 385–395 and Section 3.1 remark):
  `isInertialTimeScaled_openLoop_iff`, `openLoop_implicitHessian_convergence`,
  `isInertialTimeScaled_openLoop_quarter_iff`, `openLoop_quarter_implicitHessian_convergence`.
- Non-vacuity quadratic witnesses for `IsInertialTimeScaled` ($\gamma = 2$ and $\gamma = 1$):
  `isInertialTimeScaled_half_norm_sq_exp_gamma_two`,
  `isInertialTimeScaled_half_norm_sq_exp_gamma_one`.
-/

public section

namespace Papers.arxiv_2301_00701

open Asymptotics Filter Set Topology
open scoped InnerProductSpace

section OpenLoopAndWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Open-loop Nesterov-type specializations ($\alpha > 3$) -/

/-- Exact equivalence between `IsInertialTimeScaled` with $\gamma = (\alpha - 1)/2$ and
$\tau(t) = t^2 / (2(\alpha - 1))$ and the open-loop Nesterov-type ODE with implicit
Hessian-driven damping:
$$\ddot{x}(t) + \frac{\alpha}{t}\dot{x}(t) +
  \nabla f\!\left(x(t) + \frac{t}{\alpha - 1}\dot{x}(t)\right) = 0.$$ -/
theorem isInertialTimeScaled_openLoop_iff {f : H → ℝ} {α t₀ : ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) :
    IsInertialTimeScaled f ((α - 1) / 2)
      (fun t ↦ t ^ 2 / (2 * (α - 1))) (fun t ↦ t / (α - 1)) (fun _ ↦ 1 / (α - 1))
      t₀ x x' x'' ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, x'' t + (α / t) • x' t +
        gradient f (x t + (t / (α - 1)) • x' t) = 0) := by
  have hα1 : α - 1 ≠ 0 := by linarith
  simp only [isInertialTimeScaled_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
  have hc1 :
      ((1 + (α - 1) / 2) * (t / (α - 1)) ^ 2 - t ^ 2 / (2 * (α - 1)) * (1 / (α - 1))) /
        (t ^ 2 / (2 * (α - 1)) * (t / (α - 1))) = α / t := by
    field_simp [hα1, ht_ne]
    ring
  have hc2 : (α - 1) / 2 * (t / (α - 1)) ^ 2 / (t ^ 2 / (2 * (α - 1))) = 1 := by
    field_simp [hα1, ht_ne]
  have hc3 : 1 / ((α - 1) / 2) * (t ^ 2 / (2 * (α - 1)) / (t / (α - 1))) = t / (α - 1) := by
    field_simp [hα1, ht_ne]
  rw [hc1, hc2, one_smul, hc3]

/-- Open-loop Nesterov-type convergence theorem ($\alpha > 3$, $t_0 > 0$): every solution $x$ of
$$\ddot{x}(t) + \frac{\alpha}{t}\dot{x}(t) +
  \nabla f\!\left(x(t) + \frac{t}{\alpha - 1}\dot{x}(t)\right) = 0$$
on $[t_0, +\infty)$ for an admissible objective $f$ satisfies $f(x(t)) - \inf_H f = o(t^{-2})$
and converges weakly as $t \to +\infty$ to a global minimizer $x^* \in \mathrm{argmin}_H f$. -/
theorem openLoop_implicitHessian_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {α t₀ : ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α)
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t)
    (hx_eq : ∀ t ≥ t₀, x'' t + (α / t) • x' t +
      gradient f (x t + (t / (α - 1)) • x' t) = 0) :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ 2)⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hα1_pos : 0 < α - 1 := by linarith
  have hγ : 1 < (α - 1) / 2 := by linarith
  let τ : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (α - 1))
  let τ' : ℝ → ℝ := fun t ↦ t / (α - 1)
  let τ'' : ℝ → ℝ := fun _ ↦ 1 / (α - 1)
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun t ht ↦
    div_pos (sq_pos_of_pos (ht₀.trans_le ht)) (by linarith)
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun t ht ↦
    div_pos (ht₀.trans_le ht) hα1_pos
  have hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t := by
    intro t _
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hdiv := hsq.div_const (2 * (α - 1))
    convert hdiv.hasDerivWithinAt using 1
    dsimp only [τ']
    field_simp [hα1_pos.ne']
  have hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t := by
    intro t _
    exact ((hasDerivAt_id t).div_const (α - 1)).hasDerivWithinAt
  have hτ_div : Tendsto τ atTop atTop := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa only [τ, div_eq_mul_inv, mul_comm] using
      hsq.const_mul_atTop (inv_pos.mpr (by linarith : 0 < 2 * (α - 1)))
  have hx_its : IsInertialTimeScaled f ((α - 1) / 2) τ τ' τ'' t₀ x x' x'' :=
    (isInertialTimeScaled_openLoop_iff ht₀ hα).mpr ⟨hx_deriv, hx'_deriv, hx_eq⟩
  obtain ⟨hrate, xStar, hxStar, hweak⟩ :=
    inertialTimeScaled_convergence hf hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hτ_div hx_its
  refine ⟨?_, xStar, hxStar, hweak⟩
  have hconst : (fun t ↦ (τ t)⁻¹) = (fun t ↦ (2 * (α - 1)) * (t ^ 2)⁻¹) := by
    ext t
    dsimp only [τ]
    rw [inv_div]
    ring
  rw [hconst] at hrate
  exact hrate.of_const_mul_right

/-- Exact equivalence between `IsInertialTimeScaled` with $\gamma = (\alpha - 1)/2$ and the
open-loop quadratic time scale $\tau(t) = t^2 / 4$ (corresponding to $p = 1$, $q = 2$):
$$\ddot{x}(t) + \frac{\alpha}{t}\dot{x}(t) +
  \frac{\alpha - 1}{2}\nabla f\!\left(x(t) + \frac{t}{\alpha - 1}\dot{x}(t)\right) = 0.$$ -/
theorem isInertialTimeScaled_openLoop_quarter_iff {f : H → ℝ} {α t₀ : ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) :
    IsInertialTimeScaled f ((α - 1) / 2)
      (fun t ↦ t ^ 2 / 4) (fun t ↦ t / 2) (fun _ ↦ 1 / 2) t₀ x x' x'' ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
      (∀ t ≥ t₀, x'' t + (α / t) • x' t +
        ((α - 1) / 2) • gradient f (x t + (t / (α - 1)) • x' t) = 0) := by
  have hα1 : α - 1 ≠ 0 := by linarith
  simp only [isInertialTimeScaled_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
  have hc1 :
      ((1 + (α - 1) / 2) * (t / 2) ^ 2 - t ^ 2 / 4 * (1 / 2)) / (t ^ 2 / 4 * (t / 2)) = α / t := by
    field_simp [ht_ne]
    ring
  have hc2 : (α - 1) / 2 * (t / 2) ^ 2 / (t ^ 2 / 4) = (α - 1) / 2 := by
    field_simp [ht_ne]
    norm_num
  have hc3 : 1 / ((α - 1) / 2) * (t ^ 2 / 4 / (t / 2)) = t / (α - 1) := by
    field_simp [hα1, ht_ne]
    norm_num
  rw [hc1, hc2, hc3]

/-- Open-loop convergence theorem for $\tau(t) = t^2 / 4$ ($\alpha > 3$, $t_0 > 0$): every
solution $x$ of
$$\ddot{x}(t) + \frac{\alpha}{t}\dot{x}(t) +
  \frac{\alpha - 1}{2}\nabla f\!\left(x(t) + \frac{t}{\alpha - 1}\dot{x}(t)\right) = 0$$
on $[t_0, +\infty)$ for an admissible objective $f$ satisfies $f(x(t)) - \inf_H f = o(t^{-2})$
and converges weakly as $t \to +\infty$ to a global minimizer $x^* \in \mathrm{argmin}_H f$. -/
theorem openLoop_quarter_implicitHessian_convergence {f : H → ℝ} (hf : IsAdmissibleObjective f)
    {α t₀ : ℝ} {x x' x'' : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α)
    (hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t)
    (hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t)
    (hx_eq : ∀ t ≥ t₀, x'' t + (α / t) • x' t +
      ((α - 1) / 2) • gradient f (x t + (t / (α - 1)) • x' t) = 0) :
    (fun t ↦ f (x t) - ⨅ z, f z) =o[atTop] (fun t ↦ (t ^ 2)⁻¹) ∧
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hγ : 1 < (α - 1) / 2 := by linarith
  let τ : ℝ → ℝ := fun t ↦ t ^ 2 / 4
  let τ' : ℝ → ℝ := fun t ↦ t / 2
  let τ'' : ℝ → ℝ := fun _ ↦ 1 / 2
  have hτ_pos : ∀ t ≥ t₀, 0 < τ t := fun t ht ↦
    div_pos (sq_pos_of_pos (ht₀.trans_le ht)) (by norm_num)
  have hτ'_pos : ∀ t ≥ t₀, 0 < τ' t := fun t ht ↦
    div_pos (ht₀.trans_le ht) (by norm_num)
  have hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t := by
    intro t _
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    convert (hsq.div_const 4).hasDerivWithinAt using 1
    dsimp only [τ']
    ring
  have hτ'_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ' (τ'' t) (Set.Ici t₀) t := fun t _ ↦
    ((hasDerivAt_id t).div_const 2).hasDerivWithinAt
  have hτ_div : Tendsto τ atTop atTop := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa only [τ, div_eq_mul_inv, mul_comm] using
      hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 4⁻¹)
  have hx_its : IsInertialTimeScaled f ((α - 1) / 2) τ τ' τ'' t₀ x x' x'' :=
    (isInertialTimeScaled_openLoop_quarter_iff ht₀ hα).mpr ⟨hx_deriv, hx'_deriv, hx_eq⟩
  obtain ⟨hrate, xStar, hxStar, hweak⟩ :=
    inertialTimeScaled_convergence hf hγ hτ_pos hτ'_pos hτ_deriv hτ'_deriv hτ_div hx_its
  refine ⟨?_, xStar, hxStar, hweak⟩
  have hconst : (fun t ↦ (τ t)⁻¹) = (fun t ↦ 4 * (t ^ 2)⁻¹) := by
    ext t
    dsimp only [τ]
    rw [inv_div]
    ring
  rw [hconst] at hrate
  exact hrate.of_const_mul_right

/-! ### Concrete intended-domain witnesses -/

/-- Intended-domain witness for $\gamma = 2 > 1$: for $f(x) = \frac{1}{2}\|x\|^2$, $\tau(t) = t$,
and $t_0 > 0$, the explicit trajectory
$x(t) = -\frac{2(t + 1)}{t^2} e^{-t} z_0$ solves `IsInertialTimeScaled`. -/
theorem isInertialTimeScaled_half_norm_sq_exp_gamma_two {t₀ : ℝ} (ht₀ : 0 < t₀) (z₀ : H) :
    IsInertialTimeScaled (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 2
      (fun t ↦ t) (fun _ ↦ 1) (fun _ ↦ 0) t₀
      (fun t ↦ (-2 * (t + 1) / t ^ 2 * Real.exp (-t)) • z₀)
      (fun t ↦ (2 * (t ^ 2 + 2 * t + 2) / t ^ 3 * Real.exp (-t)) • z₀)
      (fun t ↦ (-2 * (t ^ 3 + 3 * t ^ 2 + 6 * t + 6) / t ^ 4 * Real.exp (-t)) • z₀) := by
  have hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt
      (fun u ↦ (-2 * (u + 1) / u ^ 2 * Real.exp (-u)) • z₀)
      ((2 * (t ^ 2 + 2 * t + 2) / t ^ 3 * Real.exp (-t)) • z₀) (Set.Ici t₀) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ -2 * (u + 1)) (-2) t := by
      simpa using ((hasDerivAt_id t).add_const 1).const_mul (-2)
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hfrac := hnum.fun_div hden (pow_ne_zero 2 ht_ne)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hprod := hfrac.fun_mul hexp
    have hderiv_eq :
        (-2 * t ^ 2 - -2 * (t + 1) * (2 * t)) / (t ^ 2) ^ 2 * Real.exp (-t) +
          -2 * (t + 1) / t ^ 2 * -Real.exp (-t) =
        2 * (t ^ 2 + 2 * t + 2) / t ^ 3 * Real.exp (-t) := by
      field_simp [ht_ne]
      ring
    exact ((hprod.congr_deriv hderiv_eq).smul_const z₀).hasDerivWithinAt
  have hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt
      (fun u ↦ (2 * (u ^ 2 + 2 * u + 2) / u ^ 3 * Real.exp (-u)) • z₀)
      ((-2 * (t ^ 3 + 3 * t ^ 2 + 6 * t + 6) / t ^ 4 * Real.exp (-t)) • z₀) (Set.Ici t₀) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * (u ^ 2 + 2 * u + 2)) (2 * (2 * t + 2)) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      simpa using ((hsq.fun_add hlin).add_const 2).const_mul 2
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hfrac := hnum.fun_div hden (pow_ne_zero 3 ht_ne)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hprod := hfrac.fun_mul hexp
    have hderiv_eq :
        (2 * (2 * t + 2) * t ^ 3 - 2 * (t ^ 2 + 2 * t + 2) * (3 * t ^ 2)) / (t ^ 3) ^ 2 *
            Real.exp (-t) +
          2 * (t ^ 2 + 2 * t + 2) / t ^ 3 * -Real.exp (-t) =
        -2 * (t ^ 3 + 3 * t ^ 2 + 6 * t + 6) / t ^ 4 * Real.exp (-t) := by
      field_simp [ht_ne]
      ring
    exact ((hprod.congr_deriv hderiv_eq).smul_const z₀).hasDerivWithinAt
  rw [isInertialTimeScaled_iff_auxTraj (by norm_num) (fun t ht ↦ ht₀.trans_le ht)
    (fun _ _ ↦ zero_lt_one) (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) hx_deriv hx'_deriv]
  intro t ht
  have hy_eq : ∀ u ≥ t₀, inertialAuxTraj 2 (fun r ↦ r) (fun _ ↦ 1)
      (fun r ↦ (-2 * (r + 1) / r ^ 2 * Real.exp (-r)) • z₀)
      (fun r ↦ (2 * (r ^ 2 + 2 * r + 2) / r ^ 3 * Real.exp (-r)) • z₀) u =
      Real.exp (-u) • z₀ := by
    intro u hu
    have hu_ne : u ≠ 0 := (ht₀.trans_le hu).ne'
    rw [inertialAuxTraj_def, smul_smul, ← add_smul]
    congr 1
    field_simp [hu_ne]
    ring
  have hsd : HasDerivWithinAt (fun u ↦ Real.exp (-u) • z₀)
      (-((1 : ℝ) • gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (Real.exp (-t) • z₀)))
      (Set.Ici t₀) t := by
    rw [one_smul, gradient_half_norm_sq, id_eq]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    simpa only [neg_smul] using (hexp.smul_const z₀).hasDerivWithinAt
  refine (hsd.congr (fun u hu ↦ hy_eq u hu) (hy_eq t ht)).congr_deriv ?_
  simp only [hy_eq t ht, one_smul]

/-- Intended-domain witness for $\gamma = 1$: for $f(x) = \frac{1}{2}\|x\|^2$, $\tau(t) = t$,
and $t_0 > 0$, the explicit trajectory $x(t) = -\frac{e^{-t}}{t} z_0$ solves
`IsInertialTimeScaled`. -/
theorem isInertialTimeScaled_half_norm_sq_exp_gamma_one {t₀ : ℝ} (ht₀ : 0 < t₀) (z₀ : H) :
    IsInertialTimeScaled (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 1
      (fun t ↦ t) (fun _ ↦ 1) (fun _ ↦ 0) t₀
      (fun t ↦ (-Real.exp (-t) / t) • z₀)
      (fun t ↦ ((t + 1) / t ^ 2 * Real.exp (-t)) • z₀)
      (fun t ↦ (-(t ^ 2 + 2 * t + 2) / t ^ 3 * Real.exp (-t)) • z₀) := by
  have hx_deriv : ∀ t ≥ t₀, HasDerivWithinAt
      (fun u ↦ (-Real.exp (-u) / u) • z₀)
      (((t + 1) / t ^ 2 * Real.exp (-t)) • z₀) (Set.Ici t₀) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hnum : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
      simpa using hexp.fun_neg
    have hfrac := hnum.fun_div (hasDerivAt_id t) ht_ne
    have hderiv_eq : (Real.exp (-t) * t - -Real.exp (-t) * 1) / t ^ 2 =
        (t + 1) / t ^ 2 * Real.exp (-t) := by
      field_simp [ht_ne]
      ring
    exact ((hfrac.congr_deriv hderiv_eq).smul_const z₀).hasDerivWithinAt
  have hx'_deriv : ∀ t ≥ t₀, HasDerivWithinAt
      (fun u ↦ ((u + 1) / u ^ 2 * Real.exp (-u)) • z₀)
      ((-(t ^ 2 + 2 * t + 2) / t ^ 3 * Real.exp (-t)) • z₀) (Set.Ici t₀) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (ht₀.trans_le ht).ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hden : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hfrac := hnum.fun_div hden (pow_ne_zero 2 ht_ne)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hprod := hfrac.fun_mul hexp
    have hderiv_eq : (1 * t ^ 2 - (t + 1) * (2 * t)) / (t ^ 2) ^ 2 * Real.exp (-t) +
        (t + 1) / t ^ 2 * -Real.exp (-t) =
        -(t ^ 2 + 2 * t + 2) / t ^ 3 * Real.exp (-t) := by
      field_simp [ht_ne]
      ring
    exact ((hprod.congr_deriv hderiv_eq).smul_const z₀).hasDerivWithinAt
  rw [isInertialTimeScaled_iff_auxTraj one_pos (fun t ht ↦ ht₀.trans_le ht)
    (fun _ _ ↦ zero_lt_one) (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt) hx_deriv hx'_deriv]
  intro t ht
  have hy_eq : ∀ u ≥ t₀, inertialAuxTraj 1 (fun r ↦ r) (fun _ ↦ 1)
      (fun r ↦ (-Real.exp (-r) / r) • z₀)
      (fun r ↦ ((r + 1) / r ^ 2 * Real.exp (-r)) • z₀) u =
      Real.exp (-u) • z₀ := by
    intro u hu
    have hu_ne : u ≠ 0 := (ht₀.trans_le hu).ne'
    rw [inertialAuxTraj_def, smul_smul, ← add_smul]
    congr 1
    field_simp [hu_ne]
    ring
  have hsd : HasDerivWithinAt (fun u ↦ Real.exp (-u) • z₀)
      (-((1 : ℝ) • gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (Real.exp (-t) • z₀)))
      (Set.Ici t₀) t := by
    rw [one_smul, gradient_half_norm_sq, id_eq]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    simpa only [neg_smul] using (hexp.smul_const z₀).hasDerivWithinAt
  refine (hsd.congr (fun u hu ↦ hy_eq u hu) (hy_eq t ht)).congr_deriv ?_
  simp only [hy_eq t ht, one_smul]

end OpenLoopAndWitnesses

end Papers.arxiv_2301_00701
