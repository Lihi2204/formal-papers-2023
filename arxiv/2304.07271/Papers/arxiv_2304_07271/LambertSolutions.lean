module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil M. Vassilev, "Exact solutions to a
   family of complex Ginzburg-Landau equations with cubic-quintic nonlinearity",
   arXiv:2304.07271 (v1), https://arxiv.org/abs/2304.07271v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import «Papers».arxiv_2304_07271.Equations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lambert $W$ Kink Solutions to the Cubic Differential Constraint

This module formalizes the Appendix of `arXiv:2304.07271v1`, solving the cubic differential
constraint $\rho'(\xi) = c (a - \rho(\xi))^2 (b - \rho(\xi))$ in closed form via the principal
branch $W_0$ (`Real.lambertW`) of the Lambert $W$ function, proving uniqueness and integration of
the reduced Lambert $W$ ODE, and computing the explicit antiderivative of $\rho(\xi)^2$ and
associated chirped phase $\phi(\xi)$.

## Main declarations

* `Papers.arxiv_2304_07271.lambertArg`, `Papers.arxiv_2304_07271.lambertQ`: exponential argument
  $\exp(-c(a - b)^2 \xi - \xi_0)$ and principal-branch composition
  $Q(\xi) = W_0(\exp(-c(a - b)^2 \xi - \xi_0))$.
* `Papers.arxiv_2304_07271.lambertW_unique_of_pos`, `Papers.arxiv_2304_07271.lambertQ_unique`,
  `Papers.arxiv_2304_07271.hasDerivAt_lambertQ`, `Papers.arxiv_2304_07271.lambertQ_mul_exp`:
  unique positive-argument root characterization, derivative ODE
  $Q'(\xi) = -c(a - b)^2 Q(\xi)/(1 + Q(\xi))$, and implicit relation.
* `Papers.arxiv_2304_07271.mobiusAmplitude`, `Papers.arxiv_2304_07271.isCubicConstraint_mobius`,
  `Papers.arxiv_2304_07271.lambertODE_of_isCubicConstraint_mobius`: Möbius transformation
  $\rho = (a w + b)/(w + 1)$ giving two-way equivalence between the cubic constraint and the
  Lambert $W$ ODE.
* `Papers.arxiv_2304_07271.abs_mul_exp_eq_of_lambertODE`,
  `Papers.arxiv_2304_07271.eq_lambertQ_of_lambertODE`: implicit general solution
  $|w(\xi)| \exp(w(\xi)) = \exp(-c(a - b)^2 \xi - \xi_0)$ and principal-branch representation for
  positive solutions.
* `Papers.arxiv_2304_07271.generalKinkRho`,
  `Papers.arxiv_2304_07271.isCubicConstraint_generalKinkRho`,
  `Papers.arxiv_2304_07271.eq_generalKinkRho_of_isCubicConstraint`: closed-form Lambert $W$-kink
  solution $\rho(\xi) = a + (b - a)/(1 + Q(\xi))$ and uniqueness among interior solutions.
* `Papers.arxiv_2304_07271.generalKinkSqAntideriv`,
  `Papers.arxiv_2304_07271.hasDerivAt_generalKinkSqAntideriv`,
  `Papers.arxiv_2304_07271.generalKinkPhi`,
  `Papers.arxiv_2304_07271.isPhaseConstraint_generalKinkPhi`: closed-form antiderivative of
  $\rho(\xi)^2$ and reconstructed chirped phase satisfying the phase differential constraint.

## Source correspondence

* `VMVassilev_arXiv_article-2023.tex` (`arXiv:2304.07271v1`):
  - Appendix, Eqs. (A1)–(A2): imported from
    `PaperLib.Analysis.SpecialFunctions.LambertW` (`Real.lambertW_mul_exp`,
    `Real.hasDerivAt_lambertW_of_ne_zero`) and specialized in `lambertW_unique_of_pos` and
    `lambertQ_unique`.
  - Appendix, Eqs. (A3)–(A6):
    `lambertArg`, `lambertQ`, `lambertQ_mul_exp`, `hasDerivAt_lambertQ`, `mobiusAmplitude`,
    `isCubicConstraint_mobius`, `lambertODE_of_isCubicConstraint_mobius`,
    `abs_mul_exp_eq_of_lambertODE`, `eq_lambertQ_of_lambertODE`.
  - Appendix, Eq. (A7): `generalKinkRho`, `hasDerivAt_generalKinkRho`,
    `isCubicConstraint_generalKinkRho`, `eq_generalKinkRho_of_isCubicConstraint`.
  - Appendix, Eq. (A8) and Section 3, Eq. (9): `generalKinkSqAntideriv`,
    `hasDerivAt_generalKinkSqAntideriv`, `generalKinkPhi`, `isPhaseConstraint_generalKinkPhi`.

## Formalization notes

* Appendix, Eq. (A8): the printed formula omits the factor $Q(\xi)$ multiplying $a^2$ in
  $-\frac{1}{c(a-b)^2}(a^2 Q(\xi) + \ln[Q(\xi)^{b^2}/(1+Q(\xi))^{(a-b)^2}])$;
  `generalKinkSqAntideriv` includes $a^2 Q(\xi)$ (matching Section 4 Propositions 1–4).
-/

public section

namespace Papers.arxiv_2304_07271

/-- Exponential argument $\exp(-c(a - b)^2 \xi - \xi_0)$ entering the Lambert $W$-kink solution. -/
@[expose] noncomputable def lambertArg (a b c ξ₀ ξ : ℝ) : ℝ :=
  Real.exp (-c * (a - b) ^ 2 * ξ - ξ₀)

/-- Definitional unfolding of `lambertArg`. -/
theorem lambertArg_def (a b c ξ₀ : ℝ) :
    lambertArg a b c ξ₀ = fun ξ ↦ Real.exp (-c * (a - b) ^ 2 * ξ - ξ₀) :=
  rfl

@[simp, grind =]
theorem lambertArg_apply (a b c ξ₀ ξ : ℝ) :
    lambertArg a b c ξ₀ ξ = Real.exp (-c * (a - b) ^ 2 * ξ - ξ₀) :=
  rfl

/-- Strict positivity of `lambertArg a b c ξ₀ ξ` for all real parameters and $\xi \in \mathbb{R}$.
-/
theorem lambertArg_pos (a b c ξ₀ ξ : ℝ) : 0 < lambertArg a b c ξ₀ ξ :=
  Real.exp_pos _

/-- Derivative of `lambertArg a b c ξ₀` with respect to $\xi$. -/
theorem hasDerivAt_lambertArg (a b c ξ₀ ξ : ℝ) :
    HasDerivAt (lambertArg a b c ξ₀) (-c * (a - b) ^ 2 * lambertArg a b c ξ₀ ξ) ξ := by
  have hlin : HasDerivAt (fun η : ℝ ↦ -c * (a - b) ^ 2 * η - ξ₀) (-c * (a - b) ^ 2 * 1) ξ :=
    ((hasDerivAt_id ξ).const_mul (-c * (a - b) ^ 2)).sub_const ξ₀
  rw [lambertArg_def]
  convert hlin.exp using 1
  dsimp only
  ring

/-- Principal Lambert $W$ branch evaluated along `lambertArg`:
$Q(\xi) = W_0(\exp(-c(a - b)^2 \xi - \xi_0))$. -/
@[expose] noncomputable def lambertQ (a b c ξ₀ ξ : ℝ) : ℝ :=
  Real.lambertW (lambertArg a b c ξ₀ ξ)

/-- Definitional unfolding of `lambertQ`. -/
theorem lambertQ_def (a b c ξ₀ : ℝ) :
    lambertQ a b c ξ₀ = fun ξ ↦ Real.lambertW (lambertArg a b c ξ₀ ξ) :=
  rfl

@[simp, grind =]
theorem lambertQ_apply (a b c ξ₀ ξ : ℝ) :
    lambertQ a b c ξ₀ ξ = Real.lambertW (lambertArg a b c ξ₀ ξ) :=
  rfl

/-- Strict positivity $Q(\xi) > 0$ for all real parameters and $\xi \in \mathbb{R}$. -/
theorem lambertQ_pos (a b c ξ₀ ξ : ℝ) : 0 < lambertQ a b c ξ₀ ξ :=
  Real.lambertW_pos (lambertArg_pos a b c ξ₀ ξ)

/-- Nonvanishing of $1 + Q(\xi)$ for all real parameters and $\xi \in \mathbb{R}$. -/
theorem one_add_lambertQ_ne_zero (a b c ξ₀ ξ : ℝ) : 1 + lambertQ a b c ξ₀ ξ ≠ 0 := by
  linarith [lambertQ_pos a b c ξ₀ ξ]

/-- Implicit equation $Q(\xi) \exp(Q(\xi)) = \exp(-c(a - b)^2 \xi - \xi_0)$. -/
theorem lambertQ_mul_exp (a b c ξ₀ ξ : ℝ) :
    lambertQ a b c ξ₀ ξ * Real.exp (lambertQ a b c ξ₀ ξ) = lambertArg a b c ξ₀ ξ := by
  have hx : -Real.exp (-1) ≤ lambertArg a b c ξ₀ ξ :=
    le_trans (neg_nonpos.mpr (Real.exp_pos (-1)).le) (lambertArg_pos a b c ξ₀ ξ).le
  exact Real.lambertW_mul_exp hx

/-- **Appendix (Positive-Argument Uniqueness of Lambert $W$)**: For any $z > 0$, the equation
$w \exp(w) = z$ has a unique real solution, namely the principal branch value $W_0(z) > 0$. -/
theorem lambertW_unique_of_pos {z w : ℝ} (hz : 0 < z) (hw : w * Real.exp w = z) :
    w = Real.lambertW z := by
  have hpos : 0 < w := pos_of_mul_pos_left (hw.symm ▸ hz) (Real.exp_pos w).le
  have hwge : -1 ≤ w := by linarith
  rw [← hw, Real.lambertW_mul_exp_self hwge]

/-- **Appendix (Uniqueness of Positive-Argument Lambert $W$ Root)**: Since
$\exp(-c(a - b)^2 \xi - \xi_0) > 0$, any real solution $w$ to
$w \exp(w) = \exp(-c(a - b)^2 \xi - \xi_0)$ is strictly positive and therefore coincides with
the principal-branch value $Q(\xi) = W_0(\exp(-c(a - b)^2 \xi - \xi_0))$. -/
theorem lambertQ_unique {a b c ξ₀ ξ w : ℝ} (hw : w * Real.exp w = lambertArg a b c ξ₀ ξ) :
    w = lambertQ a b c ξ₀ ξ :=
  lambertW_unique_of_pos (lambertArg_pos a b c ξ₀ ξ) hw

/-- Derivative of $Q(\xi)$ with respect to $\xi$:
$$Q'(\xi) = -\frac{c(a - b)^2 Q(\xi)}{1 + Q(\xi)}.$$ -/
theorem hasDerivAt_lambertQ (a b c ξ₀ ξ : ℝ) :
    HasDerivAt (lambertQ a b c ξ₀)
      (-c * (a - b) ^ 2 * lambertQ a b c ξ₀ ξ / (1 + lambertQ a b c ξ₀ ξ)) ξ := by
  have hxpos : 0 < lambertArg a b c ξ₀ ξ := lambertArg_pos a b c ξ₀ ξ
  have hxgt : -Real.exp (-1) < lambertArg a b c ξ₀ ξ :=
    lt_trans (neg_lt_zero.mpr (Real.exp_pos (-1))) hxpos
  have hW := Real.hasDerivAt_lambertW_of_ne_zero hxgt hxpos.ne'
  have hcomp := hW.comp ξ (hasDerivAt_lambertArg a b c ξ₀ ξ)
  rw [lambertQ_def]
  convert hcomp using 1
  · rfl
  · have h1 : 1 + Real.lambertW (lambertArg a b c ξ₀ ξ) ≠ 0 :=
      one_add_lambertQ_ne_zero a b c ξ₀ ξ
    field_simp [hxpos.ne', h1]

/-- Möbius transformation $\rho = (a w + b)/(w + 1)$ relating the cubic constraint to the
Lambert $W$ ODE. -/
@[expose] noncomputable def mobiusAmplitude (a b w : ℝ) : ℝ :=
  (a * w + b) / (w + 1)

/-- Definitional unfolding of `mobiusAmplitude`. -/
theorem mobiusAmplitude_def (a b w : ℝ) : mobiusAmplitude a b w = (a * w + b) / (w + 1) :=
  rfl

@[simp, grind =]
theorem mobiusAmplitude_apply (a b w : ℝ) : mobiusAmplitude a b w = (a * w + b) / (w + 1) :=
  rfl

/-- Decomposition $(a w + b)/(w + 1) = a + (b - a)/(w + 1)$ whenever $w + 1 \neq 0$. -/
theorem mobiusAmplitude_eq_add_div {a b w : ℝ} (hw : w + 1 ≠ 0) :
    mobiusAmplitude a b w = a + (b - a) / (w + 1) := by
  rw [mobiusAmplitude_apply]
  field_simp [hw]
  ring

/-- **Appendix (Möbius Reduction)**: If $w(\xi)$ solves $w'(\xi) = -c(a - b)^2 w(\xi)/(w(\xi) + 1)$
with $w(\xi) + 1 \neq 0$, then $\rho(\xi) = (a w(\xi) + b)/(w(\xi) + 1)$ solves the cubic
differential constraint $\rho'(\xi) = c(a - \rho(\xi))^2(b - \rho(\xi))$. -/
theorem isCubicConstraint_mobius {a b c : ℝ} {w : ℝ → ℝ}
    (hw1 : ∀ ξ, w ξ + 1 ≠ 0)
    (hw : ∀ ξ, DifferentiableAt ℝ w ξ ∧ deriv w ξ = -c * (a - b) ^ 2 * w ξ / (w ξ + 1)) :
    IsCubicConstraint a b c (fun ξ ↦ mobiusAmplitude a b (w ξ)) := by
  rw [isCubicConstraint_def]
  intro ξ
  obtain ⟨hwξ, hw'eq⟩ := hw ξ
  have hnum : HasDerivAt (fun η ↦ a * w η + b) (a * deriv w ξ) ξ :=
    (hwξ.hasDerivAt.const_mul a).add_const b
  have hden : HasDerivAt (fun η ↦ w η + 1) (deriv w ξ) ξ :=
    hwξ.hasDerivAt.add_const 1
  have hquot : HasDerivAt (fun η ↦ (a * w η + b) / (w η + 1))
      ((a * deriv w ξ * (w ξ + 1) - (a * w ξ + b) * deriv w ξ) / (w ξ + 1) ^ 2) ξ :=
    hnum.div hden (hw1 ξ)
  refine ⟨hquot.differentiableAt, ?_⟩
  simp only [mobiusAmplitude_apply]
  rw [hquot.deriv, hw'eq]
  field_simp [hw1 ξ]
  ring

/-- **Appendix (Forward Möbius Reduction)**: If $a \neq b$, $w(\xi)$ is differentiable
everywhere with $w(\xi) + 1 \neq 0$, and $\rho(\xi) = (a w(\xi) + b)/(w(\xi) + 1)$ solves the
cubic differential constraint $\rho'(\xi) = c(a - \rho(\xi))^2(b - \rho(\xi))$, then $w(\xi)$
satisfies the Lambert $W$ ordinary differential equation
$$w'(\xi) = -\frac{c(a - b)^2 w(\xi)}{w(\xi) + 1}.$$ -/
theorem lambertODE_of_isCubicConstraint_mobius {a b c : ℝ} (hab : a ≠ b) {w : ℝ → ℝ}
    (hwdiff : ∀ ξ, DifferentiableAt ℝ w ξ) (hw1 : ∀ ξ, w ξ + 1 ≠ 0)
    (hcub : IsCubicConstraint a b c (fun ξ ↦ mobiusAmplitude a b (w ξ))) (ξ : ℝ) :
    deriv w ξ = -c * (a - b) ^ 2 * w ξ / (w ξ + 1) := by
  have hnum : HasDerivAt (fun η ↦ a * w η + b) (a * deriv w ξ) ξ :=
    ((hwdiff ξ).hasDerivAt.const_mul a).add_const b
  have hden : HasDerivAt (fun η ↦ w η + 1) (deriv w ξ) ξ :=
    (hwdiff ξ).hasDerivAt.add_const 1
  have hquot : HasDerivAt (fun η ↦ (a * w η + b) / (w η + 1))
      ((a * deriv w ξ * (w ξ + 1) - (a * w ξ + b) * deriv w ξ) / (w ξ + 1) ^ 2) ξ :=
    hnum.div hden (hw1 ξ)
  have hder : deriv (fun η ↦ mobiusAmplitude a b (w η)) ξ =
      c * (a - mobiusAmplitude a b (w ξ)) ^ 2 * (b - mobiusAmplitude a b (w ξ)) :=
    ((isCubicConstraint_def a b c (fun η ↦ mobiusAmplitude a b (w η))).mp hcub ξ).2
  have hfn : (fun η ↦ mobiusAmplitude a b (w η)) = fun η ↦ (a * w η + b) / (w η + 1) := rfl
  rw [hfn, hquot.deriv, mobiusAmplitude_apply] at hder
  have hclear : (a * deriv w ξ * (w ξ + 1) - (a * w ξ + b) * deriv w ξ) * (w ξ + 1) =
      c * (a * (w ξ + 1) - (a * w ξ + b)) ^ 2 * (b * (w ξ + 1) - (a * w ξ + b)) := by
    have h1 : (a * deriv w ξ * (w ξ + 1) - (a * w ξ + b) * deriv w ξ) / (w ξ + 1) ^ 2 *
        (w ξ + 1) ^ 3 =
        c * (a - (a * w ξ + b) / (w ξ + 1)) ^ 2 * (b - (a * w ξ + b) / (w ξ + 1)) *
          (w ξ + 1) ^ 3 := by
      rw [hder]
    calc (a * deriv w ξ * (w ξ + 1) - (a * w ξ + b) * deriv w ξ) * (w ξ + 1)
        = (a * deriv w ξ * (w ξ + 1) - (a * w ξ + b) * deriv w ξ) / (w ξ + 1) ^ 2 *
            (w ξ + 1) ^ 3 := by field_simp [hw1 ξ]
      _ = c * (a - (a * w ξ + b) / (w ξ + 1)) ^ 2 * (b - (a * w ξ + b) / (w ξ + 1)) *
            (w ξ + 1) ^ 3 := h1
      _ = c * (a * (w ξ + 1) - (a * w ξ + b)) ^ 2 * (b * (w ξ + 1) - (a * w ξ + b)) := by
            field_simp [hw1 ξ]
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hlin : (a - b) * (deriv w ξ * (w ξ + 1)) = (a - b) * (-c * (a - b) ^ 2 * w ξ) := by
    linear_combination hclear
  have hcancel : deriv w ξ * (w ξ + 1) = -c * (a - b) ^ 2 * w ξ :=
    mul_left_cancel₀ hab' hlin
  calc deriv w ξ
      = deriv w ξ * (w ξ + 1) / (w ξ + 1) := by field_simp [hw1 ξ]
    _ = -c * (a - b) ^ 2 * w ξ / (w ξ + 1) := by rw [hcancel]

/-- **Appendix (Implicit Solution of the Lambert $W$ ODE)**: Any everywhere nonvanishing
solution $w(\xi)$ of $w'(\xi) = -c(a - b)^2 w(\xi)/(w(\xi) + 1)$ with $w(\xi) + 1 \neq 0$
satisfies $|w(\xi)| \exp(w(\xi)) = \exp(-c(a - b)^2 \xi - \xi_0)$ for some real integration
constant $\xi_0$. -/
theorem abs_mul_exp_eq_of_lambertODE {a b c : ℝ} {w : ℝ → ℝ}
    (hw0 : ∀ ξ, w ξ ≠ 0) (hw1 : ∀ ξ, w ξ + 1 ≠ 0)
    (hw : ∀ ξ, DifferentiableAt ℝ w ξ ∧ deriv w ξ = -c * (a - b) ^ 2 * w ξ / (w ξ + 1)) :
    ∃ ξ₀ : ℝ, ∀ ξ : ℝ, |w ξ| * Real.exp (w ξ) = Real.exp (-c * (a - b) ^ 2 * ξ - ξ₀) := by
  let g : ℝ → ℝ := fun η ↦ w η * Real.exp (w η + c * (a - b) ^ 2 * η)
  have hg : ∀ η : ℝ, HasDerivAt g 0 η := by
    intro η
    obtain ⟨hwη, hw'η⟩ := hw η
    have hexp_arg : HasDerivAt (fun t ↦ w t + c * (a - b) ^ 2 * t)
        (deriv w η + c * (a - b) ^ 2 * 1) η :=
      hwη.hasDerivAt.add ((hasDerivAt_id η).const_mul (c * (a - b) ^ 2))
    have hexp : HasDerivAt (fun t ↦ Real.exp (w t + c * (a - b) ^ 2 * t))
        (Real.exp (w η + c * (a - b) ^ 2 * η) * (deriv w η + c * (a - b) ^ 2 * 1)) η :=
      hexp_arg.exp
    convert hwη.hasDerivAt.mul hexp using 1
    rw [hw'η]
    field_simp [hw1 η]
    ring
  have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg le_rfl
  have hg_anti : Antitone g := antitone_of_hasDerivAt_nonpos hg le_rfl
  have hg_const : ∀ ξ : ℝ, g ξ = g 0 := fun ξ ↦ by
    rcases le_total ξ 0 with hle | hge
    · exact le_antisymm (hg_mono hle) (hg_anti hle)
    · exact le_antisymm (hg_anti hge) (hg_mono hge)
  refine ⟨-Real.log |w 0 * Real.exp (w 0)|, fun ξ ↦ ?_⟩
  have habs0 : 0 < |w 0 * Real.exp (w 0)| :=
    abs_pos.mpr (mul_ne_zero (hw0 0) (Real.exp_ne_zero (w 0)))
  have habs_eq : |w ξ| * Real.exp (w ξ) * Real.exp (c * (a - b) ^ 2 * ξ) =
      |w 0 * Real.exp (w 0)| := by
    have h1 : |g ξ| = |g 0| := congrArg abs (hg_const ξ)
    dsimp only [g] at h1
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add, ← mul_assoc] at h1
    simpa [mul_zero, add_zero] using h1
  have hexp_log : Real.exp (Real.log |w 0 * Real.exp (w 0)|) = |w 0 * Real.exp (w 0)| :=
    Real.exp_log habs0
  calc |w ξ| * Real.exp (w ξ)
      = (|w ξ| * Real.exp (w ξ) * Real.exp (c * (a - b) ^ 2 * ξ)) *
          Real.exp (-(c * (a - b) ^ 2 * ξ)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (Real.log |w 0 * Real.exp (w 0)|) *
          Real.exp (-(c * (a - b) ^ 2 * ξ)) := by
        rw [habs_eq, hexp_log]
    _ = Real.exp (-c * (a - b) ^ 2 * ξ - -Real.log |w 0 * Real.exp (w 0)|) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Appendix (Principal-Branch Solution of the Lambert $W$ ODE)**: Any strictly positive
solution $w(\xi)$ of $w'(\xi) = -c(a - b)^2 w(\xi)/(w(\xi) + 1)$ has the closed form
$w(\xi) = W_0(\exp(-c(a - b)^2 \xi - \xi_0))$ for some real constant $\xi_0$. -/
theorem eq_lambertQ_of_lambertODE {a b c : ℝ} {w : ℝ → ℝ} (hwpos : ∀ ξ, 0 < w ξ)
    (hw : ∀ ξ, DifferentiableAt ℝ w ξ ∧ deriv w ξ = -c * (a - b) ^ 2 * w ξ / (w ξ + 1)) :
    ∃ ξ₀ : ℝ, ∀ ξ : ℝ, w ξ = lambertQ a b c ξ₀ ξ := by
  obtain ⟨ξ₀, hξ₀⟩ := abs_mul_exp_eq_of_lambertODE
    (fun ξ ↦ (hwpos ξ).ne') (fun ξ ↦ by linarith [hwpos ξ]) hw
  refine ⟨ξ₀, fun ξ ↦ lambertQ_unique ?_⟩
  have h1 := hξ₀ ξ
  rw [abs_of_pos (hwpos ξ), ← lambertArg_apply a b c ξ₀ ξ] at h1
  exact h1

/-- General closed-form Lambert $W$-kink amplitude
$$\rho(\xi) = a + \frac{b - a}{1 + W_0(\exp(-c(a - b)^2 \xi - \xi_0))}.$$ -/
@[expose] noncomputable def generalKinkRho (a b c ξ₀ ξ : ℝ) : ℝ :=
  a + (b - a) / (1 + lambertQ a b c ξ₀ ξ)

/-- Definitional unfolding of `generalKinkRho`. -/
theorem generalKinkRho_def (a b c ξ₀ : ℝ) :
    generalKinkRho a b c ξ₀ = fun ξ ↦ a + (b - a) / (1 + lambertQ a b c ξ₀ ξ) :=
  rfl

@[simp, grind =]
theorem generalKinkRho_apply (a b c ξ₀ ξ : ℝ) :
    generalKinkRho a b c ξ₀ ξ = a + (b - a) / (1 + lambertQ a b c ξ₀ ξ) :=
  rfl

/-- Agreement of `generalKinkRho` with the Möbius form $(a Q(\xi) + b)/(Q(\xi) + 1)$. -/
theorem generalKinkRho_eq_mobius (a b c ξ₀ ξ : ℝ) :
    generalKinkRho a b c ξ₀ ξ = mobiusAmplitude a b (lambertQ a b c ξ₀ ξ) := by
  have h1 : lambertQ a b c ξ₀ ξ + 1 ≠ 0 := by linarith [lambertQ_pos a b c ξ₀ ξ]
  rw [generalKinkRho_apply, mobiusAmplitude_eq_add_div h1, add_comm 1]

/-- **Appendix (General Lambert $W$-Kink Solution)**: For all real $a, b, c, \xi_0$, the function
`generalKinkRho a b c ξ₀` satisfies the cubic differential constraint
$\rho'(\xi) = c(a - \rho(\xi))^2(b - \rho(\xi))$ on all of $\mathbb{R}$. -/
theorem isCubicConstraint_generalKinkRho (a b c ξ₀ : ℝ) :
    IsCubicConstraint a b c (generalKinkRho a b c ξ₀) := by
  have heq : generalKinkRho a b c ξ₀ = fun ξ ↦ mobiusAmplitude a b (lambertQ a b c ξ₀ ξ) := by
    ext ξ
    exact generalKinkRho_eq_mobius a b c ξ₀ ξ
  rw [heq]
  refine isCubicConstraint_mobius (fun ξ ↦ ?_) (fun ξ ↦ ?_)
  · linarith [lambertQ_pos a b c ξ₀ ξ]
  · refine ⟨(hasDerivAt_lambertQ a b c ξ₀ ξ).differentiableAt, ?_⟩
    rw [(hasDerivAt_lambertQ a b c ξ₀ ξ).deriv, add_comm 1]

/-- **Appendix (Uniqueness of Interior Lambert $W$-Kink Solutions)**: Whenever $a \neq b$, any
solution $\rho(\xi)$ of the cubic differential constraint $\rho' = c(a - \rho)^2(b - \rho)$
taking values strictly between $a$ and $b$ (i.e. $(b - \rho(\xi))/(\rho(\xi) - a) > 0$
for all $\xi \in \mathbb{R}$) has the closed form `generalKinkRho a b c ξ₀` for some
integration constant $\xi_0 \in \mathbb{R}$. -/
theorem eq_generalKinkRho_of_isCubicConstraint {a b c : ℝ} (hab : a ≠ b) {ρ : ℝ → ℝ}
    (hbetween : ∀ ξ : ℝ, 0 < (b - ρ ξ) / (ρ ξ - a))
    (hcub : IsCubicConstraint a b c ρ) :
    ∃ ξ₀ : ℝ, ∀ ξ : ℝ, ρ ξ = generalKinkRho a b c ξ₀ ξ := by
  let w : ℝ → ℝ := fun ξ ↦ (b - ρ ξ) / (ρ ξ - a)
  have hwpos : ∀ ξ : ℝ, 0 < w ξ := hbetween
  have hρa : ∀ ξ : ℝ, ρ ξ - a ≠ 0 := by
    intro ξ h0
    have hw0 : w ξ = 0 := by simp [w, h0]
    linarith [hwpos ξ]
  have hw1 : ∀ ξ : ℝ, w ξ + 1 ≠ 0 := fun ξ ↦ by linarith [hwpos ξ]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hmob : ∀ ξ : ℝ, mobiusAmplitude a b (w ξ) = ρ ξ := by
    intro ξ
    have h1 := hw1 ξ
    have h2 := hρa ξ
    rw [mobiusAmplitude_apply]
    dsimp only [w] at h1 ⊢
    field_simp [h1, h2, hba]
    ring
  have hwdiff : ∀ ξ : ℝ, DifferentiableAt ℝ w ξ := fun ξ ↦
    let hρdiff : DifferentiableAt ℝ ρ ξ := ((isCubicConstraint_def a b c ρ).mp hcub ξ).1
    (hρdiff.const_sub b).div (hρdiff.sub_const a) (hρa ξ)
  have hcub_mob : IsCubicConstraint a b c (fun ξ ↦ mobiusAmplitude a b (w ξ)) := by
    have hfn : (fun ξ ↦ mobiusAmplitude a b (w ξ)) = ρ := funext hmob
    rwa [hfn]
  have hwODE : ∀ ξ : ℝ,
      DifferentiableAt ℝ w ξ ∧ deriv w ξ = -c * (a - b) ^ 2 * w ξ / (w ξ + 1) :=
    fun ξ ↦ ⟨hwdiff ξ, lambertODE_of_isCubicConstraint_mobius hab hwdiff hw1 hcub_mob ξ⟩
  obtain ⟨ξ₀, hξ₀⟩ := eq_lambertQ_of_lambertODE hwpos hwODE
  refine ⟨ξ₀, fun ξ ↦ ?_⟩
  rw [← hmob ξ, hξ₀ ξ, generalKinkRho_eq_mobius]

/-- Exact derivative `HasDerivAt` for `generalKinkRho a b c ξ₀`. -/
theorem hasDerivAt_generalKinkRho (a b c ξ₀ ξ : ℝ) :
    HasDerivAt (generalKinkRho a b c ξ₀)
      (c * (a - generalKinkRho a b c ξ₀ ξ) ^ 2 * (b - generalKinkRho a b c ξ₀ ξ)) ξ := by
  obtain ⟨hdiff, hder⟩ :=
    (isCubicConstraint_def a b c (generalKinkRho a b c ξ₀)).mp
      (isCubicConstraint_generalKinkRho a b c ξ₀) ξ
  rw [← hder]
  exact hdiff.hasDerivAt

/-- Closed-form antiderivative of $\rho(\xi)^2$ for the general Lambert $W$-kink amplitude:
$$I(\xi) = -\frac{1}{c(a - b)^2}\left(a^2 Q(\xi)
  + \ln\left[\frac{Q(\xi)^{b^2}}{(1 + Q(\xi))^{(a - b)^2}}\right]\right).$$ -/
@[expose] noncomputable def generalKinkSqAntideriv (a b c ξ₀ ξ : ℝ) : ℝ :=
  -(1 / (c * (a - b) ^ 2)) *
    (a ^ 2 * lambertQ a b c ξ₀ ξ +
      Real.log (lambertQ a b c ξ₀ ξ ^ (b ^ 2) / (1 + lambertQ a b c ξ₀ ξ) ^ ((a - b) ^ 2)))

/-- Definitional unfolding of `generalKinkSqAntideriv`. -/
theorem generalKinkSqAntideriv_def (a b c ξ₀ : ℝ) :
    generalKinkSqAntideriv a b c ξ₀ =
      fun ξ ↦ -(1 / (c * (a - b) ^ 2)) *
        (a ^ 2 * lambertQ a b c ξ₀ ξ +
          Real.log (lambertQ a b c ξ₀ ξ ^ (b ^ 2) / (1 + lambertQ a b c ξ₀ ξ) ^ ((a - b) ^ 2))) :=
  rfl

@[simp, grind =]
theorem generalKinkSqAntideriv_apply (a b c ξ₀ ξ : ℝ) :
    generalKinkSqAntideriv a b c ξ₀ ξ =
      -(1 / (c * (a - b) ^ 2)) *
        (a ^ 2 * lambertQ a b c ξ₀ ξ +
          Real.log (lambertQ a b c ξ₀ ξ ^ (b ^ 2) / (1 + lambertQ a b c ξ₀ ξ) ^ ((a - b) ^ 2))) :=
  rfl

/-- Expanded logarithmic form of `generalKinkSqAntideriv`. -/
theorem generalKinkSqAntideriv_eq_expanded (a b c ξ₀ ξ : ℝ) :
    generalKinkSqAntideriv a b c ξ₀ ξ =
      -(1 / (c * (a - b) ^ 2)) *
        (a ^ 2 * lambertQ a b c ξ₀ ξ +
          b ^ 2 * Real.log (lambertQ a b c ξ₀ ξ) -
          (a - b) ^ 2 * Real.log (1 + lambertQ a b c ξ₀ ξ)) := by
  have hQ : 0 < lambertQ a b c ξ₀ ξ := lambertQ_pos a b c ξ₀ ξ
  have hQ1 : 0 < 1 + lambertQ a b c ξ₀ ξ := by linarith
  have hp1 : 0 < lambertQ a b c ξ₀ ξ ^ (b ^ 2) := Real.rpow_pos_of_pos hQ _
  have hp2 : 0 < (1 + lambertQ a b c ξ₀ ξ) ^ ((a - b) ^ 2) := Real.rpow_pos_of_pos hQ1 _
  rw [generalKinkSqAntideriv_apply, Real.log_div hp1.ne' hp2.ne',
    Real.log_rpow hQ, Real.log_rpow hQ1]
  ring

/-- **Appendix (Integral Formula)**: Whenever $c \neq 0$ and $a \neq b$, the derivative of
`generalKinkSqAntideriv a b c ξ₀` with respect to $\xi$ equals `(generalKinkRho a b c ξ₀ ξ) ^ 2`
everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_generalKinkSqAntideriv {a b c : ℝ} (hc : c ≠ 0) (hab : a ≠ b) (ξ₀ ξ : ℝ) :
    HasDerivAt (generalKinkSqAntideriv a b c ξ₀) (generalKinkRho a b c ξ₀ ξ ^ 2) ξ := by
  have heq : generalKinkSqAntideriv a b c ξ₀ =
      fun η ↦ -(1 / (c * (a - b) ^ 2)) *
        (a ^ 2 * lambertQ a b c ξ₀ η +
          b ^ 2 * Real.log (lambertQ a b c ξ₀ η) -
          (a - b) ^ 2 * Real.log (1 + lambertQ a b c ξ₀ η)) := by
    ext η
    exact generalKinkSqAntideriv_eq_expanded a b c ξ₀ η
  rw [heq]
  have hQ := hasDerivAt_lambertQ a b c ξ₀ ξ
  have hQpos : 0 < lambertQ a b c ξ₀ ξ := lambertQ_pos a b c ξ₀ ξ
  have hQ1pos : 0 < 1 + lambertQ a b c ξ₀ ξ := by linarith
  have hlogQ : HasDerivAt (fun η ↦ Real.log (lambertQ a b c ξ₀ η))
      ((-c * (a - b) ^ 2 * lambertQ a b c ξ₀ ξ / (1 + lambertQ a b c ξ₀ ξ)) /
        lambertQ a b c ξ₀ ξ) ξ :=
    hQ.log hQpos.ne'
  have hlogQ1 : HasDerivAt (fun η ↦ Real.log (1 + lambertQ a b c ξ₀ η))
      ((-c * (a - b) ^ 2 * lambertQ a b c ξ₀ ξ / (1 + lambertQ a b c ξ₀ ξ)) /
        (1 + lambertQ a b c ξ₀ ξ)) ξ :=
    (hQ.const_add 1).log hQ1pos.ne'
  have hcomb := ((hQ.const_mul (a ^ 2)).add (hlogQ.const_mul (b ^ 2))).sub
    (hlogQ1.const_mul ((a - b) ^ 2))
  convert hcomb.const_mul (-(1 / (c * (a - b) ^ 2))) using 1
  rw [generalKinkRho_apply]
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp [hc, hab', hQpos.ne', hQ1pos.ne']
  ring

/-- Closed-form chirped phase $\phi(\xi)$ associated with the general Lambert $W$-kink amplitude
via the antiderivative `generalKinkSqAntideriv`:
$$\phi(\xi) = \frac{2\tau_R\beta}{\alpha^2 + 4\beta^2} I(\xi)
  + \frac{\alpha(\alpha\varepsilon - 2\beta\gamma)}{4\tau_R\beta^2}\xi + \phi_0.$$ -/
@[expose] noncomputable def generalKinkPhi (τ_R α β γ ε a b c ξ₀ φ₀ ξ : ℝ) : ℝ :=
  phaseFromSqAntideriv τ_R α β γ ε φ₀ (generalKinkSqAntideriv a b c ξ₀) ξ

/-- Definitional unfolding of `generalKinkPhi`. -/
theorem generalKinkPhi_def (τ_R α β γ ε a b c ξ₀ φ₀ : ℝ) :
    generalKinkPhi τ_R α β γ ε a b c ξ₀ φ₀ =
      phaseFromSqAntideriv τ_R α β γ ε φ₀ (generalKinkSqAntideriv a b c ξ₀) :=
  rfl

@[simp, grind =]
theorem generalKinkPhi_apply (τ_R α β γ ε a b c ξ₀ φ₀ ξ : ℝ) :
    generalKinkPhi τ_R α β γ ε a b c ξ₀ φ₀ ξ =
      phaseFromSqAntideriv τ_R α β γ ε φ₀ (generalKinkSqAntideriv a b c ξ₀) ξ :=
  rfl

/-- **Appendix (Phase Constraint for the General Lambert $W$-Kink)**: Whenever $c \neq 0$ and
$a \neq b$, the pair `(generalKinkRho a b c ξ₀, generalKinkPhi τ_R α β γ ε a b c ξ₀ φ₀)`
satisfies the first-order phase differential constraint on all of $\mathbb{R}$. -/
theorem isPhaseConstraint_generalKinkPhi {τ_R α β γ ε a b c ξ₀ φ₀ : ℝ}
    (hc : c ≠ 0) (hab : a ≠ b) :
    IsPhaseConstraint τ_R α β γ ε (generalKinkRho a b c ξ₀)
      (generalKinkPhi τ_R α β γ ε a b c ξ₀ φ₀) :=
  isPhaseConstraint_phaseFromSqAntideriv (hasDerivAt_generalKinkSqAntideriv hc hab ξ₀)

end Papers.arxiv_2304_07271
