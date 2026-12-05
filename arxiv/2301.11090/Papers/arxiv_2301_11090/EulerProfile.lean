module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-Similar Euler Profile Function $\phi(\xi)$ and Continuous Euler Solutions

Formalizes the canonical profile function $\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2$ and Section 3.1
("Continuous Solution", `\eqref{sol-eul}`) of Katsaounis–Mousikou–Tzavaras (`arXiv:2301.11090v1`).

## Main declarations

* `eulerPhi` ($\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2$): algebraic identities, first and second
  derivatives, strict positivity $\phi'(\xi) > 0$, strict concavity and lower bound
  $-4 < \phi''(\xi) < 0$, strict monotonicity `strictMono_eulerPhi`, secant bounds, and the
  fundamental ODE identity $\xi(1+\xi^2)\phi'(\xi) - (1+2\xi^2)\phi(\xi) = -\xi^2$.
* `deriv_swirl_eq_zero_or_stream_eq_zero`, `deriv_swirl_eq_zero_of_stream_ne_zero`: dichotomy from
  `\eqref{v-eq}` ($V'\theta = 0$).
* `eulerConstK0`, `continuousEulerStreamSq`, `continuousEulerStreamPos`,
  `continuousEulerStreamNeg`, `continuousEulerPressure`,
  `isSelfSimilarEulerODEAt_continuousEulerStreamPos`,
  `isSelfSimilarEulerODEAt_continuousEulerStreamNeg`: explicit continuous self-similar Euler
  solution family `\eqref{sol-eul}` and verification that both signed branches $\theta > 0$ and
  $\theta < 0$ satisfy `\eqref{theta-eq}`–`\eqref{p-eq}` on $(0, \infty)$.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 3.1
  (`\eqref{theta-eq}`–`\eqref{p-eq}`, `\eqref{sol-eul}`, Fig. 1, lines 124–162).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. The self-similar Euler profile function $\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2$ -/

/-- The canonical self-similar Euler profile function
$$\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2$$
introduced in `\eqref{sol-eul}` (Section 3.1, line 146). -/
def eulerPhi (ξ : ℝ) : ℝ :=
  ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2

@[simp, grind =]
theorem eulerPhi_apply (ξ : ℝ) :
    eulerPhi ξ = ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2 := by rfl

theorem eulerPhi_zero : eulerPhi 0 = 0 := by
  simp [eulerPhi_apply]

/-- For every $\xi \in \mathbb{R}$, $\sqrt{1+\xi^2} > |\xi|$. -/
theorem abs_lt_sqrt_one_add_sq (ξ : ℝ) : |ξ| < Real.sqrt (1 + ξ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg ξ) (by linarith)

/-- For every $\xi \in \mathbb{R}$, $\sqrt{1+\xi^2} - \xi > 0$. -/
theorem sqrt_one_add_sq_sub_pos (ξ : ℝ) : 0 < Real.sqrt (1 + ξ ^ 2) - ξ := by
  have h := (abs_lt.1 (abs_lt_sqrt_one_add_sq ξ)).2
  linarith

/-- For every $\xi \in \mathbb{R}$, $\sqrt{1+\xi^2} + \xi > 0$. -/
theorem sqrt_one_add_sq_add_pos (ξ : ℝ) : 0 < Real.sqrt (1 + ξ ^ 2) + ξ := by
  have h := (abs_lt.1 (abs_lt_sqrt_one_add_sq ξ)).1
  linarith

/-- Conjugate radical identity $(\sqrt{1+\xi^2} - \xi)(\sqrt{1+\xi^2} + \xi) = 1$. -/
theorem sqrt_one_add_sq_sub_mul_add (ξ : ℝ) :
    (Real.sqrt (1 + ξ ^ 2) - ξ) * (Real.sqrt (1 + ξ ^ 2) + ξ) = 1 := by
  have hpos : (0 : ℝ) ≤ 1 + ξ ^ 2 := by positivity
  calc (Real.sqrt (1 + ξ ^ 2) - ξ) * (Real.sqrt (1 + ξ ^ 2) + ξ)
      = (Real.sqrt (1 + ξ ^ 2)) ^ 2 - ξ ^ 2 := by ring
    _ = (1 + ξ ^ 2) - ξ ^ 2 := by rw [Real.sq_sqrt hpos]
    _ = 1 := by ring

/-- Rationalized form $\phi(\xi) = \frac{\xi}{\sqrt{1+\xi^2} + \xi}$. -/
theorem eulerPhi_eq_div (ξ : ℝ) :
    eulerPhi ξ = ξ / (Real.sqrt (1 + ξ ^ 2) + ξ) := by
  have hadd : Real.sqrt (1 + ξ ^ 2) + ξ ≠ 0 := (sqrt_one_add_sq_add_pos ξ).ne'
  rw [eulerPhi_apply, eq_div_iff hadd]
  calc (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2) * (Real.sqrt (1 + ξ ^ 2) + ξ)
      = ξ * ((Real.sqrt (1 + ξ ^ 2) - ξ) * (Real.sqrt (1 + ξ ^ 2) + ξ)) := by ring
    _ = ξ := by rw [sqrt_one_add_sq_sub_mul_add, mul_one]

/-- Factorized form $\phi(\xi) = \xi (\sqrt{1+\xi^2} - \xi)$. -/
theorem eulerPhi_eq_mul_sub (ξ : ℝ) :
    eulerPhi ξ = ξ * (Real.sqrt (1 + ξ ^ 2) - ξ) := by
  rw [eulerPhi_apply]; ring

/-- For $\xi > 0$, $\phi(\xi) > 0$. -/
theorem eulerPhi_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < eulerPhi ξ := by
  rw [eulerPhi_eq_mul_sub]
  exact mul_pos hξ (sqrt_one_add_sq_sub_pos ξ)

/-- For $\xi \ge 0$, $\phi(\xi) \ge 0$. -/
theorem eulerPhi_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ eulerPhi ξ := by
  rw [eulerPhi_eq_mul_sub]
  exact mul_nonneg hξ (sqrt_one_add_sq_sub_pos ξ).le

/-- For $\xi < 0$, $\phi(\xi) < 0$. -/
theorem eulerPhi_neg {ξ : ℝ} (hξ : ξ < 0) : eulerPhi ξ < 0 := by
  rw [eulerPhi_eq_mul_sub]
  exact mul_neg_of_neg_of_pos hξ (sqrt_one_add_sq_sub_pos ξ)

/-- Opposite-point difference $\phi(-\sigma) - \phi(\sigma) = -2\sigma \sqrt{1+\sigma^2}$. -/
theorem eulerPhi_neg_sub_self (σ : ℝ) :
    eulerPhi (-σ) - eulerPhi σ = -2 * σ * Real.sqrt (1 + σ ^ 2) := by
  simp only [eulerPhi_apply, neg_sq]
  ring

/-- Key square identity $1 - 2\phi(\xi) = (\sqrt{1+\xi^2} - \xi)^2$ governing the conical constant
$k_0 = \frac{1}{1-2\phi(\xi_0)}(V_0^2/2 + E_0)$ in `\eqref{sol-con}`. -/
theorem one_sub_two_mul_eulerPhi (ξ : ℝ) :
    1 - 2 * eulerPhi ξ = (Real.sqrt (1 + ξ ^ 2) - ξ) ^ 2 := by
  have hpos : (0 : ℝ) ≤ 1 + ξ ^ 2 := by positivity
  rw [eulerPhi_apply]
  calc 1 - 2 * (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2)
      = (1 + ξ ^ 2) - 2 * ξ * Real.sqrt (1 + ξ ^ 2) + ξ ^ 2 := by ring
    _ = (Real.sqrt (1 + ξ ^ 2)) ^ 2 - 2 * ξ * Real.sqrt (1 + ξ ^ 2) + ξ ^ 2 := by
        rw [Real.sq_sqrt hpos]
    _ = (Real.sqrt (1 + ξ ^ 2) - ξ) ^ 2 := by ring

/-- For all $\xi \in \mathbb{R}$, $1 - 2\phi(\xi) > 0$. -/
theorem one_sub_two_mul_eulerPhi_pos (ξ : ℝ) : 0 < 1 - 2 * eulerPhi ξ := by
  rw [one_sub_two_mul_eulerPhi]
  exact sq_pos_of_pos (sqrt_one_add_sq_sub_pos ξ)

/-- For all $\xi \in \mathbb{R}$, $\phi(\xi) < \frac{1}{2}$. -/
theorem eulerPhi_lt_half (ξ : ℝ) : eulerPhi ξ < 1 / 2 := by
  linarith [one_sub_two_mul_eulerPhi_pos ξ]

/-- Derivative of $\xi \mapsto \sqrt{1+\xi^2}$ is $\frac{\xi}{\sqrt{1+\xi^2}}$. -/
theorem hasDerivAt_sqrt_one_add_sq (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (ξ / Real.sqrt (1 + ξ ^ 2)) ξ := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
    (hasDerivAt_id ξ).pow 2
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * ξ) ξ := by
    convert hsq.const_add 1 using 1; ring
  convert hinner.sqrt hpos.ne' using 1
  ring

/-- Explicit first derivative of $\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2$:
$$\phi'(\xi) = \frac{1+2\xi^2}{\sqrt{1+\xi^2}} - 2\xi.$$ -/
theorem hasDerivAt_eulerPhi (ξ : ℝ) :
    HasDerivAt eulerPhi ((1 + 2 * ξ ^ 2) / Real.sqrt (1 + ξ ^ 2) - 2 * ξ) ξ := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + ξ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.sqrt (1 + s ^ 2))
      (1 * Real.sqrt (1 + ξ ^ 2) + ξ * (ξ / Real.sqrt (1 + ξ ^ 2))) ξ :=
    (hasDerivAt_id ξ).mul (hasDerivAt_sqrt_one_add_sq ξ)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
    (hasDerivAt_id ξ).pow 2
  refine (h1.sub h2).congr_deriv ?_
  have hsq : (Real.sqrt (1 + ξ ^ 2)) ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt hpos.le
  calc 1 * Real.sqrt (1 + ξ ^ 2) + ξ * (ξ / Real.sqrt (1 + ξ ^ 2)) - 2 * ξ ^ (2 - 1) * 1
      = ((Real.sqrt (1 + ξ ^ 2)) ^ 2 + ξ ^ 2) / Real.sqrt (1 + ξ ^ 2) - 2 * ξ := by
        field_simp [hsqrt]; ring
    _ = (1 + 2 * ξ ^ 2) / Real.sqrt (1 + ξ ^ 2) - 2 * ξ := by
        rw [hsq]; ring

theorem differentiable_eulerPhi : Differentiable ℝ eulerPhi :=
  fun ξ ↦ (hasDerivAt_eulerPhi ξ).differentiableAt

@[simp, grind =]
theorem deriv_eulerPhi (ξ : ℝ) :
    deriv eulerPhi ξ = (1 + 2 * ξ ^ 2) / Real.sqrt (1 + ξ ^ 2) - 2 * ξ :=
  (hasDerivAt_eulerPhi ξ).deriv

theorem deriv_eulerPhi_zero : deriv eulerPhi 0 = 1 := by
  simp [deriv_eulerPhi]

/-- Square factorization of $\phi'(\xi)$:
$$\phi'(\xi) = \frac{(\sqrt{1+\xi^2} - \xi)^2}{\sqrt{1+\xi^2}}
  = \frac{1 - 2\phi(\xi)}{\sqrt{1+\xi^2}}.$$ -/
theorem deriv_eulerPhi_eq_sq_div (ξ : ℝ) :
    deriv eulerPhi ξ = (Real.sqrt (1 + ξ ^ 2) - ξ) ^ 2 / Real.sqrt (1 + ξ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + ξ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [deriv_eulerPhi, ← one_sub_two_mul_eulerPhi, eulerPhi_apply]
  rw [div_sub' hsqrt, div_eq_div_iff hsqrt hsqrt]
  ring

/-- For all $\xi \in \mathbb{R}$, $\phi'(\xi) > 0$. -/
theorem deriv_eulerPhi_pos (ξ : ℝ) : 0 < deriv eulerPhi ξ := by
  rw [deriv_eulerPhi_eq_sq_div]
  exact div_pos (sq_pos_of_pos (sqrt_one_add_sq_sub_pos ξ)) (Real.sqrt_pos.2 (by positivity))

/-- The profile function $\phi(\xi)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_eulerPhi : StrictMono eulerPhi :=
  strictMono_of_deriv_pos deriv_eulerPhi_pos

/-- Fundamental first-order ODE identity satisfied by $\phi(\xi)$:
$$\xi(1+\xi^2)\phi'(\xi) - (1+2\xi^2)\phi(\xi) = -\xi^2.$$ -/
theorem eulerPhi_ode_identity (ξ : ℝ) :
    ξ * (1 + ξ ^ 2) * deriv eulerPhi ξ - (1 + 2 * ξ ^ 2) * eulerPhi ξ = -ξ ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + ξ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [deriv_eulerPhi, eulerPhi_apply]
  have h2 : (1 + ξ ^ 2) * ((1 + 2 * ξ ^ 2) / Real.sqrt (1 + ξ ^ 2)) =
      Real.sqrt (1 + ξ ^ 2) * (1 + 2 * ξ ^ 2) := by
    rw [← mul_div_assoc, div_eq_iff hsqrt]
    calc (1 + ξ ^ 2) * (1 + 2 * ξ ^ 2)
        = (Real.sqrt (1 + ξ ^ 2)) ^ 2 * (1 + 2 * ξ ^ 2) := by rw [Real.sq_sqrt hpos.le]
      _ = Real.sqrt (1 + ξ ^ 2) * (1 + 2 * ξ ^ 2) * Real.sqrt (1 + ξ ^ 2) := by ring
  calc ξ * (1 + ξ ^ 2) * ((1 + 2 * ξ ^ 2) / Real.sqrt (1 + ξ ^ 2) - 2 * ξ) -
        (1 + 2 * ξ ^ 2) * (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2)
      = ξ * ((1 + ξ ^ 2) * ((1 + 2 * ξ ^ 2) / Real.sqrt (1 + ξ ^ 2))) -
        2 * ξ ^ 2 * (1 + ξ ^ 2) -
        (1 + 2 * ξ ^ 2) * (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2) := by ring
    _ = ξ * (Real.sqrt (1 + ξ ^ 2) * (1 + 2 * ξ ^ 2)) -
        2 * ξ ^ 2 * (1 + ξ ^ 2) -
        (1 + 2 * ξ ^ 2) * (ξ * Real.sqrt (1 + ξ ^ 2) - ξ ^ 2) := by rw [h2]
    _ = -ξ ^ 2 := by ring

/-- Exact quotient formula
$\frac{\phi(\sigma)}{\sigma \phi'(\sigma)} = 1 + \sigma^2 + \sigma \sqrt{1+\sigma^2}$
for $\sigma \neq 0$, used in the Rankine–Hugoniot jump relation `\eqref{j2}`. -/
theorem eulerPhi_div_mul_deriv_eulerPhi {σ : ℝ} (hσ : σ ≠ 0) :
    eulerPhi σ / (σ * deriv eulerPhi σ) = 1 + σ ^ 2 + σ * Real.sqrt (1 + σ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + σ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsub : Real.sqrt (1 + σ ^ 2) - σ ≠ 0 := (sqrt_one_add_sq_sub_pos σ).ne'
  rw [eulerPhi_eq_mul_sub, deriv_eulerPhi_eq_sq_div]
  have hcalc : σ * (Real.sqrt (1 + σ ^ 2) - σ) /
      (σ * ((Real.sqrt (1 + σ ^ 2) - σ) ^ 2 / Real.sqrt (1 + σ ^ 2))) =
      Real.sqrt (1 + σ ^ 2) / (Real.sqrt (1 + σ ^ 2) - σ) := by
    field_simp [hσ, hsqrt, hsub]
  rw [hcalc, div_eq_iff hsub]
  calc Real.sqrt (1 + σ ^ 2)
      = Real.sqrt (1 + σ ^ 2) *
          ((Real.sqrt (1 + σ ^ 2) + σ) * (Real.sqrt (1 + σ ^ 2) - σ)) := by
        rw [mul_comm (Real.sqrt (1 + σ ^ 2) + σ), sqrt_one_add_sq_sub_mul_add, mul_one]
    _ = ((Real.sqrt (1 + σ ^ 2)) ^ 2 + σ * Real.sqrt (1 + σ ^ 2)) *
          (Real.sqrt (1 + σ ^ 2) - σ) := by ring
    _ = (1 + σ ^ 2 + σ * Real.sqrt (1 + σ ^ 2)) * (Real.sqrt (1 + σ ^ 2) - σ) := by
        rw [Real.sq_sqrt hpos.le]

/-- Explicit second derivative of $\phi(\xi)$:
$$\phi''(\xi) = \frac{3\xi + 2\xi^3}{(1+\xi^2)^{3/2}} - 2.$$ -/
theorem hasDerivAt_deriv_eulerPhi (ξ : ℝ) :
    HasDerivAt (deriv eulerPhi)
      ((3 * ξ + 2 * ξ ^ 3) / (Real.sqrt (1 + ξ ^ 2)) ^ 3 - 2) ξ := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + ξ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
    (hasDerivAt_id ξ).pow 2
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s ^ 2) (4 * ξ) ξ := by
    convert (hsq.const_mul 2).const_add 1 using 1; ring
  have hquot : HasDerivAt (fun s : ℝ ↦ (1 + 2 * s ^ 2) / Real.sqrt (1 + s ^ 2))
      ((4 * ξ * Real.sqrt (1 + ξ ^ 2) - (1 + 2 * ξ ^ 2) * (ξ / Real.sqrt (1 + ξ ^ 2))) /
        (Real.sqrt (1 + ξ ^ 2)) ^ 2) ξ :=
    hnum.div (hasDerivAt_sqrt_one_add_sq ξ) hsqrt
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 ξ := by
    simpa using (hasDerivAt_id ξ).const_mul 2
  have hmain := (hquot.sub hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (deriv_eulerPhi s))
  refine hmain.congr_deriv ?_
  have hsq_sqrt : (Real.sqrt (1 + ξ ^ 2)) ^ 2 = 1 + ξ ^ 2 := Real.sq_sqrt hpos.le
  congr 1
  have hnum_eq :
      (4 * ξ * Real.sqrt (1 + ξ ^ 2) - (1 + 2 * ξ ^ 2) * (ξ / Real.sqrt (1 + ξ ^ 2))) *
        Real.sqrt (1 + ξ ^ 2) = 3 * ξ + 2 * ξ ^ 3 := by
    calc (4 * ξ * Real.sqrt (1 + ξ ^ 2) - (1 + 2 * ξ ^ 2) * (ξ / Real.sqrt (1 + ξ ^ 2))) *
          Real.sqrt (1 + ξ ^ 2)
        = 4 * ξ * (Real.sqrt (1 + ξ ^ 2)) ^ 2 -
            (1 + 2 * ξ ^ 2) * (ξ / Real.sqrt (1 + ξ ^ 2) * Real.sqrt (1 + ξ ^ 2)) := by ring
      _ = 4 * ξ * (1 + ξ ^ 2) - (1 + 2 * ξ ^ 2) * ξ := by
          rw [hsq_sqrt, div_mul_cancel₀ _ hsqrt]
      _ = 3 * ξ + 2 * ξ ^ 3 := by ring
  rw [div_eq_div_iff (pow_ne_zero 2 hsqrt) (pow_ne_zero 3 hsqrt)]
  calc (4 * ξ * Real.sqrt (1 + ξ ^ 2) - (1 + 2 * ξ ^ 2) * (ξ / Real.sqrt (1 + ξ ^ 2))) *
        Real.sqrt (1 + ξ ^ 2) ^ 3
      = ((4 * ξ * Real.sqrt (1 + ξ ^ 2) - (1 + 2 * ξ ^ 2) * (ξ / Real.sqrt (1 + ξ ^ 2))) *
          Real.sqrt (1 + ξ ^ 2)) * Real.sqrt (1 + ξ ^ 2) ^ 2 := by ring
    _ = (3 * ξ + 2 * ξ ^ 3) * Real.sqrt (1 + ξ ^ 2) ^ 2 := by rw [hnum_eq]

theorem differentiable_deriv_eulerPhi : Differentiable ℝ (deriv eulerPhi) :=
  fun ξ ↦ (hasDerivAt_deriv_eulerPhi ξ).differentiableAt

@[simp, grind =]
theorem deriv2_eulerPhi (ξ : ℝ) :
    deriv (deriv eulerPhi) ξ = (3 * ξ + 2 * ξ ^ 3) / (Real.sqrt (1 + ξ ^ 2)) ^ 3 - 2 :=
  (hasDerivAt_deriv_eulerPhi ξ).deriv

/-- Algebraic bound $|3\xi + 2\xi^3| < 2(1+\xi^2)^{3/2}$ for all $\xi \in \mathbb{R}$, resulting
from $4(1+\xi^2)^3 - (3\xi + 2\xi^3)^2 = 4 + 3\xi^2 > 0$. -/
private lemma abs_three_add_two_cube_lt (ξ : ℝ) :
    |3 * ξ + 2 * ξ ^ 3| < 2 * (Real.sqrt (1 + ξ ^ 2)) ^ 3 := by
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hrhs : 0 < 2 * (Real.sqrt (1 + ξ ^ 2)) ^ 3 := by positivity
  rw [← abs_of_pos hrhs, ← sq_lt_sq]
  have hsq : (2 * (Real.sqrt (1 + ξ ^ 2)) ^ 3) ^ 2 = 4 * (1 + ξ ^ 2) ^ 3 := by
    calc (2 * (Real.sqrt (1 + ξ ^ 2)) ^ 3) ^ 2
        = 4 * ((Real.sqrt (1 + ξ ^ 2)) ^ 2) ^ 3 := by ring
      _ = 4 * (1 + ξ ^ 2) ^ 3 := by rw [Real.sq_sqrt hpos.le]
  rw [hsq]
  have hdiff : 4 * (1 + ξ ^ 2) ^ 3 - (3 * ξ + 2 * ξ ^ 3) ^ 2 = 4 + 3 * ξ ^ 2 := by ring
  linarith [sq_nonneg ξ]

/-- For all $\xi \in \mathbb{R}$, $\phi''(\xi) < 0$. -/
theorem deriv2_eulerPhi_neg (ξ : ℝ) : deriv (deriv eulerPhi) ξ < 0 := by
  have hpos : 0 < (Real.sqrt (1 + ξ ^ 2)) ^ 3 := by positivity
  rw [deriv2_eulerPhi, sub_lt_zero, div_lt_iff₀ hpos]
  exact (le_abs_self _).trans_lt (abs_three_add_two_cube_lt ξ)

/-- For all $\xi \in \mathbb{R}$, $\phi''(\xi) > -4$. -/
theorem gt_neg_four_deriv2_eulerPhi (ξ : ℝ) : -4 < deriv (deriv eulerPhi) ξ := by
  have hpos : 0 < (Real.sqrt (1 + ξ ^ 2)) ^ 3 := by positivity
  rw [deriv2_eulerPhi]
  have hlt : -(2 * (Real.sqrt (1 + ξ ^ 2)) ^ 3) < 3 * ξ + 2 * ξ ^ 3 :=
    (abs_lt.1 (abs_three_add_two_cube_lt ξ)).1
  have hdiv : -2 < (3 * ξ + 2 * ξ ^ 3) / (Real.sqrt (1 + ξ ^ 2)) ^ 3 := by
    rw [lt_div_iff₀ hpos]
    linarith
  linarith

/-- The derivative $\phi'$ is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_deriv_eulerPhi : StrictAnti (deriv eulerPhi) :=
  strictAnti_of_deriv_neg deriv2_eulerPhi_neg

/-- Secant-to-tangent inequality from strict concavity of $\phi$: for any $\xi_0 < \sigma$,
$$\frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0 - \sigma} > \phi'(\sigma).$$ -/
theorem deriv_eulerPhi_lt_secant {ξ₀ σ : ℝ} (hlt : ξ₀ < σ) :
    deriv eulerPhi σ < (eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ) := by
  have hmvt : ∃ c ∈ Ioo ξ₀ σ,
      deriv eulerPhi c = (eulerPhi σ - eulerPhi ξ₀) / (σ - ξ₀) :=
    exists_deriv_eq_slope eulerPhi hlt
      differentiable_eulerPhi.continuous.continuousOn
      differentiable_eulerPhi.differentiableOn
  rcases hmvt with ⟨c, hc, hce⟩
  have hanti : deriv eulerPhi σ < deriv eulerPhi c := strictAnti_deriv_eulerPhi hc.2
  have hslope : (eulerPhi σ - eulerPhi ξ₀) / (σ - ξ₀) =
      (eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ) := by
    rw [← neg_sub σ ξ₀, ← neg_sub (eulerPhi σ) (eulerPhi ξ₀), neg_div_neg_eq]
  linarith

/-- Secant-to-left-tangent inequality from strict concavity of $\phi$: for any $\xi_0 < \sigma$,
$$\frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0 - \sigma} < \phi'(\xi_0).$$ -/
theorem secant_lt_deriv_eulerPhi_left {ξ₀ σ : ℝ} (hlt : ξ₀ < σ) :
    (eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ) < deriv eulerPhi ξ₀ := by
  have hmvt : ∃ c ∈ Ioo ξ₀ σ,
      deriv eulerPhi c = (eulerPhi σ - eulerPhi ξ₀) / (σ - ξ₀) :=
    exists_deriv_eq_slope eulerPhi hlt
      differentiable_eulerPhi.continuous.continuousOn
      differentiable_eulerPhi.differentiableOn
  rcases hmvt with ⟨c, hc, hce⟩
  have hanti : deriv eulerPhi c < deriv eulerPhi ξ₀ := strictAnti_deriv_eulerPhi hc.1
  have hslope : (eulerPhi σ - eulerPhi ξ₀) / (σ - ξ₀) =
      (eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ) := by
    rw [← neg_sub σ ξ₀, ← neg_sub (eulerPhi σ) (eulerPhi ξ₀), neg_div_neg_eq]
  linarith

/-! ### 2. Continuous solutions of the self-similar Euler system (`\eqref{sol-eul}`) -/

/-- From `\eqref{v-eq}` ($V'(\xi)\theta(\xi) = 0$), at every point $\xi$ where the self-similar
Euler ODE system holds, either $V'(\xi) = 0$ or $\theta(\xi) = 0$ (Section 3.1, line 136). -/
theorem deriv_swirl_eq_zero_or_stream_eq_zero {θ V P : ℝ → ℝ} {ξ : ℝ}
    (h : IsSelfSimilarEulerODEAt θ V P ξ) :
    deriv V ξ = 0 ∨ θ ξ = 0 := by
  rw [isSelfSimilarEulerODEAt_iff] at h
  exact mul_eq_zero.1 h.2.1

/-- If $\theta(\xi) \neq 0$ and the self-similar Euler ODE holds at $\xi$, then $V'(\xi) = 0$
(Section 3.1, lines 136–139). -/
theorem deriv_swirl_eq_zero_of_stream_ne_zero {θ V P : ℝ → ℝ} {ξ : ℝ}
    (h : IsSelfSimilarEulerODEAt θ V P ξ) (hθ : θ ξ ≠ 0) :
    deriv V ξ = 0 :=
  (deriv_swirl_eq_zero_or_stream_eq_zero h).resolve_right hθ

/-- Constant $k_0 = E_0 + \frac{V_0^2}{2}$ parametrizing the continuous self-similar Euler solution
family `\eqref{sol-eul}` (Section 3.1, line 146). -/
def eulerConstK0 (E₀ V₀ : ℝ) : ℝ :=
  E₀ + V₀ ^ 2 / 2

@[simp, grind =]
theorem eulerConstK0_apply (E₀ V₀ : ℝ) :
    eulerConstK0 E₀ V₀ = E₀ + V₀ ^ 2 / 2 := by rfl

/-- Squared stream-function profile $\theta^2(\xi) = 2 k_0 \phi(\xi)$ of the continuous
self-similar Euler solution family `\eqref{sol-eul}` (Section 3.1, line 143). -/
def continuousEulerStreamSq (E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  2 * eulerConstK0 E₀ V₀ * eulerPhi ξ

@[simp, grind =]
theorem continuousEulerStreamSq_apply (E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousEulerStreamSq E₀ V₀ ξ = 2 * eulerConstK0 E₀ V₀ * eulerPhi ξ := by rfl

theorem continuousEulerStreamSq_zero (E₀ V₀ : ℝ) :
    continuousEulerStreamSq E₀ V₀ 0 = 0 := by
  simp [continuousEulerStreamSq_apply]

/-- Positive branch $\theta(\xi) = \sqrt{2 k_0 \phi(\xi)}$ of the continuous self-similar Euler
stream function `\eqref{sol-eul}` (Fig. 1 left, lines 143, 148). -/
def continuousEulerStreamPos (E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * eulerConstK0 E₀ V₀ * eulerPhi ξ)

@[simp, grind =]
theorem continuousEulerStreamPos_apply (E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousEulerStreamPos E₀ V₀ ξ =
      Real.sqrt (2 * eulerConstK0 E₀ V₀ * eulerPhi ξ) := by rfl

/-- Negative branch $\theta(\xi) = -\sqrt{2 k_0 \phi(\xi)}$ of the continuous self-similar Euler
stream function `\eqref{sol-eul}` (Fig. 1 right, lines 143, 148). -/
def continuousEulerStreamNeg (E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  -Real.sqrt (2 * eulerConstK0 E₀ V₀ * eulerPhi ξ)

@[simp, grind =]
theorem continuousEulerStreamNeg_apply (E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousEulerStreamNeg E₀ V₀ ξ =
      -Real.sqrt (2 * eulerConstK0 E₀ V₀ * eulerPhi ξ) := by rfl

theorem continuousEulerStreamPos_zero (E₀ V₀ : ℝ) :
    continuousEulerStreamPos E₀ V₀ 0 = 0 := by
  simp [continuousEulerStreamPos_apply]

theorem continuousEulerStreamNeg_zero (E₀ V₀ : ℝ) :
    continuousEulerStreamNeg E₀ V₀ 0 = 0 := by
  simp [continuousEulerStreamNeg_apply]

/-- For $k_0 = E_0 + V_0^2/2 \ge 0$ and $\xi \ge 0$, both signed branches $\theta_\pm(\xi)$ satisfy
`\eqref{sol-eul}`: $\theta_\pm^2(\xi) = 2 k_0 \phi(\xi)$. -/
theorem sq_continuousEulerStreamPos {E₀ V₀ ξ : ℝ}
    (hk : 0 ≤ eulerConstK0 E₀ V₀) (hξ : 0 ≤ ξ) :
    (continuousEulerStreamPos E₀ V₀ ξ) ^ 2 = 2 * eulerConstK0 E₀ V₀ * eulerPhi ξ := by
  rw [continuousEulerStreamPos_apply, Real.sq_sqrt]
  exact mul_nonneg (mul_nonneg zero_le_two hk) (eulerPhi_nonneg hξ)

theorem sq_continuousEulerStreamNeg {E₀ V₀ ξ : ℝ}
    (hk : 0 ≤ eulerConstK0 E₀ V₀) (hξ : 0 ≤ ξ) :
    (continuousEulerStreamNeg E₀ V₀ ξ) ^ 2 = 2 * eulerConstK0 E₀ V₀ * eulerPhi ξ := by
  rw [continuousEulerStreamNeg_apply, neg_sq, Real.sq_sqrt]
  exact mul_nonneg (mul_nonneg zero_le_two hk) (eulerPhi_nonneg hξ)

/-- Pressure profile $P(\xi) = E_0 - 2 k_0 \phi(\xi) + \xi k_0 \phi'(\xi)$ corresponding to the
continuous self-similar Euler solution `\eqref{sol-eul}` with $P(0) = E_0$ (Section 3.1,
lines 140–146). -/
def continuousEulerPressure (E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  E₀ - 2 * eulerConstK0 E₀ V₀ * eulerPhi ξ + ξ * eulerConstK0 E₀ V₀ * deriv eulerPhi ξ

@[simp, grind =]
theorem continuousEulerPressure_apply (E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousEulerPressure E₀ V₀ ξ =
      E₀ - 2 * eulerConstK0 E₀ V₀ * eulerPhi ξ +
        ξ * eulerConstK0 E₀ V₀ * deriv eulerPhi ξ := by rfl

theorem continuousEulerPressure_zero (E₀ V₀ : ℝ) :
    continuousEulerPressure E₀ V₀ 0 = E₀ := by
  simp [continuousEulerPressure_apply]

/-- Fundamental energy identity for the continuous Euler pressure profile:
$$k_0 \phi(\xi) + (1+\xi^2) P(\xi) = E_0 - \frac{V_0^2}{2}\xi^2.$$ -/
theorem continuousEulerPressure_energy_identity (E₀ V₀ ξ : ℝ) :
    eulerConstK0 E₀ V₀ * eulerPhi ξ + (1 + ξ ^ 2) * continuousEulerPressure E₀ V₀ ξ =
      E₀ - V₀ ^ 2 / 2 * ξ ^ 2 := by
  have hode := eulerPhi_ode_identity ξ
  rw [continuousEulerPressure_apply, eulerConstK0_apply]
  calc (E₀ + V₀ ^ 2 / 2) * eulerPhi ξ +
        (1 + ξ ^ 2) * (E₀ - 2 * (E₀ + V₀ ^ 2 / 2) * eulerPhi ξ +
          ξ * (E₀ + V₀ ^ 2 / 2) * deriv eulerPhi ξ)
      = E₀ * (1 + ξ ^ 2) +
          (E₀ + V₀ ^ 2 / 2) * (ξ * (1 + ξ ^ 2) * deriv eulerPhi ξ -
            (1 + 2 * ξ ^ 2) * eulerPhi ξ) := by ring
    _ = E₀ * (1 + ξ ^ 2) + (E₀ + V₀ ^ 2 / 2) * (-ξ ^ 2) := by rw [hode]
    _ = E₀ - V₀ ^ 2 / 2 * ξ ^ 2 := by ring

/-- The positive continuous Euler solution $(\theta_+, V_0, P)$ of `\eqref{sol-eul}` satisfies the
stationary self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}` at every $\xi > 0$ when
$k_0 = E_0 + V_0^2/2 > 0$. -/
theorem isSelfSimilarEulerODEAt_continuousEulerStreamPos {E₀ V₀ ξ : ℝ}
    (hk : 0 < eulerConstK0 E₀ V₀) (hξ : 0 < ξ) :
    IsSelfSimilarEulerODEAt (continuousEulerStreamPos E₀ V₀) (fun _ ↦ V₀)
      (continuousEulerPressure E₀ V₀) ξ := by
  rw [isSelfSimilarEulerODEAt_iff]
  have hhalf_eq : (fun s ↦ (continuousEulerStreamPos E₀ V₀ s) ^ 2 / 2) =ᶠ[𝓝 ξ]
      (fun s ↦ eulerConstK0 E₀ V₀ * eulerPhi s) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    rw [sq_continuousEulerStreamPos hk.le (le_of_lt hs)]
    ring
  have henergy_eq : selfSimilarEnergyBracket (continuousEulerStreamPos E₀ V₀)
        (continuousEulerPressure E₀ V₀) =ᶠ[𝓝 ξ]
      (fun s ↦ E₀ - V₀ ^ 2 / 2 * s ^ 2) := by
    filter_upwards [hhalf_eq] with s hs
    rw [selfSimilarEnergyBracket_apply, hs, continuousEulerPressure_energy_identity]
  have hmom_eq : selfSimilarMomentumFlux (continuousEulerStreamPos E₀ V₀)
        (continuousEulerPressure E₀ V₀) =ᶠ[𝓝 ξ]
      (fun _ ↦ E₀) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    have hloc : (fun r ↦ (continuousEulerStreamPos E₀ V₀ r) ^ 2 / 2) =ᶠ[𝓝 s]
        (fun r ↦ eulerConstK0 E₀ V₀ * eulerPhi r) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      rw [sq_continuousEulerStreamPos hk.le (le_of_lt hr)]
      ring
    have hd : deriv (fun r ↦ (continuousEulerStreamPos E₀ V₀ r) ^ 2 / 2) s =
        eulerConstK0 E₀ V₀ * deriv eulerPhi s := by
      rw [hloc.deriv_eq]
      exact ((differentiable_eulerPhi s).hasDerivAt.const_mul (eulerConstK0 E₀ V₀)).deriv
    rw [selfSimilarMomentumFlux_apply, sq_continuousEulerStreamPos hk.le (le_of_lt hs),
      hd, continuousEulerPressure_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [henergy_eq.deriv_eq]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
      (hasDerivAt_id ξ).pow 2
    have hd : HasDerivAt (fun s : ℝ ↦ E₀ - V₀ ^ 2 / 2 * s ^ 2)
        (0 - V₀ ^ 2 / 2 * (2 * ξ ^ (2 - 1) * 1)) ξ :=
      (hasDerivAt_const ξ E₀).sub (hsq.const_mul (V₀ ^ 2 / 2))
    rw [hd.deriv]
    ring
  · simp
  · rw [hmom_eq.deriv_eq, deriv_const]

/-- The negative continuous Euler solution $(\theta_-, V_0, P)$ of `\eqref{sol-eul}` satisfies the
stationary self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}` at every $\xi > 0$ when
$k_0 = E_0 + V_0^2/2 > 0$. -/
theorem isSelfSimilarEulerODEAt_continuousEulerStreamNeg {E₀ V₀ ξ : ℝ}
    (hk : 0 < eulerConstK0 E₀ V₀) (hξ : 0 < ξ) :
    IsSelfSimilarEulerODEAt (continuousEulerStreamNeg E₀ V₀) (fun _ ↦ V₀)
      (continuousEulerPressure E₀ V₀) ξ := by
  have henergy : selfSimilarEnergyBracket (continuousEulerStreamNeg E₀ V₀)
      (continuousEulerPressure E₀ V₀) =
      selfSimilarEnergyBracket (continuousEulerStreamPos E₀ V₀)
        (continuousEulerPressure E₀ V₀) := by
    ext s; simp [selfSimilarEnergyBracket_apply, continuousEulerStreamNeg_apply,
      continuousEulerStreamPos_apply]
  have hmom : selfSimilarMomentumFlux (continuousEulerStreamNeg E₀ V₀)
      (continuousEulerPressure E₀ V₀) =
      selfSimilarMomentumFlux (continuousEulerStreamPos E₀ V₀)
        (continuousEulerPressure E₀ V₀) := by
    ext s; simp [selfSimilarMomentumFlux_apply, continuousEulerStreamNeg_apply,
      continuousEulerStreamPos_apply]
  have hpos := isSelfSimilarEulerODEAt_continuousEulerStreamPos hk hξ
  rw [isSelfSimilarEulerODEAt_iff] at hpos ⊢
  refine ⟨by rw [henergy, hpos.1], by simp, by rw [hmom, hpos.2.2]⟩

end Papers.arxiv_2301_11090
end
