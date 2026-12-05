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

public import Papers.arxiv_2301_11090.HalfLineDiscontinuous

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Axisymmetric Self-Similar Conical Flows and Conical Jump Profiles

Formalizes Section 4.1 ("Continuous Solutions", `\eqref{sol-con}`) and the conical jump relation
`\eqref{jump-con}` and auxiliary functions $J_{\mathrm{con}}(\xi)$ and $F(\xi)$ of Section 4.2 of
Katsaounis–Mousikou–Tzavaras (`arXiv:2301.11090v1`):
* **Section 4.1 (Continuous Solutions)**: solutions of `\eqref{theta-eq}`–`\eqref{p-eq}` on a
  conical domain $[\xi_0, \infty)$ for $\xi_0 \in \mathbb{R}$ under no-penetration boundary
  conditions $W(\xi_0) - \xi_0 U(\xi_0) = 0$ ($\theta(\xi_0) = 0$) and $U(\xi) \to 0$ as
  $\xi \to \infty$, yielding the explicit family `\eqref{sol-con}`:
  $$\frac{\theta^2(\xi)}{2} = k_0 (\phi(\xi) - \phi(\xi_0)), \qquad V(\xi) = V_0,$$
  with $E_0 = \frac{1}{\sqrt{1+\xi_0^2}+\xi_0}\left(P(\xi_0)\sqrt{1+\xi_0^2} -
  \frac{V_0^2}{2}\xi_0\right)$ and $k_0 = \frac{1}{1-2\phi(\xi_0)}\left(\frac{V_0^2}{2}+E_0\right)
  > 0$.
* **Section 4.2 (Conical Jump Relation and Auxiliary Functions)**: the conical jump relation
  `\eqref{jump-con}`, strict negativity of its rescaled right-hand side for $\xi_0 < \sigma$ and
  $\sigma > 0$, the auxiliary functions
  $F(\xi) = \frac{\phi(\xi) - \phi(\sigma)}{\xi^2 - \sigma^2}$ and
  $J_{\mathrm{con}}(\xi) = (\xi^2 - \sigma^2)(F(\xi) - F(\xi_0))$, and their sign properties in
  Case 1 ($\xi_0 > 0, \xi_0 < \sigma$), Case 2a ($\xi_0 < 0, |\xi_0| < \sigma$), and Case 2b
  ($\xi_0 < 0, |\xi_0| > \sigma > 0$).

## Main declarations

* `conicalConstE0`, `conicalBoundaryPressure`, `conicalConstK0`,
  `continuousConicalStreamPos`, `continuousConicalStreamNeg`, `continuousConicalPressure`,
  `isSelfSimilarEulerODEAt_continuousConicalStreamPos`: continuous conical solution family
  `\eqref{sol-con}`.
* `conicalSlopeF`, `conicalAuxJ`, `conicalAuxJ_eq_mul_sub_conicalSlopeF`,
  `conicalAuxJ_pos_of_abs_lt`, `conicalAuxJ_neg_of_lt_neg`: auxiliary functions $F(\xi)$ and
  $J_{\mathrm{con}}(\xi)$ and their sign theorems in Case 1 and Case 2.
* `conicalJumpRatio`, `conicalScaledJumpRHS`, `conical_jump_relation_eq`,
  `conicalScaledJumpRHS_neg`: conical jump relation `\eqref{jump-con}` and negativity of its
  right-hand side.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 4
  (`\eqref{sol-con}`, `\eqref{th-con}`, `\eqref{jump-con}`, lines 273–358).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Continuous conical self-similar Euler solutions (`\eqref{sol-con}`) -/

/-- Conical parameter
$$E_0 = \frac{1}{\sqrt{1+\xi_0^2}+\xi_0}
  \left(P(\xi_0)\sqrt{1+\xi_0^2} - \frac{V_0^2}{2}\xi_0\right)$$
in `\eqref{sol-con}` (Section 4.1, line 308). -/
def conicalConstE0 (ξ₀ V₀ P₀ : ℝ) : ℝ :=
  (1 / (Real.sqrt (1 + ξ₀ ^ 2) + ξ₀)) *
    (P₀ * Real.sqrt (1 + ξ₀ ^ 2) - V₀ ^ 2 / 2 * ξ₀)

@[simp, grind =]
theorem conicalConstE0_apply (ξ₀ V₀ P₀ : ℝ) :
    conicalConstE0 ξ₀ V₀ P₀ =
      (1 / (Real.sqrt (1 + ξ₀ ^ 2) + ξ₀)) *
        (P₀ * Real.sqrt (1 + ξ₀ ^ 2) - V₀ ^ 2 / 2 * ξ₀) := by rfl

/-- Boundary pressure value
$$P(\xi_0+) = E_0 + \left(\frac{V_0^2}{2} + E_0\right)\frac{\xi_0}{\sqrt{1+\xi_0^2}}$$
in Theorem 2 (Section 4.2, line 336). -/
def conicalBoundaryPressure (ξ₀ E₀ V₀ : ℝ) : ℝ :=
  E₀ + (V₀ ^ 2 / 2 + E₀) * (ξ₀ / Real.sqrt (1 + ξ₀ ^ 2))

@[simp, grind =]
theorem conicalBoundaryPressure_apply (ξ₀ E₀ V₀ : ℝ) :
    conicalBoundaryPressure ξ₀ E₀ V₀ =
      E₀ + (V₀ ^ 2 / 2 + E₀) * (ξ₀ / Real.sqrt (1 + ξ₀ ^ 2)) := by rfl

theorem conicalBoundaryPressure_zero (E₀ V₀ : ℝ) :
    conicalBoundaryPressure 0 E₀ V₀ = E₀ := by
  simp [conicalBoundaryPressure_apply]

/-- Exact inversion between `conicalConstE0` (Section 4.1, line 308) and `conicalBoundaryPressure`
(Theorem 2, line 336). -/
theorem conicalConstE0_conicalBoundaryPressure (ξ₀ E₀ V₀ : ℝ) :
    conicalConstE0 ξ₀ V₀ (conicalBoundaryPressure ξ₀ E₀ V₀) = E₀ := by
  have hpos : (0 : ℝ) < 1 + ξ₀ ^ 2 := by positivity
  have hsqrt : Real.sqrt (1 + ξ₀ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hadd : Real.sqrt (1 + ξ₀ ^ 2) + ξ₀ ≠ 0 := (sqrt_one_add_sq_add_pos ξ₀).ne'
  rw [conicalConstE0_apply, conicalBoundaryPressure_apply]
  have hnum : (E₀ + (V₀ ^ 2 / 2 + E₀) * (ξ₀ / Real.sqrt (1 + ξ₀ ^ 2))) *
      Real.sqrt (1 + ξ₀ ^ 2) - V₀ ^ 2 / 2 * ξ₀ =
      E₀ * (Real.sqrt (1 + ξ₀ ^ 2) + ξ₀) := by
    calc (E₀ + (V₀ ^ 2 / 2 + E₀) * (ξ₀ / Real.sqrt (1 + ξ₀ ^ 2))) *
          Real.sqrt (1 + ξ₀ ^ 2) - V₀ ^ 2 / 2 * ξ₀
        = E₀ * Real.sqrt (1 + ξ₀ ^ 2) +
            (V₀ ^ 2 / 2 + E₀) * (ξ₀ / Real.sqrt (1 + ξ₀ ^ 2) * Real.sqrt (1 + ξ₀ ^ 2)) -
            V₀ ^ 2 / 2 * ξ₀ := by ring
      _ = E₀ * Real.sqrt (1 + ξ₀ ^ 2) + (V₀ ^ 2 / 2 + E₀) * ξ₀ - V₀ ^ 2 / 2 * ξ₀ := by
          rw [div_mul_cancel₀ _ hsqrt]
      _ = E₀ * (Real.sqrt (1 + ξ₀ ^ 2) + ξ₀) := by ring
  rw [hnum]
  field_simp [hadd]

/-- Conical scaling constant
$$k_0 = \frac{1}{1 - 2\phi(\xi_0)}\left(\frac{V_0^2}{2} + E_0\right)$$
in `\eqref{sol-con}` (Section 4.1, line 308). -/
def conicalConstK0 (ξ₀ E₀ V₀ : ℝ) : ℝ :=
  (1 / (1 - 2 * eulerPhi ξ₀)) * (V₀ ^ 2 / 2 + E₀)

@[simp, grind =]
theorem conicalConstK0_apply (ξ₀ E₀ V₀ : ℝ) :
    conicalConstK0 ξ₀ E₀ V₀ =
      (1 / (1 - 2 * eulerPhi ξ₀)) * (V₀ ^ 2 / 2 + E₀) := by rfl

theorem conicalConstK0_zero (E₀ V₀ : ℝ) :
    conicalConstK0 0 E₀ V₀ = eulerConstK0 E₀ V₀ := by
  simp [conicalConstK0_apply, eulerConstK0_apply, add_comm]

/-- Whenever $\frac{V_0^2}{2} + E_0 > 0$, the conical constant $k_0$ in `\eqref{sol-con}` is
strictly positive for every $\xi_0 \in \mathbb{R}$ (Section 4.1, line 308). -/
theorem conicalConstK0_pos {ξ₀ E₀ V₀ : ℝ} (hE : 0 < V₀ ^ 2 / 2 + E₀) :
    0 < conicalConstK0 ξ₀ E₀ V₀ := by
  rw [conicalConstK0_apply]
  exact mul_pos (one_div_pos.2 (one_sub_two_mul_eulerPhi_pos ξ₀)) hE

/-- Positive branch $\theta(\xi) = \sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$ of the continuous
conical Euler solution `\eqref{sol-con}` on $[\xi_0, \infty)$ (Section 4.1, line 305). -/
def continuousConicalStreamPos (ξ₀ E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  Real.sqrt (2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀))

@[simp, grind =]
theorem continuousConicalStreamPos_apply (ξ₀ E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousConicalStreamPos ξ₀ E₀ V₀ ξ =
      Real.sqrt (2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀)) := by rfl

/-- Negative branch $\theta(\xi) = -\sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$ of the continuous
conical Euler solution `\eqref{sol-con}` on $[\xi_0, \infty)$ (Section 4.1, line 305). -/
def continuousConicalStreamNeg (ξ₀ E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  -Real.sqrt (2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀))

@[simp, grind =]
theorem continuousConicalStreamNeg_apply (ξ₀ E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousConicalStreamNeg ξ₀ E₀ V₀ ξ =
      -Real.sqrt (2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀)) := by rfl

theorem continuousConicalStreamPos_self (ξ₀ E₀ V₀ : ℝ) :
    continuousConicalStreamPos ξ₀ E₀ V₀ ξ₀ = 0 := by
  simp [continuousConicalStreamPos_apply]

theorem continuousConicalStreamNeg_self (ξ₀ E₀ V₀ : ℝ) :
    continuousConicalStreamNeg ξ₀ E₀ V₀ ξ₀ = 0 := by
  simp [continuousConicalStreamNeg_apply]

/-- For $\frac{V_0^2}{2} + E_0 \ge 0$ and $\xi \ge \xi_0$, the positive conical stream branch
satisfies `\eqref{sol-con}`: $\frac{\theta^2(\xi)}{2} = k_0 (\phi(\xi) - \phi(\xi_0))$. -/
theorem half_sq_continuousConicalStreamPos {ξ₀ E₀ V₀ ξ : ℝ}
    (hE : 0 ≤ V₀ ^ 2 / 2 + E₀) (hξ : ξ₀ ≤ ξ) :
    (continuousConicalStreamPos ξ₀ E₀ V₀ ξ) ^ 2 / 2 =
      conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) := by
  have hk : 0 ≤ conicalConstK0 ξ₀ E₀ V₀ :=
    mul_nonneg (one_div_nonneg.2 (one_sub_two_mul_eulerPhi_pos ξ₀).le) hE
  have hphi : 0 ≤ eulerPhi ξ - eulerPhi ξ₀ :=
    sub_nonneg.2 (strictMono_eulerPhi.monotone hξ)
  rw [continuousConicalStreamPos_apply, Real.sq_sqrt (by positivity)]
  ring

/-- Conical pressure profile
$$P(\xi) = E_0 - 2 k_0 (\phi(\xi) - \phi(\xi_0)) + \xi k_0 \phi'(\xi)$$
associated with `\eqref{sol-con}` on $[\xi_0, \infty)$. -/
def continuousConicalPressure (ξ₀ E₀ V₀ : ℝ) (ξ : ℝ) : ℝ :=
  E₀ - 2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) +
    ξ * conicalConstK0 ξ₀ E₀ V₀ * deriv eulerPhi ξ

@[simp, grind =]
theorem continuousConicalPressure_apply (ξ₀ E₀ V₀ : ℝ) (ξ : ℝ) :
    continuousConicalPressure ξ₀ E₀ V₀ ξ =
      E₀ - 2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) +
        ξ * conicalConstK0 ξ₀ E₀ V₀ * deriv eulerPhi ξ := by rfl

/-- At the cone boundary $\xi = \xi_0$, `continuousConicalPressure` takes the exact boundary value
$P(\xi_0) = E_0 + \left(\frac{V_0^2}{2} + E_0\right)\frac{\xi_0}{\sqrt{1+\xi_0^2}}$ of Theorem 2
(line 336). -/
theorem continuousConicalPressure_self (ξ₀ E₀ V₀ : ℝ) :
    continuousConicalPressure ξ₀ E₀ V₀ ξ₀ = conicalBoundaryPressure ξ₀ E₀ V₀ := by
  have h1 : 1 - 2 * eulerPhi ξ₀ ≠ 0 := (one_sub_two_mul_eulerPhi_pos ξ₀).ne'
  rw [continuousConicalPressure_apply, sub_self, mul_zero, sub_zero,
    conicalBoundaryPressure_apply, conicalConstK0_apply, deriv_eulerPhi_eq_sq_div,
    ← one_sub_two_mul_eulerPhi]
  field_simp [h1]

/-- Energy identity for the continuous conical pressure profile:
$$k_0 (\phi(\xi) - \phi(\xi_0)) + (1+\xi^2) P(\xi) =
  (E_0 + k_0 \phi(\xi_0)) - \frac{V_0^2}{2}\xi^2.$$ -/
theorem continuousConicalPressure_energy_identity (ξ₀ E₀ V₀ ξ : ℝ) :
    conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) +
      (1 + ξ ^ 2) * continuousConicalPressure ξ₀ E₀ V₀ ξ =
      (E₀ + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * ξ ^ 2 := by
  have hode := eulerPhi_ode_identity ξ
  have h1 : 1 - 2 * eulerPhi ξ₀ ≠ 0 := (one_sub_two_mul_eulerPhi_pos ξ₀).ne'
  have hk_rel : conicalConstK0 ξ₀ E₀ V₀ * (1 - 2 * eulerPhi ξ₀) = V₀ ^ 2 / 2 + E₀ := by
    rw [conicalConstK0_apply]
    field_simp [h1]
  rw [continuousConicalPressure_apply]
  calc conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) +
        (1 + ξ ^ 2) * (E₀ - 2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) +
          ξ * conicalConstK0 ξ₀ E₀ V₀ * deriv eulerPhi ξ)
      = E₀ * (1 + ξ ^ 2) + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀ * (1 + 2 * ξ ^ 2) +
          conicalConstK0 ξ₀ E₀ V₀ *
            (ξ * (1 + ξ ^ 2) * deriv eulerPhi ξ - (1 + 2 * ξ ^ 2) * eulerPhi ξ) := by ring
    _ = E₀ * (1 + ξ ^ 2) + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀ * (1 + 2 * ξ ^ 2) +
          conicalConstK0 ξ₀ E₀ V₀ * (-ξ ^ 2) := by rw [hode]
    _ = (E₀ + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀) +
          (E₀ - conicalConstK0 ξ₀ E₀ V₀ * (1 - 2 * eulerPhi ξ₀)) * ξ ^ 2 := by ring
    _ = (E₀ + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * ξ ^ 2 := by
        rw [hk_rel]; ring

/-- The continuous conical solution `\eqref{sol-con}` satisfies the stationary self-similar Euler
ODE system `\eqref{theta-eq}`–`\eqref{p-eq}` at every $\xi \in (\xi_0, \infty)$ when
$\frac{V_0^2}{2} + E_0 > 0$. -/
theorem isSelfSimilarEulerODEAt_continuousConicalStreamPos {ξ₀ E₀ V₀ ξ : ℝ}
    (hE : 0 < V₀ ^ 2 / 2 + E₀) (hξ : ξ₀ < ξ) :
    IsSelfSimilarEulerODEAt (continuousConicalStreamPos ξ₀ E₀ V₀) (fun _ ↦ V₀)
      (continuousConicalPressure ξ₀ E₀ V₀) ξ := by
  rw [isSelfSimilarEulerODEAt_iff]
  have hhalf_eq : (fun s ↦ (continuousConicalStreamPos ξ₀ E₀ V₀ s) ^ 2 / 2) =ᶠ[𝓝 ξ]
      (fun s ↦ conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi s - eulerPhi ξ₀)) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    exact half_sq_continuousConicalStreamPos hE.le (le_of_lt hs)
  have henergy_eq : selfSimilarEnergyBracket (continuousConicalStreamPos ξ₀ E₀ V₀)
        (continuousConicalPressure ξ₀ E₀ V₀) =ᶠ[𝓝 ξ]
      (fun s ↦ (E₀ + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * s ^ 2) := by
    filter_upwards [hhalf_eq] with s hs
    rw [selfSimilarEnergyBracket_apply, hs, continuousConicalPressure_energy_identity]
  have hmom_eq : selfSimilarMomentumFlux (continuousConicalStreamPos ξ₀ E₀ V₀)
        (continuousConicalPressure ξ₀ E₀ V₀) =ᶠ[𝓝 ξ]
      (fun _ ↦ E₀) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    have hloc : (fun r ↦ (continuousConicalStreamPos ξ₀ E₀ V₀ r) ^ 2 / 2) =ᶠ[𝓝 s]
        (fun r ↦ conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi r - eulerPhi ξ₀)) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact half_sq_continuousConicalStreamPos hE.le (le_of_lt hr)
    have hd : deriv (fun r ↦ (continuousConicalStreamPos ξ₀ E₀ V₀ r) ^ 2 / 2) s =
        conicalConstK0 ξ₀ E₀ V₀ * deriv eulerPhi s := by
      rw [hloc.deriv_eq]
      exact ((((differentiable_eulerPhi s).hasDerivAt).sub_const (eulerPhi ξ₀)).const_mul
        (conicalConstK0 ξ₀ E₀ V₀)).deriv
    have hsq : (continuousConicalStreamPos ξ₀ E₀ V₀ s) ^ 2 =
        2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi s - eulerPhi ξ₀) := by
      have h2 := half_sq_continuousConicalStreamPos hE.le (le_of_lt hs)
      linarith
    rw [selfSimilarMomentumFlux_apply, hsq, hd, continuousConicalPressure_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [henergy_eq.deriv_eq]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
      (hasDerivAt_id ξ).pow 2
    have hd : HasDerivAt
        (fun s : ℝ ↦ (E₀ + conicalConstK0 ξ₀ E₀ V₀ * eulerPhi ξ₀) - V₀ ^ 2 / 2 * s ^ 2)
        (0 - V₀ ^ 2 / 2 * (2 * ξ ^ (2 - 1) * 1)) ξ :=
      (hasDerivAt_const ξ _).sub (hsq.const_mul (V₀ ^ 2 / 2))
    rw [hd.deriv]
    ring
  · simp
  · rw [hmom_eq.deriv_eq, deriv_const]

/-! ### 2. Conical auxiliary functions $F(\xi)$ and $J_{\mathrm{con}}(\xi)$ (`\eqref{jump-con}`) -/

/-- The conical secant-to-quadratic ratio
$$F(\xi) = \frac{\phi(\xi) - \phi(\sigma)}{\xi^2 - \sigma^2}$$
introduced in the proof of Theorem 2 (Section 4.2, line 354). -/
def conicalSlopeF (σ ξ : ℝ) : ℝ :=
  (eulerPhi ξ - eulerPhi σ) / (ξ ^ 2 - σ ^ 2)

@[simp, grind =]
theorem conicalSlopeF_apply (σ ξ : ℝ) :
    conicalSlopeF σ ξ = (eulerPhi ξ - eulerPhi σ) / (ξ ^ 2 - σ ^ 2) := by rfl

/-- The conical auxiliary profile function
$$J_{\mathrm{con}}(\xi) = (\phi(\xi) - \phi(\sigma)) -
  \frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0^2 - \sigma^2}(\xi^2 - \sigma^2)$$
in `\eqref{th-con}` and the proof of Theorem 2 (Section 4.2, lines 318, 352). -/
def conicalAuxJ (ξ₀ σ ξ : ℝ) : ℝ :=
  (eulerPhi ξ - eulerPhi σ) - conicalSlopeF σ ξ₀ * (ξ ^ 2 - σ ^ 2)

@[simp, grind =]
theorem conicalAuxJ_apply (ξ₀ σ ξ : ℝ) :
    conicalAuxJ ξ₀ σ ξ =
      (eulerPhi ξ - eulerPhi σ) -
        ((eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ ^ 2 - σ ^ 2)) * (ξ ^ 2 - σ ^ 2) := by rfl

/-- Factorization identity $J_{\mathrm{con}}(\xi) = (\xi^2 - \sigma^2)(F(\xi) - F(\xi_0))$ for
$\xi^2 \neq \sigma^2$ (Section 4.2, line 352). -/
theorem conicalAuxJ_eq_mul_sub_conicalSlopeF {ξ₀ σ ξ : ℝ} (hξ : ξ ^ 2 - σ ^ 2 ≠ 0) :
    conicalAuxJ ξ₀ σ ξ = (ξ ^ 2 - σ ^ 2) * (conicalSlopeF σ ξ - conicalSlopeF σ ξ₀) := by
  rw [conicalAuxJ_apply, conicalSlopeF_apply, conicalSlopeF_apply]
  field_simp [hξ]

/-- At $\xi_0 = 0$, $J_{\mathrm{con}}(0, \sigma, \xi)$ coincides with $J(\sigma, \xi)$ from
Section 3.2.2. -/
theorem conicalAuxJ_zero_left (σ ξ : ℝ) :
    conicalAuxJ 0 σ ξ = halfLineAuxJ σ ξ := by
  rw [conicalAuxJ_apply, halfLineAuxJ_apply, eulerPhi_zero]
  ring

/-- Left boundary value $J_{\mathrm{con}}(\xi_0) = 0$ for $\xi_0^2 \neq \sigma^2$. -/
theorem conicalAuxJ_left {ξ₀ σ : ℝ} (hne : ξ₀ ^ 2 - σ ^ 2 ≠ 0) :
    conicalAuxJ ξ₀ σ ξ₀ = 0 := by
  rw [conicalAuxJ_apply, div_mul_cancel₀ _ hne, sub_self]

/-- Right boundary value $J_{\mathrm{con}}(\sigma) = 0$. -/
theorem conicalAuxJ_right (ξ₀ σ : ℝ) :
    conicalAuxJ ξ₀ σ σ = 0 := by
  simp [conicalAuxJ_apply]

/-- First derivative $J_{\mathrm{con}}'(\xi) = \phi'(\xi) - 2 F(\xi_0) \xi$. -/
theorem hasDerivAt_conicalAuxJ (ξ₀ σ ξ : ℝ) :
    HasDerivAt (conicalAuxJ ξ₀ σ)
      (deriv eulerPhi ξ - 2 * conicalSlopeF σ ξ₀ * ξ) ξ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ eulerPhi s - eulerPhi σ) (deriv eulerPhi ξ) ξ := by
    simpa using (differentiable_eulerPhi ξ).hasDerivAt.sub_const (eulerPhi σ)
  have h2 : HasDerivAt (fun s : ℝ ↦ conicalSlopeF σ ξ₀ * (s ^ 2 - σ ^ 2))
      (2 * conicalSlopeF σ ξ₀ * ξ) ξ := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - σ ^ 2) (2 * ξ ^ (2 - 1) * 1) ξ :=
      ((hasDerivAt_id ξ).pow 2).sub_const (σ ^ 2)
    convert hsq.const_mul (conicalSlopeF σ ξ₀) using 1
    ring
  exact h1.sub h2

theorem differentiable_conicalAuxJ (ξ₀ σ : ℝ) : Differentiable ℝ (conicalAuxJ ξ₀ σ) :=
  fun ξ ↦ (hasDerivAt_conicalAuxJ ξ₀ σ ξ).differentiableAt

@[simp, grind =]
theorem deriv_conicalAuxJ (ξ₀ σ ξ : ℝ) :
    deriv (conicalAuxJ ξ₀ σ) ξ = deriv eulerPhi ξ - 2 * conicalSlopeF σ ξ₀ * ξ :=
  (hasDerivAt_conicalAuxJ ξ₀ σ ξ).deriv

/-- Second derivative $J_{\mathrm{con}}''(\xi) = \phi''(\xi) - 2 F(\xi_0)$. -/
theorem hasDerivAt_deriv_conicalAuxJ (ξ₀ σ ξ : ℝ) :
    HasDerivAt (deriv (conicalAuxJ ξ₀ σ))
      (deriv (deriv eulerPhi) ξ - 2 * conicalSlopeF σ ξ₀) ξ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * conicalSlopeF σ ξ₀ * s)
      (2 * conicalSlopeF σ ξ₀) ξ := by
    simpa using (hasDerivAt_id ξ).const_mul (2 * conicalSlopeF σ ξ₀)
  exact ((differentiable_deriv_eulerPhi ξ).hasDerivAt.sub hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ deriv_conicalAuxJ ξ₀ σ s)

@[simp, grind =]
theorem deriv2_conicalAuxJ (ξ₀ σ ξ : ℝ) :
    deriv (deriv (conicalAuxJ ξ₀ σ)) ξ =
      deriv (deriv eulerPhi) ξ - 2 * conicalSlopeF σ ξ₀ :=
  (hasDerivAt_deriv_conicalAuxJ ξ₀ σ ξ).deriv

/-- The conical jump ratio
$$1 - 2 \frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0^2 - \sigma^2}\frac{\sigma}{\phi'(\sigma)}$$
on the right-hand side of the first relation in `\eqref{jump-con}` (Section 4.2, line 345). -/
def conicalJumpRatio (ξ₀ σ : ℝ) : ℝ :=
  1 - 2 * conicalSlopeF σ ξ₀ * (σ / deriv eulerPhi σ)

@[simp, grind =]
theorem conicalJumpRatio_apply (ξ₀ σ : ℝ) :
    conicalJumpRatio ξ₀ σ =
      1 - 2 * ((eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ ^ 2 - σ ^ 2)) *
        (σ / deriv eulerPhi σ) := by rfl

/-- The rescaled conical jump expression
$$\frac{\xi_0 + \sigma}{2\sigma} - \frac{1}{\phi'(\sigma)}
  \frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0 - \sigma}$$
on the right-hand side of the second relation in `\eqref{jump-con}` (Section 4.2, line 345). -/
def conicalScaledJumpRHS (ξ₀ σ : ℝ) : ℝ :=
  (ξ₀ + σ) / (2 * σ) - (1 / deriv eulerPhi σ) * ((eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ))

@[simp, grind =]
theorem conicalScaledJumpRHS_apply (ξ₀ σ : ℝ) :
    conicalScaledJumpRHS ξ₀ σ =
      (ξ₀ + σ) / (2 * σ) -
        (1 / deriv eulerPhi σ) * ((eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ)) := by rfl

/-- Exact algebraic equivalence of the two forms of `\eqref{jump-con}` (Section 4.2, line 345):
$$\frac{\xi_0 + \sigma}{2\sigma}
  \left(1 - 2 \frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0^2 - \sigma^2}
    \frac{\sigma}{\phi'(\sigma)}\right)
  = \frac{\xi_0 + \sigma}{2\sigma} -
    \frac{1}{\phi'(\sigma)}\frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0 - \sigma}$$
for $\sigma \neq 0$, $\xi_0 \neq \sigma$, and $\xi_0 + \sigma \neq 0$. -/
theorem conical_jump_relation_eq {ξ₀ σ : ℝ}
    (hσ : σ ≠ 0) (hsub : ξ₀ - σ ≠ 0) (hadd : ξ₀ + σ ≠ 0) :
    ((ξ₀ + σ) / (2 * σ)) * conicalJumpRatio ξ₀ σ = conicalScaledJumpRHS ξ₀ σ := by
  have hd : deriv eulerPhi σ ≠ 0 := (deriv_eulerPhi_pos σ).ne'
  have hsq : ξ₀ ^ 2 - σ ^ 2 = (ξ₀ - σ) * (ξ₀ + σ) := by ring
  rw [conicalJumpRatio_apply, conicalScaledJumpRHS_apply, hsq]
  field_simp [hσ, hsub, hadd, hd]

/-- **Strict negativity of the right-hand side of `\eqref{jump-con}`** (Section 4.2,
lines 350, 356):
For every $\sigma > 0$ and $\xi_0 < \sigma$,
$$\frac{\xi_0 + \sigma}{2\sigma} -
  \frac{1}{\phi'(\sigma)}\frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0 - \sigma} < 0.$$ -/
theorem conicalScaledJumpRHS_neg {ξ₀ σ : ℝ} (hσ : 0 < σ) (hlt : ξ₀ < σ) :
    conicalScaledJumpRHS ξ₀ σ < 0 := by
  rw [conicalScaledJumpRHS_apply]
  have h1 : (ξ₀ + σ) / (2 * σ) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hd : 0 < deriv eulerPhi σ := deriv_eulerPhi_pos σ
  have hsec : deriv eulerPhi σ < (eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ) :=
    deriv_eulerPhi_lt_secant hlt
  have h2 : 1 < (1 / deriv eulerPhi σ) * ((eulerPhi ξ₀ - eulerPhi σ) / (ξ₀ - σ)) := by
    rw [one_div_mul_eq_div, one_lt_div hd]
    exact hsec
  linarith

/-! ### 3. Case 1 ($\xi_0 > 0$) and Case 2 ($\xi_0 < 0$) analysis of $J_{\mathrm{con}}(\xi)$ -/

/-- **Case 1 ($\xi_0 > 0, \xi_0 < \sigma$) and Case 2a ($\xi_0 < 0, |\xi_0| < \sigma$):**
Whenever $|\xi_0| < \sigma$, $F(\xi_0) = \frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0^2 - \sigma^2} > 0$,
$J_{\mathrm{con}}''(\xi) < 0$, and $J_{\mathrm{con}}(\xi) > 0$ for all $\xi \in (\xi_0, \sigma)$
(Section 4.2, lines 349–356). -/
theorem conicalSlopeF_pos_of_abs_lt {ξ₀ σ : ℝ} (habs : |ξ₀| < σ) :
    0 < conicalSlopeF σ ξ₀ := by
  have hσ : 0 < σ := (abs_nonneg ξ₀).trans_lt habs
  have hlt : ξ₀ < σ := (le_abs_self ξ₀).trans_lt habs
  have hnum : eulerPhi ξ₀ - eulerPhi σ < 0 := sub_neg.2 (strictMono_eulerPhi hlt)
  have hden : ξ₀ ^ 2 - σ ^ 2 < 0 := by
    rw [← sq_abs]
    exact sub_neg.2 (sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hσ]))
  rw [conicalSlopeF_apply]
  exact div_pos_of_neg_of_neg hnum hden

theorem conicalAuxJ_pos_of_abs_lt {ξ₀ σ ξ : ℝ} (habs : |ξ₀| < σ) (hξ : ξ ∈ Ioo ξ₀ σ) :
    0 < conicalAuxJ ξ₀ σ ξ := by
  have hF : 0 < conicalSlopeF σ ξ₀ := conicalSlopeF_pos_of_abs_lt habs
  have hσ : 0 < σ := (abs_nonneg ξ₀).trans_lt habs
  have hden : ξ₀ ^ 2 - σ ^ 2 < 0 := by
    rw [← sq_abs]
    exact sub_neg.2 (sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hσ]))
  have hanti : StrictAnti (deriv (conicalAuxJ ξ₀ σ)) := by
    refine strictAnti_of_deriv_neg fun s ↦ ?_
    rw [deriv2_conicalAuxJ]
    linarith [deriv2_eulerPhi_neg s]
  exact pos_of_eq_zero_of_strictAnti_deriv (differentiable_conicalAuxJ ξ₀ σ) hanti
    (conicalAuxJ_left hden.ne) (conicalAuxJ_right ξ₀ σ) hξ

/-- Consequently, for $|\xi_0| < \sigma$ and $\xi \in (\xi_0, \sigma)$, $F(\xi) < F(\xi_0)$
(confirming that $F$ is decreasing on $(-\sigma, \sigma)$, Section 4.2, line 354). -/
theorem conicalSlopeF_lt_of_abs_lt {ξ₀ σ ξ : ℝ} (habs : |ξ₀| < σ) (hξ : ξ ∈ Ioo ξ₀ σ) :
    conicalSlopeF σ ξ < conicalSlopeF σ ξ₀ := by
  have hσ : 0 < σ := (abs_nonneg ξ₀).trans_lt habs
  have hξ_abs : |ξ| < σ := abs_lt.2 ⟨(abs_lt.1 habs).1.trans hξ.1, hξ.2⟩
  have hden : ξ ^ 2 - σ ^ 2 < 0 := by
    rw [← sq_abs]
    exact sub_neg.2 (sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hσ]))
  have hJ : 0 < conicalAuxJ ξ₀ σ ξ := conicalAuxJ_pos_of_abs_lt habs hξ
  rw [conicalAuxJ_eq_mul_sub_conicalSlopeF hden.ne] at hJ
  have hsub : conicalSlopeF σ ξ - conicalSlopeF σ ξ₀ < 0 :=
    neg_of_mul_pos_right hJ hden.le
  linarith

/-- **Case 2b ($\xi_0 < 0, |\xi_0| > \sigma > 0$, i.e. $\xi_0 < -\sigma$ and $\sigma \ge 0$):**
For $\xi_0 < 0$, $\phi(\xi_0) < -2\xi_0^2$, so for $\xi_0 < -\sigma \le 0$,
$F(\xi_0) = \frac{\phi(\xi_0) - \phi(\sigma)}{\xi_0^2 - \sigma^2} < -2$,
$J_{\mathrm{con}}''(\xi) = \phi''(\xi) - 2 F(\xi_0) > 0$, and $J_{\mathrm{con}}(\xi) < 0$ for all
$\xi \in (\xi_0, \sigma)$ (Section 4.2, lines 355–357). -/
theorem eulerPhi_lt_neg_two_mul_sq {ξ₀ : ℝ} (hξ₀ : ξ₀ < 0) :
    eulerPhi ξ₀ < -2 * ξ₀ ^ 2 := by
  have hsqrt : -ξ₀ < Real.sqrt (1 + ξ₀ ^ 2) := by
    have h := abs_lt_sqrt_one_add_sq ξ₀
    rwa [abs_of_neg hξ₀] at h
  have hmul : ξ₀ * Real.sqrt (1 + ξ₀ ^ 2) < ξ₀ * (-ξ₀) :=
    mul_lt_mul_of_neg_left hsqrt hξ₀
  rw [eulerPhi_apply]
  linarith

theorem conicalSlopeF_lt_neg_two {ξ₀ σ : ℝ} (hσ : 0 ≤ σ) (hlt : ξ₀ < -σ) :
    conicalSlopeF σ ξ₀ < -2 := by
  have hξ₀_neg : ξ₀ < 0 := by linarith
  have hden : 0 < ξ₀ ^ 2 - σ ^ 2 := by
    have habs : σ < |ξ₀| := by rw [abs_of_neg hξ₀_neg]; linarith
    rw [← sq_abs]
    exact sub_pos.2 (sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hσ]))
  rw [conicalSlopeF_apply, div_lt_iff₀ hden]
  have h1 : eulerPhi ξ₀ < -2 * ξ₀ ^ 2 := eulerPhi_lt_neg_two_mul_sq hξ₀_neg
  have h2 : 0 ≤ eulerPhi σ := eulerPhi_nonneg hσ
  have h3 : 0 ≤ 2 * σ ^ 2 := by positivity
  linarith

theorem conicalAuxJ_neg_of_lt_neg {ξ₀ σ ξ : ℝ}
    (hσ : 0 ≤ σ) (hlt : ξ₀ < -σ) (hξ : ξ ∈ Ioo ξ₀ σ) :
    conicalAuxJ ξ₀ σ ξ < 0 := by
  have hξ₀_neg : ξ₀ < 0 := by linarith
  have hden : 0 < ξ₀ ^ 2 - σ ^ 2 := by
    have habs : σ < |ξ₀| := by rw [abs_of_neg hξ₀_neg]; linarith
    rw [← sq_abs]
    exact sub_pos.2 (sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hσ]))
  have hF : conicalSlopeF σ ξ₀ < -2 := conicalSlopeF_lt_neg_two hσ hlt
  have hmono : StrictMono (deriv (conicalAuxJ ξ₀ σ)) := by
    refine strictMono_of_deriv_pos fun s ↦ ?_
    rw [deriv2_conicalAuxJ]
    linarith [gt_neg_four_deriv2_eulerPhi s]
  exact neg_of_eq_zero_of_strictMono_deriv (differentiable_conicalAuxJ ξ₀ σ) hmono
    (conicalAuxJ_left hden.ne') (conicalAuxJ_right ξ₀ σ) hξ

/-- Furthermore, for $\xi_0 < \xi < -\sigma \le 0$, $\xi^2 - \sigma^2 > 0$ and
$F(\xi) < F(\xi_0)$ (confirming that $F$ is decreasing on $(-\infty, -\sigma)$,
Section 4.2, line 356). -/
theorem conicalSlopeF_lt_of_lt_neg {ξ₀ σ ξ : ℝ}
    (hσ : 0 ≤ σ) (hξ₀ : ξ₀ < ξ) (hξσ : ξ < -σ) :
    conicalSlopeF σ ξ < conicalSlopeF σ ξ₀ := by
  have hlt : ξ₀ < -σ := hξ₀.trans hξσ
  have hξ_in : ξ ∈ Ioo ξ₀ σ := ⟨hξ₀, by linarith⟩
  have hJ : conicalAuxJ ξ₀ σ ξ < 0 := conicalAuxJ_neg_of_lt_neg hσ hlt hξ_in
  have hξ_neg : ξ < 0 := by linarith
  have hden : 0 < ξ ^ 2 - σ ^ 2 := by
    have habs : σ < |ξ| := by rw [abs_of_neg hξ_neg]; linarith
    rw [← sq_abs]
    exact sub_pos.2 (sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hσ]))
  rw [conicalAuxJ_eq_mul_sub_conicalSlopeF hden.ne'] at hJ
  have hsub : conicalSlopeF σ ξ - conicalSlopeF σ ξ₀ < 0 :=
    neg_of_mul_neg_right hJ hden.le
  linarith

end Papers.arxiv_2301_11090
end
