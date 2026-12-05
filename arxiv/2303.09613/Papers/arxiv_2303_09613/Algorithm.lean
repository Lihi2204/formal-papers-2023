module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stepwise global error
   control in Euler's method using the DP853 triple and the Taylor remainder term",
   arXiv:2303.09613 (v1), https://arxiv.org/abs/2303.09613v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09613.TaylorLagrange
public import Papers.arxiv_2303_09613.ErrorTheory
public import Papers.arxiv_2303_09613.TripleWitnesses
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Stepwise Global Error Control Algorithm, Quenching, Stability, and Appendices

Formalization under standard Lean axioms of Sections 3, 5, 6, 9.1, and 9.2.1 of J. S. C.
Prentice, "Stepwise global error control in Euler's method using the DP853 triple and the Taylor
remainder term", `arXiv:2303.09613v1` (2023).

## Main declarations

- **Section 3 Step 4 (Local error control)**: `errorCoeffL2`, `primaryLecStep`, `secondaryLecStep`,
  `lecStep`, `primaryLecStep_satisfies_density`, `primaryLecStep_density_eq`,
  `secondaryLecStep_satisfies_density`, `secondaryLecStep_density_eq`, `lecStep_satisfies_both`,
  `primaryLec_branch_iff`, `secondaryLec_taylor_remainder_bound`.
- **Section 3 Steps 5–9 (Remainder estimator, quenching, and trajectory invariant)**:
  `approxGlobalErrorMu`, `relGlobalErrorMu`, `eulerStepScalar`, `eulerStepScalar_eq`,
  `paperDeltaR2`, `correctedDeltaR2`, `paperDeltaY2T`, `correctedDeltaY2T`,
  `correctedDeltaY2T_eq_correctedDeltaR2`, `correctedDeltaR2_eq_of_quadratic`,
  `correctedDeltaR2_taylor_bound`, `paperDeltaR2_quadratic_discrepancy`, `paperShouldQuench`,
  `repairedShouldQuench`, `quenchSelect`, `repaired_quench_post_bound`,
  `paper_quench_counterexample`, `gecApplyQuench`, `gecApplyQuench_error_bound_of_taylor`,
  `gecStep`, `gecTrajectory`, `gec_multistep_invariant`,
  `exists_gec_multistep_invariant_witness`, `gec_multistep_invariant_of_taylor`.
- **Section 5 (One-step backtrack reboot)**: `rebootState`, `abs_sub_reboot_le`,
  `abs_sub_reboot_le_of_autonomous`.
- **Section 6 (Dahlquist linear stability intervals)**: `explicitStabilityReal`,
  `isLowerTriangular_stabilityPencil_of_isExplicit`, `det_stabilityPencil_eq_one_of_isExplicit`,
  `explicitStep_dahlquist_mul`, `explicitStep_dahlquist`, `triple_dahlquist_stability_interval`,
  `triple_sharedSteps_dahlquist_stability_interval`, `forwardEulerTableau_stabilityFunction`,
  `forwardEulerTableau_stability_interval`, `heunTableau_stability_interval`,
  `shuOsherRK3Tableau_stabilityFunction`, `shuOsherRK3Tableau_stability_interval`,
  `shuOsherRK3Tableau_stability_interval_sharp`, `rk4StabilityPoly_stability_interval`,
  `heunEulerTriple_dahlquist_stability_interval`, `sparse12Triple_dahlquist_stability_interval`,
  `sparse12Order34Triple_dahlquist_stability_interval`,
  `sparse12Order35Triple_dahlquist_stability_interval`.
- **Sections 9.1 and 9.2.1 (Appendix: Finite-difference Newton solver and uniform `ε_ρ`
  tolerance)**: `fdNewtonResidual`, `fdDeriv`, `fdNewtonStep`, `fdNewtonIter`,
  `fdNewtonStep_exact_affine`, `fdNewtonIter_succ_eq_of_affine`,
  `fdNewtonResidual_eq_zero_iff_lagrange`, `exists_fdNewtonResidual_eq_zero_of_autonomous`,
  `tendsto_fdDeriv`, `appendixNodeTolerance`, `appendixEpsRho`,
  `appendixMinTolerance_uniform_bound`, `appendixEpsRho_uniform_bound`,
  `appendixMaxTolerance_counterexample`.

## Source correspondence

- `GEC_Euler_Taylor_Lagrange_arXiv.tex` (`arXiv:2303.09613v1`):
  - Section 3 Step 4: `errorCoeffL2`, `primaryLecStep`, `secondaryLecStep`,
    `lecStep`, `primaryLecStep_satisfies_density`, `secondaryLecStep_satisfies_density`,
    `lecStep_satisfies_both`, `primaryLec_branch_iff`, `secondaryLec_taylor_remainder_bound`.
  - Section 3 Steps 5–9: `approxGlobalErrorMu`, `relGlobalErrorMu`,
    `eulerStepScalar`, `paperDeltaR2`, `correctedDeltaR2`, `paperDeltaY2T`, `correctedDeltaY2T`,
    `paperShouldQuench`, `repairedShouldQuench`, `quenchSelect`, `repaired_quench_post_bound`,
    `gecApplyQuench`, `gecApplyQuench_error_bound_of_taylor`, `gecStep`, `gecTrajectory`,
    `gec_multistep_invariant`, `exists_gec_multistep_invariant_witness`,
    `gec_multistep_invariant_of_taylor`.
  - Section 5 (Reboot): `rebootState`, `abs_sub_reboot_le`.
  - Section 6: `explicitStabilityReal`,
    `explicitStep_dahlquist`, `triple_dahlquist_stability_interval`,
    `triple_sharedSteps_dahlquist_stability_interval`, `forwardEulerTableau_stability_interval`,
    `heunTableau_stability_interval`, `shuOsherRK3Tableau_stability_interval`,
    `shuOsherRK3Tableau_stability_interval_sharp`, `rk4StabilityPoly_stability_interval`,
    `sparse12Triple_dahlquist_stability_interval`,
    `sparse12Order34Triple_dahlquist_stability_interval`,
    `sparse12Order35Triple_dahlquist_stability_interval`.
  - Section 9.1 (Appendix: Newton's Method): `fdNewtonResidual`, `fdDeriv`,
    `fdNewtonStep`, `fdNewtonIter`, `fdNewtonStep_exact_affine`,
    `exists_fdNewtonResidual_eq_zero_of_autonomous`, `tendsto_fdDeriv`.
  - Section 9.2.1 (Appendix: Local tolerance): `appendixNodeTolerance`, `appendixEpsRho`,
    `appendixMinTolerance_uniform_bound`, `appendixEpsRho_uniform_bound`,
    `appendixMaxTolerance_counterexample`.

## Formalization notes

- **Section 3 Step 8 (Remainder error quadratic sign)**: expanding `f(μ(x₂)) = f(μ₂ + Δ₂)` around
  `μ₂` gives `-f''(μ₂)(x₂ - x₀) Δ₂² - 2 f'(μ₂)(x₂ - x₀) Δ₂` in the numerator
  (`correctedDeltaR2`, `correctedDeltaY2T`), whereas the displayed formulas `paperDeltaR2` and
  `paperDeltaY2T` write `+f''(μ₂)(x₂ - x₀) Δ₂²`. `correctedDeltaR2_eq_of_quadratic` establishes
  exactness on quadratics and `paperDeltaR2_quadratic_discrepancy` exhibits the discrepancy on the
  second numerical example (`f(y) = y²`, `x₀ = -10`, `x₂ = -9`, `μ₂ = 1`, `Δ₂ = 1/10`, `R₂ = 1`).
- **Section 3 Step 9 (Quenching test outer absolute value)**: the displayed test
  `|Δy₂^{rel}| > |ε_g - |Δy₂^T||` (`paperShouldQuench`) wraps `ε_g - |Δy₂^T|` in absolute value
  bars, so when `|Δy₂^T| > ε_g` and `|Δy₂^{rel}| ≤ |Δy₂^T| - ε_g`, quenching fails to trigger and
  the unquenched Euler step can exceed `max ε_g |Δy₂^T|` (`paper_quench_counterexample`).
  Removing the outer absolute value (`repairedShouldQuench`) restores `repaired_quench_post_bound`.
- **Section 9.2.1 (Appendix: Uniform tolerance `\max_j` vs `\min_j`)**: selecting `δμ_m` as the
  maximum over nodes `j` (`Finset.univ.sup'`) fails to enforce
  `|f'(μ_j)(x_j - x₀) δμ_j / scale_j| ≤ ε_g` at every node (`appendixMaxTolerance_counterexample`),
  whereas taking the minimum (`Finset.univ.inf'`) enforces the bound uniformly
  (`appendixMinTolerance_uniform_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2303_09613

open Filter Topology
open scoped Matrix

/-! ### Section 3 Step 4: Primary and Secondary Local Error Control -/

section LocalErrorControl

/-- Principal local error coefficient `L₂ = (μ^H - μ^L) / h ^ (p + 1)` estimated from an
embedded Runge–Kutta pair of orders `p` and `p + 1` (or higher). -/
noncomputable def errorCoeffL2 (muH muL h : ℝ) (p : ℕ) : ℝ :=
  (muH - muL) / h ^ (p + 1)

/-- Definitional unfolding of `errorCoeffL2`. -/
lemma errorCoeffL2_def (muH muL h : ℝ) (p : ℕ) :
    errorCoeffL2 muH muL h p = (muH - muL) / h ^ (p + 1) := rfl

/-- Evaluation formula for `errorCoeffL2`. -/
@[simp, grind =] lemma errorCoeffL2_apply (muH muL h : ℝ) (p : ℕ) :
    errorCoeffL2 muH muL h p = (muH - muL) / h ^ (p + 1) := rfl

/-- Multiplying `errorCoeffL2 muH muL h p` by `h ^ (p + 1)` recovers `muH - muL` for `h ≠ 0`. -/
theorem mul_pow_errorCoeffL2_eq {muH muL h : ℝ} (hh : h ≠ 0) (p : ℕ) :
    errorCoeffL2 muH muL h p * h ^ (p + 1) = muH - muL := by
  rw [errorCoeffL2_apply, div_mul_cancel₀ _ (pow_ne_zero (p + 1) hh)]

/-- Primary local error control stepsize `η * (ε_ρ * hingeScale μ₂ / |L₂|) ^ (1 / p)`. -/
noncomputable def primaryLecStep (eta epsRho L2 mu2 : ℝ) (p : ℕ) : ℝ :=
  eta * (epsRho * hingeScale mu2 / |L2|) ^ ((1 : ℝ) / p)

/-- Definitional unfolding of `primaryLecStep`. -/
lemma primaryLecStep_def (eta epsRho L2 mu2 : ℝ) (p : ℕ) :
    primaryLecStep eta epsRho L2 mu2 p =
      eta * (epsRho * hingeScale mu2 / |L2|) ^ ((1 : ℝ) / p) := rfl

/-- Evaluation formula for `primaryLecStep`. -/
@[simp, grind =] lemma primaryLecStep_apply (eta epsRho L2 mu2 : ℝ) (p : ℕ) :
    primaryLecStep eta epsRho L2 mu2 p =
      eta * (epsRho * hingeScale mu2 / |L2|) ^ ((1 : ℝ) / p) := rfl

/-- Nonnegativity of `primaryLecStep` for `0 ≤ eta` and `0 ≤ epsRho`. -/
theorem primaryLecStep_nonneg {eta epsRho : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ epsRho)
    (L2 mu2 : ℝ) (p : ℕ) :
    0 ≤ primaryLecStep eta epsRho L2 mu2 p := by
  rw [primaryLecStep_apply]
  have hscale : 0 ≤ hingeScale mu2 := (hingeScale_pos mu2).le
  exact mul_nonneg heta (Real.rpow_nonneg (by positivity) _)

/-- Secondary local error control stepsize
`η * (ε_ρ * hingeScale y₂ᵀ / |L₂ * f_y(μ₂) * Δx|) ^ (1 / p)`. -/
noncomputable def secondaryLecStep (eta epsRho L2 fyMu2 dx y2T : ℝ) (p : ℕ) : ℝ :=
  eta * (epsRho * hingeScale y2T / |L2 * fyMu2 * dx|) ^ ((1 : ℝ) / p)

/-- Definitional unfolding of `secondaryLecStep`. -/
lemma secondaryLecStep_def (eta epsRho L2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    secondaryLecStep eta epsRho L2 fyMu2 dx y2T p =
      eta * (epsRho * hingeScale y2T / |L2 * fyMu2 * dx|) ^ ((1 : ℝ) / p) := rfl

/-- Evaluation formula for `secondaryLecStep`. -/
@[simp, grind =] lemma secondaryLecStep_apply (eta epsRho L2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    secondaryLecStep eta epsRho L2 fyMu2 dx y2T p =
      eta * (epsRho * hingeScale y2T / |L2 * fyMu2 * dx|) ^ ((1 : ℝ) / p) := rfl

/-- `secondaryLecStep` equals `primaryLecStep` with error coefficient `L₂ * f_y(μ₂) * Δx` and
hinge scale point `y₂ᵀ`. -/
theorem secondaryLecStep_eq_primaryLecStep (eta epsRho L2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    secondaryLecStep eta epsRho L2 fyMu2 dx y2T p =
      primaryLecStep eta epsRho (L2 * fyMu2 * dx) y2T p := rfl

/-- Nonnegativity of `secondaryLecStep` for `0 ≤ eta` and `0 ≤ epsRho`. -/
theorem secondaryLecStep_nonneg {eta epsRho : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ epsRho)
    (L2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    0 ≤ secondaryLecStep eta epsRho L2 fyMu2 dx y2T p :=
  primaryLecStep_nonneg heta heps (L2 * fyMu2 * dx) y2T p

/-- Combined local error control stepsize choosing the minimum of `primaryLecStep` and
`secondaryLecStep`. -/
noncomputable def lecStep (eta epsRho L2 mu2 fyMu2 dx y2T : ℝ) (p : ℕ) : ℝ :=
  min (primaryLecStep eta epsRho L2 mu2 p) (secondaryLecStep eta epsRho L2 fyMu2 dx y2T p)

/-- Definitional unfolding of `lecStep`. -/
lemma lecStep_def (eta epsRho L2 mu2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    lecStep eta epsRho L2 mu2 fyMu2 dx y2T p =
      min (primaryLecStep eta epsRho L2 mu2 p)
        (secondaryLecStep eta epsRho L2 fyMu2 dx y2T p) := rfl

/-- Evaluation formula for `lecStep`. -/
@[simp, grind =] lemma lecStep_apply (eta epsRho L2 mu2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    lecStep eta epsRho L2 mu2 fyMu2 dx y2T p =
      min (primaryLecStep eta epsRho L2 mu2 p)
        (secondaryLecStep eta epsRho L2 fyMu2 dx y2T p) := rfl

/-- Nonnegativity of `lecStep` for `0 ≤ eta` and `0 ≤ epsRho`. -/
theorem lecStep_nonneg {eta epsRho : ℝ} (heta : 0 ≤ eta) (heps : 0 ≤ epsRho)
    (L2 mu2 fyMu2 dx y2T : ℝ) (p : ℕ) :
    0 ≤ lecStep eta epsRho L2 mu2 fyMu2 dx y2T p :=
  le_min (primaryLecStep_nonneg heta heps L2 mu2 p)
    (secondaryLecStep_nonneg heta heps L2 fyMu2 dx y2T p)

private lemma abs_mul_primaryLecStep_pow {eta epsRho L2 mu2 : ℝ} {p : ℕ}
    (heps : 0 ≤ epsRho) (hL2 : L2 ≠ 0) (hp : 1 ≤ p) :
    |L2| * (primaryLecStep eta epsRho L2 mu2 p) ^ p =
      eta ^ p * (epsRho * hingeScale mu2) := by
  have hL2_pos : 0 < |L2| := abs_pos.mpr hL2
  have hscale_pos : 0 < hingeScale mu2 := hingeScale_pos mu2
  have hbase_nn : 0 ≤ epsRho * hingeScale mu2 / |L2| := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [primaryLecStep_apply, mul_pow]
  rw [← Real.rpow_natCast ((epsRho * hingeScale mu2 / |L2|) ^ ((1 : ℝ) / p)) p,
    ← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_ne, Real.rpow_one]
  field_simp [hL2_pos.ne']

/-- Exact primary error-density equality when the safety factor is `eta = 1`. -/
theorem primaryLecStep_density_eq {epsRho L2 mu2 : ℝ} {p : ℕ}
    (heps : 0 ≤ epsRho) (hL2 : L2 ≠ 0) (hp : 1 ≤ p) :
    |L2| * (primaryLecStep 1 epsRho L2 mu2 p) ^ p = epsRho * hingeScale mu2 := by
  rw [abs_mul_primaryLecStep_pow heps hL2 hp, one_pow, one_mul]

/-- The primary LEC stepsize satisfies `|L₂| * h^p ≤ ε_ρ * hingeScale μ₂` whenever `0 < η ≤ 1`,
`0 ≤ ε_ρ`, `L₂ ≠ 0`, and `1 ≤ p`. -/
theorem primaryLecStep_satisfies_density {eta epsRho L2 mu2 : ℝ} {p : ℕ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (heps : 0 ≤ epsRho) (hL2 : L2 ≠ 0) (hp : 1 ≤ p) :
    |L2| * (primaryLecStep eta epsRho L2 mu2 p) ^ p ≤ epsRho * hingeScale mu2 := by
  rw [abs_mul_primaryLecStep_pow heps hL2 hp]
  have hpow : eta ^ p ≤ 1 := pow_le_one₀ heta0.le heta1
  exact mul_le_of_le_one_left (mul_nonneg heps (hingeScale_pos mu2).le) hpow

/-- Exact secondary error-density equality when the safety factor is `eta = 1`. -/
theorem secondaryLecStep_density_eq {epsRho L2 fyMu2 dx y2T : ℝ} {p : ℕ}
    (heps : 0 ≤ epsRho) (hden : L2 * fyMu2 * dx ≠ 0) (hp : 1 ≤ p) :
    |L2 * fyMu2 * dx| * (secondaryLecStep 1 epsRho L2 fyMu2 dx y2T p) ^ p =
      epsRho * hingeScale y2T :=
  primaryLecStep_density_eq heps hden hp

/-- The secondary LEC stepsize satisfies `|L₂ * f_y(μ₂) * Δx| * h^p ≤ ε_ρ * hingeScale y₂ᵀ`
whenever `0 < η ≤ 1`, `0 ≤ ε_ρ`, `L₂ * f_y(μ₂) * Δx ≠ 0`, and `1 ≤ p`. -/
theorem secondaryLecStep_satisfies_density {eta epsRho L2 fyMu2 dx y2T : ℝ} {p : ℕ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (heps : 0 ≤ epsRho) (hden : L2 * fyMu2 * dx ≠ 0)
    (hp : 1 ≤ p) :
    |L2 * fyMu2 * dx| * (secondaryLecStep eta epsRho L2 fyMu2 dx y2T p) ^ p ≤
      epsRho * hingeScale y2T :=
  primaryLecStep_satisfies_density heta0 heta1 heps hden hp

/-- The combined LEC stepsize `lecStep` simultaneously satisfies both the primary and secondary
error-density bounds. -/
theorem lecStep_satisfies_both {eta epsRho L2 mu2 fyMu2 dx y2T : ℝ} {p : ℕ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1) (heps : 0 ≤ epsRho) (hL2 : L2 ≠ 0)
    (hden : L2 * fyMu2 * dx ≠ 0) (hp : 1 ≤ p) :
    let h := lecStep eta epsRho L2 mu2 fyMu2 dx y2T p
    |L2| * h ^ p ≤ epsRho * hingeScale mu2 ∧
      |L2 * fyMu2 * dx| * h ^ p ≤ epsRho * hingeScale y2T := by
  intro h
  have hnn : 0 ≤ h := lecStep_nonneg heta0.le heps L2 mu2 fyMu2 dx y2T p
  refine ⟨?_, ?_⟩
  · calc
      |L2| * h ^ p ≤ |L2| * (primaryLecStep eta epsRho L2 mu2 p) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (min_le_left _ _) p) (abs_nonneg L2)
      _ ≤ epsRho * hingeScale mu2 :=
        primaryLecStep_satisfies_density heta0 heta1 heps hL2 hp
  · calc
      |L2 * fyMu2 * dx| * h ^ p ≤
          |L2 * fyMu2 * dx| * (secondaryLecStep eta epsRho L2 fyMu2 dx y2T p) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (min_le_right _ _) p)
          (abs_nonneg (L2 * fyMu2 * dx))
      _ ≤ epsRho * hingeScale y2T :=
        secondaryLecStep_satisfies_density heta0 heta1 heps hden hp

/-- Equivalence between the two-branch primary local error control trigger condition
`(|μ₂| > 1 ∧ |L₂ h₂^p| > ε_ρ |μ₂|) ∨ (|μ₂| ≤ 1 ∧ |L₂ h₂^p| > ε_ρ)` and the hinge-scaled
inequality `|L₂ h₂^p| > ε_ρ * hingeScale μ₂`. -/
theorem primaryLec_branch_iff (epsRho L2 h2 mu2 : ℝ) (p : ℕ) :
    ((|mu2| > 1 ∧ |L2 * h2 ^ p| > epsRho * |mu2|) ∨
        (|mu2| ≤ 1 ∧ |L2 * h2 ^ p| > epsRho)) ↔
      |L2 * h2 ^ p| > epsRho * hingeScale mu2 := by
  rw [hingeScale_apply]
  rcases le_or_gt |mu2| 1 with hle | hgt
  · rw [max_eq_left hle, mul_one]
    exact ⟨fun | Or.inl ⟨h, _⟩ => absurd h hle.not_gt | Or.inr ⟨_, h⟩ => h,
      fun h ↦ Or.inr ⟨hle, h⟩⟩
  · rw [max_eq_right hgt.le]
    exact ⟨fun | Or.inl ⟨_, h⟩ => h | Or.inr ⟨h, _⟩ => absurd h hgt.not_ge,
      fun h ↦ Or.inl ⟨hgt, h⟩⟩

/-- Second-order Taylor bound for the secondary local error control linearization: when
`μ₂ = μExact - δ` with `δ = L₂ h₂^{p + 1}`, `f` is differentiable at `μExact`, and `f` is `C²` on
`Set.uIcc μExact μ₂` with `|f''| ≤ M₂`, the linear approximation
`f(μExact) (x₂ - x₀) - δ f'(μExact) (x₂ - x₀)` approximates `f(μ₂) (x₂ - x₀)` to within
`(M₂ / 2) * |x₂ - x₀| * δ²`. -/
theorem secondaryLec_taylor_remainder_bound {f : ℝ → ℝ} {x0 x2 μExact L2 h2 M2 : ℝ} {p : ℕ}
    (hdiff : DifferentiableAt ℝ f μExact)
    (hC2 : ContDiffOn ℝ 2 f (Set.uIcc μExact (μExact - L2 * h2 ^ (p + 1))))
    (hM2 : ∀ ξ ∈ Set.uIcc μExact (μExact - L2 * h2 ^ (p + 1)), |deriv (deriv f) ξ| ≤ M2) :
    let δ := L2 * h2 ^ (p + 1)
    let μ2 := μExact - δ
    |lagrangeRemainderTerm f x0 μ2 x2 -
        (lagrangeRemainderTerm f x0 μExact x2 - δ * deriv f μExact * (x2 - x0))| ≤
      M2 / 2 * |x2 - x0| * δ ^ 2 := by
  intro δ μ2
  by_cases hδ : δ = 0
  · have hμ : μ2 = μExact := by simp [μ2, hδ]
    have hM0 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 μExact Set.left_mem_uIcc)
    simp [hδ, hμ]
  · have hab : μExact ≠ μ2 := fun h ↦ hδ (by linarith [show μ2 = μExact - δ from rfl])
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hab hC2
    have hu : UniqueDiffOn ℝ (Set.uIcc μExact μ2) := uniqueDiffOn_uIcc hab
    have hd : derivWithin f (Set.uIcc μExact μ2) μExact = deriv f μExact :=
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hu μExact Set.left_mem_uIcc)
    have htw : taylorWithinEval f 1 (Set.uIcc μExact μ2) μExact μ2 =
        f μExact + deriv f μExact * (μ2 - μExact) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp [iteratedDerivWithin_one, hd, mul_comm]
    rw [htw, iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat] at hrem
    have h1 : f μ2 - (f μExact - δ * deriv f μExact) = deriv (deriv f) ξ * δ ^ 2 / 2 := by
      rw [show μ2 - μExact = -δ by simp [μ2]] at hrem
      linarith
    have hdiff_eq :
        lagrangeRemainderTerm f x0 μ2 x2 -
          (lagrangeRemainderTerm f x0 μExact x2 - δ * deriv f μExact * (x2 - x0)) =
          deriv (deriv f) ξ * δ ^ 2 / 2 * (x2 - x0) := by
      simp only [lagrangeRemainderTerm_apply]
      calc
        f μ2 * (x2 - x0) - (f μExact * (x2 - x0) - δ * deriv f μExact * (x2 - x0))
            = (f μ2 - (f μExact - δ * deriv f μExact)) * (x2 - x0) := by ring
        _ = deriv (deriv f) ξ * δ ^ 2 / 2 * (x2 - x0) := by rw [h1]
    rw [hdiff_eq, abs_mul, abs_div, abs_mul, abs_pow, sq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hMξ : |deriv (deriv f) ξ| ≤ M2 := hM2 ξ (Set.Ioo_subset_Icc_self hξ)
    calc
      |deriv (deriv f) ξ| * δ ^ 2 / 2 * |x2 - x0|
          = |deriv (deriv f) ξ| / 2 * |x2 - x0| * δ ^ 2 := by ring
      _ ≤ M2 / 2 * |x2 - x0| * δ ^ 2 := by gcongr

end LocalErrorControl

/-! ### Section 3 Steps 5–9: Remainder Estimator, Quenching, Discrepancies, and Reboot -/

section RemainderAndQuenching

/-- Embedded global error estimate `Δ₂ = μ₂^V - μ₂^L` for the auxiliary solution `μ`. -/
def approxGlobalErrorMu (muV muL : ℝ) : ℝ := muV - muL

/-- Definitional unfolding of `approxGlobalErrorMu`. -/
lemma approxGlobalErrorMu_def (muV muL : ℝ) :
    approxGlobalErrorMu muV muL = muV - muL := rfl

/-- Evaluation formula for `approxGlobalErrorMu`. -/
@[simp, grind =] lemma approxGlobalErrorMu_apply (muV muL : ℝ) :
    approxGlobalErrorMu muV muL = muV - muL := rfl

/-- Relative global error estimate `Δ₂^{rel} = (μ₂^V - μ₂^L) / hingeScale μ₂`. -/
noncomputable def relGlobalErrorMu (muV muL mu2 : ℝ) : ℝ := (muV - muL) / hingeScale mu2

/-- Definitional unfolding of `relGlobalErrorMu`. -/
lemma relGlobalErrorMu_def (muV muL mu2 : ℝ) :
    relGlobalErrorMu muV muL mu2 = (muV - muL) / hingeScale mu2 := rfl

/-- Evaluation formula for `relGlobalErrorMu`. -/
@[simp, grind =] lemma relGlobalErrorMu_apply (muV muL mu2 : ℝ) :
    relGlobalErrorMu muV muL mu2 = (muV - muL) / hingeScale mu2 := rfl

/-- Factorization of `relGlobalErrorMu` in terms of `approxGlobalErrorMu`. -/
theorem relGlobalErrorMu_eq_approxGlobalErrorMu_div (muV muL mu2 : ℝ) :
    relGlobalErrorMu muV muL mu2 = approxGlobalErrorMu muV muL / hingeScale mu2 := rfl

/-- Scalar autonomous Euler (RK1) step implemented via `forwardEulerTableau.explicitStep`. -/
def eulerStepScalar (f : ℝ → ℝ) (h y1 : ℝ) : ℝ :=
  forwardEulerTableau.explicitStep f h y1

/-- Definitional unfolding of `eulerStepScalar`. -/
lemma eulerStepScalar_def (f : ℝ → ℝ) (h y1 : ℝ) :
    eulerStepScalar f h y1 = forwardEulerTableau.explicitStep f h y1 := rfl

/-- Closed-form evaluation `eulerStepScalar f h y₁ = y₁ + h * f y₁`. -/
@[simp, grind =] theorem eulerStepScalar_eq (f : ℝ → ℝ) (h y1 : ℝ) :
    eulerStepScalar f h y1 = y1 + h * f y1 := by
  rw [eulerStepScalar_def, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one]
  simp

/-- Displayed remainder relative error formula with `+ f''(μ₂) (x₂ - x₀) Δ₂²` in the
numerator. -/
noncomputable def paperDeltaR2 (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 R2 : ℝ) : ℝ :=
  (f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) / (2 * hingeScale R2)

/-- Definitional unfolding of `paperDeltaR2`. -/
lemma paperDeltaR2_def (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 R2 : ℝ) :
    paperDeltaR2 f' f'' x0 x2 mu2 delta2 R2 =
      (f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale R2) := rfl

/-- Evaluation formula for `paperDeltaR2`. -/
@[simp, grind =] lemma paperDeltaR2_apply (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 R2 : ℝ) :
    paperDeltaR2 f' f'' x0 x2 mu2 delta2 R2 =
      (f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale R2) := rfl

/-- Corrected remainder relative error formula obtained by second-order Taylor expansion of
`f(μ₂) - f(μ₂ + Δ₂)` around `μ₂`. -/
noncomputable def correctedDeltaR2 (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 R2 : ℝ) : ℝ :=
  (-f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) / (2 * hingeScale R2)

/-- Definitional unfolding of `correctedDeltaR2`. -/
lemma correctedDeltaR2_def (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 R2 : ℝ) :
    correctedDeltaR2 f' f'' x0 x2 mu2 delta2 R2 =
      (-f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale R2) := rfl

/-- Evaluation formula for `correctedDeltaR2`. -/
@[simp, grind =] lemma correctedDeltaR2_apply (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 R2 : ℝ) :
    correctedDeltaR2 f' f'' x0 x2 mu2 delta2 R2 =
      (-f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale R2) := rfl

/-- Displayed relative Taylor-approximation error formula `Δy₂^T` scaled by `hingeScale y₂ᵀ` with
`+ f''(μ₂) (x₂ - x₀) Δ₂²` in the numerator. -/
noncomputable def paperDeltaY2T (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) : ℝ :=
  (f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) / (2 * hingeScale y2T)

/-- Definitional unfolding of `paperDeltaY2T`. -/
lemma paperDeltaY2T_def (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) :
    paperDeltaY2T f' f'' x0 x2 mu2 delta2 y2T =
      (f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale y2T) := rfl

/-- Evaluation formula for `paperDeltaY2T`. -/
@[simp, grind =] lemma paperDeltaY2T_apply (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) :
    paperDeltaY2T f' f'' x0 x2 mu2 delta2 y2T =
      (f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale y2T) := rfl

/-- Corrected relative Taylor-approximation error formula `Δy₂^T` scaled by `hingeScale y₂ᵀ`. -/
noncomputable def correctedDeltaY2T (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) : ℝ :=
  (-f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) / (2 * hingeScale y2T)

/-- Definitional unfolding of `correctedDeltaY2T`. -/
lemma correctedDeltaY2T_def (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) :
    correctedDeltaY2T f' f'' x0 x2 mu2 delta2 y2T =
      (-f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale y2T) := rfl

/-- Evaluation formula for `correctedDeltaY2T`. -/
@[simp, grind =] lemma correctedDeltaY2T_apply (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) :
    correctedDeltaY2T f' f'' x0 x2 mu2 delta2 y2T =
      (-f'' mu2 * (x2 - x0) * delta2 ^ 2 - 2 * f' mu2 * (x2 - x0) * delta2) /
        (2 * hingeScale y2T) := rfl

/-- `correctedDeltaY2T` coincides with `correctedDeltaR2` evaluated at scale `y₂ᵀ`. -/
theorem correctedDeltaY2T_eq_correctedDeltaR2 (f' f'' : ℝ → ℝ) (x0 x2 mu2 delta2 y2T : ℝ) :
    correctedDeltaY2T f' f'' x0 x2 mu2 delta2 y2T =
      correctedDeltaR2 f' f'' x0 x2 mu2 delta2 y2T := rfl

/-- For every quadratic vector field `f(y) = a y² + b y + c`, the exact relative remainder error
`(f μ₂ - f(μ₂ + Δ₂)) (x₂ - x₀) / hingeScale R₂` coincides identically with `correctedDeltaR2`. -/
theorem correctedDeltaR2_eq_of_quadratic (a b c x0 x2 mu2 delta2 R2 : ℝ) :
    let f : ℝ → ℝ := fun y ↦ a * y ^ 2 + b * y + c
    (f mu2 - f (mu2 + delta2)) * (x2 - x0) / hingeScale R2 =
      correctedDeltaR2 (fun y ↦ 2 * a * y + b) (fun _ ↦ 2 * a) x0 x2 mu2 delta2 R2 := by
  intro f
  have hpos : hingeScale R2 ≠ 0 := (hingeScale_pos R2).ne'
  rw [correctedDeltaR2_apply]
  dsimp only [f]
  field_simp [hpos]
  ring

/-- Third-order Taylor error bound for `correctedDeltaR2`: when `f` is `C²` at `μ₂` and `C³` on
the interval between `μ₂` and `μ₂ + Δ₂` with `|f'''| ≤ M₃`, the truncation error is bounded by
`M₃ * |x₂ - x₀| / (6 * hingeScale R₂) * |Δ₂| ^ 3`. -/
theorem correctedDeltaR2_taylor_bound {f : ℝ → ℝ} {x0 x2 mu2 delta2 R2 M3 : ℝ}
    (hC2 : ContDiffAt ℝ 2 f mu2)
    (hC3 : ContDiffOn ℝ 3 f (Set.uIcc mu2 (mu2 + delta2)))
    (hM3 : ∀ ξ ∈ Set.uIcc mu2 (mu2 + delta2), |iteratedDeriv 3 f ξ| ≤ M3) :
    |(f mu2 - f (mu2 + delta2)) * (x2 - x0) / hingeScale R2 -
        correctedDeltaR2 (deriv f) (deriv (deriv f)) x0 x2 mu2 delta2 R2| ≤
      M3 * |x2 - x0| / (6 * hingeScale R2) * |delta2| ^ 3 := by
  by_cases hdelta : delta2 = 0
  · subst hdelta
    simp
  · have hx : mu2 ≠ mu2 + delta2 := fun h ↦ hdelta (by linarith)
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx hC3
    have hu : UniqueDiffOn ℝ (Set.uIcc mu2 (mu2 + delta2)) := uniqueDiffOn_uIcc hx
    have hmem : mu2 ∈ Set.uIcc mu2 (mu2 + delta2) := Set.left_mem_uIcc
    have hd0 : iteratedDerivWithin 0 f (Set.uIcc mu2 (mu2 + delta2)) mu2 = f mu2 := by
      simp
    have hd1 : iteratedDerivWithin 1 f (Set.uIcc mu2 (mu2 + delta2)) mu2 = deriv f mu2 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hC2.of_le (by norm_num)) hmem,
        iteratedDeriv_one]
    have hd2 : iteratedDerivWithin 2 f (Set.uIcc mu2 (mu2 + delta2)) mu2 =
        deriv (deriv f) mu2 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu hC2 hmem, iteratedDeriv_succ, iteratedDeriv_one]
    have htw : taylorWithinEval f 2 (Set.uIcc mu2 (mu2 + delta2)) mu2 (mu2 + delta2) =
        f mu2 + deriv f mu2 * delta2 + deriv (deriv f) mu2 * delta2 ^ 2 / 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul, hd0,
        Nat.factorial_one, add_sub_cancel_left, pow_one, one_mul, hd1, Nat.factorial_two,
        Nat.cast_ofNat, hd2]
      ring
    rw [htw, show mu2 + delta2 - mu2 = delta2 by ring] at hrem
    have hrem' : f mu2 - f (mu2 + delta2) =
        -(deriv f mu2 * delta2 + deriv (deriv f) mu2 * delta2 ^ 2 / 2 +
          iteratedDeriv 3 f ξ * delta2 ^ 3 / 6) := by
      have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
      rw [hfac] at hrem
      linarith
    have hscale_pos : 0 < hingeScale R2 := hingeScale_pos R2
    have hdiff_eq :
        (f mu2 - f (mu2 + delta2)) * (x2 - x0) / hingeScale R2 -
          correctedDeltaR2 (deriv f) (deriv (deriv f)) x0 x2 mu2 delta2 R2 =
          -(iteratedDeriv 3 f ξ * delta2 ^ 3 * (x2 - x0)) / (6 * hingeScale R2) := by
      rw [hrem', correctedDeltaR2_apply]
      field_simp [hscale_pos.ne']
      ring
    rw [hdiff_eq, abs_div, abs_neg, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < 6 * hingeScale R2)]
    have hξ_mem : ξ ∈ Set.uIcc mu2 (mu2 + delta2) := Set.Ioo_subset_Icc_self hξ
    have hMξ : |iteratedDeriv 3 f ξ| ≤ M3 := hM3 ξ hξ_mem
    calc
      |iteratedDeriv 3 f ξ| * |delta2| ^ 3 * |x2 - x0| / (6 * hingeScale R2)
          = |iteratedDeriv 3 f ξ| * |x2 - x0| / (6 * hingeScale R2) * |delta2| ^ 3 := by ring
      _ ≤ M3 * |x2 - x0| / (6 * hingeScale R2) * |delta2| ^ 3 := by gcongr

/-- Concrete discrepancy on the second numerical example (`f(y) = y²`, `x₀ = -10`, `x₂ = -9`,
`μ₂ = 1`, `Δ₂ = 1/10`, `R₂ = 1`): `paperDeltaR2` evaluates to `-19/100`, whereas the exact
relative remainder error and `correctedDeltaR2` both evaluate to `-21/100`. -/
theorem paperDeltaR2_quadratic_discrepancy :
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    let f' : ℝ → ℝ := fun y ↦ 2 * y
    let f'' : ℝ → ℝ := fun _ ↦ 2
    paperDeltaR2 f' f'' (-10) (-9) 1 (1 / 10) 1 = -19 / 100 ∧
      (f 1 - f (1 + 1 / 10)) * (-9 - (-10)) / hingeScale 1 = -21 / 100 ∧
      correctedDeltaR2 f' f'' (-10) (-9) 1 (1 / 10) 1 = -21 / 100 ∧
      paperDeltaR2 f' f'' (-10) (-9) 1 (1 / 10) 1 ≠
        (f 1 - f (1 + 1 / 10)) * (-9 - (-10)) / hingeScale 1 := by
  intro f f' f''
  have h1 : paperDeltaR2 f' f'' (-10) (-9) 1 (1 / 10) 1 = -19 / 100 := by
    simp [paperDeltaR2_apply, f', f'']; norm_num
  have h2 : (f 1 - f (1 + 1 / 10)) * (-9 - (-10)) / hingeScale 1 = -21 / 100 := by
    simp [f]; norm_num
  have h3 : correctedDeltaR2 f' f'' (-10) (-9) 1 (1 / 10) 1 = -21 / 100 := by
    simp [correctedDeltaR2_apply, f', f'']; norm_num
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2]
  norm_num

/-- Displayed quenching test `|relDiff| > |ε_g - |Δy₂^T||` with outer absolute value bars. -/
def paperShouldQuench (epsG relDiff deltaY2T : ℝ) : Prop :=
  |relDiff| > |epsG - (|deltaY2T|)|

lemma paperShouldQuench_def (epsG relDiff deltaY2T : ℝ) :
    paperShouldQuench epsG relDiff deltaY2T = (|relDiff| > |epsG - (|deltaY2T|)|) := rfl

@[simp, grind =] lemma paperShouldQuench_iff (epsG relDiff deltaY2T : ℝ) :
    paperShouldQuench epsG relDiff deltaY2T ↔ |relDiff| > |epsG - (|deltaY2T|)| := Iff.rfl

/-- Repaired quenching test `|relDiff| > ε_g - |Δy₂^T|` without outer absolute value bars. -/
def repairedShouldQuench (epsG relDiff deltaY2T : ℝ) : Prop :=
  |relDiff| > epsG - |deltaY2T|

lemma repairedShouldQuench_def (epsG relDiff deltaY2T : ℝ) :
    repairedShouldQuench epsG relDiff deltaY2T = (|relDiff| > epsG - |deltaY2T|) := rfl

@[simp, grind =] lemma repairedShouldQuench_iff (epsG relDiff deltaY2T : ℝ) :
    repairedShouldQuench epsG relDiff deltaY2T ↔ |relDiff| > epsG - |deltaY2T| := Iff.rfl

/-- Additive characterization `|relDiff| + |Δy₂^T| > ε_g` of `repairedShouldQuench`. -/
theorem repairedShouldQuench_iff_add (epsG relDiff deltaY2T : ℝ) :
    repairedShouldQuench epsG relDiff deltaY2T ↔ |relDiff| + |deltaY2T| > epsG := by
  rw [repairedShouldQuench_iff, gt_iff_lt, gt_iff_lt, sub_lt_iff_lt_add]

/-- Selection operator choosing `y₂ᵀ` when quenching triggers and `y₂` otherwise. -/
def quenchSelect (shouldQuench : Bool) (y2T y2 : ℝ) : ℝ :=
  if shouldQuench then y2T else y2

lemma quenchSelect_def (shouldQuench : Bool) (y2T y2 : ℝ) :
    quenchSelect shouldQuench y2T y2 = if shouldQuench then y2T else y2 := rfl

@[simp, grind =] lemma quenchSelect_true (y2T y2 : ℝ) :
    quenchSelect true y2T y2 = y2T := rfl

@[simp, grind =] lemma quenchSelect_false (y2T y2 : ℝ) :
    quenchSelect false y2T y2 = y2 := rfl

lemma quenchSelect_apply (shouldQuench : Bool) (y2T y2 : ℝ) :
    quenchSelect shouldQuench y2T y2 = if shouldQuench then y2T else y2 := rfl

/-- Post-quench relative global error bound under the repaired quenching rule: if
`|(yExact - y₂ᵀ) / hingeScale y₂ᵀ| ≤ |Δy₂^T|`, then selecting `y₂ᵀ` whenever
`|(y₂ᵀ - y₂) / hingeScale y₂ᵀ| > ε_g - |Δy₂^T|` guarantees
`|(yExact - yOut) / hingeScale y₂ᵀ| ≤ max ε_g |Δy₂^T|`. -/
theorem repaired_quench_post_bound {epsG yExact y2T y2 deltaY2T : ℝ}
    (hT : |(yExact - y2T) / hingeScale y2T| ≤ |deltaY2T|) :
    let yOut := if |(y2T - y2) / hingeScale y2T| > epsG - |deltaY2T| then y2T else y2
    |(yExact - yOut) / hingeScale y2T| ≤ max epsG |deltaY2T| := by
  intro yOut
  dsimp only [yOut]
  split_ifs with hq
  · exact hT.trans (le_max_right epsG |deltaY2T|)
  · have hle : |(y2T - y2) / hingeScale y2T| ≤ epsG - |deltaY2T| := not_lt.mp hq
    have hsplit : (yExact - y2) / hingeScale y2T =
        (yExact - y2T) / hingeScale y2T + (y2T - y2) / hingeScale y2T := by ring
    have htri : |(yExact - y2) / hingeScale y2T| ≤
        |(yExact - y2T) / hingeScale y2T| + |(y2T - y2) / hingeScale y2T| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hsum : |(yExact - y2) / hingeScale y2T| ≤ epsG := by linarith
    exact hsum.trans (le_max_left epsG |deltaY2T|)

/-- Concrete witness realized by an explicit Euler step (`eulerStepScalar (fun y ↦ y)`) where
`|Δy₂^T| > ε_g`, `paperShouldQuench` fails to trigger, and the resulting unquenched Euler step has
relative global error `29 / 1000 > 2 / 100 = max ε_g |Δy₂^T|`, while `repairedShouldQuench`
triggers and preserves the bound. -/
theorem paper_quench_counterexample :
    let epsG : ℝ := 1 / 100
    let yExact : ℝ := 0
    let y2T : ℝ := 2 / 100
    let deltaY2T : ℝ := 2 / 100
    let y2 : ℝ := eulerStepScalar (fun y ↦ y) (1 / 100) (2900 / 101000)
    0 < epsG ∧ |(yExact - y2T) / hingeScale y2T| = |deltaY2T| ∧
      ¬ paperShouldQuench epsG ((y2T - y2) / hingeScale y2T) deltaY2T ∧
      repairedShouldQuench epsG ((y2T - y2) / hingeScale y2T) deltaY2T ∧
      |(yExact - y2) / hingeScale y2T| = 29 / 1000 ∧
      max epsG |deltaY2T| = 2 / 100 ∧
      max epsG |deltaY2T| < |(yExact - y2) / hingeScale y2T| := by
  intro epsG yExact y2T deltaY2T y2
  have hy2 : y2 = 29 / 1000 := by
    dsimp only [y2]
    rw [eulerStepScalar_eq]
    norm_num
  have hs : hingeScale y2T = 1 := by
    dsimp only [y2T]
    simp [hingeScale_apply]
    norm_num
  rw [hy2, hs]
  refine ⟨by norm_num [epsG], by norm_num [yExact, y2T, deltaY2T], ?_, ?_,
    by norm_num [yExact], by norm_num [epsG, deltaY2T], by norm_num [epsG, yExact, deltaY2T]⟩
  · rw [paperShouldQuench_iff]
    norm_num [epsG, y2T, deltaY2T]
  · rw [repairedShouldQuench_iff]
    norm_num [epsG, y2T, deltaY2T]

/-- Repaired quenching operator applied to a candidate numerical state `yCand`. -/
noncomputable def gecApplyQuench (epsG y2T deltaY2T yCand : ℝ) : ℝ :=
  if |(y2T - yCand) / hingeScale y2T| > epsG - |deltaY2T| then y2T else yCand

lemma gecApplyQuench_def (epsG y2T deltaY2T yCand : ℝ) :
    gecApplyQuench epsG y2T deltaY2T yCand =
      if |(y2T - yCand) / hingeScale y2T| > epsG - |deltaY2T| then y2T else yCand := rfl

@[simp, grind =] lemma gecApplyQuench_apply (epsG y2T deltaY2T yCand : ℝ) :
    gecApplyQuench epsG y2T deltaY2T yCand =
      if |(y2T - yCand) / hingeScale y2T| > epsG - |deltaY2T| then y2T else yCand := rfl

/-- Equivalence between `gecApplyQuench` and `quenchSelect` on `repairedShouldQuench`. -/
theorem gecApplyQuench_eq_quenchSelect (epsG y2T deltaY2T yCand : ℝ)
    [Decidable (repairedShouldQuench epsG ((y2T - yCand) / hingeScale y2T) deltaY2T)] :
    gecApplyQuench epsG y2T deltaY2T yCand =
      quenchSelect
        (decide (repairedShouldQuench epsG ((y2T - yCand) / hingeScale y2T) deltaY2T))
        y2T yCand := by
  rw [gecApplyQuench_apply, quenchSelect_apply]
  simp only [repairedShouldQuench_iff, decide_eq_true_eq]

/-- End-to-end quenching error bound under third-order Taylor remainder control: when `f` is
`C²` at `μ₂` and `C³` on `Set.uIcc μ₂ (μ₂ + Δ₂)` with `|f'''| ≤ M₃`, quenching a candidate state
`yCand` against `y₂ᵀ = taylorLagrangeApprox f x₀ y₀ μ₂ x₂` using the certified error bound
`est = |correctedDeltaY2T f' f'' x₀ x₂ μ₂ Δ₂ y₂ᵀ| + M₃ * |x₂ - x₀| / (6 * hingeScale y₂ᵀ) * |Δ₂|³`
bounds the relative error against `yExact = taylorLagrangeApprox f x₀ y₀ (μ₂ + Δ₂) x₂` by
`max ε_g est`. -/
theorem gecApplyQuench_error_bound_of_taylor {f : ℝ → ℝ}
    {epsG x0 y0 x2 mu2 delta2 yCand M3 : ℝ}
    (hC2 : ContDiffAt ℝ 2 f mu2)
    (hC3 : ContDiffOn ℝ 3 f (Set.uIcc mu2 (mu2 + delta2)))
    (hM3 : ∀ ξ ∈ Set.uIcc mu2 (mu2 + delta2), |iteratedDeriv 3 f ξ| ≤ M3) :
    let yExact := taylorLagrangeApprox f x0 y0 (mu2 + delta2) x2
    let y2T := taylorLagrangeApprox f x0 y0 mu2 x2
    let est :=
      |correctedDeltaY2T (deriv f) (deriv (deriv f)) x0 x2 mu2 delta2 y2T| +
        M3 * |x2 - x0| / (6 * hingeScale y2T) * |delta2| ^ 3
    |(yExact - gecApplyQuench epsG y2T est yCand) / hingeScale y2T| ≤ max epsG est := by
  intro yExact y2T est
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 mu2 Set.left_mem_uIcc)
  have hscale_pos : 0 < hingeScale y2T := hingeScale_pos y2T
  have hest_nn : 0 ≤ est :=
    add_nonneg (abs_nonneg _)
      (mul_nonneg (div_nonneg (mul_nonneg hM3_nn (abs_nonneg _)) (by linarith))
        (pow_nonneg (abs_nonneg _) 3))
  have hrem := correctedDeltaR2_taylor_bound (x0 := x0) (x2 := x2) (R2 := y2T) hC2 hC3 hM3
  have hsplit : (yExact - y2T) / hingeScale y2T =
      -((f mu2 - f (mu2 + delta2)) * (x2 - x0) / hingeScale y2T -
          correctedDeltaR2 (deriv f) (deriv (deriv f)) x0 x2 mu2 delta2 y2T +
        correctedDeltaR2 (deriv f) (deriv (deriv f)) x0 x2 mu2 delta2 y2T) := by
    simp only [yExact, y2T, taylorLagrangeApprox_apply]; ring
  have hT : |(yExact - y2T) / hingeScale y2T| ≤ |est| := by
    rw [abs_of_nonneg hest_nn, hsplit, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add_left hrem _).trans_eq ?_)
    dsimp only [est]; rw [correctedDeltaY2T_eq_correctedDeltaR2]; ring
  simpa only [gecApplyQuench_apply, abs_of_nonneg hest_nn] using
    repaired_quench_post_bound (epsG := epsG) (yExact := yExact) (y2T := y2T)
      (y2 := yCand) (deltaY2T := est) hT

/-- Single step of the GEC algorithm combining `eulerStepScalar` with `gecApplyQuench`. -/
noncomputable def gecStep (f : ℝ → ℝ) (epsG h y2T deltaY2T yPrev : ℝ) : ℝ :=
  gecApplyQuench epsG y2T deltaY2T (eulerStepScalar f h yPrev)

lemma gecStep_def (f : ℝ → ℝ) (epsG h y2T deltaY2T yPrev : ℝ) :
    gecStep f epsG h y2T deltaY2T yPrev =
      gecApplyQuench epsG y2T deltaY2T (eulerStepScalar f h yPrev) := rfl

@[simp, grind =] lemma gecStep_apply (f : ℝ → ℝ) (epsG h y2T deltaY2T yPrev : ℝ) :
    gecStep f epsG h y2T deltaY2T yPrev =
      gecApplyQuench epsG y2T deltaY2T (eulerStepScalar f h yPrev) := rfl

/-- Multi-step GEC trajectory starting from `y₀` and advancing by `gecStep`. -/
noncomputable def gecTrajectory (f : ℝ → ℝ) (epsG : ℝ)
    (hs yT deltaYT : ℕ → ℝ) (y0 : ℝ) : ℕ → ℝ
  | 0 => y0
  | k + 1 =>
      gecStep f epsG (hs (k + 1)) (yT (k + 1)) (deltaYT (k + 1))
        (gecTrajectory f epsG hs yT deltaYT y0 k)

@[simp, grind =] lemma gecTrajectory_zero (f : ℝ → ℝ) (epsG : ℝ)
    (hs yT deltaYT : ℕ → ℝ) (y0 : ℝ) :
    gecTrajectory f epsG hs yT deltaYT y0 0 = y0 := rfl

@[simp, grind =] lemma gecTrajectory_succ (f : ℝ → ℝ) (epsG : ℝ)
    (hs yT deltaYT : ℕ → ℝ) (y0 : ℝ) (k : ℕ) :
    gecTrajectory f epsG hs yT deltaYT y0 (k + 1) =
      gecStep f epsG (hs (k + 1)) (yT (k + 1)) (deltaYT (k + 1))
        (gecTrajectory f epsG hs yT deltaYT y0 k) := rfl

/-- Multi-step GEC invariant: if `0 < ε_g`, `y₀ = yExact 0`, and every node `k` satisfies
`|(yExact k - yT k) / hingeScale (yT k)| ≤ |deltaYT k|`, then every iterate of `gecTrajectory`
satisfies `|(yExact k - yNum k) / hingeScale (yT k)| ≤ max ε_g |deltaYT k|`. -/
theorem gec_multistep_invariant (f : ℝ → ℝ) {epsG : ℝ} (hs yT deltaYT yExact : ℕ → ℝ) {y0 : ℝ}
    (hEps : 0 < epsG) (hy0 : y0 = yExact 0)
    (hT : ∀ k : ℕ, |(yExact k - yT k) / hingeScale (yT k)| ≤ |deltaYT k|) :
    ∀ k : ℕ,
      |(yExact k - gecTrajectory f epsG hs yT deltaYT y0 k) / hingeScale (yT k)| ≤
        max epsG |deltaYT k| := by
  intro k
  cases k with
  | zero =>
    rw [gecTrajectory_zero, hy0, sub_self, zero_div, abs_zero]
    exact le_max_of_le_left hEps.le
  | succ m =>
    rw [gecTrajectory_succ, gecStep_apply, gecApplyQuench_apply]
    exact repaired_quench_post_bound (hT (m + 1))

/-- Concrete non-vacuity witness for `gec_multistep_invariant` on the exponential trajectory
`y(x) = 2 e^x` (`y' = y`, `y₀ = 2`) with uniform stepsize `h = 1 / 10` and `ε_g = 1 / 100`. -/
theorem exists_gec_multistep_invariant_witness :
    let f : ℝ → ℝ := fun y ↦ y
    let yExact : ℕ → ℝ := fun k ↦ 2 * Real.exp ((k : ℝ) / 10)
    let hs : ℕ → ℝ := fun _ ↦ 1 / 10
    let yT : ℕ → ℝ := yExact
    let deltaYT : ℕ → ℝ := fun _ ↦ 0
    let epsG : ℝ := 1 / 100
    let y0 : ℝ := 2
    0 < epsG ∧ y0 = yExact 0 ∧
      (∀ k : ℕ, |(yExact k - yT k) / hingeScale (yT k)| ≤ |deltaYT k|) ∧
      ∀ k : ℕ,
        |(yExact k - gecTrajectory f epsG hs yT deltaYT y0 k) / hingeScale (yT k)| ≤
          max epsG |deltaYT k| := by
  intro f yExact hs yT deltaYT epsG y0
  have hEps : 0 < epsG := by norm_num [epsG]
  have hy0 : y0 = yExact 0 := by simp [y0, yExact]
  have hT : ∀ k : ℕ, |(yExact k - yT k) / hingeScale (yT k)| ≤ |deltaYT k| := fun k ↦ by
    simp [yT, deltaYT]
  exact ⟨hEps, hy0, hT, gec_multistep_invariant f hs yT deltaYT yExact hEps hy0 hT⟩

/-- Multi-step Taylor–Lagrange GEC invariant: for any `f : ℝ → ℝ`, `0 < ε_g`, nodes `x : ℕ → ℝ`,
approximated intermediate points `μ : ℕ → ℝ`, remainder offsets `δ : ℕ → ℝ`, and `C³` envelopes
`M3 : ℕ → ℝ` satisfying `C²` at `μ k`, `C³` on `Set.uIcc (μ k) (μ k + δ k)` and `|f'''| ≤ M3 k`
for `k ≥ 1`, defining `yExact k := taylorLagrangeApprox f x₀ y₀ (μ k + δ k) (x k)` (with
`yExact 0 = y₀`), `yT k := taylorLagrangeApprox f x₀ y₀ (μ k) (x k)`, and
`est k := |correctedDeltaY2T f' f'' x₀ (x k) (μ k) (δ k) (yT k)| +`
`M3 k * |x k - x₀| / (6 * hingeScale (yT k)) * |δ k| ^ 3`, every iterate
`gecTrajectory f epsG hs yT est y0 k` satisfies
`|(yExact k - gecTrajectory f epsG hs yT est y0 k) / hingeScale (yT k)| ≤ max epsG |est k|`. -/
theorem gec_multistep_invariant_of_taylor (f : ℝ → ℝ) {epsG x0 y0 : ℝ}
    (hs x mu delta M3 : ℕ → ℝ) (hEps : 0 < epsG) (hx0 : x 0 = x0)
    (hC2 : ∀ k : ℕ, 1 ≤ k → ContDiffAt ℝ 2 f (mu k))
    (hC3 : ∀ k : ℕ, 1 ≤ k → ContDiffOn ℝ 3 f (Set.uIcc (mu k) (mu k + delta k)))
    (hM3 : ∀ k : ℕ, 1 ≤ k →
      ∀ ξ ∈ Set.uIcc (mu k) (mu k + delta k), |iteratedDeriv 3 f ξ| ≤ M3 k) :
    let yExact : ℕ → ℝ := fun k ↦ taylorLagrangeApprox f x0 y0 (mu k + delta k) (x k)
    let yT : ℕ → ℝ := fun k ↦ taylorLagrangeApprox f x0 y0 (mu k) (x k)
    let est : ℕ → ℝ := fun k ↦
      |correctedDeltaY2T (deriv f) (deriv (deriv f)) x0 (x k) (mu k) (delta k) (yT k)| +
        M3 k * |x k - x0| / (6 * hingeScale (yT k)) * |delta k| ^ 3
    ∀ k : ℕ,
      |(yExact k - gecTrajectory f epsG hs yT est y0 k) / hingeScale (yT k)| ≤
        max epsG |est k| := by
  intro yExact yT est k
  cases k with
  | zero =>
    rw [gecTrajectory_zero, show yExact 0 = y0 by simp [yExact, hx0], sub_self, zero_div, abs_zero]
    exact le_max_of_le_left hEps.le
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    have hM3_nn : 0 ≤ M3 (m + 1) :=
      (abs_nonneg _).trans (hM3 (m + 1) hm (mu (m + 1)) Set.left_mem_uIcc)
    have hest_nn : 0 ≤ est (m + 1) :=
      add_nonneg (abs_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg hM3_nn (abs_nonneg _))
        (by linarith [hingeScale_pos (yT (m + 1))])) (pow_nonneg (abs_nonneg _) 3))
    rw [gecTrajectory_succ, gecStep_apply, abs_of_nonneg hest_nn]
    exact gecApplyQuench_error_bound_of_taylor (hC2 (m + 1) hm) (hC3 (m + 1) hm) (hM3 (m + 1) hm)

/-- One-step backtrack reboot state `(x_rb, y₀ + f(μ_rb^V) (x_rb - x₀))`. -/
def rebootState (x_rb y0 x0 : ℝ) (f : ℝ → ℝ) (muV_rb : ℝ) : ℝ × ℝ :=
  (x_rb, y0 + f muV_rb * (x_rb - x0))

/-- Definitional unfolding of `rebootState`. -/
lemma rebootState_def (x_rb y0 x0 : ℝ) (f : ℝ → ℝ) (muV_rb : ℝ) :
    rebootState x_rb y0 x0 f muV_rb = (x_rb, y0 + f muV_rb * (x_rb - x0)) := rfl

/-- Evaluation formula for `rebootState`. -/
@[simp, grind =] lemma rebootState_apply (x_rb y0 x0 : ℝ) (f : ℝ → ℝ) (muV_rb : ℝ) :
    rebootState x_rb y0 x0 f muV_rb = (x_rb, y0 + f muV_rb * (x_rb - x0)) := rfl

/-- Reboot error bound: if `yExact x_rb = y₀ + f(μ_rb) (x_rb - x₀)` and `f` is `M_f`-Lipschitz,
then `|yExact x_rb - (rebootState x_rb y₀ x₀ f μ_rb^V).2| ≤ M_f * |x_rb - x₀| * |μ_rb - μ_rb^V|`. -/
theorem abs_sub_reboot_le {yExact f : ℝ → ℝ} {x_rb y0 x0 mu_rb muV_rb M_f : ℝ}
    (hExact : yExact x_rb = y0 + f mu_rb * (x_rb - x0))
    (hf : ∀ u v : ℝ, |f u - f v| ≤ M_f * |u - v|) :
    |yExact x_rb - (rebootState x_rb y0 x0 f muV_rb).2| ≤
      M_f * |x_rb - x0| * |mu_rb - muV_rb| := by
  rw [rebootState_apply, hExact]
  have hdiff : y0 + f mu_rb * (x_rb - x0) - (y0 + f muV_rb * (x_rb - x0)) =
      (f mu_rb - f muV_rb) * (x_rb - x0) := by ring
  rw [hdiff, abs_mul]
  calc
    |f mu_rb - f muV_rb| * |x_rb - x0| ≤ (M_f * |mu_rb - muV_rb|) * |x_rb - x0| :=
      mul_le_mul_of_nonneg_right (hf mu_rb muV_rb) (abs_nonneg _)
    _ = M_f * |x_rb - x0| * |mu_rb - muV_rb| := by ring

/-- Autonomous ODE reboot error bound: for any solution `yExact` of `y' = f ∘ y` on `[x₀, x_rb]`
with `x₀ < x_rb` and globally `M_f`-Lipschitz `f`, there exists an intermediate state
`μ_rb = yExact ξ` (`ξ ∈ (x₀, x_rb)`) bounding the reboot error by
`M_f * |x_rb - x₀| * |μ_rb - μ_rb^V|`. -/
theorem abs_sub_reboot_le_of_autonomous {yExact f : ℝ → ℝ} {x0 x_rb muV_rb M_f : ℝ}
    (hx : x0 < x_rb) (hsol : IsAutonomousSolutionOn f yExact (Set.Icc x0 x_rb))
    (hf : ∀ u v : ℝ, |f u - f v| ≤ M_f * |u - v|) :
    ∃ ξ ∈ Set.Ioo x0 x_rb,
      |yExact x_rb - (rebootState x_rb (yExact x0) x0 f muV_rb).2| ≤
        M_f * |x_rb - x0| * |yExact ξ - muV_rb| := by
  obtain ⟨ξ, hξ, hy⟩ := exists_lagrange_remainder_of_isAutonomousSolutionOn hx hsol
  rw [taylorLagrangeApprox_apply] at hy
  exact ⟨ξ, hξ, abs_sub_reboot_le hy hf⟩

end RemainderAndQuenching

/-! ### Section 6: Dahlquist Stability Intervals for Explicit Methods and Triples -/

section DahlquistIntervals

/-- Real-axis restriction `(T.stabilityFunction (z : ℂ)).re` of the Runge–Kutta stability
function for a Butcher tableau `T`. -/
noncomputable def explicitStabilityReal {s : ℕ} (T : ButcherTableau s) (z : ℝ) : ℝ :=
  (T.stabilityFunction (z : ℂ)).re

/-- Definitional unfolding of `explicitStabilityReal`. -/
lemma explicitStabilityReal_def {s : ℕ} (T : ButcherTableau s) (z : ℝ) :
    explicitStabilityReal T z = (T.stabilityFunction (z : ℂ)).re := rfl

/-- Evaluation formula for `explicitStabilityReal`. -/
@[simp, grind =] lemma explicitStabilityReal_apply {s : ℕ} (T : ButcherTableau s) (z : ℝ) :
    explicitStabilityReal T z = (T.stabilityFunction (z : ℂ)).re := rfl

/-- For any explicit Butcher tableau `T`, the stability pencil `I_s - z A_ℂ` is lower triangular
for all `z : ℂ`. -/
theorem isLowerTriangular_stabilityPencil_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (z : ℂ) : (T.stabilityPencil z).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_ne hij'.ne, hT i j hij'.le,
    Complex.ofReal_zero, mul_zero, sub_zero]

/-- For any explicit Butcher tableau `T`, `det(I_s - z A_ℂ) = 1` for all `z : ℂ`. -/
theorem det_stabilityPencil_eq_one_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) (z : ℂ) : (T.stabilityPencil z).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_stabilityPencil_of_isExplicit hT z)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq, hT i i le_rfl,
    Complex.ofReal_zero, mul_zero, sub_zero]

/-- Dahlquist linear test identity for any explicit Butcher tableau:
`T.explicitStep (fun μ ↦ a * μ) h μ₀ = explicitStabilityReal T (h * a) * μ₀`. -/
theorem explicitStep_dahlquist_mul {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (a h μ₀ : ℝ) :
    T.explicitStep (fun μ ↦ a * μ) h μ₀ = explicitStabilityReal T (h * a) * μ₀ := by
  let z : ℂ := ((h * a : ℝ) : ℂ)
  let Y : Fin s → ℝ := T.explicitStages (fun μ ↦ a * μ) h μ₀
  let Yℂ : Fin s → ℂ := fun i ↦ (Y i : ℂ)
  have hY_stage := T.isStageSolution_explicitStages hT (fun μ ↦ a * μ) h μ₀
  have hY_eq : ∀ i : Fin s, Y i - (h * a) * ∑ j : Fin s, T.matrix i j * Y j = μ₀ := by
    intro i
    have hi := ButcherTableau.isStageSolution_iff_forall.mp hY_stage i
    simp only [smul_eq_mul] at hi
    have hsum : (∑ j : Fin s, T.matrix i j * (a * Y j)) =
        a * ∑ j : Fin s, T.matrix i j * Y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum] at hi
    linarith
  have hpencil_mul : T.stabilityPencil z *ᵥ Yℂ = (μ₀ : ℂ) • (1 : Fin s → ℂ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ButcherTableau.stabilityPencil_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have h1 : (∑ j : Fin s, (1 : Matrix (Fin s) (Fin s) ℂ) i j * Yℂ j) = Yℂ i := by
      simp [Matrix.one_apply]
    have h2 : (∑ j : Fin s, z * (T.matrix i j : ℂ) * Yℂ j) =
        z * ∑ j : Fin s, (T.matrix i j : ℂ) * Yℂ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
    have hcast := congrArg Complex.ofReal (hY_eq i)
    simpa [z, Yℂ] using hcast
  have hdet : (T.stabilityPencil z).det = 1 := det_stabilityPencil_eq_one_of_isExplicit hT z
  have hu : IsUnit (T.stabilityPencil z).det := by rw [hdet]; exact isUnit_one
  have hYℂ : Yℂ = (μ₀ : ℂ) • ((T.stabilityPencil z)⁻¹ *ᵥ 1) := by
    calc
      Yℂ = (1 : Matrix (Fin s) (Fin s) ℂ) *ᵥ Yℂ := (Matrix.one_mulVec Yℂ).symm
      _ = ((T.stabilityPencil z)⁻¹ * T.stabilityPencil z) *ᵥ Yℂ := by
        rw [Matrix.nonsing_inv_mul _ hu]
      _ = (T.stabilityPencil z)⁻¹ *ᵥ (T.stabilityPencil z *ᵥ Yℂ) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = (μ₀ : ℂ) • ((T.stabilityPencil z)⁻¹ *ᵥ 1) := by
        rw [hpencil_mul, Matrix.mulVec_smul]
  have hstepℂ :
      ((T.explicitStep (fun μ ↦ a * μ) h μ₀ : ℝ) : ℂ) =
        (μ₀ : ℂ) * T.stabilityFunction z := by
    have hstep_real : T.explicitStep (fun μ ↦ a * μ) h μ₀ =
        μ₀ + (h * a) * ∑ i : Fin s, T.weights i * Y i := by
      rw [ButcherTableau.explicitStep_eq_add_smul]
      simp only [smul_eq_mul, Y]
      have hsum : (∑ i : Fin s, T.weights i * (a * Y i)) =
          a * ∑ i : Fin s, T.weights i * Y i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      ring
    have hdet_ne : (T.stabilityPencil z).det ≠ 0 := by rw [hdet]; exact one_ne_zero
    rw [hstep_real, T.stabilityFunction_of_det_ne_zero hdet_ne]
    have hdot : dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1) =
        ∑ i : Fin s, (T.weights i : ℂ) * ((T.stabilityPencil z)⁻¹ *ᵥ 1) i := rfl
    have hYsum : (∑ i : Fin s, (T.weights i : ℂ) * (Y i : ℂ)) =
        (μ₀ : ℂ) * dotProduct T.complexWeights ((T.stabilityPencil z)⁻¹ *ᵥ 1) := by
      change (∑ i : Fin s, (T.weights i : ℂ) * Yℂ i) = _
      rw [hYℂ, hdot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_eq_mul]; ring
    push_cast
    rw [show (h : ℂ) * (a : ℂ) = z by simp [z], hYsum]
    ring
  have hre := congrArg Complex.re hstepℂ
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre, explicitStabilityReal_apply, mul_comm μ₀]

/-- Dahlquist linear decay test identity `T.explicitStep (fun μ ↦ -λ * μ) h μ₀ = R_T(-λ h) * μ₀`
for any explicit Butcher tableau `T`. -/
theorem explicitStep_dahlquist {s : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (lam h μ₀ : ℝ) :
    T.explicitStep (fun μ ↦ -lam * μ) h μ₀ = explicitStabilityReal T (-lam * h) * μ₀ := by
  simpa [mul_comm h (-lam)] using explicitStep_dahlquist_mul hT (-lam) h μ₀

/-- Dahlquist stability interval property for an explicit embedded Runge–Kutta triple: if all three
embedded stability functions map `(-c, 0)` into `(0, 1)`, then for `0 < λ`, `0 < h < c / λ`, and
`0 < μ₀`, all three RK outputs lie strictly in `(0, μ₀)` (so `0 < μ₁ / μ₀ < 1`). -/
theorem triple_dahlquist_stability_interval {s : ℕ} {T : EmbeddedRKTriple s}
    (hT : T.toLowTableau.IsExplicit) {c lam h mu0 : ℝ}
    (hLow : ∀ z ∈ Set.Ioo (-c) 0, explicitStabilityReal T.toLowTableau z ∈ Set.Ioo 0 1)
    (hHigh : ∀ z ∈ Set.Ioo (-c) 0, explicitStabilityReal T.toHighTableau z ∈ Set.Ioo 0 1)
    (hVH : ∀ z ∈ Set.Ioo (-c) 0, explicitStabilityReal T.toVeryHighTableau z ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hh0 : 0 < h) (hhc : h < c / lam) (hmu0 : 0 < mu0) :
    let f : ℝ → ℝ := fun μ ↦ -lam * μ
    T.toLowTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      T.toHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      T.toVeryHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 := by
  intro f
  have hlh : lam * h < c := (lt_div_iff₀' hlam).mp hhc
  have hz : -lam * h ∈ Set.Ioo (-c) 0 := ⟨by linarith, by nlinarith⟩
  have hT_high : T.toHighTableau.IsExplicit := hT
  have hT_vh : T.toVeryHighTableau.IsExplicit := hT
  have h1 := hLow (-lam * h) hz
  have h2 := hHigh (-lam * h) hz
  have h3 := hVH (-lam * h) hz
  refine ⟨?_, ?_, ?_⟩
  · rw [explicitStep_dahlquist hT]
    exact ⟨mul_pos h1.1 hmu0, by simpa using mul_lt_mul_of_pos_right h1.2 hmu0⟩
  · rw [explicitStep_dahlquist hT_high]
    exact ⟨mul_pos h2.1 hmu0, by simpa using mul_lt_mul_of_pos_right h2.2 hmu0⟩
  · rw [explicitStep_dahlquist hT_vh]
    exact ⟨mul_pos h3.1 hmu0, by simpa using mul_lt_mul_of_pos_right h3.2 hmu0⟩

/-- Shared-stage Dahlquist stability interval property for an explicit embedded Runge–Kutta triple:
under the hypotheses of `triple_dahlquist_stability_interval`, for any base abscissa `x` and
autonomous decay field `g := fun _ μ ↦ -λ * μ`, all four shared-stage step operators
`standardLowStep`, `modifiedLowStep`, `highStep`, and `veryHighStep` map `(μ₀, μ₀)` into
`(0, μ₀)`. -/
theorem triple_sharedSteps_dahlquist_stability_interval {s : ℕ} {T : EmbeddedRKTriple s}
    (hT : T.toLowTableau.IsExplicit) {c lam h mu0 : ℝ}
    (hLow : ∀ z ∈ Set.Ioo (-c) 0, explicitStabilityReal T.toLowTableau z ∈ Set.Ioo 0 1)
    (hHigh : ∀ z ∈ Set.Ioo (-c) 0, explicitStabilityReal T.toHighTableau z ∈ Set.Ioo 0 1)
    (hVH : ∀ z ∈ Set.Ioo (-c) 0, explicitStabilityReal T.toVeryHighTableau z ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (hh0 : 0 < h) (hhc : h < c / lam) (hmu0 : 0 < mu0) (x : ℝ) :
    let g : ℝ → ℝ → ℝ := fun _ μ ↦ -lam * μ
    T.standardLowStep g x h mu0 mu0 ∈ Set.Ioo 0 mu0 ∧
      T.modifiedLowStep g x h mu0 mu0 ∈ Set.Ioo 0 mu0 ∧
      T.highStep g x h mu0 mu0 ∈ Set.Ioo 0 mu0 ∧
      T.veryHighStep g x h mu0 ∈ Set.Ioo 0 mu0 := by
  obtain ⟨h1, h2, h3⟩ :=
    triple_dahlquist_stability_interval hT hLow hHigh hVH hlam hh0 hhc hmu0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [T.standardLowStep_autonomous_eq] using h1
  · simpa only [T.modifiedLowStep_autonomous_eq] using h1
  · simpa only [T.highStep_autonomous_eq] using h2
  · simpa only [T.veryHighStep_autonomous_eq] using h3

/-- Explicit linear stability polynomial `R(z) = 1 + z` of `forwardEulerTableau`. -/
theorem forwardEulerTableau_stabilityFunction (z : ℂ) :
    forwardEulerTableau.stabilityFunction z = 1 + z := by
  have hdet : (forwardEulerTableau.stabilityPencil z).det = 1 :=
    det_stabilityPencil_eq_one_of_isExplicit forwardEulerTableau_isExplicit z
  have hdet_ne : (forwardEulerTableau.stabilityPencil z).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  rw [forwardEulerTableau.stabilityFunction_eq_det_div hdet_ne, hdet, div_one, Matrix.det_unique]
  simp

/-- Forward Euler stability interval: `explicitStabilityReal forwardEulerTableau z ∈ (0, 1)`
for all `z ∈ (-1, 0)`. -/
theorem forwardEulerTableau_stability_interval {z : ℝ} (hz : z ∈ Set.Ioo (-1) 0) :
    explicitStabilityReal forwardEulerTableau z ∈ Set.Ioo 0 1 := by
  rw [explicitStabilityReal_apply, forwardEulerTableau_stabilityFunction]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Set.mem_Ioo]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Explicit Heun stability interval: `explicitStabilityReal heunTableau z ∈ (0, 1)` for all
`z ∈ (-2, 0)`. -/
theorem heunTableau_stability_interval {z : ℝ} (hz : z ∈ Set.Ioo (-2) 0) :
    explicitStabilityReal heunTableau z ∈ Set.Ioo 0 1 := by
  rw [explicitStabilityReal_apply, heunTableau_stabilityFunction]
  have hre : (1 + (z : ℂ) + (z : ℂ) ^ 2 / 2).re = 1 + z + z ^ 2 / 2 := by
    norm_cast
  rw [hre, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (z + 1)]
  · have hfac : z + z ^ 2 / 2 = z * (1 + z / 2) := by ring
    have hpos : 0 < 1 + z / 2 := by linarith [hz.1]
    have hneg : z * (1 + z / 2) < 0 := mul_neg_of_neg_of_pos hz.2 hpos
    linarith

/-- Explicit cubic stability polynomial `R(z) = 1 + z + z² / 2 + z³ / 6` of
`shuOsherRK3Tableau`. -/
theorem shuOsherRK3Tableau_stabilityFunction (z : ℂ) :
    shuOsherRK3Tableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  have hdet : (shuOsherRK3Tableau.stabilityPencil z).det = 1 :=
    det_stabilityPencil_eq_one_of_isExplicit shuOsherRK3Tableau_isExplicit z
  have hdet_ne : (shuOsherRK3Tableau.stabilityPencil z).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  rw [shuOsherRK3Tableau.stabilityFunction_eq_det_div hdet_ne, hdet, div_one, Matrix.det_fin_three]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    shuOsherRK3Tableau_matrix_of_le (le_refl (0 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (0 : Fin 3) ≤ 1 by decide),
    shuOsherRK3Tableau_matrix_of_le (show (0 : Fin 3) ≤ 2 by decide),
    shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide),
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
    shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_two_zero,
    shuOsherRK3Tableau_matrix_two_one, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two]
  push_cast
  ring

private lemma cubicStabilityPoly_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (-3 / 2) 0) :
    1 + z + z ^ 2 / 2 + z ^ 3 / 6 ∈ Set.Ioo 0 1 := by
  rw [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hdecomp : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 =
        (z + 3 / 2) * ((z + 3 / 4) ^ 2 / 6 + 51 / 96) + 1 / 16 := by ring
    have hpos1 : 0 < z + 3 / 2 := by linarith [hz.1]
    have hpos2 : 0 < (z + 3 / 4) ^ 2 / 6 + 51 / 96 := by positivity
    have hprod : 0 < (z + 3 / 2) * ((z + 3 / 4) ^ 2 / 6 + 51 / 96) := mul_pos hpos1 hpos2
    linarith
  · have hdecomp : z + z ^ 2 / 2 + z ^ 3 / 6 = z * ((z + 3 / 2) ^ 2 / 6 + 5 / 8) := by ring
    have hpos : 0 < (z + 3 / 2) ^ 2 / 6 + 5 / 8 := by positivity
    have hneg : z * ((z + 3 / 2) ^ 2 / 6 + 5 / 8) < 0 := mul_neg_of_neg_of_pos hz.2 hpos
    linarith

/-- Three-stage Shu–Osher RK3 stability interval: `explicitStabilityReal shuOsherRK3Tableau z`
lies in `(0, 1)` for all `z ∈ (-1, 0)`. -/
theorem shuOsherRK3Tableau_stability_interval {z : ℝ} (hz : z ∈ Set.Ioo (-1) 0) :
    explicitStabilityReal shuOsherRK3Tableau z ∈ Set.Ioo 0 1 := by
  rw [explicitStabilityReal_apply, shuOsherRK3Tableau_stabilityFunction]
  have hre : (1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6).re =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    norm_cast
  rw [hre, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hdecomp : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 = (1 + z) + z ^ 2 / 6 * (3 + z) := by ring
    have h1 : 0 < 1 + z := by linarith [hz.1]
    have h2 : 0 ≤ z ^ 2 / 6 * (3 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
    linarith
  · have hdecomp : z + z ^ 2 / 2 + z ^ 3 / 6 = z * ((z + 3 / 2) ^ 2 / 6 + 5 / 8) := by ring
    have hpos : 0 < (z + 3 / 2) ^ 2 / 6 + 5 / 8 := by positivity
    have hneg : z * ((z + 3 / 2) ^ 2 / 6 + 5 / 8) < 0 := mul_neg_of_neg_of_pos hz.2 hpos
    linarith

/-- Extended Shu–Osher RK3 stability interval: `explicitStabilityReal shuOsherRK3Tableau z`
lies in `(0, 1)` for all `z ∈ (-3 / 2, 0)`. -/
theorem shuOsherRK3Tableau_stability_interval_sharp {z : ℝ} (hz : z ∈ Set.Ioo (-3 / 2) 0) :
    explicitStabilityReal shuOsherRK3Tableau z ∈ Set.Ioo 0 1 := by
  rw [explicitStabilityReal_apply, shuOsherRK3Tableau_stabilityFunction]
  have hre : (1 + (z : ℂ) + (z : ℂ) ^ 2 / 2 + (z : ℂ) ^ 3 / 6).re =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    norm_cast
  rw [hre]
  exact cubicStabilityPoly_mem_Ioo hz

/-- Classical RK4 stability polynomial interval: `rk4StabilityPoly z ∈ (0, 1)` for all
`z ∈ (-1, 0)`. -/
theorem rk4StabilityPoly_stability_interval {z : ℝ} (hz : z ∈ Set.Ioo (-1) 0) :
    rk4StabilityPoly z ∈ Set.Ioo 0 1 := by
  rw [rk4StabilityPoly_apply, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · have hdecomp : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 =
        (1 + z) + z ^ 2 / 6 * (3 + z) + z ^ 4 / 24 := by ring
    have h1 : 0 < 1 + z := by linarith [hz.1]
    have h2 : 0 ≤ z ^ 2 / 6 * (3 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
    have h3 : 0 ≤ z ^ 4 / 24 := by positivity
    linarith
  · have hdecomp : z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 =
        z * ((1 + z / 2) + z ^ 2 / 24 * (4 + z)) := by ring
    have h1 : 0 < 1 + z / 2 := by linarith [hz.1]
    have h2 : 0 ≤ z ^ 2 / 24 * (4 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
    have hneg : z * ((1 + z / 2) + z ^ 2 / 24 * (4 + z)) < 0 :=
      mul_neg_of_neg_of_pos hz.2 (by linarith)
    linarith

/-- Concrete triple stability witness on `heunEulerTriple`: for `0 < λ`, `0 < h < 1 / λ`, and
`0 < μ₀`, all three embedded steps on `μ' = -λ μ` remain strictly in `(0, μ₀)`. -/
theorem heunEulerTriple_dahlquist_stability_interval {lam h mu0 : ℝ}
    (hlam : 0 < lam) (hh0 : 0 < h) (hh1 : h < 1 / lam) (hmu0 : 0 < mu0) :
    let f : ℝ → ℝ := fun μ ↦ -lam * μ
    heunEulerTriple.toLowTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      heunEulerTriple.toHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      heunEulerTriple.toVeryHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 := by
  have hlow_sf : ∀ z : ℂ, heunEulerTriple.toLowTableau.stabilityFunction z = 1 + z := by
    intro z
    have hdet : (heunEulerTriple.toLowTableau.stabilityPencil z).det = 1 :=
      det_stabilityPencil_eq_one_of_isExplicit heunEulerTriple_toLowTableau_isExplicit z
    have hdet_ne : (heunEulerTriple.toLowTableau.stabilityPencil z).det ≠ 0 := by
      rw [hdet]; exact one_ne_zero
    rw [heunEulerTriple.toLowTableau.stabilityFunction_eq_det_div hdet_ne, hdet, div_one,
      Matrix.det_fin_two]
    simp [ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply]
  have hhigh_eq : heunEulerTriple.toHighTableau = heunTableau := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp
    · simp
    · fin_cases i <;> simp
  have hvh_eq : heunEulerTriple.toVeryHighTableau = heunTableau := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp
    · simp
    · fin_cases i <;> simp
  refine triple_dahlquist_stability_interval heunEulerTriple_toLowTableau_isExplicit
    (c := 1) ?_ ?_ ?_ hlam hh0 hh1 hmu0
  · intro z hz
    rw [explicitStabilityReal_apply, hlow_sf]
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Set.mem_Ioo]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · intro z hz
    rw [hhigh_eq]
    exact heunTableau_stability_interval ⟨by linarith [hz.1], hz.2⟩
  · intro z hz
    rw [hvh_eq]
    exact heunTableau_stability_interval ⟨by linarith [hz.1], hz.2⟩

/-- Concrete 12-stage DP853-sparse triple stability theorem on `sparse12Triple`: for `0 < λ`,
`0 < h < (3 / 2) / λ`, and `0 < μ₀`, all three embedded steps on `μ' = -λ μ` remain strictly in
`(0, μ₀)`. -/
theorem sparse12Triple_dahlquist_stability_interval {lam h mu0 : ℝ}
    (hlam : 0 < lam) (hh0 : 0 < h) (hhc : h < (3 / 2) / lam) (hmu0 : 0 < mu0) :
    let f : ℝ → ℝ := fun μ ↦ -lam * μ
    sparse12Triple.toLowTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      sparse12Triple.toHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      sparse12Triple.toVeryHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 := by
  refine triple_dahlquist_stability_interval sparse12Triple_toLowTableau_isExplicit
    (c := 3 / 2) ?_ ?_ ?_ hlam hh0 hhc hmu0
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Triple_explicitStabilityReal_eq z).1]
    exact cubicStabilityPoly_mem_Ioo ⟨by linarith [hz.1], hz.2⟩
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Triple_explicitStabilityReal_eq z).2.1]
    exact cubicStabilityPoly_mem_Ioo ⟨by linarith [hz.1], hz.2⟩
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Triple_explicitStabilityReal_eq z).2.2]
    exact cubicStabilityPoly_mem_Ioo ⟨by linarith [hz.1], hz.2⟩

/-- Concrete 12-stage order-separated `(3, 4, 4)` DP853-sparse triple stability theorem on
`sparse12Order34Triple`: for `0 < λ`, `0 < h < 1 / λ`, and `0 < μ₀`, all three embedded steps on
`μ' = -λ μ` remain strictly in `(0, μ₀)`. -/
theorem sparse12Order34Triple_dahlquist_stability_interval {lam h mu0 : ℝ}
    (hlam : 0 < lam) (hh0 : 0 < h) (hhc : h < 1 / lam) (hmu0 : 0 < mu0) :
    let f : ℝ → ℝ := fun μ ↦ -lam * μ
    sparse12Order34Triple.toLowTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      sparse12Order34Triple.toHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      sparse12Order34Triple.toVeryHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 := by
  refine triple_dahlquist_stability_interval sparse12Order34Triple_toLowTableau_isExplicit
    (c := 1) ?_ ?_ ?_ hlam hh0 hhc hmu0
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Order34Triple_explicitStabilityReal_eq z).1]
    exact cubicStabilityPoly_mem_Ioo ⟨by linarith [hz.1], hz.2⟩
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Order34Triple_explicitStabilityReal_eq z).2.1,
      ← rk4StabilityPoly_apply]
    exact rk4StabilityPoly_stability_interval hz
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Order34Triple_explicitStabilityReal_eq z).2.2,
      ← rk4StabilityPoly_apply]
    exact rk4StabilityPoly_stability_interval hz

/-- Concrete 12-stage order-separated `(3, 5, 5)` DP853-sparse triple stability theorem on
`sparse12Order35Triple`: for `0 < λ`, `0 < h < 1 / λ`, and `0 < μ₀`, all three embedded steps on
`μ' = -λ μ` remain strictly in `(0, μ₀)`. -/
theorem sparse12Order35Triple_dahlquist_stability_interval {lam h mu0 : ℝ}
    (hlam : 0 < lam) (hh0 : 0 < h) (hhc : h < 1 / lam) (hmu0 : 0 < mu0) :
    let f : ℝ → ℝ := fun μ ↦ -lam * μ
    sparse12Order35Triple.toLowTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      sparse12Order35Triple.toHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 ∧
      sparse12Order35Triple.toVeryHighTableau.explicitStep f h mu0 ∈ Set.Ioo 0 mu0 := by
  have h5 : ∀ z ∈ Set.Ioo (-1 : ℝ) 0,
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 640 ∈ Set.Ioo 0 1 := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hdecomp :
          1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 640 =
            (1 + z) + z ^ 2 / 6 * (3 + z) + z ^ 4 / 120 * (5 + z) + z ^ 6 / 640 := by ring
      have h1 : 0 < 1 + z := by linarith [hz.1]
      have h2 : 0 ≤ z ^ 2 / 6 * (3 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
      have h3 : 0 ≤ z ^ 4 / 120 * (5 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
      have h4 : 0 ≤ z ^ 6 / 640 := by positivity
      linarith
    · have hdecomp :
          z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 640 =
            z * ((1 + z / 2) + z ^ 2 / 24 * (4 + z) + z ^ 4 / 640 * (16 / 3 + z)) := by ring
      have h1 : 0 < 1 + z / 2 := by linarith [hz.1]
      have h2 : 0 ≤ z ^ 2 / 24 * (4 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
      have h3 : 0 ≤ z ^ 4 / 640 * (16 / 3 + z) := mul_nonneg (by positivity) (by linarith [hz.1])
      have hneg :
          z * ((1 + z / 2) + z ^ 2 / 24 * (4 + z) + z ^ 4 / 640 * (16 / 3 + z)) < 0 :=
        mul_neg_of_neg_of_pos hz.2 (by linarith)
      linarith
  refine triple_dahlquist_stability_interval sparse12Order35Triple_toLowTableau_isExplicit
    (c := 1) ?_ ?_ ?_ hlam hh0 hhc hmu0
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Order35Triple_explicitStabilityReal_eq z).1]
    exact cubicStabilityPoly_mem_Ioo ⟨by linarith [hz.1], hz.2⟩
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Order35Triple_explicitStabilityReal_eq z).2.1]
    exact h5 z hz
  · intro z hz
    rw [explicitStabilityReal_apply, (sparse12Order35Triple_explicitStabilityReal_eq z).2.2]
    exact h5 z hz

end DahlquistIntervals

/-! ### Finite-Difference Newton Solver and Uniform `ε_ρ` Tolerance -/

section Appendices

/-- Nonlinear residual `F_ξ(ξ) = y_μ - y₀ - f(yEst ξ) (x_μ - x₀)` solved to determine the
initial intermediate abscissa `ξ₁`. -/
def fdNewtonResidual (yMu y0 xMu x0 : ℝ) (f yEst : ℝ → ℝ) (xi : ℝ) : ℝ :=
  yMu - y0 - f (yEst xi) * (xMu - x0)

lemma fdNewtonResidual_def (yMu y0 xMu x0 : ℝ) (f yEst : ℝ → ℝ) (xi : ℝ) :
    fdNewtonResidual yMu y0 xMu x0 f yEst xi = yMu - y0 - f (yEst xi) * (xMu - x0) := rfl

@[simp, grind =] lemma fdNewtonResidual_apply (yMu y0 xMu x0 : ℝ) (f yEst : ℝ → ℝ) (xi : ℝ) :
    fdNewtonResidual yMu y0 xMu x0 f yEst xi = yMu - y0 - f (yEst xi) * (xMu - x0) := rfl

/-- Forward finite-difference derivative `(F(ξ + δξ) - F(ξ)) / δξ` used in the Newton step. -/
noncomputable def fdDeriv (F : ℝ → ℝ) (dxi xi : ℝ) : ℝ := (F (xi + dxi) - F xi) / dxi

lemma fdDeriv_def (F : ℝ → ℝ) (dxi xi : ℝ) :
    fdDeriv F dxi xi = (F (xi + dxi) - F xi) / dxi := rfl

@[simp, grind =] lemma fdDeriv_apply (F : ℝ → ℝ) (dxi xi : ℝ) :
    fdDeriv F dxi xi = (F (xi + dxi) - F xi) / dxi := rfl

/-- One finite-difference Newton step `ξ - F(ξ) / fdDeriv F δξ ξ`. -/
noncomputable def fdNewtonStep (F : ℝ → ℝ) (dxi xi : ℝ) : ℝ := xi - F xi / fdDeriv F dxi xi

lemma fdNewtonStep_def (F : ℝ → ℝ) (dxi xi : ℝ) :
    fdNewtonStep F dxi xi = xi - F xi / fdDeriv F dxi xi := rfl

@[simp, grind =] lemma fdNewtonStep_apply (F : ℝ → ℝ) (dxi xi : ℝ) :
    fdNewtonStep F dxi xi = xi - F xi / fdDeriv F dxi xi := rfl

/-- Finite-difference Newton iteration sequence generated from initial guess `ξ₀`. -/
noncomputable def fdNewtonIter (F : ℝ → ℝ) (dxi xi0 : ℝ) : ℕ → ℝ
  | 0 => xi0
  | n + 1 => fdNewtonStep F dxi (fdNewtonIter F dxi xi0 n)

@[simp, grind =] lemma fdNewtonIter_zero (F : ℝ → ℝ) (dxi xi0 : ℝ) :
    fdNewtonIter F dxi xi0 0 = xi0 := rfl

@[simp, grind =] lemma fdNewtonIter_succ (F : ℝ → ℝ) (dxi xi0 : ℝ) (n : ℕ) :
    fdNewtonIter F dxi xi0 (n + 1) = fdNewtonStep F dxi (fdNewtonIter F dxi xi0 n) := rfl

/-- On any nondegenerate affine function `F(x) = a x + b` (`a ≠ 0`), one finite-difference Newton
step with `δξ ≠ 0` lands on the exact root `-b / a`. -/
theorem fdNewtonStep_exact_affine {F : ℝ → ℝ} {a b dxi : ℝ}
    (hF : ∀ x, F x = a * x + b) (ha : a ≠ 0) (hdxi : dxi ≠ 0) (xi : ℝ) :
    fdNewtonStep F dxi xi = -b / a := by
  have hderiv : fdDeriv F dxi xi = a := by
    rw [fdDeriv_apply, hF (xi + dxi), hF xi]
    field_simp [hdxi]
    ring
  rw [fdNewtonStep_apply, hderiv, hF xi]
  field_simp [ha]
  ring

/-- Every iterate `n + 1` of `fdNewtonIter` on an affine function `F(x) = a x + b` (`a ≠ 0`)
equals the exact root `-b / a`. -/
theorem fdNewtonIter_succ_eq_of_affine {F : ℝ → ℝ} {a b dxi : ℝ}
    (hF : ∀ x, F x = a * x + b) (ha : a ≠ 0) (hdxi : dxi ≠ 0) (xi0 : ℝ) (n : ℕ) :
    fdNewtonIter F dxi xi0 (n + 1) = -b / a :=
  fdNewtonStep_exact_affine hF ha hdxi (fdNewtonIter F dxi xi0 n)

/-- Vanishing of the finite-difference Newton residual `fdNewtonResidual` characterizes the
first-order Taylor–Lagrange equation `y_μ = taylorLagrangeApprox f x₀ y₀ (yEst ξ) x_μ`. -/
theorem fdNewtonResidual_eq_zero_iff_lagrange (yMu y0 xMu x0 : ℝ) (f yEst : ℝ → ℝ) (xi : ℝ) :
    fdNewtonResidual yMu y0 xMu x0 f yEst xi = 0 ↔
      yMu = taylorLagrangeApprox f x0 y0 (yEst xi) xMu := by
  rw [fdNewtonResidual_apply, taylorLagrangeApprox_apply]
  constructor <;> intro h <;> linarith

/-- Existence of an exact root `ξ ∈ (x₀, x_μ)` of the finite-difference Newton residual
`fdNewtonResidual (y x_μ) (y x₀) x_μ x₀ f y ξ = 0` for any autonomous solution `y` of `y' = f ∘ y`
on `[x₀, x_μ]` with `x₀ < x_μ`. -/
theorem exists_fdNewtonResidual_eq_zero_of_autonomous {f y : ℝ → ℝ} {x0 xMu : ℝ}
    (hx : x0 < xMu) (hsol : IsAutonomousSolutionOn f y (Set.Icc x0 xMu)) :
    ∃ ξ ∈ Set.Ioo x0 xMu, fdNewtonResidual (y xMu) (y x0) xMu x0 f y ξ = 0 := by
  obtain ⟨ξ, hξ, hy⟩ := exists_lagrange_remainder_of_isAutonomousSolutionOn hx hsol
  exact ⟨ξ, hξ, (fdNewtonResidual_eq_zero_iff_lagrange (y xMu) (y x0) xMu x0 f y ξ).mpr hy⟩

/-- Convergence of the forward finite-difference derivative `fdDeriv F δξ ξ` to `F'` as
`δξ → 0` (`δξ ≠ 0`) whenever `HasDerivAt F F' ξ`. -/
theorem tendsto_fdDeriv {F : ℝ → ℝ} {F' xi : ℝ} (hF : HasDerivAt F F' xi) :
    Tendsto (fun dxi ↦ fdDeriv F dxi xi) (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (𝓝 F') := by
  simpa [fdDeriv_apply, div_eq_inv_mul, smul_eq_mul] using hF.tendsto_slope_zero

/-- Per-node tolerance bound `ε_g * scale / |f_y(μ_j) * Δx|` on the auxiliary trajectory error. -/
noncomputable def appendixNodeTolerance (epsG scale fyMu dx : ℝ) : ℝ :=
  epsG * scale / |fyMu * dx|

lemma appendixNodeTolerance_def (epsG scale fyMu dx : ℝ) :
    appendixNodeTolerance epsG scale fyMu dx = epsG * scale / |fyMu * dx| := rfl

@[simp, grind =] lemma appendixNodeTolerance_apply (epsG scale fyMu dx : ℝ) :
    appendixNodeTolerance epsG scale fyMu dx = epsG * scale / |fyMu * dx| := rfl

/-- Suggested local error density tolerance `min ε_ρ^D (δμ_m / (x_N - x₀))` from the nodal
tolerance bound `tol` over `[x₀, x_N]`. -/
noncomputable def appendixEpsRho (epsRhoD tol intervalLen : ℝ) : ℝ :=
  min epsRhoD (tol / intervalLen)

lemma appendixEpsRho_def (epsRhoD tol intervalLen : ℝ) :
    appendixEpsRho epsRhoD tol intervalLen = min epsRhoD (tol / intervalLen) := rfl

@[simp, grind =] lemma appendixEpsRho_apply (epsRhoD tol intervalLen : ℝ) :
    appendixEpsRho epsRhoD tol intervalLen = min epsRhoD (tol / intervalLen) := rfl

/-- Repaired uniform tolerance theorem: taking `δμ_m` as the minimum (`Finset.inf'`) of
`appendixNodeTolerance` across all `n` nodes (`0 < n`) guarantees that
`|f_y(μ_j) * Δx_j * δμ_j / scale_j| ≤ ε_g` holds simultaneously at every node `j : Fin n`. -/
theorem appendixMinTolerance_uniform_bound {n : ℕ} (hn : 0 < n) {epsG : ℝ}
    {scale fyMu dx δμ : Fin n → ℝ} (hScale : ∀ j : Fin n, 0 < scale j)
    (hDen : ∀ j : Fin n, fyMu j * dx j ≠ 0)
    (hTol : ∀ j : Fin n,
      |δμ j| ≤ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ appendixNodeTolerance epsG (scale i) (fyMu i) (dx i))) :
    ∀ j : Fin n, |fyMu j * dx j * δμ j / scale j| ≤ epsG := by
  intro j
  have hle : |δμ j| ≤ appendixNodeTolerance epsG (scale j) (fyMu j) (dx j) :=
    (hTol j).trans (Finset.inf'_le _ (Finset.mem_univ j))
  rw [appendixNodeTolerance_apply] at hle
  have hden_pos : 0 < |fyMu j * dx j| := abs_pos.mpr (hDen j)
  have hscale_pos : 0 < scale j := hScale j
  have hmul : |fyMu j * dx j| * |δμ j| ≤ epsG * scale j := by
    rw [mul_comm]
    exact (le_div_iff₀ hden_pos).mp hle
  rw [abs_div, abs_mul, abs_of_pos hscale_pos]
  exact (div_le_iff₀ hscale_pos).mpr hmul

/-- Interval-scaled uniform tolerance corollary: if `0 < intervalLen`,
`ε_ρ ≤ appendixEpsRho ε_ρ^D minTol intervalLen`, and `|δμ j| ≤ ε_ρ * intervalLen` at all nodes,
then every node satisfies `|f_y(μ_j) * Δx_j * δμ_j / scale_j| ≤ ε_g`. -/
theorem appendixEpsRho_uniform_bound {n : ℕ} (hn : 0 < n) {epsG epsRho epsRhoD intervalLen : ℝ}
    {scale fyMu dx δμ : Fin n → ℝ} (hLen : 0 < intervalLen)
    (hScale : ∀ j : Fin n, 0 < scale j) (hDen : ∀ j : Fin n, fyMu j * dx j ≠ 0)
    (hEps : epsRho ≤ appendixEpsRho epsRhoD
      (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ appendixNodeTolerance epsG (scale i) (fyMu i) (dx i))) intervalLen)
    (hErr : ∀ j : Fin n, |δμ j| ≤ epsRho * intervalLen) :
    ∀ j : Fin n, |fyMu j * dx j * δμ j / scale j| ≤ epsG := by
  refine appendixMinTolerance_uniform_bound hn hScale hDen (fun j ↦ ?_)
  have h1 : epsRho ≤
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ appendixNodeTolerance epsG (scale i) (fyMu i) (dx i)) / intervalLen :=
    hEps.trans (min_le_right _ _)
  exact (hErr j).trans ((le_div_iff₀ hLen).mp h1)

/-- Concrete counterexample on `Fin 2` (derived from `y' = y`, `y(0) = 2`) showing that choosing
`δμ_m` as the maximum (`Finset.sup'`) of `appendixNodeTolerance` allows `|δμ j| ≤ δμ_m` at every
node while node `1` violates `|f_y(μ₁) * Δx₁ * δμ₁ / scale₁| ≤ ε_g`. -/
theorem appendixMaxTolerance_counterexample :
    let epsG : ℝ := 1 / 100
    let scale : Fin 2 → ℝ := fun j ↦
      hingeScale (taylorLagrangeApprox (fun y ↦ y) 0 2 2 (if j = 0 then 1 / 2 else 1))
    let fyMu : Fin 2 → ℝ := fun _ ↦ 1
    let dx : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 1
    let maxTol : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
      (fun j ↦ appendixNodeTolerance epsG (scale j) (fyMu j) (dx j))
    let δμ : Fin 2 → ℝ := fun _ ↦ maxTol
    0 < epsG ∧ (∀ j : Fin 2, 0 < scale j) ∧ (∀ j : Fin 2, fyMu j * dx j ≠ 0) ∧
      (∀ j : Fin 2, |δμ j| ≤ maxTol) ∧
      epsG < |fyMu 1 * dx 1 * δμ 1 / scale 1| := by
  intro epsG scale fyMu dx maxTol δμ
  have hs0 : scale 0 = 3 := by
    simp [scale, taylorLagrangeApprox_apply, hingeScale_apply]; norm_num
  have hs1 : scale 1 = 4 := by
    simp [scale, taylorLagrangeApprox_apply, hingeScale_apply]; norm_num
  have htol0 : appendixNodeTolerance epsG (scale 0) (fyMu 0) (dx 0) = 3 / 50 := by
    simp [appendixNodeTolerance_apply, hs0, fyMu, dx, epsG]; norm_num
  have htol1 : appendixNodeTolerance epsG (scale 1) (fyMu 1) (dx 1) = 1 / 25 := by
    simp [appendixNodeTolerance_apply, hs1, fyMu, dx, epsG]; norm_num
  have hmax : maxTol = 3 / 50 := by
    dsimp only [maxTol]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j
      · simpa using htol0.le
      · simpa using htol1.trans_le (by norm_num)
    · rw [← htol0]
      exact Finset.le_sup' (fun j ↦ appendixNodeTolerance epsG (scale j) (fyMu j) (dx j))
        (Finset.mem_univ (0 : Fin 2))
  refine ⟨by norm_num [epsG], ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [hs0, hs1]
  · intro j; fin_cases j <;> simp [fyMu, dx]
  · intro j
    simp only [δμ, hmax]
    norm_num
  · simp only [δμ, hmax, fyMu, dx, hs1, epsG]
    norm_num

end Appendices

end Papers.arxiv_2303_09613
