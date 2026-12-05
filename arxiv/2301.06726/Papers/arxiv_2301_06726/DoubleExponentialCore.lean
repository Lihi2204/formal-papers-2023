module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Double Exponential Kernel Core (`K = 2` Subcritical and Critical Normal Form)

This module formalizes Sections 1--3 of the `K = 2` double exponential kernel analysis from
Section 3.B of Sakuraba, Kurebayashi, Hisakado, and Mori (`arXiv:2301.06726v2`,
`20230501.v2.2.tex`): the negative binomial Laplace jump-series, its Taylor remainder bound, the
steady-state Lagrange--Charpit equation, the subcritical (`n₁ + n₂ < 1`) eigendecomposition,
characteristic trajectory, invariant, and boundary normalization, and the critical (`n₁ + n₂ = 1`)
transcritical normal form and log-Laplace scaling. All proofs use standard Lean axioms.

## Main declarations

- `HawkesNBD.nbdSeriesSum`, `HawkesNBD.nbdSeriesSum_eq_neg_div_log`,
  `HawkesNBD.hasDerivAt_nbdSeriesSum`, `HawkesNBD.hasDerivAt_nbdSeriesSum_zero`,
  `HawkesNBD.hasDerivAt_deriv_nbdSeriesSum_zero`, `HawkesNBD.abs_nbdSeriesSum_sub_quadratic_le`,
  `HawkesNBD.lagrangeCharpit_steadyState`: NBD Laplace series, Taylor bound, and Lagrange--Charpit.
- `HawkesNBD.doubleExpMatrixH`, `HawkesNBD.doubleExpVecK`, `HawkesNBD.det_doubleExpMatrixH`,
  `HawkesNBD.doubleExpEigSmall`, `HawkesNBD.doubleExpEigLarge`, `HawkesNBD.doubleExpEigMat`,
  `HawkesNBD.det_doubleExpMatrixH_sub_smul_small`, `HawkesNBD.det_doubleExpMatrixH_sub_smul_large`,
  `HawkesNBD.doubleExpEigMat_inv_mul_doubleExpMatrixH_mul_doubleExpEigMat`,
  `HawkesNBD.hasDerivAt_subcriticalLinearTrajectory`,
  `HawkesNBD.hasDerivAt_subcriticalInvariant_of_hasDerivAt`,
  `HawkesNBD.subcriticalInvariant_eq_const_on_trajectory`,
  `HawkesNBD.hasDerivAt_subcriticalLogP_of_hasDerivAt`,
  `HawkesNBD.boundaryNormalization_subcritical`, `HawkesNBD.diagonal_subcritical_eval`:
  subcritical (`n₁ + n₂ < 1`) diagonalization, integration, invariant, and boundary normalization.
- `HawkesNBD.doubleExpAlpha`, `HawkesNBD.doubleExpCritEigLarge`, `HawkesNBD.doubleExpCritEigMat`,
  `HawkesNBD.inv_doubleExpCritEigMat`, `HawkesNBD.doubleExpCritEigMat_inv_mul_H_mul`,
  `HawkesNBD.critical_coupling_eq`, `HawkesNBD.hasDerivAt_criticalCoords_of_characteristic`,
  `HawkesNBD.abs_critical_transcritical_remainder_le`, `HawkesNBD.criticalNormalX`,
  `HawkesNBD.criticalNormalY`, `HawkesNBD.hasDerivAt_criticalNormalX`,
  `HawkesNBD.hasDerivAt_criticalNormalY`, `HawkesNBD.tendsto_criticalNormalY_div_criticalNormalX`,
  `HawkesNBD.criticalLogP`, `HawkesNBD.hasDerivAt_criticalLogP`, `HawkesNBD.criticalCoords_diag`,
  `HawkesNBD.tendsto_criticalLogQ_div_log`: critical (`n₁ + n₂ = 1`) normal form and scaling.

## Source correspondence

In `20230501.v2.2.tex` (Section 3.B, lines 517--711):
- `\eqref{a}`, `\eqref{b}`, `\eqref{c}`: `HawkesNBD.nbdSeriesSum`,
  `HawkesNBD.nbdSeriesSum_eq_neg_div_log`, `HawkesNBD.lagrangeCharpit_steadyState`
- `\label{sub-critical}`, `\eqref{Maclaurin}`, `\eqref{eq:linearized}`, `\eqref{general_solution}`:
  `HawkesNBD.abs_nbdSeriesSum_sub_quadratic_le`, `HawkesNBD.doubleExpMatrixH`,
  `HawkesNBD.doubleExpVecK`, `HawkesNBD.det_doubleExpMatrixH`, `HawkesNBD.doubleExpEigSmall`,
  `HawkesNBD.doubleExpEigLarge`, `HawkesNBD.doubleExpEigMat`,
  `HawkesNBD.doubleExpEigSmall_le_doubleExpEigLarge`,
  `HawkesNBD.doubleExpEigSmall_lt_doubleExpEigLarge`,
  `HawkesNBD.hasDerivAt_subcriticalLinearTrajectory`,
  `HawkesNBD.hasDerivAt_subcriticalInvariant_of_hasDerivAt`,
  `HawkesNBD.hasDerivAt_subcriticalLogP_of_hasDerivAt`,
  `HawkesNBD.boundaryNormalization_subcritical`, `HawkesNBD.diagonal_subcritical_eval`
- `\label{critical}`, `\eqref{alpha}`, `\eqref{power-law_exponent:2}`: `HawkesNBD.doubleExpAlpha`,
  `HawkesNBD.doubleExpCritEigLarge`, `HawkesNBD.doubleExpCritEigMat`,
  `HawkesNBD.hasDerivAt_criticalCoords_of_characteristic`,
  `HawkesNBD.abs_critical_transcritical_remainder_le`, `HawkesNBD.criticalNormalX`,
  `HawkesNBD.criticalNormalY`, `HawkesNBD.tendsto_criticalNormalY_div_criticalNormalX`,
  `HawkesNBD.criticalLogP`, `HawkesNBD.hasDerivAt_criticalLogP`,
  `HawkesNBD.tendsto_criticalLogQ_div_log`

## Formalization Notes

- Section 3.B.a (`20230501.v2.2.tex`, line 564) writes $\beta_1 \ge \beta_2$ for the eigenvalues of
  `doubleExpMatrixH`, reversing the ordering required by lines 568 and 635 ($\beta_1 = 0 <
  \beta_2 = (n_1 \tau_1 + n_2 \tau_2) / (\tau_1 \tau_2)$ at criticality) and lines 616--619.
  Formalized with $\beta_1 \le \beta_2$ ($\beta_1 < \beta_2$ for `τ₁, τ₂, n₁, n₂ > 0`); see
  `doubleExp_eigenvalue_ordering_counterexample` in `DoubleExponential.lean` and
  `Papers/arxiv-2301.06726/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_06726.HawkesNBD

open Filter Set
open scoped Matrix Topology

/-! ### 1. NBD Laplace jump-series and Lagrange--Charpit equations -/

section NBDSeriesAndLagrangeCharpit

/-- The negative binomial Laplace jump-series
$\sum_{m=1}^\infty \frac{1}{m \omega} \left(\frac{\omega}{\omega + 1}\right)^m
(\mathrm{e}^{-m u} - 1)$ appearing in the `K = 2` Laplace master equation and Lagrange--Charpit
system. -/
noncomputable def nbdSeriesSum (ω u : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
    (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1)

/-- Definitional unfolding lemma for `HawkesNBD.nbdSeriesSum`. -/
lemma nbdSeriesSum_def (ω u : ℝ) :
    nbdSeriesSum ω u = ∑' m : ℕ, (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
      (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1) := rfl

/-- At `u = 0`, the negative binomial Laplace jump-series vanishes identically. -/
@[simp, grind =] lemma nbdSeriesSum_zero (ω : ℝ) : nbdSeriesSum ω 0 = 0 := by
  simp [nbdSeriesSum_def]

private noncomputable def nbdLogForm (ω u : ℝ) : ℝ :=
  -(1 / ω) * Real.log (1 + ω * (1 - Real.exp (-u)))

private lemma nbdSeriesSum_hasSum_of_gt {ω u : ℝ} (hω : 0 < ω) (hu : -Real.log (1 + 1 / ω) < u) :
    HasSum (fun m : ℕ ↦ (1 / (((m + 1 : ℕ) : ℝ) * ω)) * (ω / (ω + 1)) ^ (m + 1) *
      (Real.exp (-((m + 1 : ℕ) : ℝ) * u) - 1)) (nbdLogForm ω u) := by
  set q : ℝ := ω / (ω + 1)
  have hω1 : 0 < ω + 1 := by linarith
  have hq_pos : 0 < q := div_pos hω hω1
  have hq_lt : q < 1 := (div_lt_one hω1).mpr (by linarith)
  have hexp_lt : Real.exp (-u) < 1 + 1 / ω :=
    (Real.exp_lt_exp.mpr (neg_lt.mp hu)).trans_eq (Real.exp_log (by positivity))
  have hqu_pos : 0 < q * Real.exp (-u) := mul_pos hq_pos (Real.exp_pos (-u))
  have hqu_lt : q * Real.exp (-u) < 1 :=
    (mul_lt_mul_of_pos_left hexp_lt hq_pos).trans_eq (by dsimp only [q]; field_simp)
  have hdiff := ((Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hqu_pos])).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hq_pos]))).mul_left (1 / ω)
  have hratio : (1 - q * Real.exp (-u)) / (1 - q) = 1 + ω * (1 - Real.exp (-u)) := by
    dsimp only [q]; field_simp; ring
  have hsub : -Real.log (1 - q * Real.exp (-u)) - -Real.log (1 - q) =
      -Real.log ((1 - q * Real.exp (-u)) / (1 - q)) := by
    rw [Real.log_div (sub_pos.mpr hqu_lt).ne' (sub_pos.mpr hq_lt).ne']; ring
  rw [hsub, hratio, show 1 / ω * -Real.log (1 + ω * (1 - Real.exp (-u))) = nbdLogForm ω u by
    dsimp only [nbdLogForm]; ring] at hdiff
  refine hdiff.congr_fun fun m ↦ ?_
  rw [show Real.exp (-((m + 1 : ℕ) : ℝ) * u) = Real.exp (-u) ^ (m + 1) by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, mul_pow]
  push_cast; field_simp

private lemma nbdSeriesSum_eq_logForm_of_gt {ω u : ℝ} (hω : 0 < ω)
    (hu : -Real.log (1 + 1 / ω) < u) : nbdSeriesSum ω u = nbdLogForm ω u :=
  (nbdSeriesSum_hasSum_of_gt hω hu).tsum_eq

/-- Closed-form logarithmic evaluation of the negative binomial Laplace jump-series:
for `ω > 0` and `u ≥ 0`, `nbdSeriesSum ω u = -(1 / ω) * Real.log (1 + ω * (1 - Real.exp (-u)))`. -/
theorem nbdSeriesSum_eq_neg_div_log {ω u : ℝ} (hω : 0 < ω) (hu : 0 ≤ u) :
    nbdSeriesSum ω u = -(1 / ω) * Real.log (1 + ω * (1 - Real.exp (-u))) :=
  nbdSeriesSum_eq_logForm_of_gt hω
    (by linarith [Real.log_pos (by linarith [div_pos one_pos hω] : 1 < 1 + 1 / ω)])

private lemma nbdDenom_pos_of_gt {ω u : ℝ} (hω : 0 < ω) (hu : -Real.log (1 + 1 / ω) < u) :
    0 < 1 + ω * (1 - Real.exp (-u)) := by
  have hexp_lt : Real.exp (-u) < 1 + 1 / ω :=
    (Real.exp_lt_exp.mpr (neg_lt.mp hu)).trans_eq (Real.exp_log (by positivity))
  have h1 : ω * Real.exp (-u) < ω + 1 :=
    (mul_lt_mul_of_pos_left hexp_lt hω).trans_eq (by field_simp)
  linarith

private lemma hasDerivAt_nbdDenom (ω u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + ω * (1 - Real.exp (-t))) (ω * Real.exp (-u)) u := by
  refine ((hasDerivAt_const u (1 : ℝ)).add
    (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_neg u).exp).const_mul ω)).congr_deriv ?_
  ring

private lemma hasDerivAt_nbdLogForm {ω u : ℝ} (hω : 0 < ω) (hD : 0 < 1 + ω * (1 - Real.exp (-u))) :
    HasDerivAt (nbdLogForm ω) (-Real.exp (-u) / (1 + ω * (1 - Real.exp (-u)))) u := by
  refine (((hasDerivAt_nbdDenom ω u).log hD.ne').const_mul (-(1 / ω))).congr_deriv ?_; field_simp

/-- At any `u > -Real.log (1 + 1 / ω)`, `nbdSeriesSum ω` has derivative
`-Real.exp (-u) / (1 + ω * (1 - Real.exp (-u)))`. -/
theorem hasDerivAt_nbdSeriesSum {ω u : ℝ} (hω : 0 < ω) (hu : -Real.log (1 + 1 / ω) < u) :
    HasDerivAt (nbdSeriesSum ω) (-Real.exp (-u) / (1 + ω * (1 - Real.exp (-u)))) u := by
  refine (hasDerivAt_nbdLogForm hω (nbdDenom_pos_of_gt hω hu)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht; exact nbdSeriesSum_eq_logForm_of_gt hω ht

/-- First derivative at `u = 0`: `HasDerivAt (nbdSeriesSum ω) (-1) 0` for `ω > 0`. -/
theorem hasDerivAt_nbdSeriesSum_zero {ω : ℝ} (hω : 0 < ω) : HasDerivAt (nbdSeriesSum ω) (-1) 0 := by
  have hlog_pos : 0 < Real.log (1 + 1 / ω) := Real.log_pos (by linarith [div_pos one_pos hω])
  simpa using hasDerivAt_nbdSeriesSum hω (u := 0) (by linarith)

private lemma hasDerivAt_nbdLogForm_deriv1 {ω u : ℝ} (hD : 1 + ω * (1 - Real.exp (-u)) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-t) / (1 + ω * (1 - Real.exp (-t))))
      ((ω + 1) * Real.exp (-u) / (1 + ω * (1 - Real.exp (-u))) ^ 2) u := by
  have h_num : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-u)) u :=
    ((hasDerivAt_neg u).exp.neg).congr_deriv (by ring)
  refine (h_num.div (hasDerivAt_nbdDenom ω u) hD).congr_deriv ?_; field_simp; ring

/-- Second derivative at `u = 0`: `HasDerivAt (deriv (nbdSeriesSum ω)) (ω + 1) 0` for `ω > 0`. -/
theorem hasDerivAt_deriv_nbdSeriesSum_zero {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (deriv (nbdSeriesSum ω)) (ω + 1) 0 := by
  have hlog_pos : 0 < Real.log (1 + 1 / ω) := Real.log_pos (by linarith [div_pos one_pos hω])
  have hd_ev : deriv (nbdSeriesSum ω) =ᶠ[𝓝 0]
      fun t : ℝ ↦ -Real.exp (-t) / (1 + ω * (1 - Real.exp (-t))) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -Real.log (1 + 1 / ω) < 0)] with t ht
    exact (hasDerivAt_nbdSeriesSum hω ht).deriv
  simpa using (hasDerivAt_nbdLogForm_deriv1 (u := 0) (by simp)).congr_of_eventuallyEq hd_ev

private lemma hasDerivAt_nbdLogForm_deriv2 {ω u : ℝ} (hD : 1 + ω * (1 - Real.exp (-u)) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (ω + 1) * Real.exp (-t) / (1 + ω * (1 - Real.exp (-t))) ^ 2)
      (-(ω + 1) * Real.exp (-u) * (1 + ω + ω * Real.exp (-u)) /
        (1 + ω * (1 - Real.exp (-u))) ^ 3) u := by
  have h_num : HasDerivAt (fun t : ℝ ↦ (ω + 1) * Real.exp (-t)) (-(ω + 1) * Real.exp (-u)) u :=
    ((hasDerivAt_neg u).exp.const_mul (ω + 1)).congr_deriv (by ring)
  have h_den2 : HasDerivAt (fun t : ℝ ↦ (1 + ω * (1 - Real.exp (-t))) ^ 2)
      (2 * (1 + ω * (1 - Real.exp (-u))) * (ω * Real.exp (-u))) u :=
    ((hasDerivAt_nbdDenom ω u).pow 2).congr_deriv (by ring)
  refine (h_num.div h_den2 (pow_ne_zero 2 hD)).congr_deriv ?_; field_simp; ring

private lemma nonneg_on_Icc_of_deriv {g g' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ Icc 0 r, 0 ≤ g' t) :
    ∀ t ∈ Icc 0 r, 0 ≤ g t := by
  have hmono : MonotoneOn g (Icc 0 r) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hg' t (interior_subset ht))
  intro t ht; simpa [hg0] using hmono ⟨le_rfl, hr⟩ ht ht.1

private lemma abs_le_of_hasDerivAt_bound_Icc {f f' g G : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt f (f' t) t)
    (hgd : ∀ t ∈ Icc 0 r, HasDerivAt g (G t) t)
    (hbound : ∀ t ∈ Icc 0 r, |f' t| ≤ G t) : ∀ t ∈ Icc 0 r, |f t| ≤ g t := by
  have hup := nonneg_on_Icc_of_deriv hr (g := fun t ↦ g t - f t) (g' := fun t ↦ G t - f' t)
    (by simp [hg0, hf0]) (fun t ht ↦ (hgd t ht).sub (hd t ht))
    (fun t ht ↦ by linarith [(abs_le.mp (hbound t ht)).2])
  have hlo := nonneg_on_Icc_of_deriv hr (g := fun t ↦ g t + f t) (g' := fun t ↦ G t + f' t)
    (by simp [hg0, hf0]) (fun t ht ↦ (hgd t ht).add (hd t ht))
    (fun t ht ↦ by linarith [(abs_le.mp (hbound t ht)).1])
  intro t ht; exact abs_le.mpr ⟨by linarith [hlo t ht], by linarith [hup t ht]⟩

private lemma abs_le_of_three_derivs_Icc {f f₁ f₂ f₃ : ℝ → ℝ} {r M : ℝ}
    (hr : 0 ≤ r) (hf0 : f 0 = 0) (hf₁0 : f₁ 0 = 0) (hf₂0 : f₂ 0 = 0)
    (hd : ∀ t ∈ Icc 0 r, HasDerivAt f (f₁ t) t) (hd₁ : ∀ t ∈ Icc 0 r, HasDerivAt f₁ (f₂ t) t)
    (hd₂ : ∀ t ∈ Icc 0 r, HasDerivAt f₂ (f₃ t) t) (hM : ∀ t ∈ Icc 0 r, |f₃ t| ≤ M) :
    ∀ t ∈ Icc 0 r, |f t| ≤ (M / 6) * t ^ 3 := by
  have hf₂_le := abs_le_of_hasDerivAt_bound_Icc hr hf₂0 (g := fun t ↦ M * t)
    (G := fun _ ↦ M) (by simp) hd₂
    (fun t _ ↦ ((hasDerivAt_id t).const_mul M).congr_deriv (by ring)) hM
  have hf₁_le := abs_le_of_hasDerivAt_bound_Icc hr hf₁0 (g := fun t ↦ (M / 2) * t ^ 2)
    (G := fun t ↦ M * t) (by simp) hd₁
    (fun t _ ↦ ((hasDerivAt_pow 2 t).const_mul (M / 2)).congr_deriv (by ring)) hf₂_le
  exact abs_le_of_hasDerivAt_bound_Icc hr hf0 (g := fun t ↦ (M / 6) * t ^ 3)
    (G := fun t ↦ (M / 2) * t ^ 2) (by simp) hd
    (fun t _ ↦ ((hasDerivAt_pow 3 t).const_mul (M / 6)).congr_deriv (by ring)) hf₁_le

/-- Explicit quantitative Taylor remainder bound for `nbdSeriesSum ω` around `u = 0`:
for `ω > 0`, letting `r = min 1 (Real.log (1 + 1 / (2 * ω)) / 2)` (which is strictly positive)
and `C = 4 * (ω + 1) * (1 + 4 * ω)`, every `u` with `|u| ≤ r` satisfies
`|nbdSeriesSum ω u - (-u + (ω + 1) / 2 * u ^ 2)| ≤ C * |u| ^ 3`. -/
theorem abs_nbdSeriesSum_sub_quadratic_le {ω u : ℝ} (hω : 0 < ω)
    (hu : |u| ≤ min 1 (Real.log (1 + 1 / (2 * ω)) / 2)) :
    |nbdSeriesSum ω u - (-u + ((ω + 1) / 2) * u ^ 2)| ≤
      4 * (ω + 1) * (1 + 4 * ω) * |u| ^ 3 := by
  set r : ℝ := min 1 (Real.log (1 + 1 / (2 * ω)) / 2)
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg u) hu
  have hlog2_pos : 0 < Real.log (1 + 1 / (2 * ω)) :=
    Real.log_pos (by linarith [div_pos one_pos (by positivity : 0 < 2 * ω)])
  have h_gt : ∀ t : ℝ, |t| ≤ r → -Real.log (1 + 1 / ω) < t := fun t ht ↦ by
    have ht1 : -t ≤ r := (neg_le_abs t).trans ht
    have ht2 : r ≤ Real.log (1 + 1 / (2 * ω)) / 2 := min_le_right _ _
    have hdiv : 1 / (2 * ω) < 1 / ω := div_lt_div_of_pos_left one_pos hω (by linarith)
    have hlog_lt : Real.log (1 + 1 / (2 * ω)) < Real.log (1 + 1 / ω) :=
      Real.log_lt_log (by positivity) (by linarith)
    linarith
  have h_denom_ge : ∀ t : ℝ, |t| ≤ r → 1 / 2 ≤ 1 + ω * (1 - Real.exp (-t)) := fun t ht ↦ by
    have ht1 : -t ≤ Real.log (1 + 1 / (2 * ω)) / 2 :=
      ((neg_le_abs t).trans ht).trans (min_le_right _ _)
    have hexp_le : Real.exp (-t) ≤ 1 + 1 / (2 * ω) :=
      (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by positivity))
    have hmul : ω * Real.exp (-t) ≤ ω + 1 / 2 :=
      (mul_le_mul_of_nonneg_left hexp_le hω.le).trans_eq (by field_simp)
    linarith
  have h_exp_le : ∀ t : ℝ, |t| ≤ r → Real.exp (-t) ≤ 3 := fun t ht ↦
    (Real.exp_le_exp.mpr (((neg_le_abs t).trans ht).trans (min_le_left _ _))).trans
      (by linarith [Real.exp_one_lt_d9])
  let f : ℝ → ℝ := fun t ↦ nbdLogForm ω t - (-t + ((ω + 1) / 2) * t ^ 2)
  let f₁ : ℝ → ℝ := fun t ↦ -Real.exp (-t) / (1 + ω * (1 - Real.exp (-t))) + 1 - (ω + 1) * t
  let f₂ : ℝ → ℝ := fun t ↦ (ω + 1) * Real.exp (-t) / (1 + ω * (1 - Real.exp (-t))) ^ 2 - (ω + 1)
  let f₃ : ℝ → ℝ := fun t ↦ -(ω + 1) * Real.exp (-t) * (1 + ω + ω * Real.exp (-t)) /
    (1 + ω * (1 - Real.exp (-t))) ^ 3
  have hd_all : ∀ t : ℝ, |t| ≤ r → HasDerivAt f (f₁ t) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ -x + ((ω + 1) / 2) * x ^ 2) (-1 + (ω + 1) * t) t :=
      ((hasDerivAt_neg t).add ((hasDerivAt_pow 2 t).const_mul ((ω + 1) / 2))).congr_deriv
        (by ring)
    exact ((hasDerivAt_nbdLogForm hω (by linarith [h_denom_ge t ht])).sub hsub).congr_deriv
      (by dsimp [f₁]; ring)
  have hd₁_all : ∀ t : ℝ, |t| ≤ r → HasDerivAt f₁ (f₂ t) t := fun t ht ↦
    (((hasDerivAt_nbdLogForm_deriv1 (by linarith [h_denom_ge t ht])).add_const (1 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (ω + 1))).congr_deriv (by dsimp [f₂]; ring)
  have hd₂_all : ∀ t : ℝ, |t| ≤ r → HasDerivAt f₂ (f₃ t) t := fun t ht ↦
    (hasDerivAt_nbdLogForm_deriv2 (by linarith [h_denom_ge t ht])).sub_const (ω + 1)
  have hM_all : ∀ t : ℝ, |t| ≤ r → |f₃ t| ≤ 24 * (ω + 1) * (1 + 4 * ω) := fun t ht ↦ by
    have hD := h_denom_ge t ht; have hE := h_exp_le t ht
    have hD_pos : 0 < 1 + ω * (1 - Real.exp (-t)) := by linarith
    have hE_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hnum_le : (ω + 1) * Real.exp (-t) * (1 + ω + ω * Real.exp (-t)) ≤
        (ω + 1) * 3 * (1 + 4 * ω) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity))
        (by linarith [mul_le_mul_of_nonneg_left hE hω.le]) (by positivity) (by positivity)
    have hden_ge : (1 / 8 : ℝ) ≤ (1 + ω * (1 - Real.exp (-t))) ^ 3 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hD 3]
    dsimp only [f₃]
    rw [show -(ω + 1) * Real.exp (-t) * (1 + ω + ω * Real.exp (-t)) /
        (1 + ω * (1 - Real.exp (-t))) ^ 3 =
      -((ω + 1) * Real.exp (-t) * (1 + ω + ω * Real.exp (-t)) /
        (1 + ω * (1 - Real.exp (-t))) ^ 3) by ring, abs_neg,
      abs_of_nonneg (div_nonneg (by positivity) (pow_nonneg hD_pos.le 3))]
    exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans_eq (by ring)
  have h_pos : ∀ t ∈ Icc 0 r, |t| ≤ r := fun t ht ↦ by rw [abs_of_nonneg ht.1]; exact ht.2
  have h_neg : ∀ t ∈ Icc 0 r, |-t| ≤ r := fun t ht ↦ by rw [abs_neg]; exact h_pos t ht
  rw [nbdSeriesSum_eq_logForm_of_gt hω (h_gt u hu)]
  rcases le_or_gt 0 u with hu0 | hu0
  · have hres := abs_le_of_three_derivs_Icc hr_nonneg (by simp [f, nbdLogForm]) (by simp [f₁])
      (by simp [f₂]) (fun t ht ↦ hd_all t (h_pos t ht)) (fun t ht ↦ hd₁_all t (h_pos t ht))
      (fun t ht ↦ hd₂_all t (h_pos t ht)) (fun t ht ↦ hM_all t (h_pos t ht))
      u ⟨hu0, by rwa [abs_of_nonneg hu0] at hu⟩
    rw [abs_of_nonneg hu0]; linarith
  · have hres := abs_le_of_three_derivs_Icc (f := fun t ↦ f (-t))
      (f₁ := fun t ↦ -f₁ (-t)) (f₂ := fun t ↦ f₂ (-t)) (f₃ := fun t ↦ -f₃ (-t))
      hr_nonneg (by simp [f, nbdLogForm]) (by simp [f₁]) (by simp [f₂])
      (fun t ht ↦ ((hd_all (-t) (h_neg t ht)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (fun t ht ↦ (((hd₁_all (-t) (h_neg t ht)).comp t (hasDerivAt_neg t)).neg).congr_deriv
        (by ring))
      (fun t ht ↦ ((hd₂_all (-t) (h_neg t ht)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (fun t ht ↦ by rw [abs_neg]; exact hM_all (-t) (h_neg t ht))
      (-u) ⟨by linarith, by rwa [abs_of_neg hu0] at hu⟩
    rw [neg_neg] at hres; rw [abs_of_neg hu0]; linarith

/-- Steady-state Lagrange--Charpit equation for the `K = 2` double exponential kernel:
if `P_tilde : (Fin 2 → ℝ) → ℝ` is `C¹` and strictly positive on an open domain `U` and solves
the steady-state Laplace master PDE on `U`, then along any characteristic curve solving the
characteristic ODEs at `l` with `s l ∈ U`, `l ↦ Real.log (P_tilde (s l))` has derivative
`-ν₀ * nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1)`. -/
theorem lagrangeCharpit_steadyState {U : Set (Fin 2 → ℝ)} {P_tilde : (Fin 2 → ℝ) → ℝ}
    {s : ℝ → Fin 2 → ℝ} {ω ν₀ n₁ n₂ τ₁ τ₂ l : ℝ}
    (hU : IsOpen U) (hP_diff : ContDiffOn ℝ 1 P_tilde U) (hP_pos : ∀ x ∈ U, 0 < P_tilde x)
    (hPDE : ∀ x ∈ U, -(∑ k : Fin 2, (x k / ![τ₁, τ₂] k) * fderiv ℝ P_tilde x (Pi.single k 1)) +
        nbdSeriesSum ω (n₁ / τ₁ * x 0 + n₂ / τ₂ * x 1) *
          (ν₀ * P_tilde x - ∑ k : Fin 2, fderiv ℝ P_tilde x (Pi.single k 1)) = 0)
    (hs_mem : s l ∈ U)
    (hs_a : HasDerivAt (fun t ↦ s t 0)
      (-nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1) - s l 0 / τ₁) l)
    (hs_b : HasDerivAt (fun t ↦ s t 1)
      (-nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1) - s l 1 / τ₂) l) :
    HasDerivAt (fun t ↦ Real.log (P_tilde (s t)))
      (-ν₀ * nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1)) l := by
  set S : ℝ := nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1)
  have hP_ne := (hP_pos (s l) hs_mem).ne'
  have hP_fderiv : HasFDerivAt P_tilde (fderiv ℝ P_tilde (s l)) (s l) :=
    ((hP_diff.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hs_mem)).hasFDerivAt
  have hs_vec : HasDerivAt s ![-S - s l 0 / τ₁, -S - s l 1 / τ₂] l := by
    rw [hasDerivAt_pi]; intro k; revert k; exact Fin.forall_fin_two.mpr ⟨hs_a, hs_b⟩
  have hv_sum : (![-S - s l 0 / τ₁, -S - s l 1 / τ₂] : Fin 2 → ℝ) =
      (-S - s l 0 / τ₁) • Pi.single 0 (1 : ℝ) + (-S - s l 1 / τ₂) • Pi.single 1 (1 : ℝ) := by
    ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp
  have hpde_l := hPDE (s l) hs_mem
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hpde_l
  have hDP_val : fderiv ℝ P_tilde (s l) ![-S - s l 0 / τ₁, -S - s l 1 / τ₂] =
      -(ν₀ * S * P_tilde (s l)) := by
    rw [hv_sum, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [S] at *; linarith [hpde_l]
  refine ((hP_fderiv.comp_hasDerivAt l hs_vec).log hP_ne).congr_deriv ?_
  dsimp only [Function.comp_def]; rw [hDP_val]; field_simp [hP_ne]

end NBDSeriesAndLagrangeCharpit

/-! ### 2. Sub-critical case (`n = n₁ + n₂ < 1`) -/

section Subcritical

/-- The `2 × 2` linearized relaxation matrix
$H = \begin{pmatrix} (1 - n_1)/\tau_1 & -n_2/\tau_2 \\ -n_1/\tau_1 & (1 - n_2)/\tau_2 \end{pmatrix}$
for the `K = 2` double exponential kernel. -/
noncomputable def doubleExpMatrixH (n₁ n₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 - n₁) / τ₁, -n₂ / τ₂], ![-n₁ / τ₁, (1 - n₂) / τ₂]]

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpMatrixH`. -/
lemma doubleExpMatrixH_def (n₁ n₂ τ₁ τ₂ : ℝ) : doubleExpMatrixH n₁ n₂ τ₁ τ₂ =
    Matrix.of ![![(1 - n₁) / τ₁, -n₂ / τ₂], ![-n₁ / τ₁, (1 - n₂) / τ₂]] := rfl

@[simp, grind =] lemma doubleExpMatrixH_zero_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpMatrixH n₁ n₂ τ₁ τ₂ 0 0 = (1 - n₁) / τ₁ := rfl
@[simp, grind =] lemma doubleExpMatrixH_zero_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpMatrixH n₁ n₂ τ₁ τ₂ 0 1 = -n₂ / τ₂ := rfl
@[simp, grind =] lemma doubleExpMatrixH_one_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpMatrixH n₁ n₂ τ₁ τ₂ 1 0 = -n₁ / τ₁ := rfl
@[simp, grind =] lemma doubleExpMatrixH_one_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpMatrixH n₁ n₂ τ₁ τ₂ 1 1 = (1 - n₂) / τ₂ := rfl

/-- Coupling row vector $K = (n_1/\tau_1, n_2/\tau_2)$ for the `K = 2` double exponential
kernel. -/
noncomputable def doubleExpVecK (n₁ n₂ τ₁ τ₂ : ℝ) : Fin 2 → ℝ := ![n₁ / τ₁, n₂ / τ₂]

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpVecK`. -/
lemma doubleExpVecK_def (n₁ n₂ τ₁ τ₂ : ℝ) : doubleExpVecK n₁ n₂ τ₁ τ₂ = ![n₁ / τ₁, n₂ / τ₂] := rfl
@[simp, grind =] lemma doubleExpVecK_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpVecK n₁ n₂ τ₁ τ₂ 0 = n₁ / τ₁ := rfl
@[simp, grind =] lemma doubleExpVecK_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpVecK n₁ n₂ τ₁ τ₂ 1 = n₂ / τ₂ := rfl

/-- Exact determinant of `doubleExpMatrixH`: $\det H = \frac{1 - (n_1 + n_2)}{\tau_1 \tau_2}$. -/
theorem det_doubleExpMatrixH (n₁ n₂ τ₁ τ₂ : ℝ) :
    (doubleExpMatrixH n₁ n₂ τ₁ τ₂).det = (1 - (n₁ + n₂)) / (τ₁ * τ₂) := by
  rw [Matrix.det_fin_two, doubleExpMatrixH_zero_zero, doubleExpMatrixH_one_one,
    doubleExpMatrixH_zero_one, doubleExpMatrixH_one_zero, div_mul_div_comm, div_mul_div_comm,
    mul_comm τ₂ τ₁, div_sub_div_same]
  congr 1; ring

/-- Discriminant of the characteristic polynomial of `doubleExpMatrixH`. -/
noncomputable def doubleExpDiscr (n₁ n₂ τ₁ τ₂ : ℝ) : ℝ :=
  ((1 - n₁) / τ₁ - (1 - n₂) / τ₂) ^ 2 + 4 * (n₁ * n₂) / (τ₁ * τ₂)

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpDiscr`. -/
lemma doubleExpDiscr_def (n₁ n₂ τ₁ τ₂ : ℝ) : doubleExpDiscr n₁ n₂ τ₁ τ₂ =
    ((1 - n₁) / τ₁ - (1 - n₂) / τ₂) ^ 2 + 4 * (n₁ * n₂) / (τ₁ * τ₂) := rfl

/-- Smaller eigenvalue $\beta_1$ of `doubleExpMatrixH`. -/
noncomputable def doubleExpEigSmall (n₁ n₂ τ₁ τ₂ : ℝ) : ℝ :=
  (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) - Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2

/-- Larger eigenvalue $\beta_2$ of `doubleExpMatrixH`. -/
noncomputable def doubleExpEigLarge (n₁ n₂ τ₁ τ₂ : ℝ) : ℝ :=
  (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) + Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpEigSmall`. -/
lemma doubleExpEigSmall_def (n₁ n₂ τ₁ τ₂ : ℝ) : doubleExpEigSmall n₁ n₂ τ₁ τ₂ =
    (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) - Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2 := rfl

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpEigLarge`. -/
lemma doubleExpEigLarge_def (n₁ n₂ τ₁ τ₂ : ℝ) : doubleExpEigLarge n₁ n₂ τ₁ τ₂ =
    (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) + Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2 := rfl

private lemma doubleExpDiscr_eq_trace_sq_sub {n₁ n₂ τ₁ τ₂ : ℝ} :
    doubleExpDiscr n₁ n₂ τ₁ τ₂ =
      ((1 - n₁) / τ₁ + (1 - n₂) / τ₂) ^ 2 - 4 * ((1 - (n₁ + n₂)) / (τ₁ * τ₂)) := by
  dsimp only [doubleExpDiscr]; rw [sub_sq, add_sq]
  have hcross : (1 - n₁) / τ₁ * ((1 - n₂) / τ₂) = (1 - n₁ - n₂ + n₁ * n₂) / (τ₁ * τ₂) := by
    rw [div_mul_div_comm]; congr 1; ring
  have h4 : 4 * ((1 - n₁) / τ₁ * ((1 - n₂) / τ₂)) =
      4 * ((1 - (n₁ + n₂)) / (τ₁ * τ₂)) + 4 * (n₁ * n₂) / (τ₁ * τ₂) := by rw [hcross]; ring
  linarith

/-- Ordering $\beta_1 \le \beta_2$ for the eigenvalues of `doubleExpMatrixH` (using the consistent
ordering rather than the reversed inequality printed at `20230501.v2.2.tex`, line 564; see
`Papers/arxiv-2301.06726/README.md`). -/
theorem doubleExpEigSmall_le_doubleExpEigLarge (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpEigSmall n₁ n₂ τ₁ τ₂ ≤ doubleExpEigLarge n₁ n₂ τ₁ τ₂ := by
  dsimp only [doubleExpEigSmall, doubleExpEigLarge]
  linarith [Real.sqrt_nonneg (doubleExpDiscr n₁ n₂ τ₁ τ₂)]

/-- Strict inequality $\beta_1 < \beta_2$ when `τ₁, τ₂ > 0` and `n₁, n₂ > 0` (contradicting the
reversed `≥` inequality printed at `20230501.v2.2.tex`, line 564). -/
theorem doubleExpEigSmall_lt_doubleExpEigLarge {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    doubleExpEigSmall n₁ n₂ τ₁ τ₂ < doubleExpEigLarge n₁ n₂ τ₁ τ₂ := by
  have hpos : 0 < doubleExpDiscr n₁ n₂ τ₁ τ₂ := by dsimp only [doubleExpDiscr]; positivity
  dsimp only [doubleExpEigSmall, doubleExpEigLarge]; linarith [Real.sqrt_pos.mpr hpos]

/-- Strict positivity $0 < \beta_1$ in the subcritical regime `n₁ + n₂ < 1` (`τ₁, τ₂ > 0`,
`n₁, n₂ ≥ 0`). -/
theorem doubleExpEigSmall_pos {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ < 1) :
    0 < doubleExpEigSmall n₁ n₂ τ₁ τ₂ := by
  set T : ℝ := (1 - n₁) / τ₁ + (1 - n₂) / τ₂
  have hT_pos : 0 < T := add_pos (div_pos (sub_pos.mpr (by linarith)) hτ₁)
    (div_pos (sub_pos.mpr (by linarith)) hτ₂)
  have hdet_pos : 0 < (1 - (n₁ + n₂)) / (τ₁ * τ₂) := div_pos (sub_pos.mpr hn) (mul_pos hτ₁ hτ₂)
  have hΔ_lt : doubleExpDiscr n₁ n₂ τ₁ τ₂ < T ^ 2 := by
    rw [doubleExpDiscr_eq_trace_sq_sub]; linarith
  dsimp only [doubleExpEigSmall]; linarith [(Real.sqrt_lt' hT_pos).mpr hΔ_lt]

private lemma doubleExpEig_char_eq {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let β := (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) + s * Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2
    β ^ 2 - ((1 - n₁) / τ₁ + (1 - n₂) / τ₂) * β + (1 - (n₁ + n₂)) / (τ₁ * τ₂) = 0 := by
  intro β; set T : ℝ := (1 - n₁) / τ₁ + (1 - n₂) / τ₂
  have hdiscr : 0 ≤ doubleExpDiscr n₁ n₂ τ₁ τ₂ := by dsimp only [doubleExpDiscr]; positivity
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  dsimp only [β]
  rw [show ((T + s * Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2) ^ 2 -
      T * ((T + s * Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2) + (1 - (n₁ + n₂)) / (τ₁ * τ₂) =
      (s ^ 2 * Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂) ^ 2 -
        (T ^ 2 - 4 * ((1 - (n₁ + n₂)) / (τ₁ * τ₂)))) / 4 by ring,
    hs2, one_mul, Real.sq_sqrt hdiscr, doubleExpDiscr_eq_trace_sq_sub]; ring

private lemma det_doubleExpMatrixH_sub_smul_eq (n₁ n₂ τ₁ τ₂ β : ℝ) :
    (doubleExpMatrixH n₁ n₂ τ₁ τ₂ - β • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      β ^ 2 - ((1 - n₁) / τ₁ + (1 - n₂) / τ₂) * β + (1 - (n₁ + n₂)) / (τ₁ * τ₂) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    doubleExpMatrixH_zero_zero, doubleExpMatrixH_one_one, doubleExpMatrixH_zero_one,
    doubleExpMatrixH_one_zero, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
  field_simp; ring

/-- `doubleExpEigSmall` is a root of the characteristic polynomial $\det(H - \beta I) = 0$. -/
theorem det_doubleExpMatrixH_sub_smul_small {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) :
    (doubleExpMatrixH n₁ n₂ τ₁ τ₂ -
      doubleExpEigSmall n₁ n₂ τ₁ τ₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [det_doubleExpMatrixH_sub_smul_eq]
  simpa [doubleExpEigSmall_def, sub_eq_add_neg] using
    doubleExpEig_char_eq hτ₁ hτ₂ hn₁ hn₂ (-1) (Or.inr rfl)

/-- `doubleExpEigLarge` is a root of the characteristic polynomial $\det(H - \beta I) = 0$. -/
theorem det_doubleExpMatrixH_sub_smul_large {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) :
    (doubleExpMatrixH n₁ n₂ τ₁ τ₂ -
      doubleExpEigLarge n₁ n₂ τ₁ τ₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [det_doubleExpMatrixH_sub_smul_eq]
  simpa [doubleExpEigLarge_def] using doubleExpEig_char_eq hτ₁ hτ₂ hn₁ hn₂ 1 (Or.inl rfl)

/-- Explicit eigenvector matrix $P = (e_1, e_2)$ diagonalizing `doubleExpMatrixH` when
`n₁, n₂ > 0` and `τ₁, τ₂ > 0`. -/
noncomputable def doubleExpEigMat (n₁ n₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![n₂ / τ₂, -n₂ / τ₂],
    ![(1 - n₁) / τ₁ - doubleExpEigSmall n₁ n₂ τ₁ τ₂,
      doubleExpEigLarge n₁ n₂ τ₁ τ₂ - (1 - n₁) / τ₁]]

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpEigMat`. -/
lemma doubleExpEigMat_def (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpEigMat n₁ n₂ τ₁ τ₂ = Matrix.of ![![n₂ / τ₂, -n₂ / τ₂],
      ![(1 - n₁) / τ₁ - doubleExpEigSmall n₁ n₂ τ₁ τ₂,
        doubleExpEigLarge n₁ n₂ τ₁ τ₂ - (1 - n₁) / τ₁]] := rfl

@[simp, grind =] lemma doubleExpEigMat_zero_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpEigMat n₁ n₂ τ₁ τ₂ 0 0 = n₂ / τ₂ := rfl
@[simp, grind =] lemma doubleExpEigMat_zero_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpEigMat n₁ n₂ τ₁ τ₂ 0 1 = -n₂ / τ₂ := rfl
@[simp, grind =] lemma doubleExpEigMat_one_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpEigMat n₁ n₂ τ₁ τ₂ 1 0 = (1 - n₁) / τ₁ - doubleExpEigSmall n₁ n₂ τ₁ τ₂ := rfl
@[simp, grind =] lemma doubleExpEigMat_one_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpEigMat n₁ n₂ τ₁ τ₂ 1 1 = doubleExpEigLarge n₁ n₂ τ₁ τ₂ - (1 - n₁) / τ₁ := rfl

/-- Determinant of the eigenvector matrix `doubleExpEigMat`:
$\det P = \frac{n_2}{\tau_2}(\beta_2 - \beta_1)$. -/
theorem det_doubleExpEigMat (n₁ n₂ τ₁ τ₂ : ℝ) :
    (doubleExpEigMat n₁ n₂ τ₁ τ₂).det =
      (n₂ / τ₂) * (doubleExpEigLarge n₁ n₂ τ₁ τ₂ - doubleExpEigSmall n₁ n₂ τ₁ τ₂) := by
  rw [Matrix.det_fin_two, doubleExpEigMat_zero_zero, doubleExpEigMat_one_one,
    doubleExpEigMat_zero_one, doubleExpEigMat_one_zero]; ring

/-- Invertibility ($\det P > 0$) of `doubleExpEigMat` when `τ₁, τ₂ > 0` and `n₁, n₂ > 0`. -/
theorem det_doubleExpEigMat_pos {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) : 0 < (doubleExpEigMat n₁ n₂ τ₁ τ₂).det := by
  rw [det_doubleExpEigMat]
  exact mul_pos (div_pos hn₂ hτ₂)
    (sub_pos.mpr (doubleExpEigSmall_lt_doubleExpEigLarge hτ₁ hτ₂ hn₁ hn₂))

private lemma mul_diagonal_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (d₀ d₁ : ℝ) :
    A * Matrix.diagonal ![d₀, d₁] =
      Matrix.of ![![A 0 0 * d₀, A 0 1 * d₁], ![A 1 0 * d₀, A 1 1 * d₁]] := by
  ext i j; revert i j
  refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma doubleExpMatrixH_mul_doubleExpEigMat {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) :
    doubleExpMatrixH n₁ n₂ τ₁ τ₂ * doubleExpEigMat n₁ n₂ τ₁ τ₂ = doubleExpEigMat n₁ n₂ τ₁ τ₂ *
      Matrix.diagonal ![doubleExpEigSmall n₁ n₂ τ₁ τ₂, doubleExpEigLarge n₁ n₂ τ₁ τ₂] := by
  have h1 := doubleExpEig_char_eq hτ₁ hτ₂ hn₁ hn₂ (-1) (Or.inr rfl)
  have h2 := doubleExpEig_char_eq hτ₁ hτ₂ hn₁ hn₂ 1 (Or.inl rfl)
  dsimp only at h1 h2
  rw [show (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) + -1 * Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2 =
    doubleExpEigSmall n₁ n₂ τ₁ τ₂ by rw [doubleExpEigSmall_def]; ring] at h1
  rw [show (((1 - n₁) / τ₁ + (1 - n₂) / τ₂) + 1 * Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂)) / 2 =
    doubleExpEigLarge n₁ n₂ τ₁ τ₂ by rw [doubleExpEigLarge_def]; ring] at h2
  have hcross : (-n₁ / τ₁) * (n₂ / τ₂) = -(n₁ * n₂) / (τ₁ * τ₂) := by rw [div_mul_div_comm]; ring
  have had : ((1 - n₁) / τ₁) * ((1 - n₂) / τ₂) =
      (1 - (n₁ + n₂)) / (τ₁ * τ₂) + (n₁ * n₂) / (τ₁ * τ₂) := by rw [div_mul_div_comm]; ring
  rw [mul_diagonal_fin_two]; ext i j; revert i j
  refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, doubleExpMatrixH_zero_zero, doubleExpMatrixH_zero_one,
      doubleExpMatrixH_one_zero, doubleExpMatrixH_one_one, doubleExpEigMat_zero_zero,
      doubleExpEigMat_zero_one, doubleExpEigMat_one_zero, doubleExpEigMat_one_one]
  · ring
  · ring
  · linear_combination h1 + had + hcross
  · linear_combination -h2 - had - hcross

/-- Exact similarity diagonalization $P^{-1} H P = \mathrm{diag}(\beta_1, \beta_2)$ for
`τ₁, τ₂ > 0` and `n₁, n₂ > 0`. -/
theorem doubleExpEigMat_inv_mul_doubleExpMatrixH_mul_doubleExpEigMat {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ * doubleExpMatrixH n₁ n₂ τ₁ τ₂ *
        doubleExpEigMat n₁ n₂ τ₁ τ₂ =
      Matrix.diagonal ![doubleExpEigSmall n₁ n₂ τ₁ τ₂, doubleExpEigLarge n₁ n₂ τ₁ τ₂] := by
  have hdet : IsUnit (doubleExpEigMat n₁ n₂ τ₁ τ₂).det :=
    (det_doubleExpEigMat_pos hτ₁ hτ₂ hn₁ hn₂).ne'.isUnit
  rw [Matrix.mul_assoc, doubleExpMatrixH_mul_doubleExpEigMat hτ₁ hτ₂ hn₁.le hn₂.le,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma hasDerivAt_mulVec_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) {s : ℝ → Fin 2 → ℝ}
    {s' : Fin 2 → ℝ} {l : ℝ} (hs : HasDerivAt s s' l) :
    HasDerivAt (fun t ↦ A *ᵥ s t) (A *ᵥ s') l := by
  rw [hasDerivAt_pi]; intro i
  rw [show (fun t ↦ (A *ᵥ s t) i) = fun t ↦ A i 0 * s t 0 + A i 1 * s t 1 by
    ext t; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
  refine (((hasDerivAt_pi.mp hs 0).const_mul (A i 0)).add
    ((hasDerivAt_pi.mp hs 1).const_mul (A i 1))).congr_deriv ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit linearized subcritical characteristic trajectory
$s(l) = P (\mathrm{e}^{-\beta_1 (l - l_0)}, \mathrm{e}^{-\beta_2 (l - l_0)} / C_1)^\top$. -/
noncomputable def subcriticalLinearTrajectory (n₁ n₂ τ₁ τ₂ l₀ C₁ l : ℝ) : Fin 2 → ℝ :=
  doubleExpEigMat n₁ n₂ τ₁ τ₂ *ᵥ
    ![Real.exp (-doubleExpEigSmall n₁ n₂ τ₁ τ₂ * (l - l₀)),
      Real.exp (-doubleExpEigLarge n₁ n₂ τ₁ τ₂ * (l - l₀)) / C₁]

/-- Definitional unfolding lemma for `HawkesNBD.subcriticalLinearTrajectory`. -/
lemma subcriticalLinearTrajectory_def (n₁ n₂ τ₁ τ₂ l₀ C₁ l : ℝ) :
    subcriticalLinearTrajectory n₁ n₂ τ₁ τ₂ l₀ C₁ l = doubleExpEigMat n₁ n₂ τ₁ τ₂ *ᵥ
      ![Real.exp (-doubleExpEigSmall n₁ n₂ τ₁ τ₂ * (l - l₀)),
        Real.exp (-doubleExpEigLarge n₁ n₂ τ₁ τ₂ * (l - l₀)) / C₁] := rfl

/-- `subcriticalLinearTrajectory` solves $s'(l) = -H s(l)$ for `τ₁, τ₂ > 0`, `n₁, n₂ > 0`. -/
theorem hasDerivAt_subcriticalLinearTrajectory {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (l₀ C₁ l : ℝ) :
    HasDerivAt (subcriticalLinearTrajectory n₁ n₂ τ₁ τ₂ l₀ C₁)
      (-(doubleExpMatrixH n₁ n₂ τ₁ τ₂ *ᵥ subcriticalLinearTrajectory n₁ n₂ τ₁ τ₂ l₀ C₁ l)) l := by
  set P := doubleExpEigMat n₁ n₂ τ₁ τ₂; set H := doubleExpMatrixH n₁ n₂ τ₁ τ₂
  set β₁ := doubleExpEigSmall n₁ n₂ τ₁ τ₂; set β₂ := doubleExpEigLarge n₁ n₂ τ₁ τ₂
  set v : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-β₁ * (t - l₀)), Real.exp (-β₂ * (t - l₀)) / C₁]
  have hv : HasDerivAt v ![-β₁ * v l 0, -β₂ * v l 1] l := by
    rw [hasDerivAt_pi]; intro i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hlin : HasDerivAt (fun t : ℝ ↦ -β₁ * (t - l₀)) (-β₁) l := by
        simpa using ((hasDerivAt_id l).sub_const l₀).const_mul (-β₁)
      exact (hlin.exp).congr_deriv (by dsimp [v]; ring)
    · have hlin : HasDerivAt (fun t : ℝ ↦ -β₂ * (t - l₀)) (-β₂) l := by
        simpa using ((hasDerivAt_id l).sub_const l₀).const_mul (-β₂)
      exact ((hlin.exp).div_const C₁).congr_deriv (by dsimp [v]; ring)
  have hderiv_eq : P *ᵥ ![-β₁ * v l 0, -β₂ * v l 1] = -(H *ᵥ (P *ᵥ v l)) := by
    have hdiag : ![-β₁ * v l 0, -β₂ * v l 1] = -(Matrix.diagonal ![β₁, β₂] *ᵥ v l) := by
      ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [Matrix.mulVec_diagonal]
    rw [hdiag, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← doubleExpMatrixH_mul_doubleExpEigMat hτ₁ hτ₂ hn₁.le hn₂.le, ← Matrix.mulVec_mulVec]
  exact (hasDerivAt_mulVec_fin_two P hv).congr_deriv hderiv_eq

/-- Conservation of $C_1 = \bar{s}_1^{\beta_2/\beta_1} \bar{s}_2^{-1}$ along positive solutions of
`s'(l) = -H *ᵥ s(l)`. -/
theorem hasDerivAt_subcriticalInvariant_of_hasDerivAt {n₁ n₂ τ₁ τ₂ l : ℝ}
    {s : ℝ → Fin 2 → ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ < 1) (hs : HasDerivAt s (-(doubleExpMatrixH n₁ n₂ τ₁ τ₂ *ᵥ s l)) l)
    (hs0_pos : 0 < ((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s l) 0)
    (hs1_ne : ((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s l) 1 ≠ 0) :
    HasDerivAt (fun t ↦ (((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s t) 0) ^
        (doubleExpEigLarge n₁ n₂ τ₁ τ₂ / doubleExpEigSmall n₁ n₂ τ₁ τ₂) *
      (((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s t) 1)⁻¹) 0 l := by
  set P := doubleExpEigMat n₁ n₂ τ₁ τ₂; set H := doubleExpMatrixH n₁ n₂ τ₁ τ₂
  set β₁ := doubleExpEigSmall n₁ n₂ τ₁ τ₂; set β₂ := doubleExpEigLarge n₁ n₂ τ₁ τ₂
  have hβ₁_pos := doubleExpEigSmall_pos hτ₁ hτ₂ hn₁.le hn₂.le hn
  have hdet_P : IsUnit P.det := (det_doubleExpEigMat_pos hτ₁ hτ₂ hn₁ hn₂).ne'.isUnit
  have hmul : P⁻¹ * H = Matrix.diagonal ![β₁, β₂] * P⁻¹ := by
    rw [← doubleExpEigMat_inv_mul_doubleExpMatrixH_mul_doubleExpEigMat hτ₁ hτ₂ hn₁ hn₂,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet_P, Matrix.mul_one]
  have hsbar : HasDerivAt (fun t ↦ P⁻¹ *ᵥ s t) ![-β₁ * (P⁻¹ *ᵥ s l) 0, -β₂ * (P⁻¹ *ᵥ s l) 1] l := by
    refine (hasDerivAt_mulVec_fin_two P⁻¹ hs).congr_deriv ?_
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec]
    ext k; revert k; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [Pi.neg_apply]; rw [Matrix.mulVec_diagonal]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hpow0 : HasDerivAt (fun t ↦ ((P⁻¹ *ᵥ s t) 0) ^ (β₂ / β₁))
      (-β₂ * ((P⁻¹ *ᵥ s l) 0) ^ (β₂ / β₁)) l := by
    refine ((hasDerivAt_pi.mp hsbar 0).rpow_const (p := β₂ / β₁) (Or.inl hs0_pos.ne')).congr_deriv
      ?_
    have hadd : ((P⁻¹ *ᵥ s l) 0) ^ (β₂ / β₁ - 1) * (P⁻¹ *ᵥ s l) 0 =
        ((P⁻¹ *ᵥ s l) 0) ^ (β₂ / β₁) := by
      nth_rw 2 [← Real.rpow_one ((P⁻¹ *ᵥ s l) 0)]; rw [← Real.rpow_add hs0_pos, sub_add_cancel]
    simp only [Matrix.cons_val_zero]
    calc -β₁ * (P⁻¹ *ᵥ s l) 0 * (β₂ / β₁) * ((P⁻¹ *ᵥ s l) 0) ^ (β₂ / β₁ - 1) =
          -((β₂ / β₁) * β₁) * (((P⁻¹ *ᵥ s l) 0) ^ (β₂ / β₁ - 1) * (P⁻¹ *ᵥ s l) 0) := by ring
      _ = -β₂ * ((P⁻¹ *ᵥ s l) 0) ^ (β₂ / β₁) := by rw [hadd, div_mul_cancel₀ _ hβ₁_pos.ne']
  have hinv1 : HasDerivAt (fun t ↦ ((P⁻¹ *ᵥ s t) 1)⁻¹) (β₂ * ((P⁻¹ *ᵥ s l) 1)⁻¹) l := by
    refine ((hasDerivAt_pi.mp hsbar 1).inv hs1_ne).congr_deriv ?_
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
  exact (hpow0.mul hinv1).congr_deriv (by ring)

/-- Along `subcriticalLinearTrajectory` with `C₁ ≠ 0`, the invariant equals `C₁` identically. -/
theorem subcriticalInvariant_eq_const_on_trajectory {n₁ n₂ τ₁ τ₂ l₀ C₁ l : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ < 1) (hC₁ : C₁ ≠ 0) :
    (((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ subcriticalLinearTrajectory n₁ n₂ τ₁ τ₂ l₀ C₁ l) 0) ^
      (doubleExpEigLarge n₁ n₂ τ₁ τ₂ / doubleExpEigSmall n₁ n₂ τ₁ τ₂) *
      (((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ
        subcriticalLinearTrajectory n₁ n₂ τ₁ τ₂ l₀ C₁ l) 1)⁻¹ = C₁ := by
  have hβ₁_pos := doubleExpEigSmall_pos hτ₁ hτ₂ hn₁.le hn₂.le hn
  have hdet_P : IsUnit (doubleExpEigMat n₁ n₂ τ₁ τ₂).det :=
    (det_doubleExpEigMat_pos hτ₁ hτ₂ hn₁ hn₂).ne'.isUnit
  rw [subcriticalLinearTrajectory_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_P,
    Matrix.one_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.exp_mul]
  rw [show -doubleExpEigSmall n₁ n₂ τ₁ τ₂ * (l - l₀) *
      (doubleExpEigLarge n₁ n₂ τ₁ τ₂ / doubleExpEigSmall n₁ n₂ τ₁ τ₂) =
      -doubleExpEigLarge n₁ n₂ τ₁ τ₂ * (l - l₀) by field_simp [hβ₁_pos.ne']]
  field_simp [(Real.exp_pos (-doubleExpEigLarge n₁ n₂ τ₁ τ₂ * (l - l₀))).ne']

/-- Exact linear integration of $\log \tilde{P}_{ss}$ along any solution of $s'(l) = -H s(l)$:
$l \mapsto -\nu_0 (K \cdot (H^{-1} s(l))) + C_2$ has derivative $\nu_0 (K \cdot s(l))$. -/
theorem hasDerivAt_subcriticalLogP_of_hasDerivAt {n₁ n₂ τ₁ τ₂ ν₀ C₂ l : ℝ}
    {s : ℝ → Fin 2 → ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn : n₁ + n₂ < 1)
    (hs : HasDerivAt s (-(doubleExpMatrixH n₁ n₂ τ₁ τ₂ *ᵥ s l)) l) :
    HasDerivAt (fun t ↦ -ν₀ * (doubleExpVecK n₁ n₂ τ₁ τ₂ ⬝ᵥ
        ((doubleExpMatrixH n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s t)) + C₂)
      (ν₀ * (doubleExpVecK n₁ n₂ τ₁ τ₂ ⬝ᵥ s l)) l := by
  set H := doubleExpMatrixH n₁ n₂ τ₁ τ₂; set K := doubleExpVecK n₁ n₂ τ₁ τ₂
  have hdet_H : IsUnit H.det := by
    rw [det_doubleExpMatrixH]; exact (div_pos (sub_pos.mpr hn) (mul_pos hτ₁ hτ₂)).ne'.isUnit
  have hinv_s : HasDerivAt (fun t ↦ H⁻¹ *ᵥ s t) (-s l) l := by
    refine (hasDerivAt_mulVec_fin_two H⁻¹ hs).congr_deriv ?_
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_H, Matrix.one_mulVec]
  have hdot : HasDerivAt (fun t ↦ K ⬝ᵥ (H⁻¹ *ᵥ s t)) (K ⬝ᵥ (-s l)) l := by
    rw [show (fun t ↦ K ⬝ᵥ (H⁻¹ *ᵥ s t)) = fun t ↦ K 0 * (H⁻¹ *ᵥ s t) 0 + K 1 * (H⁻¹ *ᵥ s t) 1 by
      ext t; simp [dotProduct, Fin.sum_univ_two]]
    refine (((hasDerivAt_pi.mp hinv_s 0).const_mul (K 0)).add
      ((hasDerivAt_pi.mp hinv_s 1).const_mul (K 1))).congr_deriv ?_
    simp only [dotProduct, Fin.sum_univ_two, Pi.neg_apply]
  refine ((hdot.const_mul (-ν₀)).add_const C₂).congr_deriv ?_; rw [dotProduct_neg]; ring

/-- Boundary normalization theorem: if
`F(s) = -ν₀ * (K ⬝ᵥ (H⁻¹ *ᵥ s)) + ℋ((sbar 0)^(β₂/β₁) * (sbar 1)⁻¹)` converges to `0` as
`sbar 0 → 0⁺` along every curve `sbar 1 = x⁻¹ * (sbar 0)^(β₂/β₁)` (`x > 0`), then `ℋ x = 0` for
all `x > 0`. -/
theorem boundaryNormalization_subcritical {n₁ n₂ τ₁ τ₂ ν₀ : ℝ} {ℋ : ℝ → ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ < 1)
    (hlim : ∀ x : ℝ, 0 < x →
      Tendsto (fun u : ℝ ↦
        -ν₀ * (doubleExpVecK n₁ n₂ τ₁ τ₂ ⬝ᵥ ((doubleExpMatrixH n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ
          (doubleExpEigMat n₁ n₂ τ₁ τ₂ *ᵥ ![u, x⁻¹ * u ^ (doubleExpEigLarge n₁ n₂ τ₁ τ₂ /
              doubleExpEigSmall n₁ n₂ τ₁ τ₂)]))) +
        ℋ ((((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ (doubleExpEigMat n₁ n₂ τ₁ τ₂ *ᵥ
            ![u, x⁻¹ * u ^ (doubleExpEigLarge n₁ n₂ τ₁ τ₂ /
              doubleExpEigSmall n₁ n₂ τ₁ τ₂)])) 0) ^
          (doubleExpEigLarge n₁ n₂ τ₁ τ₂ / doubleExpEigSmall n₁ n₂ τ₁ τ₂) *
          ((((doubleExpEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ (doubleExpEigMat n₁ n₂ τ₁ τ₂ *ᵥ
              ![u, x⁻¹ * u ^ (doubleExpEigLarge n₁ n₂ τ₁ τ₂ /
                doubleExpEigSmall n₁ n₂ τ₁ τ₂)])) 1)⁻¹))) (𝓝[>] 0) (𝓝 0)) :
    ∀ x : ℝ, 0 < x → ℋ x = 0 := by
  set P := doubleExpEigMat n₁ n₂ τ₁ τ₂; set H := doubleExpMatrixH n₁ n₂ τ₁ τ₂
  set K := doubleExpVecK n₁ n₂ τ₁ τ₂
  set β₁ := doubleExpEigSmall n₁ n₂ τ₁ τ₂; set β₂ := doubleExpEigLarge n₁ n₂ τ₁ τ₂
  have hβ₁_pos := doubleExpEigSmall_pos hτ₁ hτ₂ hn₁.le hn₂.le hn
  have hβ₂_pos := lt_of_lt_of_le hβ₁_pos (doubleExpEigSmall_le_doubleExpEigLarge n₁ n₂ τ₁ τ₂)
  have hratio_pos : 0 < β₂ / β₁ := div_pos hβ₂_pos hβ₁_pos
  have hdet_P : IsUnit P.det := (det_doubleExpEigMat_pos hτ₁ hτ₂ hn₁ hn₂).ne'.isUnit
  intro x hx
  have h_const_ℋ : ∀ u : ℝ, 0 < u →
      ℋ ((((P⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)])) 0) ^ (β₂ / β₁)) *
        (((P⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)])) 1)⁻¹)) = ℋ x := fun u hu ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_P, Matrix.one_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; field_simp [hx.ne', (Real.rpow_pos_of_pos hu _).ne']
  have h_lin_zero : Tendsto (fun u : ℝ ↦
      -ν₀ * (K ⬝ᵥ (H⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)])))) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (β₂ / β₁)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (β₂ / β₁) (Or.inr hratio_pos.le)).tendsto
      rw [Real.zero_rpow hratio_pos.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
    have hvec : Tendsto (fun u : ℝ ↦ ![u, x⁻¹ * u ^ (β₂ / β₁)]) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i; revert i
      refine Fin.forall_fin_two.mpr ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      change Tendsto (fun u : ℝ ↦ x⁻¹ * u ^ (β₂ / β₁)) (𝓝[>] 0) (𝓝 0)
      simpa using tendsto_const_nhds.mul hpow
    have hlin_cont : Continuous (fun v : Fin 2 → ℝ ↦ -ν₀ * (K ⬝ᵥ (H⁻¹ *ᵥ (P *ᵥ v)))) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; fun_prop
    have hlin_tend : Tendsto (fun u : ℝ ↦ -ν₀ * (K ⬝ᵥ (H⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)]))))
        (𝓝[>] 0) (𝓝 (-ν₀ * (K ⬝ᵥ (H⁻¹ *ᵥ (P *ᵥ 0))))) :=
      hlin_cont.continuousAt.tendsto.comp hvec
    simpa [Matrix.mulVec_zero, dotProduct_zero] using hlin_tend
  have h_tot : Tendsto (fun u : ℝ ↦
      -ν₀ * (K ⬝ᵥ (H⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)]))) +
      ℋ ((((P⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)])) 0) ^ (β₂ / β₁)) *
        (((P⁻¹ *ᵥ (P *ᵥ ![u, x⁻¹ * u ^ (β₂ / β₁)])) 1)⁻¹))) (𝓝[>] 0) (𝓝 (ℋ x)) := by
    have hadd := h_lin_zero.add (tendsto_const_nhds (x := ℋ x))
    rw [zero_add] at hadd
    exact hadd.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu; rw [h_const_ℋ u hu])
  exact tendsto_nhds_unique h_tot (hlim x hx)

/-- Diagonal evaluation in the subcritical regime `n₁ + n₂ < 1`:
$-\nu_0 s - \nu_0 (K \cdot (H^{-1} (s, s)^\top)) = -\frac{\nu_0}{1 - (n_1 + n_2)} s$. -/
theorem diagonal_subcritical_eval {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn : n₁ + n₂ < 1) (ν₀ s : ℝ) :
    -ν₀ * s - ν₀ * (doubleExpVecK n₁ n₂ τ₁ τ₂ ⬝ᵥ
        ((doubleExpMatrixH n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ ![s, s])) =
      -(ν₀ / (1 - (n₁ + n₂))) * s := by
  set H := doubleExpMatrixH n₁ n₂ τ₁ τ₂; set K := doubleExpVecK n₁ n₂ τ₁ τ₂
  have h1n : 1 - (n₁ + n₂) ≠ 0 := (sub_pos.mpr hn).ne'
  have hdet_H : IsUnit H.det := by
    rw [det_doubleExpMatrixH]; exact (div_pos (sub_pos.mpr hn) (mul_pos hτ₁ hτ₂)).ne'.isUnit
  have hH_mul : H *ᵥ ![s / (1 - (n₁ + n₂)) * τ₁, s / (1 - (n₁ + n₂)) * τ₂] = ![s, s] := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · simp only [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, doubleExpMatrixH_zero_zero, doubleExpMatrixH_zero_one,
          doubleExpMatrixH_one_zero, doubleExpMatrixH_one_one]
        field_simp [hτ₁.ne', hτ₂.ne', h1n]; ring
  have hHinv : H⁻¹ *ᵥ ![s, s] = ![s / (1 - (n₁ + n₂)) * τ₁, s / (1 - (n₁ + n₂)) * τ₂] := by
    rw [← hH_mul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_H, Matrix.one_mulVec]
  rw [hHinv]
  simp only [K, dotProduct, Fin.sum_univ_two, doubleExpVecK_zero, doubleExpVecK_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hτ₁.ne', hτ₂.ne', h1n]; ring

end Subcritical

/-! ### 3. Critical case (`n = n₁ + n₂ = 1`) normal form and log-Laplace scaling -/

section Critical

/-- Effective relaxation scale $\alpha = \tau_1 n_1 + \tau_2 n_2$ in the critical case
`n₁ + n₂ = 1`. -/
def doubleExpAlpha (n₁ n₂ τ₁ τ₂ : ℝ) : ℝ := τ₁ * n₁ + τ₂ * n₂

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpAlpha`. -/
lemma doubleExpAlpha_def (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpAlpha n₁ n₂ τ₁ τ₂ = τ₁ * n₁ + τ₂ * n₂ := rfl

/-- Strict positivity $\alpha > 0$ when `τ₁, τ₂ > 0`, `n₁, n₂ ≥ 0`, and `n₁ + n₂ = 1`. -/
theorem doubleExpAlpha_pos {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) : 0 < doubleExpAlpha n₁ n₂ τ₁ τ₂ := by
  have hle1 := mul_le_mul_of_nonneg_right (min_le_left τ₁ τ₂) hn₁
  have hle2 := mul_le_mul_of_nonneg_right (min_le_right τ₁ τ₂) hn₂
  have hmin : 0 < min τ₁ τ₂ := lt_min hτ₁ hτ₂
  dsimp only [doubleExpAlpha]; nlinarith

/-- Nonzero eigenvalue $\beta_2 = (n_1 \tau_1 + n_2 \tau_2) / (\tau_1 \tau_2)$ at criticality. -/
noncomputable def doubleExpCritEigLarge (n₁ n₂ τ₁ τ₂ : ℝ) : ℝ := (n₁ * τ₁ + n₂ * τ₂) / (τ₁ * τ₂)

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpCritEigLarge`. -/
lemma doubleExpCritEigLarge_def (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ = (n₁ * τ₁ + n₂ * τ₂) / (τ₁ * τ₂) := rfl

/-- Relation $\beta_2 = \alpha / (\tau_1 \tau_2)$ at criticality. -/
lemma doubleExpCritEigLarge_eq_alpha_div (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ = doubleExpAlpha n₁ n₂ τ₁ τ₂ / (τ₁ * τ₂) := by
  dsimp only [doubleExpCritEigLarge, doubleExpAlpha]; ring

/-- Strict positivity $\beta_2 > 0$ at criticality `n₁ + n₂ = 1` (`τ₁, τ₂ > 0`, `n₁, n₂ ≥ 0`). -/
theorem doubleExpCritEigLarge_pos {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) :
    0 < doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ := by
  rw [doubleExpCritEigLarge_eq_alpha_div]
  exact div_pos (doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn) (mul_pos hτ₁ hτ₂)

private lemma sqrt_discr_critical {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) :
    Real.sqrt (doubleExpDiscr n₁ n₂ τ₁ τ₂) = (1 - n₁) / τ₁ + (1 - n₂) / τ₂ ∧
    (1 - n₁) / τ₁ + (1 - n₂) / τ₂ = doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ := by
  have htr : (1 - n₁) / τ₁ + (1 - n₂) / τ₂ = doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ := by
    dsimp only [doubleExpCritEigLarge]
    rw [show 1 - n₁ = n₂ by linarith, show 1 - n₂ = n₁ by linarith]
    field_simp [hτ₁.ne', hτ₂.ne']; ring
  have htr_pos : 0 < (1 - n₁) / τ₁ + (1 - n₂) / τ₂ :=
    htr ▸ doubleExpCritEigLarge_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hdisc : doubleExpDiscr n₁ n₂ τ₁ τ₂ = ((1 - n₁) / τ₁ + (1 - n₂) / τ₂) ^ 2 := by
    rw [doubleExpDiscr_eq_trace_sq_sub, hn]; ring
  exact ⟨by rw [hdisc, Real.sqrt_sq htr_pos.le], htr⟩

/-- At criticality `n₁ + n₂ = 1`, the smaller eigenvalue vanishes: `doubleExpEigSmall = 0`. -/
theorem doubleExpEigSmall_critical {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) : doubleExpEigSmall n₁ n₂ τ₁ τ₂ = 0 := by
  obtain ⟨hsqrt, _⟩ := sqrt_discr_critical hτ₁ hτ₂ hn₁ hn₂ hn
  dsimp only [doubleExpEigSmall]; rw [hsqrt]; ring

/-- At criticality `n₁ + n₂ = 1`, `doubleExpEigLarge` equals `doubleExpCritEigLarge`. -/
theorem doubleExpEigLarge_critical {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) :
    doubleExpEigLarge n₁ n₂ τ₁ τ₂ = doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ := by
  obtain ⟨hsqrt, htr⟩ := sqrt_discr_critical hτ₁ hτ₂ hn₁ hn₂ hn
  dsimp only [doubleExpEigLarge]; rw [hsqrt, ← htr]; ring

/-- Explicit eigenvector matrix $P_{\mathrm{crit}} = \begin{pmatrix} \tau_1 & -n_2 \\ \tau_2 & n_1
\end{pmatrix}$ at criticality `n₁ + n₂ = 1`. -/
def doubleExpCritEigMat (n₁ n₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![τ₁, -n₂], ![τ₂, n₁]]

/-- Definitional unfolding lemma for `HawkesNBD.doubleExpCritEigMat`. -/
lemma doubleExpCritEigMat_def (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigMat n₁ n₂ τ₁ τ₂ = Matrix.of ![![τ₁, -n₂], ![τ₂, n₁]] := rfl

@[simp, grind =] lemma doubleExpCritEigMat_zero_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigMat n₁ n₂ τ₁ τ₂ 0 0 = τ₁ := rfl
@[simp, grind =] lemma doubleExpCritEigMat_zero_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigMat n₁ n₂ τ₁ τ₂ 0 1 = -n₂ := rfl
@[simp, grind =] lemma doubleExpCritEigMat_one_zero (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigMat n₁ n₂ τ₁ τ₂ 1 0 = τ₂ := rfl
@[simp, grind =] lemma doubleExpCritEigMat_one_one (n₁ n₂ τ₁ τ₂ : ℝ) :
    doubleExpCritEigMat n₁ n₂ τ₁ τ₂ 1 1 = n₁ := rfl

/-- Exact determinant $\det P_{\mathrm{crit}} = \alpha = \tau_1 n_1 + \tau_2 n_2$. -/
theorem det_doubleExpCritEigMat (n₁ n₂ τ₁ τ₂ : ℝ) :
    (doubleExpCritEigMat n₁ n₂ τ₁ τ₂).det = doubleExpAlpha n₁ n₂ τ₁ τ₂ := by
  rw [Matrix.det_fin_two, doubleExpCritEigMat_zero_zero, doubleExpCritEigMat_one_one,
    doubleExpCritEigMat_zero_one, doubleExpCritEigMat_one_zero]
  dsimp only [doubleExpAlpha]; ring

/-- Explicit inverse matrix
$P_{\mathrm{crit}}^{-1} = \frac{1}{\alpha}\begin{pmatrix} n_1 & n_2 \\ -\tau_2 & \tau_1
\end{pmatrix}$ when $\alpha \ne 0$. -/
theorem inv_doubleExpCritEigMat {n₁ n₂ τ₁ τ₂ : ℝ} (hα : doubleExpAlpha n₁ n₂ τ₁ τ₂ ≠ 0) :
    (doubleExpCritEigMat n₁ n₂ τ₁ τ₂)⁻¹ =
      (1 / doubleExpAlpha n₁ n₂ τ₁ τ₂) • Matrix.of ![![n₁, n₂], ![-τ₂, τ₁]] := by
  refine Matrix.inv_eq_right_inv ?_
  have hAB : doubleExpCritEigMat n₁ n₂ τ₁ τ₂ * Matrix.of ![![n₁, n₂], ![-τ₂, τ₁]] =
      doubleExpAlpha n₁ n₂ τ₁ τ₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; revert i j
    refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
          doubleExpCritEigMat_zero_zero, doubleExpCritEigMat_zero_one,
          doubleExpCritEigMat_one_zero, doubleExpCritEigMat_one_one, doubleExpAlpha]; ring
  rw [Matrix.mul_smul, hAB, smul_smul, one_div_mul_cancel hα, one_smul]

/-- Exact critical eigendecomposition
$P_{\mathrm{crit}}^{-1} H P_{\mathrm{crit}} = \mathrm{diag}(0, \beta_2)$ at `n₁ + n₂ = 1`. -/
theorem doubleExpCritEigMat_inv_mul_H_mul {n₁ n₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) :
    (doubleExpCritEigMat n₁ n₂ τ₁ τ₂)⁻¹ * doubleExpMatrixH n₁ n₂ τ₁ τ₂ *
        doubleExpCritEigMat n₁ n₂ τ₁ τ₂ =
      Matrix.diagonal ![0, doubleExpCritEigLarge n₁ n₂ τ₁ τ₂] := by
  have hdet : IsUnit (doubleExpCritEigMat n₁ n₂ τ₁ τ₂).det := by
    rw [det_doubleExpCritEigMat]; exact (doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn).ne'.isUnit
  have h1 : 1 - n₁ = n₂ := by linarith
  have h2 : 1 - n₂ = n₁ := by linarith
  have hHP : doubleExpMatrixH n₁ n₂ τ₁ τ₂ * doubleExpCritEigMat n₁ n₂ τ₁ τ₂ =
      doubleExpCritEigMat n₁ n₂ τ₁ τ₂ *
        Matrix.diagonal ![0, doubleExpCritEigLarge n₁ n₂ τ₁ τ₂] := by
    rw [mul_diagonal_fin_two]; ext i j; revert i j
    refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, doubleExpMatrixH_zero_zero, doubleExpMatrixH_zero_one,
          doubleExpMatrixH_one_zero, doubleExpMatrixH_one_one,
          doubleExpCritEigMat_zero_zero, doubleExpCritEigMat_zero_one,
          doubleExpCritEigMat_one_zero, doubleExpCritEigMat_one_one,
          doubleExpCritEigLarge_def, h1, h2]
        field_simp [hτ₁.ne', hτ₂.ne']; ring
  rw [Matrix.mul_assoc, hHP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Slow critical eigen-coordinate $X = (P_{\mathrm{crit}}^{-1} s)_0$. -/
noncomputable def criticalCoordX (n₁ n₂ τ₁ τ₂ : ℝ) (s : Fin 2 → ℝ) : ℝ :=
  ((doubleExpCritEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s) 0

/-- Fast critical eigen-coordinate $Y = (P_{\mathrm{crit}}^{-1} s)_1$. -/
noncomputable def criticalCoordY (n₁ n₂ τ₁ τ₂ : ℝ) (s : Fin 2 → ℝ) : ℝ :=
  ((doubleExpCritEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s) 1

/-- Definitional unfolding lemma for `HawkesNBD.criticalCoordX`. -/
lemma criticalCoordX_def (n₁ n₂ τ₁ τ₂ : ℝ) (s : Fin 2 → ℝ) :
    criticalCoordX n₁ n₂ τ₁ τ₂ s = ((doubleExpCritEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s) 0 := rfl

/-- Definitional unfolding lemma for `HawkesNBD.criticalCoordY`. -/
lemma criticalCoordY_def (n₁ n₂ τ₁ τ₂ : ℝ) (s : Fin 2 → ℝ) :
    criticalCoordY n₁ n₂ τ₁ τ₂ s = ((doubleExpCritEigMat n₁ n₂ τ₁ τ₂)⁻¹ *ᵥ s) 1 := rfl

/-- Explicit formula $X = (n_1 s_1 + n_2 s_2) / \alpha$ when $\alpha \ne 0$. -/
lemma criticalCoordX_eq {n₁ n₂ τ₁ τ₂ : ℝ} (hα : doubleExpAlpha n₁ n₂ τ₁ τ₂ ≠ 0) (s : Fin 2 → ℝ) :
    criticalCoordX n₁ n₂ τ₁ τ₂ s = (n₁ * s 0 + n₂ * s 1) / doubleExpAlpha n₁ n₂ τ₁ τ₂ := by
  rw [criticalCoordX_def, inv_doubleExpCritEigMat hα, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Explicit formula $Y = (-\tau_2 s_1 + \tau_1 s_2) / \alpha$ when $\alpha \ne 0$. -/
lemma criticalCoordY_eq {n₁ n₂ τ₁ τ₂ : ℝ} (hα : doubleExpAlpha n₁ n₂ τ₁ τ₂ ≠ 0) (s : Fin 2 → ℝ) :
    criticalCoordY n₁ n₂ τ₁ τ₂ s = (-τ₂ * s 0 + τ₁ * s 1) / doubleExpAlpha n₁ n₂ τ₁ τ₂ := by
  rw [criticalCoordY_def, inv_doubleExpCritEigMat hα, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Exact critical coupling identity:
$\frac{n_1}{\tau_1} s_1 + \frac{n_2}{\tau_2} s_2 = X - n_1 n_2 \left(\frac{1}{\tau_1} -
\frac{1}{\tau_2}\right) Y$ when `n₁ + n₂ = 1`. -/
theorem critical_coupling_eq {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0)
    (hα : doubleExpAlpha n₁ n₂ τ₁ τ₂ ≠ 0) (hn : n₁ + n₂ = 1) (s : Fin 2 → ℝ) :
    n₁ / τ₁ * s 0 + n₂ / τ₂ * s 1 =
      criticalCoordX n₁ n₂ τ₁ τ₂ s -
        n₁ * n₂ * (1 / τ₁ - 1 / τ₂) * criticalCoordY n₁ n₂ τ₁ τ₂ s := by
  rw [criticalCoordX_eq hα, criticalCoordY_eq hα]
  set α := doubleExpAlpha n₁ n₂ τ₁ τ₂
  field_simp [hτ₁, hτ₂, hα]
  dsimp only [α, doubleExpAlpha]
  rw [show n₂ = 1 - n₁ by linarith]; ring

/-- Exact transformed Lagrange--Charpit ODE at criticality `n₁ + n₂ = 1`:
along any characteristic curve solving the `K = 2` characteristic ODEs,
$\frac{dX}{dl} = -\frac{\mathrm{nbdSeriesSum}(\omega, u) + u}{\alpha}$ (with exact linear
cancellation) and
$\frac{dY}{dl} = -\beta_2 Y + \frac{\tau_2 - \tau_1}{\alpha}(\mathrm{nbdSeriesSum}(\omega, u) + u)$.
-/
theorem hasDerivAt_criticalCoords_of_characteristic {n₁ n₂ τ₁ τ₂ ω l : ℝ}
    {s : ℝ → Fin 2 → ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hn : n₁ + n₂ = 1)
    (hs_a : HasDerivAt (fun t ↦ s t 0)
      (-nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1) - s l 0 / τ₁) l)
    (hs_b : HasDerivAt (fun t ↦ s t 1)
      (-nbdSeriesSum ω (n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1) - s l 1 / τ₂) l) :
    let u := n₁ / τ₁ * s l 0 + n₂ / τ₂ * s l 1
    let α := doubleExpAlpha n₁ n₂ τ₁ τ₂
    HasDerivAt (fun t ↦ criticalCoordX n₁ n₂ τ₁ τ₂ (s t)) (-(nbdSeriesSum ω u + u) / α) l ∧
    HasDerivAt (fun t ↦ criticalCoordY n₁ n₂ τ₁ τ₂ (s t))
      (-doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ * criticalCoordY n₁ n₂ τ₁ τ₂ (s l) +
        ((τ₂ - τ₁) / α) * (nbdSeriesSum ω u + u)) l := by
  intro u α
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  set S : ℝ := nbdSeriesSum ω u; have hn2 : n₂ = 1 - n₁ := by linarith
  have hX_eq : (fun t ↦ criticalCoordX n₁ n₂ τ₁ τ₂ (s t)) =
      fun t ↦ (n₁ * s t 0 + n₂ * s t 1) / α := by ext t; exact criticalCoordX_eq hα_pos.ne' (s t)
  have hY_eq : (fun t ↦ criticalCoordY n₁ n₂ τ₁ τ₂ (s t)) =
      fun t ↦ (-τ₂ * s t 0 + τ₁ * s t 1) / α := by ext t; exact criticalCoordY_eq hα_pos.ne' (s t)
  constructor
  · rw [hX_eq]
    refine (((hs_a.const_mul n₁).add (hs_b.const_mul n₂)).div_const α).congr_deriv ?_
    change (n₁ * (-S - s l 0 / τ₁) + n₂ * (-S - s l 1 / τ₂)) / α = -(S + u) / α
    dsimp only [u]; rw [hn2]; field_simp [hα_pos.ne', hτ₁.ne', hτ₂.ne']; ring
  · rw [hY_eq, criticalCoordY_eq hα_pos.ne']
    refine (((hs_a.const_mul (-τ₂)).add (hs_b.const_mul τ₁)).div_const α).congr_deriv ?_
    change (-τ₂ * (-S - s l 0 / τ₁) + τ₁ * (-S - s l 1 / τ₂)) / α =
      -doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ * ((-τ₂ * s l 0 + τ₁ * s l 1) / α) +
        (τ₂ - τ₁) / α * (S + u)
    dsimp only [doubleExpCritEigLarge, α, u]; rw [hn2]
    field_simp [show τ₁ * n₁ + τ₂ * (1 - n₁) ≠ 0 by rw [← hn2]; exact hα_pos.ne',
      hτ₁.ne', hτ₂.ne']; ring

/-- Quantitative remainder bounds for the transcritical normal form of the full NBD
Lagrange--Charpit ODE at criticality `n₁ + n₂ = 1`. -/
theorem abs_critical_transcritical_remainder_le {n₁ n₂ τ₁ τ₂ ω : ℝ}
    (hω : 0 < ω) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hn : n₁ + n₂ = 1) (s : Fin 2 → ℝ)
    (hu : |n₁ / τ₁ * s 0 + n₂ / τ₂ * s 1| ≤ min 1 (Real.log (1 + 1 / (2 * ω)) / 2)) :
    let u := n₁ / τ₁ * s 0 + n₂ / τ₂ * s 1
    let α := doubleExpAlpha n₁ n₂ τ₁ τ₂
    let X := criticalCoordX n₁ n₂ τ₁ τ₂ s; let Y := criticalCoordY n₁ n₂ τ₁ τ₂ s
    let γ := n₁ * n₂ * (1 / τ₁ - 1 / τ₂); let C := 4 * (ω + 1) * (1 + 4 * ω)
    |-(nbdSeriesSum ω u + u) / α - (-((ω + 1) / (2 * α)) * X ^ 2)| ≤
        ((ω + 1) / (2 * α)) * (2 * |γ| * |X| * |Y| + γ ^ 2 * Y ^ 2) + (C / α) * |u| ^ 3 ∧
      |((τ₂ - τ₁) / α) * (nbdSeriesSum ω u + u)| ≤
        (|τ₂ - τ₁| / α) * (((ω + 1) / 2) * u ^ 2 + C * |u| ^ 3) := by
  intro u α X Y γ C
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  set R : ℝ := nbdSeriesSum ω u - (-u + ((ω + 1) / 2) * u ^ 2)
  have hR_le : |R| ≤ C * |u| ^ 3 := abs_nbdSeriesSum_sub_quadratic_le hω hu
  have hSu : nbdSeriesSum ω u + u = ((ω + 1) / 2) * u ^ 2 + R := by dsimp only [R]; ring
  have hu_XY : u = X - γ * Y := critical_coupling_eq hτ₁.ne' hτ₂.ne' hα_pos.ne' hn s
  constructor
  · have hsplit : -(nbdSeriesSum ω u + u) / α - (-((ω + 1) / (2 * α)) * X ^ 2) =
        -((ω + 1) / (2 * α)) * (u ^ 2 - X ^ 2) - R / α := by
      rw [hSu]; field_simp [hα_pos.ne']; ring
    have hcoeff : 0 ≤ (ω + 1) / (2 * α) := by positivity
    have hterm1 : |(-((ω + 1) / (2 * α))) * (u ^ 2 - X ^ 2)| ≤
        ((ω + 1) / (2 * α)) * (2 * |γ| * |X| * |Y| + γ ^ 2 * Y ^ 2) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hcoeff,
        show u ^ 2 - X ^ 2 = -2 * γ * X * Y + γ ^ 2 * Y ^ 2 by rw [hu_XY]; ring]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) hcoeff
      rw [show -2 * γ * X * Y = -(2 * γ * X * Y) by ring, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (mul_nonneg (sq_nonneg γ) (sq_nonneg Y))]
    have hterm2 : |R / α| ≤ (C / α) * |u| ^ 3 := by
      rw [abs_div, abs_of_pos hα_pos]
      exact (div_le_div_of_nonneg_right hR_le hα_pos.le).trans_eq (by ring)
    rw [hsplit]; exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  · rw [hSu, abs_mul, abs_div, abs_of_pos hα_pos]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) hα_pos.le)
    calc |((ω + 1) / 2) * u ^ 2 + R| ≤ |((ω + 1) / 2) * u ^ 2| + |R| := abs_add_le _ _
      _ = ((ω + 1) / 2) * u ^ 2 + |R| := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg u))]
      _ ≤ ((ω + 1) / 2) * u ^ 2 + C * |u| ^ 3 := by linarith

/-- Explicit transcritical normal-form slow coordinate
$X(l) = \frac{2\alpha}{\omega + 1} \frac{1}{l - l_0}$. -/
noncomputable def criticalNormalX (n₁ n₂ τ₁ τ₂ ω l₀ l : ℝ) : ℝ :=
  (2 * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) / (l - l₀)

/-- Explicit transcritical normal-form fast coordinate
$Y(l) = C_1 \mathrm{e}^{-\beta_2 (l - l_0)}$. -/
noncomputable def criticalNormalY (n₁ n₂ τ₁ τ₂ C₁ l₀ l : ℝ) : ℝ :=
  C₁ * Real.exp (-doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ * (l - l₀))

/-- Definitional unfolding lemma for `HawkesNBD.criticalNormalX`. -/
lemma criticalNormalX_def (n₁ n₂ τ₁ τ₂ ω l₀ l : ℝ) : criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ l =
    (2 * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) / (l - l₀) := rfl

/-- Definitional unfolding lemma for `HawkesNBD.criticalNormalY`. -/
lemma criticalNormalY_def (n₁ n₂ τ₁ τ₂ C₁ l₀ l : ℝ) : criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀ l =
    C₁ * Real.exp (-doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ * (l - l₀)) := rfl

/-- `criticalNormalX` solves $\frac{dX}{dl} = -\frac{\omega + 1}{2 \alpha} X^2$ for `l ≠ l₀`. -/
theorem hasDerivAt_criticalNormalX {n₁ n₂ τ₁ τ₂ ω l₀ l : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) (hω : 0 ≤ ω) (hl : l ≠ l₀) :
    HasDerivAt (criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀)
      (-((ω + 1) / (2 * doubleExpAlpha n₁ n₂ τ₁ τ₂)) *
        (criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ l) ^ 2) l := by
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hω1 : ω + 1 ≠ 0 := by linarith
  have hl0 : l - l₀ ≠ 0 := sub_ne_zero.mpr hl
  have hsub : HasDerivAt (fun t : ℝ ↦ t - l₀) 1 l := (hasDerivAt_id l).sub_const l₀
  have hinv := (hsub.inv hl0).const_mul (2 * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1))
  rw [show criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ =
      fun t ↦ 2 * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1) * (t - l₀)⁻¹ by
    ext t; simp [criticalNormalX_def, div_eq_mul_inv]]
  refine hinv.congr_deriv ?_; field_simp [hα_pos.ne', hω1, hl0]

/-- `criticalNormalY` solves $\frac{dY}{dl} = -\beta_2 Y$. -/
theorem hasDerivAt_criticalNormalY (n₁ n₂ τ₁ τ₂ C₁ l₀ l : ℝ) :
    HasDerivAt (criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀)
      (-doubleExpCritEigLarge n₁ n₂ τ₁ τ₂ * criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀ l) l := by
  set β₂ := doubleExpCritEigLarge n₁ n₂ τ₁ τ₂
  have hlin : HasDerivAt (fun t : ℝ ↦ -β₂ * (t - l₀)) (-β₂) l := by
    simpa using ((hasDerivAt_id l).sub_const l₀).const_mul (-β₂)
  refine ((hlin.exp).const_mul C₁).congr_deriv ?_; dsimp only [criticalNormalY]; ring

/-- Asymptotic dominance of the slow variable $X(l)$ over $Y(l)$: $\lim_{l \to \infty} Y/X = 0$. -/
theorem tendsto_criticalNormalY_div_criticalNormalX {n₁ n₂ τ₁ τ₂ ω C₁ l₀ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) (hω : 0 ≤ ω) :
    Tendsto (fun l : ℝ ↦
      criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀ l / criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ l)
      atTop (𝓝 0) := by
  set α := doubleExpAlpha n₁ n₂ τ₁ τ₂; set β₂ := doubleExpCritEigLarge n₁ n₂ τ₁ τ₂
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hβ₂_pos := doubleExpCritEigLarge_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hω1 : 0 < ω + 1 := by linarith
  have h_scaled : Tendsto (fun l : ℝ ↦ β₂ * (l - l₀)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hβ₂_pos
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -l₀))).congr fun t ↦ by
        simp [sub_eq_add_neg])
  have h_mul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h_scaled).const_mul
    (C₁ * (ω + 1) / (2 * α * β₂))
  rw [mul_zero] at h_mul; refine h_mul.congr fun l ↦ ?_
  dsimp only [Function.comp_def, criticalNormalX, criticalNormalY]
  rw [pow_one, show -(β₂ * (l - l₀)) = -((l - l₀) * β₂) by ring]
  dsimp only [α, β₂] at hα_pos hβ₂_pos ⊢; field_simp [hα_pos.ne', hβ₂_pos.ne', hω1.ne']

/-- Integrated critical steady-state log-Laplace functional. -/
noncomputable def criticalLogP (n₁ n₂ τ₁ τ₂ ν₀ ω X Y : ℝ) : ℝ :=
  -(2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.log X +
    (ν₀ * n₁ * n₂ / doubleExpCritEigLarge n₁ n₂ τ₁ τ₂) * (1 / τ₁ - 1 / τ₂) * Y

/-- Definitional unfolding lemma for `HawkesNBD.criticalLogP`. -/
lemma criticalLogP_def (n₁ n₂ τ₁ τ₂ ν₀ ω X Y : ℝ) : criticalLogP n₁ n₂ τ₁ τ₂ ν₀ ω X Y =
    -(2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)) * Real.log X +
      (ν₀ * n₁ * n₂ / doubleExpCritEigLarge n₁ n₂ τ₁ τ₂) * (1 / τ₁ - 1 / τ₂) * Y := rfl

/-- Exact integration of $\log \tilde{P}_{ss}$ along `(X(l), Y(l))` for `l > l₀`. -/
theorem hasDerivAt_criticalLogP {n₁ n₂ τ₁ τ₂ ν₀ ω C₁ C₂ l₀ l : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1)
    (hω : 0 ≤ ω) (hl : l₀ < l) :
    HasDerivAt (fun t : ℝ ↦
        criticalLogP n₁ n₂ τ₁ τ₂ ν₀ ω
          (criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ t) (criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀ t) + C₂)
      (ν₀ * (criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ l -
        n₁ * n₂ * (1 / τ₁ - 1 / τ₂) * criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀ l)) l := by
  set α := doubleExpAlpha n₁ n₂ τ₁ τ₂; set β₂ := doubleExpCritEigLarge n₁ n₂ τ₁ τ₂
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hβ₂_pos := doubleExpCritEigLarge_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hω1 : 0 < ω + 1 := by linarith
  have hX_pos : 0 < criticalNormalX n₁ n₂ τ₁ τ₂ ω l₀ l := by
    dsimp only [criticalNormalX]; positivity
  have hlog_deriv := (hasDerivAt_criticalNormalX hτ₁ hτ₂ hn₁ hn₂ hn hω hl.ne').log hX_pos.ne'
  have hY_deriv := hasDerivAt_criticalNormalY n₁ n₂ τ₁ τ₂ C₁ l₀ l
  refine (((hlog_deriv.const_mul (-(2 * ν₀ * α / (ω + 1)))).add
    (hY_deriv.const_mul ((ν₀ * n₁ * n₂ / β₂) * (1 / τ₁ - 1 / τ₂)))).add_const C₂).congr_deriv ?_
  dsimp only [α, β₂] at hα_pos hβ₂_pos ⊢
  field_simp [hα_pos.ne', hβ₂_pos.ne', hω1.ne', hX_pos.ne']; ring

/-- Diagonal evaluation of the critical coordinates: `X = s₀ / α`, `Y = (τ₁ - τ₂) * s₀ / α`. -/
theorem criticalCoords_diag {n₁ n₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) (s₀ : ℝ) :
    criticalCoordX n₁ n₂ τ₁ τ₂ ![s₀, s₀] = s₀ / doubleExpAlpha n₁ n₂ τ₁ τ₂ ∧
    criticalCoordY n₁ n₂ τ₁ τ₂ ![s₀, s₀] = (τ₁ - τ₂) * s₀ / doubleExpAlpha n₁ n₂ τ₁ τ₂ := by
  have hα_ne := (doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn).ne'
  rw [criticalCoordX_eq hα_ne, criticalCoordY_eq hα_ne]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by rw [← add_mul, hn, one_mul], by ring⟩

/-- Critical log-Laplace power-law scaling:
$\lim_{s_0 \to 0^+} \frac{-\nu_0 s_0 + \log \tilde{P}_{ss}(s_0, s_0)}{\log s_0} =
-\frac{2 \nu_0 \alpha}{\omega + 1}$. -/
theorem tendsto_criticalLogQ_div_log {n₁ n₂ τ₁ τ₂ ν₀ ω : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn : n₁ + n₂ = 1) (hω : 0 ≤ ω) :
    Tendsto (fun s₀ : ℝ ↦
        (-ν₀ * s₀ + criticalLogP n₁ n₂ τ₁ τ₂ ν₀ ω (s₀ / doubleExpAlpha n₁ n₂ τ₁ τ₂)
          ((τ₁ - τ₂) * s₀ / doubleExpAlpha n₁ n₂ τ₁ τ₂)) / Real.log s₀)
      (𝓝[>] 0) (𝓝 (-(2 * ν₀ * doubleExpAlpha n₁ n₂ τ₁ τ₂ / (ω + 1)))) := by
  set α := doubleExpAlpha n₁ n₂ τ₁ τ₂; set β₂ := doubleExpCritEigLarge n₁ n₂ τ₁ τ₂
  set a : ℝ := 2 * ν₀ * α / (ω + 1)
  set b : ℝ := -ν₀ + (ν₀ * n₁ * n₂ / β₂) * (1 / τ₁ - 1 / τ₂) * ((τ₁ - τ₂) / α)
  have hα_pos := doubleExpAlpha_pos hτ₁ hτ₂ hn₁ hn₂ hn
  have hinv_zero := tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hid : Tendsto (fun s₀ : ℝ ↦ b * s₀ + a * Real.log α) (𝓝[>] 0) (𝓝 (b * 0 + a * Real.log α)) :=
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun s₀ : ℝ ↦ s₀) (𝓝[>] 0) (𝓝 0)).const_mul b).add tendsto_const_nhds
  have hlim : Tendsto (fun s₀ : ℝ ↦ -a + (b * s₀ + a * Real.log α) * (Real.log s₀)⁻¹)
      (𝓝[>] 0) (𝓝 (-a)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hid.mul hinv_zero)
  refine hlim.congr' ?_
  filter_upwards [Filter.Eventually.and self_mem_nhdsWithin
    ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)] with s₀ hs₀
  have hlog_ne : Real.log s₀ ≠ 0 := (Real.log_neg hs₀.1 hs₀.2).ne
  dsimp only [criticalLogP]; rw [Real.log_div hs₀.1.ne' hα_pos.ne']
  dsimp only [a, b]; field_simp [hlog_ne]; ring

end Critical

end Papers.arxiv_2301_06726.HawkesNBD
