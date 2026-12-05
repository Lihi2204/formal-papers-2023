module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanaa Zitane, Delfim F. M. Torres, "Finite
   time stability of tempered fractional systems with time delays", arXiv:2311.06608,
   https://arxiv.org/abs/2311.06608, DOI: https://doi.org/10.1016/j.chaos.2023.114265. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06608.Existence
public import Papers.arxiv_2311_06608.Preliminaries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Delay-Dependent Finite-Time Stability Criterion

Formalizes Section 3.1 (the delay-dependent finite-time stability criterion via Hölder, discrete
Jensen, Gamma-kernel, and linear Grönwall estimates) of Hanaa Zitane and Delfim F. M. Torres,
*Finite time stability of tempered fractional systems with time delays* (`arXiv:2311.06608v1`,
`Zitane_Torres-rv3.tex`), generalized to arbitrary real normed
spaces alongside Euclidean largest-singular-value specializations, maximum-norm operator-norm and
row-sum specializations, homogeneous reductions, and explicit counterexamples to the unscaled
singular-value formulation in the vector maximum norm.

## Main declarations

- `Papers.arxiv_2311_06608.holderExpG`, `Papers.arxiv_2311_06608.holderExpQ`,
  `Papers.arxiv_2311_06608.delayDepV`,
  `Papers.arxiv_2311_06608.delayDepPsi`, `Papers.arxiv_2311_06608.delayDepPhi`,
  `Papers.arxiv_2311_06608.delayDepBound`:
  conjugate Hölder exponents $g = 1 + \alpha$ and $q = 1 + 1 / \alpha$, kernel constant $V$,
  delay-dependent parameters $\varPsi$ and $\varPhi$, and envelope function governing the
  delay-dependent finite-time stability bound, together with positivity, endpoint,
  time-monotonicity, and operator-bound monotonicity lemmas.
- `Papers.arxiv_2311_06608.integrableOn_Ioo_sub_rpow_mul_exp`,
  `Papers.arxiv_2311_06608.setIntegral_Ioo_sub_rpow_mul_exp_le`: integrability and Euler Gamma
  upper bound
  $\int_{(0, t)} (t - s)^{g(\alpha - 1)} \mathrm{e}^{g s}\,\mathrm{d}s \le
  \Gamma(\alpha^2)\,\mathrm{e}^{g t} / g^{\alpha^2}$ for $\alpha > 0$ and $t \ge 0$.
- `Papers.arxiv_2311_06608.norm_rpow_le_delayDepBound_rpow_mul_norm_history`,
  `Papers.arxiv_2311_06608.norm_le_delayDepBound_mul_norm_history`: pointwise trajectory $q$-th
  power and
  norm estimates on $[0, T]$ for mild solutions on arbitrary real normed spaces.
- `Papers.arxiv_2311_06608.xi_lt_eps_of_delayDepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_of_delayDepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_euclidean_of_delayDepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_maxNorm_of_delayDepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_maxNorm_of_row_sum_delayDepBound_le`: general
  normed-space
  delay-dependent finite-time stability theorem and its Euclidean largest-singular-value and
  maximum-norm specializations.
- `Papers.arxiv_2311_06608.isFiniteTimeStable_homogeneous_of_delayDepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_homogeneous_euclidean_of_delayDepBound_le`,
  `Papers.arxiv_2311_06608.isFiniteTimeStable_homogeneous_maxNorm_of_delayDepBound_le`:
  homogeneous ($f = 0$,
  $L_f = 0$) delay-dependent finite-time stability corollaries.
-
  `exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayDep`,
  `Papers.arxiv_2311_06608.exists_not_isFiniteTimeStable_maxNorm_singularValues_delayDep`:
  explicit
  finite-dimensional counterexamples showing that replacing the induced maximum-norm operator norms
  by unscaled largest singular values in the vector maximum norm invalidates both the homogeneous
  and nonlinear delay-dependent stability criteria.

## Source correspondence

- `Zitane_Torres-rv3.tex` (`arXiv:2311.06608v1`):
  - Section 3.1, Theorem 1 (`\label{theoa}`, lines 430–600) with envelope condition `\label{cnd4}`
    (lines 438–442), constants `\label{Psi}` and `\label{phi}` (lines 445–456), Hölder step
    `\label{imp2}` (lines 498–512), Gamma kernel inequality `\label{imp3}` (lines 514–519),
    shifted-delay inequality `\label{eq:pr:th1}` (lines 535–547), and trajectory bound
    `\label{concl}` (lines 592–597):
    `holderExpG`, `holderExpQ`, `delayDepV`, `delayDepPsi`, `delayDepPhi`, `delayDepBound`,
    `forall_Icc_delayDepBound_le_iff_at_right`, `setIntegral_Ioo_sub_rpow_mul_exp_le`,
    `norm_rpow_le_delayDepBound_rpow_mul_norm_history`,
    `norm_le_delayDepBound_mul_norm_history`, `xi_lt_eps_of_delayDepBound_le`,
    `isFiniteTimeStable_of_delayDepBound_le`, `isFiniteTimeStable_euclidean_of_delayDepBound_le`,
    `isFiniteTimeStable_maxNorm_of_delayDepBound_le`,
    `isFiniteTimeStable_maxNorm_of_row_sum_delayDepBound_le`.
  - Section 3.1, Remark 5 (lines 602–606, sufficiency rather than necessity of `\label{cnd4}`):
    reflected directly in the one-way implication `isFiniteTimeStable_of_delayDepBound_le`.
  - Section 3.1, Corollary 1 (lines 610–634) with homogeneous envelope condition `\label{cnd4c}`:
    `delayDepPsi_zero_Lf`, `delayDepPhi_zero_Lf`,
    `isFiniteTimeStable_homogeneous_of_delayDepBound_le`,
    `isFiniteTimeStable_homogeneous_euclidean_of_delayDepBound_le`,
    `isFiniteTimeStable_homogeneous_maxNorm_of_delayDepBound_le`.

## Formalization Notes

- **Vector maximum norm vs. largest singular values in Theorem 1 and Corollary 1**: Section 3
  equips $\mathbb{R}^n$ with the vector maximum norm (line 343) while
  defining $\lambda_{\max}(A)$ and $\lambda_{\max}(B)$ as the largest singular values of $A$ and $B$
  (lines 457–458) and bounding $\|A y(s)\| \le \lambda_{\max}(A)\|y(s)\|$ and
  $\|B y(s - \tau)\| \le \lambda_{\max}(B)\|y(s - \tau)\|$ (lines 475–476). Because the largest
  singular value equals the Euclidean ($\ell^2$) operator norm whereas the induced maximum-norm
  ($\ell^\infty$) operator norm is the maximum absolute row sum, the unscaled singular-value bound
  can underestimate trajectory growth by up to $\sqrt{n}$ in the maximum norm. We establish the
  criterion in general normed spaces (`isFiniteTimeStable_of_delayDepBound_le`), specialize it both
  to `EuclideanSpace ℝ (Fin n)` with largest singular values
  (`isFiniteTimeStable_euclidean_of_delayDepBound_le`) and to `Fin n → ℝ` with induced maximum-norm
  operator norms and row-sum bounds (`isFiniteTimeStable_maxNorm_of_delayDepBound_le`,
  `isFiniteTimeStable_maxNorm_of_row_sum_delayDepBound_le`), and exhibit explicit $n = 900$
  counterexamples to the unscaled maximum-norm singular-value formulations
  (`exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayDep` and
  `exists_not_isFiniteTimeStable_maxNorm_singularValues_delayDep`).
- **Minor typographical slips in Section 3.1**: In the proof of Theorem 1 (lines 581 and 587), the
  term $3^{1 / \alpha} \mathrm{e}^{-q s}$ outside the integral is intended to be
  $3^{1 / \alpha} \mathrm{e}^{-q t}$ (matching the final formula `\label{concl}` on lines 594–596).
  In Corollary 1 (lines 624–627), the display for $\varPsi$ omits the opening parenthesis before
  $\lambda_{\max}(A)^q$ and writes exponent $1 / J$ in place of $1 / g$ in the definition of $V$;
  both expressions correspond to setting $L_f = 0$ in `\label{Psi}` (`delayDepPsi_zero_Lf` and
  `delayDepV`).
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2311_06608

/-! ### 1. Delay-Dependent Constants and Envelope Function -/

section Constants

/-- First conjugate Hölder exponent $g(\alpha) = 1 + \alpha$ in the delay-dependent stability
analysis. -/
noncomputable def holderExpG (α : ℝ) : ℝ := 1 + α

/-- Definitional unfolding of `Papers.arxiv_2311_06608.holderExpG`. -/
lemma holderExpG_def (α : ℝ) : holderExpG α = 1 + α := rfl

/-- Second conjugate Hölder exponent $q(\alpha) = 1 + 1 / \alpha$ in the delay-dependent stability
analysis. -/
noncomputable def holderExpQ (α : ℝ) : ℝ := 1 + 1 / α

/-- Definitional unfolding of `Papers.arxiv_2311_06608.holderExpQ`. -/
lemma holderExpQ_def (α : ℝ) : holderExpQ α = 1 + 1 / α := rfl

/-- For $\alpha > 0$, the exponent $g(\alpha) = 1 + \alpha$ satisfies $1 < g(\alpha)$. -/
theorem holderExpG_gt_one {α : ℝ} (hα : 0 < α) : 1 < holderExpG α := by
  rw [holderExpG_def]; linarith

/-- For $\alpha > 0$, the exponent $q(\alpha) = 1 + 1 / \alpha$ satisfies $1 < q(\alpha)$. -/
theorem holderExpQ_gt_one {α : ℝ} (hα : 0 < α) : 1 < holderExpQ α := by
  rw [holderExpQ_def]; linarith [one_div_pos.mpr hα]

/-- Conjugate Hölder identity $1 / g(\alpha) + 1 / q(\alpha) = 1$ for $\alpha > 0$. -/
theorem one_div_holderExpG_add_one_div_holderExpQ {α : ℝ} (hα : 0 < α) :
    1 / holderExpG α + 1 / holderExpQ α = 1 := by
  have hg : 0 < 1 + α := by linarith
  rw [holderExpG_def, holderExpQ_def]; field_simp [hα.ne', hg.ne']; ring

/-- Algebraic identity $q(\alpha) - 1 = 1 / \alpha$. -/
theorem holderExpQ_sub_one (α : ℝ) : holderExpQ α - 1 = 1 / α := by
  rw [holderExpQ_def]; ring

/-- Ratio identity $g(\alpha) / q(\alpha) = \alpha$ for $\alpha > 0$. -/
theorem holderExpG_div_holderExpQ {α : ℝ} (hα : 0 < α) :
    holderExpG α / holderExpQ α = α := by
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  rw [div_eq_iff hq.ne', holderExpG_def, holderExpQ_def]; field_simp [hα.ne']; ring

/-- Ratio identity $q(\alpha) / g(\alpha) = 1 / \alpha$ for $\alpha > 0$. -/
theorem holderExpQ_div_holderExpG {α : ℝ} (hα : 0 < α) :
    holderExpQ α / holderExpG α = 1 / α := by
  have hg : 0 < holderExpG α := zero_lt_one.trans (holderExpG_gt_one hα)
  rw [div_eq_iff hg.ne', holderExpG_def, holderExpQ_def]; field_simp [hα.ne']; ring

/-- Gamma-kernel constant $V(\alpha) = (\Gamma(\alpha^2) / g(\alpha)^{\alpha^2})^{1 / g(\alpha)}$
in the delay-dependent stability criterion. -/
noncomputable def delayDepV (α : ℝ) : ℝ :=
  (Real.Gamma (α ^ 2) / holderExpG α ^ (α ^ 2)) ^ (1 / holderExpG α)

/-- Definitional unfolding of `Papers.arxiv_2311_06608.delayDepV`. -/
lemma delayDepV_def (α : ℝ) :
    delayDepV α = (Real.Gamma (α ^ 2) / holderExpG α ^ (α ^ 2)) ^ (1 / holderExpG α) := rfl

/-- For $\alpha > 0$, the Gamma-kernel constant `delayDepV α` is strictly positive. -/
theorem delayDepV_pos {α : ℝ} (hα : 0 < α) : 0 < delayDepV α := by
  rw [delayDepV_def]
  exact Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (sq_pos_of_pos hα))
    (Real.rpow_pos_of_pos (zero_lt_one.trans (holderExpG_gt_one hα)) _)) _

/-- For $\alpha > 0$, raising `delayDepV α` to `holderExpQ α` yields
$(\Gamma(\alpha^2) / g(\alpha)^{\alpha^2})^{1 / \alpha}$. -/
theorem delayDepV_rpow_holderExpQ {α : ℝ} (hα : 0 < α) :
    delayDepV α ^ holderExpQ α =
      (Real.Gamma (α ^ 2) / holderExpG α ^ (α ^ 2)) ^ (1 / α) := by
  have hbase : 0 ≤ Real.Gamma (α ^ 2) / holderExpG α ^ (α ^ 2) :=
    (div_pos (Real.Gamma_pos_of_pos (sq_pos_of_pos hα))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (holderExpG_gt_one hα)) _)).le
  rw [delayDepV_def, ← Real.rpow_mul hbase, one_div_mul_eq_div, holderExpQ_div_holderExpG hα]

/-- Delay-dependent Grönwall rate parameter
$\varPsi = 3^{1 / \alpha}((\mu_A + L_f)^q + (\mu_B + L_f)^q \mathrm{e}^{-q \tau}) V^q /
\Gamma(\alpha)^q$. -/
noncomputable def delayDepPsi (α τ μA μB Lf : ℝ) : ℝ :=
  (3 : ℝ) ^ (1 / α) *
    ((μA + Lf) ^ holderExpQ α + (μB + Lf) ^ holderExpQ α * Real.exp (-holderExpQ α * τ)) *
    delayDepV α ^ holderExpQ α / Real.Gamma α ^ holderExpQ α

/-- Definitional unfolding of `Papers.arxiv_2311_06608.delayDepPsi`. -/
lemma delayDepPsi_def (α τ μA μB Lf : ℝ) :
    delayDepPsi α τ μA μB Lf =
      (3 : ℝ) ^ (1 / α) *
        ((μA + Lf) ^ holderExpQ α + (μB + Lf) ^ holderExpQ α * Real.exp (-holderExpQ α * τ)) *
        delayDepV α ^ holderExpQ α / Real.Gamma α ^ holderExpQ α := rfl

/-- Nonnegativity of `delayDepPsi α τ μA μB Lf` for $\alpha > 0$ and $\mu_A, \mu_B, L_f \ge 0$. -/
theorem delayDepPsi_nonneg {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) :
    0 ≤ delayDepPsi α τ μA μB Lf := by
  rw [delayDepPsi_def]
  have hV : 0 < delayDepV α := delayDepV_pos hα
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

/-- Homogeneous ($L_f = 0$) reduction of `delayDepPsi`. -/
theorem delayDepPsi_zero_Lf (α τ μA μB : ℝ) :
    delayDepPsi α τ μA μB 0 =
      (3 : ℝ) ^ (1 / α) *
        (μA ^ holderExpQ α + μB ^ holderExpQ α * Real.exp (-holderExpQ α * τ)) *
        delayDepV α ^ holderExpQ α / Real.Gamma α ^ holderExpQ α := by
  simp [delayDepPsi_def]

/-- Delay-dependent initial-history parameter
$\varPhi = 3^{1 / \alpha}(\mu_B + L_f)^q (1 - \mathrm{e}^{-\tau q}) / (q \Gamma(\alpha)^q) V^q$. -/
noncomputable def delayDepPhi (α τ μB Lf : ℝ) : ℝ :=
  (3 : ℝ) ^ (1 / α) * (μB + Lf) ^ holderExpQ α * (1 - Real.exp (-τ * holderExpQ α)) /
    (holderExpQ α * Real.Gamma α ^ holderExpQ α) * delayDepV α ^ holderExpQ α

/-- Definitional unfolding of `Papers.arxiv_2311_06608.delayDepPhi`. -/
lemma delayDepPhi_def (α τ μB Lf : ℝ) :
    delayDepPhi α τ μB Lf =
      (3 : ℝ) ^ (1 / α) * (μB + Lf) ^ holderExpQ α * (1 - Real.exp (-τ * holderExpQ α)) /
        (holderExpQ α * Real.Gamma α ^ holderExpQ α) * delayDepV α ^ holderExpQ α := rfl

/-- Nonnegativity of `delayDepPhi α τ μB Lf` for $\alpha > 0$ and $\tau, \mu_B, L_f \ge 0$. -/
theorem delayDepPhi_nonneg {α τ μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) :
    0 ≤ delayDepPhi α τ μB Lf := by
  rw [delayDepPhi_def]
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hV : 0 < delayDepV α := delayDepV_pos hα
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hsub : 0 ≤ 1 - Real.exp (-τ * holderExpQ α) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  positivity

/-- Homogeneous ($L_f = 0$) reduction of `delayDepPhi`. -/
theorem delayDepPhi_zero_Lf (α τ μB : ℝ) :
    delayDepPhi α τ μB 0 =
      (3 : ℝ) ^ (1 / α) * μB ^ holderExpQ α * (1 - Real.exp (-τ * holderExpQ α)) /
        (holderExpQ α * Real.Gamma α ^ holderExpQ α) * delayDepV α ^ holderExpQ α := by
  simp [delayDepPhi_def]

/-- Delay-dependent finite-time stability envelope
$\left(\frac{3^{1 / \alpha} q + (3^{1 / \alpha}\varPsi + q\varPhi + \varPsi\varPhi)
\mathrm{e}^{(\varPsi + q) t}}{q + \varPsi}\right)^{1 / q}$. -/
noncomputable def delayDepBound (α τ μA μB Lf t : ℝ) : ℝ :=
  (((3 : ℝ) ^ (1 / α) * holderExpQ α +
      ((3 : ℝ) ^ (1 / α) * delayDepPsi α τ μA μB Lf +
        holderExpQ α * delayDepPhi α τ μB Lf +
        delayDepPsi α τ μA μB Lf * delayDepPhi α τ μB Lf) *
        Real.exp ((delayDepPsi α τ μA μB Lf + holderExpQ α) * t)) /
    (holderExpQ α + delayDepPsi α τ μA μB Lf)) ^ (1 / holderExpQ α)

/-- Definitional unfolding of `Papers.arxiv_2311_06608.delayDepBound`. -/
lemma delayDepBound_def (α τ μA μB Lf t : ℝ) :
    delayDepBound α τ μA μB Lf t =
      (((3 : ℝ) ^ (1 / α) * holderExpQ α +
          ((3 : ℝ) ^ (1 / α) * delayDepPsi α τ μA μB Lf +
            holderExpQ α * delayDepPhi α τ μB Lf +
            delayDepPsi α τ μA μB Lf * delayDepPhi α τ μB Lf) *
            Real.exp ((delayDepPsi α τ μA μB Lf + holderExpQ α) * t)) /
        (holderExpQ α + delayDepPsi α τ μA μB Lf)) ^ (1 / holderExpQ α) := rfl

private noncomputable def delayDepRadicand (α τ μA μB Lf t : ℝ) : ℝ :=
  ((3 : ℝ) ^ (1 / α) * holderExpQ α +
      ((3 : ℝ) ^ (1 / α) * delayDepPsi α τ μA μB Lf +
        holderExpQ α * delayDepPhi α τ μB Lf +
        delayDepPsi α τ μA μB Lf * delayDepPhi α τ μB Lf) *
        Real.exp ((delayDepPsi α τ μA μB Lf + holderExpQ α) * t)) /
    (holderExpQ α + delayDepPsi α τ μA μB Lf)

private lemma delayDepBound_eq_radicand_rpow (α τ μA μB Lf t : ℝ) :
    delayDepBound α τ μA μB Lf t =
      delayDepRadicand α τ μA μB Lf t ^ (1 / holderExpQ α) := rfl

private lemma delayDepRadicand_pos {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) (t : ℝ) :
    0 < delayDepRadicand α τ μA μB Lf t := by
  dsimp only [delayDepRadicand]
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hPsi : 0 ≤ delayDepPsi α τ μA μB Lf := delayDepPsi_nonneg hα hμA hμB hLf
  have hPhi : 0 ≤ delayDepPhi α τ μB Lf := delayDepPhi_nonneg hα hτ hμB hLf
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hq) (by positivity))
    (add_pos_of_pos_of_nonneg hq hPsi)

/-- Raising `delayDepBound α τ μA μB Lf t` to `holderExpQ α` recovers the underlying
rational-exponential fraction whenever $\alpha > 0$ and $\tau, \mu_A, \mu_B, L_f \ge 0$. -/
theorem delayDepBound_rpow_holderExpQ {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) (t : ℝ) :
    delayDepBound α τ μA μB Lf t ^ holderExpQ α =
      ((3 : ℝ) ^ (1 / α) * holderExpQ α +
          ((3 : ℝ) ^ (1 / α) * delayDepPsi α τ μA μB Lf +
            holderExpQ α * delayDepPhi α τ μB Lf +
            delayDepPsi α τ μA μB Lf * delayDepPhi α τ μB Lf) *
            Real.exp ((delayDepPsi α τ μA μB Lf + holderExpQ α) * t)) /
        (holderExpQ α + delayDepPsi α τ μA μB Lf) := by
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hrad := (delayDepRadicand_pos hα hτ hμA hμB hLf t).le
  rw [delayDepBound_eq_radicand_rpow, ← Real.rpow_mul hrad, one_div_mul_cancel hq.ne',
    Real.rpow_one]
  rfl

/-- Value of `delayDepBound` at $t = 0$: for $\alpha > 0$ and $\mu_A, \mu_B, L_f \ge 0$,
`delayDepBound α τ μA μB Lf 0` equals
`((3 : ℝ) ^ (1 / α) + delayDepPhi α τ μB Lf) ^ (1 / holderExpQ α)`. -/
theorem delayDepBound_zero_t {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) :
    delayDepBound α τ μA μB Lf 0 =
      ((3 : ℝ) ^ (1 / α) + delayDepPhi α τ μB Lf) ^ (1 / holderExpQ α) := by
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hPsi : 0 ≤ delayDepPsi α τ μA μB Lf := delayDepPsi_nonneg hα hμA hμB hLf
  have hden : holderExpQ α + delayDepPsi α τ μA μB Lf ≠ 0 :=
    (add_pos_of_pos_of_nonneg hq hPsi).ne'
  rw [delayDepBound_def, mul_zero, Real.exp_zero, mul_one]
  congr 1; field_simp [hden]; ring

/-- At $t = 0$, the delay-dependent envelope strictly exceeds $1$ whenever $\alpha > 0$ and
$\tau, \mu_A, \mu_B, L_f \ge 0$. -/
theorem one_lt_delayDepBound_zero {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) :
    1 < delayDepBound α τ μA μB Lf 0 := by
  rw [delayDepBound_zero_t hα hμA hμB hLf]
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hPhi : 0 ≤ delayDepPhi α τ μB Lf := delayDepPhi_nonneg hα hτ hμB hLf
  have h3 : 1 < (3 : ℝ) ^ (1 / α) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hα)
  exact Real.one_lt_rpow (by linarith) (one_div_pos.mpr hq)

/-- Strict positivity of `delayDepBound α τ μA μB Lf t` for $\alpha > 0$,
$\tau, \mu_A, \mu_B, L_f \ge 0$, and $t \in \mathbb{R}$. -/
theorem delayDepBound_pos {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) (t : ℝ) :
    0 < delayDepBound α τ μA μB Lf t :=
  Real.rpow_pos_of_pos (delayDepRadicand_pos hα hτ hμA hμB hLf t) _

/-- Monotonicity of `t ↦ delayDepBound α τ μA μB Lf t` on $\mathbb{R}$ when $\alpha > 0$ and
$\tau, \mu_A, \mu_B, L_f \ge 0$. -/
theorem monotone_delayDepBound {α τ μA μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) :
    Monotone (delayDepBound α τ μA μB Lf) := by
  intro t₁ t₂ ht
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hPsi : 0 ≤ delayDepPsi α τ μA μB Lf := delayDepPsi_nonneg hα hμA hμB hLf
  have hPhi : 0 ≤ delayDepPhi α τ μB Lf := delayDepPhi_nonneg hα hτ hμB hLf
  have hrad_le : delayDepRadicand α τ μA μB Lf t₁ ≤ delayDepRadicand α τ μA μB Lf t₂ := by
    dsimp only [delayDepRadicand]
    have hexp : Real.exp ((delayDepPsi α τ μA μB Lf + holderExpQ α) * t₁) ≤
        Real.exp ((delayDepPsi α τ μA μB Lf + holderExpQ α) * t₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by linarith))
    gcongr
  rw [delayDepBound_eq_radicand_rpow, delayDepBound_eq_radicand_rpow]
  exact Real.rpow_le_rpow (delayDepRadicand_pos hα hτ hμA hμB hLf t₁).le hrad_le
    (one_div_nonneg.mpr hq.le)

/-- Monotonicity of `delayDepBound α τ μA μB Lf t` in the operator-norm bounds $(\mu_A, \mu_B)$
for $\alpha > 0$ and $\tau, L_f, t \ge 0$. -/
theorem delayDepBound_mono_opNorm {α τ μA₁ μA₂ μB₁ μB₂ Lf t : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hLf : 0 ≤ Lf) (ht : 0 ≤ t)
    (hμA₁ : 0 ≤ μA₁) (hμA : μA₁ ≤ μA₂) (hμB₁ : 0 ≤ μB₁) (hμB : μB₁ ≤ μB₂) :
    delayDepBound α τ μA₁ μB₁ Lf t ≤ delayDepBound α τ μA₂ μB₂ Lf t := by
  have hμA₂ : 0 ≤ μA₂ := hμA₁.trans hμA
  have hμB₂ : 0 ≤ μB₂ := hμB₁.trans hμB
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hV : 0 < delayDepV α := delayDepV_pos hα
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hPsi₁ : 0 ≤ delayDepPsi α τ μA₁ μB₁ Lf := delayDepPsi_nonneg hα hμA₁ hμB₁ hLf
  have hPsi₂ : 0 ≤ delayDepPsi α τ μA₂ μB₂ Lf := delayDepPsi_nonneg hα hμA₂ hμB₂ hLf
  have hPhi₁ : 0 ≤ delayDepPhi α τ μB₁ Lf := delayDepPhi_nonneg hα hτ hμB₁ hLf
  have hB_pow : (μB₁ + Lf) ^ holderExpQ α ≤ (μB₂ + Lf) ^ holderExpQ α :=
    Real.rpow_le_rpow (by positivity) (by linarith) hq.le
  have hPsi_le : delayDepPsi α τ μA₁ μB₁ Lf ≤ delayDepPsi α τ μA₂ μB₂ Lf := by
    rw [delayDepPsi_def, delayDepPsi_def]
    have hA_pow : (μA₁ + Lf) ^ holderExpQ α ≤ (μA₂ + Lf) ^ holderExpQ α :=
      Real.rpow_le_rpow (by positivity) (by linarith) hq.le
    gcongr
  have hPhi_le : delayDepPhi α τ μB₁ Lf ≤ delayDepPhi α τ μB₂ Lf := by
    rw [delayDepPhi_def, delayDepPhi_def]
    have hexp : 0 ≤ 1 - Real.exp (-τ * holderExpQ α) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    gcongr
  have hdecomp : ∀ (μA' μB' : ℝ), 0 ≤ delayDepPsi α τ μA' μB' Lf →
      delayDepRadicand α τ μA' μB' Lf t =
        (3 : ℝ) ^ (1 / α) +
          (3 : ℝ) ^ (1 / α) *
            (delayDepPsi α τ μA' μB' Lf / (holderExpQ α + delayDepPsi α τ μA' μB' Lf)) *
            (Real.exp ((delayDepPsi α τ μA' μB' Lf + holderExpQ α) * t) - 1) +
          delayDepPhi α τ μB' Lf * Real.exp ((delayDepPsi α τ μA' μB' Lf + holderExpQ α) * t) := by
    intro μA' μB' hPsi
    dsimp only [delayDepRadicand]
    have hden : holderExpQ α + delayDepPsi α τ μA' μB' Lf ≠ 0 :=
      (add_pos_of_pos_of_nonneg hq hPsi).ne'
    field_simp [hden]; ring
  have hfrac_le :
      delayDepPsi α τ μA₁ μB₁ Lf / (holderExpQ α + delayDepPsi α τ μA₁ μB₁ Lf) ≤
        delayDepPsi α τ μA₂ μB₂ Lf / (holderExpQ α + delayDepPsi α τ μA₂ μB₂ Lf) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hexp_le : Real.exp ((delayDepPsi α τ μA₁ μB₁ Lf + holderExpQ α) * t) ≤
      Real.exp ((delayDepPsi α τ μA₂ μB₂ Lf + holderExpQ α) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)
  have hexp1_nn : 0 ≤ Real.exp ((delayDepPsi α τ μA₁ μB₁ Lf + holderExpQ α) * t) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by nlinarith))
  have hrad_le : delayDepRadicand α τ μA₁ μB₁ Lf t ≤ delayDepRadicand α τ μA₂ μB₂ Lf t := by
    rw [hdecomp _ _ hPsi₁, hdecomp _ _ hPsi₂]
    have h₂ := mul_le_mul
      (mul_le_mul_of_nonneg_left hfrac_le (by positivity : 0 ≤ (3 : ℝ) ^ (1 / α)))
      (sub_le_sub_right hexp_le 1) hexp1_nn (by positivity)
    have h₃ := mul_le_mul hPhi_le hexp_le (by positivity) (hPhi₁.trans hPhi_le)
    linarith
  rw [delayDepBound_eq_radicand_rpow, delayDepBound_eq_radicand_rpow]
  exact Real.rpow_le_rpow (delayDepRadicand_pos hα hτ hμA₁ hμB₁ hLf t).le hrad_le
    (one_div_nonneg.mpr hq.le)

/-- Because `delayDepBound` is nondecreasing in $t$, the uniform condition
$\forall t \in [0, T],\,\mathrm{delayDepBound}(\dots, t) \le C$ is equivalent to checking the
right endpoint $t = T$ when $T \ge 0$. -/
theorem forall_Icc_delayDepBound_le_iff_at_right {α τ T μA μB Lf C : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf) :
    (∀ t ∈ Icc 0 T, delayDepBound α τ μA μB Lf t ≤ C) ↔
      delayDepBound α τ μA μB Lf T ≤ C :=
  ⟨fun h ↦ h T ⟨hT, le_rfl⟩,
    fun h _ ht ↦ (monotone_delayDepBound hα hτ hμA hμB hLf ht.2).trans h⟩

end Constants

/-! ### 2. Kernel Gamma Integral Inequality and Trajectory Estimate -/

section TrajectoryEstimate

/-- Integrability of the Hölder-transformed fractional kernel
$s \mapsto (t - s)^{g(\alpha)(\alpha - 1)} \mathrm{e}^{g(\alpha) s}$ on $(0, t)$ for
$\alpha > 0$. -/
theorem integrableOn_Ioo_sub_rpow_mul_exp {α t : ℝ} (hα : 0 < α) :
    IntegrableOn
      (fun s ↦ (t - s) ^ (holderExpG α * (α - 1)) * Real.exp (holderExpG α * s))
      (Ioo 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioo_eq_empty_of_le ht]; exact integrableOn_empty
  · have hexp_gt : -1 < holderExpG α * (α - 1) := by
      rw [holderExpG_def]; nlinarith [sq_pos_of_pos hα]
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (holderExpG α * (α - 1))) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' hexp_gt
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (holderExpG α * (α - 1))) volume 0 t := by
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have h2 : IntervalIntegrable
        (fun s ↦ (t - s) ^ (holderExpG α * (α - 1)) * Real.exp (holderExpG α * s))
        volume 0 t :=
      h1.mul_continuousOn
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h2

/-- Euler Gamma upper bound on the Hölder-transformed fractional kernel: for $\alpha > 0$ and
$t \ge 0$,
$\int_{(0, t)} (t - s)^{g(\alpha)(\alpha - 1)} \mathrm{e}^{g(\alpha) s}\,\mathrm{d}s \le
\Gamma(\alpha^2)\,\mathrm{e}^{g(\alpha) t} / g(\alpha)^{\alpha^2}$. -/
theorem setIntegral_Ioo_sub_rpow_mul_exp_le {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, (t - s) ^ (holderExpG α * (α - 1)) * Real.exp (holderExpG α * s)) ≤
      Real.Gamma (α ^ 2) * Real.exp (holderExpG α * t) / holderExpG α ^ (α ^ 2) := by
  have hg : 0 < holderExpG α := zero_lt_one.trans (holderExpG_gt_one hα)
  have hα_sq : 0 < α ^ 2 := sq_pos_of_pos hα
  have hG : 0 < Real.Gamma (α ^ 2) := Real.Gamma_pos_of_pos hα_sq
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Ioo_self, setIntegral_empty]; positivity
  · have hexp_eq : holderExpG α * (α - 1) = α ^ 2 - 1 := by rw [holderExpG_def]; ring
    rw [hexp_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun x ↦ x ^ (α ^ 2 - 1) * Real.exp (holderExpG α * (t - x))) t (a := 0) (b := t)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [hsub]
    have hfactor :
        (∫ x in (0 : ℝ)..t, x ^ (α ^ 2 - 1) * Real.exp (holderExpG α * (t - x))) =
          (Real.exp (holderExpG α * t) / holderExpG α ^ (α ^ 2 - 1)) *
            ∫ x in (0 : ℝ)..t,
              Real.exp (-(holderExpG α * x)) * (holderExpG α * x) ^ (α ^ 2 - 1) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hgx : (holderExpG α * x) ^ (α ^ 2 - 1) =
          holderExpG α ^ (α ^ 2 - 1) * x ^ (α ^ 2 - 1) := Real.mul_rpow hg.le hx.1.le
      have hexp_split : Real.exp (holderExpG α * (t - x)) =
          Real.exp (holderExpG α * t) * Real.exp (-(holderExpG α * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hgx, hexp_split]
      field_simp [(Real.rpow_pos_of_pos hg (α ^ 2 - 1)).ne']
    rw [hfactor]
    have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun u ↦ Real.exp (-u) * u ^ (α ^ 2 - 1)) (a := 0) (b := t) hg.ne'
    simp only [mul_zero, smul_eq_mul] at hscale
    rw [hscale]
    have hgt_pos : 0 < holderExpG α * t := mul_pos hg ht_pos
    have hgamma_le :
        (∫ u in (0 : ℝ)..(holderExpG α * t), Real.exp (-u) * u ^ (α ^ 2 - 1)) ≤
          Real.Gamma (α ^ 2) := by
      rw [intervalIntegral.integral_of_le hgt_pos.le, Real.Gamma_eq_integral hα_sq]
      refine setIntegral_mono_set (Real.GammaIntegral_convergent hα_sq) ?_
        (Eventually.of_forall Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.out.le _)
    have hrpow_combine : holderExpG α ^ (α ^ 2 - 1) * holderExpG α = holderExpG α ^ (α ^ 2) := by
      nth_rw 2 [← Real.rpow_one (holderExpG α)]
      rw [← Real.rpow_add hg, sub_add_cancel]
    calc (Real.exp (holderExpG α * t) / holderExpG α ^ (α ^ 2 - 1)) *
            ((holderExpG α)⁻¹ *
              ∫ u in (0 : ℝ)..(holderExpG α * t), Real.exp (-u) * u ^ (α ^ 2 - 1))
        ≤ (Real.exp (holderExpG α * t) / holderExpG α ^ (α ^ 2 - 1)) *
            ((holderExpG α)⁻¹ * Real.Gamma (α ^ 2)) := by gcongr
      _ = Real.Gamma (α ^ 2) * Real.exp (holderExpG α * t) / holderExpG α ^ (α ^ 2) := by
          rw [← hrpow_combine]
          field_simp [hg.ne', (Real.rpow_pos_of_pos hg (α ^ 2 - 1)).ne']

/-- Linear Grönwall inequality for continuous functions with decaying-plus-constant forcing. -/
private lemma exp_mul_le_of_le_add_setIntegral_Ioo {T q Psi Phi a c : ℝ} {u : ℝ → ℝ}
    (hq : 0 < q) (hPsi : 0 ≤ Psi) (hu_cont : ContinuousOn u (Icc 0 T))
    (hstep : ∀ t ∈ Icc 0 T,
      u t ≤ (a * Real.exp (-q * t) + Phi) * c + Psi * ∫ s in Ioo 0 t, u s) :
    ∀ t ∈ Icc 0 T,
      Real.exp (q * t) * u t ≤
        ((a * q + (a * Psi + q * Phi + Psi * Phi) * Real.exp ((Psi + q) * t)) / (q + Psi)) * c := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  rcases eq_or_lt_of_le hPsi with rfl | hPsi_pos
  · have hut := mul_le_mul_of_nonneg_left (hstep t ht) (Real.exp_pos (q * t)).le
    refine hut.trans_eq ?_
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    have hexp_cancel : Real.exp (q * t) * Real.exp (-q * t) = 1 := by
      rw [← Real.exp_add, show q * t + -q * t = 0 by ring, Real.exp_zero]
    calc Real.exp (q * t) * ((a * Real.exp (-q * t) + Phi) * c)
        = (a * (Real.exp (q * t) * Real.exp (-q * t)) + Phi * Real.exp (q * t)) * c := by ring
      _ = ((a * q + q * Phi * Real.exp (q * t)) / q) * c := by
          rw [hexp_cancel, mul_one]; field_simp [hq.ne']
  · let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
    have hclamp_mem : ∀ s, clamp s ∈ Icc 0 T :=
      fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    let u_ext : ℝ → ℝ := fun s ↦ u (clamp s)
    have hu_ext_cont : Continuous u_ext :=
      hu_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        hclamp_mem
    have hu_ext_eq : EqOn u_ext u (Icc 0 T) := fun s hs ↦ by
      simp [u_ext, clamp, min_eq_right hs.2, max_eq_right hs.1]
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, u_ext s
    have hI_eq_Ioo : ∀ r ∈ Icc 0 T, I r = ∫ s in Ioo 0 r, u s := fun r hr ↦ by
      dsimp only [I]
      rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        hu_ext_eq ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hI_deriv : ∀ r, HasDerivAt I (u_ext r) r := fun r ↦
      intervalIntegral.integral_hasDerivAt_right (hu_ext_cont.intervalIntegrable 0 r)
        hu_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hu_ext_cont.continuousAt
    let G : ℝ → ℝ := fun r ↦ Real.exp (-Psi * r) * I r
    have hG_deriv : ∀ r, HasDerivAt G (Real.exp (-Psi * r) * (u_ext r - Psi * I r)) r := fun r ↦ by
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (-Psi * s)) (Real.exp (-Psi * r) * (-Psi)) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul (-Psi)).exp
      exact (hexp_d.mul (hI_deriv r)).congr_deriv (by ring)
    have hPsiq_pos : 0 < Psi + q := by linarith
    let H : ℝ → ℝ := fun r ↦
      (-a / (Psi + q) * Real.exp (-(Psi + q) * r) - Phi / Psi * Real.exp (-Psi * r)) * c
    have hH_deriv : ∀ r,
        HasDerivAt H ((a * Real.exp (-(Psi + q) * r) + Phi * Real.exp (-Psi * r)) * c) r := by
      intro r
      have hd₁ : HasDerivAt (fun s ↦ Real.exp (-(Psi + q) * s))
          (Real.exp (-(Psi + q) * r) * (-(Psi + q))) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul (-(Psi + q))).exp
      have hd₂ : HasDerivAt (fun s ↦ Real.exp (-Psi * s))
          (Real.exp (-Psi * r) * (-Psi)) r := by
        simpa [mul_one] using ((hasDerivAt_id r).const_mul (-Psi)).exp
      refine (((hd₁.const_mul (-a / (Psi + q))).sub
        (hd₂.const_mul (Phi / Psi))).mul_const c).congr_deriv ?_
      field_simp [hPsi_pos.ne', hPsiq_pos.ne']; ring
    have hFG_deriv : ∀ r, HasDerivAt (fun s ↦ H s - G s)
        (((a * Real.exp (-(Psi + q) * r) + Phi * Real.exp (-Psi * r)) * c) -
          Real.exp (-Psi * r) * (u_ext r - Psi * I r)) r :=
      fun r ↦ (hH_deriv r).sub (hG_deriv r)
    have hmono : MonotoneOn (fun s ↦ H s - G s) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun s _ ↦ (hFG_deriv s).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hFG_deriv r).hasDerivWithinAt) fun r hr ↦ ?_
      have hr_cc : r ∈ Icc 0 T := interior_subset hr
      have hr_step := hstep r hr_cc
      rw [← hu_ext_eq hr_cc, ← hI_eq_Ioo r hr_cc] at hr_step
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : u_ext r - Psi * I r ≤ (a * Real.exp (-q * r) + Phi) * c)
        (Real.exp_pos (-Psi * r)).le
      have h1 : Real.exp (-Psi * r) * Real.exp (-q * r) = Real.exp (-(Psi + q) * r) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith [show Real.exp (-Psi * r) * ((a * Real.exp (-q * r) + Phi) * c) =
        (a * Real.exp (-(Psi + q) * r) + Phi * Real.exp (-Psi * r)) * c by
          calc Real.exp (-Psi * r) * ((a * Real.exp (-q * r) + Phi) * c)
              = (a * (Real.exp (-Psi * r) * Real.exp (-q * r)) +
                  Phi * Real.exp (-Psi * r)) * c := by ring
            _ = _ := by rw [h1]]
    have h0t := hmono ⟨le_rfl, hT⟩ ht ht.1
    have hG0 : G 0 = 0 := by simp [G, I]
    have hGt_le : G t ≤ H t - H 0 := by linarith
    have hIt_eq : I t = Real.exp (Psi * t) * G t := by
      dsimp only [G]
      rw [← mul_assoc, ← Real.exp_add, show Psi * t + -Psi * t = 0 by ring, Real.exp_zero, one_mul]
    have hut_le :
        u t ≤ (a * Real.exp (-q * t) + Phi) * c +
          Psi * (Real.exp (Psi * t) * (H t - H 0)) := by
      have h1 := hstep t ht
      rw [← hI_eq_Ioo t ht, hIt_eq] at h1
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos (Psi * t)).le) hPsi_pos.le]
    refine (mul_le_mul_of_nonneg_left hut_le (Real.exp_pos (q * t)).le).trans_eq ?_
    dsimp only [H]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have he1 : Real.exp (Psi * t) * Real.exp (-(Psi + q) * t) = Real.exp (-q * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (Psi * t) * Real.exp (-Psi * t) = 1 := by
      rw [← Real.exp_add, show Psi * t + -Psi * t = 0 by ring, Real.exp_zero]
    have he3 : Real.exp (q * t) * Real.exp (-q * t) = 1 := by
      rw [← Real.exp_add, show q * t + -q * t = 0 by ring, Real.exp_zero]
    have he4 : Real.exp (q * t) * Real.exp (Psi * t) = Real.exp ((Psi + q) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstep1 : Real.exp (Psi * t) *
        ((-a / (Psi + q) * Real.exp (-(Psi + q) * t) - Phi / Psi * Real.exp (-Psi * t)) * c -
          (-a / (Psi + q) - Phi / Psi) * c) =
        (-a / (Psi + q) * Real.exp (-q * t) - Phi / Psi +
          (a / (Psi + q) + Phi / Psi) * Real.exp (Psi * t)) * c := by
      calc Real.exp (Psi * t) *
              ((-a / (Psi + q) * Real.exp (-(Psi + q) * t) - Phi / Psi * Real.exp (-Psi * t)) * c -
                (-a / (Psi + q) - Phi / Psi) * c)
          = (-a / (Psi + q) * (Real.exp (Psi * t) * Real.exp (-(Psi + q) * t)) -
              Phi / Psi * (Real.exp (Psi * t) * Real.exp (-Psi * t)) +
              (a / (Psi + q) + Phi / Psi) * Real.exp (Psi * t)) * c := by ring
        _ = _ := by rw [he1, he2, mul_one]
    rw [hstep1]
    have hstep2 : Real.exp (q * t) * ((a * Real.exp (-q * t) + Phi) * c +
        Psi * ((-a / (Psi + q) * Real.exp (-q * t) - Phi / Psi +
          (a / (Psi + q) + Phi / Psi) * Real.exp (Psi * t)) * c)) =
        (a + Phi * Real.exp (q * t) +
          Psi * (-a / (Psi + q) - Phi / Psi * Real.exp (q * t) +
            (a / (Psi + q) + Phi / Psi) * Real.exp ((Psi + q) * t))) * c := by
      calc Real.exp (q * t) * ((a * Real.exp (-q * t) + Phi) * c +
              Psi * ((-a / (Psi + q) * Real.exp (-q * t) - Phi / Psi +
                (a / (Psi + q) + Phi / Psi) * Real.exp (Psi * t)) * c))
          = (a * (Real.exp (q * t) * Real.exp (-q * t)) + Phi * Real.exp (q * t) +
              Psi * (-a / (Psi + q) * (Real.exp (q * t) * Real.exp (-q * t)) -
                Phi / Psi * Real.exp (q * t) +
                (a / (Psi + q) + Phi / Psi) * (Real.exp (q * t) * Real.exp (Psi * t)))) * c := by
            ring
        _ = _ := by rw [he3, he4, mul_one, mul_one]
    rw [hstep2, add_comm q Psi]
    field_simp [hPsi_pos.ne', hPsiq_pos.ne']
    ring

/-- Hölder-Gamma upper bound on the Riemann–Liouville fractional integral of a nonnegative
continuous function $\varphi$ on $[0, r]$. -/
private lemma riemannLiouvilleIntegral_le_delayDepV_mul_exp_mul_rpow {α r : ℝ} {φ : ℝ → ℝ}
    (hα : 0 < α) (hr : 0 ≤ r) (hφ_cont : ContinuousOn φ (Icc 0 r))
    (hφ_nn : ∀ s ∈ Icc 0 r, 0 ≤ φ s) :
    MeasureTheory.riemannLiouvilleIntegral α 0 φ r ≤
      delayDepV α * Real.exp r / Real.Gamma α *
        (∫ s in Ioo 0 r, Real.exp (-holderExpQ α * s) * φ s ^ holderExpQ α) ^
          (1 / holderExpQ α) := by
  have hg_gt : 1 < holderExpG α := holderExpG_gt_one hα
  have hq_gt : 1 < holderExpQ α := holderExpQ_gt_one hα
  have hg : 0 < holderExpG α := zero_lt_one.trans hg_gt
  have hq : 0 < holderExpQ α := zero_lt_one.trans hq_gt
  let h : ℝ → ℝ := fun s ↦ (r - s) ^ (α - 1) * Real.exp s
  let k : ℝ → ℝ := fun s ↦ Real.exp (-s) * φ s
  have hh_nn : ∀ s ∈ Ioo 0 r, 0 ≤ h s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.exp_pos _).le
  have hk_nn : ∀ s ∈ Ioo 0 r, 0 ≤ k s := fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (hφ_nn s (Ioo_subset_Icc_self hs))
  have hh_pow_eq : EqOn (fun s ↦ h s ^ holderExpG α)
      (fun s ↦ (r - s) ^ (holderExpG α * (α - 1)) * Real.exp (holderExpG α * s)) (Ioo 0 r) := by
    intro s hs; dsimp only [h]
    rw [Real.mul_rpow (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.exp_pos _).le,
      ← Real.rpow_mul (sub_pos.mpr hs.2).le, ← Real.exp_mul, mul_comm (α - 1), mul_comm s]
  have hk_pow_eq : EqOn (fun s ↦ k s ^ holderExpQ α)
      (fun s ↦ Real.exp (-holderExpQ α * s) * φ s ^ holderExpQ α) (Ioo 0 r) := by
    intro s hs; dsimp only [k]
    rw [Real.mul_rpow (Real.exp_pos _).le (hφ_nn s (Ioo_subset_Icc_self hs)),
      ← Real.exp_mul, show -s * holderExpQ α = -holderExpQ α * s by ring]
  have hh_int : IntegrableOn (fun s ↦ h s ^ holderExpG α) (Ioo 0 r) :=
    (integrableOn_Ioo_sub_rpow_mul_exp hα).congr_fun hh_pow_eq.symm measurableSet_Ioo
  have hk_cont : ContinuousOn (fun s ↦ Real.exp (-holderExpQ α * s) * φ s ^ holderExpQ α)
      (Icc 0 r) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hφ_cont.rpow_const fun _ _ ↦ Or.inr hq.le)
  have hk_int : IntegrableOn (fun s ↦ k s ^ holderExpQ α) (Ioo 0 r) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mp
      (hk_cont.intervalIntegrable_of_Icc hr)).congr_fun hk_pow_eq.symm measurableSet_Ioo
  have hholder := setIntegral_Ioo_mul_le_rpow_mul_rpow hg_gt hq_gt
    (one_div_holderExpG_add_one_div_holderExpQ hα) hh_nn hk_nn hh_int hk_int
  have hlhs_eq : MeasureTheory.riemannLiouvilleIntegral α 0 φ r =
      (1 / Real.Gamma α) * ∫ s in Ioo 0 r, h s * k s := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [h, k]; rw [smul_eq_mul]
    have hexp_cancel : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (r - s) ^ (α - 1) / Real.Gamma α * φ s
        = 1 / Real.Gamma α * ((r - s) ^ (α - 1) * (Real.exp s * Real.exp (-s)) * φ s) := by
          rw [hexp_cancel, mul_one]; ring
      _ = 1 / Real.Gamma α * ((r - s) ^ (α - 1) * Real.exp s * (Real.exp (-s) * φ s)) := by ring
  have hker_eq : (∫ s in Ioo 0 r, h s ^ holderExpG α) =
      ∫ s in Ioo 0 r, (r - s) ^ (holderExpG α * (α - 1)) * Real.exp (holderExpG α * s) :=
    setIntegral_congr_fun measurableSet_Ioo hh_pow_eq
  have hk_eq : (∫ s in Ioo 0 r, k s ^ holderExpQ α) =
      ∫ s in Ioo 0 r, Real.exp (-holderExpQ α * s) * φ s ^ holderExpQ α :=
    setIntegral_congr_fun measurableSet_Ioo hk_pow_eq
  have hker_nn : 0 ≤ ∫ s in Ioo 0 r, h s ^ holderExpG α :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg (hh_nn s hs) _
  have hker_rpow_le : (∫ s in Ioo 0 r, h s ^ holderExpG α) ^ (1 / holderExpG α) ≤
      delayDepV α * Real.exp r := by
    have hbnd := setIntegral_Ioo_sub_rpow_mul_exp_le hα hr
    rw [← hker_eq] at hbnd
    refine (Real.rpow_le_rpow hker_nn hbnd (one_div_nonneg.mpr hg.le)).trans_eq ?_
    have hG_sq : 0 < Real.Gamma (α ^ 2) := Real.Gamma_pos_of_pos (sq_pos_of_pos hα)
    rw [mul_div_right_comm,
      Real.mul_rpow (div_pos hG_sq (Real.rpow_pos_of_pos hg _)).le (Real.exp_pos _).le,
      ← delayDepV_def, ← Real.exp_mul,
      show holderExpG α * r * (1 / holderExpG α) = r by field_simp [hg.ne']]
  have hk_int_nn : 0 ≤ (∫ s in Ioo 0 r, k s ^ holderExpQ α) ^ (1 / holderExpQ α) :=
    Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      Real.rpow_nonneg (hk_nn s hs) _) _
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [hlhs_eq]
  calc (1 / Real.Gamma α) * ∫ s in Ioo 0 r, h s * k s
      ≤ (1 / Real.Gamma α) *
          ((delayDepV α * Real.exp r) *
            (∫ s in Ioo 0 r, k s ^ holderExpQ α) ^ (1 / holderExpQ α)) :=
        mul_le_mul_of_nonneg_left
          (hholder.trans (mul_le_mul_of_nonneg_right hker_rpow_le hk_int_nn)) (by positivity)
    _ = delayDepV α * Real.exp r / Real.Gamma α *
          (∫ s in Ioo 0 r, Real.exp (-holderExpQ α * s) * φ s ^ holderExpQ α) ^
            (1 / holderExpQ α) := by rw [hk_eq]; ring

section ShiftedDelay

variable {E : Type*} [NormedAddCommGroup E]

/-- Shifted-delay integral estimate splitting $[-\tau, r]$ into the history window $[-\tau, 0]$ and
the active trajectory window $[0, r]$. -/
private lemma setIntegral_Ioo_exp_mul_norm_sub_rpow_le {τ T q r : ℝ}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hτ : 0 ≤ τ) (hq : 0 < q) (hr : r ∈ Icc 0 T)
    (hy_cont : ContinuousOn y (Icc (-τ) T))
    (hy_hist : ∀ t (ht : t ∈ Icc (-τ) 0), y t = ω ⟨t, ht⟩) :
    (∫ s in Ioo 0 r, Real.exp (-q * s) * ‖y (s - τ)‖ ^ q) ≤
      Real.exp (-q * τ) * (∫ u in Ioo 0 r, Real.exp (-q * u) * ‖y u‖ ^ q) +
        (1 - Real.exp (-τ * q)) / q * ‖ω‖ ^ q := by
  let w : ℝ → ℝ := fun u ↦ Real.exp (-q * (u + τ)) * ‖y u‖ ^ q
  have hw_cont : ContinuousOn w (Icc (-τ) T) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.add continuous_const))).continuousOn).mul
      (hy_cont.norm.rpow_const fun _ _ ↦ Or.inr hq.le)
  have hw_nn : ∀ u, 0 ≤ w u := fun u ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hshift :
      (∫ s in Ioo 0 r, Real.exp (-q * s) * ‖y (s - τ)‖ ^ q) = ∫ u in (-τ)..(r - τ), w u := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1]
    have hcomp := intervalIntegral.integral_comp_sub_right w τ (a := 0) (b := r)
    simp only [zero_sub] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [w]; rw [sub_add_cancel]
  rw [hshift]
  have hw_int_a : IntervalIntegrable w volume (-τ) (r - τ) :=
    (hw_cont.mono (Icc_subset_Icc_right (by linarith [hr.2]))).intervalIntegrable_of_Icc
      (by linarith [hr.1])
  have hw_int_b : IntervalIntegrable w volume (r - τ) r :=
    (hw_cont.mono (Icc_subset_Icc (by linarith [hr.1]) hr.2)).intervalIntegrable_of_Icc
      (by linarith)
  have hle_full : (∫ u in (-τ)..(r - τ), w u) ≤ ∫ u in (-τ)..r, w u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hw_int_a hw_int_b]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (by linarith : r - τ ≤ r)
      fun u _ ↦ hw_nn u]
  have hw_int_hist : IntervalIntegrable w volume (-τ) 0 :=
    (hw_cont.mono (Icc_subset_Icc_right (hr.1.trans hr.2))).intervalIntegrable_of_Icc (by linarith)
  have hw_int_pos : IntervalIntegrable w volume 0 r :=
    (hw_cont.mono (Icc_subset_Icc (by linarith) hr.2)).intervalIntegrable_of_Icc hr.1
  have hsplit : (∫ u in (-τ)..r, w u) = (∫ u in (-τ)..0, w u) + ∫ u in (0 : ℝ)..r, w u :=
    (intervalIntegral.integral_add_adjacent_intervals hw_int_hist hw_int_pos).symm
  have hpos_eq :
      (∫ u in (0 : ℝ)..r, w u) =
        Real.exp (-q * τ) * ∫ u in Ioo 0 r, Real.exp (-q * u) * ‖y u‖ ^ q := by
    have hfactor : ∀ u, w u = Real.exp (-q * τ) * (Real.exp (-q * u) * ‖y u‖ ^ q) := fun u ↦ by
      dsimp only [w]
      have he : Real.exp (-q * (u + τ)) = Real.exp (-q * τ) * Real.exp (-q * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he, mul_assoc]
    simp_rw [hfactor, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
  have hhist_le : (∫ u in (-τ)..0, w u) ≤ (1 - Real.exp (-τ * q)) / q * ‖ω‖ ^ q := by
    have hexp_int : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-q * (u + τ)) * ‖ω‖ ^ q)
        volume (-τ) 0 :=
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.add continuous_const))).mul continuous_const).intervalIntegrable _ _)
    have hmono := intervalIntegral.integral_mono_on (by linarith : -τ ≤ 0) hw_int_hist hexp_int
      fun u hu ↦ by
        dsimp only [w]; rw [hy_hist u hu]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (norm_history_apply_le ω ⟨u, hu⟩) hq.le)
          (Real.exp_pos _).le
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_mul_const]; congr 1
    let F : ℝ → ℝ := fun u ↦ -Real.exp (-q * (u + τ)) / q
    have hF_deriv : ∀ u ∈ uIcc (-τ) 0, HasDerivAt F (Real.exp (-q * (u + τ))) u := fun u _ ↦ by
      have hd : HasDerivAt (fun s ↦ Real.exp (-q * (s + τ)))
          (Real.exp (-q * (u + τ)) * (-q)) u := by
        simpa [mul_one] using (((hasDerivAt_id u).add_const τ).const_mul (-q)).exp
      exact (hd.neg.div_const q).congr_deriv (by field_simp [hq.ne'])
    have hcont_int : Continuous fun u : ℝ ↦ Real.exp (-q * (u + τ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.add continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_int.intervalIntegrable _ _)]
    dsimp only [F]
    simp only [zero_add, neg_add_cancel, mul_zero, Real.exp_zero]
    rw [show -q * τ = -τ * q by ring]; ring
  linarith

end ShiftedDelay

section NormedTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Volterra-Jensen-Hölder integral inequality for
$u(r) = \mathrm{e}^{-q r}\|y(r)\|^q$ on $[0, T]$. -/
private lemma exp_neg_mul_norm_rpow_le_add_setIntegral_Ioo
    {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy : IsMildSolution α ρ τ T A B f ω y)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    Real.exp (-holderExpQ α * r) * ‖y r‖ ^ holderExpQ α ≤
      ((3 : ℝ) ^ (1 / α) * Real.exp (-holderExpQ α * r) + delayDepPhi α τ ‖B‖ Lf) *
        ‖ω‖ ^ holderExpQ α +
      delayDepPsi α τ ‖A‖ ‖B‖ Lf *
        ∫ s in Ioo 0 r, Real.exp (-holderExpQ α * s) * ‖y s‖ ^ holderExpQ α := by
  obtain ⟨hy_cont, hy_hist, _⟩ := isMildSolution_iff.mp hy
  have hq_gt : 1 < holderExpQ α := holderExpQ_gt_one hα
  have hq : 0 < holderExpQ α := zero_lt_one.trans hq_gt
  have hV : 0 < delayDepV α := delayDepV_pos hα
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let z₀ : Icc (-τ) 0 := ⟨0, ⟨by linarith, le_rfl⟩⟩
  have hyr_eq := hy.eq_exp_smul_riemannLiouvilleIntegral hτ hr
  rw [← smul_add] at hyr_eq
  have hyr_norm : ‖y r‖ ≤
      ‖ω z₀‖ + ‖MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) r‖ := by
    rw [hyr_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-ρ * r) *
            ‖ω z₀ + MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) r‖
        ≤ 1 * ‖ω z₀ + MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) r‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
            (norm_nonneg _)
      _ ≤ ‖ω z₀‖ + ‖MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) r‖ := by
          rw [one_mul]; exact norm_add_le _ _
  let g₁ : ℝ → ℝ := fun s ↦ ‖y s‖
  let g₂ : ℝ → ℝ := fun s ↦ ‖y (s - τ)‖
  have hg₁_cont : ContinuousOn g₁ (Icc 0 r) :=
    hy_cont.norm.mono (Icc_subset_Icc (by linarith) hr.2)
  have hg₂_cont : ContinuousOn g₂ (Icc 0 r) :=
    (hy_cont.comp (f := fun s : ℝ ↦ s - τ) (continuous_id.sub continuous_const).continuousOn
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩).norm
  have hrl_le :
      ‖MeasureTheory.riemannLiouvilleIntegral α 0 (tfsForcing A B f τ y) r‖ ≤
        (‖A‖ + Lf) * MeasureTheory.riemannLiouvilleIntegral α 0 g₁ r +
          (‖B‖ + Lf) * MeasureTheory.riemannLiouvilleIntegral α 0 g₂ r := by
    have hF_int : MeasureTheory.TemperedRLIntegrable α 0 0 (tfsForcing A B f τ y) r :=
      MeasureTheory.ContinuousOn.temperedRLIntegrable hα
        ((continuousOn_tfsForcing hτ hf hy_cont).mono (Icc_subset_Icc_right hr.2))
    have hmaj_int : MeasureTheory.TemperedRLIntegrable α 0 0
        (((‖A‖ + Lf) • g₁) + ((‖B‖ + Lf) • g₂)) r :=
      MeasureTheory.ContinuousOn.temperedRLIntegrable hα
        ((hg₁_cont.const_smul (‖A‖ + Lf)).add (hg₂_cont.const_smul (‖B‖ + Lf)))
    have hbnd := (MeasureTheory.norm_temperedRLIntegral_le hα hF_int).trans
      (setIntegral_mono_on (MeasureTheory.temperedRLIntegrable_iff.mp (hF_int.norm hα))
        (MeasureTheory.temperedRLIntegrable_iff.mp hmaj_int) measurableSet_Ioo fun s hs ↦ by
          have hker_nn : 0 ≤ Real.exp (-0 * (r - s)) * (r - s) ^ (α - 1) / Real.Gamma α := by
            have hts : 0 < r - s := sub_pos.mpr hs.2
            positivity
          simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using
            mul_le_mul_of_nonneg_left
              (norm_tfsForcing_le hlip hf0 y ⟨hs.1.le, hs.2.le.trans hr.2⟩) hker_nn)
    rw [MeasureTheory.temperedRLIntegral_zero_rho,
      ← MeasureTheory.temperedRLIntegral_def, MeasureTheory.temperedRLIntegral_zero_rho,
      MeasureTheory.riemannLiouvilleIntegral_add
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
          (hg₁_cont.const_smul (‖A‖ + Lf)))
        (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
          (hg₂_cont.const_smul (‖B‖ + Lf))),
      MeasureTheory.riemannLiouvilleIntegral_const_smul,
      MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul, smul_eq_mul] at hbnd
    exact hbnd
  let I₁ : ℝ := ∫ s in Ioo 0 r, Real.exp (-holderExpQ α * s) * ‖y s‖ ^ holderExpQ α
  let I₂ : ℝ := ∫ s in Ioo 0 r, Real.exp (-holderExpQ α * s) * ‖y (s - τ)‖ ^ holderExpQ α
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  let m₂ : ℝ := (‖A‖ + Lf) * (delayDepV α * Real.exp r / Real.Gamma α * I₁ ^ (1 / holderExpQ α))
  let m₃ : ℝ := (‖B‖ + Lf) * (delayDepV α * Real.exp r / Real.Gamma α * I₂ ^ (1 / holderExpQ α))
  have hyr_le_sum : ‖y r‖ ≤ ‖ω‖ + m₂ + m₃ := by
    have hm₁ := norm_history_zero_le hτ ω
    have hm₂ := mul_le_mul_of_nonneg_left
      (riemannLiouvilleIntegral_le_delayDepV_mul_exp_mul_rpow hα hr.1 hg₁_cont
        fun _ _ ↦ norm_nonneg _) (by positivity : 0 ≤ ‖A‖ + Lf)
    have hm₃ := mul_le_mul_of_nonneg_left
      (riemannLiouvilleIntegral_le_delayDepV_mul_exp_mul_rpow hα hr.1 hg₂_cont
        fun _ _ ↦ norm_nonneg _) (by positivity : 0 ≤ ‖B‖ + Lf)
    linarith
  have hjensen : ‖y r‖ ^ holderExpQ α ≤
      (3 : ℝ) ^ (1 / α) * (‖ω‖ ^ holderExpQ α + m₂ ^ holderExpQ α + m₃ ^ holderExpQ α) := by
    calc ‖y r‖ ^ holderExpQ α
        ≤ (‖ω‖ + m₂ + m₃) ^ holderExpQ α := Real.rpow_le_rpow (norm_nonneg _) hyr_le_sum hq.le
      _ ≤ (3 : ℝ) ^ (holderExpQ α - 1) *
            (‖ω‖ ^ holderExpQ α + m₂ ^ holderExpQ α + m₃ ^ holderExpQ α) :=
          rpow_add_three_le (norm_nonneg ω) (by dsimp only [m₂]; positivity)
            (by dsimp only [m₃]; positivity) hq_gt.le
      _ = _ := by rw [holderExpQ_sub_one]
  have hterm_pow : ∀ (c Ival : ℝ), 0 ≤ c → 0 ≤ Ival →
      (c * (delayDepV α * Real.exp r / Real.Gamma α * Ival ^ (1 / holderExpQ α))) ^ holderExpQ α =
        c ^ holderExpQ α * delayDepV α ^ holderExpQ α / Real.Gamma α ^ holderExpQ α *
          Real.exp (holderExpQ α * r) * Ival := by
    intro c Ival hc hIval
    rw [Real.mul_rpow hc (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hIval _),
      Real.div_rpow (by positivity) hG.le, Real.mul_rpow hV.le (Real.exp_pos _).le,
      ← Real.exp_mul, mul_comm r (holderExpQ α), ← Real.rpow_mul hIval,
      one_div_mul_cancel hq.ne', Real.rpow_one]
    ring
  have hm₂_pow := hterm_pow (‖A‖ + Lf) I₁ (by positivity) hI₁_nn
  have hm₃_pow := hterm_pow (‖B‖ + Lf) I₂ (by positivity) hI₂_nn
  have hdel_le : I₂ ≤ Real.exp (-holderExpQ α * τ) * I₁ +
      (1 - Real.exp (-τ * holderExpQ α)) / holderExpQ α * ‖ω‖ ^ holderExpQ α :=
    setIntegral_Ioo_exp_mul_norm_sub_rpow_le hτ hq hr hy_cont hy_hist
  have hyr_rpow_le : ‖y r‖ ^ holderExpQ α ≤
      (3 : ℝ) ^ (1 / α) * ‖ω‖ ^ holderExpQ α +
        Real.exp (holderExpQ α * r) * delayDepPhi α τ ‖B‖ Lf * ‖ω‖ ^ holderExpQ α +
        Real.exp (holderExpQ α * r) * delayDepPsi α τ ‖A‖ ‖B‖ Lf * I₁ := by
    have hm₃_bound : m₃ ^ holderExpQ α ≤
        (‖B‖ + Lf) ^ holderExpQ α * delayDepV α ^ holderExpQ α / Real.Gamma α ^ holderExpQ α *
          Real.exp (holderExpQ α * r) *
          (Real.exp (-holderExpQ α * τ) * I₁ +
            (1 - Real.exp (-τ * holderExpQ α)) / holderExpQ α * ‖ω‖ ^ holderExpQ α) := by
      dsimp only [m₃]; rw [hm₃_pow]; exact mul_le_mul_of_nonneg_left hdel_le (by positivity)
    refine (hjensen.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl hm₂_pow.le) hm₃_bound) (by positivity))).trans_eq ?_
    simp only [delayDepPsi_def, delayDepPhi_def, div_eq_mul_inv, mul_inv]
    ring
  refine (mul_le_mul_of_nonneg_left hyr_rpow_le (Real.exp_pos (-holderExpQ α * r)).le).trans_eq ?_
  have hexp_cancel : Real.exp (-holderExpQ α * r) * Real.exp (holderExpQ α * r) = 1 := by
    rw [← Real.exp_add, show -holderExpQ α * r + holderExpQ α * r = 0 by ring, Real.exp_zero]
  calc Real.exp (-holderExpQ α * r) *
          ((3 : ℝ) ^ (1 / α) * ‖ω‖ ^ holderExpQ α +
            Real.exp (holderExpQ α * r) * delayDepPhi α τ ‖B‖ Lf * ‖ω‖ ^ holderExpQ α +
            Real.exp (holderExpQ α * r) * delayDepPsi α τ ‖A‖ ‖B‖ Lf * I₁)
      = ((3 : ℝ) ^ (1 / α) * Real.exp (-holderExpQ α * r) +
            (Real.exp (-holderExpQ α * r) * Real.exp (holderExpQ α * r)) *
              delayDepPhi α τ ‖B‖ Lf) * ‖ω‖ ^ holderExpQ α +
          (Real.exp (-holderExpQ α * r) * Real.exp (holderExpQ α * r)) *
            delayDepPsi α τ ‖A‖ ‖B‖ Lf * I₁ := by ring
    _ = _ := by rw [hexp_cancel, one_mul, one_mul]

/-- **Delay-dependent trajectory $q$-th power bound**: on any real normed space $E$, for
$\alpha > 0$, $\rho, \tau, L_f \ge 0$, continuous $f$ with $f(t, 0, 0) = 0$ satisfying
`IsTrajectoryLipschitz τ T Lf f`, and any mild solution $y$ with initial history $\omega$, every
$t \in [0, T]$ satisfies
$\|y(t)\|^{q(\alpha)} \le \mathrm{delayDepBound}(\alpha, \tau, \|A\|, \|B\|, L_f, t)^{q(\alpha)}\,
\|\omega\|^{q(\alpha)}$. -/
theorem norm_rpow_le_delayDepBound_rpow_mul_norm_history
    {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy : IsMildSolution α ρ τ T A B f ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ ^ holderExpQ α ≤
      delayDepBound α τ ‖A‖ ‖B‖ Lf t ^ holderExpQ α * ‖ω‖ ^ holderExpQ α := by
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hy0_cont : ContinuousOn y (Icc 0 T) :=
    (isMildSolution_iff.mp hy).1.mono (Icc_subset_Icc_left (by linarith))
  let u : ℝ → ℝ := fun s ↦ Real.exp (-holderExpQ α * s) * ‖y s‖ ^ holderExpQ α
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hy0_cont.norm.rpow_const fun _ _ ↦ Or.inr hq.le)
  have hgronwall := exp_mul_le_of_le_add_setIntegral_Ioo hq
    (delayDepPsi_nonneg hα (norm_nonneg A) (norm_nonneg B) hLf) hu_cont
    (fun _ hr ↦ exp_neg_mul_norm_rpow_le_add_setIntegral_Ioo hα hρ hτ hLf hf hf0 hlip hy hr) t ht
  have hlhs_cancel : Real.exp (holderExpQ α * t) * u t = ‖y t‖ ^ holderExpQ α := by
    dsimp only [u]
    rw [← mul_assoc, ← Real.exp_add,
      show holderExpQ α * t + -holderExpQ α * t = 0 by ring, Real.exp_zero, one_mul]
  rwa [hlhs_cancel,
    ← delayDepBound_rpow_holderExpQ hα hτ (norm_nonneg A) (norm_nonneg B) hLf t] at hgronwall

/-- **Delay-dependent trajectory norm bound**: on any real normed space $E$, for $\alpha > 0$,
$\rho, \tau, L_f \ge 0$, continuous $f$ with $f(t, 0, 0) = 0$ satisfying
`IsTrajectoryLipschitz τ T Lf f`, and any mild solution $y$ with initial history $\omega$, every
$t \in [0, T]$ satisfies
$\|y(t)\| \le \mathrm{delayDepBound}(\alpha, \tau, \|A\|, \|B\|, L_f, t)\,\|\omega\|$. -/
theorem norm_le_delayDepBound_mul_norm_history
    {α ρ τ T Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    {ω : C(Icc (-τ) 0, E)} {y : ℝ → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hy : IsMildSolution α ρ τ T A B f ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t‖ ≤ delayDepBound α τ ‖A‖ ‖B‖ Lf t * ‖ω‖ := by
  have hq : 0 < holderExpQ α := zero_lt_one.trans (holderExpQ_gt_one hα)
  have hb_pos : 0 < delayDepBound α τ ‖A‖ ‖B‖ Lf t :=
    delayDepBound_pos hα hτ (norm_nonneg A) (norm_nonneg B) hLf t
  have hrpow := norm_rpow_le_delayDepBound_rpow_mul_norm_history hα hρ hτ hLf hf hf0 hlip hy ht
  rw [← Real.mul_rpow hb_pos.le (norm_nonneg ω)] at hrpow
  have hinv := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow
    (one_div_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (mul_nonneg hb_pos.le (norm_nonneg _)),
    mul_one_div_cancel hq.ne', Real.rpow_one, Real.rpow_one] at hinv

end NormedTrajectory

end TrajectoryEstimate

/-! ### 3. Main Delay-Dependent Finite-Time Stability Criteria -/

section FiniteTimeStability

/-- Any threshold pair $(\xi, \varepsilon)$ satisfying the delay-dependent envelope bound on a
nonempty interval $[0, T]$ with $\xi > 0$ automatically satisfies $\xi < \varepsilon$ (and hence
$\xi \le \varepsilon$ and $0 < \varepsilon$). -/
theorem xi_lt_eps_of_delayDepBound_le {α τ T ξ ε μA μB Lf : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hξ : 0 < ξ)
    (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf)
    (hcnd : ∀ t ∈ Icc 0 T, delayDepBound α τ μA μB Lf t ≤ ε / ξ) :
    ξ < ε := by
  have h0 : 1 < ε / ξ :=
    (one_lt_delayDepBound_zero hα hτ hμA hμB hLf).trans_le (hcnd 0 ⟨le_rfl, hT⟩)
  rwa [one_lt_div hξ] at h0

/-- **Delay-dependent finite-time stability criterion on general real normed spaces**: if
$\alpha > 0$, $\rho, \tau, L_f \ge 0$, $\xi > 0$, $f$ is continuous on $[0, T] \times E \times E$
with $f(t, 0, 0) = 0$ and satisfies `IsTrajectoryLipschitz τ T Lf f`, and
`delayDepBound α τ ‖A‖ ‖B‖ Lf t ≤ ε / ξ` holds for all $t \in [0, T]$, then the delayed tempered
fractional system is finite-time stable with respect to $(\xi, \varepsilon, [0, T])$. -/
theorem isFiniteTimeStable_of_delayDepBound_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α ρ τ T ξ ε Lf : ℝ} {A B : E →L[ℝ] E} {f : ℝ → E → E → E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn (fun p : ℝ × E × E ↦ f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T, delayDepBound α τ ‖A‖ ‖B‖ Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε A B f := by
  rw [isFiniteTimeStable_iff]
  intro ω hω y hy t ht
  have hb_pos : 0 < delayDepBound α τ ‖A‖ ‖B‖ Lf t :=
    delayDepBound_pos hα hτ (norm_nonneg A) (norm_nonneg B) hLf t
  calc ‖y t‖
      ≤ delayDepBound α τ ‖A‖ ‖B‖ Lf t * ‖ω‖ :=
        norm_le_delayDepBound_mul_norm_history hα hρ hτ hLf hf hf0 hlip hy ht
    _ < delayDepBound α τ ‖A‖ ‖B‖ Lf t * ξ := mul_lt_mul_of_pos_left hω hb_pos
    _ ≤ (ε / ξ) * ξ := mul_le_mul_of_nonneg_right (hcnd t ht) hξ.le
    _ = ε := div_mul_cancel₀ ε hξ.ne'

/-- **Euclidean largest-singular-value delay-dependent finite-time stability criterion**: on
`EuclideanSpace ℝ (Fin n)`, the envelope bound formulated with the largest singular values
`(Matrix.toEuclideanLin A).singularValues 0` and `(Matrix.toEuclideanLin B).singularValues 0`
ensures finite-time stability of `(euclideanMatrixCLM A, euclideanMatrixCLM B, f)`. -/
theorem isFiniteTimeStable_euclidean_of_delayDepBound_le {n : ℕ}
    {α ρ τ T ξ ε Lf : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayDepBound α τ ((Matrix.toEuclideanLin A).singularValues 0)
        ((Matrix.toEuclideanLin B).singularValues 0) Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (euclideanMatrixCLM A) (euclideanMatrixCLM B) f := by
  refine isFiniteTimeStable_of_delayDepBound_le hα hρ hτ hξ hLf hf hf0 hlip ?_
  rwa [norm_euclideanMatrixCLM_eq_singularValues_zero,
    norm_euclideanMatrixCLM_eq_singularValues_zero]

/-- **Maximum-norm delay-dependent finite-time stability criterion**: on `Fin n → ℝ` equipped with
the coordinate maximum norm, the envelope bound formulated with the induced operator norms
`‖maxNormMatrixCLM A‖` and `‖maxNormMatrixCLM B‖` ensures finite-time stability of
`(maxNormMatrixCLM A, maxNormMatrixCLM B, f)`. -/
theorem isFiniteTimeStable_maxNorm_of_delayDepBound_le {n : ℕ}
    {α ρ τ T ξ ε Lf : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ) (hLf : 0 ≤ Lf)
    (hf : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayDepBound α τ ‖maxNormMatrixCLM A‖ ‖maxNormMatrixCLM B‖ Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) f :=
  isFiniteTimeStable_of_delayDepBound_le hα hρ hτ hξ hLf hf hf0 hlip hcnd

/-- **Maximum-norm row-sum delay-dependent finite-time stability criterion**: if every absolute row
sum of $A$ (resp. $B$) is bounded by $\mu_A \ge 0$ (resp. $\mu_B \ge 0$) and
`delayDepBound α τ μA μB Lf t ≤ ε / ξ` holds on $[0, T]$, then
`(maxNormMatrixCLM A, maxNormMatrixCLM B, f)` is finite-time stable in the maximum norm. -/
theorem isFiniteTimeStable_maxNorm_of_row_sum_delayDepBound_le {n : ℕ}
    {α ρ τ T ξ ε μA μB Lf : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ)
    (hμA : 0 ≤ μA) (hμB : 0 ≤ μB) (hLf : 0 ≤ Lf)
    (hrowA : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ μA)
    (hrowB : ∀ i : Fin n, ∑ j : Fin n, |B i j| ≤ μB)
    (hf : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
      (Icc 0 T ×ˢ univ ×ˢ univ))
    (hf0 : ∀ t ∈ Icc 0 T, f t 0 0 = 0)
    (hlip : IsTrajectoryLipschitz τ T Lf f)
    (hcnd : ∀ t ∈ Icc 0 T, delayDepBound α τ μA μB Lf t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) f := by
  refine isFiniteTimeStable_maxNorm_of_delayDepBound_le hα hρ hτ hξ hLf hf hf0 hlip fun t ht ↦ ?_
  exact (delayDepBound_mono_opNorm hα hτ hLf ht.1 (norm_nonneg _)
    (norm_maxNormMatrixCLM_le_of_row_sum_le A hμA hrowA) (norm_nonneg _)
    (norm_maxNormMatrixCLM_le_of_row_sum_le B hμB hrowB)).trans (hcnd t ht)

/-- **Homogeneous delay-dependent finite-time stability criterion** on a general real normed space
$E$: when $f = 0$, the condition `delayDepBound α τ ‖A‖ ‖B‖ 0 t ≤ ε / ξ` on $[0, T]$ ensures
`IsFiniteTimeStable α ρ τ T ξ ε A B 0`. -/
theorem isFiniteTimeStable_homogeneous_of_delayDepBound_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α ρ τ T ξ ε : ℝ} {A B : E →L[ℝ] E}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T, delayDepBound α τ ‖A‖ ‖B‖ 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε A B 0 :=
  isFiniteTimeStable_of_delayDepBound_le hα hρ hτ hξ le_rfl continuousOn_const
    (fun _ _ ↦ rfl) (isTrajectoryLipschitz_zero le_rfl) hcnd

/-- **Homogeneous Euclidean largest-singular-value delay-dependent finite-time stability
criterion** on `EuclideanSpace ℝ (Fin n)`. -/
theorem isFiniteTimeStable_homogeneous_euclidean_of_delayDepBound_le {n : ℕ}
    {α ρ τ T ξ ε : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayDepBound α τ ((Matrix.toEuclideanLin A).singularValues 0)
        ((Matrix.toEuclideanLin B).singularValues 0) 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (euclideanMatrixCLM A) (euclideanMatrixCLM B) 0 := by
  refine isFiniteTimeStable_homogeneous_of_delayDepBound_le hα hρ hτ hξ ?_
  rwa [norm_euclideanMatrixCLM_eq_singularValues_zero,
    norm_euclideanMatrixCLM_eq_singularValues_zero]

/-- **Homogeneous maximum-norm delay-dependent finite-time stability criterion** on `Fin n → ℝ`. -/
theorem isFiniteTimeStable_homogeneous_maxNorm_of_delayDepBound_le {n : ℕ}
    {α ρ τ T ξ ε : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hξ : 0 < ξ)
    (hcnd : ∀ t ∈ Icc 0 T,
      delayDepBound α τ ‖maxNormMatrixCLM A‖ ‖maxNormMatrixCLM B‖ 0 t ≤ ε / ξ) :
    IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) 0 :=
  isFiniteTimeStable_homogeneous_of_delayDepBound_le hα hρ hτ hξ hcnd

end FiniteTimeStability

/-! ### 4. Counterexamples to Unscaled Largest Singular Values in Maximum Norm -/

section Counterexamples

private lemma singularValues_zero_zero_matrix (n : ℕ) :
    (Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin n) ℝ)).singularValues 0 = 0 := by
  rw [← norm_euclideanMatrixCLM_eq_singularValues_zero]
  have hz : euclideanMatrixCLM (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext x i; simp [euclideanMatrixCLM_apply]
  rw [hz, norm_zero]

private lemma singularValues_zero_firstRowConstMatrix_900 :
    (Matrix.toEuclideanLin (firstRowConstMatrix 900 1)).singularValues 0 = 30 := by
  rw [singularValues_zero_firstRowConstMatrix (by norm_num) zero_le_one, one_mul,
    Nat.cast_ofNat, show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma delayDepBound_counterexample_cube_lt {Lf : ℝ}
    (hLf₀ : 0 ≤ Lf) (hLf₁ : Lf ≤ 1 / 1000) :
    delayDepBound (1 / 2) 10 0 30 Lf 1 ^ (3 : ℝ) < 80000000 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hq_eq : holderExpQ (1 / 2) = 3 := by rw [holderExpQ_def]; norm_num
  have hg_eq : holderExpG (1 / 2) = 3 / 2 := by rw [holderExpG_def]; norm_num
  rw [← hq_eq, delayDepBound_rpow_holderExpQ hα (by norm_num) le_rfl (by norm_num) hLf₀ 1, hq_eq]
  have h3_pow : (3 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 9 := by
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hV_le : delayDepV (1 / 2) ^ (3 : ℝ) ≤ 16 := by
    rw [← hq_eq, delayDepV_rpow_holderExpQ hα, hg_eq,
      show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hG54 : Real.Gamma (5 / 4 : ℝ) ≤ 1 := by
      have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
        (by norm_num : (2 : ℝ) ∈ Ioi 0) (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (3 / 4 : ℝ) + 1 / 4 = 1)
      have hlhs : (3 / 4 : ℝ) • (1 : ℝ) + (1 / 4 : ℝ) • (2 : ℝ) = 5 / 4 := by norm_num
      have hrhs : (3 / 4 : ℝ) • Real.Gamma 1 + (1 / 4 : ℝ) • Real.Gamma 2 = 1 := by
        rw [Real.Gamma_one, Real.Gamma_two]; norm_num
      rwa [hlhs, hrhs] at hconv
    have hG14 : Real.Gamma (1 / 4 : ℝ) ≤ 4 := by
      have hrec := Real.Gamma_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0)
      rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hrec; linarith
    have hG14_pos : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hquot_le : Real.Gamma (1 / 4 : ℝ) / (3 / 2 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 :=
      (div_le_self hG14_pos.le (Real.one_le_rpow (by norm_num) (by norm_num))).trans hG14
    nlinarith [show 0 ≤ Real.Gamma (1 / 4 : ℝ) / (3 / 2 : ℝ) ^ (1 / 4 : ℝ) by positivity]
  have hG12_ge : (27 / 8 : ℝ) ≤ Real.Gamma (1 / 2 : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.Gamma_one_half_eq]
    have hsqrt_ge : (3 / 2 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    exact (by norm_num : (27 / 8 : ℝ) = (3 / 2) ^ 3).trans_le
      (pow_le_pow_left₀ (by norm_num) hsqrt_ge 3)
  have hexp_neg30 : Real.exp (-30 : ℝ) ≤ (1 : ℝ) / 2 ^ 30 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h30 : (2 : ℝ) ^ 30 ≤ Real.exp 30 :=
      (pow_le_pow_left₀ (by norm_num) h2 30).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h30
  let Psi : ℝ := delayDepPsi (1 / 2) 10 0 30 Lf
  let Phi : ℝ := delayDepPhi (1 / 2) 10 30 Lf
  have hPsi_nn : 0 ≤ Psi := delayDepPsi_nonneg hα le_rfl (by norm_num) hLf₀
  have hPhi_nn : 0 ≤ Phi := delayDepPhi_nonneg hα (by norm_num) (by norm_num) hLf₀
  have hB_pow : (30 + Lf) ^ (3 : ℝ) ≤ (31 : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hV_nn : 0 ≤ delayDepV (1 / 2) ^ (3 : ℝ) := Real.rpow_nonneg (delayDepV_pos hα).le _
  have hPsi_le : Psi ≤ 1 / 2 := by
    dsimp only [Psi]
    rw [delayDepPsi_def, hq_eq, h3_pow, show -(3 : ℝ) * 10 = -30 by norm_num]
    have hA_pow : (0 + Lf) ^ (3 : ℝ) ≤ (1 / 1000 : ℝ) ^ 3 := by
      rw [zero_add, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hLf₀ hLf₁ 3
    have hsum_le : (0 + Lf) ^ (3 : ℝ) + (30 + Lf) ^ (3 : ℝ) * Real.exp (-30 : ℝ) ≤ 1 / 1000 := by
      linarith [hA_pow, mul_le_mul hB_pow hexp_neg30 (Real.exp_pos _).le (by positivity)]
    have hnum_le := mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 9))
      hV_le hV_nn (by norm_num)
    exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hG12_ge).trans (by norm_num)
  have hPhi_le : Phi ≤ 500000 := by
    dsimp only [Phi]
    rw [delayDepPhi_def, hq_eq, h3_pow, show -(10 : ℝ) * 3 = -30 by norm_num]
    have hsub_le : 1 - Real.exp (-30 : ℝ) ≤ 1 := by linarith [Real.exp_pos (-30 : ℝ)]
    have hsub_nn : 0 ≤ 1 - Real.exp (-30 : ℝ) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have hnum_le : 9 * (30 + Lf) ^ (3 : ℝ) * (1 - Real.exp (-30)) ≤ 9 * (31 : ℝ) ^ 3 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB_pow (by norm_num)) hsub_le hsub_nn (by positivity)
    have hquot_le := div_le_div₀ (by positivity) hnum_le (by norm_num : (0 : ℝ) < 3 * (27 / 8))
      (mul_le_mul_of_nonneg_left hG12_ge (by norm_num))
    exact (mul_le_mul hquot_le hV_le hV_nn (by positivity)).trans (by norm_num)
  have hexp_le : Real.exp ((Psi + 3) * 1) ≤ 128 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ))
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.exp_neg, inv_inv] at h2
      linarith
    calc Real.exp ((Psi + 3) * 1)
        ≤ Real.exp (7 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 2 : ℝ) ^ 7 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      _ ≤ 128 := (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 7).trans_eq (by norm_num)
  have hcoeff_le : 9 * Psi + 3 * Phi + Psi * Phi ≤
      9 * (1 / 2) + 3 * 500000 + (1 / 2) * 500000 := by
    linarith [mul_le_mul hPsi_le hPhi_le hPhi_nn (by norm_num)]
  have hnum_le : 9 * 3 + (9 * Psi + 3 * Phi + Psi * Phi) * Real.exp ((Psi + 3) * 1) ≤
      27 + (9 * (1 / 2 : ℝ) + 3 * 500000 + (1 / 2) * 500000) * 128 := by
    linarith [mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le (by norm_num)]
  rw [h3_pow]
  change (9 * 3 + (9 * Psi + 3 * Phi + Psi * Phi) * Real.exp ((Psi + 3) * 1)) / (3 + Psi) < 80000000
  exact (div_le_div₀ (by norm_num) hnum_le (by norm_num : (0 : ℝ) < 3) (by linarith)).trans_lt
    (by norm_num)

private lemma not_isFiniteTimeStable_counterexample_of_Lf {Lf : ℝ}
    (hLf₀ : 0 ≤ Lf) (hLf₁ : Lf ≤ 1 / 1000) :
    ¬ IsFiniteTimeStable (1 / 2) (1 / 100) 10 1 1
        (delayDepBound (1 / 2) 10 0 30 Lf 1)
        (maxNormMatrixCLM (0 : Matrix (Fin 900) (Fin 900) ℝ))
        (maxNormMatrixCLM (firstRowConstMatrix 900 1)) 0 := by
  intro hstab
  let ω : C(Icc (-10 : ℝ) 0, Fin 900 → ℝ) :=
    ContinuousMap.const (Icc (-10 : ℝ) 0) (fun _ : Fin 900 ↦ (99 / 100 : ℝ))
  have hω_lt : ‖ω‖ < 1 := by
    rw [ContinuousMap.norm_lt_iff ω zero_lt_one]
    intro t
    have hc : ‖ω t‖ ≤ 99 / 100 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by simp [ω]
    exact hc.trans_lt (by norm_num)
  let y : ℝ → (Fin 900 → ℝ) := fun t i ↦
    if t ≤ 0 then 99 / 100
    else if i.val = 0 then
      (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) *
        (1 + 900 * t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ))
    else
      (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t)
  have hy_cont : Continuous y := by
    rw [continuous_pi_iff]
    intro i
    have h_eq : (fun t ↦ y t i) = fun t ↦
        if t ≤ 0 then 99 / 100
        else if i.val = 0 then
          (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) *
            (1 + 900 * Real.sqrt t / Real.Gamma (3 / 2 : ℝ))
        else
          (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) := by
      ext t; by_cases ht : t ≤ 0 <;> simp [y, ht, Real.sqrt_eq_rpow]
    rw [h_eq]
    have hbase : Continuous fun t : ℝ ↦ (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * t) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
    · by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        exact (hbase.mul (continuous_const.add
          ((continuous_const.mul Real.continuous_sqrt).div_const _))).continuousOn
      · simp only [hi, ↓reduceIte]; exact hbase.continuousOn
    · intro t ht; subst ht; by_cases hi : i.val = 0 <;> simp [hi]
  have hy_mild : IsMildSolution (1 / 2) (1 / 100) 10 1
      (maxNormMatrixCLM (0 : Matrix (Fin 900) (Fin 900) ℝ))
      (maxNormMatrixCLM (firstRowConstMatrix 900 1)) 0 ω y := by
    rw [isMildSolution_iff]
    refine ⟨hy_cont.continuousOn, fun t ht ↦ by ext i; simp [y, ω, ht.2], fun t ht ↦ ?_⟩
    rw [MeasureTheory.temperedRLIntegral_exp_neg_smul]
    let v₀ : Fin 900 → ℝ := fun i ↦ if i.val = 0 then ((900 : ℕ) : ℝ) * 1 * (99 / 100) else 0
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (tfsForcing (maxNormMatrixCLM 0) (maxNormMatrixCLM (firstRowConstMatrix 900 1)) 0 10 y) t =
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (fun _ : ℝ ↦ v₀) t := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hs_del : s - 10 ≤ 0 := by linarith [hs.2, ht.2]
      have hy_del : y (s - 10) = fun _ : Fin 900 ↦ (99 / 100 : ℝ) := by ext i; simp [y, hs_del]
      have hz_zero : maxNormMatrixCLM (0 : Matrix (Fin 900) (Fin 900) ℝ) (y s) = 0 := by
        ext i; simp [maxNormMatrixCLM_apply]
      rw [tfsForcing_zero_nonlinearity, hz_zero, zero_add, maxNormMatrixCLM_apply, hy_del,
        mulVec_firstRowConstMatrix_ones]
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const (by norm_num) ht.1 v₀]
    ext i
    have hy0 : y 0 i = 99 / 100 := by simp [y]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hy0]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [y, v₀]
    · have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
      dsimp only [y, v₀]
      simp only [hnot, ↓reduceIte, sub_zero, smul_eq_mul, Nat.cast_ofNat,
        show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      by_cases hi : i.val = 0 <;> simp [hi] <;> ring
  have hy1_lt := isFiniteTimeStable_iff.mp hstab ω hω_lt y hy_mild 1 ⟨zero_le_one, le_rfl⟩
  let i₀ : Fin 900 := ⟨0, by norm_num⟩
  have hy1_ge : (880 : ℝ) ≤ ‖y 1‖ := by
    have hexp_ge : (99 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) * 1) := by
      linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) * 1)]
    have hG_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hdiv_ge : (900 : ℝ) ≤ 900 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ) := by
      rw [Real.one_rpow, mul_one, le_div_iff₀ hG_pos]
      linarith [Real.Gamma_three_div_two_lt_one]
    have hval_ge : (880 : ℝ) ≤ y 1 i₀ := by
      have hy1_i₀ : y 1 i₀ = (99 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ) * 1) *
          (1 + 900 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ)) := by simp [y, i₀]
      rw [hy1_i₀]
      linarith [mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (by norm_num : (0 : ℝ) ≤ 99 / 100))
        (by linarith : (901 : ℝ) ≤ 1 + 900 * (1 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2 : ℝ))
        (by norm_num) (by positivity)]
    exact hval_ge.trans ((le_abs_self _).trans
      ((by rw [Real.norm_eq_abs] : |y 1 i₀| ≤ ‖y 1 i₀‖).trans (norm_le_pi_norm (y 1) i₀)))
  have hy1_cube : (680000000 : ℝ) ≤ ‖y 1‖ ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact (by norm_num : (680000000 : ℝ) ≤ 880 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) hy1_ge 3)
  have hy1_rpow_lt : ‖y 1‖ ^ (3 : ℝ) < delayDepBound (1 / 2) 10 0 30 Lf 1 ^ (3 : ℝ) :=
    Real.rpow_lt_rpow (norm_nonneg _) hy1_lt (by norm_num)
  linarith [delayDepBound_counterexample_cube_lt hLf₀ hLf₁]

/-- **Counterexample to the homogeneous unscaled singular-value delay-dependent criterion in the
maximum norm**: there exist $n > 0$, $\alpha \in (0, 1)$, $\rho \in (0, 1]$, $\tau > 0$, $T > 0$,
$0 < \xi \le \varepsilon$, and matrices $A, B \in \mathbb{R}^{n \times n}$ satisfying the
homogeneous delay-dependent condition with largest singular values on $[0, T]$, yet failing
`IsFiniteTimeStable` on `Fin n → ℝ` equipped with the maximum norm. -/
theorem exists_not_isFiniteTimeStable_homogeneous_maxNorm_singularValues_delayDep :
    ∃ (n : ℕ) (α ρ τ T ξ ε : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ),
      0 < n ∧ 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < τ ∧ 0 < T ∧
      0 < ξ ∧ 0 < ε ∧ ξ ≤ ε ∧
      (∀ t ∈ Icc 0 T,
        delayDepBound α τ ((Matrix.toEuclideanLin A).singularValues 0)
          ((Matrix.toEuclideanLin B).singularValues 0) 0 t ≤ ε / ξ) ∧
      ¬ IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) 0 := by
  let ε : ℝ := delayDepBound (1 / 2) 10 0 30 0 1
  have h1_lt_ε : 1 < ε :=
    (one_lt_delayDepBound_zero (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl).trans_le
      (monotone_delayDepBound (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl zero_le_one)
  refine ⟨900, 1 / 2, 1 / 100, 10, 1, 1, ε, 0, firstRowConstMatrix 900 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one.trans h1_lt_ε, h1_lt_ε.le, ?_,
    not_isFiniteTimeStable_counterexample_of_Lf le_rfl (by norm_num)⟩
  rw [singularValues_zero_zero_matrix, singularValues_zero_firstRowConstMatrix_900, div_one]
  exact (forall_Icc_delayDepBound_le_iff_at_right (by norm_num) (by norm_num) zero_le_one
    le_rfl (by norm_num) le_rfl).mpr le_rfl

/-- **Counterexample to the full nonlinear unscaled singular-value delay-dependent criterion in the
maximum norm**: there exist $n > 0$, $\alpha \in (0, 1)$, $\rho \in (0, 1]$, $\tau > 0$, $T > 0$,
$0 < \xi \le \varepsilon$, $L_f > 0$, matrices $A, B \in \mathbb{R}^{n \times n}$, and a continuous
map $f$ with $f(t, 0, 0) = 0$ satisfying `IsTrajectoryLipschitz τ T Lf f` and the delay-dependent
envelope bound with largest singular values on $[0, T]$, yet failing `IsFiniteTimeStable` on
`Fin n → ℝ` equipped with the maximum norm. -/
theorem exists_not_isFiniteTimeStable_maxNorm_singularValues_delayDep :
    ∃ (n : ℕ) (α ρ τ T ξ ε Lf : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
      (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)),
      0 < n ∧ 0 < α ∧ α < 1 ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < τ ∧ 0 < T ∧
      0 < ξ ∧ 0 < ε ∧ ξ ≤ ε ∧ 0 < Lf ∧
      ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ f p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ univ ×ˢ univ) ∧
      (∀ t ∈ Icc 0 T, f t 0 0 = 0) ∧
      IsTrajectoryLipschitz τ T Lf f ∧
      (∀ t ∈ Icc 0 T,
        delayDepBound α τ ((Matrix.toEuclideanLin A).singularValues 0)
          ((Matrix.toEuclideanLin B).singularValues 0) Lf t ≤ ε / ξ) ∧
      ¬ IsFiniteTimeStable α ρ τ T ξ ε (maxNormMatrixCLM A) (maxNormMatrixCLM B) f := by
  let Lf : ℝ := 1 / 1000
  let ε : ℝ := delayDepBound (1 / 2) 10 0 30 Lf 1
  have h1_lt_ε : 1 < ε :=
    (one_lt_delayDepBound_zero (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by positivity)).trans_le
      (monotone_delayDepBound (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by positivity) zero_le_one)
  refine ⟨900, 1 / 2, 1 / 100, 10, 1, 1, ε, Lf, 0, firstRowConstMatrix 900 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    zero_lt_one, zero_lt_one.trans h1_lt_ε, h1_lt_ε.le, by norm_num,
    continuousOn_const, fun _ _ ↦ rfl, isTrajectoryLipschitz_zero (by positivity), ?_,
    not_isFiniteTimeStable_counterexample_of_Lf (by positivity) le_rfl⟩
  rw [singularValues_zero_zero_matrix, singularValues_zero_firstRowConstMatrix_900, div_one]
  exact (forall_Icc_delayDepBound_le_iff_at_right (by norm_num) (by norm_num) zero_le_one
    le_rfl (by norm_num) (by positivity)).mpr le_rfl

end Counterexamples

end Papers.arxiv_2311_06608
