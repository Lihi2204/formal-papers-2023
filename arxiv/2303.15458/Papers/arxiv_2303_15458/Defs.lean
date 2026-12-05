module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas L. Guidotti, Juan Acebrón, José
   Monteiro, "A Stochastic Method for Solving Time-Fractional Differential Equations",
   arXiv:2303.15458, https://arxiv.org/abs/2303.15458, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundations and Matrix Decomposition for Time-Fractional Differential Equations

Formalizes the mathematical setup of Sections 1, 2, and 3.1 of Guidotti, Acebrón, and Monteiro,
*A Stochastic Method for Solving Time-Fractional Differential Equations* (`arXiv:2303.15458`):

1. **Linear time-fractional rate systems and Mittag-Leffler matrix action**: the vector action
   $\vec{y}(t) = E_\alpha(\mat{A} t^\alpha)\vec{y}_0$ and two-parameter action
   $E_{\alpha,\beta}(\mat{A} t^\alpha)\vec{u}$, reduction to the matrix exponential at $\alpha = 1$,
   scalar Caputo fractional rate solutions $y(t) = y_0 E_\alpha(-\lambda t^\alpha)$ (including
   direct verification $^C D_t^\alpha y(t) = -\lambda y(t)$), and comparison between the standard
   Caputo fractional derivative `MeasureTheory.caputoDerivOrder` and the unnormalized integral
   formula in display equation (2).
2. **Generator decomposition into diagonal, jump-transition, sign, and weight matrices**
   (`sections/method.tex:10-26`): for an $n \times n$ matrix
   $\mat{A}$ with negative diagonal $d_i = a_{ii} < 0$, the splitting $\mat{A} = \mat{D} + \mat{M}$
   with diagonal $\mat{D}$ and zero-diagonal $\mat{M}$, the transition matrix $\mat{Q}$, the sign
   matrix $\mat{G}$, the literal weight matrix $\mat{R}$ (`r_i = (\sum_j |m_{ij}|) / d_i`), the
   positive-rate weight matrix $\mat{R}^+$ (`r_i^+ = (\sum_j |m_{ij}|) / |d_i| = -r_i`), row
   stochasticity of $\mat{Q}$, and the Hadamard factorizations (via Mathlib's `Matrix.hadamard`)
   $\mat{M} = \mat{D} \mat{R} (\mat{G} * \mat{Q})$ and
   $\mat{R} (\mat{G} * \mat{Q}) = \mat{D}^{-1} \mat{M}$.
3. **Mittag-Leffler waiting-time density, survival probability, and Laplace transforms**
   (`sections/method.tex:48-55, 102-104`): the sojourn-time density
   $f_i(s) = -d_i s^{\alpha - 1} E_{\alpha,\alpha}(d_i s^\alpha)$, survival function
   $\mathbb{P}(t_i > t) = E_\alpha(d_i t^\alpha)$, fundamental-theorem-of-calculus integral
   identities $\int_0^t f_i(s)\,ds = 1 - E_\alpha(d_i t^\alpha)$ and
   $\int_t^\infty f_i(s)\,ds = E_\alpha(d_i t^\alpha)$, and the Laplace transforms of
   $t^{\beta - 1} E_{\alpha,\beta}(c t^\alpha)$, $E_\alpha(d_i t^\alpha)$, and $f_i(t)$.

## Main declarations

- `Papers.arxiv_2303_15458.fractionalRateSolution`,
  `Papers.arxiv_2303_15458.mittagLefflerAction`,
  `Papers.arxiv_2303_15458.scalarRateSolution`,
  `Papers.arxiv_2303_15458.caputoDeriv_scalarRateSolution`: Mittag-Leffler matrix-vector and
  scalar fractional rate solutions.
- `Papers.arxiv_2303_15458.unnormalizedCaputoIntegral`,
  `Papers.arxiv_2303_15458.unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder`,
  `Papers.arxiv_2303_15458.unnormalizedCaputoIntegral_ne_caputoDerivOrder_half`: comparison of
  display equation (2) with the normalized Caputo derivative.
- `Papers.arxiv_2303_15458.HasNegDiag`, `Papers.arxiv_2303_15458.HasNonzeroOffDiag`,
  `Papers.arxiv_2303_15458.diagPart`, `Papers.arxiv_2303_15458.offDiagPart`,
  `Papers.arxiv_2303_15458.transitionMatrix`, `Papers.arxiv_2303_15458.signMatrix`,
  `Papers.arxiv_2303_15458.literalWeightMatrix`, `Papers.arxiv_2303_15458.posWeightMatrix`:
  generator matrix splitting and Markov jump matrices.
- `Papers.arxiv_2303_15458.offDiagPart_eq_diagPart_mul_literalWeight_mul_hadamard`,
  `Papers.arxiv_2303_15458.literalWeight_mul_hadamard_eq_inv_diagPart_mul_offDiagPart`,
  `Papers.arxiv_2303_15458.posWeight_mul_hadamard_eq_neg_inv_diagPart_mul_offDiagPart`:
  Hadamard matrix factorizations using `Matrix.hadamard`.
- `Papers.arxiv_2303_15458.mlDensity`, `Papers.arxiv_2303_15458.mlSurvival`,
  `Papers.arxiv_2303_15458.hasDerivAt_mlSurvival`,
  `Papers.arxiv_2303_15458.integral_mlDensity_Ioc`,
  `Papers.arxiv_2303_15458.integral_mlDensity_Ioi`,
  `Papers.arxiv_2303_15458.realLaplaceTransform_mlSurvival`,
  `Papers.arxiv_2303_15458.realLaplaceTransform_mlDensity`: Mittag-Leffler sojourn density,
  tail survival integral, and Laplace transform identities.

## Source correspondence

- `sections/introduction.tex:10-14`: `fractionalRateSolution`,
  `fractionalRateSolution_zero`, `fractionalRateSolution_one`.
- `sections/background.tex:11-35`:
  `unnormalizedCaputoIntegral`, `unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder`,
  `scalarRateSolution`, `hasSum_scalarRateSolution`, `scalarRateSolution_zero`,
  `scalarRateSolution_one`, `caputoDeriv_scalarRateSolution`,
  `realLaplaceTransform_scalarRateSolution`.
- `sections/method.tex:7-26`: `mittagLefflerAction`,
  `HasNegDiag`, `HasNonzeroOffDiag`, `diagPart`, `offDiagPart`, `offDiagRowSum`,
  `transitionMatrix`, `signMatrix`, `literalWeightVec`, `literalWeightMatrix`, `posWeightVec`,
  `posWeightMatrix`, `sum_transitionMatrix_row`,
  `offDiagPart_eq_diagPart_mul_literalWeight_mul_hadamard`,
  `literalWeight_mul_hadamard_eq_inv_diagPart_mul_offDiagPart`.
- `sections/method.tex:48-55, 102-104`: `mlDensity`, `mlSurvival`,
  `hasDerivAt_mlSurvival`, `integral_mlDensity_Ioc`, `integral_mlDensity_Ioi`,
  `tendsto_integral_mlDensity_Ioi_zero`, `realLaplaceTransform_rpow_mittagLeffler_inv`,
  `realLaplaceTransform_mlSurvival`, `realLaplaceTransform_mlDensity`.

## Formalization Notes

- Display equation (2) (`\label{caputo_def}`, `sections/background.tex:12`) writes the Caputo
  fractional derivative as $\int_0^t f^{(n)}(\tau) / (t - \tau)^{\alpha + 1 - n} \, d\tau$, omitting
  the normalization factor $1 / \Gamma(n - \alpha)$ required for the Mittag-Leffler function in
  equations (3)–(5) to solve $^C D_t^\alpha y(t) = -\lambda y(t)$. We formalize both the standard
  normalized Caputo derivative `MeasureTheory.caputoDerivOrder` and the unnormalized display
  integral `unnormalizedCaputoIntegral`, proving their exact ratio $\Gamma(n - \alpha)$ in
  `unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder` and their discrepancy at $\alpha = 1/2$
  in `unnormalizedCaputoIntegral_ne_caputoDerivOrder_half`.
-/

public section

open Filter LaplaceTransform Matrix MeasureTheory Set
open scoped ContDiff ENNReal Matrix Nat Real Topology

namespace Papers.arxiv_2303_15458

variable {n : Type*}

/-! ### Section 1 & Section 2: Linear Fractional Rate Equations and Mittag-Leffler Action -/

section MatrixAction

variable [Fintype n] [DecidableEq n]

/-- Solution vector $\vec{y}(t) = E_\alpha(\mat{A} t^\alpha) \vec{y}_0$ to the $n$-dimensional
linear fractional rate system (`\label{eq:n-dim-sol}`, `sections/introduction.tex:12`). -/
noncomputable def fractionalRateSolution (α : ℝ) (A : Matrix n n ℝ) (y₀ : n → ℝ) (t : ℝ) :
    n → ℝ :=
  (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec y₀

lemma fractionalRateSolution_def (α : ℝ) (A : Matrix n n ℝ) (y₀ : n → ℝ) (t : ℝ) :
    fractionalRateSolution α A y₀ t = (NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec y₀ := by
  rfl

@[simp]
lemma fractionalRateSolution_apply (α : ℝ) (A : Matrix n n ℝ) (y₀ : n → ℝ) (t : ℝ) (i : n) :
    fractionalRateSolution α A y₀ t i =
      ((NormedSpace.mittagLefflerOne α (t ^ α • A)).mulVec y₀) i := by
  rfl

/-- Two-parameter Mittag-Leffler matrix-vector action $\vec{y}(t) = E_{\alpha,\beta}(\mat{A}
t^\alpha) \vec{u}$ (`sections/method.tex:8`). -/
noncomputable def mittagLefflerAction (α β : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) :
    n → ℝ :=
  (NormedSpace.mittagLeffler α β (t ^ α • A)).mulVec u

lemma mittagLefflerAction_def (α β : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) :
    mittagLefflerAction α β A u t = (NormedSpace.mittagLeffler α β (t ^ α • A)).mulVec u := by
  rfl

@[simp]
lemma mittagLefflerAction_apply (α β : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) (i : n) :
    mittagLefflerAction α β A u t i =
      ((NormedSpace.mittagLeffler α β (t ^ α • A)).mulVec u) i := by
  rfl

/-- When $\beta = 1$, `mittagLefflerAction α 1 A u t` reduces to `fractionalRateSolution α A u t`
(`sections/background.tex:35`, `sections/method.tex:8`). -/
@[simp]
theorem mittagLefflerAction_one_right (α : ℝ) (A : Matrix n n ℝ) (u : n → ℝ) (t : ℝ) :
    mittagLefflerAction α 1 A u t = fractionalRateSolution α A u t := by
  rw [mittagLefflerAction_def, fractionalRateSolution_def, NormedSpace.mittagLefflerOne_def]

/-- At $t = 0$ with $\alpha > 0$, the fractional rate solution satisfies the initial condition
$\vec{y}(0) = \vec{y}_0$ (`sections/introduction.tex:10-12`). -/
@[simp]
theorem fractionalRateSolution_zero {α : ℝ} (hα : 0 < α) (A : Matrix n n ℝ) (y₀ : n → ℝ) :
    fractionalRateSolution α A y₀ 0 = y₀ := by
  rw [fractionalRateSolution_def, Real.zero_rpow hα.ne', zero_smul,
    NormedSpace.mittagLefflerOne_zero, Matrix.one_mulVec]

/-- When $\alpha = 1$, the Mittag-Leffler solution $\vec{y}(t) = E_1(\mat{A} t) \vec{y}_0$ reduces
to the matrix exponential action $e^{\mat{A} t} \vec{y}_0$ (`sections/introduction.tex:14`). -/
theorem fractionalRateSolution_one (A : Matrix n n ℝ) (y₀ : n → ℝ) (t : ℝ) :
    fractionalRateSolution 1 A y₀ t = (NormedSpace.exp (t • A)).mulVec y₀ := by
  rw [fractionalRateSolution_def, Real.rpow_one, NormedSpace.mittagLefflerOne_one]

end MatrixAction

/-- Scalar fractional rate solution $y(t) = y_0 E_\alpha(-\lambda t^\alpha)$ to the linear
fractional rate initial-value problem $^C D_t^\alpha y(t) = -\lambda y(t)$, $y(0) = y_0$
(`sections/background.tex:19-28`). -/
noncomputable def scalarRateSolution (α lam y₀ t : ℝ) : ℝ :=
  y₀ * Real.mittagLefflerOne α (-lam * t ^ α)

lemma scalarRateSolution_def (α lam y₀ t : ℝ) :
    scalarRateSolution α lam y₀ t = y₀ * Real.mittagLefflerOne α (-lam * t ^ α) := by
  rfl

/-- Power-series expansion $y(t) = \sum_{k=0}^\infty y_0 \frac{(-\lambda t^\alpha)^k}{\Gamma(k\alpha
+ 1)}$ of the scalar fractional rate solution (`sections/background.tex:23-28`). -/
theorem hasSum_scalarRateSolution {α : ℝ} (hα : 0 < α) (lam y₀ t : ℝ) :
    HasSum (fun k : ℕ ↦ y₀ * ((-lam * t ^ α) ^ k / Real.Gamma (α * k + 1)))
      (scalarRateSolution α lam y₀ t) := by
  rw [scalarRateSolution_def, Real.mittagLefflerOne_def]
  exact (Real.hasSum_mittagLeffler hα 1 (-lam * t ^ α)).mul_left y₀

/-- Initial condition $y(0) = y_0$ for the scalar fractional rate solution when $\alpha > 0$
(`sections/background.tex:19-24`). -/
@[simp]
theorem scalarRateSolution_zero {α : ℝ} (hα : 0 < α) (lam y₀ : ℝ) :
    scalarRateSolution α lam y₀ 0 = y₀ := by
  rw [scalarRateSolution_def, Real.zero_rpow hα.ne', mul_zero, Real.mittagLefflerOne_zero, mul_one]

/-- Exponential reduction $y(t) = y_0 e^{-\lambda t}$ when $\alpha = 1$
(`sections/background.tex:29-35`). -/
theorem scalarRateSolution_one (lam y₀ t : ℝ) :
    scalarRateSolution 1 lam y₀ t = y₀ * Real.exp (-lam * t) := by
  rw [scalarRateSolution_def, Real.rpow_one, Real.mittagLefflerOne_one]

/-- Direct verification that $y(t) = y_0 E_\alpha(-\lambda t^\alpha)$ solves the Caputo
fractional rate equation $^C D_t^\alpha y(t) = -\lambda y(t)$ for $0 < \alpha < 1$ and $t > 0$
(`sections/background.tex:18-24`). -/
theorem caputoDeriv_scalarRateSolution {α lam y₀ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (scalarRateSolution α lam y₀) t =
      -lam * scalarRateSolution α lam y₀ t := by
  have hfun : scalarRateSolution α lam y₀ =
      fun s : ℝ ↦ y₀ * Real.mittagLefflerOne α (-lam * s ^ α) :=
    funext fun s ↦ scalarRateSolution_def α lam y₀ s
  rw [hfun, MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
  have hderiv : ∀ τ : ℝ, deriv (fun s : ℝ ↦ y₀ * Real.mittagLefflerOne α (-lam * s ^ α)) τ =
      y₀ * deriv (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s ^ α)) τ := by
    intro τ
    by_cases hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s ^ α)) τ
    · exact deriv_const_mul y₀ hdiff
    · by_cases hy : y₀ = 0
      · subst hy; simp
      · have hnd : ¬DifferentiableAt ℝ
            (fun s : ℝ ↦ y₀ * Real.mittagLefflerOne α (-lam * s ^ α)) τ := by
          intro h
          apply hdiff
          have hinv := h.const_mul y₀⁻¹
          convert hinv using 1
          ext s
          simp [hy]
        rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdiff,
          mul_zero]
  have hint :
      (∫ τ in Ioo 0 t,
        ((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
          deriv (fun s : ℝ ↦ y₀ * Real.mittagLefflerOne α (-lam * s ^ α)) τ) =
      y₀ * MeasureTheory.caputoDeriv α 0
        (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s ^ α)) t := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    simp only [smul_eq_mul, hderiv]
    ring
  rw [hint, MeasureTheory.caputoDeriv_mittagLefflerOne_mul_rpow hα0 hα1 (-lam) ht,
    sub_self, Real.rpow_zero, mul_one, add_sub_cancel_left, ← Real.mittagLefflerOne_def]
  ring

/-- Laplace transform of the scalar fractional rate solution $y(t) = y_0 E_\alpha(-\lambda
t^\alpha)$, yielding $\hat{y}(s) = y_0 \frac{s^{\alpha - 1}}{s^\alpha + \lambda}$ and satisfying the
Caputo fractional rate relation $s^\alpha \hat{y}(s) - s^{\alpha - 1} y_0 = -\lambda \hat{y}(s)$
(`sections/background.tex:19-28`, `sections/method.tex:103`). -/
theorem realLaplaceTransform_scalarRateSolution {α lam y₀ s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hlam : |lam| < s ^ α) :
    realLaplaceTransform (scalarRateSolution α lam y₀) s =
      y₀ * (s ^ (α - 1) / (s ^ α + lam)) := by
  have hw : |-lam| < s ^ α := by simpa only [abs_neg] using hlam
  have hL := LaplaceTransform.realLaplaceTransform_mittagLefflerOne hα hs hw
  have hdef : realLaplaceTransform (scalarRateSolution α lam y₀) s =
      y₀ * realLaplaceTransform (fun t ↦ Real.mittagLefflerOne α (-lam * t ^ α)) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [scalarRateSolution_def]
    ring
  rw [hdef, hL, sub_neg_eq_add]

/-- The unnormalized integral $\int_0^t \frac{f^{(n)}(\tau)}{(t - \tau)^{\alpha + 1 - n}} \, d\tau$
written in display equation (2) (`\label{caputo_def}`, `sections/background.tex:12`), which omits
the standard factor $1 / \Gamma(n - \alpha)$. -/
noncomputable def unnormalizedCaputoIntegral (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo 0 t, (t - τ) ^ ((m : ℝ) - α - 1) * iteratedDeriv m f τ

lemma unnormalizedCaputoIntegral_def (m : ℕ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoIntegral m α f t =
      ∫ τ in Ioo 0 t, (t - τ) ^ ((m : ℝ) - α - 1) * iteratedDeriv m f τ := by
  rfl

/-- Display equation (2) equals $\Gamma(n - \alpha)$ times the normalized
Caputo fractional derivative `MeasureTheory.caputoDerivOrder n α 0 f t`
(`sections/background.tex:12`). -/
theorem unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder (m : ℕ) {α : ℝ}
    (hα : α < (m : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoIntegral m α f t =
      Real.Gamma ((m : ℝ) - α) * MeasureTheory.caputoDerivOrder m α 0 f t := by
  have hG : Real.Gamma ((m : ℝ) - α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [unnormalizedCaputoIntegral_def, MeasureTheory.caputoDerivOrder_def,
    MeasureTheory.riemannLiouvilleIntegral_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ hG]

/-- Discrepancy witness for display equation (2) (`\label{caputo_def}`,
`sections/background.tex:12`): for $n = 1$, $\alpha = 1/2$, $f(t) = t$, and $t = 1$, the
unnormalized integral in (2) equals $2$, whereas the standard Caputo derivative equals
$2 / \sqrt{\pi} \ne 2$. -/
theorem unnormalizedCaputoIntegral_ne_caputoDerivOrder_half :
    unnormalizedCaputoIntegral 1 (1 / 2) (id : ℝ → ℝ) 1 ≠
      MeasureTheory.caputoDerivOrder 1 (1 / 2) 0 (id : ℝ → ℝ) 1 := by
  have hlt : (1 / 2 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  rw [unnormalizedCaputoIntegral_eq_gamma_mul_caputoDerivOrder 1 hlt]
  have hcap : MeasureTheory.caputoDerivOrder 1 (1 / 2) 0 (id : ℝ → ℝ) 1 =
      (Real.Gamma (3 / 2))⁻¹ := by
    rw [MeasureTheory.caputoDerivOrder_one_id (by norm_num) (by norm_num)]
    norm_num
  have hcap_ne : MeasureTheory.caputoDerivOrder 1 (1 / 2) 0 (id : ℝ → ℝ) 1 ≠ 0 := by
    rw [hcap]
    exact inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  intro h
  have hG1 : ((1 : ℕ) : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hG1] at h
  have hG_eq : Real.Gamma (1 / 2) = 1 :=
    mul_right_cancel₀ hcap_ne (h.trans (one_mul _).symm)
  rw [Real.Gamma_one_half_eq] at hG_eq
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = 1 * 1 := by rw [hG_eq]
  rw [Real.mul_self_sqrt Real.pi_nonneg] at hsq
  linarith [Real.two_le_pi]

/-! ### Section 3.1: Matrix Decomposition $\mat{A} = \mat{D} + \mat{M}$ and Jump Matrices -/

/-- Standing hypothesis $a_{ii} < 0$ for all $i \in \{1, \dots, n\}$
(`sections/method.tex:7, 10`). -/
def HasNegDiag (A : Matrix n n ℝ) : Prop :=
  ∀ i : n, A i i < 0

@[simp]
lemma hasNegDiag_iff (A : Matrix n n ℝ) : HasNegDiag A ↔ ∀ i : n, A i i < 0 := by
  rfl

section DiagSplitting

variable [DecidableEq n]

/-- Diagonal part $\mat{D}$ of $\mat{A}$, with $d_{ii} = a_{ii}$ and $d_{ij} = 0$ for $i \ne j$
(`sections/method.tex:10`). -/
def diagPart (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal A.diag

lemma diagPart_def (A : Matrix n n ℝ) : diagPart A = Matrix.diagonal A.diag := by
  rfl

@[simp]
lemma diagPart_apply_self (A : Matrix n n ℝ) (i : n) : diagPart A i i = A i i := by
  simp [diagPart]

@[simp]
lemma diagPart_apply_ne (A : Matrix n n ℝ) {i j : n} (h : i ≠ j) : diagPart A i j = 0 := by
  simp [diagPart, h]

/-- Inverse diagonal matrix $\mat{D}^{-1} = \mathrm{diag}(a_{11}^{-1}, \dots, a_{nn}^{-1})$
(`sections/method.tex:77`). -/
noncomputable def invDiagPart (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ (A i i)⁻¹

lemma invDiagPart_def (A : Matrix n n ℝ) :
    invDiagPart A = Matrix.diagonal fun i ↦ (A i i)⁻¹ := by
  rfl

@[simp]
lemma invDiagPart_apply_self (A : Matrix n n ℝ) (i : n) : invDiagPart A i i = (A i i)⁻¹ := by
  simp [invDiagPart]

@[simp]
lemma invDiagPart_apply_ne (A : Matrix n n ℝ) {i j : n} (h : i ≠ j) : invDiagPart A i j = 0 := by
  simp [invDiagPart, h]

/-- Off-diagonal matrix $\mat{M} = \mat{A} - \mat{D}$ (`sections/method.tex:10`). -/
def offDiagPart (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A - diagPart A

lemma offDiagPart_def (A : Matrix n n ℝ) : offDiagPart A = A - diagPart A := by
  rfl

@[simp]
lemma offDiagPart_apply_self (A : Matrix n n ℝ) (i : n) : offDiagPart A i i = 0 := by
  simp [offDiagPart]

@[simp]
lemma offDiagPart_apply_ne (A : Matrix n n ℝ) {i j : n} (h : i ≠ j) :
    offDiagPart A i j = A i j := by
  simp [offDiagPart, h]

/-- Splitting identity $\mat{D} + \mat{M} = \mat{A}$ (`sections/method.tex:10, 115`). -/
@[simp]
theorem diagPart_add_offDiagPart (A : Matrix n n ℝ) : diagPart A + offDiagPart A = A :=
  add_sub_cancel _ _

/-- Sign matrix $\mat{G}$ with $g_{ij} = 1$ when $m_{ij} \ge 0$ and $g_{ij} = -1$ when $m_{ij} < 0$
(`sections/method.tex:18`). -/
noncomputable def signMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if 0 ≤ offDiagPart A i j then 1 else -1

lemma signMatrix_def (A : Matrix n n ℝ) :
    signMatrix A = Matrix.of fun i j ↦ if 0 ≤ offDiagPart A i j then 1 else -1 := by
  rfl

@[simp]
lemma signMatrix_apply (A : Matrix n n ℝ) (i j : n) :
    signMatrix A i j = if 0 ≤ offDiagPart A i j then 1 else -1 := by
  rfl

/-- Entrywise sign reconstruction $g_{ij} |m_{ij}| = m_{ij}$ (`sections/method.tex:18, 26`). -/
theorem signMatrix_mul_abs_offDiagPart (A : Matrix n n ℝ) (i j : n) :
    signMatrix A i j * |offDiagPart A i j| = offDiagPart A i j := by
  rw [signMatrix_apply]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h
    rw [neg_one_mul, abs_of_neg h, neg_neg]

end DiagSplitting

section JumpMatrices

variable [Fintype n] [DecidableEq n]

/-- When $a_{ii} < 0$ for all $i$, $\mat{D} \mat{D}^{-1} = \mat{I}$ (`sections/method.tex:77`). -/
theorem diagPart_mul_invDiagPart {A : Matrix n n ℝ} (hA : HasNegDiag A) :
    diagPart A * invDiagPart A = 1 := by
  rw [diagPart_def, invDiagPart_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hA i).ne

/-- When $a_{ii} < 0$ for all $i$, $\mat{D}^{-1} \mat{D} = \mat{I}$ (`sections/method.tex:77`). -/
theorem invDiagPart_mul_diagPart {A : Matrix n n ℝ} (hA : HasNegDiag A) :
    invDiagPart A * diagPart A = 1 := by
  rw [diagPart_def, invDiagPart_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact inv_mul_cancel₀ (hA i).ne

/-- Absolute off-diagonal row sum $\sum_{j=1}^n |m_{ij}|$ (`sections/method.tex:15, 22`). -/
def offDiagRowSum (A : Matrix n n ℝ) (i : n) : ℝ :=
  ∑ j : n, |offDiagPart A i j|

lemma offDiagRowSum_def (A : Matrix n n ℝ) (i : n) :
    offDiagRowSum A i = ∑ j : n, |offDiagPart A i j| := by
  rfl

/-- Every off-diagonal row sum is non-negative (`sections/method.tex:15`). -/
theorem offDiagRowSum_nonneg (A : Matrix n n ℝ) (i : n) : 0 ≤ offDiagRowSum A i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Condition that every state $i$ has at least one non-zero off-diagonal coupling, ensuring
$\sum_{j=1}^n |m_{ij}| > 0$ so that $\sum_{j=1}^n q_{ij} = 1$ (`sections/method.tex:15, 26`). -/
def HasNonzeroOffDiag (A : Matrix n n ℝ) : Prop :=
  ∀ i : n, 0 < offDiagRowSum A i

@[simp]
lemma hasNonzeroOffDiag_iff (A : Matrix n n ℝ) :
    HasNonzeroOffDiag A ↔ ∀ i : n, 0 < offDiagRowSum A i := by
  rfl

/-- Embedded Markov chain transition matrix $\mat{Q}$ with entries $q_{ii} = 0$ and
$q_{ij} = |m_{ij}| / \sum_{k=1}^n |m_{ik}|$ for $i \ne j$ (`\label{def.Q}`,
`sections/method.tex:11-17`). -/
noncomputable def transitionMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else |offDiagPart A i j| / offDiagRowSum A i

lemma transitionMatrix_def (A : Matrix n n ℝ) :
    transitionMatrix A =
      Matrix.of fun i j ↦ if i = j then 0 else |offDiagPart A i j| / offDiagRowSum A i := by
  rfl

@[simp]
lemma transitionMatrix_apply (A : Matrix n n ℝ) (i j : n) :
    transitionMatrix A i j =
      if i = j then 0 else |offDiagPart A i j| / offDiagRowSum A i := by
  rfl

lemma transitionMatrix_apply_self (A : Matrix n n ℝ) (i : n) :
    transitionMatrix A i i = 0 := by
  simp

lemma transitionMatrix_apply_ne (A : Matrix n n ℝ) {i j : n} (h : i ≠ j) :
    transitionMatrix A i j = |offDiagPart A i j| / offDiagRowSum A i := by
  simp [h]

/-- Even on the diagonal $i = j$, $q_{ij} = |m_{ij}| / \sum_k |m_{ik}|$ because $m_{ii} = 0$
(`sections/method.tex:11-17`). -/
theorem transitionMatrix_eq_abs_offDiagPart_div (A : Matrix n n ℝ) (i j : n) :
    transitionMatrix A i j = |offDiagPart A i j| / offDiagRowSum A i := by
  by_cases h : i = j
  · subst h
    simp
  · exact transitionMatrix_apply_ne A h

/-- Every entry of the transition matrix $\mat{Q}$ is non-negative (`sections/method.tex:11-17`). -/
theorem transitionMatrix_nonneg (A : Matrix n n ℝ) (i j : n) : 0 ≤ transitionMatrix A i j := by
  rw [transitionMatrix_eq_abs_offDiagPart_div]
  exact div_nonneg (abs_nonneg _) (offDiagRowSum_nonneg A i)

/-- When every row has a non-zero off-diagonal entry, $\sum_{j=1}^n q_{ij} = 1$ for all $i$, so
$\mat{Q}$ is a Markov transition matrix (`sections/method.tex:26`). -/
theorem sum_transitionMatrix_row {A : Matrix n n ℝ} (hM : HasNonzeroOffDiag A) (i : n) :
    ∑ j : n, transitionMatrix A i j = 1 := by
  simp_rw [transitionMatrix_eq_abs_offDiagPart_div, ← Finset.sum_div]
  exact div_self (hM i).ne'

/-- Literal diagonal weight vector $r_i = (\sum_{j=1}^n |m_{ij}|) / d_i$ from display equation (8)
(`\label{def.R}`, `sections/method.tex:20-25`). Note that when $d_i < 0$ and
$\sum_j |m_{ij}| > 0$, we have $r_i < 0$. -/
noncomputable def literalWeightVec (A : Matrix n n ℝ) (i : n) : ℝ :=
  offDiagRowSum A i / A i i

lemma literalWeightVec_def (A : Matrix n n ℝ) (i : n) :
    literalWeightVec A i = offDiagRowSum A i / A i i := by
  rfl

@[simp]
lemma literalWeightVec_apply (A : Matrix n n ℝ) (i : n) :
    literalWeightVec A i = offDiagRowSum A i / A i i := by
  rfl

/-- Literal diagonal weight matrix $\mat{R} = \mathrm{diag}(r_1, \dots, r_n)$ from display
equation (8) (`\label{def.R}`, `sections/method.tex:20-25`). -/
noncomputable def literalWeightMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (literalWeightVec A)

lemma literalWeightMatrix_def (A : Matrix n n ℝ) :
    literalWeightMatrix A = Matrix.diagonal (literalWeightVec A) := by
  rfl

/-- Positive-rate weight vector $r_i^+ = (\sum_{j=1}^n |m_{ij}|) / |d_i| = -r_i$ (for $d_i < 0$),
which repairs the sign of $d_i$ in equation (8) so that the jump weight cancels
the positive waiting-time density $f_i(s) = |d_i| s^{\alpha - 1} E_{\alpha,\alpha}(d_i s^\alpha)$
(`sections/method.tex:22, 48, 79`, `sections/results.tex:97`). -/
noncomputable def posWeightVec (A : Matrix n n ℝ) (i : n) : ℝ :=
  offDiagRowSum A i / |A i i|

lemma posWeightVec_def (A : Matrix n n ℝ) (i : n) :
    posWeightVec A i = offDiagRowSum A i / |A i i| := by
  rfl

@[simp]
lemma posWeightVec_apply (A : Matrix n n ℝ) (i : n) :
    posWeightVec A i = offDiagRowSum A i / |A i i| := by
  rfl

/-- Under `HasNegDiag A` ($d_i < 0$), the positive-rate weight satisfies $r_i^+ = -r_i$. -/
theorem posWeightVec_eq_neg_literalWeightVec {A : Matrix n n ℝ} (hA : HasNegDiag A) (i : n) :
    posWeightVec A i = -literalWeightVec A i := by
  rw [posWeightVec_def, literalWeightVec_def, abs_of_neg (hA i), div_neg]

/-- Repaired diagonal weight matrix $\mat{R}^+ = \mathrm{diag}(r_1^+, \dots, r_n^+)$. -/
noncomputable def posWeightMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (posWeightVec A)

lemma posWeightMatrix_def (A : Matrix n n ℝ) :
    posWeightMatrix A = Matrix.diagonal (posWeightVec A) := by
  rfl

/-- Entrywise identity $r_i g_{ij} q_{ij} = m_{ij} / d_i = (\mat{D}^{-1} \mat{M})_{ij}$ for all
$i, j$ (`sections/method.tex:71-77`). -/
theorem literalWeightVec_mul_sign_mul_transition (A : Matrix n n ℝ) (i j : n) :
    literalWeightVec A i * (signMatrix A i j * transitionMatrix A i j) =
      offDiagPart A i j / A i i := by
  rw [literalWeightVec_def, transitionMatrix_eq_abs_offDiagPart_div]
  by_cases hsum : offDiagRowSum A i = 0
  · have hij : |offDiagPart A i j| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      rw [← hsum, offDiagRowSum_def]
      exact Finset.single_le_sum (f := fun k ↦ |offDiagPart A i k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hm : offDiagPart A i j = 0 := abs_eq_zero.mp hij
    simp [hsum, hm]
  · calc
      (offDiagRowSum A i / A i i) *
          (signMatrix A i j * (|offDiagPart A i j| / offDiagRowSum A i))
        = (signMatrix A i j * |offDiagPart A i j|) *
            (offDiagRowSum A i / offDiagRowSum A i) / A i i := by ring
      _ = offDiagPart A i j / A i i := by
        rw [signMatrix_mul_abs_offDiagPart, div_self hsum, mul_one]

/-- Entrywise identity $r_i^+ g_{ij} q_{ij} = m_{ij} / |d_i| = -m_{ij} / d_i$ under `HasNegDiag A`
(`sections/method.tex:48, 77-79`). -/
theorem posWeightVec_mul_sign_mul_transition {A : Matrix n n ℝ} (hA : HasNegDiag A) (i j : n) :
    posWeightVec A i * (signMatrix A i j * transitionMatrix A i j) =
      -offDiagPart A i j / A i i := by
  rw [posWeightVec_eq_neg_literalWeightVec hA, neg_mul,
    literalWeightVec_mul_sign_mul_transition, neg_div]

/-- Matrix factorization $\mat{R} (\mat{G} * \mat{Q}) = \mat{D}^{-1} \mat{M}$
(`sections/method.tex:77`). -/
theorem literalWeight_mul_hadamard_eq_inv_diagPart_mul_offDiagPart (A : Matrix n n ℝ) :
    literalWeightMatrix A * Matrix.hadamard (signMatrix A) (transitionMatrix A) =
      invDiagPart A * offDiagPart A := by
  ext i j
  rw [literalWeightMatrix_def, invDiagPart_def, Matrix.diagonal_mul, Matrix.diagonal_mul,
    Matrix.hadamard_apply, literalWeightVec_mul_sign_mul_transition, div_eq_inv_mul]

/-- Matrix factorization $\mat{M} = \mat{D} \mat{R} (\mat{G} * \mat{Q})$ under `HasNegDiag A`
(`sections/method.tex:26`). -/
theorem offDiagPart_eq_diagPart_mul_literalWeight_mul_hadamard {A : Matrix n n ℝ}
    (hA : HasNegDiag A) :
    offDiagPart A =
      diagPart A * literalWeightMatrix A * Matrix.hadamard (signMatrix A) (transitionMatrix A) := by
  rw [Matrix.mul_assoc, literalWeight_mul_hadamard_eq_inv_diagPart_mul_offDiagPart,
    ← Matrix.mul_assoc, diagPart_mul_invDiagPart hA, Matrix.one_mul]

/-- Repaired matrix factorization $\mat{R}^+ (\mat{G} * \mat{Q}) = -\mat{D}^{-1} \mat{M}$ under
`HasNegDiag A` (`sections/method.tex:77-79`). -/
theorem posWeight_mul_hadamard_eq_neg_inv_diagPart_mul_offDiagPart {A : Matrix n n ℝ}
    (hA : HasNegDiag A) :
    posWeightMatrix A * Matrix.hadamard (signMatrix A) (transitionMatrix A) =
      -(invDiagPart A * offDiagPart A) := by
  ext i j
  rw [posWeightMatrix_def, invDiagPart_def, Matrix.diagonal_mul, Matrix.neg_apply,
    Matrix.diagonal_mul, Matrix.hadamard_apply, posWeightVec_mul_sign_mul_transition hA, neg_div,
    div_eq_inv_mul]

end JumpMatrices

/-! ### Section 3.1: Mittag-Leffler Waiting-Time Density, Survival, and Laplace Transforms -/

/-- Mittag-Leffler sojourn density $f_i(s) = -d s^{\alpha - 1} E_{\alpha,\alpha}(d s^\alpha)$ for
holding times in a state with diagonal rate $d = d_i < 0$ (`sections/method.tex:48`). -/
noncomputable def mlDensity (α d s : ℝ) : ℝ :=
  -d * s ^ (α - 1) * Real.mittagLeffler α α (d * s ^ α)

lemma mlDensity_def (α d s : ℝ) :
    mlDensity α d s = -d * s ^ (α - 1) * Real.mittagLeffler α α (d * s ^ α) := by
  rfl

/-- Mittag-Leffler survival probability $\mathbb{P}(t_i > t) = E_\alpha(d t^\alpha)$ that no jump
event takes place in $[0, t]$ (`sections/method.tex:53-55`). -/
noncomputable def mlSurvival (α d t : ℝ) : ℝ :=
  Real.mittagLefflerOne α (d * t ^ α)

lemma mlSurvival_def (α d t : ℝ) : mlSurvival α d t = Real.mittagLefflerOne α (d * t ^ α) := by
  rfl

@[simp]
theorem mlSurvival_zero {α : ℝ} (hα : 0 < α) (d : ℝ) : mlSurvival α d 0 = 1 := by
  rw [mlSurvival_def, Real.zero_rpow hα.ne', mul_zero, Real.mittagLefflerOne_zero]

/-- For $t > 0$ and $\alpha > 0$, the derivative of the survival function $E_\alpha(d t^\alpha)$ is
$-f_i(t) = d t^{\alpha - 1} E_{\alpha,\alpha}(d t^\alpha)$ (`sections/method.tex:48-55`). -/
theorem hasDerivAt_mlSurvival {α t : ℝ} (hα : 0 < α) (d : ℝ) (ht : 0 < t) :
    HasDerivAt (mlSurvival α d) (-mlDensity α d t) t := by
  have h := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα d ht
  have hfun : (fun s ↦ Real.mittagLefflerOne α (d * s ^ α)) = mlSurvival α d := by
    ext s
    exact (mlSurvival_def α d s).symm
  have hval : d * t ^ (α - 1) * Real.mittagLeffler α α (d * t ^ α) = -mlDensity α d t := by
    rw [mlDensity_def]
    ring
  rwa [hfun, hval] at h

/-- On any interval $(a, b]$ with $0 < a \le b$, $\int_a^b f_i(s)\,ds = E_\alpha(d a^\alpha) -
E_\alpha(d b^\alpha)$ (`sections/method.tex:49-55`). -/
theorem integral_mlDensity_Ioc {α a b : ℝ} (hα : 0 < α) (d : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in Ioc a b, mlDensity α d s = mlSurvival α d a - mlSurvival α d b := by
  have hcont : ContinuousOn (mlSurvival α d) (Icc a b) := by
    have hml : Continuous (mlSurvival α d) := by
      unfold mlSurvival
      exact (Real.contDiff_mittagLefflerOne hα).continuous.comp
        (continuous_const.mul (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα.le))
    exact hml.continuousOn
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (mlSurvival α d) (-mlDensity α d s) s :=
    fun s hs ↦ hasDerivAt_mlSurvival hα d (ha.trans hs.1)
  have hint : IntervalIntegrable (fun s ↦ -mlDensity α d s) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine ContinuousOn.neg ?_
    unfold mlDensity
    refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun s (hs : s ∈ Icc a b) ↦ Or.inl (ha.trans_le hs.1).ne')).mul ?_
    exact (Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun s (hs : s ∈ Icc a b) ↦ Or.inl (ha.trans_le hs.1).ne'))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_neg] at hftc
  linarith

/-- If the survival function $\lim_{t \to \infty} E_\alpha(d t^\alpha) = 0$ (which holds for every
$d < 0$ and $0 < \alpha \le 1$) and $f_i(s) \ge 0$ on $(0, \infty)$, then
$\int_t^\infty f_i(s)\,ds = E_\alpha(d t^\alpha)$ for all $t > 0$
(`sections/method.tex:53-55`). -/
theorem integral_mlDensity_Ioi {α d t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hnonneg : ∀ s > 0, 0 ≤ mlDensity α d s)
    (htend : Tendsto (mlSurvival α d) atTop (𝓝 0)) :
    ∫ s in Ioi t, mlDensity α d s = mlSurvival α d t := by
  have hloc : ∀ b : ℝ, IntegrableOn (mlDensity α d) (Ioc t b) volume := by
    intro b
    by_cases htb : t ≤ b
    · have hcont : ContinuousOn (mlDensity α d) (Icc t b) := by
        unfold mlDensity
        refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun s (hs : s ∈ Icc t b) ↦ Or.inl (ht.trans_le hs.1).ne')).mul ?_
        exact (Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun s (hs : s ∈ Icc t b) ↦ Or.inl (ht.trans_le hs.1).ne'))
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (fun h : t < b ↦ htb h.le)]
      exact integrableOn_empty
  have hlim : Tendsto (fun b ↦ ∫ s in Ioc t b, mlDensity α d s) atTop
      (𝓝 (mlSurvival α d t)) := by
    have hsub : Tendsto (fun b ↦ mlSurvival α d t - mlSurvival α d b) atTop
        (𝓝 (mlSurvival α d t - 0)) := tendsto_const_nhds.sub htend
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop t] with b htb
    exact (integral_mlDensity_Ioc hα d ht htb).symm
  have hint : IntegrableOn (mlDensity α d) (Ioi t) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (f := mlDensity α d) (μ := volume)
      (b := id) (l := atTop) (mlSurvival α d t) t hloc tendsto_id
      (by
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop t] with b htb
        dsimp only [id_eq]
        rw [intervalIntegral.integral_of_le htb]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        exact (Real.norm_of_nonneg (hnonneg s (ht.trans hs.1))).symm)
  have hconv : Tendsto (fun b ↦ ∫ s in Ioc t b, mlDensity α d s) atTop
      (𝓝 (∫ s in Ioi t, mlDensity α d s)) := by
    refine (intervalIntegral_tendsto_integral_Ioi t hint tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop t] with b htb
    exact intervalIntegral.integral_of_le htb
  exact tendsto_nhds_unique hconv hlim

/-- Normalization $\int_0^\infty f_i(s)\,ds = 1$ as $t \to 0^+$ (`sections/method.tex:49-51`). -/
theorem tendsto_integral_mlDensity_Ioi_zero {α d : ℝ} (hα : 0 < α)
    (hnonneg : ∀ s > 0, 0 ≤ mlDensity α d s)
    (htend : Tendsto (mlSurvival α d) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ s in Ioi t, mlDensity α d s) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (mlSurvival α d) := by
    unfold mlSurvival
    exact (Real.contDiff_mittagLefflerOne hα).continuous.comp
      (continuous_const.mul (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hα.le))
  have h0 : Tendsto (mlSurvival α d) (𝓝[>] 0) (𝓝 1) := by
    rw [← mlSurvival_zero hα d]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_mlDensity_Ioi hα ht hnonneg htend).symm

/-- Laplace transform formula $\mathscr{L}\{t^{\beta - 1} E_{\alpha,\beta}(c t^\alpha)\}(s) =
s^{-\beta} (1 - c s^{-\alpha})^{-1}$ (`\label{Laplace_MLF}`, `sections/method.tex:103`). -/
theorem realLaplaceTransform_rpow_mittagLeffler_inv {α β c s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) (hc : |c| < s ^ α) :
    realLaplaceTransform (fun t ↦ t ^ (β - 1) * Real.mittagLeffler α β (c * t ^ α)) s =
      s ^ (-β) * (1 - c * s ^ (-α))⁻¹ := by
  rw [LaplaceTransform.realLaplaceTransform_rpow_mul_mittagLeffler hα hβ hs hc]
  have hsα : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs α).ne'
  have hsβ : s ^ β ≠ 0 := (Real.rpow_pos_of_pos hs β).ne'
  rw [Real.rpow_sub hs, Real.rpow_neg hs.le, Real.rpow_neg hs.le]
  field_simp [hsα, hsβ]

/-- Laplace transform of the Mittag-Leffler survival function $\mathscr{L}\{E_\alpha(d
t^\alpha)\}(s) = \frac{s^{-1}}{1 - d s^{-\alpha}} = \frac{s^{\alpha - 1}}{s^\alpha - d}$
(`sections/method.tex:103-107`). -/
theorem realLaplaceTransform_mlSurvival {α d s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hd : |d| < s ^ α) :
    realLaplaceTransform (mlSurvival α d) s = s⁻¹ / (1 - d * s ^ (-α)) := by
  have h := realLaplaceTransform_rpow_mittagLeffler_inv hα zero_lt_one hs hd
  have hfun : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.mittagLeffler α 1 (d * t ^ α)) =
      mlSurvival α d := by
    ext t
    simp [mlSurvival_def, Real.mittagLefflerOne_def]
  rw [hfun, Real.rpow_neg_one] at h
  rw [h, div_eq_mul_inv]

/-- Laplace transform of the Mittag-Leffler waiting-time density $\mathscr{L}\{f_i\}(s) =
\frac{-d s^{-\alpha}}{1 - d s^{-\alpha}} = \frac{-d}{s^\alpha - d}$
(`sections/method.tex:48, 103-107`). -/
theorem realLaplaceTransform_mlDensity {α d s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hd : |d| < s ^ α) :
    realLaplaceTransform (mlDensity α d) s = (-d * s ^ (-α)) / (1 - d * s ^ (-α)) := by
  have hL := realLaplaceTransform_rpow_mittagLeffler_inv hα hα hs hd
  have hmul : realLaplaceTransform (mlDensity α d) s =
      -d * realLaplaceTransform (fun t ↦ t ^ (α - 1) * Real.mittagLeffler α α (d * t ^ α)) s := by
    rw [realLaplaceTransform_def, realLaplaceTransform_def, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [mlDensity_def]
    ring
  rw [hmul, hL, ← mul_assoc, ← div_eq_mul_inv]

end Papers.arxiv_2303_15458
