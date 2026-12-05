module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2301_07538.PolyTrig
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Oscillatory Moment Matrices, Asymptotic Orthogonality, and Skew-Diagonal Recurrence

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the first part of Section 3 of Rockford
Sison's method (`osc_int.tex`, lines 188--240):
* $C^1([-1, 1])$ integration-by-parts $O(|\omega|^{-1})$ oscillatory decay bounds:
  `integral_mul_cos_two_mul_eq`, `integral_mul_sin_two_mul_eq`,
  `abs_integral_mul_cos_two_mul_le`, `abs_integral_mul_sin_two_mul_le`,
  `tendsto_integral_mul_cos_two_mul_atTop`, `tendsto_integral_mul_sin_two_mul_atTop`.
* Monomial-cosine Gram limit and connection to `Matrix.hilbertMatrix` (line 190):
  `monomialCosGram`, `monomialCosGram_def`, `monomialCosGram_apply`,
  `tendsto_monomialCosGram_atTop`, `half_integral_pow_neg_one_one`,
  `half_integral_pow_neg_one_one_parity`, `monomialCosGramMatrix`, `monomialCosGramMatrix_def`,
  `monomialCosGramMatrix_apply`, `tendsto_monomialCosGram_even_eq_hilbertMatrix`,
  `tendsto_monomialCosGram_odd_eq_zero`, `monomialCosGram_limit_zero_zero_ne_half_hilbertMatrix`.
* Eq. (3.1) and asymptotic orthogonality (lines 194--198): `oscInner_legendre_cos_cos`,
  `oscInner_legendre_sin_sin`, `oscInner_legendre_cos_sin`, `oscInner_legendre_self_div_two`,
  `tendsto_oscInner_legendre_cos_cos_atTop`, `tendsto_oscInner_legendre_cos_cos_atTop_closed`,
  `tendsto_oscInner_legendre_sin_sin_atTop`, `tendsto_oscInner_legendre_cos_sin_atTop`.
* Eqs. (3.11)--(3.16), symmetry, diagonal `M1`, and skew-diagonal recursion (lines 218--240):
  `oscM1`--`oscM6`, `oscMatrixM1`--`oscMatrixM6`, `isSymm_oscMatrixM1`--`isSymm_oscMatrixM6`,
  `oscMatrixM1_eq_diagonal`, `oscM1_eq`--`oscM6_eq`, `oscM5_eq_of_two_pi_mul_int`,
  `oscM6_eq_of_two_pi_mul_int`, `skewDiagM5M6`, `skewDiagM5M6_eq`, `skewDiagM5M6_symm`.
* Eqs. (3.2)--(3.10) repaired expansion and Eq. (3.10) counterexample (lines 202--213):
  `oscM3_eq_sum_oscM6`, `oscM3_eq_sum_oscM6_of_two_pi_mul_int`, `oscM6_two_pi_one_zero`,
  `oscInner_legendre_cos_ne_paper_eq_3_10`, `oscInner_legendre_cos_eq_3_10_disproof_witness`.

## Formalization notes

See `Papers/arxiv-2301.07538/README.md` (`## Formalization Notes`) for full discussion of two
algebraic typos in Eqs. (3.5) and (3.10) (`osc_int.tex`, lines 206 and 212) and the `[-1, 1]` vs
`[0, 1]` Hilbert-matrix normalization (line 190):
* In Eq. (3.5), $\frac{P_k(x) P_j(x) \sin(2\omega x)}{2\omega}\big|_{-1}^1$ writes denominator
  $2\omega$ instead of $4\omega$; under $\omega = 2\pi m$, $\sin(\pm 2\omega) = 0$ so it vanishes.
* In Eq. (3.10), factoring $-\frac{1}{4\omega}$ out of the second integral retains an extra
  $\frac{1}{4\omega}$ inside the summand, yielding $\frac{1}{16\omega^2}$ instead of
  $\frac{1}{4\omega}$ (`oscInner_legendre_cos_ne_paper_eq_3_10` and
  `oscInner_legendre_cos_eq_3_10_disproof_witness` refute this at $\omega = 2\pi, k = j = 1$).
  The matrix recurrence (lines 231--236) uses the unduplicated $\frac{1}{2\omega}$ factor
  (`oscM5_eq`, `oscM3_eq_sum_oscM6`).
* On $[-1, 1]$, $\frac{1}{2} \int_{-1}^1 x^{i+j}\, dx$ equals `Matrix.hilbertMatrix ℝ N i j` when
  $i + j$ is even and $0$ when $i + j$ is odd (`tendsto_monomialCosGram_even_eq_hilbertMatrix`,
  `tendsto_monomialCosGram_odd_eq_zero`), rather than $\frac{1}{2}$ of the $[0, 1]$ Hilbert matrix
  (`monomialCosGram_limit_zero_zero_ne_half_hilbertMatrix`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open MeasureTheory Set Filter Polynomial
open scoped Real BigOperators Matrix Polynomial

section AsymptoticOrthogonality

private lemma integral_mul_ibp_neg_one_one {F F' v v' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1))
    (hv : ∀ x, HasDerivAt v (v' x) x) (hv' : Continuous v') :
    ∫ x in (-1 : ℝ)..1, F x * v' x =
      (F 1 * v 1 - F (-1) * v (-1)) - ∫ x in (-1 : ℝ)..1, F' x * v x := by
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le (by norm_num)
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (by rwa [huIcc]) (fun x _ ↦ (hv x).hasDerivWithinAt)
    (hcont.intervalIntegrable_of_Icc (by norm_num)) (hv'.intervalIntegrable (-1) 1)

/-- Integration by parts on `[-1, 1]` for $\int_{-1}^1 F(x) \cos(2\omega x)\, dx$ when
$\omega \ne 0$ and $F$ has continuous derivative $F'$ on `[-1, 1]`. -/
theorem integral_mul_cos_two_mul_eq {F F' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) :
    ∫ x in (-1 : ℝ)..1, F x * Real.cos (2 * ω * x) =
      ((F 1 + F (-1)) * Real.sin (2 * ω)) / (2 * ω) -
        (1 / (2 * ω)) * ∫ x in (-1 : ℝ)..1, F' x * Real.sin (2 * ω * x) := by
  have hv : ∀ x, HasDerivAt (fun t ↦ Real.sin (2 * ω * t) / (2 * ω)) (Real.cos (2 * ω * x)) x :=
    fun x ↦ (((Real.hasDerivAt_sin (2 * ω * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * ω))).div_const (2 * ω)).congr_deriv
      (by field_simp [hω])
  rw [integral_mul_ibp_neg_one_one hderiv hcont hv (by fun_prop), mul_one,
    show 2 * ω * (-1 : ℝ) = -(2 * ω) by ring, Real.sin_neg,
    show (∫ x in (-1 : ℝ)..1, F' x * (Real.sin (2 * ω * x) / (2 * ω))) =
      (1 / (2 * ω)) * ∫ x in (-1 : ℝ)..1, F' x * Real.sin (2 * ω * x) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
  ring

/-- Integration by parts on `[-1, 1]` for $\int_{-1}^1 F(x) \sin(2\omega x)\, dx$ when
$\omega \ne 0$ and $F$ has continuous derivative $F'$ on `[-1, 1]`. -/
theorem integral_mul_sin_two_mul_eq {F F' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) :
    ∫ x in (-1 : ℝ)..1, F x * Real.sin (2 * ω * x) =
      ((-F 1 + F (-1)) * Real.cos (2 * ω)) / (2 * ω) +
        (1 / (2 * ω)) * ∫ x in (-1 : ℝ)..1, F' x * Real.cos (2 * ω * x) := by
  have hv : ∀ x, HasDerivAt (fun t ↦ -Real.cos (2 * ω * t) / (2 * ω)) (Real.sin (2 * ω * x)) x :=
    fun x ↦ ((((Real.hasDerivAt_cos (2 * ω * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * ω))).neg).div_const (2 * ω)).congr_deriv
      (by field_simp [hω])
  rw [integral_mul_ibp_neg_one_one hderiv hcont hv (by fun_prop), mul_one,
    show 2 * ω * (-1 : ℝ) = -(2 * ω) by ring, Real.cos_neg,
    show (∫ x in (-1 : ℝ)..1, F' x * (-Real.cos (2 * ω * x) / (2 * ω))) =
      -(1 / (2 * ω)) * ∫ x in (-1 : ℝ)..1, F' x * Real.cos (2 * ω * x) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring]
  ring

private lemma abs_ibp_osc_le {F' : ℝ → ℝ} (a b ω : ℝ) (hω : ω ≠ 0)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) (B₁ : ℝ) (hB₁ : |B₁| ≤ 1)
    (B₂ : ℝ → ℝ) (hB₂c : Continuous B₂) (hB₂ : ∀ x, |B₂ x| ≤ 1) :
    |((a + b) * B₁) / (2 * ω)| +
        |(1 / (2 * ω)) * ∫ x in (-1 : ℝ)..1, F' x * B₂ x| ≤
      ((|a| + |b| + ∫ x in (-1 : ℝ)..1, |F' x|) / 2) / |ω| := by
  have hpos : 0 < 2 * |ω| := by positivity
  have hbnd1 : |((a + b) * B₁) / (2 * ω)| ≤ (|a| + |b|) / (2 * |ω|) := by
    rw [abs_div, abs_mul, abs_mul, Nat.abs_ofNat]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hB₁ (abs_nonneg _)).trans
        ((mul_one _).le.trans (abs_add_le _ _))) hpos.le
  have hbnd2 : |(1 / (2 * ω)) * ∫ x in (-1 : ℝ)..1, F' x * B₂ x| ≤
      (∫ x in (-1 : ℝ)..1, |F' x|) / (2 * |ω|) := by
    rw [abs_mul, abs_div, abs_one, abs_mul, Nat.abs_ofNat, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ((intervalIntegral.abs_integral_le_integral_abs
      (by norm_num)).trans <| intervalIntegral.integral_mono_on (by norm_num)
      ((hcont.mul hB₂c.continuousOn).abs.intervalIntegrable_of_Icc (by norm_num))
      (hcont.abs.intervalIntegrable_of_Icc (by norm_num)) fun x _ ↦ by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hB₂ x) (abs_nonneg _)).trans_eq
          (mul_one _)) hpos.le
  exact (add_le_add hbnd1 hbnd2).trans_eq (by rw [← add_div, div_div, mul_comm 2 |ω|])

/-- Quantitative $O(|\omega|^{-1})$ oscillatory integral bound for
$\int_{-1}^1 F(x) \cos(2\omega x)\, dx$ for any $C^1([-1, 1])$ envelope $F$ and $\omega \ne 0$. -/
theorem abs_integral_mul_cos_two_mul_le {F F' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) :
    |∫ x in (-1 : ℝ)..1, F x * Real.cos (2 * ω * x)| ≤
      ((|F 1| + |F (-1)| + ∫ x in (-1 : ℝ)..1, |F' x|) / 2) / |ω| := by
  rw [integral_mul_cos_two_mul_eq hω hderiv hcont]
  exact (abs_sub _ _).trans <| abs_ibp_osc_le (F 1) (F (-1)) ω hω hcont
    (Real.sin (2 * ω)) (Real.abs_sin_le_one _) (fun x ↦ Real.sin (2 * ω * x)) (by fun_prop)
    fun _ ↦ Real.abs_sin_le_one _

/-- Quantitative $O(|\omega|^{-1})$ oscillatory integral bound for
$\int_{-1}^1 F(x) \sin(2\omega x)\, dx$ for any $C^1([-1, 1])$ envelope $F$ and $\omega \ne 0$. -/
theorem abs_integral_mul_sin_two_mul_le {F F' : ℝ → ℝ} {ω : ℝ} (hω : ω ≠ 0)
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) :
    |∫ x in (-1 : ℝ)..1, F x * Real.sin (2 * ω * x)| ≤
      ((|F 1| + |F (-1)| + ∫ x in (-1 : ℝ)..1, |F' x|) / 2) / |ω| := by
  rw [integral_mul_sin_two_mul_eq hω hderiv hcont]
  have h := abs_ibp_osc_le (-F 1) (F (-1)) ω hω hcont (Real.cos (2 * ω))
    (Real.abs_cos_le_one _) (fun x ↦ Real.cos (2 * ω * x)) (by fun_prop)
    fun _ ↦ Real.abs_cos_le_one _
  rw [abs_neg] at h
  exact (abs_add_le _ _).trans h

private lemma tendsto_integral_mul_trig_two_mul_atTop {F : ℝ → ℝ} (trig : ℝ → ℝ) (C : ℝ)
    (hbnd : ∀ ω : ℝ, ω ≠ 0 → |∫ x in (-1 : ℝ)..1, F x * trig (2 * ω * x)| ≤ C / |ω|) :
    Tendsto (fun ω ↦ ∫ x in (-1 : ℝ)..1, F x * trig (2 * ω * x)) atTop (nhds 0) := by
  have hlim0 : Tendsto (fun ω : ℝ ↦ C * ω⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  have hlim : Tendsto (fun ω : ℝ ↦ C / |ω|) atTop (nhds 0) :=
    hlim0.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
                     rw [abs_of_pos (by linarith), div_eq_mul_inv])
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
  rw [Real.norm_eq_abs]; exact hbnd ω (by linarith)

/-- Decay to `0` as $\omega \to +\infty$ of $\int_{-1}^1 F(x) \cos(2\omega x)\, dx$ for any
$C^1([-1, 1])$ envelope $F$. -/
theorem tendsto_integral_mul_cos_two_mul_atTop {F F' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) :
    Tendsto (fun ω ↦ ∫ x in (-1 : ℝ)..1, F x * Real.cos (2 * ω * x)) atTop (nhds 0) :=
  tendsto_integral_mul_trig_two_mul_atTop Real.cos _ fun _ hω ↦
    abs_integral_mul_cos_two_mul_le hω hderiv hcont

/-- Decay to `0` as $\omega \to +\infty$ of $\int_{-1}^1 F(x) \sin(2\omega x)\, dx$ for any
$C^1([-1, 1])$ envelope $F$. -/
theorem tendsto_integral_mul_sin_two_mul_atTop {F F' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt F (F' x) (Icc (-1 : ℝ) 1) x)
    (hcont : ContinuousOn F' (Icc (-1 : ℝ) 1)) :
    Tendsto (fun ω ↦ ∫ x in (-1 : ℝ)..1, F x * Real.sin (2 * ω * x)) atTop (nhds 0) :=
  tendsto_integral_mul_trig_two_mul_atTop Real.sin _ fun _ hω ↦
    abs_integral_mul_sin_two_mul_le hω hderiv hcont

private lemma tendsto_poly_cos_two_mul_atTop (P : ℝ[X]) :
    Tendsto (fun ω ↦ ∫ x in (-1 : ℝ)..1, P.eval x * Real.cos (2 * ω * x)) atTop (nhds 0) :=
  tendsto_integral_mul_cos_two_mul_atTop
    (fun x _ ↦ (P.hasDerivAt x).hasDerivWithinAt) (derivative P).continuous.continuousOn

private lemma tendsto_poly_sin_two_mul_atTop (P : ℝ[X]) :
    Tendsto (fun ω ↦ ∫ x in (-1 : ℝ)..1, P.eval x * Real.sin (2 * ω * x)) atTop (nhds 0) :=
  tendsto_integral_mul_sin_two_mul_atTop
    (fun x _ ↦ (P.hasDerivAt x).hasDerivWithinAt) (derivative P).continuous.continuousOn

/-- Monomial-cosine Gram entry
$H^\omega_{i,j} = \langle x^i \cos(\omega x), x^j \cos(\omega x) \rangle$. -/
def monomialCosGram (ω : ℝ) (i j : ℕ) : ℝ :=
  oscInner (fun x ↦ x ^ i * Real.cos (ω * x)) (fun x ↦ x ^ j * Real.cos (ω * x))

lemma monomialCosGram_def (ω : ℝ) :
    monomialCosGram ω = fun i j ↦
      oscInner (fun x ↦ x ^ i * Real.cos (ω * x)) (fun x ↦ x ^ j * Real.cos (ω * x)) := by rfl

@[simp, grind =]
lemma monomialCosGram_apply (ω : ℝ) (i j : ℕ) :
    monomialCosGram ω i j =
      oscInner (fun x ↦ x ^ i * Real.cos (ω * x)) (fun x ↦ x ^ j * Real.cos (ω * x)) := by rfl

/-- As $\omega \to +\infty$, the monomial-cosine Gram entry $H^\omega_{i,j}$ converges to
$\frac{1}{2} \int_{-1}^1 x^{i+j}\, dx$. -/
theorem tendsto_monomialCosGram_atTop (i j : ℕ) :
    Tendsto (fun ω ↦ monomialCosGram ω i j) atTop
      (nhds ((1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ (i + j))) := by
  have heq : ∀ ω : ℝ, monomialCosGram ω i j =
      (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, x ^ (i + j)) +
        (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (X ^ (i + j) : ℝ[X]).eval x * Real.cos (2 * ω * x) := by
    intro ω; rw [monomialCosGram_apply, oscInner_def]
    have hfun : (fun x : ℝ ↦ (x ^ i * Real.cos (ω * x)) * (x ^ j * Real.cos (ω * x))) =
        fun x ↦ (1 / 2 : ℝ) * x ^ (i + j) +
          (1 / 2 : ℝ) * ((X ^ (i + j) : ℝ[X]).eval x * Real.cos (2 * ω * x)) := by
      ext x; have hcos := Real.cos_two_mul (ω * x)
      rw [eval_pow, eval_X, pow_add, show 2 * ω * x = 2 * (ω * x) by ring]
      linear_combination -(1 / 2 : ℝ) * (x ^ i * x ^ j) * hcos
    rw [hfun, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (i + j)).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        (1 / 2 : ℝ) * ((X ^ (i + j) : ℝ[X]).eval x * Real.cos (2 * ω * x))).intervalIntegrable
          (-1) 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [heq]
  simpa using tendsto_const_nhds.add ((tendsto_poly_cos_two_mul_atTop (X ^ (i + j))).const_mul _)

/-- Closed-form evaluation of half the $[-1, 1]$ monomial moment
$\frac{1}{2} \int_{-1}^1 x^{i+j}\, dx = \frac{1 + (-1)^{i+j}}{2(i + j + 1)}$. -/
theorem half_integral_pow_neg_one_one (i j : ℕ) :
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, x ^ (i + j)) =
      (1 + (-1 : ℝ) ^ (i + j)) / (2 * ((i + j : ℝ) + 1)) := by
  rw [integral_pow, one_pow, pow_succ (-1 : ℝ)]
  have hden : ((i + j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hden ⊢; field_simp [hden]; ring

/-- Parity split of half the $[-1, 1]$ monomial moment: equal to $\frac{1}{i + j + 1}$ when
`i + j` is even and `0` when `i + j` is odd. -/
theorem half_integral_pow_neg_one_one_parity (i j : ℕ) :
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, x ^ (i + j)) =
      if Even (i + j) then 1 / ((i + j : ℝ) + 1) else 0 := by
  rw [half_integral_pow_neg_one_one]
  have hden : (i + j : ℝ) + 1 ≠ 0 := by positivity
  split_ifs with heven
  · rw [heven.neg_one_pow]; field_simp [hden]; ring
  · rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow]; ring

/-- Square $N \times N$ monomial-cosine Gram matrix with $(i, j)$ entry
`monomialCosGram ω i.val j.val`. -/
def monomialCosGramMatrix (ω : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ monomialCosGram ω i.val j.val

lemma monomialCosGramMatrix_def (ω : ℝ) (N : ℕ) :
    monomialCosGramMatrix ω N = Matrix.of fun i j ↦ monomialCosGram ω i.val j.val := by rfl

@[simp, grind =]
lemma monomialCosGramMatrix_apply (ω : ℝ) (N : ℕ) (i j : Fin N) :
    monomialCosGramMatrix ω N i j = monomialCosGram ω i.val j.val := by rfl

/-- When `i + j` is even, the $(i, j)$ entry of `monomialCosGramMatrix ω N` converges to the
canonical Hilbert matrix entry `Matrix.hilbertMatrix ℝ N i j` as $\omega \to +\infty$. -/
theorem tendsto_monomialCosGram_even_eq_hilbertMatrix (N : ℕ) {i j : Fin N}
    (hij : Even (i.val + j.val)) :
    Tendsto (fun ω ↦ monomialCosGramMatrix ω N i j) atTop
      (nhds (Matrix.hilbertMatrix ℝ N i j)) := by
  have hlim := tendsto_monomialCosGram_atTop i.val j.val
  rw [half_integral_pow_neg_one_one_parity] at hlim
  simp only [hij, ↓reduceIte, one_div] at hlim
  simpa only [monomialCosGramMatrix_apply, Matrix.hilbertMatrix_apply] using hlim

/-- When `i + j` is odd, the $(i, j)$ entry of `monomialCosGramMatrix ω N` converges to `0` as
$\omega \to +\infty$. -/
theorem tendsto_monomialCosGram_odd_eq_zero (N : ℕ) {i j : Fin N}
    (hij : Odd (i.val + j.val)) :
    Tendsto (fun ω ↦ monomialCosGramMatrix ω N i j) atTop (nhds 0) := by
  have hlim := tendsto_monomialCosGram_atTop i.val j.val
  have hnot : ¬ Even (i.val + j.val) := Nat.not_even_iff_odd.mpr hij
  rw [half_integral_pow_neg_one_one_parity] at hlim
  simp only [hnot, ↓reduceIte] at hlim
  simpa only [monomialCosGramMatrix_apply] using hlim

/-- At $(i, j) = (0, 0)$, the $[-1, 1]$ monomial-cosine Gram limit is $1$, which differs from
$\frac{1}{2}$ of the canonical $[0, 1]$ Hilbert matrix entry `Matrix.hilbertMatrix ℝ 1 0 0`. -/
theorem monomialCosGram_limit_zero_zero_ne_half_hilbertMatrix :
    (1 / 2 : ℝ) * (∫ x in (-1 : ℝ)..1, x ^ (0 + 0)) ≠
      (1 / 2 : ℝ) * Matrix.hilbertMatrix ℝ 1 0 0 := by
  rw [half_integral_pow_neg_one_one_parity, Matrix.hilbertMatrix_apply]
  norm_num

private lemma oscInner_legendre_mul_trig_sq (ω : ℝ) (k j : ℕ) (trig : ℝ → ℝ) (s : ℝ)
    (hid : ∀ x, trig x * trig x = (1 + s * Real.cos (2 * ω * x)) * (1 / 2)) :
    oscInner (fun x ↦ (legendre k).eval x * trig x)
      (fun x ↦ (legendre j).eval x * trig x) =
    (oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre j).eval x) +
      s * oscInner (fun x ↦ (legendre k).eval x)
        (fun x ↦ (legendre j).eval x * Real.cos (2 * ω * x))) / 2 := by
  simp only [oscInner_def]
  have hfun : (fun x : ℝ ↦ ((legendre k).eval x * trig x) * ((legendre j).eval x * trig x)) =
      fun x ↦ ((legendre k).eval x * (legendre j).eval x +
        s * ((legendre k).eval x * ((legendre j).eval x * Real.cos (2 * ω * x)))) * (1 / 2) := by
    ext x; rw [show ((legendre k).eval x * trig x) * ((legendre j).eval x * trig x) =
      (legendre k).eval x * (legendre j).eval x * (trig x * trig x) by ring, hid x]; ring
  rw [hfun, intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ ↦
      (legendre k).eval x * (legendre j).eval x).intervalIntegrable (-1) 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      s * ((legendre k).eval x * ((legendre j).eval x * Real.cos (2 * ω * x)))).intervalIntegrable
        (-1) 1),
    intervalIntegral.integral_const_mul]
  ring

/-- Trigonometric half-sum reduction for $\langle P_k \cos(\omega x), P_j \cos(\omega x) \rangle$.
-/
theorem oscInner_legendre_cos_cos (ω : ℝ) (k j : ℕ) :
    oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.cos (ω * x)) =
    (oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre j).eval x) +
      oscInner (fun x ↦ (legendre k).eval x)
        (fun x ↦ (legendre j).eval x * Real.cos (2 * ω * x))) / 2 := by
  simpa using oscInner_legendre_mul_trig_sq ω k j (fun x ↦ Real.cos (ω * x)) 1 fun x ↦ by
    have := Real.cos_two_mul (ω * x); rw [show 2 * ω * x = 2 * (ω * x) by ring]
    linear_combination -(1 / 2 : ℝ) * this

/-- Trigonometric half-difference reduction for
$\langle P_k \sin(\omega x), P_j \sin(\omega x) \rangle$. -/
theorem oscInner_legendre_sin_sin (ω : ℝ) (k j : ℕ) :
    oscInner (fun x ↦ (legendre k).eval x * Real.sin (ω * x))
      (fun x ↦ (legendre j).eval x * Real.sin (ω * x)) =
    (oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre j).eval x) -
      oscInner (fun x ↦ (legendre k).eval x)
        (fun x ↦ (legendre j).eval x * Real.cos (2 * ω * x))) / 2 := by
  simpa [sub_eq_add_neg] using
    oscInner_legendre_mul_trig_sq ω k j (fun x ↦ Real.sin (ω * x)) (-1) fun x ↦ by
      have h1 := Real.cos_two_mul' (ω * x); have h2 := Real.sin_sq_add_cos_sq (ω * x)
      rw [show 2 * ω * x = 2 * (ω * x) by ring]
      linear_combination (1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * h1

/-- Double-angle reduction for $\langle P_k \cos(\omega x), P_j \sin(\omega x) \rangle$. -/
theorem oscInner_legendre_cos_sin (ω : ℝ) (k j : ℕ) :
    oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.sin (ω * x)) =
    oscInner (fun x ↦ (legendre k).eval x)
      (fun x ↦ (legendre j).eval x * Real.sin (2 * ω * x)) / 2 := by
  simp only [oscInner_def]
  have hfun : (fun x : ℝ ↦
      ((legendre k).eval x * Real.cos (ω * x)) * ((legendre j).eval x * Real.sin (ω * x))) =
      fun x ↦ ((legendre k).eval x * ((legendre j).eval x * Real.sin (2 * ω * x))) *
        (1 / 2 : ℝ) := by
    ext x; rw [show 2 * ω * x = 2 * (ω * x) by ring, Real.sin_two_mul]; ring
  rw [hfun, intervalIntegral.integral_mul_const]; ring

/-- Half the squared $L^2([-1, 1])$ norm of `legendre k` equals $\frac{1}{2k + 1}$. -/
theorem oscInner_legendre_self_div_two (k : ℕ) :
    oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre k).eval x) / 2 =
      1 / (2 * (k : ℝ) + 1) := by
  rw [oscInner_def, integral_legendre_mul_legendre]
  simp only [↓reduceIte]
  have hden : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

private lemma tendsto_oscInner_legendre_cos_two_mul_atTop (k j : ℕ) :
    Tendsto (fun ω ↦ oscInner (fun x ↦ (legendre k).eval x)
      (fun x ↦ (legendre j).eval x * Real.cos (2 * ω * x))) atTop (nhds 0) := by
  simpa [oscInner_def, eval_mul, mul_assoc] using
    tendsto_poly_cos_two_mul_atTop (legendre k * legendre j)

/-- Asymptotic orthogonality of $\{P_k(x)\cos(\omega x)\}$ as $\omega \to +\infty$, converging to
$\delta_{kj} \|P_k\|^2 / 2$. -/
theorem tendsto_oscInner_legendre_cos_cos_atTop (k j : ℕ) :
    Tendsto (fun ω ↦ oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.cos (ω * x))) atTop
      (nhds (if k = j then
        oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre k).eval x) / 2 else 0)) := by
  simp_rw [oscInner_legendre_cos_cos]
  have hval : (oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre j).eval x) + 0) / 2 =
      if k = j then
        oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre k).eval x) / 2 else 0 := by
    rw [add_zero]; split_ifs with hkj
    · subst hkj; rfl
    · rw [oscInner_def, integral_legendre_mul_legendre]; simp [hkj]
  rw [← hval]
  exact ((tendsto_const_nhds (x := oscInner (fun x ↦ (legendre k).eval x)
    (fun x ↦ (legendre j).eval x))).add
      (tendsto_oscInner_legendre_cos_two_mul_atTop k j)).div_const 2

/-- Asymptotic orthogonality of $\{P_k(x)\cos(\omega x)\}$ as $\omega \to +\infty$ with closed-form
limit $\delta_{kj} / (2k + 1)$. -/
theorem tendsto_oscInner_legendre_cos_cos_atTop_closed (k j : ℕ) :
    Tendsto (fun ω ↦ oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.cos (ω * x))) atTop
      (nhds (if k = j then 1 / (2 * (k : ℝ) + 1) else 0)) := by
  rw [← oscInner_legendre_self_div_two]; exact tendsto_oscInner_legendre_cos_cos_atTop k j

/-- Asymptotic orthogonality of $\{P_k(x)\sin(\omega x)\}$ as $\omega \to +\infty$, converging to
$\delta_{kj} / (2k + 1)$. -/
theorem tendsto_oscInner_legendre_sin_sin_atTop (k j : ℕ) :
    Tendsto (fun ω ↦ oscInner (fun x ↦ (legendre k).eval x * Real.sin (ω * x))
      (fun x ↦ (legendre j).eval x * Real.sin (ω * x))) atTop
      (nhds (if k = j then 1 / (2 * (k : ℝ) + 1) else 0)) := by
  simp_rw [oscInner_legendre_sin_sin]
  have hval : (oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre j).eval x) - 0) / 2 =
      if k = j then 1 / (2 * (k : ℝ) + 1) else 0 := by
    rw [sub_zero]; split_ifs with hkj
    · subst hkj; exact oscInner_legendre_self_div_two k
    · rw [oscInner_def, integral_legendre_mul_legendre]; simp [hkj]
  rw [← hval]
  exact ((tendsto_const_nhds (x := oscInner (fun x ↦ (legendre k).eval x)
    (fun x ↦ (legendre j).eval x))).sub
      (tendsto_oscInner_legendre_cos_two_mul_atTop k j)).div_const 2

/-- Asymptotic mutual orthogonality of $P_k(x)\cos(\omega x)$ and $P_j(x)\sin(\omega x)$ as
$\omega \to +\infty$. -/
theorem tendsto_oscInner_legendre_cos_sin_atTop (k j : ℕ) :
    Tendsto (fun ω ↦ oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.sin (ω * x))) atTop (nhds 0) := by
  simp_rw [oscInner_legendre_cos_sin]
  have hosc : Tendsto (fun ω ↦ oscInner (fun x ↦ (legendre k).eval x)
      (fun x ↦ (legendre j).eval x * Real.sin (2 * ω * x))) atTop (nhds 0) := by
    simpa [oscInner_def, eval_mul, mul_assoc] using
      tendsto_poly_sin_two_mul_atTop (legendre k * legendre j)
  simpa using hosc.div_const (2 : ℝ)

end AsymptoticOrthogonality

section MomentMatrices

/-- Moment entry $M1_{j,k} = \langle P_j, P_k \rangle$. -/
def oscM1 (j k : ℕ) : ℝ := oscInner (fun x ↦ (legendre j).eval x) (fun x ↦ (legendre k).eval x)
/-- Moment entry $M2_{j,k} = \langle P_j(x)\cos(\omega x), P_k(x)\sin(\omega x) \rangle$. -/
def oscM2 (ω : ℝ) (j k : ℕ) : ℝ :=
  oscInner (fun x ↦ (legendre j).eval x * Real.cos (ω * x))
    (fun x ↦ (legendre k).eval x * Real.sin (ω * x))
/-- Moment entry $M3_{j,k} = \langle P_j(x)\cos(\omega x), P_k(x)\cos(\omega x) \rangle$. -/
def oscM3 (ω : ℝ) (j k : ℕ) : ℝ :=
  oscInner (fun x ↦ (legendre j).eval x * Real.cos (ω * x))
    (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
/-- Moment entry $M4_{j,k} = \langle P_j(x)\sin(\omega x), P_k(x)\sin(\omega x) \rangle$. -/
def oscM4 (ω : ℝ) (j k : ℕ) : ℝ :=
  oscInner (fun x ↦ (legendre j).eval x * Real.sin (ω * x))
    (fun x ↦ (legendre k).eval x * Real.sin (ω * x))
/-- Moment entry $M5_{j,k} = \langle P_j(x), P_k(x)\cos(2\omega x) \rangle$. -/
def oscM5 (ω : ℝ) (j k : ℕ) : ℝ :=
  oscInner (fun x ↦ (legendre j).eval x) (fun x ↦ (legendre k).eval x * Real.cos (2 * ω * x))
/-- Moment entry $M6_{j,k} = \langle P_j(x), P_k(x)\sin(2\omega x) \rangle$. -/
def oscM6 (ω : ℝ) (j k : ℕ) : ℝ :=
  oscInner (fun x ↦ (legendre j).eval x) (fun x ↦ (legendre k).eval x * Real.sin (2 * ω * x))

lemma oscM1_def (j k : ℕ) :
    oscM1 j k =
      oscInner (fun x ↦ (legendre j).eval x) (fun x ↦ (legendre k).eval x) := by rfl
lemma oscM2_def (ω : ℝ) (j k : ℕ) :
    oscM2 ω j k = oscInner (fun x ↦ (legendre j).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre k).eval x * Real.sin (ω * x)) := by rfl
lemma oscM3_def (ω : ℝ) (j k : ℕ) :
    oscM3 ω j k = oscInner (fun x ↦ (legendre j).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre k).eval x * Real.cos (ω * x)) := by rfl
lemma oscM4_def (ω : ℝ) (j k : ℕ) :
    oscM4 ω j k = oscInner (fun x ↦ (legendre j).eval x * Real.sin (ω * x))
      (fun x ↦ (legendre k).eval x * Real.sin (ω * x)) := by rfl
lemma oscM5_def (ω : ℝ) (j k : ℕ) :
    oscM5 ω j k = oscInner (fun x ↦ (legendre j).eval x)
      (fun x ↦ (legendre k).eval x * Real.cos (2 * ω * x)) := by rfl
lemma oscM6_def (ω : ℝ) (j k : ℕ) :
    oscM6 ω j k = oscInner (fun x ↦ (legendre j).eval x)
      (fun x ↦ (legendre k).eval x * Real.sin (2 * ω * x)) := by rfl

/-- Rectangular $R \times C$ moment matrix `M1`. -/
def oscMatrixM1 (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ := Matrix.of fun i l ↦ oscM1 i.val l.val
/-- Rectangular $R \times C$ moment matrix `M2`. -/
def oscMatrixM2 (ω : ℝ) (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ :=
  Matrix.of fun i l ↦ oscM2 ω i.val l.val
/-- Rectangular $R \times C$ moment matrix `M3`. -/
def oscMatrixM3 (ω : ℝ) (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ :=
  Matrix.of fun i l ↦ oscM3 ω i.val l.val
/-- Rectangular $R \times C$ moment matrix `M4`. -/
def oscMatrixM4 (ω : ℝ) (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ :=
  Matrix.of fun i l ↦ oscM4 ω i.val l.val
/-- Rectangular $R \times C$ moment matrix `M5`. -/
def oscMatrixM5 (ω : ℝ) (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ :=
  Matrix.of fun i l ↦ oscM5 ω i.val l.val
/-- Rectangular $R \times C$ moment matrix `M6`. -/
def oscMatrixM6 (ω : ℝ) (R C : ℕ) : Matrix (Fin R) (Fin C) ℝ :=
  Matrix.of fun i l ↦ oscM6 ω i.val l.val

lemma oscMatrixM1_def (R C : ℕ) :
    oscMatrixM1 R C = Matrix.of fun i l ↦ oscM1 i.val l.val := by rfl
lemma oscMatrixM2_def (ω : ℝ) (R C : ℕ) :
    oscMatrixM2 ω R C = Matrix.of fun i l ↦ oscM2 ω i.val l.val := by rfl
lemma oscMatrixM3_def (ω : ℝ) (R C : ℕ) :
    oscMatrixM3 ω R C = Matrix.of fun i l ↦ oscM3 ω i.val l.val := by rfl
lemma oscMatrixM4_def (ω : ℝ) (R C : ℕ) :
    oscMatrixM4 ω R C = Matrix.of fun i l ↦ oscM4 ω i.val l.val := by rfl
lemma oscMatrixM5_def (ω : ℝ) (R C : ℕ) :
    oscMatrixM5 ω R C = Matrix.of fun i l ↦ oscM5 ω i.val l.val := by rfl
lemma oscMatrixM6_def (ω : ℝ) (R C : ℕ) :
    oscMatrixM6 ω R C = Matrix.of fun i l ↦ oscM6 ω i.val l.val := by rfl

@[simp, grind =] lemma oscMatrixM1_apply (R C : ℕ) (i : Fin R) (l : Fin C) :
    oscMatrixM1 R C i l = oscM1 i.val l.val := by rfl
@[simp, grind =] lemma oscMatrixM2_apply (ω : ℝ) (R C : ℕ) (i : Fin R) (l : Fin C) :
    oscMatrixM2 ω R C i l = oscM2 ω i.val l.val := by rfl
@[simp, grind =] lemma oscMatrixM3_apply (ω : ℝ) (R C : ℕ) (i : Fin R) (l : Fin C) :
    oscMatrixM3 ω R C i l = oscM3 ω i.val l.val := by rfl
@[simp, grind =] lemma oscMatrixM4_apply (ω : ℝ) (R C : ℕ) (i : Fin R) (l : Fin C) :
    oscMatrixM4 ω R C i l = oscM4 ω i.val l.val := by rfl
@[simp, grind =] lemma oscMatrixM5_apply (ω : ℝ) (R C : ℕ) (i : Fin R) (l : Fin C) :
    oscMatrixM5 ω R C i l = oscM5 ω i.val l.val := by rfl
@[simp, grind =] lemma oscMatrixM6_apply (ω : ℝ) (R C : ℕ) (i : Fin R) (l : Fin C) :
    oscMatrixM6 ω R C i l = oscM6 ω i.val l.val := by rfl

/-- Symmetry of `oscM1`. -/
theorem oscM1_symm (j k : ℕ) : oscM1 j k = oscM1 k j := by rw [oscM1_def]; exact oscInner_comm _ _
/-- Symmetry of `oscM2`. -/
theorem oscM2_symm (ω : ℝ) (j k : ℕ) : oscM2 ω j k = oscM2 ω k j := by
  simp only [oscM2_def, oscInner_def]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
/-- Symmetry of `oscM3`. -/
theorem oscM3_symm (ω : ℝ) (j k : ℕ) : oscM3 ω j k = oscM3 ω k j := by
  rw [oscM3_def]; exact oscInner_comm _ _
/-- Symmetry of `oscM4`. -/
theorem oscM4_symm (ω : ℝ) (j k : ℕ) : oscM4 ω j k = oscM4 ω k j := by
  rw [oscM4_def]; exact oscInner_comm _ _
/-- Symmetry of `oscM5`. -/
theorem oscM5_symm (ω : ℝ) (j k : ℕ) : oscM5 ω j k = oscM5 ω k j := by
  simp only [oscM5_def, oscInner_def]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
/-- Symmetry of `oscM6`. -/
theorem oscM6_symm (ω : ℝ) (j k : ℕ) : oscM6 ω j k = oscM6 ω k j := by
  simp only [oscM6_def, oscInner_def]; exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Matrix symmetry of square `oscMatrixM1 N N`. -/
theorem isSymm_oscMatrixM1 (N : ℕ) : (oscMatrixM1 N N).IsSymm :=
  Matrix.IsSymm.ext fun i l ↦ oscM1_symm l.val i.val
/-- Matrix symmetry of square `oscMatrixM2 ω N N`. -/
theorem isSymm_oscMatrixM2 (ω : ℝ) (N : ℕ) : (oscMatrixM2 ω N N).IsSymm :=
  Matrix.IsSymm.ext fun i l ↦ oscM2_symm ω l.val i.val
/-- Matrix symmetry of square `oscMatrixM3 ω N N`. -/
theorem isSymm_oscMatrixM3 (ω : ℝ) (N : ℕ) : (oscMatrixM3 ω N N).IsSymm :=
  Matrix.IsSymm.ext fun i l ↦ oscM3_symm ω l.val i.val
/-- Matrix symmetry of square `oscMatrixM4 ω N N`. -/
theorem isSymm_oscMatrixM4 (ω : ℝ) (N : ℕ) : (oscMatrixM4 ω N N).IsSymm :=
  Matrix.IsSymm.ext fun i l ↦ oscM4_symm ω l.val i.val
/-- Matrix symmetry of square `oscMatrixM5 ω N N`. -/
theorem isSymm_oscMatrixM5 (ω : ℝ) (N : ℕ) : (oscMatrixM5 ω N N).IsSymm :=
  Matrix.IsSymm.ext fun i l ↦ oscM5_symm ω l.val i.val
/-- Matrix symmetry of square `oscMatrixM6 ω N N`. -/
theorem isSymm_oscMatrixM6 (ω : ℝ) (N : ℕ) : (oscMatrixM6 ω N N).IsSymm :=
  Matrix.IsSymm.ext fun i l ↦ oscM6_symm ω l.val i.val

/-- Closed-form diagonal evaluation of `oscM1`: $M1_{j,k} = \delta_{jk} \frac{2}{2k + 1}$. -/
@[grind =]
theorem oscM1_eq (j k : ℕ) : oscM1 j k = if j = k then 2 / (2 * (k : ℝ) + 1) else 0 := by
  rw [oscM1_def, oscInner_def, integral_legendre_mul_legendre]
  split_ifs with hjk <;> [subst hjk; skip] <;> rfl

/-- Diagonal matrix representation of square `oscMatrixM1 N N`:
$M1_{j,k} = \delta_{jk} \frac{2}{2k + 1}$. -/
theorem oscMatrixM1_eq_diagonal (N : ℕ) :
    oscMatrixM1 N N = Matrix.diagonal (fun k : Fin N ↦ 2 / (2 * (k.val : ℝ) + 1)) := by
  ext i l; simp only [oscMatrixM1_apply, oscM1_eq, Matrix.diagonal_apply, Fin.val_inj]
  split_ifs with h <;> [subst h; skip] <;> rfl

/-- Diagonal evaluation of `oscM1` in terms of the squared norm $\langle P_k, P_k \rangle$. -/
theorem oscM1_eq_oscInner_self (j k : ℕ) :
    oscM1 j k = if j = k then
      oscInner (fun x ↦ (legendre k).eval x) (fun x ↦ (legendre k).eval x) else 0 := by
  rw [oscM1_eq]; split_ifs with hjk
  · rw [oscInner_def, integral_legendre_mul_legendre]; simp
  · rfl

/-- Algebraic reduction $M2_{j,k} = M6_{j,k} / 2$. -/
@[grind =]
theorem oscM2_eq (ω : ℝ) (j k : ℕ) : oscM2 ω j k = oscM6 ω j k / 2 := by
  rw [oscM2_def, oscM6_def]; exact oscInner_legendre_cos_sin ω j k

/-- Algebraic reduction $M3_{j,k} = M1_{j,k} / 2 + M5_{j,k} / 2$. -/
@[grind =]
theorem oscM3_eq (ω : ℝ) (j k : ℕ) : oscM3 ω j k = oscM1 j k / 2 + oscM5 ω j k / 2 := by
  rw [oscM3_def, oscInner_legendre_cos_cos, oscM1_def, oscM5_def, add_div]

/-- Algebraic reduction $M4_{j,k} = M1_{j,k} / 2 - M5_{j,k} / 2$. -/
@[grind =]
theorem oscM4_eq (ω : ℝ) (j k : ℕ) : oscM4 ω j k = oscM1 j k / 2 - oscM5 ω j k / 2 := by
  rw [oscM4_def, oscInner_legendre_sin_sin, oscM1_def, oscM5_def, sub_div]

private lemma integral_derivative_legendre_mul (m k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (-1 : ℝ)..1, (derivative (legendre m)).eval x * ((legendre k).eval x * g x) =
      ∑ l ∈ Finset.range ((m + 1) / 2),
        (2 * ((m - 1 - 2 * l : ℕ) : ℝ) + 1) *
          oscInner (fun x ↦ (legendre (m - 1 - 2 * l)).eval x)
            (fun x ↦ (legendre k).eval x * g x) := by
  have heq : (fun x : ℝ ↦ (derivative (legendre m)).eval x * ((legendre k).eval x * g x)) =
      fun x ↦ ∑ l ∈ Finset.range ((m + 1) / 2), (2 * ((m - 1 - 2 * l : ℕ) : ℝ) + 1) *
        ((legendre (m - 1 - 2 * l)).eval x * ((legendre k).eval x * g x)) := by
    ext x; rw [derivative_legendre_eq_sum m, eval_finsetSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [eval_mul, eval_C]; ring
  rw [heq, intervalIntegral.integral_finsetSum fun l _ ↦
    ((by fun_prop : Continuous fun x : ℝ ↦ (2 * ((m - 1 - 2 * l : ℕ) : ℝ) + 1) *
      ((legendre (m - 1 - 2 * l)).eval x * ((legendre k).eval x * g x))).intervalIntegrable (-1) 1)]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [intervalIntegral.integral_const_mul, ← oscInner_def]

private lemma integral_deriv_prod_legendre_mul (j k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (-1 : ℝ)..1,
      ((derivative (legendre j)).eval x * (legendre k).eval x +
        (legendre j).eval x * (derivative (legendre k)).eval x) * g x =
      (∑ l ∈ Finset.range ((j + 1) / 2),
        (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) *
          oscInner (fun x ↦ (legendre (j - 1 - 2 * l)).eval x)
            (fun x ↦ (legendre k).eval x * g x)) +
      ∑ l ∈ Finset.range ((k + 1) / 2),
        (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) *
          oscInner (fun x ↦ (legendre j).eval x)
            (fun x ↦ (legendre (k - 1 - 2 * l)).eval x * g x) := by
  have hsplit : (fun x : ℝ ↦
      ((derivative (legendre j)).eval x * (legendre k).eval x +
        (legendre j).eval x * (derivative (legendre k)).eval x) * g x) =
      fun x ↦ (derivative (legendre j)).eval x * ((legendre k).eval x * g x) +
        (derivative (legendre k)).eval x * ((legendre j).eval x * g x) := by ext x; ring
  have hint : ∀ a b : ℕ, IntervalIntegrable
      (fun x : ℝ ↦ (derivative (legendre a)).eval x * ((legendre b).eval x * g x))
      volume (-1) 1 := fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  rw [hsplit, intervalIntegral.integral_add (hint j k) (hint k j),
    integral_derivative_legendre_mul j k hg, integral_derivative_legendre_mul k j hg]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [oscInner_def]; congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-- Coupled skew-diagonal recurrence for $M5_{j,k}$ in terms of lower skew-diagonals of $M6$, valid
for every $\omega \ne 0$ and all $j, k \in \mathbb{N}$. -/
theorem oscM5_eq {ω : ℝ} (hω : ω ≠ 0) (j k : ℕ) :
    oscM5 ω j k =
      ((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω (j - 1 - 2 * l) k -
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω j (k - 1 - 2 * l) := by
  rw [oscM5_def, oscInner_def, show (fun x : ℝ ↦
      (legendre j).eval x * ((legendre k).eval x * Real.cos (2 * ω * x))) =
      fun x ↦ ((legendre j).eval x * (legendre k).eval x) * Real.cos (2 * ω * x) by ext x; ring,
    integral_mul_cos_two_mul_eq (F := fun x ↦ (legendre j).eval x * (legendre k).eval x) hω
      (fun x _ ↦ (((legendre j).hasDerivAt x).mul ((legendre k).hasDerivAt x)).hasDerivWithinAt)
      (by fun_prop),
    legendre_eval_one, legendre_eval_one, mul_one, legendre_eval_neg_one, legendre_eval_neg_one,
    ← pow_add, integral_deriv_prod_legendre_mul j k (by fun_prop)]
  simp only [oscM6_def]; ring

/-- Coupled skew-diagonal recurrence for $M6_{j,k}$ in terms of lower skew-diagonals of $M5$, valid
for every $\omega \ne 0$ and all $j, k \in \mathbb{N}$. -/
theorem oscM6_eq {ω : ℝ} (hω : ω ≠ 0) (j k : ℕ) :
    oscM6 ω j k =
      ((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM5 ω (j - 1 - 2 * l) k +
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM5 ω j (k - 1 - 2 * l) := by
  rw [oscM6_def, oscInner_def, show (fun x : ℝ ↦
      (legendre j).eval x * ((legendre k).eval x * Real.sin (2 * ω * x))) =
      fun x ↦ ((legendre j).eval x * (legendre k).eval x) * Real.sin (2 * ω * x) by ext x; ring,
    integral_mul_sin_two_mul_eq (F := fun x ↦ (legendre j).eval x * (legendre k).eval x) hω
      (fun x _ ↦ (((legendre j).hasDerivAt x).mul ((legendre k).hasDerivAt x)).hasDerivWithinAt)
      (by fun_prop),
    legendre_eval_one, legendre_eval_one, mul_one, legendre_eval_neg_one, legendre_eval_neg_one,
    ← pow_add, integral_deriv_prod_legendre_mul j k (by fun_prop)]
  simp only [oscM5_def]; ring

private lemma sin_cos_two_mul_of_two_pi_mul_int {ω : ℝ} {m : ℤ} (hm : m ≠ 0)
    (hω : ω = 2 * π * (m : ℝ)) : ω ≠ 0 ∧ Real.sin (2 * ω) = 0 ∧ Real.cos (2 * ω) = 1 := by
  refine ⟨by rw [hω]; exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm), ?_, ?_⟩
  · rw [show 2 * ω = ((4 * m : ℤ) : ℝ) * π by rw [hω]; push_cast; ring]
    exact Real.sin_int_mul_pi (4 * m)
  · rw [show 2 * ω = 2 * (m : ℝ) * (2 * π) by rw [hω]; ring]
    simpa using Real.cos_periodic.int_mul (2 * m) 0

/-- Resonant specialization of `oscM5_eq` for $\omega = 2\pi m$ ($m \in \mathbb{Z}$, $m \ne 0$),
where $\sin(2\omega) = 0$ eliminates the boundary term. -/
theorem oscM5_eq_of_two_pi_mul_int {ω : ℝ} {m : ℤ} (hm : m ≠ 0) (hω : ω = 2 * π * (m : ℝ))
    (j k : ℕ) :
    oscM5 ω j k =
      -(1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω (j - 1 - 2 * l) k -
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω j (k - 1 - 2 * l) := by
  have ⟨hω_ne, hsin, _⟩ := sin_cos_two_mul_of_two_pi_mul_int hm hω
  rw [oscM5_eq hω_ne j k, hsin]; ring

/-- Resonant specialization of `oscM6_eq` for $\omega = 2\pi m$ ($m \in \mathbb{Z}$, $m \ne 0$),
where $\cos(2\omega) = 1$. -/
theorem oscM6_eq_of_two_pi_mul_int {ω : ℝ} {m : ℤ} (hm : m ≠ 0) (hω : ω = 2 * π * (m : ℝ))
    (j k : ℕ) :
    oscM6 ω j k =
      (-1 + (-1 : ℝ) ^ (j + k)) / (2 * ω) +
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
          (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM5 ω (j - 1 - 2 * l) k +
        (1 / (2 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
          (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM5 ω j (k - 1 - 2 * l) := by
  have ⟨hω_ne, _, hcos⟩ := sin_cos_two_mul_of_two_pi_mul_int hm hω
  rw [oscM6_eq hω_ne j k, hcos, mul_one]

/-- Constructive skew-diagonal algorithm populating `(M5_{j,k}, M6_{j,k})` by well-founded
recursion on `j + k`, using only the boundary evaluations and strictly earlier skew-diagonals. -/
def skewDiagM5M6 (ω : ℝ) (j k : ℕ) : ℝ × ℝ :=
  (((1 + (-1 : ℝ) ^ (j + k)) * Real.sin (2 * ω)) / (2 * ω) -
      (1 / (2 * ω)) * ∑ l ∈ (Finset.range ((j + 1) / 2)).attach,
        (2 * ((j - 1 - 2 * l.1 : ℕ) : ℝ) + 1) * (skewDiagM5M6 ω (j - 1 - 2 * l.1) k).2 -
      (1 / (2 * ω)) * ∑ l ∈ (Finset.range ((k + 1) / 2)).attach,
        (2 * ((k - 1 - 2 * l.1 : ℕ) : ℝ) + 1) * (skewDiagM5M6 ω j (k - 1 - 2 * l.1)).2,
    ((-1 + (-1 : ℝ) ^ (j + k)) * Real.cos (2 * ω)) / (2 * ω) +
      (1 / (2 * ω)) * ∑ l ∈ (Finset.range ((j + 1) / 2)).attach,
        (2 * ((j - 1 - 2 * l.1 : ℕ) : ℝ) + 1) * (skewDiagM5M6 ω (j - 1 - 2 * l.1) k).1 +
      (1 / (2 * ω)) * ∑ l ∈ (Finset.range ((k + 1) / 2)).attach,
        (2 * ((k - 1 - 2 * l.1 : ℕ) : ℝ) + 1) * (skewDiagM5M6 ω j (k - 1 - 2 * l.1)).1)
termination_by j + k
decreasing_by all_goals have := Finset.mem_range.mp l.2; omega

/-- Correctness of the constructive skew-diagonal recursion: for every $\omega \ne 0$ and all
$j, k \in \mathbb{N}$, `skewDiagM5M6 ω j k = (oscM5 ω j k, oscM6 ω j k)`. -/
theorem skewDiagM5M6_eq {ω : ℝ} (hω : ω ≠ 0) (j k : ℕ) :
    skewDiagM5M6 ω j k = (oscM5 ω j k, oscM6 ω j k) := by
  have hind : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      skewDiagM5M6 ω a b = (oscM5 ω a b, oscM6 ω a b) := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro a b hab; rw [skewDiagM5M6]
      have hsum (n : ℕ) (f : ℕ → ℝ × ℝ) (g : ℕ → ℝ) (proj : ℝ × ℝ → ℝ)
          (hp : ∀ l ∈ (Finset.range ((n + 1) / 2)).attach,
            proj (f (n - 1 - 2 * l.1)) = g (n - 1 - 2 * l.1)) :
          ∑ l ∈ (Finset.range ((n + 1) / 2)).attach,
            (2 * ((n - 1 - 2 * l.1 : ℕ) : ℝ) + 1) * proj (f (n - 1 - 2 * l.1)) =
          ∑ l ∈ Finset.range ((n + 1) / 2),
            (2 * ((n - 1 - 2 * l : ℕ) : ℝ) + 1) * g (n - 1 - 2 * l) :=
        (Finset.sum_congr rfl fun l hl ↦ by rw [hp l hl]).trans
          (Finset.sum_attach (Finset.range ((n + 1) / 2))
            fun l ↦ (2 * ((n - 1 - 2 * l : ℕ) : ℝ) + 1) * g (n - 1 - 2 * l))
      ext <;> dsimp only
      · rw [hsum a (fun r ↦ skewDiagM5M6 ω r b) (fun r ↦ oscM6 ω r b) Prod.snd (fun l _ ↦ by
            have := Finset.mem_range.mp l.2; rw [ih ((a - 1 - 2 * l.1) + b) (by omega) _ _ rfl]),
          hsum b (fun r ↦ skewDiagM5M6 ω a r) (fun r ↦ oscM6 ω a r) Prod.snd (fun l _ ↦ by
            have := Finset.mem_range.mp l.2; rw [ih (a + (b - 1 - 2 * l.1)) (by omega) _ _ rfl]),
          ← oscM5_eq hω a b]
      · rw [hsum a (fun r ↦ skewDiagM5M6 ω r b) (fun r ↦ oscM5 ω r b) Prod.fst (fun l _ ↦ by
            have := Finset.mem_range.mp l.2; rw [ih ((a - 1 - 2 * l.1) + b) (by omega) _ _ rfl]),
          hsum b (fun r ↦ skewDiagM5M6 ω a r) (fun r ↦ oscM5 ω a r) Prod.fst (fun l _ ↦ by
            have := Finset.mem_range.mp l.2; rw [ih (a + (b - 1 - 2 * l.1)) (by omega) _ _ rfl]),
          ← oscM6_eq hω a b]
  exact hind (j + k) j k rfl

/-- Symmetry of the skew-diagonal recursion output `(M5_{j,k}, M6_{j,k})` for every
$\omega \ne 0$. -/
theorem skewDiagM5M6_symm {ω : ℝ} (hω : ω ≠ 0) (j k : ℕ) :
    skewDiagM5M6 ω j k = skewDiagM5M6 ω k j := by
  rw [skewDiagM5M6_eq hω j k, skewDiagM5M6_eq hω k j, oscM5_symm, oscM6_symm]

end MomentMatrices

section RepairedExpansionAndCounterexample

/-- Repaired Legendre-cosine inner product expansion for general $\omega \ne 0$, retaining the
exact boundary term with denominator $4\omega$ and the unduplicated $1/(4\omega)$ factor on both
sums. -/
theorem oscM3_eq_sum_oscM6 {ω : ℝ} (hω : ω ≠ 0) (k j : ℕ) :
    oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.cos (ω * x)) =
    (if k = j then oscM1 k k / 2 else 0) +
      ((1 + (-1 : ℝ) ^ (k + j)) * Real.sin (2 * ω)) / (4 * ω) -
      (1 / (4 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
        (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω (k - 1 - 2 * l) j -
      (1 / (4 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
        (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω k (j - 1 - 2 * l) := by
  rw [← oscM3_def, oscM3_eq, oscM5_eq hω k j]
  have hm1 : oscM1 k j / 2 = if k = j then oscM1 k k / 2 else 0 := by
    split_ifs with hkj
    · subst hkj; rfl
    · simp [oscM1_eq, hkj]
  rw [hm1]; field_simp [hω]; ring

/-- Resonant specialization of `oscM3_eq_sum_oscM6` for $\omega = 2\pi m$
($m \in \mathbb{Z}$, $m \ne 0$), where the boundary term vanishes and both sums carry the single
factor $1/(4\omega)$. -/
theorem oscM3_eq_sum_oscM6_of_two_pi_mul_int {ω : ℝ} {m : ℤ} (hm : m ≠ 0)
    (hω : ω = 2 * π * (m : ℝ)) (k j : ℕ) :
    oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
      (fun x ↦ (legendre j).eval x * Real.cos (ω * x)) =
    (if k = j then oscM1 k k / 2 else 0) -
      (1 / (4 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
        (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω (k - 1 - 2 * l) j -
      (1 / (4 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
        (2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω k (j - 1 - 2 * l) := by
  have ⟨hω_ne, hsin, _⟩ := sin_cos_two_mul_of_two_pi_mul_int hm hω
  rw [oscM3_eq_sum_oscM6 hω_ne k j, hsin]; ring

/-- Concrete evaluation $M6_{1,0}(2\pi) = \int_{-1}^1 x \sin(4\pi x)\, dx = -\frac{1}{2\pi}$. -/
theorem oscM6_two_pi_one_zero : oscM6 (2 * π) 1 0 = -1 / (2 * π) := by
  have h00 : oscM5 (2 * π) 0 0 = 0 := by
    simpa using oscM5_eq_of_two_pi_mul_int (ω := 2 * π) (m := 1) one_ne_zero (by simp) 0 0
  have h10 := oscM6_eq_of_two_pi_mul_int (ω := 2 * π) (m := 1) one_ne_zero (by simp) 1 0
  simp only [show (1 + 1) / 2 = 1 by omega, show (0 + 1) / 2 = 0 by omega, Finset.range_one,
    Finset.sum_singleton, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.sub_self, h00,
    add_zero] at h10
  rw [h10]; have hpi : π ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring

/-- Explicit counterexample at the resonant frequency $\omega = 2\pi$ ($m = 1$) and $k = j = 1$
demonstrating that duplicating the $\frac{1}{4\omega}$ prefactor inside the second summation alters
the value of $\langle P_1(x)\cos(2\pi x), P_1(x)\cos(2\pi x) \rangle$. -/
theorem oscInner_legendre_cos_ne_paper_eq_3_10 :
    oscInner (fun x ↦ (legendre 1).eval x * Real.cos (2 * π * x))
      (fun x ↦ (legendre 1).eval x * Real.cos (2 * π * x)) ≠
    oscM1 1 1 / 2 -
      (1 / (4 * (2 * π))) * ((2 * (0 : ℝ) + 1) * oscM6 (2 * π) 0 1) -
      (1 / (4 * (2 * π))) * (((2 * (0 : ℝ) + 1) / (4 * (2 * π))) * oscM6 (2 * π) 1 0) := by
  have htrue :=
    oscM3_eq_sum_oscM6_of_two_pi_mul_int (ω := 2 * π) (m := 1) one_ne_zero (by simp) 1 1
  simp only [↓reduceIte, show (1 + 1) / 2 = 1 by omega, Finset.range_one, Finset.sum_singleton,
    mul_zero, Nat.sub_self, Nat.cast_zero] at htrue
  rw [htrue, oscM6_symm (2 * π) 0 1, oscM6_two_pi_one_zero]
  intro heq
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hdiff : (1 / (8 * π)) * ((1 - 1 / (8 * π)) * (1 / (2 * π))) = 0 := by
    field_simp [hpi] at heq ⊢; linarith
  have hpos : 0 < (1 / (8 * π)) * ((1 - 1 / (8 * π)) * (1 / (2 * π))) :=
    mul_pos (by positivity) (mul_pos
      (by rw [sub_pos, div_lt_one (by positivity)]; linarith [Real.two_le_pi]) (by positivity))
  linarith

/-- Standing-hypothesis disproof witness exhibiting nonzero integer frequency multiplier `m = 1`
($\omega = 2\pi \ne 0$, $\sin \omega = 0$) and indices `k = j = 1` where the duplicated
$\frac{1}{4\omega}$ expansion formula fails. -/
theorem oscInner_legendre_cos_eq_3_10_disproof_witness :
    ∃ (m : ℤ) (k j : ℕ), m ≠ 0 ∧
      let ω : ℝ := 2 * π * (m : ℝ)
      ω ≠ 0 ∧ Real.sin ω = 0 ∧
        oscInner (fun x ↦ (legendre k).eval x * Real.cos (ω * x))
          (fun x ↦ (legendre j).eval x * Real.cos (ω * x)) ≠
        (if k = j then oscM1 k k / 2 else 0) -
          (1 / (4 * ω)) * ∑ l ∈ Finset.range ((k + 1) / 2),
            (2 * ((k - 1 - 2 * l : ℕ) : ℝ) + 1) * oscM6 ω (k - 1 - 2 * l) j -
          (1 / (4 * ω)) * ∑ l ∈ Finset.range ((j + 1) / 2),
            (((2 * ((j - 1 - 2 * l : ℕ) : ℝ) + 1) / (4 * ω)) * oscM6 ω k (j - 1 - 2 * l)) := by
  refine ⟨1, 1, 1, one_ne_zero, ?_, ?_, ?_⟩
  · simp [Real.pi_ne_zero]
  · simp
  · simpa [show (1 + 1) / 2 = 1 by omega] using oscInner_legendre_cos_ne_paper_eq_3_10

end RepairedExpansionAndCounterexample

end Papers.arxiv_2301_07538
