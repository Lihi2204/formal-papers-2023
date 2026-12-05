module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircleKernel
public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Poisson Kernel Universality-Limit Example (Section 4)

Formalizes Section 4 of Roman Bessonov's paper *"On rate of convergence for universality limits"*
(`arXiv:2306.13722v1`), establishing under standard Lean axioms the exact `1 / n` rate of
convergence in the universality limit for the degree-1 Bernstein–Szegő (Poisson-kernel) measures
`poissonKernelCircleMeasure lam` (`lam ≠ 0`, `‖lam‖ < 1`). See
`Papers/arxiv_2306_13722/PoissonExampleClosedBall.lean` for the Section 1 Euclidean closed-ball
formulation (`poissonExample_closedBall_sup_asymp`) and Section 4 errata counterexamples.

## Main declarations

* Free normalized reproducing-kernel ratio (`freeReproKernelRatio`):
  `Papers.arxiv_2306_13722.opucOrthonormalPhi_circleLebesgueMeasure`,
  `Papers.arxiv_2306_13722.opucReproKernel_circleLebesgueMeasure`,
  `Papers.arxiv_2306_13722.freeReproKernelRatio`,
  `Papers.arxiv_2306_13722.freeReproKernelRatio_def`,
  `Papers.arxiv_2306_13722.freeReproKernelRatio_eq_sum`,
  `Papers.arxiv_2306_13722.freeReproKernelRatio_eq_div`.
* Explicit Poisson-kernel Christoffel–Darboux formulas:
  `Papers.arxiv_2306_13722.opucReproKernel_poissonKernelCircleMeasure`,
  `Papers.arxiv_2306_13722.opucReproKernel_poissonKernelCircleMeasure_self_circle`.
* Universality remainder and repaired Section 4 asymptotic theorem:
  `Papers.arxiv_2306_13722.poissonExampleDeltaℂ`,
  `Papers.arxiv_2306_13722.poissonExampleDelta`,
  `Papers.arxiv_2306_13722.poissonExampleDeltaℂ_identity`,
  `Papers.arxiv_2306_13722.norm_poissonExampleDeltaℂ_le_of_radius`,
  `Papers.arxiv_2306_13722.norm_poissonExampleDeltaℂ_le`,
  `Papers.arxiv_2306_13722.norm_poissonExampleDelta_le`,
  `Papers.arxiv_2306_13722.tendsto_mul_poissonExampleDelta_one_neg_one_im`,
  `Papers.arxiv_2306_13722.tendsto_mul_poissonExampleDelta_one_one_re`,
  `Papers.arxiv_2306_13722.poissonExample_sup_asymp`,
  `Papers.arxiv_2306_13722.poissonExample_sup_asympℂ`.

## Source correspondence

`RatesArxiv.tex` (`\label{s4}`, Example 1 / Section 4):
* Section 1 (`k_{m,n}(z₁, z₂) / n`): `freeReproKernelRatio`,
  `freeReproKernelRatio_eq_sum`, `freeReproKernelRatio_eq_div`.
* Section 4 (`k_{μ,n}` formula, repaired): `opucReproKernel_poissonKernelCircleMeasure`,
  `opucReproKernel_poissonKernelCircleMeasure_self_circle`.
* Example 1 (`\label{s4}`, `\sup_{|u|, |v| ≤ 1} |δ_n(u, v)| \asymp 1/n`, repaired proof):
  `poissonExampleDelta`, `norm_poissonExampleDelta_le`, `poissonExample_sup_asymp`,
  `poissonExample_sup_asympℂ`.

## Formalization Notes

See `Papers/arxiv_2306_13722/PoissonExampleClosedBall.lean` and
`README.md#formalization-notes` for formal counterexamples to lines 652, 666–668, and 721 of
`RatesArxiv.tex` (`arXiv:2306.13722v1`).
-/

@[expose] public section
noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Real
open scoped ComplexOrder ComplexConjugate Topology

namespace Papers.arxiv_2306_13722

/-! ### Section 1: Normalized Free Kernel Ratio and Exact Poisson-Kernel Formulas -/

private lemma complex_conj_mul_self (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']
  push_cast
  rfl

private lemma conj_zeta_mul_zeta (ζ : Circle) :
    starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [complex_conj_mul_self, Circle.norm_coe]; simp

/-- For normalized arc-length measure `circleLebesgueMeasure`, the `k`-th orthonormal OPUC is the
monomial `X ^ k`. -/
theorem opucOrthonormalPhi_circleLebesgueMeasure (k : ℕ) :
    opucOrthonormalPhi circleLebesgueMeasure k = X ^ k := by
  have h := opucPhi_circleDensityMeasure_one k
  rw [opucOrthonormalPhi_def, circleLebesgueMeasure_def, h.1, h.2.2.2]
  simp

/-- The `n`-th reproducing kernel for `circleLebesgueMeasure` equals the geometric sum
`∑ k < n, (conj z₂ * z₁)^k`. -/
theorem opucReproKernel_circleLebesgueMeasure (n : ℕ) (z₁ z₂ : ℂ) :
    opucReproKernel circleLebesgueMeasure n z₁ z₂ =
      ∑ k ∈ Finset.range n, (starRingEnd ℂ z₂ * z₁) ^ k := by
  rw [opucReproKernel_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [opucOrthonormalPhi_circleLebesgueMeasure, eval_pow, eval_X, eval_pow, eval_X, map_pow,
    mul_pow]

/-- On the unit circle, the diagonal free reproducing kernel
`opucReproKernel circleLebesgueMeasure n (ζ : ℂ) (ζ : ℂ)` equals `n`. -/
theorem opucReproKernel_circleLebesgueMeasure_self_circle (n : ℕ) (ζ : Circle) :
    opucReproKernel circleLebesgueMeasure n (ζ : ℂ) (ζ : ℂ) = n := by
  rw [opucReproKernel_circleLebesgueMeasure]
  simp [conj_zeta_mul_zeta]

/-- The normalized free reproducing kernel ratio `k_{m, n}(z₁, z₂) / n` defined via
`opucReproKernel circleLebesgueMeasure` so that at `conj z₂ * z₁ = 1` it evaluates directly to `1`
without `0 / 0` division. -/
def freeReproKernelRatio (n : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  opucReproKernel circleLebesgueMeasure n z₁ z₂ / (n : ℂ)

/-- Definitional unfolding of `freeReproKernelRatio`. -/
theorem freeReproKernelRatio_def (n : ℕ) (z₁ z₂ : ℂ) :
    freeReproKernelRatio n z₁ z₂ =
      opucReproKernel circleLebesgueMeasure n z₁ z₂ / (n : ℂ) := rfl

/-- Sum expression for `freeReproKernelRatio`. -/
theorem freeReproKernelRatio_eq_sum (n : ℕ) (z₁ z₂ : ℂ) :
    freeReproKernelRatio n z₁ z₂ =
      (∑ k ∈ Finset.range n, (starRingEnd ℂ z₂ * z₁) ^ k) / (n : ℂ) := by
  rw [freeReproKernelRatio_def, opucReproKernel_circleLebesgueMeasure]

/-- Away from the diagonal `conj z₂ * z₁ = 1` and for `1 ≤ n`, `freeReproKernelRatio` equals the
closed-form geometric-series quotient `(1 - conj z₂ ^ n * z₁ ^ n) / (n * (1 - conj z₂ * z₁))`. -/
theorem freeReproKernelRatio_eq_div {n : ℕ} {z₁ z₂ : ℂ}
    (hz : starRingEnd ℂ z₂ * z₁ ≠ 1) (hn : 1 ≤ n) :
    freeReproKernelRatio n z₁ z₂ =
      (1 - starRingEnd ℂ z₂ ^ n * z₁ ^ n) / ((n : ℂ) * (1 - starRingEnd ℂ z₂ * z₁)) := by
  rw [freeReproKernelRatio_eq_sum]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub0 : 1 - starRingEnd ℂ z₂ * z₁ ≠ 0 := sub_ne_zero.mpr hz.symm
  have hgeom : (∑ k ∈ Finset.range n, (starRingEnd ℂ z₂ * z₁) ^ k) *
      (1 - starRingEnd ℂ z₂ * z₁) = 1 - starRingEnd ℂ z₂ ^ n * z₁ ^ n := by
    rw [geom_sum_mul_neg, mul_pow]
  rw [div_eq_div_iff hn0 (mul_ne_zero hn0 hsub0)]
  calc
    (∑ k ∈ Finset.range n, (starRingEnd ℂ z₂ * z₁) ^ k) *
        ((n : ℂ) * (1 - starRingEnd ℂ z₂ * z₁))
        = ((∑ k ∈ Finset.range n, (starRingEnd ℂ z₂ * z₁) ^ k) *
            (1 - starRingEnd ℂ z₂ * z₁)) * (n : ℂ) := by ring
    _ = (1 - starRingEnd ℂ z₂ ^ n * z₁ ^ n) * (n : ℂ) := by rw [hgeom]

private lemma inv_sqrt_one_sub_norm_sq_mul_self {w : ℂ} (hw : ‖w‖ < 1) :
    ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℂ) =
      (1 - (‖w‖ : ℂ) ^ 2)⁻¹ := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) (by norm_num)
    linarith
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
  push_cast
  rfl

/-- Exact reproducing-kernel formula for the Poisson-kernel circle measure (`‖lam‖ < 1`, `1 ≤ n`),
retaining the `k = 0` term `1` and summing over `k < n - 1`. -/
theorem opucReproKernel_poissonKernelCircleMeasure {lam : ℂ} (hlam : ‖lam‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) (z₁ z₂ : ℂ) :
    opucReproKernel (poissonKernelCircleMeasure lam) n z₁ z₂ =
      1 + (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
        (starRingEnd ℂ (z₂ - starRingEnd ℂ lam) * (z₁ - starRingEnd ℂ lam)) *
        ∑ k ∈ Finset.range (n - 1), (starRingEnd ℂ z₂ * z₁) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [Nat.succ_sub_one, opucReproKernel_def, Finset.sum_range_succ']
  have h0 : starRingEnd ℂ ((opucOrthonormalPhi (poissonKernelCircleMeasure lam) 0).eval z₂) *
      (opucOrthonormalPhi (poissonKernelCircleMeasure lam) 0).eval z₁ = 1 := by
    simp [opucOrthonormalPhi_poissonKernelCircleMeasure_zero hlam]
  rw [h0, add_comm]
  congr 1
  have hterm : ∀ k ∈ Finset.range m,
      starRingEnd ℂ
          ((opucOrthonormalPhi (poissonKernelCircleMeasure lam) (k + 1)).eval z₂) *
        (opucOrthonormalPhi (poissonKernelCircleMeasure lam) (k + 1)).eval z₁ =
      (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
        (starRingEnd ℂ (z₂ - starRingEnd ℂ lam) * (z₁ - starRingEnd ℂ lam)) *
        (starRingEnd ℂ z₂ * z₁) ^ k := fun k _ ↦ by
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [opucOrthonormalPhi_poissonKernelCircleMeasure hlam hk1, Nat.succ_sub_one]
    have hev : ∀ z : ℂ,
        (((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) •
          (X ^ (k + 1) - C (starRingEnd ℂ lam) * X ^ k)).eval z =
        ((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) *
          ((z - starRingEnd ℂ lam) * z ^ k) := fun z ↦ by
      simp only [smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
      rw [pow_succ']
      ring
    rw [hev z₂, hev z₁, map_mul, map_mul, map_pow]
    have hconj_s : starRingEnd ℂ ((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) =
        ((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [hconj_s]
    calc
      ((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) *
          (starRingEnd ℂ (z₂ - starRingEnd ℂ lam) * starRingEnd ℂ z₂ ^ k) *
          (((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) * ((z₁ - starRingEnd ℂ lam) * z₁ ^ k))
          = (((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ) *
              ((Real.sqrt (1 - ‖lam‖ ^ 2))⁻¹ : ℂ)) *
              (starRingEnd ℂ (z₂ - starRingEnd ℂ lam) * (z₁ - starRingEnd ℂ lam)) *
              (starRingEnd ℂ z₂ * z₁) ^ k := by rw [mul_pow]; ring
      _ = (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
            (starRingEnd ℂ (z₂ - starRingEnd ℂ lam) * (z₁ - starRingEnd ℂ lam)) *
            (starRingEnd ℂ z₂ * z₁) ^ k := by rw [inv_sqrt_one_sub_norm_sq_mul_self hlam]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- Exact diagonal formula on the unit circle for `opucReproKernel (poissonKernelCircleMeasure lam)`
(`‖lam‖ < 1`, `1 ≤ n`). -/
theorem opucReproKernel_poissonKernelCircleMeasure_self_circle {lam : ℂ} (hlam : ‖lam‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) (ζ : Circle) :
    opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
      1 + ((n : ℂ) - 1) * ((1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
        ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ)) := by
  rw [opucReproKernel_poissonKernelCircleMeasure hlam hn]
  have hnorm : starRingEnd ℂ ((ζ : ℂ) - starRingEnd ℂ lam) *
      ((ζ : ℂ) - starRingEnd ℂ lam) = ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ) :=
    complex_conj_mul_self _
  have hsum : ∑ k ∈ Finset.range (n - 1), (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) ^ k =
      ((n : ℂ) - 1) := by
    simp [conj_zeta_mul_zeta, Nat.cast_sub hn]
  rw [hnorm, hsum]
  ring

private lemma poisson_diag_const_pos {lam : ℂ} (hlam : ‖lam‖ < 1) (ζ : Circle) :
    0 < (1 - ‖lam‖ ^ 2)⁻¹ * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 := by
  have hden : 0 < 1 - ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam (norm_nonneg _) (by norm_num)
    linarith
  have hdiff : 0 < ‖(ζ : ℂ) - starRingEnd ℂ lam‖ := by
    have hle : 1 - ‖lam‖ ≤ ‖(ζ : ℂ) - starRingEnd ℂ lam‖ := by
      have := norm_sub_norm_le (ζ : ℂ) (starRingEnd ℂ lam)
      rwa [Circle.norm_coe, Complex.norm_conj] at this
    linarith
  exact mul_pos (inv_pos.mpr hden) (sq_pos_iff.mpr hdiff.ne')

private lemma opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal {lam : ℂ}
    (hlam : ‖lam‖ < 1) {n : ℕ} (hn : 1 ≤ n) (ζ : Circle) :
    opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
      ((1 + ((n : ℝ) - 1) * ((1 - ‖lam‖ ^ 2)⁻¹ *
        ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2) : ℝ) : ℂ) := by
  rw [opucReproKernel_poissonKernelCircleMeasure_self_circle hlam hn ζ]
  push_cast
  rfl

private lemma norm_opucReproKernel_poissonKernelCircleMeasure_self_circle_ge {lam : ℂ}
    (hlam : ‖lam‖ < 1) {n : ℕ} (hn : 1 ≤ n) (ζ : Circle) :
    (n : ℝ) * min 1 ((1 - ‖lam‖ ^ 2)⁻¹ * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2) ≤
      ‖opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ)‖ := by
  let A : ℝ := (1 - ‖lam‖ ^ 2)⁻¹ * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2
  have hA : 0 < A := poisson_diag_const_pos hlam ζ
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : 0 < 1 + ((n : ℝ) - 1) * A := by nlinarith
  rw [opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal hlam hn ζ,
    Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hm1 : min 1 A ≤ 1 := min_le_left _ _
  have hm2 : min 1 A ≤ A := min_le_right _ _
  have hmul : ((n : ℝ) - 1) * min 1 A ≤ ((n : ℝ) - 1) * A :=
    mul_le_mul_of_nonneg_left hm2 hn1
  linarith

/-! ### Section 2: Universality Remainder and Uniform `O(1/n)` Upper Bound -/

/-- Complex-parameter universality-limit remainder `δ_n(u, v)` comparing the normalized
Poisson-kernel reproducing kernel at `(ζ * exp (u / n), ζ * exp (v / n))` with
`freeReproKernelRatio`. -/
def poissonExampleDeltaℂ (lam : ℂ) (ζ : Circle) (n : ℕ) (u v : ℂ) : ℂ :=
  opucReproKernel (poissonKernelCircleMeasure lam) n
      ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) /
    opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
  freeReproKernelRatio n
    ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ)))

/-- Definitional unfolding of `poissonExampleDeltaℂ`. -/
theorem poissonExampleDeltaℂ_def (lam : ℂ) (ζ : Circle) (n : ℕ) (u v : ℂ) :
    poissonExampleDeltaℂ lam ζ n u v =
      opucReproKernel (poissonKernelCircleMeasure lam) n
          ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) /
        opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n
        ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) := rfl

/-- Real-parameter universality-limit remainder `δ_n(u, v)` comparing the normalized Poisson-kernel
reproducing kernel at `(ζ * exp (u / n), ζ * exp (v / n))` with `freeReproKernelRatio`. -/
def poissonExampleDelta (lam : ℂ) (ζ : Circle) (n : ℕ) (u v : ℝ) : ℂ :=
  opucReproKernel (poissonKernelCircleMeasure lam) n
      ((ζ : ℂ) * Complex.exp ((u : ℂ) / (n : ℂ)))
      ((ζ : ℂ) * Complex.exp ((v : ℂ) / (n : ℂ))) /
    opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
  freeReproKernelRatio n
    ((ζ : ℂ) * Complex.exp ((u : ℂ) / (n : ℂ)))
    ((ζ : ℂ) * Complex.exp ((v : ℂ) / (n : ℂ)))

/-- Definitional unfolding of `poissonExampleDelta`. -/
theorem poissonExampleDelta_def (lam : ℂ) (ζ : Circle) (n : ℕ) (u v : ℝ) :
    poissonExampleDelta lam ζ n u v =
      opucReproKernel (poissonKernelCircleMeasure lam) n
          ((ζ : ℂ) * Complex.exp ((u : ℂ) / (n : ℂ)))
          ((ζ : ℂ) * Complex.exp ((v : ℂ) / (n : ℂ))) /
        opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n
        ((ζ : ℂ) * Complex.exp ((u : ℂ) / (n : ℂ)))
        ((ζ : ℂ) * Complex.exp ((v : ℂ) / (n : ℂ))) := rfl

/-- Real-parameter `poissonExampleDelta` coincides with the restriction of
`poissonExampleDeltaℂ`. -/
theorem poissonExampleDelta_eq_complex (lam : ℂ) (ζ : Circle) (n : ℕ) (u v : ℝ) :
    poissonExampleDelta lam ζ n u v = poissonExampleDeltaℂ lam ζ n (u : ℂ) (v : ℂ) := rfl

private lemma scaled_product_eq {ζ : Circle} {n : ℕ} (u v : ℂ) :
    starRingEnd ℂ ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) *
        ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) =
      Complex.exp ((starRingEnd ℂ v + u) / (n : ℂ)) := by
  have hn_conj : starRingEnd ℂ (n : ℂ) = (n : ℂ) := Complex.conj_natCast n
  rw [map_mul, ← Complex.exp_conj, map_div₀, hn_conj]
  calc
    starRingEnd ℂ (ζ : ℂ) * Complex.exp (starRingEnd ℂ v / (n : ℂ)) *
        ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
        = (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) *
            (Complex.exp (starRingEnd ℂ v / (n : ℂ)) * Complex.exp (u / (n : ℂ))) := by ring
    _ = Complex.exp (starRingEnd ℂ v / (n : ℂ) + u / (n : ℂ)) := by
          rw [conj_zeta_mul_zeta, one_mul, Complex.exp_add]
    _ = Complex.exp ((starRingEnd ℂ v + u) / (n : ℂ)) := by rw [add_div]

private lemma scaled_factor_eq (lam : ℂ) (ζ : Circle) (n : ℕ) (u v : ℂ) :
    starRingEnd ℂ ((ζ : ℂ) * Complex.exp (v / (n : ℂ)) - starRingEnd ℂ lam) *
        ((ζ : ℂ) * Complex.exp (u / (n : ℂ)) - starRingEnd ℂ lam) =
      (Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam * (ζ : ℂ)) *
        (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ (lam * (ζ : ℂ))) := by
  have hn_conj : starRingEnd ℂ (n : ℂ) = (n : ℂ) := Complex.conj_natCast n
  have h1 : starRingEnd ℂ ((ζ : ℂ) * Complex.exp (v / (n : ℂ)) - starRingEnd ℂ lam) =
      starRingEnd ℂ (ζ : ℂ) * (Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam * (ζ : ℂ)) := by
    rw [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj,
      map_div₀, hn_conj]
    calc
      starRingEnd ℂ (ζ : ℂ) * Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam
          = starRingEnd ℂ (ζ : ℂ) * Complex.exp (starRingEnd ℂ v / (n : ℂ)) -
              (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) * lam := by rw [conj_zeta_mul_zeta, one_mul]
      _ = starRingEnd ℂ (ζ : ℂ) *
            (Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam * (ζ : ℂ)) := by ring
  have h2 : (ζ : ℂ) * Complex.exp (u / (n : ℂ)) - starRingEnd ℂ lam =
      (ζ : ℂ) * (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ (lam * (ζ : ℂ))) := by
    calc
      (ζ : ℂ) * Complex.exp (u / (n : ℂ)) - starRingEnd ℂ lam
          = (ζ : ℂ) * Complex.exp (u / (n : ℂ)) -
              ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * starRingEnd ℂ lam := by
            rw [mul_comm (ζ : ℂ) (starRingEnd ℂ (ζ : ℂ)), conj_zeta_mul_zeta, one_mul]
      _ = (ζ : ℂ) * (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ (lam * (ζ : ℂ))) := by
            rw [map_mul]; ring
  rw [h1, h2]
  calc
    starRingEnd ℂ (ζ : ℂ) * (Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam * (ζ : ℂ)) *
        ((ζ : ℂ) * (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ (lam * (ζ : ℂ))))
        = (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) *
            ((Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam * (ζ : ℂ)) *
              (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ (lam * (ζ : ℂ)))) := by ring
    _ = (Complex.exp (starRingEnd ℂ v / (n : ℂ)) - lam * (ζ : ℂ)) *
          (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ (lam * (ζ : ℂ))) := by
        rw [conj_zeta_mul_zeta, one_mul]

/-- Algebraic decomposition of `poissonExampleDeltaℂ lam ζ n u v` in terms of the scaled
reproducing-kernel parameters `B`, `A`, `S`, and `D`. -/
theorem poissonExampleDeltaℂ_identity {lam : ℂ} (hlam : ‖lam‖ < 1) (ζ : Circle)
    {n : ℕ} (hn : 1 ≤ n) (u v : ℂ) :
    let w : ℂ := lam * (ζ : ℂ)
    let x : ℂ := Complex.exp ((starRingEnd ℂ v + u) / (n : ℂ))
    let A : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ)
    let B : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
      ((Complex.exp (starRingEnd ℂ v / (n : ℂ)) - w) *
        (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w))
    let S : ℂ := ∑ k ∈ Finset.range n, x ^ k
    let D : ℂ := opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ)
    poissonExampleDeltaℂ lam ζ n u v =
      ((n : ℂ) * (B - A) * S + (n : ℂ) * (1 - B * x ^ (n - 1)) - (1 - A) * S) /
        ((n : ℂ) * D) := by
  intro w x A B S D
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_ne : D ≠ 0 := by
    have hge := norm_opucReproKernel_poissonKernelCircleMeasure_self_circle_ge hlam hn ζ
    have hm_pos : 0 < min 1 ((1 - ‖lam‖ ^ 2)⁻¹ * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2) :=
      lt_min zero_lt_one (poisson_diag_const_pos hlam ζ)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnorm_pos : 0 < ‖D‖ := lt_of_lt_of_le (mul_pos hn_pos hm_pos) hge
    exact norm_ne_zero_iff.mp hnorm_pos.ne'
  have hD_eq : D = (n : ℂ) * A + (1 - A) := by
    dsimp [D, A]
    rw [opucReproKernel_poissonKernelCircleMeasure_self_circle hlam hn ζ]
    ring
  have hnum : opucReproKernel (poissonKernelCircleMeasure lam) n
      ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) =
      1 + B * (S - x ^ (n - 1)) := by
    rw [opucReproKernel_poissonKernelCircleMeasure hlam hn, scaled_factor_eq, scaled_product_eq]
    have hS : S = (∑ k ∈ Finset.range (n - 1), x ^ k) + x ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
      simpa [S, x] using Finset.sum_range_succ (fun k ↦ x ^ k) m
    have hsub : ∑ k ∈ Finset.range (n - 1), x ^ k = S - x ^ (n - 1) := eq_sub_of_add_eq hS.symm
    change 1 + B * ∑ k ∈ Finset.range (n - 1), x ^ k = 1 + B * (S - x ^ (n - 1))
    rw [hsub]
  have hfree : freeReproKernelRatio n
      ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) =
      S / (n : ℂ) := by
    rw [freeReproKernelRatio_eq_sum, scaled_product_eq]
  rw [poissonExampleDeltaℂ_def, hnum, hfree, div_sub_div _ _ hD_ne hn0, mul_comm D (n : ℂ),
    hD_eq]
  congr 1
  ring

private lemma norm_exp_scaled_pow_le_of_radius {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n)
    {R : ℝ} {u v : ℂ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖Complex.exp ((starRingEnd ℂ v + u) / (n : ℂ)) ^ k‖ ≤ Real.exp (2 * R) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Complex.exp_nat_mul, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((k : ℂ) * ((starRingEnd ℂ v + u) / (n : ℂ))).re =
      (k : ℝ) * (starRingEnd ℂ v + u).re / (n : ℝ) := by
    have hdiv : ((starRingEnd ℂ v + u) / (n : ℂ)).re = (starRingEnd ℂ v + u).re / (n : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hdiv]
    ring
  rw [hre]
  have hle_two : (starRingEnd ℂ v + u).re ≤ 2 * R := by
    calc
      (starRingEnd ℂ v + u).re ≤ ‖starRingEnd ℂ v + u‖ := Complex.re_le_norm _
      _ ≤ ‖starRingEnd ℂ v‖ + ‖u‖ := norm_add_le _ _
      _ = ‖v‖ + ‖u‖ := by rw [Complex.norm_conj]
      _ ≤ R + R := add_le_add hv hu
      _ = 2 * R := by ring
  have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)
  calc
    (k : ℝ) * (starRingEnd ℂ v + u).re / (n : ℝ)
        = ((k : ℝ) / (n : ℝ)) * (starRingEnd ℂ v + u).re := by ring
    _ ≤ ((k : ℝ) / (n : ℝ)) * (2 * R) := mul_le_mul_of_nonneg_left hle_two (by positivity)
    _ ≤ 1 * (2 * R) :=
        mul_le_mul_of_nonneg_right hkn (by linarith [(norm_nonneg u).trans hu])
    _ = 2 * R := one_mul _

/-- Uniform `O(1 / n)` upper bound for `poissonExampleDeltaℂ` on complex arguments `‖u‖ ≤ R`,
`‖v‖ ≤ R` for any radius `R ≥ 1` and `n ≥ ⌈R⌉`. -/
theorem norm_poissonExampleDeltaℂ_le_of_radius {lam : ℂ} (hlam1 : ‖lam‖ < 1)
    (ζ : Circle) {R : ℝ} (hR : 1 ≤ R) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, Nat.ceil R ≤ n → ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖poissonExampleDeltaℂ lam ζ n u v‖ ≤ c₂ / (n : ℝ) := by
  let w : ℂ := lam * (ζ : ℂ)
  have hw_norm : ‖w‖ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have h1_pos : 0 < 1 - ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam1 (norm_nonneg _) (by norm_num)
    linarith
  let K : ℝ := (1 - ‖lam‖ ^ 2)⁻¹
  have hK_pos : 0 < K := inv_pos.mpr h1_pos
  let A_real : ℝ := K * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2
  have hA_pos : 0 < A_real := poisson_diag_const_pos hlam1 ζ
  let m : ℝ := min 1 A_real
  have hm_pos : 0 < m := lt_min zero_lt_one hA_pos
  let C1 : ℝ := K * (2 * R * (Real.exp R + 1) + 4 * R)
  let C2 : ℝ := K * (Real.exp R + 1) ^ 2
  let Ctot : ℝ := C1 * Real.exp (2 * R) + (1 + C2 * Real.exp (2 * R)) +
    |1 - A_real| * Real.exp (2 * R)
  have hCtot_pos : 0 < Ctot := by
    have hC1 : 0 ≤ C1 := by positivity
    have hC2 : 0 ≤ C2 := by positivity
    have h1 : 0 < 1 + C2 * Real.exp (2 * R) := by positivity
    have h2 : 0 ≤ C1 * Real.exp (2 * R) := by positivity
    have h3 : 0 ≤ |1 - A_real| * Real.exp (2 * R) := by positivity
    linarith
  refine ⟨Ctot / m, div_pos hCtot_pos hm_pos, fun n hnR u v hu hv ↦ ?_⟩
  have hn : 1 ≤ n := (Nat.one_le_ceil_iff.mpr (by linarith)).trans hnR
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x : ℂ := Complex.exp ((starRingEnd ℂ v + u) / (n : ℂ))
  let A : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ)
  let B : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
    ((Complex.exp (starRingEnd ℂ v / (n : ℂ)) - w) *
      (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w))
  let S : ℂ := ∑ k ∈ Finset.range n, x ^ k
  let D : ℂ := opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ)
  rw [poissonExampleDeltaℂ_identity hlam1 ζ hn u v]
  change ‖((n : ℂ) * (B - A) * S + (n : ℂ) * (1 - B * x ^ (n - 1)) - (1 - A) * S) /
      ((n : ℂ) * D)‖ ≤ Ctot / m / (n : ℝ)
  have hA_eq : A = (A_real : ℂ) := by dsimp [A, A_real, K]; push_cast; rfl
  have hK_norm : ‖(1 - (‖lam‖ : ℂ) ^ 2)⁻¹‖ = K := by
    have : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ = (K : ℂ) := by dsimp [K]; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg hK_pos.le]
  have hAw : A = (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((1 - w) * (1 - starRingEnd ℂ w)) := by
    dsimp [A, w]
    have hnorm_eq : ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ) =
        (1 - lam * (ζ : ℂ)) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))) := by
      rw [← complex_conj_mul_self]
      have h1 : starRingEnd ℂ ((ζ : ℂ) - starRingEnd ℂ lam) =
          starRingEnd ℂ (ζ : ℂ) * (1 - lam * (ζ : ℂ)) := by
        rw [map_sub, RingHomCompTriple.comp_apply, RingHom.id_apply]
        calc
          starRingEnd ℂ (ζ : ℂ) - lam
              = starRingEnd ℂ (ζ : ℂ) - (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) * lam := by
                rw [conj_zeta_mul_zeta, one_mul]
          _ = starRingEnd ℂ (ζ : ℂ) * (1 - lam * (ζ : ℂ)) := by ring
      have h2 : (ζ : ℂ) - starRingEnd ℂ lam =
          (ζ : ℂ) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))) := by
        calc
          (ζ : ℂ) - starRingEnd ℂ lam
              = (ζ : ℂ) - ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * starRingEnd ℂ lam := by
                rw [mul_comm (ζ : ℂ) (starRingEnd ℂ (ζ : ℂ)), conj_zeta_mul_zeta, one_mul]
          _ = (ζ : ℂ) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))) := by
                rw [map_mul]; ring
      rw [h1, h2]
      calc
        starRingEnd ℂ (ζ : ℂ) * (1 - lam * (ζ : ℂ)) *
            ((ζ : ℂ) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))))
            = (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) *
                ((1 - lam * (ζ : ℂ)) * (1 - starRingEnd ℂ (lam * (ζ : ℂ)))) := by ring
        _ = (1 - lam * (ζ : ℂ)) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))) := by
              rw [conj_zeta_mul_zeta, one_mul]
    rw [hnorm_eq]
  have hu_div : ‖u / (n : ℂ)‖ ≤ R / (n : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hu hn_pos.le
  have hv_div : ‖starRingEnd ℂ v / (n : ℂ)‖ ≤ R / (n : ℝ) := by
    rw [norm_div, Complex.norm_conj, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hv hn_pos.le
  have hRn_le : R / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact (Nat.le_ceil R).trans (by exact_mod_cast hnR)
  have hexp_u_sub : ‖Complex.exp (u / (n : ℂ)) - 1‖ ≤ 2 * R / (n : ℝ) := by
    calc
      ‖Complex.exp (u / (n : ℂ)) - 1‖ ≤ 2 * ‖u / (n : ℂ)‖ :=
        Complex.norm_exp_sub_one_le (hu_div.trans hRn_le)
      _ ≤ 2 * (R / (n : ℝ)) := mul_le_mul_of_nonneg_left hu_div (by norm_num)
      _ = 2 * R / (n : ℝ) := by ring
  have hexp_v_sub : ‖Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1‖ ≤ 2 * R / (n : ℝ) := by
    calc
      ‖Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1‖ ≤ 2 * ‖starRingEnd ℂ v / (n : ℂ)‖ :=
        Complex.norm_exp_sub_one_le (hv_div.trans hRn_le)
      _ ≤ 2 * (R / (n : ℝ)) := mul_le_mul_of_nonneg_left hv_div (by norm_num)
      _ = 2 * R / (n : ℝ) := by ring
  have hexp_u : ‖Complex.exp (u / (n : ℂ))‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (u / (n : ℂ)).re ≤ ‖u / (n : ℂ)‖ := Complex.re_le_norm _
      _ ≤ R / (n : ℝ) := hu_div
      _ ≤ R := div_le_self (by linarith) (by exact_mod_cast hn)
  have hexp_v : ‖Complex.exp (starRingEnd ℂ v / (n : ℂ))‖ ≤ Real.exp R := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (starRingEnd ℂ v / (n : ℂ)).re ≤ ‖starRingEnd ℂ v / (n : ℂ)‖ := Complex.re_le_norm _
      _ ≤ R / (n : ℝ) := hv_div
      _ ≤ R := div_le_self (by linarith) (by exact_mod_cast hn)
  have hbu : ‖Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w‖ ≤ Real.exp R + 1 := by
    calc
      ‖Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w‖
          ≤ ‖Complex.exp (u / (n : ℂ))‖ + ‖starRingEnd ℂ w‖ := norm_sub_le _ _
      _ ≤ Real.exp R + 1 := add_le_add hexp_u (by rw [Complex.norm_conj, hw_norm]; exact hlam1.le)
  have hbv : ‖Complex.exp (starRingEnd ℂ v / (n : ℂ)) - w‖ ≤ Real.exp R + 1 := by
    calc
      ‖Complex.exp (starRingEnd ℂ v / (n : ℂ)) - w‖
          ≤ ‖Complex.exp (starRingEnd ℂ v / (n : ℂ))‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ Real.exp R + 1 := add_le_add hexp_v (by rw [hw_norm]; exact hlam1.le)
  have h1w : ‖1 - w‖ ≤ 2 := by
    calc
      ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one, hw_norm]; linarith
      _ = 2 := by norm_num
  have hBA : ‖B - A‖ ≤ C1 / (n : ℝ) := by
    rw [hAw]
    have hfac : B - (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((1 - w) * (1 - starRingEnd ℂ w)) =
        (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
          ((Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1) *
              (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w) +
            (1 - w) * (Complex.exp (u / (n : ℂ)) - 1)) := by
      dsimp [B]; ring
    rw [hfac, norm_mul, hK_norm]
    have hinner :
        ‖(Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1) *
            (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w) +
          (1 - w) * (Complex.exp (u / (n : ℂ)) - 1)‖ ≤
          (2 * R * (Real.exp R + 1) + 4 * R) / (n : ℝ) := by
      calc
        ‖(Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1) *
            (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w) +
          (1 - w) * (Complex.exp (u / (n : ℂ)) - 1)‖
            ≤ ‖(Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1) *
                  (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w)‖ +
                ‖(1 - w) * (Complex.exp (u / (n : ℂ)) - 1)‖ := norm_add_le _ _
        _ = ‖Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1‖ *
                ‖Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w‖ +
              ‖1 - w‖ * ‖Complex.exp (u / (n : ℂ)) - 1‖ := by rw [norm_mul, norm_mul]
        _ ≤ (2 * R / (n : ℝ)) * (Real.exp R + 1) + 2 * (2 * R / (n : ℝ)) :=
            add_le_add (mul_le_mul hexp_v_sub hbu (norm_nonneg _) (by positivity))
              (mul_le_mul h1w hexp_u_sub (norm_nonneg _) (by norm_num))
        _ = (2 * R * (Real.exp R + 1) + 4 * R) / (n : ℝ) := by ring
    calc
      K * ‖(Complex.exp (starRingEnd ℂ v / (n : ℂ)) - 1) *
            (Complex.exp (u / (n : ℂ)) - starRingEnd ℂ w) +
          (1 - w) * (Complex.exp (u / (n : ℂ)) - 1)‖
          ≤ K * ((2 * R * (Real.exp R + 1) + 4 * R) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner hK_pos.le
      _ = C1 / (n : ℝ) := by dsimp [C1]; ring
  have hB : ‖B‖ ≤ C2 := by
    dsimp [B, C2]
    rw [norm_mul, norm_mul, hK_norm]
    exact mul_le_mul_of_nonneg_left
      (by simpa [sq] using mul_le_mul hbv hbu (norm_nonneg _) (by positivity)) hK_pos.le
  have hS : ‖S‖ ≤ (n : ℝ) * Real.exp (2 * R) := by
    dsimp [S]
    calc
      ‖∑ k ∈ Finset.range n, x ^ k‖ ≤ ∑ k ∈ Finset.range n, ‖x ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, Real.exp (2 * R) :=
        Finset.sum_le_sum fun k hk ↦ norm_exp_scaled_pow_le_of_radius hn
          (Finset.mem_range.mp hk).le hu hv
      _ = (n : ℝ) * Real.exp (2 * R) := by simp
  have hx_last : ‖x ^ (n - 1)‖ ≤ Real.exp (2 * R) :=
    norm_exp_scaled_pow_le_of_radius hn (Nat.sub_le n 1) hu hv
  have hnum1 : ‖(n : ℂ) * (B - A) * S‖ ≤ (C1 * Real.exp (2 * R)) * (n : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc
      (n : ℝ) * ‖B - A‖ * ‖S‖ ≤ (n : ℝ) * (C1 / (n : ℝ)) * ((n : ℝ) * Real.exp (2 * R)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hBA hn_pos.le) hS (norm_nonneg _) ?_
        have : 0 ≤ C1 := by positivity
        positivity
      _ = (C1 * Real.exp (2 * R)) * (n : ℝ) := by field_simp [hn_pos.ne']
  have hnum2 : ‖(n : ℂ) * (1 - B * x ^ (n - 1))‖ ≤ (1 + C2 * Real.exp (2 * R)) * (n : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    have h1B : ‖1 - B * x ^ (n - 1)‖ ≤ 1 + C2 * Real.exp (2 * R) := by
      calc
        ‖1 - B * x ^ (n - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖B * x ^ (n - 1)‖ := norm_sub_le _ _
        _ = 1 + ‖B‖ * ‖x ^ (n - 1)‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + C2 * Real.exp (2 * R) :=
          add_le_add le_rfl (mul_le_mul hB hx_last (norm_nonneg _) (by positivity))
    linarith [mul_le_mul_of_nonneg_left h1B hn_pos.le]
  have hnum3 : ‖(1 - A) * S‖ ≤ (|1 - A_real| * Real.exp (2 * R)) * (n : ℝ) := by
    rw [norm_mul, hA_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      |1 - A_real| * ‖S‖ ≤ |1 - A_real| * ((n : ℝ) * Real.exp (2 * R)) :=
        mul_le_mul_of_nonneg_left hS (abs_nonneg _)
      _ = (|1 - A_real| * Real.exp (2 * R)) * (n : ℝ) := by ring
  have hnum : ‖(n : ℂ) * (B - A) * S + (n : ℂ) * (1 - B * x ^ (n - 1)) - (1 - A) * S‖ ≤
      Ctot * (n : ℝ) := by
    calc
      ‖(n : ℂ) * (B - A) * S + (n : ℂ) * (1 - B * x ^ (n - 1)) - (1 - A) * S‖
          ≤ ‖(n : ℂ) * (B - A) * S + (n : ℂ) * (1 - B * x ^ (n - 1))‖ + ‖(1 - A) * S‖ :=
            norm_sub_le _ _
      _ ≤ (‖(n : ℂ) * (B - A) * S‖ + ‖(n : ℂ) * (1 - B * x ^ (n - 1))‖) + ‖(1 - A) * S‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((C1 * Real.exp (2 * R)) * (n : ℝ) + (1 + C2 * Real.exp (2 * R)) * (n : ℝ)) +
            (|1 - A_real| * Real.exp (2 * R)) * (n : ℝ) :=
            add_le_add (add_le_add hnum1 hnum2) hnum3
      _ = Ctot * (n : ℝ) := by dsimp [Ctot]; ring
  have hden : (n : ℝ) ^ 2 * m ≤ ‖(n : ℂ) * D‖ := by
    rw [norm_mul, Complex.norm_natCast]
    have hD_ge := norm_opucReproKernel_poissonKernelCircleMeasure_self_circle_ge hlam1 hn ζ
    calc
      (n : ℝ) ^ 2 * m = (n : ℝ) * ((n : ℝ) * m) := by ring
      _ ≤ (n : ℝ) * ‖D‖ := mul_le_mul_of_nonneg_left hD_ge hn_pos.le
  have hden_pos : 0 < (n : ℝ) ^ 2 * m := by positivity
  rw [norm_div]
  calc
    ‖(n : ℂ) * (B - A) * S + (n : ℂ) * (1 - B * x ^ (n - 1)) - (1 - A) * S‖ / ‖(n : ℂ) * D‖
        ≤ (Ctot * (n : ℝ)) / ((n : ℝ) ^ 2 * m) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
    _ = Ctot / m / (n : ℝ) := by field_simp [hn_pos.ne', hm_pos.ne']

/-- Uniform `O(1 / n)` upper bound for `poissonExampleDeltaℂ` on complex arguments `‖u‖ ≤ 1`,
`‖v‖ ≤ 1`, valid for all `n ≥ 1`. -/
theorem norm_poissonExampleDeltaℂ_le {lam : ℂ} (hlam1 : ‖lam‖ < 1) (ζ : Circle) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖poissonExampleDeltaℂ lam ζ n u v‖ ≤ c₂ / (n : ℝ) := by
  obtain ⟨c₂, hc₂, hbound⟩ := norm_poissonExampleDeltaℂ_le_of_radius hlam1 ζ (le_refl (1 : ℝ))
  exact ⟨c₂, hc₂, fun n hn u v hu hv ↦ hbound n (by simpa using hn) u v hu hv⟩

/-- Uniform `O(1 / n)` upper bound for `poissonExampleDelta` on real arguments `|u| ≤ 1`,
`|v| ≤ 1`, valid for all `n ≥ 1`. -/
theorem norm_poissonExampleDelta_le {lam : ℂ} (hlam1 : ‖lam‖ < 1) (ζ : Circle) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      ‖poissonExampleDelta lam ζ n u v‖ ≤ c₂ / (n : ℝ) := by
  obtain ⟨c₂, hc₂, hbound⟩ := norm_poissonExampleDeltaℂ_le hlam1 ζ
  refine ⟨c₂, hc₂, fun n hn u v hu hv ↦ ?_⟩
  rw [poissonExampleDelta_eq_complex]
  exact hbound n hn (u : ℂ) (v : ℂ) (by simpa using hu) (by simpa using hv)

/-! ### Section 3: Exact `1 / n` Asymptotics and Repaired Section 4 Theorem -/

private lemma tendsto_nat_mul_exp_sub_one (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (c / (n : ℝ)) - 1)) atTop (𝓝 c) := by
  have hlim : Tendsto (fun n : ℕ ↦ |(n : ℝ) * (Real.exp (c / (n : ℝ)) - 1) - c|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ c ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ h0
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil |c| + 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcn : |c / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
      have hceil : |c| ≤ Nat.ceil |c| := Nat.le_ceil _
      have hcast : (Nat.ceil |c| : ℝ) ≤ n := by exact_mod_cast (by omega : Nat.ceil |c| ≤ n)
      linarith
    have hbound := Real.abs_exp_sub_one_sub_id_le hcn
    have heq : (n : ℝ) * (Real.exp (c / (n : ℝ)) - 1) - c =
        (n : ℝ) * (Real.exp (c / (n : ℝ)) - 1 - c / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos hn_pos]
    calc
      (n : ℝ) * |Real.exp (c / (n : ℝ)) - 1 - c / (n : ℝ)|
          ≤ (n : ℝ) * (c / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hbound hn_pos.le
      _ = c ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim

private lemma tendsto_nat_inv :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- At `(u, v) = (1, -1)`, `(n : ℝ) * (poissonExampleDelta lam ζ n 1 (-1)).im` converges to
`-2 * (lam * (ζ : ℂ)).im / ‖1 - lam * (ζ : ℂ)‖ ^ 2`. -/
theorem tendsto_mul_poissonExampleDelta_one_neg_one_im {lam : ℂ} (hlam1 : ‖lam‖ < 1)
    (ζ : Circle) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (poissonExampleDelta lam ζ n 1 (-1)).im) atTop
      (𝓝 (-2 * (lam * (ζ : ℂ)).im / ‖1 - lam * (ζ : ℂ)‖ ^ 2)) := by
  let w : ℂ := lam * (ζ : ℂ)
  have h1_pos : 0 < 1 - ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam1 (norm_nonneg _) (by norm_num)
    linarith
  let K : ℝ := (1 - ‖lam‖ ^ 2)⁻¹
  let A_real : ℝ := K * ‖1 - w‖ ^ 2
  have hw_norm : ‖w‖ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have h1w_pos : 0 < ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, hw_norm] at this
    linarith
  have hA_pos : 0 < A_real := mul_pos (inv_pos.mpr h1_pos) (sq_pos_iff.mpr h1w_pos.ne')
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (poissonExampleDelta lam ζ n 1 (-1)).im =
        ((n : ℝ) - 1) / (n : ℝ) *
          ((K * (-((n : ℝ) * (Real.exp (1 / (n : ℝ)) - Real.exp (-1 / (n : ℝ)))) * w.im)) /
            (A_real + (1 - A_real) / (n : ℝ))) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnorm_zeta : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ = ‖1 - w‖ := by
      have hfac : (ζ : ℂ) - starRingEnd ℂ lam = (ζ : ℂ) * (1 - starRingEnd ℂ w) := by
        dsimp [w]
        rw [map_mul]
        calc
          (ζ : ℂ) - starRingEnd ℂ lam =
              (ζ : ℂ) - ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * starRingEnd ℂ lam := by
            rw [mul_comm (ζ : ℂ), conj_zeta_mul_zeta, one_mul]
          _ = (ζ : ℂ) * (1 - starRingEnd ℂ lam * starRingEnd ℂ (ζ : ℂ)) := by ring
      rw [hfac, norm_mul, Circle.norm_coe, one_mul, ← Complex.norm_conj]
      simp
    have hD_eq : opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
        ((n : ℝ) * A_real + (1 - A_real) : ℝ) := by
      rw [opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal hlam1 hn ζ, hnorm_zeta]
      dsimp [A_real, K]
      push_cast
      ring
    have hx_eq : Complex.exp ((starRingEnd ℂ ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) / (n : ℂ)) = 1 := by
      simp
    have hS_eq : ∑ k ∈ Finset.range n,
        (Complex.exp ((starRingEnd ℂ ((-1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) / (n : ℂ))) ^ k =
        (n : ℂ) := by
      simp
    have hdelta := poissonExampleDeltaℂ_identity hlam1 ζ hn ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ)
    dsimp only at hdelta
    rw [← poissonExampleDelta_eq_complex, hD_eq, hS_eq, hx_eq, one_pow] at hdelta
    set B : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
      ((Complex.exp (starRingEnd ℂ ((-1 : ℝ) : ℂ) / (n : ℂ)) - w) *
        (Complex.exp (((1 : ℝ) : ℂ) / (n : ℂ)) - starRingEnd ℂ w))
    set A : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ)
    have hA_real_eq : A = (A_real : ℂ) := by
      dsimp [A, A_real, K]
      rw [hnorm_zeta]
      push_cast
      rfl
    have hnum_simp : (n : ℂ) * (B - A) * (n : ℂ) + (n : ℂ) * (1 - B * 1) - (1 - A) * (n : ℂ) =
        (n : ℂ) * ((n : ℂ) - 1) * (B - A) := by ring
    rw [hnum_simp] at hdelta
    have hD_pos : 0 < (n : ℝ) * A_real + (1 - A_real) := by
      have : (n : ℝ) * A_real + (1 - A_real) = 1 + ((n : ℝ) - 1) * A_real := by ring
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    have hdn_ne : (n : ℂ) * (((n : ℝ) * A_real + (1 - A_real) : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
      exact Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hdelta_simp : poissonExampleDelta lam ζ n 1 (-1) =
        ((n : ℂ) - 1) * (B - A) / (((n : ℝ) * A_real + (1 - A_real) : ℝ) : ℂ) := by
      rw [hdelta, div_eq_div_iff hdn_ne (Complex.ofReal_ne_zero.mpr hD_pos.ne')]
      ring
    have hB_im : B.im = K * (-(Real.exp (1 / (n : ℝ)) - Real.exp (-1 / (n : ℝ))) * w.im) := by
      have hexp1 : Complex.exp ((1 : ℂ) / (n : ℂ)) = (Real.exp (1 / (n : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          ← Complex.ofReal_exp]
      have hexpm1 : Complex.exp (starRingEnd ℂ ((-1 : ℝ) : ℂ) / (n : ℂ)) =
          (Real.exp (-1 / (n : ℝ)) : ℂ) := by
        rw [Complex.conj_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          ← Complex.ofReal_exp]
      have hK_eq : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ = (K : ℂ) := by dsimp [K]; push_cast; rfl
      dsimp [B]
      rw [hK_eq, hexp1, hexpm1, Complex.im_ofReal_mul]
      have him_prod : (((Real.exp (-1 / (n : ℝ)) : ℂ) - w) *
          ((Real.exp (1 / (n : ℝ)) : ℂ) - starRingEnd ℂ w)).im =
          -(Real.exp (1 / (n : ℝ)) - Real.exp (-1 / (n : ℝ))) * w.im := by
        simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [him_prod]
    have hBA_im : (B - A).im = B.im := by
      rw [hA_real_eq, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [hdelta_simp, Complex.div_ofReal_im, Complex.mul_im, hBA_im, hB_im]
    have hreal_part : ((n : ℂ) - 1).re = (n : ℝ) - 1 := by simp
    have him_part : ((n : ℂ) - 1).im = 0 := by simp
    rw [hreal_part, him_part, zero_mul, add_zero]
    field_simp [hn_pos.ne', hD_pos.ne']
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) / (n : ℝ) = 1 - ((n : ℝ))⁻¹ :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]⟩
    refine Tendsto.congr' (EventuallyEq.symm hsub) ?_
    simpa using tendsto_const_nhds.sub tendsto_nat_inv
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (1 / (n : ℝ)) - Real.exp (-1 / (n : ℝ))))
      atTop (𝓝 2) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) * (Real.exp (1 / (n : ℝ)) - Real.exp (-1 / (n : ℝ)))) =
        fun n : ℕ ↦ (n : ℝ) * (Real.exp (1 / (n : ℝ)) - 1) -
          (n : ℝ) * (Real.exp ((-1 : ℝ) / (n : ℝ)) - 1) := by
      ext n; ring
    rw [heq]
    have hsub := (tendsto_nat_mul_exp_sub_one 1).sub (tendsto_nat_mul_exp_sub_one (-1))
    simpa [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num] using hsub
  have h3 : Tendsto (fun n : ℕ ↦ A_real + (1 - A_real) / (n : ℝ)) atTop (𝓝 A_real) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := A_real)).add
        ((tendsto_const_nhds (x := 1 - A_real)).mul tendsto_nat_inv)
  have hnum_t : Tendsto (fun n : ℕ ↦
      K * (-((n : ℝ) * (Real.exp (1 / (n : ℝ)) - Real.exp (-1 / (n : ℝ)))) * w.im)) atTop
      (𝓝 (K * (-2 * w.im))) :=
    (tendsto_const_nhds (x := K)).mul
      ((h2.neg).mul (tendsto_const_nhds (x := w.im)))
  have hlim := h1.mul (hnum_t.div h3 hA_pos.ne')
  have hlim_eq : 1 * (K * (-2 * w.im) / A_real) =
      -2 * (lam * (ζ : ℂ)).im / ‖1 - lam * (ζ : ℂ)‖ ^ 2 := by
    dsimp [A_real, K, w]
    field_simp [h1_pos.ne', h1w_pos.ne']
  rw [hlim_eq] at hlim
  exact hlim

/-- When `(lam * (ζ : ℂ)).im = 0` and `‖lam‖ < 1`, at `(u, v) = (1, 1)` the scaled real part
`(n : ℝ) * (poissonExampleDelta lam ζ n 1 1).re` converges to
`2 * (lam * (ζ : ℂ)).re / (1 - (lam * (ζ : ℂ)).re)`. -/
theorem tendsto_mul_poissonExampleDelta_one_one_re {lam : ℂ} (hlam1 : ‖lam‖ < 1)
    {ζ : Circle} (him : (lam * (ζ : ℂ)).im = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (poissonExampleDelta lam ζ n 1 1).re) atTop
      (𝓝 (2 * (lam * (ζ : ℂ)).re / (1 - (lam * (ζ : ℂ)).re))) := by
  let w : ℂ := lam * (ζ : ℂ)
  let wr : ℝ := w.re
  have hw_eq : w = (wr : ℂ) := Complex.ext rfl him
  have hw_norm : |wr| = ‖lam‖ := by
    calc
      |wr| = ‖(wr : ℂ)‖ := (Complex.norm_real wr).symm
      _ = ‖w‖ := by rw [← hw_eq]
      _ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have hwr_lt : |wr| < 1 := by rwa [hw_norm]
  have h1m_pos : 0 < 1 - wr := by linarith [(abs_lt.mp hwr_lt).2]
  have h1p_pos : 0 < 1 + wr := by linarith [(abs_lt.mp hwr_lt).1]
  have h1_pos : 0 < 1 - ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam1 (norm_nonneg _) (by norm_num)
    linarith
  let K : ℝ := (1 - ‖lam‖ ^ 2)⁻¹
  have hK_eq : K = (1 - wr ^ 2)⁻¹ := by
    dsimp [K]
    rw [← hw_norm, sq_abs]
  let A_real : ℝ := K * (1 - wr) ^ 2
  have hA_eq_frac : A_real = (1 - wr) / (1 + wr) := by
    rw [show A_real = K * (1 - wr) ^ 2 from rfl, hK_eq]
    have hsq : 1 - wr ^ 2 = (1 - wr) * (1 + wr) := by ring
    rw [hsq]
    field_simp [h1m_pos.ne', h1p_pos.ne']
  have hA_pos : 0 < A_real := by
    rw [hA_eq_frac]
    exact div_pos h1m_pos h1p_pos
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (poissonExampleDelta lam ζ n 1 1).re =
        (((n : ℝ) * (K * ((Real.exp (1 / (n : ℝ)) - 1) *
              (Real.exp (1 / (n : ℝ)) + 1 - 2 * wr)))) *
            ((Real.exp 2 - 1) / ((n : ℝ) * (Real.exp (2 / (n : ℝ)) - 1))) +
          (1 - K * (Real.exp (1 / (n : ℝ)) - wr) ^ 2 *
            Real.exp (2 * ((n : ℝ) - 1) / (n : ℝ))) -
          (1 - A_real) * ((Real.exp 2 - 1) / ((n : ℝ) * (Real.exp (2 / (n : ℝ)) - 1)))) /
          (A_real + (1 - A_real) / (n : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnorm_zeta : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ = |1 - wr| := by
      have hfac : (ζ : ℂ) - starRingEnd ℂ lam = (ζ : ℂ) * (1 - (wr : ℂ)) := by
        rw [← hw_eq]
        have hc : starRingEnd ℂ w = w := by rw [hw_eq, Complex.conj_ofReal]
        dsimp [w] at hc ⊢
        calc
          (ζ : ℂ) - starRingEnd ℂ lam =
              (ζ : ℂ) - ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * starRingEnd ℂ lam := by
            rw [mul_comm (ζ : ℂ), conj_zeta_mul_zeta, one_mul]
          _ = (ζ : ℂ) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))) := by rw [map_mul]; ring
          _ = (ζ : ℂ) * (1 - lam * (ζ : ℂ)) := by rw [hc]
      rw [hfac, norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hnorm_zeta_sq : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 = (1 - wr) ^ 2 := by
      rw [hnorm_zeta, sq_abs]
    have hD_eq : opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
        ((n : ℝ) * A_real + (1 - A_real) : ℝ) := by
      rw [opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal hlam1 hn ζ,
        hnorm_zeta_sq]
      dsimp [A_real, K]
      push_cast
      ring
    have hx_eq : Complex.exp ((starRingEnd ℂ ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) / (n : ℂ)) =
        (Real.exp (2 / (n : ℝ)) : ℂ) := by
      rw [Complex.conj_ofReal, Complex.ofReal_one, one_add_one_eq_two, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_exp]
    have hx_ne : Real.exp (2 / (n : ℝ)) ≠ 1 :=
      (Real.one_lt_exp_iff.mpr (by positivity)).ne'
    have hS_real : ∑ k ∈ Finset.range n, (Real.exp (2 / (n : ℝ))) ^ k =
        (Real.exp 2 - 1) / (Real.exp (2 / (n : ℝ)) - 1) := by
      have hgeom := geom_sum_mul_neg (Real.exp (2 / (n : ℝ))) n
      have hpow : Real.exp (2 / (n : ℝ)) ^ n = Real.exp 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hn_pos.ne']
      rw [hpow] at hgeom
      have hsub_ne : Real.exp (2 / (n : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hx_ne
      rw [eq_div_iff hsub_ne]
      linarith
    let S_real : ℝ := (Real.exp 2 - 1) / (Real.exp (2 / (n : ℝ)) - 1)
    have hS_eq : ∑ k ∈ Finset.range n,
        (Complex.exp ((starRingEnd ℂ ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ)) / (n : ℂ))) ^ k =
        (S_real : ℂ) := by
      rw [hx_eq]
      dsimp [S_real]
      rw [← hS_real]
      push_cast
      rfl
    have hx_pow_eq : (Real.exp (2 / (n : ℝ))) ^ (n - 1) =
        Real.exp (2 * ((n : ℝ) - 1) / (n : ℝ)) := by
      rw [← Real.exp_nat_mul, Nat.cast_sub hn]
      congr 1
      ring
    let B_real : ℝ := K * (Real.exp (1 / (n : ℝ)) - wr) ^ 2
    have hB_eq : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
        ((Complex.exp (starRingEnd ℂ ((1 : ℝ) : ℂ) / (n : ℂ)) - w) *
          (Complex.exp (((1 : ℝ) : ℂ) / (n : ℂ)) - starRingEnd ℂ w)) = (B_real : ℂ) := by
      have hexp1 : Complex.exp (((1 : ℝ) : ℂ) / (n : ℂ)) = (Real.exp (1 / (n : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_exp]
      rw [Complex.conj_ofReal, hexp1, hw_eq, Complex.conj_ofReal]
      dsimp [B_real, K]
      push_cast
      ring
    have hA_eq : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ) =
        (A_real : ℂ) := by
      rw [hnorm_zeta_sq]
      dsimp [A_real, K]
      push_cast
      rfl
    have hdelta := poissonExampleDeltaℂ_identity hlam1 ζ hn ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ)
    dsimp only at hdelta
    rw [← poissonExampleDelta_eq_complex, hD_eq, hS_eq, hx_eq, hB_eq, hA_eq] at hdelta
    have hpow_cast : ((Real.exp (2 / (n : ℝ)) : ℂ) ^ (n - 1)) =
        ((Real.exp (2 * ((n : ℝ) - 1) / (n : ℝ)) : ℝ) : ℂ) := by
      rw [← hx_pow_eq]
      push_cast
      rfl
    rw [hpow_cast] at hdelta
    have h_all_real : poissonExampleDelta lam ζ n 1 1 =
        ((((n : ℝ) * (B_real - A_real) * S_real +
            (n : ℝ) * (1 - B_real * Real.exp (2 * ((n : ℝ) - 1) / (n : ℝ))) -
            (1 - A_real) * S_real) /
          ((n : ℝ) * ((n : ℝ) * A_real + (1 - A_real))) : ℝ) : ℂ) := by
      rw [hdelta]
      push_cast
      rfl
    rw [h_all_real, Complex.ofReal_re]
    have hBA_diff : B_real - A_real =
        K * ((Real.exp (1 / (n : ℝ)) - 1) * (Real.exp (1 / (n : ℝ)) + 1 - 2 * wr)) := by
      dsimp [B_real, A_real]
      ring
    have hS_div : S_real / (n : ℝ) =
        (Real.exp 2 - 1) / ((n : ℝ) * (Real.exp (2 / (n : ℝ)) - 1)) := by
      dsimp [S_real]
      rw [div_div, mul_comm _ (n : ℝ)]
    have hD_pos : 0 < (n : ℝ) * A_real + (1 - A_real) := by
      have : (n : ℝ) * A_real + (1 - A_real) = 1 + ((n : ℝ) - 1) * A_real := by ring
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    have hx_sub_ne : Real.exp (2 / (n : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hx_ne
    rw [← hS_div, ← hBA_diff]
    dsimp [B_real]
    field_simp [hn_pos.ne', hD_pos.ne', hx_sub_ne]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (1 / (n : ℝ)) - 1)) atTop (𝓝 1) :=
    tendsto_nat_mul_exp_sub_one 1
  have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (2 / (n : ℝ)) - 1)) atTop (𝓝 2) :=
    tendsto_nat_mul_exp_sub_one 2
  have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def, Real.exp_zero] using hcomp
  have hexp2_tail : Tendsto (fun n : ℕ ↦ Real.exp (2 * ((n : ℝ) - 1) / (n : ℝ)))
      atTop (𝓝 (Real.exp 2)) := by
    have harg : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 2) := by
      have hsub : ∀ᶠ n : ℕ in atTop,
          2 * ((n : ℝ) - 1) / (n : ℝ) = 2 - 2 * ((n : ℝ))⁻¹ :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]⟩
      refine Tendsto.congr' (EventuallyEq.symm hsub) ?_
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_nat_inv)
    exact (Real.continuous_exp.tendsto 2).comp harg
  let L : ℝ := (Real.exp 2 - 1) / 2
  have hS : Tendsto (fun n : ℕ ↦ (Real.exp 2 - 1) / ((n : ℝ) * (Real.exp (2 / (n : ℝ)) - 1)))
      atTop (𝓝 L) :=
    (tendsto_const_nhds (x := Real.exp 2 - 1)).div ht2 (by norm_num)
  have hBA : Tendsto (fun n : ℕ ↦ (n : ℝ) * (K * ((Real.exp (1 / (n : ℝ)) - 1) *
      (Real.exp (1 / (n : ℝ)) + 1 - 2 * wr)))) atTop (𝓝 (K * (1 * (1 + 1 - 2 * wr)))) := by
    have hrw : (fun n : ℕ ↦ (n : ℝ) * (K * ((Real.exp (1 / (n : ℝ)) - 1) *
        (Real.exp (1 / (n : ℝ)) + 1 - 2 * wr)))) =
        fun n : ℕ ↦ K * (((n : ℝ) * (Real.exp (1 / (n : ℝ)) - 1)) *
          (Real.exp (1 / (n : ℝ)) + 1 - 2 * wr)) := by
      ext n; ring
    rw [hrw]
    exact (tendsto_const_nhds (x := K)).mul
      (ht1.mul ((hexp1.add (tendsto_const_nhds (x := (1 : ℝ)))).sub
        (tendsto_const_nhds (x := 2 * wr))))
  have hBtail : Tendsto (fun n : ℕ ↦
      1 - K * (Real.exp (1 / (n : ℝ)) - wr) ^ 2 * Real.exp (2 * ((n : ℝ) - 1) / (n : ℝ)))
      atTop (𝓝 (1 - K * (1 - wr) ^ 2 * Real.exp 2)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := K)).mul
        ((hexp1.sub (tendsto_const_nhds (x := wr))).pow 2)).mul hexp2_tail)
  have hden : Tendsto (fun n : ℕ ↦ A_real + (1 - A_real) / (n : ℝ)) atTop (𝓝 A_real) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := A_real)).add
        ((tendsto_const_nhds (x := 1 - A_real)).mul tendsto_nat_inv)
  have hlim := (((hBA.mul hS).add hBtail).sub
    ((tendsto_const_nhds (x := 1 - A_real)).mul hS)).div hden hA_pos.ne'
  have hlim_eq :
      (K * (1 * (1 + 1 - 2 * wr)) * L + (1 - K * (1 - wr) ^ 2 * Real.exp 2) -
          (1 - A_real) * L) /
        A_real =
      2 * (lam * (ζ : ℂ)).re / (1 - (lam * (ζ : ℂ)).re) := by
    have hE2 : Real.exp 2 = 2 * L + 1 := by dsimp [L]; ring
    change (K * (1 * (1 + 1 - 2 * wr)) * L + (1 - K * (1 - wr) ^ 2 * Real.exp 2) -
        (1 - A_real) * L) / A_real = 2 * wr / (1 - wr)
    rw [hA_eq_frac, hK_eq, hE2]
    have h1m2 : 1 - wr ^ 2 = (1 - wr) * (1 + wr) := by ring
    rw [h1m2]
    field_simp [h1m_pos.ne', h1p_pos.ne']
    ring
  rw [hlim_eq] at hlim
  exact hlim

private lemma poissonExampleDelta_lower_witness {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1)
    (ζ : Circle) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ c₁ / (n : ℝ) ≤ ‖poissonExampleDelta lam ζ n u v‖ := by
  let w : ℂ := lam * (ζ : ℂ)
  have hw_ne : w ≠ 0 := mul_ne_zero hlam0 ζ.coe_ne_zero
  have hw_norm : ‖w‖ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  by_cases him : w.im ≠ 0
  · have ht := (tendsto_mul_poissonExampleDelta_one_neg_one_im hlam1 ζ).abs
    let L : ℝ := |-2 * w.im / ‖1 - w‖ ^ 2|
    have h1w_ne : ‖1 - w‖ ≠ 0 := by
      have hle : 1 - ‖lam‖ ≤ ‖1 - w‖ := by
        have := norm_sub_norm_le (1 : ℂ) w
        rwa [norm_one, hw_norm] at this
      linarith
    have hL_pos : 0 < L := abs_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num) him)
      (pow_ne_zero 2 h1w_ne))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (L / 2) (half_pos hL_pos)
    refine ⟨L / 2, half_pos hL_pos, max N₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    refine ⟨1, -1, by norm_num, by norm_num, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      ((le_max_right N₁ 1).trans hn))
    have hdist := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hge : L / 2 ≤ |(n : ℝ) * (poissonExampleDelta lam ζ n 1 (-1)).im| := by linarith
    have him_le : |(n : ℝ) * (poissonExampleDelta lam ζ n 1 (-1)).im| ≤
        (n : ℝ) * ‖poissonExampleDelta lam ζ n 1 (-1)‖ := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hn_pos.le
    rw [div_le_iff₀ hn_pos]
    linarith
  · push Not at him
    have hwr_ne : w.re ≠ 0 := fun hre ↦ hw_ne (Complex.ext hre him)
    have hwr_lt : |w.re| < 1 := by
      have : |w.re| = ‖w‖ := by
        have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
        calc
          |w.re| = ‖(w.re : ℂ)‖ := (Complex.norm_real _).symm
          _ = ‖w‖ := by rw [← hw_eq]
      linarith
    have h1m_ne : 1 - w.re ≠ 0 := by linarith [(abs_lt.mp hwr_lt).2]
    have ht := (tendsto_mul_poissonExampleDelta_one_one_re hlam1 him).abs
    let L : ℝ := |2 * w.re / (1 - w.re)|
    have hL_pos : 0 < L := abs_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num) hwr_ne) h1m_ne)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (L / 2) (half_pos hL_pos)
    refine ⟨L / 2, half_pos hL_pos, max N₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      ((le_max_right N₁ 1).trans hn))
    have hdist := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hge : L / 2 ≤ |(n : ℝ) * (poissonExampleDelta lam ζ n 1 1).re| := by linarith
    have hre_le : |(n : ℝ) * (poissonExampleDelta lam ζ n 1 1).re| ≤
        (n : ℝ) * ‖poissonExampleDelta lam ζ n 1 1‖ := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn_pos.le
    rw [div_le_iff₀ hn_pos]
    linarith

/-- Two-sided `1 / n` asymptotics for the Poisson-kernel universality remainder: for every
`lam ≠ 0` with `‖lam‖ < 1` and every `ζ : Circle`,
`sup_{|u|, |v| ≤ 1} ‖poissonExampleDelta lam ζ n u v‖` is bounded both below and above by
positive constant multiples of `1 / n` for all sufficiently large `n`. -/
theorem poissonExample_sup_asymp {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1) (ζ : Circle) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ / (n : ℝ) ≤
          sSup {r : ℝ | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ r = ‖poissonExampleDelta lam ζ n u v‖} ∧
        sSup {r : ℝ | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ r = ‖poissonExampleDelta lam ζ n u v‖} ≤
          c₂ / (n : ℝ) := by
  obtain ⟨c₂, hc₂, hupper⟩ := norm_poissonExampleDelta_le hlam1 ζ
  obtain ⟨c₁, hc₁, N₁, hN₁_ge, hlow⟩ := poissonExampleDelta_lower_witness hlam0 hlam1 ζ
  refine ⟨c₁, c₂, hc₁, hc₂, N₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₁_ge.trans hn
  let S : Set ℝ :=
    {r : ℝ | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ r = ‖poissonExampleDelta lam ζ n u v‖}
  have hS_ne : S.Nonempty :=
    ⟨‖poissonExampleDelta lam ζ n 0 0‖, 0, 0, by norm_num, by norm_num, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨c₂ / (n : ℝ), ?_⟩
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact hupper n hn1 u v hu hv
  have hsup_le : sSup S ≤ c₂ / (n : ℝ) := by
    refine csSup_le hS_ne ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact hupper n hn1 u v hu hv
  obtain ⟨u₀, v₀, hu₀, hv₀, hle⟩ := hlow n hn
  have hsup_ge : c₁ / (n : ℝ) ≤ sSup S :=
    hle.trans (le_csSup hS_bdd ⟨u₀, v₀, hu₀, hv₀, rfl⟩)
  exact ⟨hsup_ge, hsup_le⟩

/-- Complex-parameter version of `poissonExample_sup_asymp`: for `lam ≠ 0` with `‖lam‖ < 1` and
`ζ : Circle`, `sup_{‖u‖, ‖v‖ ≤ 1} ‖poissonExampleDeltaℂ lam ζ n u v‖` has exact `1 / n` rate. -/
theorem poissonExample_sup_asympℂ {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1) (ζ : Circle) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ / (n : ℝ) ≤
          sSup {r : ℝ | ∃ u v : ℂ,
            ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖poissonExampleDeltaℂ lam ζ n u v‖} ∧
        sSup {r : ℝ | ∃ u v : ℂ,
            ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖poissonExampleDeltaℂ lam ζ n u v‖} ≤
          c₂ / (n : ℝ) := by
  obtain ⟨c₂, hc₂, hupper⟩ := norm_poissonExampleDeltaℂ_le hlam1 ζ
  obtain ⟨c₁, hc₁, N₁, hN₁_ge, hlow⟩ := poissonExampleDelta_lower_witness hlam0 hlam1 ζ
  refine ⟨c₁, c₂, hc₁, hc₂, N₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₁_ge.trans hn
  let S : Set ℝ :=
    {r : ℝ | ∃ u v : ℂ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖poissonExampleDeltaℂ lam ζ n u v‖}
  have hS_ne : S.Nonempty :=
    ⟨‖poissonExampleDeltaℂ lam ζ n 0 0‖, 0, 0, by norm_num, by norm_num, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨c₂ / (n : ℝ), ?_⟩
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact hupper n hn1 u v hu hv
  have hsup_le : sSup S ≤ c₂ / (n : ℝ) := by
    refine csSup_le hS_ne ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact hupper n hn1 u v hu hv
  obtain ⟨u₀, v₀, hu₀, hv₀, hle⟩ := hlow n hn
  rw [poissonExampleDelta_eq_complex] at hle
  have hsup_ge : c₁ / (n : ℝ) ≤ sSup S :=
    hle.trans (le_csSup hS_bdd ⟨(u₀ : ℂ), (v₀ : ℂ), by simpa using hu₀, by simpa using hv₀, rfl⟩)
  exact ⟨hsup_ge, hsup_le⟩

end Papers.arxiv_2306_13722
end
