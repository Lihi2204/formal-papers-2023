module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Basic
public import Papers.arxiv_2305_00202.ResolventKernel

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Twisted and Untwisted Cosecant Generating Functions

Formalizes Sections 1 and 4 (`main.tex`, lines 99–168, 234–292,
701–766) of Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`): conjugation symmetries, twisted and
untwisted cosecant generating functions,
introduction generating series (`\label{eq:generating_series_one}`–`three`), and a statement
discrepancy disproof with its sharp repaired statement.

## Main declarations

* `conj_untwistedCosecSum`, `conj_cosecRecCoeff`
* `hasSum_resolventRat_zero`, `hasSum_twistedCosecRecCoeff`,
  `hasFPowerSeriesAt_cexp_mul_resolventRat_zero`, `iteratedDeriv_resolventRat_zero`,
  `hasSum_cosecGenRat`, `summable_norm_cosecGenRat`, `exists_pos_lt_sin_sq`,
  `tendstoUniformlyOn_cosecGenRat`, `meromorphic_cosecGenRat`
* `hasSum_resolventSpectralUntwisted`, `two_mul_resolventSpectralUntwisted_eq_cosecGenRatUntwisted`,
  `hasSum_cosecGenRatUntwisted`, `two_mul_resolventSpectralUntwisted_zero`,
  `summable_norm_cosecGenRatUntwisted`, `exists_pos_lt_sin_sq_untwisted`,
  `tendstoUniformlyOn_cosecGenRatUntwisted`, `meromorphic_cosecGenRatUntwisted`,
  `hasFPowerSeriesAt_resolventSpectralUntwisted_zero`,
  `iteratedDeriv_resolventSpectralUntwisted_zero`
* `generating_series_one`, `generating_series_two`, `not_generating_series_three_literal`,
  `generating_series_three_repaired`

## Source correspondence

Corresponds to `main.tex` Sections 1 and 4
(`\label{eq:generating_series_one}`–`three`).

## Formalization Notes

* **Discrepancy #1** (`line 129`): `not_generating_series_three_literal` refutes
  $\cos(2m\beta)$ at $m = 2$, $\beta = 1/2$, $y = 1/2$; `generating_series_three_repaired` uses
  $\cos(2\pi\beta)$.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter Metric Set
open scoped Polynomial Topology

/-! ### Private Helpers -/

private lemma half_not_int : ∀ k : ℤ, (k : ℝ) ≠ 1 / 2 := fun k hk ↦ by
  have h2 : 2 * k = 1 := by exact_mod_cast show 2 * (k : ℝ) = 1 by linarith
  omega

private lemma star_cexp_two_pi_I_mul_real (θ : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma norm_cexp_two_pi_I_mul_real (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasFPowerSeriesAt_ofScalars_congr {f : ℂ → ℂ} {c d : ℕ → ℂ} (h : ∀ k, c k = d k)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ d) 0 :=
  (funext h) ▸ hf

private lemma iteratedDeriv_zero_of_hasFPowerSeriesAt {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  have heq := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hf.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hf)) n
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac] at heq; exact heq

private lemma hasSum_at_zero (c : ℕ → ℂ) :
    HasSum (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) (c 0) := by
  simpa using hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ c n * (0 : ℂ) ^ n) fun _ hn ↦ by
    rw [zero_pow hn, mul_zero]

private lemma mul_twistedCosecSum_zero {m : ℕ} (β : ℝ) (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) (n : ℕ) :
    (m : ℂ) * twistedCosecSum m 0 β n = (cosecSumBasic m β (2 * n) : ℂ) := by
  by_cases hm : m = 0
  · subst hm; simp [twistedCosecSum_def, cosecSumBasic_def]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [twistedCosecSum_def, cosecSumBasic_def, twistDelta_of_not_int hβ, Finset.range_eq_Ico,
    ← mul_assoc, mul_inv_cancel₀ hm0, one_mul, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma geometric_inv_add_hasSum {μ w : ℂ} (hμ : μ ≠ 0) (hw : ‖w‖ < ‖μ‖) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * μ⁻¹ ^ (n + 1) * w ^ n) (1 / (w + μ)) := by
  have hnorm : ‖-w / μ‖ < 1 := by
    rw [norm_div, norm_neg]; exact (div_lt_one (norm_pos_iff.mpr hμ)).mpr hw
  have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left μ⁻¹
  have hval : μ⁻¹ * (1 - -w / μ)⁻¹ = 1 / (w + μ) := by
    field_simp [hμ]; rw [sub_neg_eq_add, add_comm]
  rw [hval] at hg
  refine hg.congr_fun fun n ↦ ?_
  rw [div_pow, neg_pow, div_eq_mul_inv, ← inv_pow, pow_succ']; ring

private lemma hasSum_spectral_finset (S : Finset ℕ) (m : ℕ) (r : ℤ) (β : ℝ) {s : ℂ}
    (hpos : ∀ j ∈ S, 0 < circleLaplacianEigenval m β j)
    (hs : ∀ j ∈ S, ‖s‖ < circleLaplacianEigenval m β j) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) *
        ((m : ℂ)⁻¹ * ∑ j ∈ S,
          (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * (n + 1)) *
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))) * s ^ n)
      ((m : ℂ)⁻¹ * ∑ j ∈ S,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
          (s + (circleLaplacianEigenval m β j : ℂ))) := by
  have hterm (j : ℕ) (hj : j ∈ S) :
      HasSum (fun n : ℕ ↦ (m : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) *
          ((-1 : ℂ) ^ n * (circleLaplacianEigenval m β j : ℂ)⁻¹ ^ (n + 1) * s ^ n))
        ((m : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
          (s + (circleLaplacianEigenval m β j : ℂ)))) := by
    have hlam := hpos j hj
    have hlam_ne : (circleLaplacianEigenval m β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hnorm : ‖s‖ < ‖(circleLaplacianEigenval m β j : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]; exact hs j hj
    have hg := (geometric_inv_add_hasSum hlam_ne hnorm).mul_left
      ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)))
    rw [show (m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) *
        (1 / (s + (circleLaplacianEigenval m β j : ℂ))) =
      (m : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
        (s + (circleLaplacianEigenval m β j : ℂ))) by ring] at hg
    exact hg.congr_fun fun n ↦ by ring
  rw [Finset.mul_sum]
  refine (hasSum_sum hterm).congr_fun fun n ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; simp_rw [mul_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (circleLaplacianEigenval m β j : ℂ)⁻¹ ^ (n + 1) =
      (2 : ℂ)⁻¹ ^ (n + 1) *
        (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * (n + 1)) := by
    rw [circleLaplacianEigenval_def, mul_comm Real.pi _, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, mul_inv, mul_pow]
    congr 1
    rw [inv_pow, Complex.ofReal_inv, pow_mul, inv_pow, inv_pow]
  rw [hpow, mul_comm (r : ℂ) (j : ℂ)]
  ring

private lemma cosec_scale_two_mul_pow (a : ℂ) (n : ℕ) (s : ℂ) :
    a * s ^ n = 2 * ((-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * a * (-2 * s) ^ n) := by
  rw [mul_pow, show (-2 : ℂ) ^ n = (-1 : ℂ) ^ n * (2 : ℂ) ^ n by rw [← mul_pow]; ring]
  have h2 : (2 : ℂ) * ((2 : ℂ)⁻¹ ^ (n + 1) * (2 : ℂ) ^ n) = 1 := by
    rw [pow_succ', show (2 : ℂ) * ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ n * (2 : ℂ) ^ n) =
        (2 * (2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹ * 2) ^ n by rw [mul_pow]; ring,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_pow, one_mul]
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    a * s ^ n = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
        (2 * ((2 : ℂ)⁻¹ ^ (n + 1) * (2 : ℂ) ^ n)) * (a * s ^ n) := by rw [h1, h2, one_mul, one_mul]
    _ = _ := by ring

private lemma norm_cosecSum_finset_le (S : Finset ℕ) (m : ℕ) (r : ℤ) (β : ℝ) {s : ℂ} {ρ : ℝ}
    (hs : ‖s‖ ≤ ρ) (n : ℕ) :
    ‖((m : ℂ)⁻¹ * ∑ j ∈ S,
        (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * (n + 1)) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))) * s ^ n‖ ≤
      (m : ℝ)⁻¹ * ∑ j ∈ S,
        (Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2)⁻¹ *
          (ρ / Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2) ^ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, inv_zero, zero_mul, norm_zero, le_refl]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  rw [norm_mul, norm_pow, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm0.le))
    (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hs n)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (inv_nonneg.mpr hm0.le)).trans_eq ?_
  rw [Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (((r : ℝ) * (j : ℝ) / m : ℝ) : ℂ) by push_cast; ring,
    norm_cexp_two_pi_I_mul_real, mul_one, abs_inv, pow_mul, inv_pow, sq_abs, mul_comm Real.pi _,
    div_pow, inv_pow, pow_succ, div_eq_mul_inv]
  ring

private lemma summable_finset_geom_bound {ι : Type*} (S : Finset ι) {f : ι → ℝ} (c ρ : ℝ)
    (hρ : 0 ≤ ρ) (hf : ∀ j ∈ S, 0 < f j ∧ ρ < f j) :
    Summable (fun n : ℕ ↦ c * ∑ j ∈ S, (f j)⁻¹ * (ρ / f j) ^ n) := by
  have hterm : ∀ j ∈ S, Summable (fun n : ℕ ↦ (f j)⁻¹ * (ρ / f j) ^ n) := fun j hj ↦
    (summable_geometric_of_lt_one (div_nonneg hρ (hf j hj).1.le)
      ((div_lt_one (hf j hj).1).mpr (hf j hj).2)).mul_left _
  exact ((hasSum_sum fun j hj ↦ (hterm j hj).hasSum).summable).mul_left c

private lemma sin_mul_arcsin_ne_zero {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy_ne : y ≠ 0) (hy1 : |y| < 1)
    (hy : ∀ j ∈ Finset.Ico 1 m, y ^ 2 < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    Real.sin ((m : ℝ) * Real.arcsin y) ≠ 0 := by
  have harc_ne : Real.arcsin y ≠ 0 := mt Real.arcsin_eq_zero_iff.mp hy_ne
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa [Real.sin_arcsin (abs_le.mp hy1.le).1 (abs_le.mp hy1.le).2] using hy_ne
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hpi_le : Real.pi / m ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm2)
    have hsin_pos : 0 < Real.sin (Real.pi / m) := Real.sin_pos_of_pos_of_lt_pi
      (div_pos Real.pi_pos hm_pos) (lt_of_le_of_lt hpi_le (by linarith [Real.pi_pos]))
    have hy_abs : |y| < Real.sin (Real.pi / m) := by
      have hsq : |y| ^ 2 < Real.sin (Real.pi / m) ^ 2 := by
        simpa using hy 1 (Finset.mem_Ico.mpr ⟨le_rfl, hm2⟩)
      nlinarith [abs_nonneg y, hsin_pos]
    have h_abs_arcsin : |Real.arcsin y| = Real.arcsin |y| := by
      rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.arcsin_nonneg.mpr hy0)]
      · rw [abs_of_nonpos hy0, abs_of_nonpos (Real.arcsin_nonpos.mpr hy0), ← Real.arcsin_neg]
    have hlt : |Real.arcsin y| < Real.pi / m := by
      rw [h_abs_arcsin, ← Real.arcsin_sin (by linarith [div_pos Real.pi_pos hm_pos]) hpi_le]
      exact Real.arcsin_lt_arcsin (by linarith [abs_nonneg y]) hy_abs (Real.sin_le_one _)
    have hmul_lt : |(m : ℝ) * Real.arcsin y| < Real.pi := by
      rw [abs_mul, abs_of_pos hm_pos]
      exact (mul_lt_mul_of_pos_left hlt hm_pos).trans_eq (mul_div_cancel₀ Real.pi hm_pos.ne')
    rcases lt_or_gt_of_ne (mul_ne_zero hm_pos.ne' harc_ne) with hneg | hpos
    · rw [abs_of_neg hneg] at hmul_lt
      have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) hmul_lt
      rw [Real.sin_neg] at hs; linarith
    · rw [abs_of_pos hpos] at hmul_lt
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hmul_lt).ne'

private lemma cheb_eval_cos_two_arcsin (n : ℕ) {y : ℝ} (hy_ne : y ≠ 0) (hy1 : |y| < 1) :
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (-2 * ((y ^ 2 : ℝ) : ℂ) + 1) =
        ((Real.cos (2 * (n : ℝ) * Real.arcsin y) : ℝ) : ℂ) ∧
      (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 1)).eval (-2 * ((y ^ 2 : ℝ) : ℂ) + 1) =
        (((Real.sin (2 * (n : ℝ) * Real.arcsin y) / Real.sin (2 * Real.arcsin y) : ℝ) : ℂ)) ∧
      Real.sin (2 * Real.arcsin y) = 2 * y * Real.sqrt (1 - y ^ 2) ∧
      Real.sqrt (1 - y ^ 2) ≠ 0 := by
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy1.le
  have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy1]
  have hsqrt_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1y2).ne'
  have hcos2 : Real.cos (2 * Real.arcsin y) = 1 - 2 * y ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt h1y2.le]; ring
  have hsin2 : Real.sin (2 * Real.arcsin y) = 2 * y * Real.sqrt (1 - y ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arcsin hy_mem.1 hy_mem.2, Real.cos_arcsin]
  have hsin2_ne : Real.sin (2 * Real.arcsin y) ≠ 0 := by
    rw [hsin2]; exact mul_ne_zero (mul_ne_zero two_ne_zero hy_ne) hsqrt_ne
  have harg : -2 * ((y ^ 2 : ℝ) : ℂ) + 1 = ((Real.cos (2 * Real.arcsin y) : ℝ) : ℂ) := by
    rw [hcos2]; push_cast; ring
  refine ⟨?_, ?_, hsin2, hsqrt_ne⟩
  · rw [harg, ← Polynomial.Chebyshev.complex_ofReal_eval_T, Polynomial.Chebyshev.T_real_cos]
    congr 2; push_cast; ring
  · rw [harg, ← Polynomial.Chebyshev.complex_ofReal_eval_U,
      show (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cos (2 * Real.arcsin y)) =
        Real.sin (2 * (n : ℝ) * Real.arcsin y) / Real.sin (2 * Real.arcsin y) by
      rw [eq_div_iff hsin2_ne, Polynomial.Chebyshev.U_real_cos]; congr 1; push_cast; ring]

/-! ### Section 1: Conjugation Symmetries -/

section Conjugation

/-- Complex conjugation leaves `untwistedCosecSum m r n` invariant (so it is real-valued). -/
theorem conj_untwistedCosecSum (m : ℕ) (r : ℤ) (n : ℕ) :
    star (untwistedCosecSum m r n) = untwistedCosecSum m r n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [untwistedCosecSum_def]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [untwistedCosecSum_def, Complex.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_Ico] at hi
    exact ⟨m - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Ico] at hj
    rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.star_def]
    have hsin : Real.sin (((m - j : ℕ) : ℝ) * Real.pi / m) = Real.sin ((j : ℝ) * Real.pi / m) := by
      rw [Nat.cast_sub hj.2.le, show ((m : ℝ) - (j : ℝ)) * Real.pi / m =
        Real.pi - (j : ℝ) * Real.pi / m by field_simp [hm0], Real.sin_pi_sub]
    have hexp :
        star (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((m - j : ℕ) : ℂ) / (m : ℂ)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
          2 * Real.pi * Complex.I * (((r : ℝ) * (j : ℝ) / m : ℝ) : ℂ) by push_cast; ring,
        star_cexp_two_pi_I_mul_real, Nat.cast_sub hj.2.le,
        show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * ((m : ℂ) - (j : ℂ)) / (m : ℂ) =
          -2 * Real.pi * Complex.I * (((r : ℝ) * (j : ℝ) / m : ℝ) : ℂ) +
            (r : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hmC]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsin, hexp]

/-- Complex conjugation leaves `cosecRecCoeff m r n` invariant (so it is real-valued). -/
theorem conj_cosecRecCoeff (m : ℕ) (r : ℤ) (n : ℕ) :
    star (cosecRecCoeff m r n) = cosecRecCoeff m r n := by
  rw [cosecRecCoeff_def, star_mul', star_mul', conj_untwistedCosecSum]; simp

end Conjugation

/-! ### Section 2: Theorem 1 — Twisted Cosecant Generating Function -/

section TwistedCosecGenFun

/-- Power-series expansion of `resolventRat m r β` at `s = 0` (`line 740`). -/
theorem hasSum_resolventRat_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < circleLaplacianEigenval m β j) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * twistedCosecSum m r β (n + 1) *
        s ^ n)
      (resolventRat m r β s) := by
  have hne : ∀ j ∈ Finset.range m, s + (circleLaplacianEigenval m β j : ℂ) ≠ 0 := by
    intro j hj h0
    have hlt := hs j hj
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (circleLaplacianEigenval_nonneg m β j)] at hlt
    exact lt_irrefl _ hlt
  rw [resolventRat_eq_spectralSum hm r β hne, spectralResolventSum_def]
  simpa only [twistedCosecSum_def] using hasSum_spectral_finset (Finset.range m) m r β
    (fun j _ ↦ circleLaplacianEigenval_pos_of_not_int hm hβ j) hs

/-- Power-series expansion for `exp (2πi β ℓ / m) * resolventRat m r β s` with coefficients
`twistedCosecRecCoeff m r β n`. -/
theorem hasSum_twistedCosecRecCoeff {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < circleLaplacianEigenval m β j) :
    HasSum (fun n : ℕ ↦ twistedCosecRecCoeff m r β n * s ^ n)
      (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        resolventRat m r β s) := by
  refine ((hasSum_resolventRat_zero hm r hβ hs).mul_left _).congr_fun fun n ↦ ?_
  rw [twistedCosecRecCoeff_def]; ring

/-- Formal power-series representation at `s = 0` of
`s ↦ exp (2πi β ℓ / m) * resolventRat m r β s`. -/
theorem hasFPowerSeriesAt_cexp_mul_resolventRat_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    HasFPowerSeriesAt
      (fun s : ℂ ↦
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
          resolventRat m r β s)
      (FormalMultilinearSeries.ofScalars ℂ (twistedCosecRecCoeff m r β)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  have hball : ∀ᶠ z : ℂ in 𝓝 0, ∀ j ∈ Finset.range m, ‖z‖ < circleLaplacianEigenval m β j := by
    rw [Finset.eventually_all]
    exact fun j _ ↦ Filter.Eventually.mono
      (Metric.ball_mem_nhds (0 : ℂ) (circleLaplacianEigenval_pos_of_not_int hm hβ j))
      fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz
  filter_upwards [hball] with z hz
  rw [zero_add]
  exact (hasSum_twistedCosecRecCoeff hm r hβ hz).congr_fun fun n ↦ by
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]

/-- `n`-th derivative of `resolventRat m r β` at `s = 0` (`line 735`). -/
theorem iteratedDeriv_resolventRat_zero {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) (n : ℕ) :
    iteratedDeriv n (resolventRat m r β) 0 =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (2 : ℂ)⁻¹ ^ (n + 1) * twistedCosecSum m r β (n + 1) := by
  let c : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ))
  have hce : c * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) =
      1 := by
    dsimp only [c]; rw [← Complex.exp_add, show -2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) *
      (remMod m r : ℂ) / (m : ℂ) + 2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) /
      (m : ℂ) = 0 by ring, Complex.exp_zero]
  have hmul := (hasFPowerSeriesAt_cexp_mul_resolventRat_zero hm r hβ).const_smul (c := c)
  have hfun : (c • fun s : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      (remMod m r : ℂ) / (m : ℂ)) * resolventRat m r β s) = resolventRat m r β := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hce, one_mul]
  rw [hfun] at hmul
  have hcoeff : ∀ k : ℕ, c • twistedCosecRecCoeff m r β k =
      (-1 : ℂ) ^ k * (2 : ℂ)⁻¹ ^ (k + 1) * twistedCosecSum m r β (k + 1) := fun k ↦ by
    rw [smul_eq_mul, twistedCosecRecCoeff_def]
    calc c * (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
          (-1 : ℂ) ^ k * (2 : ℂ)⁻¹ ^ (k + 1) * twistedCosecSum m r β (k + 1))
        = (c * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ))) *
            ((-1 : ℂ) ^ k * (2 : ℂ)⁻¹ ^ (k + 1) * twistedCosecSum m r β (k + 1)) := by ring
      _ = _ := by rw [hce, one_mul]
  have hps := hasFPowerSeriesAt_ofScalars_congr hcoeff
    ((FormalMultilinearSeries.ofScalars_smul ℂ (twistedCosecRecCoeff m r β) c).symm ▸ hmul)
  rw [iteratedDeriv_zero_of_hasFPowerSeriesAt hps n]; ring

/-- **Twisted cosecant generating series** (`\label{thm: main}`, part 1): on the open disk
`|s| < sin^2(π(j + β)/m)` for all `j < m`, the power series with coefficients
`twistedCosecSum m r β (n + 1)` sums to `cosecGenRat m r β s`. -/
theorem hasSum_cosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β)
    {s : ℂ} (hs : ∀ j ∈ Finset.range m, ‖s‖ < Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2) :
    HasSum (fun n : ℕ ↦ twistedCosecSum m r β (n + 1) * s ^ n) (cosecGenRat m r β s) := by
  have hs' : ∀ j ∈ Finset.range m, ‖-2 * s‖ < circleLaplacianEigenval m β j := fun j hj ↦ by
    rw [circleLaplacianEigenval_def, norm_mul, norm_neg, Complex.norm_ofNat]; linarith [hs j hj]
  have hsum := (hasSum_resolventRat_zero hm r hβ hs').mul_left (2 : ℂ)
  rw [← cosecGenRat_def] at hsum
  exact hsum.congr_fun fun n ↦ cosec_scale_two_mul_pow (twistedCosecSum m r β (n + 1)) n s

/-- Absolute summability of the twisted cosecant generating series inside its disk of convergence.
-/
theorem summable_norm_cosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2) :
    Summable (fun n : ℕ ↦ ‖twistedCosecSum m r β (n + 1) * s ^ n‖) := by
  have hu := summable_finset_geom_bound (Finset.range m) (m : ℝ)⁻¹ ‖s‖ (norm_nonneg s)
    fun j hj ↦ by
      have hne : Real.sin (Real.pi * ((j : ℝ) + β) / m) ≠ 0 := by
        rw [mul_comm Real.pi _]; exact sin_add_div_ne_zero hm hβ j
      exact ⟨by positivity, hs j hj⟩
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    simpa only [← twistedCosecSum_def] using
      norm_cosecSum_finset_le (Finset.range m) m r β (le_refl ‖s‖) n

/-- Existence of a positive radius `ρ > 0` strictly below all `sin^2(π(j + β)/m)` for `1 ≤ m`
and `β ∉ ℤ`. -/
theorem exists_pos_lt_sin_sq {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ j ∈ Finset.range m, ρ < Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 := by
  let S : Finset ℝ :=
    (Finset.range m).image (fun j : ℕ ↦ Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2)
  have hS : S.Nonempty := Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hm⟩
  have hpos : ∀ j : ℕ, 0 < Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 := fun j ↦ by
    have hne : Real.sin (Real.pi * ((j : ℝ) + β) / m) ≠ 0 := by
      rw [mul_comm Real.pi _]; exact sin_add_div_ne_zero hm hβ j
    positivity
  refine ⟨S.min' hS / 2, ?_, fun j hj ↦ ?_⟩
  · obtain ⟨j, _, _⟩ := Finset.mem_image.mp (S.min'_mem hS); linarith [hpos j]
  · have hle : S.min' hS ≤ Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ hj)
    linarith [hpos j]

/-- Uniform convergence of the twisted cosecant generating series on every closed subdisk
`closedBall 0 ρ` strictly inside the poles. -/
theorem tendstoUniformlyOn_cosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) {ρ : ℝ}
    (hρ : ∀ j ∈ Finset.range m, ρ < Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range N, twistedCosecSum m r β (n + 1) * s ^ n)
      (cosecGenRat m r β) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  by_cases hρ0 : 0 ≤ ρ
  · have hu := summable_finset_geom_bound (Finset.range m) (m : ℝ)⁻¹ ρ hρ0 fun j hj ↦ by
      have hne : Real.sin (Real.pi * ((j : ℝ) + β) / m) ≠ 0 := by
        rw [mul_comm Real.pi _]; exact sin_add_div_ne_zero hm hβ j
      exact ⟨by positivity, hρ j hj⟩
    refine (tendstoUniformlyOn_tsum_nat hu fun n s hs ↦ ?_).congr_right fun s hs ↦ ?_
    · rw [Metric.mem_closedBall, dist_zero_right] at hs
      simpa only [← twistedCosecSum_def] using norm_cosecSum_finset_le (Finset.range m) m r β hs n
    · rw [Metric.mem_closedBall, dist_zero_right] at hs
      exact (hasSum_cosecGenRat hm r hβ fun j hj ↦ hs.trans_lt (hρ j hj)).tsum_eq
  · rw [not_le] at hρ0; rw [Metric.closedBall_eq_empty.mpr hρ0]; exact tendstoUniformlyOn_empty

/-- Global meromorphy of `cosecGenRat m r β` on `ℂ`. -/
theorem meromorphic_cosecGenRat (m : ℕ) (r : ℤ) (β : ℝ) :
    Meromorphic (cosecGenRat m r β) := by
  rw [show cosecGenRat m r β = fun s ↦ 2 *
      (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (-2 * s + 1) +
            Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (-2 * s + 1)) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (-2 * s + 1) -
            Complex.cos (2 * Real.pi * (β : ℂ))))) from
    funext fun s ↦ by rw [cosecGenRat_def, resolventRat_def]]
  intro s
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ -2 * w + 1) s := by fun_prop
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦
      (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (-2 * w + 1) +
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (-2 * w + 1)) s :=
    (hlin.aeval_polynomial _).add (analyticAt_const.mul (hlin.aeval_polynomial _))
  have hden : AnalyticAt ℂ (fun w : ℂ ↦
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (-2 * w + 1) -
        Complex.cos (2 * Real.pi * (β : ℂ))) s :=
    (hlin.aeval_polynomial _).sub analyticAt_const
  exact (MeromorphicAt.const 2 s).mul
    ((MeromorphicAt.const _ s).mul (hnum.meromorphicAt.div hden.meromorphicAt))

end TwistedCosecGenFun

/-! ### Section 3: Theorem 1 — Untwisted Cosecant Generating Function -/

section UntwistedCosecGenFun

/-- Power-series expansion of `resolventSpectralUntwisted m r` on the disk
`‖s‖ < circleLaplacianEigenval m 0 j` for `1 ≤ j < m` (valid at `s = 0` as well). -/
theorem hasSum_resolventSpectralUntwisted (m : ℕ) (r : ℤ) {s : ℂ}
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < circleLaplacianEigenval m 0 j) :
    HasSum (fun n : ℕ ↦ cosecRecCoeff m r n * s ^ n) (resolventSpectralUntwisted m r s) := by
  rw [resolventSpectralUntwisted_def]
  have hpos : ∀ j ∈ Finset.Ico 1 m, 0 < circleLaplacianEigenval m 0 j := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; exact circleLaplacianEigenval_zero_pos hj.1 hj.2
  simpa only [cosecRecCoeff_def, untwistedCosecSum_def, add_zero] using
    hasSum_spectral_finset (Finset.Ico 1 m) m r 0 hpos hs

private lemma hasSum_two_mul_resolventSpectralUntwisted (m : ℕ) (r : ℤ) {s : ℂ}
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    HasSum (fun n : ℕ ↦ untwistedCosecSum m r (n + 1) * s ^ n)
      (2 * resolventSpectralUntwisted m r (-2 * s)) := by
  have hs' : ∀ j ∈ Finset.Ico 1 m, ‖-2 * s‖ < circleLaplacianEigenval m 0 j := fun j hj ↦ by
    rw [circleLaplacianEigenval_def, add_zero, mul_comm Real.pi _, norm_mul, norm_neg,
      Complex.norm_ofNat]; linarith [hs j hj]
  refine ((hasSum_resolventSpectralUntwisted m r hs').mul_left (2 : ℂ)).congr_fun fun n ↦ ?_
  rw [cosecRecCoeff_def]
  exact cosec_scale_two_mul_pow (untwistedCosecSum m r (n + 1)) n s

/-- Relation between `2 * resolventSpectralUntwisted m r (-2 * s)` and `cosecGenRatUntwisted m r s`
for `s ≠ 0` inside the disk of convergence. -/
theorem two_mul_resolventSpectralUntwisted_eq_cosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m)
    (r : ℤ) {s : ℂ} (hs_ne : s ≠ 0)
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    2 * resolventSpectralUntwisted m r (-2 * s) = cosecGenRatUntwisted m r s := by
  have hne_all : ∀ j ∈ Finset.range m, -2 * s + (circleLaplacianEigenval m 0 j : ℂ) ≠ 0 := by
    intro j hj h0; rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hlam0 : circleLaplacianEigenval m 0 0 = 0 := by rw [circleLaplacianEigenval_def]; simp
      rw [hlam0, Complex.ofReal_zero, add_zero, mul_eq_zero] at h0
      exact hs_ne (h0.resolve_left (by norm_num))
    · have hlt := hs j (Finset.mem_Ico.mpr ⟨hj0, hj⟩)
      have hlam_pos := circleLaplacianEigenval_zero_pos hj0 hj
      have hnorm : ‖-2 * s‖ = circleLaplacianEigenval m 0 j := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hlam_pos.le]
      rw [norm_mul, norm_neg, Complex.norm_ofNat, circleLaplacianEigenval_def, add_zero,
        mul_comm Real.pi _] at hnorm
      linarith
  have hden : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (-2 * s + 1) - 1 ≠ 0 := by
    simpa using (mt (resolventRat_den_eq_zero_iff hm 0 (-2 * s)).mp
      fun ⟨j, hj, h0⟩ ↦ hne_all j hj h0)
  rw [cosecGenRatUntwisted_def, resolventRatUntwisted_eq_spectralSum hm r hden]

/-- **Untwisted cosecant generating series** (`\label{thm: main}`, part 2): for `s ≠ 0` with
`|s| < sin^2(jπ/m)` for `1 ≤ j < m`, the series with coefficients `untwistedCosecSum m r (n + 1)`
sums to `cosecGenRatUntwisted m r s`. -/
theorem hasSum_cosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {s : ℂ} (hs_ne : s ≠ 0)
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    HasSum (fun n : ℕ ↦ untwistedCosecSum m r (n + 1) * s ^ n) (cosecGenRatUntwisted m r s) := by
  rw [← two_mul_resolventSpectralUntwisted_eq_cosecGenRatUntwisted hm r hs_ne hs]
  exact hasSum_two_mul_resolventSpectralUntwisted m r hs

/-- Value of `2 * resolventSpectralUntwisted m r (-2 * s)` at `s = 0`. -/
theorem two_mul_resolventSpectralUntwisted_zero (m : ℕ) (r : ℤ) :
    2 * resolventSpectralUntwisted m r (-2 * (0 : ℂ)) = untwistedCosecSum m r 1 := by
  have hs0 : ∀ j ∈ Finset.Ico 1 m, ‖(0 : ℂ)‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2 := by
    intro j hj; rw [Finset.mem_Ico] at hj; rw [norm_zero]
    have := sin_div_pos_of_mem_Ioo hj.1 hj.2; positivity
  exact (hasSum_two_mul_resolventSpectralUntwisted m r hs0).unique
    (hasSum_at_zero (fun n ↦ untwistedCosecSum m r (n + 1)))

/-- Absolute summability of the untwisted cosecant generating series inside its disk of
convergence. -/
theorem summable_norm_cosecGenRatUntwisted (m : ℕ) (r : ℤ) {s : ℂ}
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    Summable (fun n : ℕ ↦ ‖untwistedCosecSum m r (n + 1) * s ^ n‖) := by
  have hu := summable_finset_geom_bound (Finset.Ico 1 m) (m : ℝ)⁻¹ ‖s‖ (norm_nonneg s)
    fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj
      have := sin_div_pos_of_mem_Ioo hj'.1 hj'.2; exact ⟨by positivity, hs j hj⟩
  exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    simpa only [← untwistedCosecSum_def, add_zero, mul_comm Real.pi _] using
      norm_cosecSum_finset_le (Finset.Ico 1 m) m r 0 (le_refl ‖s‖) n

/-- Existence of a positive radius `ρ > 0` strictly below all `sin^2(jπ/m)` for `1 ≤ j < m`. -/
theorem exists_pos_lt_sin_sq_untwisted (m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ j ∈ Finset.Ico 1 m, ρ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2 := by
  by_cases hm : 1 < m
  · let S : Finset ℝ :=
      (Finset.Ico 1 m).image (fun j : ℕ ↦ Real.sin ((j : ℝ) * Real.pi / m) ^ 2)
    have hS : S.Nonempty := Finset.image_nonempty.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm⟩⟩
    have hpos : ∀ j ∈ Finset.Ico 1 m, 0 < Real.sin ((j : ℝ) * Real.pi / m) ^ 2 := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; have := sin_div_pos_of_mem_Ioo hj.1 hj.2; positivity
    refine ⟨S.min' hS / 2, ?_, fun j hj ↦ ?_⟩
    · obtain ⟨j, hj, _⟩ := Finset.mem_image.mp (S.min'_mem hS); linarith [hpos j hj]
    · have hle : S.min' hS ≤ Real.sin ((j : ℝ) * Real.pi / m) ^ 2 :=
        Finset.min'_le S _ (Finset.mem_image_of_mem _ hj)
      linarith [hpos j hj]
  · refine ⟨1, one_pos, fun j hj ↦ ?_⟩; rw [Finset.mem_Ico] at hj; omega

/-- Uniform convergence of the untwisted cosecant generating series on every closed subdisk
`closedBall 0 ρ` strictly inside the poles. -/
theorem tendstoUniformlyOn_cosecGenRatUntwisted (m : ℕ) (r : ℤ) {ρ : ℝ}
    (hρ : ∀ j ∈ Finset.Ico 1 m, ρ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range N, untwistedCosecSum m r (n + 1) * s ^ n)
      (fun s ↦ 2 * resolventSpectralUntwisted m r (-2 * s)) atTop
      (Metric.closedBall (0 : ℂ) ρ) := by
  by_cases hρ0 : 0 ≤ ρ
  · have hu := summable_finset_geom_bound (Finset.Ico 1 m) (m : ℝ)⁻¹ ρ hρ0 fun j hj ↦ by
      have hj' := Finset.mem_Ico.mp hj
      have := sin_div_pos_of_mem_Ioo hj'.1 hj'.2; exact ⟨by positivity, hρ j hj⟩
    refine (tendstoUniformlyOn_tsum_nat hu fun n s hs ↦ ?_).congr_right fun s hs ↦ ?_
    · rw [Metric.mem_closedBall, dist_zero_right] at hs
      simpa only [← untwistedCosecSum_def, add_zero, mul_comm Real.pi _] using
        norm_cosecSum_finset_le (Finset.Ico 1 m) m r 0 hs n
    · rw [Metric.mem_closedBall, dist_zero_right] at hs
      exact (hasSum_two_mul_resolventSpectralUntwisted m r fun j hj ↦
        hs.trans_lt (hρ j hj)).tsum_eq
  · rw [not_le] at hρ0; rw [Metric.closedBall_eq_empty.mpr hρ0]; exact tendstoUniformlyOn_empty

/-- Global meromorphy of `cosecGenRatUntwisted m r` on `ℂ`. -/
theorem meromorphic_cosecGenRatUntwisted {m : ℕ} (hm : 1 ≤ m) (r : ℤ) :
    Meromorphic (cosecGenRatUntwisted m r) := by
  intro s
  rcases eq_or_ne s 0 with rfl | hs_ne
  · let g : ℂ → ℂ := fun w ↦ 2 * (if w = 0 then resolventSpectralUntwisted m r 0 else
      resolventRatUntwisted m r w)
    have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ -2 * w) 0 := analyticAt_const.mul analyticAt_id
    have hg0 : AnalyticAt ℂ g (-2 * 0) := by
      simpa only [mul_zero] using
        (analyticAt_const (v := (2 : ℂ))).fun_mul (analyticAt_resolventRatUntwisted_ext_zero hm r)
    refine (hg0.comp hcomp).meromorphicAt.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    have hw2 : -2 * w ≠ 0 := mul_ne_zero (by norm_num) hw
    simp only [g, Function.comp_apply, hw2, ↓reduceIte, cosecGenRatUntwisted_def]
  · rw [show cosecGenRatUntwisted m r = fun w ↦ 2 *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (-2 * w + 1) +
            (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (-2 * w + 1)) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (-2 * w + 1) - 1) -
          ((m : ℂ) * (-2 * w))⁻¹) from
      funext fun w ↦ by rw [cosecGenRatUntwisted_def, resolventRatUntwisted_def]]
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ -2 * w + 1) s := by fun_prop
    have hnum : AnalyticAt ℂ (fun w : ℂ ↦
        (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval (-2 * w + 1) +
          (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval (-2 * w + 1)) s :=
      (hlin.aeval_polynomial _).add (hlin.aeval_polynomial _)
    have hden : AnalyticAt ℂ (fun w : ℂ ↦
        (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (-2 * w + 1) - 1) s :=
      (hlin.aeval_polynomial _).sub analyticAt_const
    have hpole : AnalyticAt ℂ (fun w : ℂ ↦ ((m : ℂ) * (-2 * w))⁻¹) s :=
      (analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).inv
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (mul_ne_zero (by norm_num) hs_ne))
    exact (MeromorphicAt.const 2 s).mul
      ((hnum.meromorphicAt.div hden.meromorphicAt).sub hpole.meromorphicAt)

/-- Formal power-series representation at `s = 0` of `resolventSpectralUntwisted m r`. -/
theorem hasFPowerSeriesAt_resolventSpectralUntwisted_zero (m : ℕ) (r : ℤ) :
    HasFPowerSeriesAt (resolventSpectralUntwisted m r)
      (FormalMultilinearSeries.ofScalars ℂ (cosecRecCoeff m r)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  have hball : ∀ᶠ z : ℂ in 𝓝 0, ∀ j ∈ Finset.Ico 1 m, ‖z‖ < circleLaplacianEigenval m 0 j := by
    rw [Finset.eventually_all]
    exact fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : ℂ) (circleLaplacianEigenval_zero_pos hj.1 hj.2))
        fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz
  filter_upwards [hball] with z hz
  rw [zero_add]
  exact (hasSum_resolventSpectralUntwisted m r hz).congr_fun fun n ↦ by
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]

/-- `n`-th derivative of `resolventSpectralUntwisted m r` at `s = 0`. -/
theorem iteratedDeriv_resolventSpectralUntwisted_zero (m : ℕ) (r : ℤ) (n : ℕ) :
    iteratedDeriv n (resolventSpectralUntwisted m r) 0 =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (2 : ℂ)⁻¹ ^ (n + 1) * untwistedCosecSum m r (n + 1) := by
  rw [iteratedDeriv_zero_of_hasFPowerSeriesAt
    (hasFPowerSeriesAt_resolventSpectralUntwisted_zero m r) n, cosecRecCoeff_def]; ring

end UntwistedCosecGenFun

/-! ### Section 4: Introduction Generating Series (`eq:generating_series_one`–`three`) -/

section IntroGeneratingSeries

/-- **Generating series for unshifted cosecant sums**:
for `1 ≤ m` and `0 < |y| < 1` with `y^2 < sin^2(jπ/m)` for `1 ≤ j < m`,
`∑_{n=0}^∞ C_m(0, 2(n+1)) y^{2(n+1)} = 1 - m y / sqrt(1 - y^2) * cot(m arcsin y)`. -/
theorem generating_series_one {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy_ne : y ≠ 0) (hy1 : |y| < 1)
    (hy : ∀ j ∈ Finset.Ico 1 m, y ^ 2 < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    HasSum (fun n : ℕ ↦ cosecSumBasic m 0 (2 * (n + 1)) * y ^ (2 * (n + 1)))
      (1 - (m : ℝ) * y / Real.sqrt (1 - y ^ 2) * Real.cot ((m : ℝ) * Real.arcsin y)) := by
  have hs_ne : ((y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hy_ne)
  have hs : ∀ j ∈ Finset.Ico 1 m, ‖((y ^ 2 : ℝ) : ℂ)‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2 :=
    fun j hj ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y)]; exact hy j hj
  have hsumC := (hasSum_cosecGenRatUntwisted hm 0 hs_ne hs).mul_left ((m : ℂ) * ((y ^ 2 : ℝ) : ℂ))
  rw [show (fun n : ℕ ↦ (m : ℂ) * ((y ^ 2 : ℝ) : ℂ) * (untwistedCosecSum m 0 (n + 1) *
      ((y ^ 2 : ℝ) : ℂ) ^ n)) = fun n : ℕ ↦ ((cosecSumBasic m 0 (2 * (n + 1)) *
        y ^ (2 * (n + 1)) : ℝ) : ℂ) from funext fun n ↦ by
    rw [Complex.ofReal_mul, ← mul_untwistedCosecSum_zero m (n + 1), Complex.ofReal_pow,
      Complex.ofReal_pow, pow_mul, pow_succ' ((y : ℂ) ^ 2) n]; ring] at hsumC
  obtain ⟨hT, hU, hsin2, hsqrt_ne⟩ := cheb_eval_cos_two_arcsin m hy_ne hy1
  have hsinm_ne : Real.sin ((m : ℝ) * Real.arcsin y) ≠ 0 :=
    sin_mul_arcsin_ne_zero hm hy_ne hy1 hy
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos2m : Real.cos (2 * (m : ℝ) * Real.arcsin y) - 1 =
      -2 * Real.sin ((m : ℝ) * Real.arcsin y) ^ 2 := by
    rw [show 2 * (m : ℝ) * Real.arcsin y = 2 * ((m : ℝ) * Real.arcsin y) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * Real.arcsin y)]
  have hR : (m : ℝ) * y ^ 2 * (2 * ((Real.sin (2 * (m : ℝ) * Real.arcsin y) /
      Real.sin (2 * Real.arcsin y)) / (Real.cos (2 * (m : ℝ) * Real.arcsin y) - 1) -
      ((m : ℝ) * (-2 * y ^ 2))⁻¹)) =
      1 - (m : ℝ) * y / Real.sqrt (1 - y ^ 2) * Real.cot ((m : ℝ) * Real.arcsin y) := by
    rw [show 2 * (m : ℝ) * Real.arcsin y = 2 * ((m : ℝ) * Real.arcsin y) by ring, Real.sin_two_mul,
      show 2 * ((m : ℝ) * Real.arcsin y) = 2 * (m : ℝ) * Real.arcsin y by ring, hcos2m, hsin2,
      Real.cot_eq_cos_div_sin]
    field_simp [hm_ne, hy_ne, hsinm_ne, hsqrt_ne]; ring
  have hval : (m : ℂ) * ((y ^ 2 : ℝ) : ℂ) * cosecGenRatUntwisted m 0 ((y ^ 2 : ℝ) : ℂ) =
      (((1 - (m : ℝ) * y / Real.sqrt (1 - y ^ 2) *
        Real.cot ((m : ℝ) * Real.arcsin y) : ℝ) : ℂ)) := by
    have hrem0 : remMod m (0 : ℤ) = 0 := by simpa using remMod_of_lt hm
    rw [cosecGenRatUntwisted_def, resolventRatUntwisted_def, hrem0]
    simp only [Nat.cast_zero, sub_zero, zero_sub, Polynomial.Chebyshev.U_neg_one,
      Polynomial.eval_zero, add_zero]
    rw [hT, hU, ← hR]; push_cast; ring
  rw [hval] at hsumC
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsumC

/-- **Generating series for alternating unshifted cosecant sums**: for even `m > 0` and `y ≠ 0`
with `y^2 < sin^2(jπ/m)`
for `1 ≤ j < m`,
`∑_{n=0}^∞ C_m^{alt}(0, 2(n+1)) y^{2(n+1)} = 1 - m y / sqrt(1 - y^2) * csc(m arcsin y)`. -/
theorem generating_series_two {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m) {y : ℝ}
    (hy_ne : y ≠ 0) (hy : ∀ j ∈ Finset.Ico 1 m, y ^ 2 < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    HasSum (fun n : ℕ ↦ cosecSumAlt m 0 (2 * (n + 1)) * y ^ (2 * (n + 1)))
      (1 - (m : ℝ) * y / Real.sqrt (1 - y ^ 2) * (Real.sin ((m : ℝ) * Real.arcsin y))⁻¹) := by
  obtain ⟨k, hk⟩ := hm_even
  have hm_eq : m = 2 * k := by omega
  have hy1 : |y| < 1 := by
    have h1 : y ^ 2 < Real.sin ((1 : ℝ) * Real.pi / m) ^ 2 := by
      simpa using hy 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have hle : Real.sin ((1 : ℝ) * Real.pi / m) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_le_one ((1 : ℝ) * Real.pi / m),
        Real.neg_one_le_sin ((1 : ℝ) * Real.pi / m)]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hs_ne : ((y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hy_ne)
  have hs : ∀ j ∈ Finset.Ico 1 m, ‖((y ^ 2 : ℝ) : ℂ)‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2 :=
    fun j hj ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y)]; exact hy j hj
  have hsumC := (hasSum_cosecGenRatUntwisted hm_pos (m / 2 : ℤ) hs_ne hs).mul_left
    ((m : ℂ) * ((y ^ 2 : ℝ) : ℂ))
  rw [show (fun n : ℕ ↦ (m : ℂ) * ((y ^ 2 : ℝ) : ℂ) * (untwistedCosecSum m (m / 2 : ℤ) (n + 1) *
      ((y ^ 2 : ℝ) : ℂ) ^ n)) = fun n : ℕ ↦ ((cosecSumAlt m 0 (2 * (n + 1)) *
        y ^ (2 * (n + 1)) : ℝ) : ℂ) from funext fun n ↦ by
    rw [Complex.ofReal_mul, ← mul_untwistedCosecSum_half ⟨k, hk⟩ (n + 1), Complex.ofReal_pow,
      Complex.ofReal_pow, pow_mul, pow_succ' ((y : ℂ) ^ 2) n]; ring] at hsumC
  obtain ⟨hT, _, _, _⟩ := cheb_eval_cos_two_arcsin m hy_ne hy1
  obtain ⟨_, hUk, hsin2, hsqrt_ne⟩ := cheb_eval_cos_two_arcsin k hy_ne hy1
  have hsinm_ne : Real.sin ((m : ℝ) * Real.arcsin y) ≠ 0 :=
    sin_mul_arcsin_ne_zero hm_pos hy_ne hy1 hy
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hrem : remMod m (m / 2 : ℤ) = k := by
    rw [show (m / 2 : ℤ) = (k : ℤ) by omega, remMod_of_lt (by omega)]
  have hcos2m : Real.cos (2 * (m : ℝ) * Real.arcsin y) - 1 =
      -2 * Real.sin ((m : ℝ) * Real.arcsin y) ^ 2 := by
    rw [show 2 * (m : ℝ) * Real.arcsin y = 2 * ((m : ℝ) * Real.arcsin y) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq ((m : ℝ) * Real.arcsin y)]
  rw [show (2 : ℝ) * (k : ℝ) = (m : ℝ) by exact_mod_cast hm_eq.symm] at hUk
  have hR : (m : ℝ) * y ^ 2 * (2 * ((Real.sin ((m : ℝ) * Real.arcsin y) /
      Real.sin (2 * Real.arcsin y) + Real.sin ((m : ℝ) * Real.arcsin y) /
      Real.sin (2 * Real.arcsin y)) / (Real.cos (2 * (m : ℝ) * Real.arcsin y) - 1) -
      ((m : ℝ) * (-2 * y ^ 2))⁻¹)) =
      1 - (m : ℝ) * y / Real.sqrt (1 - y ^ 2) * (Real.sin ((m : ℝ) * Real.arcsin y))⁻¹ := by
    rw [hcos2m, hsin2]; field_simp [hm_ne, hy_ne, hsinm_ne, hsqrt_ne]; ring
  have hval : (m : ℂ) * ((y ^ 2 : ℝ) : ℂ) *
      cosecGenRatUntwisted m (m / 2 : ℤ) ((y ^ 2 : ℝ) : ℂ) =
      (((1 - (m : ℝ) * y / Real.sqrt (1 - y ^ 2) *
        (Real.sin ((m : ℝ) * Real.arcsin y))⁻¹ : ℝ) : ℂ)) := by
    rw [cosecGenRatUntwisted_def, resolventRatUntwisted_def, hrem,
      show (m : ℤ) - (k : ℤ) - 1 = (k : ℤ) - 1 by omega, hT, hUk, ← hR]
    push_cast; ring
  rw [hval] at hsumC
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsumC

/-- **Twisted introduction generating series (repaired)**:
replacing the source typo $\cos(2m\beta)$ with $\cos(2\pi\beta)$, for `1 ≤ m`, `β ∉ ℤ`, `|y| < 1`,
and `y^2 < sin^2((j + β)π/m)` for all `j < m`,
`∑ C_m(β, 2(n+1)) y^{2(n+1)} = m y / sqrt(1 - y^2) * sin(2m arcsin y) /`
`(cos(2m arcsin y) - cos(2πβ))`. -/
theorem generating_series_three_repaired {m : ℕ} (hm : 1 ≤ m) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) {y : ℝ} (hy1 : |y| < 1)
    (hy : ∀ j ∈ Finset.range m, y ^ 2 < Real.sin (((j : ℝ) + β) * Real.pi / m) ^ 2) :
    HasSum (fun n : ℕ ↦ cosecSumBasic m β (2 * (n + 1)) * y ^ (2 * (n + 1)))
      ((m : ℝ) * y / Real.sqrt (1 - y ^ 2) *
        (Real.sin (2 * (m : ℝ) * Real.arcsin y) /
          (Real.cos (2 * (m : ℝ) * Real.arcsin y) - Real.cos (2 * Real.pi * β)))) := by
  by_cases hy0 : y = 0
  · subst hy0; simp only [mul_zero, Real.arcsin_zero, Real.sin_zero, zero_div]
    exact (hasSum_zero (α := ℝ)).congr_fun fun n ↦ by
      simp [zero_pow (show 2 * (n + 1) ≠ 0 by omega)]
  have hs : ∀ j ∈ Finset.range m,
      ‖((y ^ 2 : ℝ) : ℂ)‖ < Real.sin (Real.pi * ((j : ℝ) + β) / m) ^ 2 := fun j hj ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y), mul_comm Real.pi _]; exact hy j hj
  have hsumC := (hasSum_cosecGenRat hm 0 hβ hs).mul_left ((m : ℂ) * ((y ^ 2 : ℝ) : ℂ))
  rw [show (fun n : ℕ ↦ (m : ℂ) * ((y ^ 2 : ℝ) : ℂ) * (twistedCosecSum m 0 β (n + 1) *
      ((y ^ 2 : ℝ) : ℂ) ^ n)) = fun n : ℕ ↦ ((cosecSumBasic m β (2 * (n + 1)) *
        y ^ (2 * (n + 1)) : ℝ) : ℂ) from funext fun n ↦ by
    rw [Complex.ofReal_mul, ← mul_twistedCosecSum_zero β hβ (n + 1), Complex.ofReal_pow,
      Complex.ofReal_pow, pow_mul, pow_succ' ((y : ℂ) ^ 2) n]; ring] at hsumC
  obtain ⟨hT, hU, hsin2, hsqrt_ne⟩ := cheb_eval_cos_two_arcsin m hy0 hy1
  have hcos_eq : Complex.cos (2 * Real.pi * (β : ℂ)) = (Real.cos (2 * Real.pi * β) : ℂ) := by
    rw [Complex.ofReal_cos]; push_cast; ring
  have hden_ne : Real.cos (2 * (m : ℝ) * Real.arcsin y) - Real.cos (2 * Real.pi * β) ≠ 0 := by
    have hdenC : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (-2 * ((y ^ 2 : ℝ) : ℂ) + 1) -
        Complex.cos (2 * Real.pi * (β : ℂ)) ≠ 0 := by
      refine mt (resolventRat_den_eq_zero_iff hm β (-2 * ((y ^ 2 : ℝ) : ℂ))).mp ?_
      rintro ⟨j, hj, h0⟩
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
      rw [circleLaplacianEigenval_def, mul_comm Real.pi _] at hre; linarith [hy j hj]
    rw [hT, hcos_eq, ← Complex.ofReal_sub] at hdenC
    exact fun h0 ↦ hdenC (by rw [h0, Complex.ofReal_zero])
  have hR : (m : ℝ) * y ^ 2 * (2 * ((Real.sin (2 * (m : ℝ) * Real.arcsin y) /
      Real.sin (2 * Real.arcsin y)) /
      (Real.cos (2 * (m : ℝ) * Real.arcsin y) - Real.cos (2 * Real.pi * β)))) =
      (m : ℝ) * y / Real.sqrt (1 - y ^ 2) * (Real.sin (2 * (m : ℝ) * Real.arcsin y) /
        (Real.cos (2 * (m : ℝ) * Real.arcsin y) - Real.cos (2 * Real.pi * β))) := by
    rw [hsin2]; field_simp [hsqrt_ne, hy0, hden_ne]
  have hval : (m : ℂ) * ((y ^ 2 : ℝ) : ℂ) * cosecGenRat m 0 β ((y ^ 2 : ℝ) : ℂ) =
      ((((m : ℝ) * y / Real.sqrt (1 - y ^ 2) * (Real.sin (2 * (m : ℝ) * Real.arcsin y) /
        (Real.cos (2 * (m : ℝ) * Real.arcsin y) - Real.cos (2 * Real.pi * β))) : ℝ) : ℂ)) := by
    have hrem0 : remMod m (0 : ℤ) = 0 := by simpa using remMod_of_lt hm
    rw [cosecGenRat_def, resolventRat_def, hrem0]
    simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, sub_zero, zero_sub,
      Polynomial.Chebyshev.U_neg_one, Polynomial.eval_zero, add_zero]
    rw [hT, hU, hcos_eq, ← hR]; push_cast; ring
  rw [hval] at hsumC
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsumC

/-- **Erratum #1 (`line 129`)**: disproves the literal
`\cos(2m\beta)` denominator in the source formula under all standing hypotheses (`1 < m`,
`0 < β`, `β ∉ ℤ`), witnessed at `m = 2`, `β = 1 / 2`, `y = 1 / 2`. -/
theorem not_generating_series_three_literal :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (β : ℝ), 0 < β → (∀ k : ℤ, (k : ℝ) ≠ β) → ∀ (y : ℝ),
      |y| < 1 →
      (∀ j ∈ Finset.range m, y ^ 2 < Real.sin (((j : ℝ) + β) * Real.pi / m) ^ 2) →
      HasSum (fun n : ℕ ↦ cosecSumBasic m β (2 * (n + 1)) * y ^ (2 * (n + 1)))
        ((m : ℝ) * y / Real.sqrt (1 - y ^ 2) *
          (Real.sin (2 * (m : ℝ) * Real.arcsin y) /
            (Real.cos (2 * (m : ℝ) * Real.arcsin y) - Real.cos (2 * (m : ℝ) * β))))) := by
  intro h
  have hy1 : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hy : ∀ j ∈ Finset.range 2,
      (1 / 2 : ℝ) ^ 2 < Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (2 : ℕ)) ^ 2 := fun j hj ↦ by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rcases (by rw [Finset.mem_range] at hj; omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [show (((0 : ℕ) : ℝ) + 1 / 2) * Real.pi / (2 : ℕ) = Real.pi / 4 by push_cast; ring,
        Real.sin_pi_div_four]
      nlinarith
    · rw [show (((1 : ℕ) : ℝ) + 1 / 2) * Real.pi / (2 : ℕ) =
          Real.pi - Real.pi / 4 by push_cast; ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
      nlinarith
  have heq := (generating_series_three_repaired (m := 2) (by omega) half_not_int hy1 hy).unique
    (h 2 (by omega) (1 / 2) (by norm_num) half_not_int (1 / 2) hy1 hy)
  have harc : Real.arcsin (1 / 2) = Real.pi / 6 := Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Nat.cast_ofNat, harc,
    show 2 * (2 : ℝ) * (Real.pi / 6) = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi,
    show 2 * (2 : ℝ) * (1 / 2 : ℝ) = 2 * (1 : ℝ) by ring, Real.cos_two_mul] at heq
  have hsin_ne : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ≠ 0 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2 : ℝ) = 3 / 4 by norm_num]; positivity
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcos_sq_pos : 0 < Real.cos 1 ^ 2 := sq_pos_of_pos hcos_pos
  have hden2 : -(1 / 2 : ℝ) - (2 * Real.cos 1 ^ 2 - 1) ≠ 0 := fun h0 ↦ by
    rw [show (2 : ℝ) * (1 / 2) / Real.sqrt (1 - (1 / 2) ^ 2) *
        (Real.sqrt 3 / 2 / (-(1 / 2) - -1)) =
      1 / Real.sqrt (1 - (1 / 2) ^ 2) * Real.sqrt 3 by ring, h0, div_zero, mul_zero] at heq
    exact (mul_ne_zero (div_ne_zero one_ne_zero hsqrt_ne)
      (Real.sqrt_pos.mpr (by norm_num)).ne') heq
  have heq' :
      Real.sqrt 3 / 2 / (-(1 / 2) - -1) =
        Real.sqrt 3 / 2 / (-(1 / 2) - (2 * Real.cos 1 ^ 2 - 1)) :=
    mul_left_cancel₀ (div_ne_zero (by norm_num) hsqrt_ne) heq
  rw [div_eq_div_iff (by norm_num) hden2] at heq'
  have hmul := mul_left_cancel₀ hsin_ne heq'
  linarith

end IntroGeneratingSeries

end

end Papers.arxiv_2305_00202
