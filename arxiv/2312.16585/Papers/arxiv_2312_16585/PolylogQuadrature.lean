module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import PaperLib.Analysis.SpecialFunctions.BoseEinsteinAsymptotics
public import Papers.arxiv_2312_16585.QuantumBGK

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Quantum Maxwellian Moments, Polylogarithm Reduction, and Rescaled Gauss–Hermite Quadrature

Formalization of Section 4.1 of Li, Lu, and Wang (`arXiv:2312.16585v1`):
1D probabilists' Hermite Rodrigues and even/odd double-factorial formulas, monomial velocity
moments of the quantum Maxwellian across dimension `D` (critical Bose integrability, odd-entry
vanishing, geometric-series and polylogarithm closed forms, classical `θ₀ → 0` limit, and centered
density/energy identities), and rescaled Gauss–Hermite polylogarithm quadrature with `β(y)`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* 1D Hermite formulas: `aeval_hermite_eq_rodrigues`, `choose_cast_eq_factorial_div`,
  `aeval_hermite_two_mul`, `aeval_hermite_two_mul_sub_one`.
* Monomial moments & multi-Gamma: `velocityMonomial`, `velocityMonomial_def`,
  `velocityMonomial_zero`, `velocityMonomial_single`, `maxwellianMonomialMoment`,
  `maxwellianMonomialMoment_def`, `integrable_quantumMaxwellian_mul_velocityMonomial`,
  `integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical`,
  `maxwellianMonomialMoment_zero_of_odd`, `quantumMaxwellian_zero_drift_eq_exp_div`,
  `maxwellianMonomialMoment_eq_integral_exp_div`, `hasSum_quantumMaxwellian_geom`,
  `multiHalfGamma`, `multiHalfGamma_def`, `multiHalfGamma_zero`, `multiHalfGamma_single_two`.
* Polylogarithm moment laws & classical limit: `maxwellianMonomialMoment_eq_tsum`,
  `maxwellianMonomialMoment_eq_polylog`, `tendsto_maxwellianMonomialMoment_zero_theta`,
  `maxwellianMonomialMoment_zero_theta`, `macroDensity_quantumMaxwellian_eq_polylog`,
  `integral_norm_sub_sq_quantumMaxwellian_eq_polylog`.
* Polylogarithm Gaussian integrals & quadrature: `integral_abs_pow_div_exp_half_sq_sub`,
  `polylog_three_dim_eq_integral_pow`, `polylog_general_dim_eq_integral_abs_pow`,
  `polylog_two_dim_ne_paper_algo_integral`, `integral_mul_exp_neg_sq_div`,
  `rescaledGaussHermiteQuad`, `rescaledGaussHermiteQuad_def`,
  `rescaledGaussHermiteQuad_exact_of_degree_lt_two_mul`, `rescaledGaussHermiteQuad_const_one`,
  `polylogScaledIntegrand`, `polylogScaledIntegrand_def`, `empiricalPolylogBeta`,
  `empiricalPolylogBeta_def`, `empiricalPolylogBeta_mem_Icc`, `empiricalPolylogBeta_pos`,
  `continuous_empiricalPolylogBeta`, `integral_polylog_gaussian_eq_scaled_weight`,
  `polylogQuadApprox`, `polylogQuadApprox_def`, `polylogQuadApprox_apply`,
  `paperPolylogQuadOrder`, `paperPolylogQuadOrder_def`, `paperPolylogQuadApprox`,
  `paperPolylogQuadApprox_def`, `paperPolylogQuadOrder_ge_two`, `polylogQuadApprox_zero`,
  `christoffelNumber_hermite_pos`, `polylogQuadApprox_neg_of_neg`,
  `polylogQuadApprox_pos_of_mem_Ioc`, `boseEinsteinIntegral_sub_polylogQuadApprox_eq`,
  `polylogQuadApprox_eq_boseEinsteinIntegral_of_poly`, `paperPolylogQuadApprox_zero`,
  `paperPolylogQuadApprox_neg_of_neg`, `paperPolylogQuadApprox_pos_of_mem_Ioc`,
  `polylogQuadApprox_one_three_halves_half_eq_zero`.

## Source correspondence

* `article_model.tex`, Section 4.1:
  `\label{eq:He_1d}`, and `N_int = 70`.

## Formalization Notes

* In `article_model.tex` (`arXiv:2312.16585v1`), equation `\eqref{eq:algo-Li}` writes `x^{2n + 2}`
  alongside `s = (2n + D) / 2` for general `D`. That exponent holds for `D = 3`
  (`polylog_three_dim_eq_integral_pow`); for general `D ≥ 1` the sharp numerator is
  `|x|^{2n + D - 1}` (`polylog_general_dim_eq_integral_abs_pow`), and at `D = 2, n = 0, y = 1 / 2`
  (`s = 1`) the `x^{2n + 2}` integral strictly disagrees with `Li_1(1 / 2) = log 2`
  (`polylog_two_dim_ne_paper_algo_integral`).
-/

public section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2312_16585

/-! ### Section 1: 1D Probabilists' Hermite Rodrigues & Double-Factorial Sums -/

/-- One-dimensional Rodrigues formula for probabilists' Hermite polynomials:
`He_n(x) = (-1)^n exp(x^2 / 2) (d^n / dx^n) exp(-x^2 / 2)`. -/
theorem aeval_hermite_eq_rodrigues (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2 / 2) * deriv^[n] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) x := by
  rw [Polynomial.hermite_eq_deriv_gaussian']; ring

/-- Real factorial quotient formula for the binomial coefficient `n.choose k` (`k ≤ n`). -/
theorem choose_cast_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := by
  have hmul : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  exact (eq_div_iff (by positivity)).mpr (by rwa [← mul_assoc])

private lemma doubleFactorial_two_mul_add_one (m : ℕ) :
    (2 * m + 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
  cases m with
  | zero => simp
  | succ r => change (2 * r + 3)‼ = (2 * r + 3) * (2 * r + 1)‼; rw [Nat.doubleFactorial_add_two]

private lemma factorial_two_mul_eq (m : ℕ) : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * m), ih,
      show 2 * m + 2 - 1 = 2 * m + 1 by omega, doubleFactorial_two_mul_add_one, pow_succ,
      Nat.factorial_succ]; ring

private lemma factorial_two_mul_add_one_eq (m : ℕ) :
    (2 * m + 1)! = 2 ^ m * m ! * (2 * m + 1)‼ := by
  rw [Nat.factorial_succ, factorial_two_mul_eq, doubleFactorial_two_mul_add_one]; ring

private lemma even_hermite_coeff_nat {n k : ℕ} (hk : k ≤ n) :
    (2 * n).choose (2 * k) * (2 * k - 1)‼ * (2 * n - 2 * k - 1)‼ =
      n.choose k * (2 * n - 1)‼ := by
  set j := n - k; have hnj : n = k + j := (Nat.add_sub_cancel' hk).symm
  have h2nj : 2 * n - 2 * k = 2 * j := by omega
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (2 * k)) (Nat.factorial_pos (2 * j)))
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * n by omega)
  rw [h2nj] at hc2 ⊢
  have hc1 : n.choose k * k ! * j ! = n ! := Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (2 * n).choose (2 * k) * (2 * k - 1)‼ * (2 * j - 1)‼ * ((2 * k)! * (2 * j)!) =
      (2 * n)! * (2 * k - 1)‼ * (2 * j - 1)‼ := by
    linear_combination (2 * k - 1)‼ * (2 * j - 1)‼ * hc2
  rw [h1, factorial_two_mul_eq n, factorial_two_mul_eq k, factorial_two_mul_eq j,
    ← hc1, hnj, pow_add]; ring

private lemma odd_hermite_coeff_nat {r k : ℕ} (hk : k ≤ r) :
    (2 * r + 1).choose (2 * k) * (2 * k - 1)‼ * (2 * r - 2 * k + 1)‼ =
      r.choose k * (2 * r + 1)‼ := by
  set j := r - k; have hrj : r = k + j := (Nat.add_sub_cancel' hk).symm
  have h2rj : 2 * r + 1 - 2 * k = 2 * j + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (2 * k)) (Nat.factorial_pos (2 * j + 1)))
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * r + 1 by omega)
  rw [h2rj] at hc2; rw [show 2 * r - 2 * k + 1 = 2 * j + 1 by omega]
  have hc1 : r.choose k * k ! * j ! = r ! := Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (2 * r + 1).choose (2 * k) * (2 * k - 1)‼ * (2 * j + 1)‼ * ((2 * k)! * (2 * j + 1)!) =
      (2 * r + 1)! * (2 * k - 1)‼ * (2 * j + 1)‼ := by
    linear_combination (2 * k - 1)‼ * (2 * j + 1)‼ * hc2
  rw [h1, factorial_two_mul_add_one_eq r, factorial_two_mul_eq k, factorial_two_mul_add_one_eq j,
    ← hc1, hrj, pow_add]; ring

/-- Exact closed-form expansion for even-degree probabilists' Hermite polynomials `He_{2n}(x)` in
terms of odd double factorials and binomial coefficients `n.choose k` (`0‼ = 1` at `k = n`). -/
theorem aeval_hermite_two_mul (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (2 * n)) =
      ∑ k ∈ Finset.range (n + 1), (((2 * n - 1)‼ : ℝ) / ((2 * n - 2 * k - 1)‼ : ℝ)) *
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * x ^ (2 * n - 2 * k) := by
  rw [Polynomial.hermite_eq_sum (2 * n), Nat.mul_div_right n two_pos, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hid : ((2 * n).choose (2 * k) : ℝ) * ((2 * k - 1)‼ : ℝ) * ((2 * n - 2 * k - 1)‼ : ℝ) =
      (n.choose k : ℝ) * ((2 * n - 1)‼ : ℝ) := by
    exact_mod_cast even_hermite_coeff_nat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')]
  linear_combination (-1 : ℝ) ^ k * x ^ (2 * n - 2 * k) * hid

/-- Exact closed-form expansion for odd-degree probabilists' Hermite polynomials `He_{2n - 1}(x)`
(`1 ≤ n`) in terms of odd double factorials and binomial coefficients `(n - 1).choose k`. -/
theorem aeval_hermite_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (2 * n - 1)) =
      ∑ k ∈ Finset.range n, (((2 * n - 1)‼ : ℝ) / ((2 * n - 2 * k - 1)‼ : ℝ)) *
        (-1 : ℝ) ^ k * ((n - 1).choose k : ℝ) * x ^ (2 * n - 2 * k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Polynomial.hermite_eq_sum (2 * (r + 1) - 1),
    show (2 * (r + 1) - 1) / 2 + 1 = r + 1 by omega, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hid : ((2 * r + 1).choose (2 * k) : ℝ) * ((2 * k - 1)‼ : ℝ) * ((2 * r - 2 * k + 1)‼ : ℝ) =
      (r.choose k : ℝ) * ((2 * r + 1)‼ : ℝ) := by exact_mod_cast odd_hermite_coeff_nat hkle
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
    show 2 * (r + 1) - 2 * k - 1 = 2 * r - 2 * k + 1 by omega,
    show 2 * r + 1 - 2 * k = 2 * r - 2 * k + 1 by omega, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne')]
  linear_combination (-1 : ℝ) ^ k * x ^ (2 * r - 2 * k + 1) * hid

/-! ### Section 2: Quantum Maxwellian Monomial Velocity Moments & Polylogarithm Evaluation -/

/-- Multivariate velocity monomial `v^α = ∏_{d=1}^D v_d^{α_d}` on `EuclideanSpace ℝ (Fin D)`. -/
def velocityMonomial {D : ℕ} (α : Fin D → ℕ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∏ d : Fin D, (v d) ^ (α d)
/-- Definitional unfolding of `velocityMonomial`. -/
theorem velocityMonomial_def {D : ℕ} (α : Fin D → ℕ) (v : EuclideanSpace ℝ (Fin D)) :
    velocityMonomial α v = ∏ d : Fin D, (v d) ^ (α d) := by rfl

/-- The zero-exponent velocity monomial is identically `1`. -/
@[simp, grind =]
theorem velocityMonomial_zero {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) :
    velocityMonomial 0 v = 1 := by simp [velocityMonomial_def]

/-- Single-coordinate velocity monomial `v^{m e_k} = v_k^m`. -/
@[simp, grind =]
theorem velocityMonomial_single {D : ℕ} (k : Fin D) (m : ℕ) (v : EuclideanSpace ℝ (Fin D)) :
    velocityMonomial (Pi.single k m) v = (v k) ^ m := by
  rw [velocityMonomial_def, Finset.prod_eq_single k (fun d _ hdk ↦ by simp [Pi.single_eq_of_ne hdk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

private lemma velocityMonomial_smul {D : ℕ} (α : Fin D → ℕ) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    velocityMonomial α (r • v) = r ^ (∑ d : Fin D, α d) * velocityMonomial α v := by
  simp only [velocityMonomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

private lemma abs_velocityMonomial_le_norm_pow {D : ℕ} (α : Fin D → ℕ)
    (v : EuclideanSpace ℝ (Fin D)) :
    |velocityMonomial α v| ≤ ‖v‖ ^ (∑ d : Fin D, α d) := by
  rw [velocityMonomial_def, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  have hprod : ∀ s : Finset (Fin D), (∏ d ∈ s, |(v d) ^ (α d)|) ≤ ∏ d ∈ s, ‖v‖ ^ (α d) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert d s hds ih =>
      rw [Finset.prod_insert hds, Finset.prod_insert hds, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le v d) _)
        ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg (norm_nonneg _) _)
  exact hprod Finset.univ

@[fun_prop]
private lemma continuous_velocityMonomial {D : ℕ} (α : Fin D → ℕ) :
    Continuous (velocityMonomial α) := by
  rw [show velocityMonomial α = fun v ↦ ∏ d : Fin D, (v d) ^ (α d) from
    funext (velocityMonomial_def α)]
  fun_prop

/-- Raw monomial velocity moment `M_α = ∫_{ℝ^D} M_q(v) v^α dv` of the quantum Maxwellian. -/
noncomputable def maxwellianMonomialMoment {D : ℕ} (z : ℝ) (u : EuclideanSpace ℝ (Fin D))
    (T θ₀ : ℝ) (α : Fin D → ℕ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin D), quantumMaxwellian z u T θ₀ v * velocityMonomial α v
/-- Definitional unfolding of `maxwellianMonomialMoment`. -/
theorem maxwellianMonomialMoment_def {D : ℕ} (z : ℝ) (u : EuclideanSpace ℝ (Fin D))
    (T θ₀ : ℝ) (α : Fin D → ℕ) :
    maxwellianMonomialMoment z u T θ₀ α =
      ∫ v : EuclideanSpace ℝ (Fin D),
        quantumMaxwellian z u T θ₀ v * velocityMonomial α v := by rfl

/-- Bochner integrability of `v ↦ M_q(v) v^α` on `ℝ^D` for `0 < z`, `0 < T`, and `0 < z⁻¹ + θ₀`. -/
theorem integrable_quantumMaxwellian_mul_velocityMonomial {D : ℕ} {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D))
    (α : Fin D → ℕ) :
    Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v * velocityMonomial α v) := by
  set m := ∑ d : Fin D, α d; let C : ℝ := (1 + ‖u‖) ^ m
  have hdom : Integrable (fun v ↦ C * (quantumMaxwellian z u T θ₀ v +
      ‖v - u‖ ^ m * quantumMaxwellian z u T θ₀ v)) :=
    ((integrable_quantumMaxwellian hz hT hθz u).add
      (integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u m)).const_mul C
  refine hdom.mono' (((continuous_quantumMaxwellian hz hT hθz u).mul
    (continuous_velocityMonomial α)).aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
  have hMq : 0 ≤ quantumMaxwellian z u T θ₀ v := (quantumMaxwellian_pos hz hT hθz u v).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hMq]
  have hnorm_v : ‖v‖ ^ m ≤ C * (1 + ‖v - u‖ ^ m) := by
    rcases le_or_gt ‖v - u‖ 1 with hle1 | hgt1
    · exact (pow_le_pow_left₀ (norm_nonneg v) (by linarith [norm_le_norm_sub_add v u]) m).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · exact (pow_le_pow_left₀ (norm_nonneg v)
        (by nlinarith [norm_le_norm_sub_add v u, norm_nonneg u] : ‖v‖ ≤ (1 + ‖u‖) * ‖v - u‖)
        m).trans_eq (mul_pow _ _ m) |>.trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact (mul_le_mul_of_nonneg_left (abs_velocityMonomial_le_norm_pow α v) hMq).trans
    ((mul_le_mul_of_nonneg_left hnorm_v hMq).trans_eq (by ring))

/-- Critical Bose integrability of `v ↦ M_q(v) v^α` at `u = 0` (`z * θ₀ = -1`, `0 < z`, `0 < T`)
whenever `2 < (∑ d, α d) + D`. -/
theorem integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical {D : ℕ} {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hcrit : z * θ₀ = -1) {α : Fin D → ℕ}
    (hdeg : 2 < (∑ d, α d) + D) :
    Integrable (fun v ↦ quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin D)) T θ₀ v *
      velocityMonomial α v) := by
  have hD : 0 < D := by by_contra hD0; simp [Nat.eq_zero_of_not_pos hD0] at hdeg
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hD)
  set m := ∑ d : Fin D, α d
  let f_rad : ℝ → ℝ := fun r ↦ 4 * z * T * (r ^ ((m : ℝ) - 2) * Real.exp (-((4 * T)⁻¹ * r ^ 2)))
  have hrad_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ f_rad ‖v‖) volume := by
    rw [integrable_fun_norm_addHaar, finrank_euclideanSpace_fin]
    have hdeg_r : (2 : ℝ) < ((m + D : ℕ) : ℝ) := by exact_mod_cast hdeg
    have hpow_int := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((m + D : ℕ) : ℝ) - 3)
      (p := 2) (b := (4 * T)⁻¹) (by linarith) zero_lt_two (by positivity)).const_mul (4 * z * T)
    refine hpow_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    dsimp [f_rad]
    have hrpow : r ^ (D - 1) * r ^ ((m : ℝ) - 2) = r ^ (((m + D : ℕ) : ℝ) - 3) := by
      rw [← Real.rpow_natCast r (D - 1), ← Real.rpow_add hr]
      congr 1; push_cast [Nat.cast_sub hD]; ring
    rw [Real.rpow_two, neg_mul, ← hrpow]; ring
  have hmeas : Measurable (fun v : EuclideanSpace ℝ (Fin D) ↦
      quantumMaxwellian z 0 T θ₀ v * velocityMonomial α v) :=
    (by rw [funext (quantumMaxwellian_def z 0 T θ₀)]; fun_prop :
      Measurable (quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin D)) T θ₀)).mul
      (continuous_velocityMonomial α).measurable
  refine hrad_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin D)))] with v hv
  have hpos_mq : 0 < quantumMaxwellian z 0 T θ₀ v :=
    quantumMaxwellian_pos_of_bose_critical hz hT hcrit 0 hv
  have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set x := ‖v‖ ^ 2 / (2 * T)
  have hx_pos : 0 < x := div_pos (sq_pos_of_pos hr_pos) (by positivity)
  have hexp_bound : x / 2 * Real.exp (x / 2) ≤ Real.exp x - 1 := by
    have h1 : x / 2 ≤ Real.exp (x / 2) - 1 := by linarith [Real.add_one_le_exp (x / 2)]
    have hsq : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
      rw [← Real.exp_add, add_halves]
    nlinarith [Real.exp_pos (x / 2)]
  have hθ : θ₀ = -z⁻¹ := by
    have hmul := congrArg (z⁻¹ * ·) hcrit
    rwa [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul, mul_neg, mul_one] at hmul
  have hmq_le : quantumMaxwellian z 0 T θ₀ v ≤ 4 * z * T * ‖v‖ ^ (-2 : ℝ) *
      Real.exp (-((4 * T)⁻¹ * ‖v‖ ^ 2)) := by
    rw [quantumMaxwellian_def, sub_zero, hθ,
      show z⁻¹ * Real.exp x + -z⁻¹ = z⁻¹ * (Real.exp x - 1) by ring, mul_inv, inv_inv]
    refine (mul_le_mul_of_nonneg_left
      (inv_anti₀ (mul_pos (half_pos hx_pos) (Real.exp_pos _)) hexp_bound) hz.le).trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast,
      show -((4 * T)⁻¹ * ‖v‖ ^ 2) = -(x / 2) by dsimp [x]; ring, Real.exp_neg]
    dsimp [x]; field_simp [hr_pos.ne', hT.ne', (Real.exp_pos (‖v‖ ^ 2 / (2 * T) / 2)).ne']; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos_mq]
  refine (mul_le_mul hmq_le (abs_velocityMonomial_le_norm_pow α v) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  dsimp [f_rad]
  have hpow : ‖v‖ ^ (-2 : ℝ) * ‖v‖ ^ m = ‖v‖ ^ ((m : ℝ) - 2) := by
    rw [← Real.rpow_natCast ‖v‖ m, ← Real.rpow_add hr_pos]; congr 1; ring
  rw [show 4 * z * T * ‖v‖ ^ (-2 : ℝ) * Real.exp (-((4 * T)⁻¹ * ‖v‖ ^ 2)) * ‖v‖ ^ m =
    4 * z * T * ((‖v‖ ^ (-2 : ℝ) * ‖v‖ ^ m) * Real.exp (-((4 * T)⁻¹ * ‖v‖ ^ 2))) by ring, hpow]

/-- At zero bulk velocity `u = 0`, `maxwellianMonomialMoment z 0 T θ₀ α` vanishes whenever any
component `α d` is odd. -/
theorem maxwellianMonomialMoment_zero_of_odd {D : ℕ} (z T θ₀ : ℝ) {α : Fin D → ℕ}
    (hodd : ∃ d : Fin D, Odd (α d)) : maxwellianMonomialMoment z 0 T θ₀ α = 0 := by
  obtain ⟨d₀, hd₀⟩ := hodd; rw [maxwellianMonomialMoment_def]
  let e : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin D ↦
      if i = d₀ then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let F : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦
    quantumMaxwellian z 0 T θ₀ v * velocityMonomial α v
  have hpres := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F
  have hneg : ∀ v, F (e v) = -F v := fun v ↦ by
    have hmq : quantumMaxwellian z 0 T θ₀ (e v) = quantumMaxwellian z 0 T θ₀ v := by
      rw [quantumMaxwellian_def, quantumMaxwellian_def, sub_zero, sub_zero, e.norm_map]
    have hmon : velocityMonomial α (e v) = -velocityMonomial α v := by
      rw [velocityMonomial_def, velocityMonomial_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d₀)]
      have hd₀_eval : (e v) d₀ = -v d₀ := by simp [e, LinearIsometryEquiv.piLpCongrRight_apply]
      have hrest : ∏ i ∈ Finset.univ.erase d₀, (e v i) ^ (α i) =
          ∏ i ∈ Finset.univ.erase d₀, (v i) ^ (α i) := Finset.prod_congr rfl fun i hi ↦ by
        simp [e, LinearIsometryEquiv.piLpCongrRight_apply, Finset.ne_of_mem_erase hi]
      rw [hd₀_eval, hd₀.neg_pow, hrest, neg_mul]
    dsimp [F]; rw [hmq, hmon, mul_neg]
  have heq : (∫ v, F v) = -(∫ v, F v) := by
    calc (∫ v, F v) = ∫ v, F (e v) := hpres.symm
      _ = ∫ v, -F v := by simp_rw [hneg]
      _ = -(∫ v, F v) := integral_neg F
  linarith

/-- Exponential-fraction form of `quantumMaxwellian` at zero bulk velocity for `z ≠ 0`:
`M_q(v) = z exp(-‖v‖^2 / (2 T)) / (1 + z θ₀ exp(-‖v‖^2 / (2 T)))`. -/
theorem quantumMaxwellian_zero_drift_eq_exp_div {D : ℕ} {z : ℝ} (hz : z ≠ 0) (T θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    quantumMaxwellian z 0 T θ₀ v =
      z * Real.exp (-‖v‖ ^ 2 / (2 * T)) / (1 + z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T))) := by
  rw [quantumMaxwellian_def, sub_zero]
  have hfac : 1 + z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T)) =
      (z * Real.exp (-‖v‖ ^ 2 / (2 * T))) * (z⁻¹ * Real.exp (‖v‖ ^ 2 / (2 * T)) + θ₀) := by
    rw [neg_div, Real.exp_neg]; field_simp [hz, (Real.exp_pos (‖v‖ ^ 2 / (2 * T))).ne']
  have hc_ne : z * Real.exp (-‖v‖ ^ 2 / (2 * T)) ≠ 0 := mul_ne_zero hz (Real.exp_pos _).ne'
  rw [hfac, show z * Real.exp (-‖v‖ ^ 2 / (2 * T)) /
      (z * Real.exp (-‖v‖ ^ 2 / (2 * T)) * (z⁻¹ * Real.exp (‖v‖ ^ 2 / (2 * T)) + θ₀)) =
    1 / (z⁻¹ * Real.exp (‖v‖ ^ 2 / (2 * T)) + θ₀) by
      nth_rw 1 [← mul_one (z * Real.exp (-‖v‖ ^ 2 / (2 * T)))]
      exact mul_div_mul_left 1 _ hc_ne, one_div]

/-- Integral representation of `maxwellianMonomialMoment z 0 T θ₀ α` in exponential-fraction form
for `z ≠ 0`. -/
theorem maxwellianMonomialMoment_eq_integral_exp_div {D : ℕ} {z : ℝ} (hz : z ≠ 0) (T θ₀ : ℝ)
    (α : Fin D → ℕ) :
    maxwellianMonomialMoment z 0 T θ₀ α =
      ∫ v : EuclideanSpace ℝ (Fin D), z * Real.exp (-‖v‖ ^ 2 / (2 * T)) *
        (velocityMonomial α v / (1 + z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T)))) := by
  rw [maxwellianMonomialMoment_def]; refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [quantumMaxwellian_zero_drift_eq_exp_div hz T θ₀ v, div_mul_eq_mul_div, mul_div_assoc]

/-- Pointwise geometric-series expansion of `(1 + z θ₀ exp(-‖v‖^2 / (2 T)))⁻¹` for `0 < T` and
`|z * θ₀| < 1`. -/
theorem hasSum_quantumMaxwellian_geom {D : ℕ} {z T θ₀ : ℝ} (hT : 0 < T) (hy : |z * θ₀| < 1)
    (v : EuclideanSpace ℝ (Fin D)) :
    HasSum (fun n : ℕ ↦ (-z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T))) ^ n)
      ((1 + z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T)))⁻¹) := by
  have hexp_le : Real.exp (-‖v‖ ^ 2 / (2 * T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hr : |-z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T))| < 1 := by
    rw [show -z * θ₀ * Real.exp (-‖v‖ ^ 2 / (2 * T)) =
        -(z * θ₀) * Real.exp (-‖v‖ ^ 2 / (2 * T)) by ring,
      abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hexp_le).trans_lt hy
  simpa [sub_neg_eq_add, neg_mul] using hasSum_geometric_of_abs_lt_one hr

/-- Multivariate half-integer Gamma product `∏_{l=1}^D Γ((α_l + 1) / 2)`. -/
noncomputable def multiHalfGamma {D : ℕ} (α : Fin D → ℕ) : ℝ :=
  ∏ l : Fin D, Real.Gamma (((α l : ℝ) + 1) / 2)
/-- Definitional unfolding of `multiHalfGamma`. -/
theorem multiHalfGamma_def {D : ℕ} (α : Fin D → ℕ) :
    multiHalfGamma α = ∏ l : Fin D, Real.Gamma (((α l : ℝ) + 1) / 2) := by rfl

/-- At `α = 0`, `multiHalfGamma 0 = π^{D / 2}`. -/
@[simp, grind =]
theorem multiHalfGamma_zero (D : ℕ) :
    multiHalfGamma (0 : Fin D → ℕ) = Real.pi ^ ((D : ℝ) / 2) := by
  rw [multiHalfGamma_def]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring

/-- At a single quadratic index `α = 2 e_k`,
`multiHalfGamma (Pi.single k 2) = (1 / 2) * π^{D / 2}`. -/
@[simp, grind =]
theorem multiHalfGamma_single_two {D : ℕ} (k : Fin D) :
    multiHalfGamma (Pi.single k 2) = (1 / 2 : ℝ) * Real.pi ^ ((D : ℝ) / 2) := by
  let e2 : Fin D → ℕ := Pi.single k 2
  rw [show Pi.single k 2 = e2 from rfl, multiHalfGamma_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have hk : Real.Gamma (((e2 k : ℝ) + 1) / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    dsimp [e2]; rw [Pi.single_eq_same, Nat.cast_ofNat,
      show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hrest : (∏ l ∈ Finset.univ.erase k, Real.Gamma (((e2 l : ℝ) + 1) / 2)) =
      ∏ _l ∈ Finset.univ.erase k, Real.Gamma (1 / 2) := Finset.prod_congr rfl fun l hl ↦ by
    dsimp [e2]; rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl)]; norm_num
  have hall : Real.Gamma (1 / 2) * (∏ _l ∈ Finset.univ.erase k, Real.Gamma (1 / 2)) =
      multiHalfGamma (0 : Fin D → ℕ) := by
    rw [multiHalfGamma_def]
    simpa using Finset.mul_prod_erase Finset.univ (fun _ : Fin D ↦ Real.Gamma (1 / 2))
      (Finset.mem_univ k)
  rw [hk, hrest, mul_assoc, hall, multiHalfGamma_zero]

private lemma integral_velocityMonomial_mul_exp_neg_norm_sq {D : ℕ} {α : Fin D → ℕ}
    (hα : ∀ d : Fin D, Even (α d)) :
    (∫ w : EuclideanSpace ℝ (Fin D), velocityMonomial α w * Real.exp (-‖w‖ ^ 2)) =
      multiHalfGamma α := by
  have hpres := (PiLp.volume_preserving_toLp (Fin D)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin D → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin D) ↦ velocityMonomial α w * Real.exp (-‖w‖ ^ 2))
  rw [← hpres]
  have hcongr : (fun x : Fin D → ℝ ↦
        velocityMonomial α (WithLp.toLp 2 x) * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2)) =
      fun x : Fin D → ℝ ↦ ∏ d : Fin D, ((x d) ^ (α d) * Real.exp (-(x d) ^ 2)) := by
    ext x; simp only [velocityMonomial_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
  change (∫ x : Fin D → ℝ,
      velocityMonomial α (WithLp.toLp 2 x) * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2)) = multiHalfGamma α
  rw [hcongr,
    MeasureTheory.integral_fintype_prod_volume_eq_prod (fun d t ↦ t ^ (α d) * Real.exp (-t ^ 2)),
    multiHalfGamma_def]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have h1d : (fun t : ℝ ↦ t ^ (α d) * Real.exp (-t ^ 2)) =
      fun t : ℝ ↦ |t| ^ (α d : ℝ) * Real.exp (-|t| ^ (2 : ℝ)) := by
    ext t; rw [Real.rpow_natCast, (hα d).pow_abs, Real.rpow_two, sq_abs]
  rw [h1d, TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow zero_lt_two
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg _))]; ring

private lemma integral_velocityMonomial_mul_radial {D : ℕ} (hD : 0 < D) (α : Fin D → ℕ)
    (ψ : ℝ → ℝ) :
    (∫ w : EuclideanSpace ℝ (Fin D), velocityMonomial α w * ψ ‖w‖) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          velocityMonomial α u.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ ((∑ d : Fin D, α d) + D - 1) * ψ r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hD)
  set m := ∑ d : Fin D, α d
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ velocityMonomial α w * ψ ‖w‖
  let h : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p ↦ velocityMonomial α p.1.1 * ((p.2.1) ^ m * ψ p.2.1)
  have hcomp : ∀ x : ({(0 : EuclideanSpace ℝ (Fin D))}ᶜ : Set (EuclideanSpace ℝ (Fin D))),
      g x.1 = h (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin D)) x) := fun x ↦ by
    have hsymm := congrArg Subtype.val
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin D))).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at hsymm
    dsimp [g, h]; nth_rw 1 [← hsymm]
    rw [velocityMonomial_smul, homeomorphUnitSphereProd_apply_snd_coe]; ring
  calc
    (∫ w : EuclideanSpace ℝ (Fin D), g w) =
        ∫ x : ({(0 : EuclideanSpace ℝ (Fin D))}ᶜ : Set (EuclideanSpace ℝ (Fin D))),
          g x.1 ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
    _ = ∫ p, h p ∂((volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - 1))) := by
      simp_rw [hcomp]
      exact (volume : Measure (EuclideanSpace ℝ (Fin D))).measurePreserving_homeomorphUnitSphereProd
        |>.integral_comp (Homeomorph.measurableEmbedding _) h
    _ = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          velocityMonomial α u.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere) *
        ∫ r : Ioi (0 : ℝ), (r.1 ^ m * ψ r.1)
          ∂Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - 1) := by
      convert integral_prod_mul (L := ℝ)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere)
        (ν := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) - 1))
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦ velocityMonomial α u.1)
        (fun r : Ioi (0 : ℝ) ↦ r.1 ^ m * ψ r.1)
    _ = (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
          velocityMonomial α u.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (m + D - 1) * ψ r := by
      congr 1; simp only [Measure.volumeIoiPow, finrank_euclideanSpace_fin, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul
            ((measurable_subtype_coe.pow_const (D - 1)).real_toNNReal),
        integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ ↦ Real.toNNReal (a ^ (D - 1)) • (a ^ m * ψ a))]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.le _), ← mul_assoc,
        ← pow_add, show D - 1 + m = m + D - 1 by omega]

private lemma sphere_integral_velocityMonomial {D : ℕ} (hD : 0 < D) {α : Fin D → ℕ}
    (hα : ∀ d : Fin D, Even (α d)) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
        velocityMonomial α u.1 ∂(volume : Measure (EuclideanSpace ℝ (Fin D))).toSphere) =
      2 * multiHalfGamma α / Real.Gamma ((((∑ d : Fin D, α d : ℕ) + D : ℝ)) / 2) := by
  set m := ∑ d : Fin D, α d; set S : ℝ := ((m + D : ℕ) : ℝ) / 2
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hgauss := integral_velocityMonomial_mul_radial hD α (fun r ↦ Real.exp (-r ^ 2))
  rw [integral_velocityMonomial_mul_exp_neg_norm_sq hα] at hgauss
  have hrad : (∫ r in Set.Ioi (0 : ℝ), r ^ (m + D - 1) * Real.exp (-r ^ 2)) =
      (1 / 2 : ℝ) * Real.Gamma S := by
    have hcongr : EqOn (fun r : ℝ ↦ r ^ (m + D - 1) * Real.exp (-r ^ 2))
        (fun r : ℝ ↦ r ^ (((m + D - 1 : ℕ) : ℝ)) * Real.exp (-r ^ (2 : ℝ))) (Ioi 0) :=
      fun r _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_rpow_mul_exp_neg_rpow zero_lt_two (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)),
      show (((m + D - 1 : ℕ) : ℝ) + 1) / 2 = S by
        dsimp [S]; rw [Nat.cast_sub (by omega : 1 ≤ m + D)]; push_cast; ring]
  rw [hrad] at hgauss
  rw [show ((m : ℝ) + (D : ℝ)) / 2 = S by dsimp [S]; push_cast; rfl,
    eq_div_iff (Real.Gamma_pos_of_pos hS_pos).ne']; linarith

private lemma scale_velocityMonomial_integral {D : ℕ} {T : ℝ} (hT : 0 < T) (α : Fin D → ℕ)
    (ψ : ℝ → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin D), velocityMonomial α v * ψ (‖v‖ ^ 2 / (2 * T))) =
      (2 * T) ^ ((((∑ d : Fin D, α d : ℕ) + D : ℝ)) / 2) *
        ∫ w : EuclideanSpace ℝ (Fin D), velocityMonomial α w * ψ (‖w‖ ^ 2) := by
  let R : ℝ := Real.sqrt (2 * T)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsmul := Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin D))))
    (fun v : EuclideanSpace ℝ (Fin D) ↦ velocityMonomial α v * ψ (‖v‖ ^ 2 / (2 * T))) R
    (hR := hR_pos.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
  have h_inv : (∫ v : EuclideanSpace ℝ (Fin D), velocityMonomial α v * ψ (‖v‖ ^ 2 / (2 * T))) =
      R ^ D * ∫ w : EuclideanSpace ℝ (Fin D),
        velocityMonomial α (R • w) * ψ (‖R • w‖ ^ 2 / (2 * T)) := by
    rw [hsmul, mul_inv_cancel_left₀ (pow_ne_zero D hR_pos.ne')]
  have hcongr : (fun w : EuclideanSpace ℝ (Fin D) ↦
        velocityMonomial α (R • w) * ψ (‖R • w‖ ^ 2 / (2 * T))) =
      fun w ↦ R ^ (∑ d : Fin D, α d) * (velocityMonomial α w * ψ (‖w‖ ^ 2)) := by
    ext w; rw [velocityMonomial_smul, norm_smul, Real.norm_of_nonneg hR_pos.le, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * T),
      mul_div_cancel_left₀ _ (by positivity : (2 * T) ≠ 0), mul_assoc]
  rw [h_inv, hcongr, integral_const_mul, ← mul_assoc, ← pow_add, Nat.add_comm D]
  congr 1; rw [show R = (2 * T) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (2 * T),
    ← Real.rpow_natCast _ ((∑ d : Fin D, α d) + D),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * T)]; congr 1; push_cast; ring

/-- Exact polylogarithm closed form for even-exponent monomial moments of the quantum Maxwellian
across the full physical domain (`-1 < z * θ₀` with `0 < D`, and critical Bose `z * θ₀ = -1` with
`2 < (∑ d, α d) + D`):
`M_α = -(multiHalfGamma α / θ₀) * (2 T)^((|α| + D)/2) * Li_{(|α| + D)/2}(-z θ₀)`. -/
theorem maxwellianMonomialMoment_eq_polylog {D : ℕ} {z T θ₀ : ℝ} {α : Fin D → ℕ}
    (hα : ∀ d : Fin D, Even (α d)) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hdom : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 2 < (∑ d, α d) + D)) :
    maxwellianMonomialMoment z 0 T θ₀ α =
      -(multiHalfGamma α / θ₀) * (2 * T) ^ ((((∑ d, α d : ℕ) + D : ℝ)) / 2) *
        Real.boseEinsteinIntegral ((((∑ d, α d : ℕ) + D : ℝ)) / 2) (-z * θ₀) := by
  have hD : 0 < D := hdom.elim (fun h ↦ h.2)
    (fun h ↦ by by_contra hD0; simp [Nat.eq_zero_of_not_pos hD0] at h)
  set m := ∑ d : Fin D, α d; set S : ℝ := ((m + D : ℕ) : ℝ) / 2; set y : ℝ := -z * θ₀
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hrewrite : (fun v : EuclideanSpace ℝ (Fin D) ↦
        quantumMaxwellian z 0 T θ₀ v * velocityMonomial α v) =
      fun v ↦ velocityMonomial α v * ((-y / θ₀) / (Real.exp (‖v‖ ^ 2 / (2 * T)) - y)) := by
    ext v; rw [quantumMaxwellian_def, sub_zero, show -y / θ₀ = z by dsimp [y]; field_simp [hθ],
      mul_comm]; congr 1
    rw [show z⁻¹ * Real.exp (‖v‖ ^ 2 / (2 * T)) + θ₀ =
        z⁻¹ * (Real.exp (‖v‖ ^ 2 / (2 * T)) - y) by dsimp [y]; field_simp [hz.ne']; ring,
      mul_inv, inv_inv, ← div_eq_mul_inv]
  rw [maxwellianMonomialMoment_def, hrewrite,
    scale_velocityMonomial_integral hT α (fun u ↦ (-y / θ₀) / (Real.exp u - y)),
    integral_velocityMonomial_mul_radial hD α (fun r ↦ (-y / θ₀) / (Real.exp (r ^ 2) - y)),
    sphere_integral_velocityMonomial hD hα]
  have hrpow_sub : (∫ r in Set.Ioi (0 : ℝ),
        r ^ (m + D - 1) * ((-y / θ₀) / (Real.exp (r ^ 2) - y))) =
      (-y / (2 * θ₀)) * ∫ x in Set.Ioi (0 : ℝ), x ^ (S - 1) / (Real.exp x - y) := by
    let g : ℝ → ℝ := fun x ↦ x ^ (S - 1) / (Real.exp x - y)
    have hcongr : EqOn (fun r : ℝ ↦ r ^ (m + D - 1) * ((-y / θ₀) / (Real.exp (r ^ 2) - y)))
        (fun r : ℝ ↦ (-y / (2 * θ₀)) * ((2 * r ^ ((2 : ℝ) - 1)) • g (r ^ (2 : ℝ)))) (Ioi 0) :=
      fun r (hr : 0 < r) ↦ by
        dsimp [g]
        have hr_exp : r ^ ((2 : ℝ) - 1) * (r ^ (2 : ℝ)) ^ (S - 1) = r ^ (m + D - 1) := by
          rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_natCast r (m + D - 1)]
          congr 1; dsimp [S]; rw [Nat.cast_sub (by omega : 1 ≤ m + D)]; push_cast; ring
        rw [← hr_exp, Real.rpow_two]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_comp_rpow_Ioi_of_pos (g := g) zero_lt_two]
  rw [hrpow_sub, Real.boseEinsteinIntegral_eq_mul_integral,
    show (((m : ℝ) + (D : ℝ)) / 2) = S by dsimp [S]; push_cast; rfl]
  field_simp [(Real.Gamma_pos_of_pos hS_pos).ne', hθ]

/-- Series evaluation of `maxwellianMonomialMoment z 0 T θ₀ α` for even `α` when `0 < z`, `0 < T`,
`θ₀ ≠ 0`, and `|z * θ₀| < 1`. -/
theorem maxwellianMonomialMoment_eq_tsum {D : ℕ} {z T θ₀ : ℝ} {α : Fin D → ℕ}
    (hα : ∀ d : Fin D, Even (α d)) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hy : |z * θ₀| < 1) :
    maxwellianMonomialMoment z 0 T θ₀ α =
      -(multiHalfGamma α / θ₀) * (2 * T) ^ ((((∑ d, α d : ℕ) + D : ℝ)) / 2) *
        ∑' n : ℕ, (-z * θ₀) ^ (n + 1) / ((n + 1 : ℝ) ^ ((((∑ d, α d : ℕ) + D : ℝ)) / 2)) := by
  have hy' : |-z * θ₀| < 1 := by rwa [neg_mul, abs_neg]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [maxwellianMonomialMoment_def]
    have hvol1 : (∫ _w : EuclideanSpace ℝ (Fin 0), (1 : ℝ)) = 1 := by
      have h0 := integral_velocityMonomial_mul_exp_neg_norm_sq (D := 0) (α := α) hα
      rw [show (fun w : EuclideanSpace ℝ (Fin 0) ↦ velocityMonomial α w * Real.exp (-‖w‖ ^ 2)) =
        fun _ ↦ 1 by ext w; rw [Subsingleton.elim w 0]; simp [velocityMonomial_def]] at h0
      simpa [multiHalfGamma_def] using h0
    have hconst : (fun v : EuclideanSpace ℝ (Fin 0) ↦
          quantumMaxwellian z 0 T θ₀ v * velocityMonomial α v) =
        fun _ ↦ (z⁻¹ + θ₀)⁻¹ * (1 : ℝ) := by
      ext v; rw [Subsingleton.elim v 0]; simp [quantumMaxwellian_def, velocityMonomial_def]
    rw [hconst, integral_const_mul, hvol1, mul_one,
      show multiHalfGamma α = 1 by simp [multiHalfGamma_def]]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, add_zero, zero_div,
      Real.rpow_zero, mul_one, div_one]
    rw [show (fun n : ℕ ↦ (-z * θ₀) ^ (n + 1)) = fun n : ℕ ↦ (-z * θ₀) * (-z * θ₀) ^ n by
      ext n; rw [pow_succ'], ((hasSum_geometric_of_abs_lt_one hy').mul_left (-z * θ₀)).tsum_eq]
    have h1 : 1 - -z * θ₀ ≠ 0 := by linarith [(abs_lt.mp hy).1]
    have h2 : z⁻¹ + θ₀ ≠ 0 := fun h0 ↦ by
      have : 1 + z * θ₀ = z * (z⁻¹ + θ₀) := by rw [mul_add, mul_inv_cancel₀ hz.ne']
      linarith [(abs_lt.mp hy).1, show z * (z⁻¹ + θ₀) = 0 by rw [h0, mul_zero]]
    field_simp [hθ, hz.ne', h1, h2]; ring
  · rw [maxwellianMonomialMoment_eq_polylog hα hz hT hθ (Or.inl ⟨(abs_lt.mp hy).1, hD⟩),
      Real.boseEinsteinIntegral_eq_tsum (by positivity) hy']

/-- Classical-limit convergence of `maxwellianMonomialMoment z 0 T θ₀ α` as `θ₀ → 0` (`θ₀ ≠ 0`)
for `0 < D`, `0 < z`, `0 < T`, and even `α`. -/
theorem tendsto_maxwellianMonomialMoment_zero_theta {D : ℕ} (hD : 0 < D) {z T : ℝ}
    {α : Fin D → ℕ} (hα : ∀ d : Fin D, Even (α d)) (hz : 0 < z) (hT : 0 < T) :
    Filter.Tendsto (fun θ₀ : ℝ ↦ maxwellianMonomialMoment z 0 T θ₀ α) (nhdsWithin 0 {0}ᶜ)
      (nhds (multiHalfGamma α * (2 * T) ^ ((((∑ d, α d : ℕ) + D : ℝ)) / 2) * z)) := by
  set S : ℝ := (((∑ d, α d : ℕ) + D : ℝ)) / 2
  have hlim :=
    (Real.tendsto_boseEinsteinIntegral_neg_mul_div (by dsimp [S]; positivity : 0 < S) z).const_mul
      (-(multiHalfGamma α * (2 * T) ^ S))
  rw [show -(multiHalfGamma α * (2 * T) ^ S) * (-z) =
      multiHalfGamma α * (2 * T) ^ S * z by ring] at hlim
  refine hlim.congr' ?_
  have hnbhd : {θ₀ : ℝ | -1 < z * θ₀} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hnbhd, self_mem_nhdsWithin] with θ₀ hgt hne
  rw [maxwellianMonomialMoment_eq_polylog hα hz hT (mem_compl_singleton_iff.mp hne)
    (Or.inl ⟨hgt, hD⟩)]; ring

/-- Classical Maxwellian monomial velocity moment at `θ₀ = 0` (`z = ρ (2 π T)^{-D / 2}`):
`M_α = multiHalfGamma α * (2 T)^((|α| + D)/2) * z`. -/
theorem maxwellianMonomialMoment_zero_theta {D : ℕ} {ρ T : ℝ} {α : Fin D → ℕ}
    (hρ : 0 < ρ) (hT : 0 < T) (hα : ∀ d : Fin D, Even (α d)) :
    maxwellianMonomialMoment (ρ * (2 * Real.pi * T) ^ (-(D : ℝ) / 2)) 0 T 0 α =
      multiHalfGamma α * (2 * T) ^ ((((∑ d, α d : ℕ) + D : ℝ)) / 2) *
        (ρ * (2 * Real.pi * T) ^ (-(D : ℝ) / 2)) := by
  set z := ρ * (2 * Real.pi * T) ^ (-(D : ℝ) / 2)
  have hz : 0 < z := mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have hrewrite : (fun v : EuclideanSpace ℝ (Fin D) ↦
        quantumMaxwellian z 0 T 0 v * velocityMonomial α v) =
      fun v ↦ z * (velocityMonomial α v * Real.exp (-(‖v‖ ^ 2 / (2 * T)))) := by
    ext v; rw [quantumMaxwellian_zero_drift_eq_exp_div hz.ne' T 0 v, mul_zero, zero_mul, add_zero,
      div_one, neg_div]; ring
  rw [maxwellianMonomialMoment_def, hrewrite, integral_const_mul,
    scale_velocityMonomial_integral hT α (fun u ↦ Real.exp (-u)),
    integral_velocityMonomial_mul_exp_neg_norm_sq hα]; ring

/-- Macroscopic density of `quantumMaxwellian z u T θ₀` in terms of
`Real.boseEinsteinIntegral (D / 2) (-z * θ₀)` across any drift `u ∈ ℝ^D` and the full physical
regime `(-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)`. -/
theorem macroDensity_quantumMaxwellian_eq_polylog {D : ℕ} {z T θ₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin D)) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hdom : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)) :
    macroDensity (quantumMaxwellian z u T θ₀) =
      -(1 / θ₀) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) *
        Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) := by
  have hshift : macroDensity (quantumMaxwellian z u T θ₀) =
      maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin D)) T θ₀ (0 : Fin D → ℕ) := by
    rw [macroDensity_def, maxwellianMonomialMoment_def]
    simp_rw [velocityMonomial_zero, mul_one, quantumMaxwellian_def, sub_zero]
    exact integral_sub_right_eq_self
      (fun w : EuclideanSpace ℝ (Fin D) ↦ (z⁻¹ * Real.exp (‖w‖ ^ 2 / (2 * T)) + θ₀)⁻¹) u
  have hdom0 : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 2 < (∑ d : Fin D, (0 : Fin D → ℕ) d) + D) :=
    hdom.elim Or.inl (fun ⟨hcrit, hD3⟩ ↦ Or.inr ⟨hcrit, by simp; omega⟩)
  rw [hshift, maxwellianMonomialMoment_eq_polylog (α := (0 : Fin D → ℕ))
    (fun _ ↦ Even.zero) hz hT hθ hdom0, multiHalfGamma_zero]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, zero_add]
  have hpow : Real.pi ^ ((D : ℝ) / 2) * (2 * T) ^ ((D : ℝ) / 2) =
      (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ ((D : ℝ) / 2) := by
    rw [Real.mul_rpow zero_le_two hT.le, ← mul_assoc, ← Real.mul_rpow Real.pi_pos.le zero_le_two,
      mul_comm Real.pi 2]
  linear_combination -(1 / θ₀) * Real.boseEinsteinIntegral ((D : ℝ) / 2) (-z * θ₀) * hpow

/-- Centered kinetic-energy integral `(1 / 2) ∫ ‖v - u‖^2 M_q(v) dv` in terms of
`Real.boseEinsteinIntegral ((2 + D) / 2) (-z * θ₀)` across any drift `u ∈ ℝ^D` and the full
physical regime. -/
theorem integral_norm_sub_sq_quantumMaxwellian_eq_polylog {D : ℕ} {z T θ₀ : ℝ}
    (u : EuclideanSpace ℝ (Fin D)) (hz : 0 < z) (hT : 0 < T) (hθ : θ₀ ≠ 0)
    (hdom : (-1 < z * θ₀ ∧ 0 < D) ∨ (z * θ₀ = -1 ∧ 3 ≤ D)) :
    (1 / 2 : ℝ) * (∫ v, ‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v) =
      -((D : ℝ) / (2 * θ₀)) * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ (((2 + D : ℕ) : ℝ) / 2) *
        Real.boseEinsteinIntegral (((2 + D : ℕ) : ℝ) / 2) (-z * θ₀) := by
  have hshift : (∫ v, ‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v) =
      ∫ w : EuclideanSpace ℝ (Fin D), ‖w‖ ^ 2 * quantumMaxwellian z 0 T θ₀ w := by
    simp_rw [quantumMaxwellian_def, sub_zero]
    exact integral_sub_right_eq_self
      (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2 * (z⁻¹ * Real.exp (‖w‖ ^ 2 / (2 * T)) + θ₀)⁻¹) u
  have hsum_fn : (fun w : EuclideanSpace ℝ (Fin D) ↦ ‖w‖ ^ 2 * quantumMaxwellian z 0 T θ₀ w) =
      fun w ↦ ∑ k : Fin D, quantumMaxwellian z 0 T θ₀ w * velocityMonomial (Pi.single k 2) w := by
    ext w; rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, mul_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [velocityMonomial_single, Real.norm_eq_abs, sq_abs]
  have hsum_single : ∀ k : Fin D, (∑ d : Fin D, Pi.single k 2 d) = 2 := fun k ↦ by
    rw [Finset.sum_eq_single k (fun d _ hdk ↦ Pi.single_eq_of_ne hdk 2)
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
  have hint_k : ∀ k : Fin D, Integrable
      (fun w : EuclideanSpace ℝ (Fin D) ↦
        quantumMaxwellian z 0 T θ₀ w * velocityMonomial (Pi.single k 2) w) := fun k ↦ by
    rcases hdom with ⟨hsub, _⟩ | ⟨hcrit, hD3⟩
    · have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
      exact integrable_quantumMaxwellian_mul_velocityMonomial hz hT (by nlinarith) 0 (Pi.single k 2)
    · refine integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical hz hT hcrit ?_
      rw [hsum_single k]; omega
  have hint_sum : (∫ w : EuclideanSpace ℝ (Fin D),
        ∑ k : Fin D, quantumMaxwellian z 0 T θ₀ w * velocityMonomial (Pi.single k 2) w) =
      ∑ k : Fin D, maxwellianMonomialMoment z 0 T θ₀ (Pi.single k 2) := by
    have hall : ∀ s : Finset (Fin D),
        Integrable (fun w : EuclideanSpace ℝ (Fin D) ↦
          ∑ k ∈ s, quantumMaxwellian z 0 T θ₀ w * velocityMonomial (Pi.single k 2) w) ∧
        (∫ w : EuclideanSpace ℝ (Fin D),
          ∑ k ∈ s, quantumMaxwellian z 0 T θ₀ w * velocityMonomial (Pi.single k 2) w) =
          ∑ k ∈ s, maxwellianMonomialMoment z 0 T θ₀ (Pi.single k 2) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hks ih =>
        simp_rw [Finset.sum_insert hks]
        exact ⟨(hint_k k).add ih.1,
          by rw [integral_add (hint_k k) ih.1, ih.2, maxwellianMonomialMoment_def]⟩
    exact (hall Finset.univ).2
  have heval_k : ∀ k : Fin D, maxwellianMonomialMoment z 0 T θ₀ (Pi.single k 2) =
      -((1 / 2 : ℝ) * Real.pi ^ ((D : ℝ) / 2) / θ₀) * (2 * T) ^ (((2 + D : ℕ) : ℝ) / 2) *
        Real.boseEinsteinIntegral (((2 + D : ℕ) : ℝ) / 2) (-z * θ₀) := fun k ↦ by
    let e2 : Fin D → ℕ := Pi.single k 2
    have heven : ∀ d : Fin D, Even (e2 d) := fun d ↦ by
      dsimp [e2]
      by_cases hdk : d = k
      · subst hdk; rw [Pi.single_eq_same]; exact ⟨1, rfl⟩
      · rw [Pi.single_eq_of_ne hdk]; exact ⟨0, rfl⟩
    have hdomk : (-1 < z * θ₀ ∧ 0 < D) ∨
        (z * θ₀ = -1 ∧ 2 < (∑ d : Fin D, Pi.single k 2 d) + D) := by
      rw [hsum_single k]; exact hdom.elim Or.inl (fun h ↦ Or.inr ⟨h.1, by omega⟩)
    rw [maxwellianMonomialMoment_eq_polylog heven hz hT hθ hdomk, multiHalfGamma_single_two,
      hsum_single k]; push_cast; rfl
  rw [hshift, hsum_fn, hint_sum, Finset.sum_congr rfl (fun k _ ↦ heval_k k), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : Real.pi ^ ((D : ℝ) / 2) * (2 * T) ^ (((2 + D : ℕ) : ℝ) / 2) =
      2 * (2 * Real.pi) ^ ((D : ℝ) / 2) * T ^ (((2 + D : ℕ) : ℝ) / 2) := by
    have h2 : (2 : ℝ) ^ (((2 + D : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ ((D : ℝ) / 2) := by
      rw [show (((2 + D : ℕ) : ℝ) / 2) = 1 + (D : ℝ) / 2 by push_cast; ring,
        Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [Real.mul_rpow zero_le_two hT.le, h2, ← mul_assoc (Real.pi ^ ((D : ℝ) / 2)),
      show Real.pi ^ ((D : ℝ) / 2) * (2 * (2 : ℝ) ^ ((D : ℝ) / 2)) =
        2 * (Real.pi ^ ((D : ℝ) / 2) * (2 : ℝ) ^ ((D : ℝ) / 2)) by ring,
      ← Real.mul_rpow Real.pi_pos.le zero_le_two, mul_comm Real.pi 2]
  set L := Real.boseEinsteinIntegral (((2 + D : ℕ) : ℝ) / 2) (-z * θ₀)
  calc
    (1 / 2 : ℝ) * ((D : ℝ) * (-((1 / 2 : ℝ) * Real.pi ^ ((D : ℝ) / 2) / θ₀) *
        (2 * T) ^ (((2 + D : ℕ) : ℝ) / 2) * L))
        = -((D : ℝ) / (4 * θ₀)) *
            (Real.pi ^ ((D : ℝ) / 2) * (2 * T) ^ (((2 + D : ℕ) : ℝ) / 2)) * L := by ring
    _ = -((D : ℝ) / (2 * θ₀)) * (2 * Real.pi) ^ ((D : ℝ) / 2) *
          T ^ (((2 + D : ℕ) : ℝ) / 2) * L := by rw [hpow]; ring

/-! ### Section 3: Polylogarithm Gaussian-Integral Algorithm & Rescaled Gauss–Hermite Quadrature -/

/-- One-dimensional two-sided Gaussian moment relation for `y ∈ (-1, 0) ∪ (0, 1)`:
`∫_{ℝ} |x|^n / (exp(x^2 / 2) - y) dx = 2^((n + 1)/2) Γ((n + 1)/2) Li_{(n + 1)/2}(y) / y`. -/
theorem integral_abs_pow_div_exp_half_sq_sub (n : ℕ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) :
    (∫ x : ℝ, |x| ^ n / (Real.exp (x ^ 2 / 2) - y)) =
      2 ^ (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) *
        (Real.boseEinsteinIntegral (((n : ℝ) + 1) / 2) y / y) := by
  have hy_lt1 : y < 1 := hy.elim (fun h ↦ h.2.trans zero_lt_one) (fun h ↦ h.2)
  have hy_ne : y ≠ 0 := hy.elim (fun h ↦ h.2.ne) (fun h ↦ h.1.ne')
  set s : ℝ := ((n : ℝ) + 1) / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hgauss :=
    Real.boseEinsteinIntegral_eq_gaussian_integral (s := s) (y := y) (Or.inl ⟨hs_pos, hy_lt1⟩)
  have hcongr : (fun x : ℝ ↦ |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y)) =
      fun x : ℝ ↦ |x| ^ n / (Real.exp (x ^ 2 / 2) - y) := by
    ext x; rw [show 2 * s - 1 = (n : ℝ) by dsimp [s]; ring, Real.rpow_natCast]
  rw [hcongr] at hgauss
  have h2 : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  rw [hgauss]
  calc
    (∫ x : ℝ, |x| ^ n / (Real.exp (x ^ 2 / 2) - y))
        = ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ s) *
            (∫ x : ℝ, |x| ^ n / (Real.exp (x ^ 2 / 2) - y)) := by rw [h2, one_mul]
    _ = 2 ^ s * Real.Gamma s *
          ((2 ^ (-s) * y / Real.Gamma s *
            ∫ x : ℝ, |x| ^ n / (Real.exp (x ^ 2 / 2) - y)) / y) := by
          field_simp [hy_ne, (Real.Gamma_pos_of_pos hs_pos).ne']

/-- Exact three-dimensional (`D = 3`, `s = (2 n + 3) / 2`) smooth-integrand Gaussian representation
for all `y ≤ 1`:
`Li_s(y) = 2^{-s} y / Γ(s) * ∫_{ℝ} x^{2 n + 2} / (exp(x^2 / 2) - y) dx`. -/
theorem polylog_three_dim_eq_integral_pow (n : ℕ) {y : ℝ} (hy : y ≤ 1) :
    Real.boseEinsteinIntegral ((2 * (n : ℝ) + 3) / 2) y =
      2 ^ (-((2 * (n : ℝ) + 3) / 2)) * y / Real.Gamma ((2 * (n : ℝ) + 3) / 2) *
        ∫ x : ℝ, x ^ (2 * n + 2) / (Real.exp (x ^ 2 / 2) - y) := by
  set s : ℝ := (2 * (n : ℝ) + 3) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdom : (0 < s ∧ y < 1) ∨ (1 < s ∧ y = 1) :=
    (lt_or_eq_of_le hy).elim (fun hlt ↦ Or.inl ⟨zero_lt_one.trans hs1, hlt⟩)
      (fun heq ↦ Or.inr ⟨hs1, heq⟩)
  rw [Real.boseEinsteinIntegral_eq_gaussian_integral hdom]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have heven : Even (2 * n + 2) := ⟨n + 1, by ring⟩
  rw [show 2 * s - 1 = ((2 * n + 2 : ℕ) : ℝ) by dsimp [s]; push_cast; ring, Real.rpow_natCast,
    heven.pow_abs]

/-- Sharp repaired general-dimension (`1 ≤ D`, `s = (2 n + D) / 2`) Gaussian integral formula for
`Real.boseEinsteinIntegral`:
`Li_s(y) = 2^{-s} y / Γ(s) * ∫_{ℝ} |x|^{2 n + D - 1} / (exp(x^2 / 2) - y) dx`. -/
theorem polylog_general_dim_eq_integral_abs_pow {D : ℕ} (hD : 1 ≤ D) (n : ℕ) {y : ℝ}
    (hy : y < 1 ∨ (2 < 2 * n + D ∧ y = 1)) :
    Real.boseEinsteinIntegral ((2 * (n : ℝ) + (D : ℝ)) / 2) y =
      2 ^ (-((2 * (n : ℝ) + (D : ℝ)) / 2)) * y / Real.Gamma ((2 * (n : ℝ) + (D : ℝ)) / 2) *
        ∫ x : ℝ, |x| ^ (2 * n + D - 1) / (Real.exp (x ^ 2 / 2) - y) := by
  set s : ℝ := (2 * (n : ℝ) + (D : ℝ)) / 2
  have hD_cast : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hs_pos : 0 < s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdom : (0 < s ∧ y < 1) ∨ (1 < s ∧ y = 1) := by
    rcases hy with hlt | ⟨hgt2, rfl⟩
    · exact Or.inl ⟨hs_pos, hlt⟩
    · have hgt2_cast : (2 : ℝ) < 2 * (n : ℝ) + (D : ℝ) := by exact_mod_cast hgt2
      exact Or.inr ⟨by dsimp [s]; linarith, rfl⟩
  rw [Real.boseEinsteinIntegral_eq_gaussian_integral hdom]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [show 2 * s - 1 = ((2 * n + D - 1 : ℕ) : ℝ) by
      dsimp [s]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * n + D)]; push_cast; ring, Real.rpow_natCast]

/-- Counterexample showing that the `x^{2 n + 2}` Gaussian numerator does not extend from `D = 3`
to `D ≠ 3`: at `D = 2`, `n = 0` (`s = 1`), and `y = 1 / 2`, `Li_1(1 / 2) = log 2` strictly
disagrees with `(2^{-1} * (1 / 2) / Γ(1)) ∫_{ℝ} x^2 / (exp(x^2 / 2) - 1 / 2) dx`. -/
theorem polylog_two_dim_ne_paper_algo_integral :
    Real.boseEinsteinIntegral 1 (1 / 2) ≠
      2 ^ (-(1 : ℝ)) * (1 / 2 : ℝ) / Real.Gamma 1 *
        ∫ x : ℝ, x ^ (2 * 0 + 2) / (Real.exp (x ^ 2 / 2) - (1 / 2 : ℝ)) := by
  have hlhs_lt : Real.boseEinsteinIntegral 1 (1 / 2) < 7 / 10 := by
    rw [Real.boseEinsteinIntegral_one_half, Real.log_lt_iff_lt_exp zero_lt_two]
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 7 / 10) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum; linarith
  have h3d := polylog_three_dim_eq_integral_pow 0 (y := (1 / 2 : ℝ)) (by norm_num)
  simp only [Nat.cast_zero, mul_zero, zero_add] at h3d
  set I := ∫ x : ℝ, x ^ 2 / (Real.exp (x ^ 2 / 2) - (1 / 2 : ℝ))
  have hΓ32 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpow32 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (1 / 2 : ℝ) / Real.sqrt 2 := by
    rw [eq_div_iff hs2_pos.ne', Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two]; norm_num
  have hrhs_eq : 2 ^ (-(1 : ℝ)) * (1 / 2 : ℝ) / Real.Gamma 1 * I =
      Real.sqrt (Real.pi / 2) * Real.boseEinsteinIntegral (3 / 2) (1 / 2) := by
    rw [Real.Gamma_one, h3d, hΓ32, hpow32, Real.sqrt_div Real.pi_pos.le]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hs2_pos.ne', hsp]; rw [Real.sq_sqrt zero_le_two]; ring
  have hli32_gt : (7 / 12 : ℝ) < Real.boseEinsteinIntegral (3 / 2) (1 / 2) := by
    have hsum := Real.hasSum_boseEinsteinIntegral (s := (3 / 2 : ℝ)) (y := (1 / 2 : ℝ))
      (by positivity) (by norm_num)
    have hge := hsum.summable.sum_le_tsum (Finset.range 2) (fun k _ ↦ by positivity)
    rw [hsum.tsum_eq] at hge
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Real.one_rpow, div_one] at hge
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
      have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
      have heq : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add zero_lt_two, Real.rpow_one]
      linarith
    have hterm2 : (1 / 12 : ℝ) < (1 / 2 : ℝ) ^ 2 / (2 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num,
        lt_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)]; linarith
    linarith
  have hsqrt_gt : (6 / 5 : ℝ) < Real.sqrt (Real.pi / 2) := by
    rw [Real.lt_sqrt (by positivity)]; linarith [Real.pi_gt_three]
  exact ne_of_lt (hlhs_lt.trans (by rw [hrhs_eq]; nlinarith))

/-- Gaussian weight rescaling identity on `ℝ` for `0 < β`:
`∫_{ℝ} g(x) exp(-x^2 / β) dx = √β ∫_{ℝ} g(√β x) exp(-x^2) dx`. -/
theorem integral_mul_exp_neg_sq_div {β : ℝ} (hβ : 0 < β) (g : ℝ → ℝ) :
    (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / β))) =
      Real.sqrt β * ∫ x : ℝ, g (Real.sqrt β * x) * Real.exp (-(x ^ 2)) := by
  set s := Real.sqrt β
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hβ
  have hcomp := Measure.integral_comp_mul_left (fun u : ℝ ↦ g u * Real.exp (-(u ^ 2 / β))) s
  rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul,
    show (fun x : ℝ ↦ g (s * x) * Real.exp (-((s * x) ^ 2 / β))) =
      fun x : ℝ ↦ g (s * x) * Real.exp (-(x ^ 2)) by
      ext x; rw [mul_pow, Real.sq_sqrt hβ.le, mul_div_cancel_left₀ _ hβ.ne']] at hcomp
  rw [hcomp, mul_inv_cancel_left₀ hs_pos.ne']

/-- Rescaled `N`-point Gauss–Hermite quadrature rule approximating `∫_{ℝ} g(x) exp(-x^2 / β) dx`:
`√β * ∑_{k=0}^{N-1} ω_k g(√β x_k)`, where `x_k` are the roots `Polynomial.hermiteZero N k` of the
degree-`N` physicists' Hermite polynomial and `ω_k` are its Gaussian Christoffel numbers. -/
noncomputable def rescaledGaussHermiteQuad (N : ℕ) (β : ℝ) (g : ℝ → ℝ) : ℝ :=
  Real.sqrt β * ∑ k : Fin N,
    Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
      (Polynomial.hermiteZero N) k * g (Real.sqrt β * Polynomial.hermiteZero N k)
/-- Definitional unfolding of `rescaledGaussHermiteQuad`. -/
theorem rescaledGaussHermiteQuad_def (N : ℕ) (β : ℝ) (g : ℝ → ℝ) :
    rescaledGaussHermiteQuad N β g =
      Real.sqrt β * ∑ k : Fin N,
        Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
          (Polynomial.hermiteZero N) k * g (Real.sqrt β * Polynomial.hermiteZero N k) := by rfl

private lemma physicistsHermiteR_eq_C_mul_nodal (N : ℕ) :
    physicistsHermiteR N =
      Polynomial.C ((2 : ℝ) ^ N) * Lagrange.nodal Finset.univ (hermiteZero N) := by
  have hval : (physicistsHermiteR N).roots.toFinset.val = (physicistsHermiteR N).roots :=
    Multiset.dedup_eq_self.mpr (nodup_roots_physicistsHermiteR N)
  have himg : Finset.univ.image (hermiteZero N) = (physicistsHermiteR N).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots (physicistsHermiteR_ne_zero N), IsRoot.def]
      exact eval_hermiteZero N k
    · rw [card_roots_toFinset_physicistsHermiteR N,
        Finset.card_image_of_injective _ (strictMono_hermiteZero N).injective, Finset.card_fin]
  conv_lhs => rw [(splits_physicistsHermiteR N).eq_prod_roots, leadingCoeff_physicistsHermiteR N,
    ← hval]
  congr 1; rw [← himg, Lagrange.nodal]
  exact Finset.prod_image fun i _ j _ hij ↦ (strictMono_hermiteZero N).injective hij

private lemma hermiteIntegralLinearMap_orth (N : ℕ) :
    ∀ Q : ℝ[X], Q.degree < N → hermiteIntegralLinearMap (physicistsHermiteR N * Q) = 0 := by
  have hspan : ∀ M : ℕ, ∀ Q : ℝ[X], Q.degree < M →
      ∃ c : ℕ → ℝ, Q = ∑ k ∈ Finset.range M, Polynomial.C (c k) * physicistsHermiteR k := by
    intro M; induction M with
    | zero =>
      intro Q hQ; refine ⟨fun _ ↦ 0, ?_⟩; by_contra hne
      rw [Finset.sum_range_zero] at hne; rw [degree_eq_natDegree hne] at hQ
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hQ)
    | succ m ih =>
      intro Q hQ
      let a : ℝ := Q.coeff m / (2 : ℝ) ^ m
      let R : ℝ[X] := Q - Polynomial.C a * physicistsHermiteR m
      have hR_deg : R.degree < m := by
        by_contra hge; push Not at hge
        have hR0 : R ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
        have hm_le : m ≤ R.natDegree := by rw [degree_eq_natDegree hR0] at hge; exact_mod_cast hge
        refine leadingCoeff_ne_zero.mpr hR0 ?_; rw [leadingCoeff]
        rcases eq_or_lt_of_le hm_le with heq | hgt
        · dsimp only [R, a]; rw [← heq, coeff_sub, coeff_C_mul,
            show (physicistsHermiteR m).coeff m = (physicistsHermiteR m).leadingCoeff by
              rw [leadingCoeff, natDegree_physicistsHermiteR],
            leadingCoeff_physicistsHermiteR, div_mul_cancel₀ _ (by positivity), sub_self]
        · dsimp only [R]; rw [coeff_sub, coeff_C_mul,
            coeff_eq_zero_of_degree_lt (hQ.trans_le (by exact_mod_cast hgt)),
            coeff_eq_zero_of_degree_lt (by rw [degree_physicistsHermiteR]; exact_mod_cast hgt),
            mul_zero, sub_zero]
      obtain ⟨c, hc⟩ := ih R hR_deg
      refine ⟨fun k ↦ if k < m then c k else a, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_right (lt_irrefl m),
        show (∑ k ∈ Finset.range m,
            Polynomial.C (if k < m then c k else a) * physicistsHermiteR k) = R by
          rw [hc]
          exact Finset.sum_congr rfl fun k hk ↦ by
            rw [ite_eq_left (Finset.mem_range.mp hk)]]
      exact (sub_add_cancel Q _).symm
  intro Q hQ; obtain ⟨c, rfl⟩ := hspan N Q hQ; rw [mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, hermiteIntegralLinearMap_apply]
  simp_rw [eval_mul]
  rw [integral_physicistsHermiteR_mul_exp_neg_sq, ite_eq_right (Finset.mem_range.mp hk).ne',
    smul_zero]

/-- Degree `< 2 * N` polynomial exactness of `rescaledGaussHermiteQuad`: for every `0 < β` and
every `P : ℝ[X]` of degree `< 2 * N`, `∫_{ℝ} P(x) exp(-x^2 / β) dx` equals
`rescaledGaussHermiteQuad N β (fun x ↦ P.eval x)`. -/
theorem rescaledGaussHermiteQuad_exact_of_degree_lt_two_mul {N : ℕ} {β : ℝ} (hβ : 0 < β)
    {P : ℝ[X]} (hP : P.degree < 2 * N) :
    (∫ x : ℝ, P.eval x * Real.exp (-(x ^ 2 / β))) =
      rescaledGaussHermiteQuad N β (fun x ↦ P.eval x) := by
  rw [integral_mul_exp_neg_sq_div hβ (fun x ↦ P.eval x), rescaledGaussHermiteQuad_def]
  let Q : ℝ[X] := P.comp (Polynomial.C (Real.sqrt β) * Polynomial.X)
  have hQ_eval : ∀ x : ℝ, Q.eval x = P.eval (Real.sqrt β * x) := fun x ↦ by simp [Q]
  have hQ_deg : Q.degree < 2 * N := by
    by_cases hP0 : P = 0
    · subst hP0; simp only [Q, zero_comp, degree_zero]; exact WithBot.bot_lt_coe (2 * N)
    · have hlin_deg : (Polynomial.C (Real.sqrt β) * Polynomial.X).natDegree ≤ 1 := by
        refine natDegree_mul_le.trans ?_; simp
      have hQ_nat : Q.natDegree ≤ P.natDegree :=
        natDegree_comp.trans_le ((Nat.mul_le_mul_left P.natDegree hlin_deg).trans_eq (mul_one _))
      have hP' : (P.natDegree : WithBot ℕ) < 2 * N := by rwa [← degree_eq_natDegree hP0]
      exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hQ_nat)).trans_lt hP'
  have hexact := Polynomial.quadrature_exact_of_degree_lt_two_mul
    (I := hermiteIntegralLinearMap) (η := hermiteZero N) (P := physicistsHermiteR N)
    (c := (2 : ℝ) ^ N) (by positivity) (strictMono_hermiteZero N).injective
    (physicistsHermiteR_eq_C_mul_nodal N) (hermiteIntegralLinearMap_orth N) hQ_deg
  rw [hermiteIntegralLinearMap_apply] at hexact; simp_rw [← hQ_eval]; rw [hexact]

/-- Non-vacuous constant-polynomial specialization (`0 < N`, `0 < β`):
`rescaledGaussHermiteQuad N β 1 = √(β * π)`. -/
theorem rescaledGaussHermiteQuad_const_one {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
    rescaledGaussHermiteQuad N β (fun _ ↦ 1) = Real.sqrt (β * Real.pi) := by
  have hdeg : (1 : ℝ[X]).degree < 2 * N := by
    rw [degree_one]; exact_mod_cast Nat.mul_pos two_pos hN
  have hexact := rescaledGaussHermiteQuad_exact_of_degree_lt_two_mul (N := N) hβ hdeg
  simp only [eval_one] at hexact
  rw [← hexact, integral_mul_exp_neg_sq_div hβ (fun _ ↦ 1), Real.sqrt_mul hβ.le]
  congr 1; simpa using integral_physicistsHermiteR_mul_exp_neg_sq 0 0

/-- Rescaled polylogarithm quadrature integrand
`G(x, y) = (exp(x^2 / β) / (exp(x^2 / 2) - y)) * |x|^{2 s - 1}`. -/
noncomputable def polylogScaledIntegrand (s β y x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / β) / (Real.exp (x ^ 2 / 2) - y) * |x| ^ (2 * s - 1)
/-- Definitional unfolding of `polylogScaledIntegrand`. -/
theorem polylogScaledIntegrand_def (s β y x : ℝ) :
    polylogScaledIntegrand s β y x =
      Real.exp (x ^ 2 / β) / (Real.exp (x ^ 2 / 2) - y) * |x| ^ (2 * s - 1) := by rfl

/-- Empirical Gaussian width schedule `β(y) = 2 - (9 / 5) y` for `0 < y` and `1 + exp(y)` for
`y ≤ 0`. -/
noncomputable def empiricalPolylogBeta (y : ℝ) : ℝ :=
  if 0 < y then 2 - (9 / 5 : ℝ) * y else 1 + Real.exp y
/-- Definitional unfolding of `empiricalPolylogBeta`. -/
theorem empiricalPolylogBeta_def (y : ℝ) :
    empiricalPolylogBeta y = if 0 < y then 2 - (9 / 5 : ℝ) * y else 1 + Real.exp y := by rfl

/-- Uniform two-sided bounds `1 / 5 ≤ empiricalPolylogBeta y ≤ 2` across all `y ≤ 1`. -/
theorem empiricalPolylogBeta_mem_Icc {y : ℝ} (hy : y ≤ 1) :
    1 / 5 ≤ empiricalPolylogBeta y ∧ empiricalPolylogBeta y ≤ 2 := by
  rw [empiricalPolylogBeta_def]; split_ifs with hy0
  · constructor <;> linarith
  · constructor <;> linarith [Real.exp_le_one_iff.mpr (not_lt.mp hy0), Real.exp_pos y]

/-- Strict positivity `0 < empiricalPolylogBeta y` for every `y ≤ 1`. -/
theorem empiricalPolylogBeta_pos {y : ℝ} (hy : y ≤ 1) : 0 < empiricalPolylogBeta y :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 5) (empiricalPolylogBeta_mem_Icc hy).1

/-- Continuity of `empiricalPolylogBeta` across the real line (matching at `0` with value `2`). -/
theorem continuous_empiricalPolylogBeta : Continuous empiricalPolylogBeta := by
  have heq : empiricalPolylogBeta =
      fun y ↦ if y ≤ 0 then 1 + Real.exp y else 2 - (9 / 5 : ℝ) * y := by
    ext y; rw [empiricalPolylogBeta_def]
    by_cases hy : y ≤ 0
    · rw [ite_eq_left hy, ite_eq_right (not_lt.mpr hy)]
    · rw [ite_eq_right hy, ite_eq_left (not_le.mp hy)]
  rw [heq]
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.add Real.continuous_exp).continuousOn
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ?_
  intro y hy; subst hy; norm_num

/-- Exact Gaussian-weight factorization of the two-sided polylogarithm integral via
`empiricalPolylogBeta y` and `polylogScaledIntegrand`. -/
theorem integral_polylog_gaussian_eq_scaled_weight (s y : ℝ) :
    (∫ x : ℝ, |x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y)) =
      ∫ x : ℝ, Real.exp (-(x ^ 2 / empiricalPolylogBeta y)) *
        polylogScaledIntegrand s (empiricalPolylogBeta y) y x := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [polylogScaledIntegrand_def]
  have hcancel : Real.exp (-(x ^ 2 / empiricalPolylogBeta y)) *
      Real.exp (x ^ 2 / empiricalPolylogBeta y) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (|x| ^ (2 * s - 1) / (Real.exp (x ^ 2 / 2) - y)) * hcancel.symm

/-- Rescaled `N`-point Gauss–Hermite polylogarithm quadrature approximation
`\mathrm{Li}_{s,\mathrm{num}}(y)` (`\eqref{eq:algo-Li}` and `\eqref{eq:GH-Li}`) using the
empirical scaling `β(y) = empiricalPolylogBeta y` and integrand `polylogScaledIntegrand`. -/
noncomputable def polylogQuadApprox (N : ℕ) (s y : ℝ) : ℝ :=
  2 ^ (-s) * y / Real.Gamma s *
    rescaledGaussHermiteQuad N (empiricalPolylogBeta y)
      (polylogScaledIntegrand s (empiricalPolylogBeta y) y)

/-- Definitional unfolding of `polylogQuadApprox`. -/
theorem polylogQuadApprox_def (N : ℕ) (s y : ℝ) :
    polylogQuadApprox N s y =
      2 ^ (-s) * y / Real.Gamma s *
        rescaledGaussHermiteQuad N (empiricalPolylogBeta y)
          (polylogScaledIntegrand s (empiricalPolylogBeta y) y) := by rfl

/-- Pointwise evaluation unfolding of `polylogQuadApprox`. -/
@[simp]
theorem polylogQuadApprox_apply (N : ℕ) (s y : ℝ) :
    polylogQuadApprox N s y =
      2 ^ (-s) * y / Real.Gamma s *
        rescaledGaussHermiteQuad N (empiricalPolylogBeta y)
          (polylogScaledIntegrand s (empiricalPolylogBeta y) y) := by rfl

/-- Quadrature node count `N_int = 70` specified in `article_model.tex` for numerical
evaluation of `Real.boseEinsteinIntegral s y`. -/
def paperPolylogQuadOrder : ℕ := 70

/-- Definitional unfolding of `paperPolylogQuadOrder`. -/
theorem paperPolylogQuadOrder_def : paperPolylogQuadOrder = 70 := by rfl

/-- The paper's 70-point rescaled Gauss–Hermite polylogarithm estimator
`\mathrm{Li}_{s,\mathrm{num}}(y)` (`N_int = 70`). -/
noncomputable def paperPolylogQuadApprox (s y : ℝ) : ℝ :=
  polylogQuadApprox paperPolylogQuadOrder s y

/-- Definitional unfolding of `paperPolylogQuadApprox`. -/
theorem paperPolylogQuadApprox_def (s y : ℝ) :
    paperPolylogQuadApprox s y = polylogQuadApprox paperPolylogQuadOrder s y := by rfl

/-- The paper quadrature order `paperPolylogQuadOrder = 70` satisfies
`2 ≤ paperPolylogQuadOrder`. -/
theorem paperPolylogQuadOrder_ge_two : 2 ≤ paperPolylogQuadOrder := by
  rw [paperPolylogQuadOrder_def]; norm_num

/-- At `y = 0`, `polylogQuadApprox N s 0` vanishes identically. -/
theorem polylogQuadApprox_zero (N : ℕ) (s : ℝ) : polylogQuadApprox N s 0 = 0 := by
  simp

/-- Strict positivity of every Hermite–Gaussian Christoffel weight `ω_k` for `N`-point
Gauss–Hermite quadrature. -/
theorem christoffelNumber_hermite_pos (N : ℕ) (k : Fin N) :
    0 < Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
      (Polynomial.hermiteZero N) k := by
  refine Polynomial.christoffelNumber_pos (P := physicistsHermiteR N) (c := (2 : ℝ) ^ N)
    (by positivity) (strictMono_hermiteZero N).injective (physicistsHermiteR_eq_C_mul_nodal N)
    (hermiteIntegralLinearMap_orth N) (fun q hq ↦ ?_) k
  rw [hermiteIntegralLinearMap_apply]
  have hex : ∃ x₀ : ℝ, q.eval x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (Polynomial.funext fun x ↦ by simpa using h x)
  obtain ⟨x₀, hx₀⟩ := hex
  let f : ℝ → ℝ := fun x ↦ q.eval x ^ 2 * Real.exp (-x ^ 2)
  have hf_eq : (fun x : ℝ ↦ (q ^ 2).eval x * Real.exp (-x ^ 2)) = f := by
    ext x; simp [f]
  have hf_cont : Continuous f :=
    (q.continuous.pow 2).mul (Real.continuous_exp.comp (continuous_pow 2).neg)
  have hf_int : Integrable f := by
    rw [← hf_eq]; exact integrable_eval_mul_exp_neg_sq (q ^ 2)
  have hf_nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun x ↦
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsupp_pos : (0 : ENNReal) < volume (Function.support f) :=
    hf_cont.isOpen_support.measure_pos volume
      ⟨x₀, mul_ne_zero (pow_ne_zero 2 hx₀) (Real.exp_pos _).ne'⟩
  rw [hf_eq, integral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
  exact hsupp_pos

private lemma rescaledGaussHermiteQuad_polylogScaledIntegrand_pos {N : ℕ} (hN : 2 ≤ N)
    (s : ℝ) {y : ℝ} (hy : y ≤ 1) :
    0 < rescaledGaussHermiteQuad N (empiricalPolylogBeta y)
      (polylogScaledIntegrand s (empiricalPolylogBeta y) y) := by
  set β : ℝ := empiricalPolylogBeta y
  have hβ : 0 < β := empiricalPolylogBeta_pos hy
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hterm_nn : ∀ k : Fin N, 0 ≤
      Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
        (Polynomial.hermiteZero N) k *
      polylogScaledIntegrand s β y (Real.sqrt β * Polynomial.hermiteZero N k) := by
    intro k
    refine mul_nonneg (christoffelNumber_hermite_pos N k).le ?_
    rw [polylogScaledIntegrand_def]
    have hexp : 1 ≤ Real.exp ((Real.sqrt β * Polynomial.hermiteZero N k) ^ 2 / 2) :=
      Real.one_le_exp (by positivity)
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hk_ne : ∃ k₀ : Fin N, Polynomial.hermiteZero N k₀ ≠ 0 := by
    let k0 : Fin N := ⟨0, by omega⟩
    let k1 : Fin N := ⟨1, by omega⟩
    by_cases h0 : Polynomial.hermiteZero N k0 = 0
    · refine ⟨k1, ?_⟩
      have hlt : Polynomial.hermiteZero N k0 < Polynomial.hermiteZero N k1 :=
        strictMono_hermiteZero N (Fin.mk_lt_mk.mpr zero_lt_one)
      linarith
    · exact ⟨k0, h0⟩
  obtain ⟨k₀, hk₀⟩ := hk_ne
  have hx₀ : Real.sqrt β * Polynomial.hermiteZero N k₀ ≠ 0 := mul_ne_zero hsβ.ne' hk₀
  have hden_pos : 0 < Real.exp ((Real.sqrt β * Polynomial.hermiteZero N k₀) ^ 2 / 2) - y := by
    have hexp_gt : 1 < Real.exp ((Real.sqrt β * Polynomial.hermiteZero N k₀) ^ 2 / 2) :=
      Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_ne_zero hx₀) zero_lt_two)
    linarith
  have hk₀_pos : 0 <
      Polynomial.christoffelNumber Polynomial.hermiteIntegralLinearMap
        (Polynomial.hermiteZero N) k₀ *
      polylogScaledIntegrand s β y (Real.sqrt β * Polynomial.hermiteZero N k₀) := by
    refine mul_pos (christoffelNumber_hermite_pos N k₀) ?_
    rw [polylogScaledIntegrand_def]
    exact mul_pos (div_pos (Real.exp_pos _) hden_pos)
      (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) _)
  rw [rescaledGaussHermiteQuad_def]
  exact mul_pos hsβ (Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨k₀, Finset.mem_univ k₀, hk₀_pos⟩)

/-- Strict negativity of `polylogQuadApprox N s y` for `2 ≤ N`, `0 < s`, and `y < 0`,
matching the negative-axis sign of `Real.boseEinsteinIntegral s y`. -/
theorem polylogQuadApprox_neg_of_neg {N : ℕ} (hN : 2 ≤ N) {s y : ℝ} (hs : 0 < s) (hy : y < 0) :
    polylogQuadApprox N s y < 0 := by
  rw [polylogQuadApprox_def]
  have hpref : 2 ^ (-s) * y / Real.Gamma s < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos zero_lt_two _) hy)
      (Real.Gamma_pos_of_pos hs)
  exact mul_neg_of_neg_of_pos hpref
    (rescaledGaussHermiteQuad_polylogScaledIntegrand_pos hN s (hy.le.trans zero_le_one))

/-- Strict positivity of `polylogQuadApprox N s y` for `2 ≤ N`, `0 < s`, and `y ∈ (0, 1]`,
matching the positive-axis sign of `Real.boseEinsteinIntegral s y`. -/
theorem polylogQuadApprox_pos_of_mem_Ioc {N : ℕ} (hN : 2 ≤ N) {s y : ℝ} (hs : 0 < s)
    (hy : y ∈ Set.Ioc 0 1) : 0 < polylogQuadApprox N s y := by
  rw [polylogQuadApprox_def]
  have hpref : 0 < 2 ^ (-s) * y / Real.Gamma s :=
    div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hy.1) (Real.Gamma_pos_of_pos hs)
  exact mul_pos hpref (rescaledGaussHermiteQuad_polylogScaledIntegrand_pos hN s hy.2)

/-- Exact quadrature error decomposition for `polylogQuadApprox N s y` against
`Real.boseEinsteinIntegral s y` on `(y < 1) ∨ (1 < s ∧ y = 1)` with `0 < s`. -/
theorem boseEinsteinIntegral_sub_polylogQuadApprox_eq (N : ℕ) {s y : ℝ} (hs : 0 < s)
    (hy : y < 1 ∨ (1 < s ∧ y = 1)) :
    Real.boseEinsteinIntegral s y - polylogQuadApprox N s y =
      2 ^ (-s) * y / Real.Gamma s *
        ((∫ x : ℝ, Real.exp (-(x ^ 2 / empiricalPolylogBeta y)) *
            polylogScaledIntegrand s (empiricalPolylogBeta y) y x) -
          rescaledGaussHermiteQuad N (empiricalPolylogBeta y)
            (polylogScaledIntegrand s (empiricalPolylogBeta y) y)) := by
  have hdom : (0 < s ∧ y < 1) ∨ (1 < s ∧ y = 1) :=
    hy.elim (fun h ↦ Or.inl ⟨hs, h⟩) Or.inr
  rw [Real.boseEinsteinIntegral_eq_gaussian_integral hdom,
    integral_polylog_gaussian_eq_scaled_weight, polylogQuadApprox_def, mul_sub]

/-- Exactness of `polylogQuadApprox N s y` whenever the scaled integrand `G(·, y)` agrees
everywhere with a polynomial of degree `< 2 * N`. -/
theorem polylogQuadApprox_eq_boseEinsteinIntegral_of_poly {N : ℕ} {s y : ℝ} (hs : 0 < s)
    (hy : y < 1 ∨ (1 < s ∧ y = 1)) {P : ℝ[X]} (hP : P.degree < 2 * N)
    (hG : ∀ x : ℝ, polylogScaledIntegrand s (empiricalPolylogBeta y) y x = P.eval x) :
    polylogQuadApprox N s y = Real.boseEinsteinIntegral s y := by
  have hy_le : y ≤ 1 := hy.elim le_of_lt (fun h ↦ h.2.le)
  have hβ : 0 < empiricalPolylogBeta y := empiricalPolylogBeta_pos hy_le
  have herr := boseEinsteinIntegral_sub_polylogQuadApprox_eq N hs hy
  have hG_eq : polylogScaledIntegrand s (empiricalPolylogBeta y) y = fun x ↦ P.eval x :=
    funext hG
  have hexact := rescaledGaussHermiteQuad_exact_of_degree_lt_two_mul hβ hP
  have hint_comm :
      (∫ x : ℝ, Real.exp (-(x ^ 2 / empiricalPolylogBeta y)) * P.eval x) =
        ∫ x : ℝ, P.eval x * Real.exp (-(x ^ 2 / empiricalPolylogBeta y)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  rw [hG_eq, hint_comm, hexact, sub_self, mul_zero, sub_eq_zero] at herr
  exact herr.symm

/-- At `y = 0`, the paper's 70-point quadrature estimator `paperPolylogQuadApprox s 0`
vanishes identically. -/
theorem paperPolylogQuadApprox_zero (s : ℝ) : paperPolylogQuadApprox s 0 = 0 := by
  rw [paperPolylogQuadApprox_def, polylogQuadApprox_zero]

/-- Strict negativity of the paper's 70-point estimator `paperPolylogQuadApprox s y` for
`0 < s` and `y < 0`. -/
theorem paperPolylogQuadApprox_neg_of_neg {s y : ℝ} (hs : 0 < s) (hy : y < 0) :
    paperPolylogQuadApprox s y < 0 := by
  rw [paperPolylogQuadApprox_def]
  exact polylogQuadApprox_neg_of_neg paperPolylogQuadOrder_ge_two hs hy

/-- Strict positivity of the paper's 70-point estimator `paperPolylogQuadApprox s y` for
`0 < s` and `y ∈ (0, 1]`. -/
theorem paperPolylogQuadApprox_pos_of_mem_Ioc {s y : ℝ} (hs : 0 < s) (hy : y ∈ Set.Ioc 0 1) :
    0 < paperPolylogQuadApprox s y := by
  rw [paperPolylogQuadApprox_def]
  exact polylogQuadApprox_pos_of_mem_Ioc paperPolylogQuadOrder_ge_two hs hy

/-- Non-exactness witness at `N = 1`, `s = 3 / 2`, `y = 1 / 2`: the single Hermite node
`hermiteZero 1 0 = 0` annihilates `|x|^{2 s - 1} = x^2`, so `polylogQuadApprox 1 (3 / 2) (1 / 2)`
vanishes while `Real.boseEinsteinIntegral (3 / 2) (1 / 2) > 0`, confirming that `\eqref{eq:GH-Li}`
is a quadrature approximation in general. -/
theorem polylogQuadApprox_one_three_halves_half_eq_zero :
    polylogQuadApprox 1 (3 / 2) (1 / 2) = 0 ∧
      polylogQuadApprox 1 (3 / 2) (1 / 2) ≠ Real.boseEinsteinIntegral (3 / 2) (1 / 2) := by
  have h0 : polylogQuadApprox 1 (3 / 2) (1 / 2) = 0 := by
    rw [polylogQuadApprox_def, rescaledGaussHermiteQuad_def, Fin.sum_univ_one,
      Polynomial.christoffelNumber_hermite_one.1, mul_zero, polylogScaledIntegrand_def]
    simp [Real.zero_rpow (by norm_num : (2 : ℝ) * (3 / 2 : ℝ) - 1 ≠ 0)]
  refine ⟨h0, ?_⟩
  rw [h0]
  exact (Real.boseEinsteinIntegral_pos_of_mem_Ioo (by norm_num : (0 : ℝ) < 3 / 2)
    ⟨by norm_num, by norm_num⟩).ne

end Papers.arxiv_2312_16585
