module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. F. Barna, L. Matyas, "Analytic solutions
   for irregular diffusion equations with concentration dependent diffusion coefficients",
   arXiv:2310.01466 (v1), https://arxiv.org/abs/2310.01466v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01466.SelfSimilarReduction
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-Similar Solutions for Power-Law Diffusion (`β = 0`, `n ≠ 0`)

Formalizes Subsection 2.3.1 of Barna and Mátyás (`arXiv:2310.01466v1`), analyzing exact closed-form
and implicit self-similar solutions of `IsSelfSimilarPowerLawODE` and
`IsPowerLawDiffusionSol` for `β = 0` and `n ≠ 0`:

1. **Case `β = 0` first integral (Eq. (15), line 359)**:
   Defines `betaZeroEnergy` and proves `IsSelfSimilarPowerLawODE ρ cp 0 n f η ↔
   deriv (betaZeroEnergy ρ cp n f) η = 0` for `n ≠ 0`, `n ≠ -2`, `f η > 0`, and `deriv f η ≠ 0`.
2. **Case `β = 0` hypergeometric implicit solution (Eq. (16), lines 365–370)**:
   Defines `betaZeroHypergeometricImplicit`, differentiates `₂F₁ (1/2) ((1+n)/(2+n))
   (1 + (1+n)/(2+n)) z` on `|z| < 1` via Mathlib's power-series API and `₂F₁ (1/2) 1 1 z =
   (1 - z)^(-1/2)`, proves that any twice-differentiable positive non-flat root solves the ODE,
   and provides an explicit non-vacuity witness (`exists_betaZeroHypergeometricImplicit_sol`).
3. **Case `β = 0, c₁ = 0` algebraic profile and `n = -1` rational solution
   (Eqs. (17)–(20), lines 376–392)**:
   Defines `betaZeroZeroConstShape` and `betaZeroNegOneSol`, proving their ODE and PDE properties.

## Source correspondence

* `non-linear-diffusion-5h.tex`, Subsection 2.3.1 (lines 339–398).

## Formalization Notes

* `hasDerivAt_betaZeroHypergeometricImplicit` and
  `isSelfSimilarPowerLawODE_of_betaZeroHypergeometricImplicit` make explicit the real-radicand
  condition `0 < n * (2 + n) * c₁`, non-pole condition `∀ k : ℕ, (1 + n) / (2 + n) ≠ -(k : ℝ)`
  (which also rules out `n = -1` in the denominator factor `1 + n`), and power-series convergence
  disk `|2 * ρ * cp * (f η) ^ (2 + n) / c₁| < 1` required by Mathlib's `₂F₁`.
* See `README.md#formalization-notes` for additional notes on Subsections 2.3.2 and 2.4.
-/

public section

open Filter Real
open scoped Topology

namespace Papers.arxiv_2310_01466

/-! ### Case `β = 0` first integral and hypergeometric implicit solution -/

/-- Integrating-factor energy invariant for the `β = 0` self-similar ODE (Eq. (15), line 359):
$E_0(\eta) = n(2+n) (f(\eta)^n f'(\eta))^2 + 2 \rho c_p f(\eta)^{n+2}$. -/
noncomputable def betaZeroEnergy (ρ cp n : ℝ) (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  n * (2 + n) * ((f η) ^ n * deriv f η) ^ 2 + 2 * ρ * cp * (f η) ^ (n + 2)

/-- Definitional equation for `betaZeroEnergy`. -/
theorem betaZeroEnergy_def (ρ cp n : ℝ) (f : ℝ → ℝ) :
    betaZeroEnergy ρ cp n f = fun η ↦
      n * (2 + n) * ((f η) ^ n * deriv f η) ^ 2 + 2 * ρ * cp * (f η) ^ (n + 2) := by
  rfl

/-- Pointwise evaluation of `betaZeroEnergy`. -/
@[simp]
theorem betaZeroEnergy_apply (ρ cp n : ℝ) (f : ℝ → ℝ) (η : ℝ) :
    betaZeroEnergy ρ cp n f η =
      n * (2 + n) * ((f η) ^ n * deriv f η) ^ 2 + 2 * ρ * cp * (f η) ^ (n + 2) := by
  rfl

/-- Derivative of `betaZeroEnergy` along a twice-differentiable positive profile `f`. -/
theorem hasDerivAt_betaZeroEnergy {ρ cp n η : ℝ} {f : ℝ → ℝ} (hf_pos : 0 < f η)
    (hf_nhds : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ f ξ) (hf'_at : DifferentiableAt ℝ (deriv f) η) :
    HasDerivAt (betaZeroEnergy ρ cp n f)
      (2 * (2 + n) * (f η) ^ n * deriv f η *
        (n * (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η) +
          ρ * cp * f η)) η := by
  have hf_at : DifferentiableAt ℝ f η := hf_nhds.self_of_nhds
  have hfn : HasDerivAt (fun ξ ↦ (f ξ) ^ n) (n * (f η) ^ (n - 1) * deriv f η) η := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      HasDerivAt.rpow_const (p := n) hf_at.hasDerivAt (Or.inl hf_pos.ne')
  have hflux : HasDerivAt (fun ξ ↦ (f ξ) ^ n * deriv f ξ)
      (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η) η :=
    (hfn.fun_mul hf'_at.hasDerivAt).congr_deriv (by ring)
  have hflux_sq : HasDerivAt (fun ξ ↦ ((f ξ) ^ n * deriv f ξ) ^ 2)
      (2 * ((f η) ^ n * deriv f η) *
        (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η)) η := by
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hflux.fun_pow 2
  have hfn2 : HasDerivAt (fun ξ ↦ (f ξ) ^ (n + 2))
      ((n + 2) * (f η) ^ (n + 2 - 1) * deriv f η) η := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      HasDerivAt.rpow_const (p := n + 2) hf_at.hasDerivAt (Or.inl hf_pos.ne')
  have hrpow : (f η) ^ (n + 2 - 1) = (f η) ^ n * f η := by
    rw [show n + 2 - 1 = n + 1 by ring, Real.rpow_add hf_pos, Real.rpow_one]
  exact ((hflux_sq.const_mul (n * (2 + n))).fun_add (hfn2.const_mul (2 * ρ * cp))).congr_deriv
    (by rw [hrpow]; ring)

/-- Equivalence between `IsSelfSimilarPowerLawODE ρ cp 0 n f η` and vanishing derivative of
`betaZeroEnergy ρ cp n f` for `n ≠ 0`, `n ≠ -2`, `f η > 0`, and `deriv f η ≠ 0`. -/
theorem isSelfSimilarPowerLawODE_betaZero_iff_deriv_energy_eq_zero {ρ cp n η : ℝ} {f : ℝ → ℝ}
    (hn0 : n ≠ 0) (hn2 : n ≠ -2) (hf_pos : 0 < f η) (hf'_ne : deriv f η ≠ 0)
    (hf_nhds : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ f ξ) (hf'_at : DifferentiableAt ℝ (deriv f) η) :
    IsSelfSimilarPowerLawODE ρ cp 0 n f η ↔ deriv (betaZeroEnergy ρ cp n f) η = 0 := by
  rw [(hasDerivAt_betaZeroEnergy hf_pos hf_nhds hf'_at).deriv, isSelfSimilarPowerLawODE_iff]
  have h2n : (2 + n : ℝ) ≠ 0 := fun h ↦ hn2 (by linarith)
  have hpref : 2 * (2 + n) * (f η) ^ n * deriv f η ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h2n)
      (Real.rpow_pos_of_pos hf_pos n).ne') hf'_ne
  rw [mul_eq_zero, or_iff_right hpref]
  refine ⟨fun h ↦ by rw [← h]; field_simp [hn0]; ring, fun h ↦ ?_⟩
  have hmul : n * (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η -
      ρ * cp * (-((1 - 2 * 0) / n) * f η - 0 * η * deriv f η)) = 0 := by
    rw [show n * (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η -
        ρ * cp * (-((1 - 2 * 0) / n) * f η - 0 * η * deriv f η)) =
      n * (n * (f η) ^ (n - 1) * (deriv f η) ^ 2 + (f η) ^ n * deriv (deriv f) η) +
        ρ * cp * f η by field_simp [hn0]; ring]
    exact h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn0)).symm

/-- Implicit Gauss hypergeometric solution for `β = 0` (Eq. (16), lines 365–370). -/
noncomputable def betaZeroHypergeometricImplicit (ρ cp n c₁ c₂ y η : ℝ) : ℝ :=
  (n * (n + 2) * y ^ (1 + 2 * n) * Real.sqrt (1 - 2 * ρ * cp * y ^ (2 + n) / c₁) *
      ₂F₁ (1 / 2 : ℝ) ((1 + n) / (2 + n)) (1 + (1 + n) / (2 + n))
        (2 * ρ * cp * y ^ (2 + n) / c₁)) /
    ((1 + n) *
      Real.sqrt (-n * (2 + n) * y ^ (2 * n) * (2 * ρ * cp * y ^ (2 + n) - c₁))) - η - c₂

private lemma binomial_half_eq_hypergeometric {z : ℝ} (hz : |z| < 1) :
    ₂F₁ (1 / 2 : ℝ) 1 1 z = (1 - z) ^ (-(1 / 2 : ℝ)) := by
  have hser := binomialSeries_eq_ordinaryHypergeometricSeries
    (𝕂 := ℝ) (𝔸 := ℝ) (a := -(1 / 2 : ℝ)) (b := (1 : ℝ)) (fun k ↦ by norm_cast)
  have hmem : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg z)).mpr hz
  have hsum := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ)).hasSum hmem
  have hcomp : (binomialSeries ℝ (-(1 / 2 : ℝ))).sum (-z) =
      (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) 1 1).sum z := by
    rw [hser, FormalMultilinearSeries.sum, FormalMultilinearSeries.sum, neg_neg]
    congr 1; ext m
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply,
      show (⇑(-ContinuousLinearMap.id ℝ ℝ) ∘ fun _ : Fin m ↦ -z) = fun _ : Fin m ↦ z by ext; simp]
  rw [ordinaryHypergeometric, ← hcomp, FormalMultilinearSeries.sum, hsum.tsum_eq]
  congr 1; ring

private lemma hypergeometric_coeff_contig {b z : ℝ} (hb1 : ∀ k : ℕ, (k : ℝ) ≠ -(b + 1)) (m : ℕ) :
    b * (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) m * z ^ m) +
      (m : ℝ) * (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) m * z ^ m) =
    b * (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 1 m * z ^ m) := by
  have hpoch_ne : (ascPochhammer ℝ m).eval (b + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, -, hk⟩
    exact hb1 k (by linarith)
  have hpoch1_ne : (ascPochhammer ℝ m).eval (1 : ℝ) ≠ 0 := by
    rw [ascPochhammer_eval_one]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsucc : (ascPochhammer ℝ m).eval b * (b + m) = b * (ascPochhammer ℝ m).eval (b + 1) := by
    simpa [mul_comm] using (ascPochhammer_eval_succ (S := ℝ) m b).symm
  dsimp only [ordinaryHypergeometricCoefficient]
  rw [mul_inv_cancel_right₀ hpoch1_ne]
  calc
    b * ((Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ m).eval b * ((ascPochhammer ℝ m).eval (b + 1))⁻¹ * z ^ m) +
      (m : ℝ) * ((Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) *
        (ascPochhammer ℝ m).eval b * ((ascPochhammer ℝ m).eval (b + 1))⁻¹ * z ^ m)
      = (Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) *
          ((ascPochhammer ℝ m).eval b * (b + m)) *
          ((ascPochhammer ℝ m).eval (b + 1))⁻¹ * z ^ m := by ring
    _ = (Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) *
          (b * (ascPochhammer ℝ m).eval (b + 1)) *
          ((ascPochhammer ℝ m).eval (b + 1))⁻¹ * z ^ m := by rw [hsucc]
    _ = (Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * b *
          ((ascPochhammer ℝ m).eval (b + 1) * ((ascPochhammer ℝ m).eval (b + 1))⁻¹) *
          z ^ m := by ring
    _ = b * ((Nat.factorial m : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * z ^ m) := by
          rw [mul_inv_cancel₀ hpoch_ne]; ring

private lemma hypergeometric_deriv_tsum {b z : ℝ} (hb : ∀ k : ℕ, (k : ℝ) ≠ -b) (hz : |z| < 1) :
    HasDerivAt (₂F₁ (1 / 2 : ℝ) b (b + 1))
      (∑' m : ℕ, ((m + 1 : ℝ) *
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) (m + 1)) * z ^ m) z ∧
    Summable (fun m : ℕ ↦ ((m + 1 : ℝ) *
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) (m + 1)) * z ^ m) ∧
    Summable (fun m : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) m * z ^ m) := by
  let c : ℕ → ℝ := ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1)
  have hb1 : ∀ k : ℕ, (k : ℝ) ≠ -(b + 1) := fun k h ↦ by
    have hk1 := hb (k + 1); push_cast at hk1; exact hk1 (by linarith)
  have habc : ∀ k : ℕ, (k : ℝ) ≠ -(1 / 2 : ℝ) ∧ (k : ℝ) ≠ -b ∧ (k : ℝ) ≠ -(b + 1) :=
    fun k ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], hb k, hb1 k⟩
  have hrad : (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) b (b + 1)).radius = 1 :=
    ordinaryHypergeometricSeries_radius_eq_one ℝ _ _ _ habc
  let r : ℝ := (|z| + 1) / 2
  let s : ℝ := (r + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg z]
  have hz_lt_r : |z| < r := by dsimp [r]; linarith
  have hr_lt_s : r < s := by dsimp [s]; linarith [show r < 1 by dsimp [r]; linarith]
  have hs_pos : 0 < s := hr_pos.trans hr_lt_s
  have hs_lt_one : s < 1 := by dsimp [s, r]; linarith
  have hsum_s_norm : Summable (fun m : ℕ ↦ |c m| * s ^ m) := by
    let sNN : NNReal := ⟨s, hs_pos.le⟩
    have hs_lt : (sNN : ENNReal) <
        (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) b (b + 1)).radius := by
      rw [hrad, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_pos.le).mpr hs_lt_one
    have hpow := (ordinaryHypergeometricSeries ℝ (1 / 2 : ℝ) b (b + 1)).summable_norm_mul_pow
      (r := sNN) hs_lt
    simp only [ordinaryHypergeometricSeries, FormalMultilinearSeries.ofScalars_norm,
      Real.norm_eq_abs] at hpow
    exact hpow
  have hsum_z : Summable (fun m : ℕ ↦ c m * z ^ m) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦ |c m| * s ^ m) hsum_s_norm fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
    exact (hz_lt_r.trans hr_lt_s).le
  have hsum_coeff_succ : Summable (fun m : ℕ ↦ |c (m + 1)| * s ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_s_norm
  have hq_norm : ‖r / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hs_pos), div_lt_one hs_pos]
    exact hr_lt_s
  have htend_m1 : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) * (r / s) ^ m) atTop (𝓝 0) := by
    have ht1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).tendsto_atTop_zero
    have ht0 := (summable_geometric_of_lt_one (div_pos hr_pos hs_pos).le
      ((div_lt_one hs_pos).mpr hr_lt_s)).tendsto_atTop_zero
    simpa [pow_one, add_mul, one_mul] using ht1.add ht0
  have hev_le : ∀ᶠ m : ℕ in atTop,
      ‖((m + 1 : ℝ) * c (m + 1)) * r ^ m‖ ≤ |c (m + 1)| * s ^ (m + 1) := by
    filter_upwards [htend_m1.eventually (eventually_lt_nhds hs_pos)] with m hm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1),
      abs_of_pos (pow_pos hr_pos m)]
    have hmul_s : ((m + 1 : ℝ) * (r / s) ^ m) * s ^ m ≤ s * s ^ m :=
      mul_le_mul_of_nonneg_right hm.le (pow_nonneg hs_pos.le m)
    have hrm : (m + 1 : ℝ) * r ^ m ≤ s ^ (m + 1) := by
      have hdiv_cancel : (r / s) ^ m * s ^ m = r ^ m := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero m hs_pos.ne')]
      calc
        (m + 1 : ℝ) * r ^ m = ((m + 1 : ℝ) * (r / s) ^ m) * s ^ m := by rw [← hdiv_cancel]; ring
        _ ≤ s * s ^ m := hmul_s
        _ = s ^ (m + 1) := by rw [pow_succ']
    calc
      (m + 1 : ℝ) * |c (m + 1)| * r ^ m = |c (m + 1)| * ((m + 1 : ℝ) * r ^ m) := by ring
      _ ≤ |c (m + 1)| * s ^ (m + 1) := mul_le_mul_of_nonneg_left hrm (abs_nonneg _)
  let g : ℕ → ℝ → ℝ := fun m x ↦ c m * x ^ m
  let g' : ℕ → ℝ → ℝ := fun m x ↦ (m : ℝ) * c m * x ^ (m - 1)
  have hg : ∀ m y, y ∈ Metric.ball (0 : ℝ) r → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    cases m with
    | zero =>
      simpa [g, g'] using hasDerivAt_const y (c 0)
    | succ m =>
      refine ((hasDerivAt_pow (m + 1) y).const_mul (c (m + 1))).congr_deriv ?_
      dsimp [g']; push_cast; ring
  have hg'_le_r : ∀ m y, y ∈ Metric.ball (0 : ℝ) r → ‖g' m y‖ ≤ ‖g' m r‖ := by
    intro m y hy
    have hyr : |y| ≤ r := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using (Metric.mem_ball.mp hy).le
    dsimp [g']
    simp_rw [abs_mul, abs_pow, abs_of_pos hr_pos]
    gcongr
  let u : ℕ → ℝ := fun m ↦ max ‖g' m r‖ (|c m| * s ^ m)
  have hu : Summable u := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_le
    rw [← summable_nat_add_iff (N + 1)]
    refine (summable_congr fun m ↦ ?_).mp ((summable_nat_add_iff (N + 1)).mpr hsum_s_norm)
    have hm := hN (m + N) (Nat.le_add_left N m)
    dsimp [u, g']
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ← add_assoc]
    simp only [Real.norm_eq_abs, Nat.cast_add, add_assoc] at hm
    exact (max_eq_right hm).symm
  have hg'_bound : ∀ m y, y ∈ Metric.ball (0 : ℝ) r → ‖g' m y‖ ≤ u m :=
    fun m y hy ↦ (hg'_le_r m y hy).trans (le_max_left _ _)
  have hz_mem : z ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz_lt_r
  have hzero_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
  have hg0 : Summable (fun m : ℕ ↦ g m 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    have hm0 : m ≠ 0 := Finset.mem_singleton.not.mp hm
    simp [g, hm0]
  have hderiv_sum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hg hg'_bound hzero_mem hg0 hz_mem
  have hsum_g'z : Summable (fun m : ℕ ↦ g' m z) :=
    Summable.of_norm_bounded hu fun m ↦ hg'_bound m z hz_mem
  have hsum_succ : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) * c (m + 1)) * z ^ m) := by
    have hs1 := (summable_nat_add_iff 1).mpr hsum_g'z
    convert hs1 using 1; ext m; dsimp [g']; push_cast; ring
  have htsum_g' : ∑' m : ℕ, g' m z = ∑' m : ℕ, ((m + 1 : ℝ) * c (m + 1)) * z ^ m := by
    rw [hsum_g'z.tsum_eq_zero_add]
    have hg'0 : g' 0 z = 0 := by simp [g']
    rw [hg'0, zero_add]
    congr 1; ext m; dsimp [g']; push_cast; ring
  have hF_eq : (₂F₁ (1 / 2 : ℝ) b (b + 1) : ℝ → ℝ) = fun x ↦ ∑' m : ℕ, g m x := by
    ext x
    exact ordinaryHypergeometric_sum_eq (1 / 2 : ℝ) b (b + 1) x
  rw [hF_eq]
  exact ⟨hderiv_sum.congr_deriv htsum_g', hsum_succ, hsum_z⟩

private lemma hypergeometric_contiguous_deriv {b z : ℝ} (hb : ∀ k : ℕ, (k : ℝ) ≠ -b)
    (hz : |z| < 1) :
    HasDerivAt (₂F₁ (1 / 2 : ℝ) b (b + 1))
      (∑' m : ℕ, ((m + 1 : ℝ) *
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) (m + 1)) * z ^ m) z ∧
    b * ₂F₁ (1 / 2 : ℝ) b (b + 1) z +
      z * (∑' m : ℕ, ((m + 1 : ℝ) *
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) (m + 1)) * z ^ m) =
      b * (1 - z) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hderiv, hsum1, hsum_base⟩ := hypergeometric_deriv_tsum hb hz
  refine ⟨hderiv, ?_⟩
  have hb1 : ∀ k : ℕ, (k : ℝ) ≠ -(b + 1) := fun k h ↦ by
    have hk1 := hb (k + 1); push_cast at hk1; exact hk1 (by linarith)
  have hsum0 := hsum_base.mul_left b
  have hsum1' : Summable (fun m : ℕ ↦
      (m : ℝ) * (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) m * z ^ m)) := by
    refine (summable_nat_add_iff 1).mp ?_
    convert hsum1.mul_left z using 1; ext m; push_cast; rw [pow_succ]; ring
  have hshift : z * (∑' m : ℕ, ((m + 1 : ℝ) *
      ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) (m + 1)) * z ^ m) =
      ∑' m : ℕ, (m : ℝ) * (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) m * z ^ m) := by
    rw [← tsum_mul_left, hsum1'.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
    congr 1; ext m; rw [pow_succ]; ring
  have hF_tsum : ₂F₁ (1 / 2 : ℝ) b (b + 1) z =
      ∑' m : ℕ, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) m * z ^ m :=
    ordinaryHypergeometric_sum_eq (1 / 2 : ℝ) b (b + 1) z
  have h1_tsum : ₂F₁ (1 / 2 : ℝ) 1 1 z =
      ∑' m : ℕ, ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 1 m * z ^ m :=
    ordinaryHypergeometric_sum_eq (1 / 2 : ℝ) 1 1 z
  rw [hF_tsum, ← tsum_mul_left, hshift, ← hsum0.tsum_add hsum1']
  simp_rw [hypergeometric_coeff_contig hb1]
  rw [tsum_mul_left, ← h1_tsum, binomial_half_eq_hypergeometric hz]

/-- Exact `y`-derivative of `betaZeroHypergeometricImplicit`, matching
the integrand of Eq. (15) (line 359) throughout the non-degenerate regime `0 < n * (2 + n) * c₁` and
`|2 * ρ * cp * y ^ (2 + n) / c₁| < 1` (covering both `-2 < n < 0, n ≠ -1, c₁ < 0` and
`n ∉ [-2, 0], c₁ > 0`). -/
theorem hasDerivAt_betaZeroHypergeometricImplicit {ρ cp n c₁ c₂ y η : ℝ}
    (hy : 0 < y) (hprod_pos : 0 < n * (2 + n) * c₁)
    (hb_poles : ∀ k : ℕ, (1 + n) / (2 + n) ≠ -(k : ℝ))
    (hz_abs : |2 * ρ * cp * y ^ (2 + n) / c₁| < 1) :
    HasDerivAt (fun u ↦ betaZeroHypergeometricImplicit ρ cp n c₁ c₂ u η)
      (n * (2 + n) * y ^ (2 * n) /
        Real.sqrt (-n * (2 + n) * y ^ (2 * n) * (2 * ρ * cp * y ^ (2 + n) - c₁))) y := by
  have hc₁ : c₁ ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rw [h, mul_zero] at hprod_pos; exact hprod_pos)
  have h2n_ne : (2 + n : ℝ) ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rw [h, mul_zero, zero_mul] at hprod_pos; exact hprod_pos)
  have hn1_ne : 1 + n ≠ 0 := fun h ↦ hb_poles 0 (by simp [h])
  let b : ℝ := (1 + n) / (2 + n)
  let z : ℝ → ℝ := fun u ↦ 2 * ρ * cp * u ^ (2 + n) / c₁
  have hb_ne : ∀ k : ℕ, (k : ℝ) ≠ -b := fun k h ↦ hb_poles k (by linarith)
  have hzy_lt : z y < 1 := (abs_lt.mp hz_abs).2
  have h1z_pos : 0 < 1 - z y := sub_pos.mpr hzy_lt
  have hcont_z : ContinuousAt z y :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hy.ne'))).div_const c₁
  have hev_eq : (fun u ↦ betaZeroHypergeometricImplicit ρ cp n c₁ c₂ u η) =ᶠ[𝓝 y]
      fun u ↦ (n * (n + 2) / ((1 + n) * Real.sqrt (n * (2 + n) * c₁))) *
        (u ^ (1 + n) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u)) - η - c₂ := by
    filter_upwards [(eventually_gt_nhds hy).and
      (hcont_z.eventually (eventually_lt_nhds hzy_lt))] with u ⟨hu, hzu⟩
    have h1zu_pos : 0 < 1 - z u := sub_pos.mpr hzu
    have hun_pos : 0 < u ^ n := Real.rpow_pos_of_pos hu n
    have hden_fac : -n * (2 + n) * u ^ (2 * n) * (2 * ρ * cp * u ^ (2 + n) - c₁) =
        (n * (2 + n) * c₁) * (u ^ n) ^ 2 * (1 - z u) := by
      have hu2n : u ^ (2 * n) = (u ^ n) ^ 2 := by
        rw [← Real.rpow_two (u ^ n), ← Real.rpow_mul hu.le]; ring_nf
      dsimp [z]; rw [hu2n]; field_simp [hc₁]; ring
    have hsqrt_den : Real.sqrt (-n * (2 + n) * u ^ (2 * n) * (2 * ρ * cp * u ^ (2 + n) - c₁)) =
        Real.sqrt (n * (2 + n) * c₁) * u ^ n * Real.sqrt (1 - z u) := by
      rw [hden_fac, Real.sqrt_mul (mul_nonneg hprod_pos.le (sq_nonneg _)),
        Real.sqrt_mul hprod_pos.le, Real.sqrt_sq hun_pos.le]
    have hu12n : u ^ (1 + 2 * n) = u ^ (1 + n) * u ^ n := by
      rw [show 1 + 2 * n = (1 + n) + n by ring, Real.rpow_add hu]
    have h1b : 1 + b = b + 1 := add_comm _ _
    let rad := -n * (2 + n) * u ^ (2 * n) * (2 * ρ * cp * u ^ (2 + n) - c₁)
    change (n * (n + 2) * u ^ (1 + 2 * n) * Real.sqrt (1 - z u) *
        ₂F₁ (1 / 2 : ℝ) b (1 + b) (z u)) / ((1 + n) * Real.sqrt rad) - η - c₂ =
      (n * (n + 2) / ((1 + n) * Real.sqrt (n * (2 + n) * c₁))) *
        (u ^ (1 + n) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u)) - η - c₂
    rw [show rad = -n * (2 + n) * u ^ (2 * n) * (2 * ρ * cp * u ^ (2 + n) - c₁) from rfl,
      hsqrt_den, hu12n, h1b]
    have hc : u ^ n * Real.sqrt (1 - z u) ≠ 0 :=
      mul_ne_zero hun_pos.ne' (Real.sqrt_pos.mpr h1zu_pos).ne'
    have hq : (n * (n + 2) * (u ^ (1 + n) * u ^ n) * Real.sqrt (1 - z u) *
          ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u)) /
        ((1 + n) * (Real.sqrt (n * (2 + n) * c₁) * u ^ n * Real.sqrt (1 - z u))) =
        (n * (n + 2) * u ^ (1 + n) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u)) /
          ((1 + n) * Real.sqrt (n * (2 + n) * c₁)) := by
      rw [show n * (n + 2) * (u ^ (1 + n) * u ^ n) * Real.sqrt (1 - z u) *
            ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u) =
          (n * (n + 2) * u ^ (1 + n) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u)) *
            (u ^ n * Real.sqrt (1 - z u)) by ring,
        show (1 + n) * (Real.sqrt (n * (2 + n) * c₁) * u ^ n * Real.sqrt (1 - z u)) =
          ((1 + n) * Real.sqrt (n * (2 + n) * c₁)) * (u ^ n * Real.sqrt (1 - z u)) by ring,
        mul_div_mul_right _ _ hc]
    rw [hq]; ring
  have hz_deriv : HasDerivAt z (2 * ρ * cp * ((2 + n) * y ^ (2 + n - 1)) / c₁) y :=
    ((Real.hasDerivAt_rpow_const (p := 2 + n) (Or.inl hy.ne')).const_mul (2 * ρ * cp)).div_const c₁
  obtain ⟨hF_deriv, hF_id⟩ := hypergeometric_contiguous_deriv hb_ne hz_abs
  set S : ℝ := ∑' m : ℕ, ((m + 1 : ℝ) *
    ordinaryHypergeometricCoefficient (1 / 2 : ℝ) b (b + 1) (m + 1)) * (z y) ^ m
  have hFz_deriv : HasDerivAt (fun u ↦ ₂F₁ (1 / 2 : ℝ) b (b + 1) (z u))
      (S * (2 * ρ * cp * ((2 + n) * y ^ (2 + n - 1)) / c₁)) y := hF_deriv.comp y hz_deriv
  have hprod_deriv := (Real.hasDerivAt_rpow_const (p := 1 + n) (Or.inl hy.ne')).fun_mul hFz_deriv
  have hprod_simp : (1 + n) * y ^ (1 + n - 1) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z y) +
      y ^ (1 + n) * (S * (2 * ρ * cp * ((2 + n) * y ^ (2 + n - 1)) / c₁)) =
      (1 + n) * y ^ n * (1 - z y) ^ (-(1 / 2 : ℝ)) := by
    have hy1n : y ^ (1 + n - 1) = y ^ n := by rw [show 1 + n - 1 = n by ring]
    have hy1n_s : y ^ (1 + n) = y ^ n * y := by
      rw [add_comm 1 n, Real.rpow_add hy, Real.rpow_one]
    have hy2n_s : y ^ (2 + n - 1) = y ^ n * y := by
      rw [show 2 + n - 1 = n + 1 by ring, Real.rpow_add hy, Real.rpow_one]
    have hyz : y * (2 * ρ * cp * ((2 + n) * (y ^ n * y)) / c₁) = (2 + n) * z y := by
      have hy2n : y ^ (2 + n) = y ^ n * (y * y) := by
        rw [add_comm 2 n, Real.rpow_add hy, Real.rpow_two, sq]
      dsimp [z]; rw [hy2n]; ring
    have hb2n : (2 + n) * b = 1 + n := by dsimp [b]; field_simp [h2n_ne]
    rw [hy1n, hy1n_s, hy2n_s]
    calc
      (1 + n) * y ^ n * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z y) +
          y ^ n * y * (S * (2 * ρ * cp * ((2 + n) * (y ^ n * y)) / c₁))
        = y ^ n * ((1 + n) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z y) +
            S * (y * (2 * ρ * cp * ((2 + n) * (y ^ n * y)) / c₁))) := by ring
      _ = y ^ n * ((2 + n) * (b * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z y) + z y * S)) := by
            rw [hyz, ← hb2n]; ring
      _ = (1 + n) * y ^ n * (1 - z y) ^ (-(1 / 2 : ℝ)) := by
            rw [show b * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z y) + z y * S =
                b * (1 - z y) ^ (-(1 / 2 : ℝ)) from hF_id, ← mul_assoc (2 + n), hb2n]
            ring
  have hfull := ((hprod_deriv.const_mul
    (n * (n + 2) / ((1 + n) * Real.sqrt (n * (2 + n) * c₁)))).sub_const η).sub_const c₂
  refine (hfull.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  change (n * (n + 2) / ((1 + n) * Real.sqrt (n * (2 + n) * c₁))) *
    ((1 + n) * y ^ (1 + n - 1) * ₂F₁ (1 / 2 : ℝ) b (b + 1) (z y) +
      y ^ (1 + n) * (S * (2 * ρ * cp * ((2 + n) * y ^ (2 + n - 1)) / c₁))) = _
  rw [hprod_simp]
  have hden_y : Real.sqrt (-n * (2 + n) * y ^ (2 * n) * (2 * ρ * cp * y ^ (2 + n) - c₁)) =
      Real.sqrt (n * (2 + n) * c₁) * y ^ n * Real.sqrt (1 - z y) := by
    have hy2n : y ^ (2 * n) = (y ^ n) ^ 2 := by
      rw [← Real.rpow_two (y ^ n), ← Real.rpow_mul hy.le]; ring_nf
    have hfac : -n * (2 + n) * y ^ (2 * n) * (2 * ρ * cp * y ^ (2 + n) - c₁) =
        (n * (2 + n) * c₁) * (y ^ n) ^ 2 * (1 - z y) := by
      dsimp [z]; rw [hy2n]; field_simp [hc₁]; ring
    rw [hfac, Real.sqrt_mul (mul_nonneg hprod_pos.le (sq_nonneg _)),
      Real.sqrt_mul hprod_pos.le, Real.sqrt_sq (Real.rpow_pos_of_pos hy n).le]
  rw [hden_y, Real.sqrt_eq_rpow (1 - z y), Real.rpow_neg h1z_pos.le,
    show y ^ (2 * n) = y ^ n * y ^ n by rw [two_mul, Real.rpow_add hy]]
  have hsqrt1z_ne : (1 - z y) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1z_pos _).ne'
  field_simp [hn1_ne, (Real.sqrt_pos.mpr hprod_pos).ne',
    (Real.rpow_pos_of_pos hy n).ne', hsqrt1z_ne]
  ring

/-- Any twice-differentiable positive non-flat profile `f` satisfying
`betaZeroHypergeometricImplicit ρ cp n c₁ c₂ (f ξ) ξ = 0` near `η` solves
`IsSelfSimilarPowerLawODE ρ cp 0 n f η`. -/
theorem isSelfSimilarPowerLawODE_of_betaZeroHypergeometricImplicit {ρ cp n c₁ c₂ η : ℝ} {f : ℝ → ℝ}
    (hprod_pos : 0 < n * (2 + n) * c₁)
    (hb_poles : ∀ k : ℕ, (1 + n) / (2 + n) ≠ -(k : ℝ))
    (hf_pos : 0 < f η) (hf'_ne : deriv f η ≠ 0)
    (hz_abs : |2 * ρ * cp * (f η) ^ (2 + n) / c₁| < 1)
    (hf_nhds : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ f ξ) (hf'_at : DifferentiableAt ℝ (deriv f) η)
    (himp : ∀ᶠ ξ in 𝓝 η, betaZeroHypergeometricImplicit ρ cp n c₁ c₂ (f ξ) ξ = 0) :
    IsSelfSimilarPowerLawODE ρ cp 0 n f η := by
  have hn0 : n ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rw [h, zero_mul, zero_mul] at hprod_pos; exact hprod_pos)
  have hn2 : n ≠ -2 := fun h ↦ lt_irrefl (0 : ℝ)
    (by rw [show 2 + n = 0 by linarith, mul_zero, zero_mul] at hprod_pos; exact hprod_pos)
  have hc₁ : c₁ ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rw [h, mul_zero] at hprod_pos; exact hprod_pos)
  have hf_cont : ContinuousAt f η := hf_nhds.self_of_nhds.continuousAt
  have hpow_cont : ContinuousAt (fun y : ℝ ↦ y ^ (2 + n)) (f η) :=
    continuousAt_id.rpow_const (Or.inl hf_pos.ne')
  have hz_cont : ContinuousAt (fun ξ ↦ 2 * ρ * cp * (f ξ) ^ (2 + n) / c₁) η :=
    (continuousAt_const.mul (hpow_cont.comp hf_cont)).div_const c₁
  have hev_energy : betaZeroEnergy ρ cp n f =ᶠ[𝓝 η] fun _ ↦ c₁ := by
    filter_upwards [hf_nhds, hf_cont.eventually (eventually_gt_nhds hf_pos),
      hz_cont.eventually (Metric.ball_mem_nhds _ (sub_pos.mpr hz_abs)),
      Filter.EventuallyEq.deriv himp] with ξ hfξ hfξ_pos hξ_ball hξ_deriv
    rw [deriv_const] at hξ_deriv
    have hξ_abs : |2 * ρ * cp * (f ξ) ^ (2 + n) / c₁| < 1 := by
      rw [Real.dist_eq] at hξ_ball
      linarith [abs_sub_abs_le_abs_sub
        (2 * ρ * cp * (f ξ) ^ (2 + n) / c₁) (2 * ρ * cp * (f η) ^ (2 + n) / c₁)]
    have hy_deriv := hasDerivAt_betaZeroHypergeometricImplicit (c₂ := c₂) (η := ξ)
      hfξ_pos hprod_pos hb_poles hξ_abs
    have htot : HasDerivAt (fun x ↦ betaZeroHypergeometricImplicit ρ cp n c₁ c₂ (f x) x)
        ((n * (2 + n) * (f ξ) ^ (2 * n) /
          Real.sqrt (-n * (2 + n) * (f ξ) ^ (2 * n) * (2 * ρ * cp * (f ξ) ^ (2 + n) - c₁))) *
          deriv f ξ - 1) ξ := by
      have hsplit : (fun x ↦ betaZeroHypergeometricImplicit ρ cp n c₁ c₂ (f x) x) =
          fun x ↦ (betaZeroHypergeometricImplicit ρ cp n c₁ c₂ (f x) ξ + ξ + c₂) - x - c₂ := by
        ext x; dsimp [betaZeroHypergeometricImplicit]; ring
      rw [hsplit]
      exact ((((hy_deriv.comp ξ hfξ.hasDerivAt).add_const ξ).add_const c₂).fun_sub
        (hasDerivAt_id ξ)).sub_const c₂ |>.congr_deriv (by ring)
    rw [htot.deriv, sub_eq_zero] at hξ_deriv
    have hrad_fac : -n * (2 + n) * (f ξ) ^ (2 * n) * (2 * ρ * cp * (f ξ) ^ (2 + n) - c₁) =
        (n * (2 + n) * c₁) * (f ξ) ^ (2 * n) * (1 - 2 * ρ * cp * (f ξ) ^ (2 + n) / c₁) := by
      field_simp [hc₁]; ring
    have hrad_pos : 0 < -n * (2 + n) * (f ξ) ^ (2 * n) * (2 * ρ * cp * (f ξ) ^ (2 + n) - c₁) := by
      rw [hrad_fac]
      exact mul_pos (mul_pos hprod_pos (Real.rpow_pos_of_pos hfξ_pos _))
        (sub_pos.mpr (abs_lt.mp hξ_abs).2)
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (Real.sqrt_pos.mpr hrad_pos).ne'] at hξ_deriv
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hξ_deriv
    rw [Real.sq_sqrt hrad_pos.le] at hsq
    have hcommon : n * (2 + n) * (f ξ) ^ (2 * n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hn0 (fun h ↦ hn2 (by linarith)))
        (Real.rpow_pos_of_pos hfξ_pos _).ne'
    have hcancel : n * (2 + n) * (f ξ) ^ (2 * n) *
        (n * (2 + n) * (f ξ) ^ (2 * n) * (deriv f ξ) ^ 2 +
          (2 * ρ * cp * (f ξ) ^ (2 + n) - c₁)) = 0 := by
      rw [show n * (2 + n) * (f ξ) ^ (2 * n) *
          (n * (2 + n) * (f ξ) ^ (2 * n) * (deriv f ξ) ^ 2 +
            (2 * ρ * cp * (f ξ) ^ (2 + n) - c₁)) =
        (n * (2 + n) * (f ξ) ^ (2 * n) * deriv f ξ) ^ 2 -
          (-n * (2 + n) * (f ξ) ^ (2 * n) * (2 * ρ * cp * (f ξ) ^ (2 + n) - c₁)) by ring]
      exact sub_eq_zero.mpr hsq
    have hf2n : (f ξ) ^ (2 * n) = ((f ξ) ^ n) ^ 2 := by
      rw [← Real.rpow_two ((f ξ) ^ n), ← Real.rpow_mul hfξ_pos.le]; ring_nf
    rw [mul_eq_zero, or_iff_right hcommon] at hcancel
    rw [betaZeroEnergy_apply, mul_pow, ← hf2n, show n + 2 = 2 + n by ring]
    linarith
  rw [isSelfSimilarPowerLawODE_betaZero_iff_deriv_energy_eq_zero hn0 hn2 hf_pos hf'_ne
    hf_nhds hf'_at, hev_energy.deriv_eq, deriv_const]

/-- Non-vacuity witness for `isSelfSimilarPowerLawODE_of_betaZeroHypergeometricImplicit`:
at `(ρ, cp, n, c₁, c₂) = (1, 1, 1, 3, 0)`, inverting `u ↦ betaZeroHypergeometricImplicit
1 1 1 3 0 u 0` near `y₀ = 1` yields a positive, non-flat, twice-differentiable branch `f` near
`η₀` satisfying Eq. (16) and `IsSelfSimilarPowerLawODE 1 1 0 1 f η₀`. -/
theorem exists_betaZeroHypergeometricImplicit_sol :
    ∃ (f : ℝ → ℝ) (η : ℝ),
      0 < f η ∧
      deriv f η ≠ 0 ∧
      |2 * (1 : ℝ) * 1 * (f η) ^ (2 + (1 : ℝ)) / 3| < 1 ∧
      (∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ f ξ) ∧
      DifferentiableAt ℝ (deriv f) η ∧
      (∀ᶠ ξ in 𝓝 η, betaZeroHypergeometricImplicit 1 1 1 3 0 (f ξ) ξ = 0) ∧
      IsSelfSimilarPowerLawODE 1 1 0 1 f η := by
  let Φ : ℝ → ℝ := fun u ↦ betaZeroHypergeometricImplicit 1 1 1 3 0 u 0
  let Φ' : ℝ → ℝ := fun u ↦
    1 * (2 + (1 : ℝ)) * u ^ (2 * (1 : ℝ)) /
      Real.sqrt (-1 * (2 + 1) * u ^ (2 * (1 : ℝ)) * (2 * 1 * 1 * u ^ (2 + (1 : ℝ)) - 3))
  have hprod_pos : (0 : ℝ) < 1 * (2 + 1) * 3 := by norm_num
  have hb_poles : ∀ k : ℕ, (1 + (1 : ℝ)) / (2 + 1) ≠ -(k : ℝ) := fun k h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hz_cont : ContinuousAt (fun u : ℝ ↦ 2 * (1 : ℝ) * 1 * u ^ (2 + (1 : ℝ)) / 3) 1 :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))).div_const 3
  have hz1 : |2 * (1 : ℝ) * 1 * (1 : ℝ) ^ (2 + (1 : ℝ)) / 3| < 1 := by
    norm_num [Real.one_rpow]
  have hev_u : ∀ᶠ u in 𝓝 (1 : ℝ),
      0 < u ∧ |2 * (1 : ℝ) * 1 * u ^ (2 + (1 : ℝ)) / 3| < 1 :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).and
      (hz_cont.eventually (Metric.ball_mem_nhds _ (sub_pos.mpr hz1)) |>.mono fun u hu ↦ by
        rw [Real.dist_eq] at hu
        linarith [abs_sub_abs_le_abs_sub
          (2 * (1 : ℝ) * 1 * u ^ (2 + (1 : ℝ)) / 3)
          (2 * (1 : ℝ) * 1 * (1 : ℝ) ^ (2 + (1 : ℝ)) / 3)])
  have hev_deriv : ∀ᶠ u in 𝓝 (1 : ℝ), HasDerivAt Φ (Φ' u) u :=
    hev_u.mono fun u ⟨hu, hzu⟩ ↦
      hasDerivAt_betaZeroHypergeometricImplicit (c₂ := 0) (η := 0) hu hprod_pos hb_poles hzu
  have hrad1 : (0 : ℝ) < -1 * (2 + 1) * (1 : ℝ) ^ (2 * (1 : ℝ)) *
      (2 * 1 * 1 * (1 : ℝ) ^ (2 + (1 : ℝ)) - 3) := by norm_num [Real.one_rpow]
  have hΦ'_cont : ContinuousAt Φ' 1 := by
    refine ContinuousAt.div ?_ ?_ (Real.sqrt_pos.mpr hrad1).ne'
    · exact continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
    · refine ContinuousAt.sqrt ?_
      exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))).mul
        ((continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))).sub
          continuousAt_const)
  have hΦ'_ne : Φ' 1 ≠ 0 := by
    dsimp [Φ']; exact div_ne_zero (by norm_num [Real.one_rpow]) (Real.sqrt_pos.mpr hrad1).ne'
  have hΦ_strict : HasStrictDerivAt Φ (Φ' 1) 1 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt hev_deriv hΦ'_cont
  let f : ℝ → ℝ := hΦ_strict.localInverse Φ (Φ' 1) 1 hΦ'_ne
  let η : ℝ := Φ 1
  have hfη : f η = 1 :=
    (hΦ_strict.hasStrictFDerivAt_equiv hΦ'_ne).localInverse_apply_image
  have hf_pos : 0 < f η := by rw [hfη]; norm_num
  have hΦ'_ne_nhds : ∀ᶠ u in 𝓝 (1 : ℝ), Φ' u ≠ 0 :=
    hΦ'_cont.eventually_ne hΦ'_ne
  have hev_ξ : ∀ᶠ ξ in 𝓝 η, HasDerivAt f (Φ' (f ξ))⁻¹ ξ := by
    let e := (hΦ_strict.hasStrictFDerivAt_equiv hΦ'_ne).toOpenPartialHomeomorph Φ
    have htar : IsOpen e.target := e.open_target
    have hmem : η ∈ e.target :=
      (hΦ_strict.hasStrictFDerivAt_equiv hΦ'_ne).image_mem_toOpenPartialHomeomorph_target
    have hcont_f : ∀ᶠ ξ in 𝓝 η, ContinuousAt f ξ := by
      filter_upwards [htar.mem_nhds hmem] with ξ hξ
      exact e.continuousAt_symm hξ
    have hf_tend : Tendsto f (𝓝 η) (𝓝 1) :=
      (hΦ_strict.hasStrictFDerivAt_equiv hΦ'_ne).localInverse_tendsto
    filter_upwards [hcont_f, hf_tend.eventually hev_deriv, hf_tend.eventually hΦ'_ne_nhds,
      (hΦ_strict.eventually_right_inverse hΦ'_ne).eventually_nhds]
      with ξ hξc hξd hξne hξinv
    exact hξd.of_local_left_inverse hξc hξne hξinv
  have hf_nhds : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ f ξ :=
    hev_ξ.mono fun ξ hξ ↦ hξ.differentiableAt
  have hf'_at : DifferentiableAt ℝ (deriv f) η := by
    have hev_der : deriv f =ᶠ[𝓝 η] fun ξ ↦ (Φ' (f ξ))⁻¹ := hev_ξ.mono fun ξ hξ ↦ hξ.deriv
    have hdiff_Φ' : DifferentiableAt ℝ Φ' 1 := by
      refine DifferentiableAt.div ?_ ?_ (Real.sqrt_pos.mpr hrad1).ne'
      · exact differentiableAt_const _ |>.mul (differentiableAt_id.rpow_const (Or.inl one_ne_zero))
      · refine DifferentiableAt.sqrt ?_ hrad1.ne'
        exact (differentiableAt_const _ |>.mul
          (differentiableAt_id.rpow_const (Or.inl one_ne_zero))).mul
          ((differentiableAt_const _ |>.mul
            (differentiableAt_id.rpow_const (Or.inl one_ne_zero))).sub (differentiableAt_const _))
    have hcomp : DifferentiableAt ℝ (fun ξ ↦ (Φ' (f ξ))⁻¹) η := by
      have hΦ'f : DifferentiableAt ℝ Φ' (f η) := by rwa [hfη]
      have hcomp1 : DifferentiableAt ℝ (fun ξ ↦ Φ' (f ξ)) η :=
        hΦ'f.comp η hf_nhds.self_of_nhds
      exact hcomp1.inv (by rwa [hfη])
    exact hcomp.congr_of_eventuallyEq hev_der
  have himp : ∀ᶠ ξ in 𝓝 η, betaZeroHypergeometricImplicit 1 1 1 3 0 (f ξ) ξ = 0 := by
    filter_upwards [hΦ_strict.eventually_right_inverse hΦ'_ne] with ξ hξ
    have hsub : betaZeroHypergeometricImplicit 1 1 1 3 0 (f ξ) ξ = Φ (f ξ) - ξ := by
      dsimp [betaZeroHypergeometricImplicit, Φ]; ring
    rw [hsub, hξ, sub_self]
  have hf'_ne : deriv f η ≠ 0 := by
    rw [hev_ξ.self_of_nhds.deriv, hfη]
    exact inv_ne_zero hΦ'_ne
  have hz_abs : |2 * (1 : ℝ) * 1 * (f η) ^ (2 + (1 : ℝ)) / 3| < 1 := by rwa [hfη]
  exact ⟨f, η, hf_pos, hf'_ne, hz_abs, hf_nhds, hf'_at, himp,
    isSelfSimilarPowerLawODE_of_betaZeroHypergeometricImplicit hprod_pos hb_poles hf_pos hf'_ne
      hz_abs hf_nhds hf'_at himp⟩

/-! ### Special case `β = 0, c₁ = 0` and rational `n = -1` solution -/

/-- Closed-form shape profile for `β = 0` and `c₁ = 0` (Eqs. (17)–(18), lines 376, 383):
$f(\eta) = \left(-\frac{n \rho c_p}{2(2+n)} (\eta + c_2)^2\right)^{1/n}$. -/
noncomputable def betaZeroZeroConstShape (ρ cp n c₂ η : ℝ) : ℝ :=
  (-n * ρ * cp / (2 * (2 + n)) * (η + c₂) ^ 2) ^ (1 / n)

/-- Power identity $f(\eta)^n = -\frac{n \rho c_p}{2(2+n)} (\eta + c_2)^2$ (Eq. (18), line 383). -/
theorem betaZeroZeroConstShape_rpow {ρ cp n c₂ η : ℝ} (hn0 : n ≠ 0)
    (hpos : 0 < -n * ρ * cp / (2 * (2 + n))) :
    (betaZeroZeroConstShape ρ cp n c₂ η) ^ n = -n * ρ * cp / (2 * (2 + n)) * (η + c₂) ^ 2 := by
  dsimp [betaZeroZeroConstShape]
  rw [← Real.rpow_mul (mul_nonneg hpos.le (sq_nonneg _)), one_div_mul_cancel hn0, Real.rpow_one]

/-- Reciprocal specialization for `n = -1` and `c₂ = 2` (Eq. (19), line 388). -/
theorem betaZeroZeroConstShape_neg_one_inv_two (ρ cp η : ℝ) :
    1 / betaZeroZeroConstShape ρ cp (-1) 2 η = ρ * cp * (η + 2) ^ 2 / 2 := by
  dsimp [betaZeroZeroConstShape]
  rw [show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv]; ring

/-- `betaZeroZeroConstShape ρ cp n c₂` solves the `β = 0` self-similar ODE whenever `n ≠ 0`,
`n ≠ -2`, `-n * ρ * cp / (2 * (2 + n)) > 0`, and `η + c₂ ≠ 0`. -/
theorem isSelfSimilarPowerLawODE_betaZeroZeroConstShape {ρ cp n c₂ η : ℝ}
    (hn0 : n ≠ 0) (hn2 : n ≠ -2) (hpos : 0 < -n * ρ * cp / (2 * (2 + n))) (hη : η + c₂ ≠ 0) :
    IsSelfSimilarPowerLawODE ρ cp 0 n (betaZeroZeroConstShape ρ cp n c₂) η := by
  set A := -n * ρ * cp / (2 * (2 + n))
  have h2n : (2 + n : ℝ) ≠ 0 := fun h ↦ hn2 (by linarith)
  have hshift_cont : Continuous (fun ξ : ℝ ↦ ξ + c₂) := by fun_prop
  have hg_pos : ∀ ξ : ℝ, ξ + c₂ ≠ 0 → 0 < A * (ξ + c₂) ^ 2 := fun ξ hξ ↦
    mul_pos hpos (sq_pos_of_ne_zero hξ)
  have hderiv1 : ∀ ξ : ℝ, ξ + c₂ ≠ 0 →
      HasDerivAt (betaZeroZeroConstShape ρ cp n c₂)
        (2 / (n * (ξ + c₂)) * betaZeroZeroConstShape ρ cp n c₂ ξ) ξ := by
    intro ξ hξ
    have hg : HasDerivAt (fun x : ℝ ↦ A * (x + c₂) ^ 2) (A * (2 * (ξ + c₂))) ξ :=
      ((((hasDerivAt_id ξ).add_const c₂).fun_pow 2).const_mul A).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one])
    have hr := (Real.hasDerivAt_rpow_const (p := 1 / n) (Or.inl (hg_pos ξ hξ).ne')).comp ξ hg
    refine hr.congr_deriv ?_
    change 1 / n * (A * (ξ + c₂) ^ 2) ^ (1 / n - 1) * (A * (2 * (ξ + c₂))) =
      2 / (n * (ξ + c₂)) * (A * (ξ + c₂) ^ 2) ^ (1 / n)
    rw [sub_eq_add_neg (1 / n) 1, Real.rpow_add (hg_pos ξ hξ), Real.rpow_neg_one]
    field_simp [hn0, hpos.ne', hξ]
  have hf_pos : 0 < betaZeroZeroConstShape ρ cp n c₂ η :=
    Real.rpow_pos_of_pos (hg_pos η hη) (1 / n)
  have hf_nhds : ∀ᶠ ξ in 𝓝 η, DifferentiableAt ℝ (betaZeroZeroConstShape ρ cp n c₂) ξ := by
    filter_upwards [hshift_cont.continuousAt.eventually_ne hη] with ξ hξ
    exact (hderiv1 ξ hξ).differentiableAt
  have hf'_ne : deriv (betaZeroZeroConstShape ρ cp n c₂) η ≠ 0 := by
    rw [(hderiv1 η hη).deriv]
    exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero hn0 hη)) hf_pos.ne'
  have hf'_at : DifferentiableAt ℝ (deriv (betaZeroZeroConstShape ρ cp n c₂)) η := by
    have hev : deriv (betaZeroZeroConstShape ρ cp n c₂) =ᶠ[𝓝 η]
        fun ξ ↦ 2 / (n * (ξ + c₂)) * betaZeroZeroConstShape ρ cp n c₂ ξ := by
      filter_upwards [hshift_cont.continuousAt.eventually_ne hη] with ξ hξ
      exact (hderiv1 ξ hξ).deriv
    have hden_diff : DifferentiableAt ℝ (fun ξ : ℝ ↦ n * (ξ + c₂)) η := by fun_prop
    have hquot : DifferentiableAt ℝ (fun ξ ↦ 2 / (n * (ξ + c₂))) η :=
      (differentiableAt_const _).div hden_diff (mul_ne_zero hn0 hη)
    exact (hquot.mul hf_nhds.self_of_nhds).congr_of_eventuallyEq hev
  have hev_energy : betaZeroEnergy ρ cp n (betaZeroZeroConstShape ρ cp n c₂) =ᶠ[𝓝 η] fun _ ↦ 0 := by
    filter_upwards [hshift_cont.continuousAt.eventually_ne hη] with ξ hξ
    rw [betaZeroEnergy_apply, (hderiv1 ξ hξ).deriv]
    have hfξ_pos : 0 < betaZeroZeroConstShape ρ cp n c₂ ξ :=
      Real.rpow_pos_of_pos (hg_pos ξ hξ) (1 / n)
    have hfn : (betaZeroZeroConstShape ρ cp n c₂ ξ) ^ n = A * (ξ + c₂) ^ 2 :=
      betaZeroZeroConstShape_rpow hn0 hpos
    have hfn2 : (betaZeroZeroConstShape ρ cp n c₂ ξ) ^ (n + 2) =
        (betaZeroZeroConstShape ρ cp n c₂ ξ) ^ n * (betaZeroZeroConstShape ρ cp n c₂ ξ) ^ 2 := by
      rw [Real.rpow_add hfξ_pos, Real.rpow_two]
    have hprod_sq : ((betaZeroZeroConstShape ρ cp n c₂ ξ) ^ n *
        (2 / (n * (ξ + c₂)) * betaZeroZeroConstShape ρ cp n c₂ ξ)) ^ 2 =
        4 * A / n ^ 2 * (betaZeroZeroConstShape ρ cp n c₂ ξ) ^ (n + 2) := by
      rw [hfn2, hfn]; field_simp [hn0, hξ]; ring
    rw [hprod_sq]; dsimp [A]; field_simp [hn0, h2n]; ring
  rw [isSelfSimilarPowerLawODE_betaZero_iff_deriv_energy_eq_zero hn0 hn2 hf_pos hf'_ne
    hf_nhds hf'_at, hev_energy.deriv_eq, deriv_const]

/-- Rational spacetime solution for `β = 0`, `n = -1`, `α = -1` (Eq. (20), line 392):
$C(x,t) = t \cdot \frac{2}{\rho c_p (x + c_2)^2}$. -/
noncomputable def betaZeroNegOneSol (ρ cp c₂ x t : ℝ) : ℝ :=
  t * (2 / (ρ * cp * (x + c₂) ^ 2))

/-- `betaZeroNegOneSol ρ cp c₂` solves the power-law diffusion PDE with `n = -1` for `t > 0`,
`ρ * cp > 0`, and `x + c₂ ≠ 0`. -/
theorem isPowerLawDiffusionSol_betaZeroNegOneSol {ρ cp c₂ x t : ℝ}
    (ht : 0 < t) (hρcp : 0 < ρ * cp) (hx : x + c₂ ≠ 0) :
    IsPowerLawDiffusionSol ρ cp 1 (-1) (betaZeroNegOneSol ρ cp c₂) x t := by
  have hshape : betaZeroZeroConstShape ρ cp (-1) c₂ = fun u ↦ 2 / (ρ * cp * (u + c₂) ^ 2) := by
    ext u; dsimp [betaZeroZeroConstShape]
    rw [show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    by_cases hu : u + c₂ = 0 <;> [simp [hu]; (field_simp [hρcp.ne', hu]; ring)]
  have heq : betaZeroNegOneSol ρ cp c₂ =
      selfSimilarAnsatz (-1) 0 (betaZeroZeroConstShape ρ cp (-1) c₂) := by
    ext ξ τ
    rw [betaZeroNegOneSol, selfSimilarAnsatz_apply, hshape, neg_neg, Real.rpow_one,
      neg_zero, Real.rpow_zero, mul_one]
  set η₀ := x * t ^ (-(0 : ℝ))
  have hη : η₀ + c₂ ≠ 0 := by simpa [η₀, neg_zero, Real.rpow_zero] using hx
  have hshift_cont : Continuous (fun u : ℝ ↦ u + c₂) := by fun_prop
  have hderiv1 : ∀ u : ℝ, u + c₂ ≠ 0 →
      HasDerivAt (betaZeroZeroConstShape ρ cp (-1) c₂) (-(4 / (ρ * cp * (u + c₂) ^ 3))) u := by
    intro u hu
    rw [hshape]
    have hden : HasDerivAt (fun w : ℝ ↦ ρ * cp * (w + c₂) ^ 2) (ρ * cp * (2 * (u + c₂))) u :=
      ((((hasDerivAt_id u).add_const c₂).fun_pow 2).const_mul (ρ * cp)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, mul_assoc])
    have hinv := (hden.fun_inv (mul_ne_zero hρcp.ne' (pow_ne_zero 2 hu))).const_mul 2
    refine (hinv.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_mul_inv 2 _)).congr_deriv ?_
    field_simp [hρcp.ne', hu]; ring
  have hf_pos : 0 < betaZeroZeroConstShape ρ cp (-1) c₂ η₀ := by
    rw [hshape]; exact div_pos (by norm_num) (mul_pos hρcp (sq_pos_of_ne_zero hη))
  have hf_nhds : ∀ᶠ η in 𝓝 η₀, DifferentiableAt ℝ (betaZeroZeroConstShape ρ cp (-1) c₂) η := by
    filter_upwards [hshift_cont.continuousAt.eventually_ne hη] with η hη'
    exact (hderiv1 η hη').differentiableAt
  have hf'_at : DifferentiableAt ℝ (deriv (betaZeroZeroConstShape ρ cp (-1) c₂)) η₀ := by
    have hev : deriv (betaZeroZeroConstShape ρ cp (-1) c₂) =ᶠ[𝓝 η₀]
        fun u ↦ -(4 / (ρ * cp * (u + c₂) ^ 3)) := by
      filter_upwards [hshift_cont.continuousAt.eventually_ne hη] with u hu
      exact (hderiv1 u hu).deriv
    have hden3 : DifferentiableAt ℝ (fun u : ℝ ↦ ρ * cp * (u + c₂) ^ 3) η₀ := by fun_prop
    have hdiff2 : DifferentiableAt ℝ (fun u ↦ -(4 / (ρ * cp * (u + c₂) ^ 3))) η₀ :=
      ((differentiableAt_const _).div hden3 (mul_ne_zero hρcp.ne' (pow_ne_zero 3 hη))).neg
    exact hdiff2.congr_of_eventuallyEq hev
  rw [heq, isPowerLawDiffusionSol_selfSimilarAnsatz_iff ht (by norm_num) (by norm_num)
    hf_pos hf_nhds hf'_at]
  exact isSelfSimilarPowerLawODE_betaZeroZeroConstShape (by norm_num) (by norm_num)
    (by linarith) hη

end Papers.arxiv_2310_01466
