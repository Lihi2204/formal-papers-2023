module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.Prelims

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Memory Kernel Identities and Special Green's Function Closed Forms

Formalizes the Section 2 dissipation-kernel and Green's function identities from Alex V. Plyukhin,
*"Nonergodic Brownian oscillator: High-frequency response"*, `arXiv:2304.07371v1`
(Phys. Rev. E 107, 044107, 2023), lines 144–348:

- Bessel-function and Poisson cosine integral representations of the Rubin-chain dissipation
  kernel $K(t)$ (Eq. (2)), its global maximum $|K(t)| \le K(0)$, and its $O(t^{-3/2})$
  large-time decay bound.
- Exact Bessel closed forms of the Green's function $G(t) = G_e(t)$ at the special frequencies
  $\omega = \omega_0 / 2$ and $\omega = \omega_c = \omega_0 / \sqrt{2}$ (Eq. (15)).
- Long-time decay $G_e(t) \to 0$ as $t \to \infty$ via the Riemann–Lebesgue lemma (Eq. (12)).

## Main declarations

- `Papers.arxiv_2304_07371.dissipationKernel_eq_besselJ_one_div`
- `Papers.arxiv_2304_07371.dissipationKernel_eq_poisson`
- `Papers.arxiv_2304_07371.abs_dissipationKernel_le_zero`
- `Papers.arxiv_2304_07371.exists_abs_dissipationKernel_le_rpow`
- `Papers.arxiv_2304_07371.ergodicGreen_special_half_all`
- `Papers.arxiv_2304_07371.ergodicGreen_special_half`
- `Papers.arxiv_2304_07371.ergodicGreen_special_critical`
- `Papers.arxiv_2304_07371.tendsto_ergodicGreen_atTop`

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, lines 144–348):
- Eq. (2): `dissipationKernel_eq_besselJ_one_div`, `dissipationKernel_eq_poisson`,
  `abs_dissipationKernel_le_zero`, `exists_abs_dissipationKernel_le_rpow`.
- Eq. (15): `ergodicGreen_special_half_all`, `ergodicGreen_special_half`,
  `ergodicGreen_special_critical`.
- Eq. (12) decay: `tendsto_ergodicGreen_atTop`.

## Formalization Notes

None in Section 2 (`paper.tex:144-348`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace Papers.arxiv_2304_07371

/-! ### Dissipation kernel identities, maximum at zero, and decay rate -/

/-- Recurrence identity $K(t) = \frac{\omega_0}{2} \frac{J_1(\omega_0 t)}{t}$ for $t \ne 0$. -/
theorem dissipationKernel_eq_besselJ_one_div (ω₀ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    dissipationKernel ω₀ t = ω₀ / 2 * (Real.besselJ 1 (ω₀ * t) / t) := by
  rcases eq_or_ne ω₀ 0 with rfl | hω₀
  · simp [dissipationKernel_def]
  rw [dissipationKernel_def]
  have hrec := Real.two_mul_self_mul_besselJ 1 (ω₀ * t)
  norm_num at hrec
  have hsum : Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t) =
      2 * Real.besselJ 1 (ω₀ * t) / (ω₀ * t) := by
    rw [eq_div_iff (mul_ne_zero hω₀ ht)]; linarith
  rw [hsum]; field_simp [hω₀, ht]; ring

private lemma integral_one_sub_sq_rpow_mul_cos_eq_twice {ν : ℝ} (hν : -1 / 2 < ν) (z : ℝ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (z * x) =
      2 * ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (z * x) := by
  let g : ℝ → ℝ := fun x ↦ (1 - x ^ 2) ^ (ν - 1 / 2) * Real.cos (z * x)
  have hg := Real.intervalIntegrable_poissonBesselJ hν z
  have hsym : ∫ x in (-1 : ℝ)..0, g x = ∫ x in (0 : ℝ)..1, g x := by
    simpa [g, neg_sq, mul_neg, Real.cos_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  change ∫ x in (-1 : ℝ)..1, g x = 2 * ∫ x in (0 : ℝ)..1, g x
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))
      (hg.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num : (0 : ℝ) ∈ uIcc (-1) 1)
        right_mem_uIcc)),
    hsym, two_mul]

private lemma besselJ_nat_eq_poisson_half (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    Real.besselJ n z =
      2 * (z / 2) ^ n / (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) + 1 / 2)) *
        ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ ((n : ℝ) - 1 / 2) * Real.cos (z * x) := by
  have hn_gt : -1 / 2 < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have haux : ∀ w : ℝ, 0 < w →
      Real.besselJ n w =
        2 * (w / 2) ^ n / (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) + 1 / 2)) *
          ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ ((n : ℝ) - 1 / 2) * Real.cos (w * x) := by
    intro w hw
    have hp := Real.besselJ_eq_poisson_integral (ν := n) (x := w) hn_gt hw
    rw [integral_one_sub_sq_rpow_mul_cos_eq_twice hn_gt w, Real.rpow_natCast] at hp
    rw [hp]; ring
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hneg : Real.besselJ n z = (-1 : ℝ) ^ n * Real.besselJ n (-z) := by
      simpa using Real.besselJ_int_neg n (-z)
    rw [hneg, haux (-z) (neg_pos.mpr hz)]
    have hcos :
        ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ ((n : ℝ) - 1 / 2) * Real.cos (-z * x) =
          ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ ((n : ℝ) - 1 / 2) * Real.cos (z * x) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [neg_mul, Real.cos_neg]
    rw [hcos, show (-z / 2) ^ n = (-1 : ℝ) ^ n * (z / 2) ^ n by
      rw [show -z / 2 = (-1 : ℝ) * (z / 2) by ring, mul_pow]]
    ring_nf; rw [pow_mul', neg_one_sq, one_pow, mul_one]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Real.besselJ_zero, hn0, zero_pow (by omega : n ≠ 0)]
  · exact haux z hz

private lemma besselJ_one_eq_poisson_half (z : ℝ) :
    Real.besselJ 1 z =
      2 * z / Real.pi * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x) := by
  have hp := besselJ_nat_eq_poisson_half 1 le_rfl z
  norm_num at hp
  have hgam : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hint_eq :
      ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ (1 / 2 : ℝ) * Real.cos (z * x) =
        ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [← Real.sqrt_eq_rpow]
  rw [hp, hgam, hint_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hspi]; rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma integral_sqrt_one_sub_sq_zero_one :
    ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 4 := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 3 / 2)
    (by norm_num) (by norm_num)
  have hsq_img : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htu⟩ ↦ htu ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hu0, hu1⟩ ↦
      ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩⟩
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hu0.le hu1
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo
    (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun u hu v hv huv ↦ by dsimp at huv; nlinarith [sq_nonneg (u - v), hu.1, hv.1])
    (fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * (1 - u) ^ ((3 / 2 : ℝ) - 1))
  rw [hsq_img, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, hbeta] at hsub
  have hcongr :
      ∫ t in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * t ^ (2 - 1)| •
        ((t ^ 2) ^ ((1 / 2 : ℝ) - 1) * (1 - t ^ 2) ^ ((3 / 2 : ℝ) - 1)) =
      2 * ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht2 : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht0.le, show (2 : ℝ) * -(1 / 2) = -1 by ring,
        Real.rpow_neg_one]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos ht0), show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring,
      show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    rw [ht2]; field_simp [ht0.ne']
  rw [hcongr, ProbabilityTheory.beta] at hsub
  have hgam2 : Real.Gamma ((1 / 2 : ℝ) + 3 / 2) = 1 := by
    rw [show (1 / 2 : ℝ) + 3 / 2 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hgam32 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hgam2, hgam32, Real.Gamma_one_half_eq] at hsub
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- Poisson cosine integral representation of the dissipation kernel:
$K(t) = \frac{\omega_0^2}{\pi} \int_0^1 \sqrt{1 - x^2}\cos(x \omega_0 t)\,dx$. -/
theorem dissipationKernel_eq_poisson (ω₀ t : ℝ) :
    dissipationKernel ω₀ t =
      ω₀ ^ 2 / Real.pi * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t) := by
  have hint_comm :
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (ω₀ * t * x) =
        ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring_nf
  rcases eq_or_ne t 0 with rfl | ht
  · simp [dissipationKernel_zero, integral_sqrt_one_sub_sq_zero_one]
    field_simp [Real.pi_ne_zero]
  · rw [dissipationKernel_eq_besselJ_one_div ω₀ ht, besselJ_one_eq_poisson_half (ω₀ * t),
      hint_comm]
    field_simp [ht, Real.pi_ne_zero]

/-- Global bound $|K(t)| \le K(0)$ for all $\omega_0, t \in \mathbb{R}$. -/
theorem abs_dissipationKernel_le_zero (ω₀ t : ℝ) :
    |dissipationKernel ω₀ t| ≤ dissipationKernel ω₀ 0 := by
  rw [dissipationKernel_eq_poisson ω₀ t, dissipationKernel_eq_poisson ω₀ 0, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ω₀ ^ 2 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * 0) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) by simp]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun x : ℝ ↦
        Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t)).intervalIntegrable 0 1).abs
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).intervalIntegrable 0 1)
      fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

lemma exists_abs_besselJ_le_rpow_neg_half_all (n : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → |Real.besselJ n x| ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    Real.exists_abs_besselJ_sub_hankelCosApprox_le (ν := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) 0
  refine ⟨C₀ + Real.sqrt (2 / Real.pi),
    add_pos_of_nonneg_of_pos hC₀_nn (Real.sqrt_pos.mpr (by positivity)), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrem : |Real.besselJ (n : ℝ) x - Real.hankelCosApprox (n : ℝ) 0 x| ≤
      C₀ * x ^ (-(1 / 2 : ℝ)) := by
    simpa using hC₀ x hx
  have hcos_le : |Real.hankelCosApprox (n : ℝ) 0 x| ≤
      Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.hankelCosApprox_def, Real.hankelEvenPoly_zero, Real.hankelOddPoly_zero]
    simp only [mul_zero, sub_zero]
    rw [abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx_pos.le _)
  calc |Real.besselJ n x|
      = |(Real.besselJ (n : ℝ) x - Real.hankelCosApprox (n : ℝ) 0 x) +
          Real.hankelCosApprox (n : ℝ) 0 x| := by rw [sub_add_cancel]
    _ ≤ |Real.besselJ (n : ℝ) x - Real.hankelCosApprox (n : ℝ) 0 x| +
          |Real.hankelCosApprox (n : ℝ) 0 x| := abs_add_le _ _
    _ ≤ C₀ * x ^ (-(1 / 2 : ℝ)) + Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) :=
        add_le_add hrem hcos_le
    _ = (C₀ + Real.sqrt (2 / Real.pi)) * x ^ (-(1 / 2 : ℝ)) := by ring

/-- Asymptotic decay bound $|K(t)| \le C t^{-3/2}$ for $t \ge 1 / \omega_0$ ($\omega_0 > 0$). -/
theorem exists_abs_dissipationKernel_le_rpow {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∃ C > 0, ∀ t : ℝ, 1 / ω₀ ≤ t → |dissipationKernel ω₀ t| ≤ C * t ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hJ⟩ := exists_abs_besselJ_le_rpow_neg_half_all 1
  refine ⟨ω₀ / 2 * (C₁ * ω₀ ^ (-(1 / 2 : ℝ))), by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hω₀) ht
  rw [dissipationKernel_eq_besselJ_one_div ω₀ ht_pos.ne', abs_mul,
    abs_of_pos (half_pos hω₀), abs_div, abs_of_pos ht_pos]
  calc ω₀ / 2 * (|Real.besselJ 1 (ω₀ * t)| / t)
      ≤ ω₀ / 2 * ((C₁ * (ω₀ * t) ^ (-(1 / 2 : ℝ))) / t) := by
        gcongr; simpa using hJ (ω₀ * t) (by rwa [div_le_iff₀' hω₀] at ht)
    _ = ω₀ / 2 * (C₁ * ω₀ ^ (-(1 / 2 : ℝ))) * t ^ (-(3 / 2 : ℝ)) := by
        rw [Real.mul_rpow hω₀.le ht_pos.le, show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) + -1 by ring,
          Real.rpow_add ht_pos, Real.rpow_neg_one, div_eq_mul_inv]; ring

/-! ### Exact Bessel closed forms of the Green's function at special frequencies -/

private lemma besselJ_two_eq_poisson_half (z : ℝ) :
    Real.besselJ 2 z =
      2 * z ^ 2 / (3 * Real.pi) *
        ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ (3 / 2 : ℝ) * Real.cos (z * x) := by
  have hp := besselJ_nat_eq_poisson_half 2 (by norm_num) z
  norm_num at hp
  have hgam : Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = (1 / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  rw [hp, hgam]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hspi]; rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma integral_ibp_Ioo {u u' v v' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 1)) (hv_cont : ContinuousOn v (Icc 0 1))
    (hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu'_int : IntervalIntegrable u' volume 0 1)
    (hv'_int : IntervalIntegrable v' volume 0 1)
    (hbd : u 1 * v 1 - u 0 * v 0 = 0) :
    ∫ x in (0 : ℝ)..1, u' x * v x = -∫ x in (0 : ℝ)..1, u x * v' x := by
  have hu_uIcc : ContinuousOn u (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hv_uIcc : ContinuousOn v (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have huv_int : IntervalIntegrable (fun x ↦ u' x * v x + u x * v' x) volume 0 1 :=
    (hu'_int.mul_continuousOn hv_uIcc).add
      ((hv'_int.mul_continuousOn hu_uIcc).congr fun x _ ↦ mul_comm _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hu_cont.mul hv_cont) (fun x hx ↦ (hu_deriv x hx).mul (hv_deriv x hx)) huv_int
  change (∫ x in (0 : ℝ)..1, u' x * v x + u x * v' x) = u 1 * v 1 - u 0 * v 0 at hftc
  rw [intervalIntegral.integral_add (hu'_int.mul_continuousOn hv_uIcc)
    ((hv'_int.mul_continuousOn hu_uIcc).congr fun x _ ↦ mul_comm _ _), hbd] at hftc
  linarith

/-- Special closed form $G(t) = G_e(t) = \frac{8}{\omega_0^2 t} J_2(\omega_0 t)$ at
$\omega = \omega_0 / 2$ for $t \ne 0$ (Eq. (15)). -/
theorem ergodicGreen_special_half {ω₀ : ℝ} (hω₀ : 0 < ω₀) {t : ℝ} (ht : t ≠ 0) :
    greenFn ω₀ (ω₀ / 2) t = 8 / (ω₀ ^ 2 * t) * Real.besselJ 2 (ω₀ * t) := by
  have hle : ω₀ / 2 ≤ criticalFreq ω₀ := by
    rw [criticalFreq_def, div_le_div_iff₀ two_pos (Real.sqrt_pos.mpr two_pos)]
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    nlinarith
  rw [greenFn_eq_ergodicGreen hle, ergodicGreen_def]
  have hωt : ω₀ * t ≠ 0 := mul_ne_zero hω₀.ne' ht
  have hint_simp :
      ∫ x in (0 : ℝ)..1,
        Real.sin (x * ω₀ * t) * x * Real.sqrt (1 - x ^ 2) /
          ((1 - 4 * (ω₀ / 2 / ω₀) ^ 2) * x ^ 2 + 4 * (ω₀ / 2 / ω₀) ^ 4) =
      4 * ∫ x in (0 : ℝ)..1, (x * Real.sqrt (1 - x ^ 2)) * Real.sin (ω₀ * t * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hdiv : ω₀ / 2 / ω₀ = 1 / 2 := by field_simp [hω₀.ne']
    rw [hdiv, show x * ω₀ * t = ω₀ * t * x by ring]; ring
  rw [hint_simp]
  let u : ℝ → ℝ := fun x ↦ -(1 - x ^ 2) ^ (3 / 2 : ℝ) / 3
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (x * Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).const_sub 1 :
        HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-((2 : ℕ) * x ^ (2 - 1))) x).congr_deriv (by norm_num)
    refine ((hd1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).neg.div_const 3).congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]; ring
  have hibp := integral_ibp_Ioo (by fun_prop) (by fun_prop) hu_deriv
    (fun x _ ↦ (((hasDerivAt_id' x).const_mul (ω₀ * t)).sin).congr_deriv (by ring))
    ((by fun_prop : Continuous fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦ ω₀ * t * Real.cos (ω₀ * t * x)).intervalIntegrable 0 1)
    (by simp [u])
  have hibp' :
      ∫ x in (0 : ℝ)..1, (x * Real.sqrt (1 - x ^ 2)) * Real.sin (ω₀ * t * x) =
        ω₀ * t / 3 * ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ (3 / 2 : ℝ) * Real.cos (ω₀ * t * x) := by
    rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [u]; ring
  change 4 / (Real.pi * ω₀) *
    (4 * ∫ x in (0 : ℝ)..1, (x * Real.sqrt (1 - x ^ 2)) * Real.sin (ω₀ * t * x)) = _
  rw [hibp', besselJ_two_eq_poisson_half (ω₀ * t)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hω₀.ne', ht, hωt, hpi]; ring

/-- Universal Bessel identity $G(t) = \frac{2}{\omega_0}[J_1(\omega_0 t) + J_3(\omega_0 t)]$ at
$\omega = \omega_0 / 2$ valid for all $t \in \mathbb{R}$ including $t = 0$. -/
theorem ergodicGreen_special_half_all {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    greenFn ω₀ (ω₀ / 2) t = 2 / ω₀ * (Real.besselJ 1 (ω₀ * t) + Real.besselJ 3 (ω₀ * t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.besselJ_zero]
  rw [ergodicGreen_special_half hω₀ ht]
  have hrec := Real.two_mul_self_mul_besselJ 2 (ω₀ * t)
  norm_num at hrec
  field_simp [hω₀.ne', ht]; linear_combination 2 * hrec

/-- Special closed form $G(t) = G_e(t) = \frac{2}{\omega_0} J_1(\omega_0 t)$ at the critical
frequency $\omega = \omega_c = \omega_0 / \sqrt{2}$ (Eq. (15)). -/
theorem ergodicGreen_special_critical {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    greenFn ω₀ (criticalFreq ω₀) t = 2 / ω₀ * Real.besselJ 1 (ω₀ * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.besselJ_zero]
  rw [greenFn_eq_ergodicGreen le_rfl, ergodicGreen_def]
  have hωt : ω₀ * t ≠ 0 := mul_ne_zero hω₀.ne' ht
  have hl2 : (criticalFreq ω₀ / ω₀) ^ 2 = 1 / 2 := by
    rw [criticalFreq_def, show ω₀ / Real.sqrt 2 / ω₀ = 1 / Real.sqrt 2 by field_simp [hω₀.ne'],
      div_pow, one_pow, Real.sq_sqrt two_pos.le]
  have hl4 : (criticalFreq ω₀ / ω₀) ^ 4 = 1 / 4 := by
    calc (criticalFreq ω₀ / ω₀) ^ 4 = ((criticalFreq ω₀ / ω₀) ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [hl2]; norm_num
  have hint_ae :
      ∫ x in (0 : ℝ)..1,
        Real.sin (x * ω₀ * t) * x * Real.sqrt (1 - x ^ 2) /
          ((1 - 4 * (criticalFreq ω₀ / ω₀) ^ 2) * x ^ 2 + 4 * (criticalFreq ω₀ / ω₀) ^ 4) =
      ∫ x in (0 : ℝ)..1, (x * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))) * Real.sin (ω₀ * t * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden :
        (1 - 4 * (criticalFreq ω₀ / ω₀) ^ 2) * x ^ 2 + 4 * (criticalFreq ω₀ / ω₀) ^ 4 =
          1 - x ^ 2 := by rw [hl2, hl4]; ring
    rw [hden, show x * ω₀ * t = ω₀ * t * x by ring, Real.sqrt_eq_rpow, Real.rpow_neg h1x.le]
    have hpow : (1 - x ^ 2) ^ (1 / 2 : ℝ) / (1 - x ^ 2) = ((1 - x ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
      conv_lhs => arg 2; rw [← Real.sq_sqrt h1x.le, sq, Real.sqrt_eq_rpow]
      field_simp [(Real.rpow_pos_of_pos h1x _).ne']
    calc Real.sin (ω₀ * t * x) * x * (1 - x ^ 2) ^ (1 / 2 : ℝ) / (1 - x ^ 2)
        = Real.sin (ω₀ * t * x) * x * ((1 - x ^ 2) ^ (1 / 2 : ℝ) / (1 - x ^ 2)) := by ring
      _ = (x * ((1 - x ^ 2) ^ (1 / 2 : ℝ))⁻¹) * Real.sin (ω₀ * t * x) := by rw [hpow]; ring
  rw [hint_ae]
  let u : ℝ → ℝ := fun x ↦ -Real.sqrt (1 - x ^ 2)
  let u' : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).const_sub 1 :
        HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-((2 : ℕ) * x ^ (2 - 1))) x).congr_deriv (by norm_num)
    rw [show u = fun s : ℝ ↦ -(1 - s ^ 2) ^ (1 / 2 : ℝ) by ext s; simp [u, Real.sqrt_eq_rpow]]
    refine (hd1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1x.ne')).neg.congr_deriv ?_
    dsimp [u']; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]; ring
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
    have hw01 : IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) := by
      rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by ring]
      exact (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 1 / 2) (by norm_num)).mono_set
        (Ioo_subset_Ioo (by norm_num) le_rfl)
    refine hw01.mono' ((ContinuousOn.mul continuousOn_id
      ((ContinuousOn.sub continuousOn_const (by fun_prop)).rpow_const
        fun x hx ↦ Or.inl (by nlinarith [hx.1, hx.2] : 1 - x ^ 2 ≠ 0))).aestronglyMeasurable
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : 0 ≤ (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1.le, abs_of_nonneg h1x]
    exact mul_le_of_le_one_left h1x hx.2.le
  have hibp := integral_ibp_Ioo (by fun_prop) (by fun_prop) hu_deriv
    (fun x _ ↦ (((hasDerivAt_id' x).const_mul (ω₀ * t)).sin).congr_deriv (by ring))
    hu'_int ((by fun_prop : Continuous fun x : ℝ ↦
      ω₀ * t * Real.cos (ω₀ * t * x)).intervalIntegrable 0 1)
    (by simp [u])
  have hibp' :
      ∫ x in (0 : ℝ)..1, u' x * Real.sin (ω₀ * t * x) =
        ω₀ * t * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t) := by
    rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp [u]; rw [show ω₀ * t * x = x * ω₀ * t by ring]; ring
  rw [hibp']
  have hKeq :
      ω₀ ^ 2 / Real.pi * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t) =
        ω₀ / 2 * (Real.besselJ 1 (ω₀ * t) / t) := by
    rw [← dissipationKernel_eq_poisson, dissipationKernel_eq_besselJ_one_div ω₀ ht]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint_cos :
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t) =
        Real.pi / (2 * ω₀) * (Real.besselJ 1 (ω₀ * t) / t) := by
    have h1 :
        Real.pi / ω₀ ^ 2 *
            (ω₀ ^ 2 / Real.pi * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t)) =
          ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * t) := by
      field_simp [hω₀.ne', hpi]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring_nf
    rw [← h1, hKeq]
    field_simp [hω₀.ne', ht, hpi]
  rw [hint_cos]; field_simp [hω₀.ne', ht, hpi]; norm_num

/-! ### Long-time decay of the ergodic Green's function -/

private lemma ergodicDenom_pos {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω)
    (hcrit : ω ≠ criticalFreq ω₀) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 := by
  have hl_ne : 2 * (ω / ω₀) ^ 2 ≠ 1 := by
    intro heq; apply hcrit
    have h2 : (ω / ω₀) ^ 2 = 1 / 2 := by linarith
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]
    have hl_pos : 0 < ω / ω₀ := div_pos hω hω₀
    have hpos_s : 0 < 1 / Real.sqrt 2 := by positivity
    have hl_eq : ω / ω₀ = 1 / Real.sqrt 2 := by nlinarith [sq_nonneg (ω / ω₀ - 1 / Real.sqrt 2)]
    rw [criticalFreq_def]; field_simp [hω₀.ne'] at hl_eq ⊢; linarith
  have hid : (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 =
      (2 * (ω / ω₀) ^ 2 - x ^ 2) ^ 2 + x ^ 2 * (1 - x ^ 2) := by ring
  rw [hid]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · norm_num; positivity
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · norm_num; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hl_ne)
    · have h1x : 0 < 1 - x ^ 2 := by nlinarith
      have hx_sq : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * (ω / ω₀) ^ 2 - x ^ 2)]

/-- Riemann–Lebesgue decay $G_e(t) \to 0$ as $t \to +\infty$ for all $\omega_0, \omega > 0$. -/
theorem tendsto_ergodicGreen_atTop {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : 0 < ω) :
    Tendsto (ergodicGreen ω₀ ω) atTop (𝓝 0) := by
  by_cases hcrit : ω = criticalFreq ω₀
  · subst hcrit
    rw [show ergodicGreen ω₀ (criticalFreq ω₀) = fun t : ℝ ↦ 2 / ω₀ * Real.besselJ 1 (ω₀ * t) by
      ext t; rw [← greenFn_eq_ergodicGreen le_rfl, ergodicGreen_special_critical hω₀ t]]
    obtain ⟨C, hC, hJ⟩ := exists_abs_besselJ_le_rpow_neg_half_all 1
    have hbd : ∀ᶠ t : ℝ in atTop,
        ‖2 / ω₀ * Real.besselJ 1 (ω₀ * t)‖ ≤ (2 / ω₀ * C) * (ω₀ * t) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 / ω₀)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 / ω₀)]
      have hJ1 : |Real.besselJ 1 (ω₀ * t)| ≤ C * (ω₀ * t) ^ (-(1 / 2 : ℝ)) := by
        simpa using hJ (ω₀ * t) (by rwa [div_le_iff₀' hω₀] at ht)
      exact (mul_le_mul_of_nonneg_left hJ1 (by positivity)).trans_eq (by ring)
    have hlim : Tendsto (fun t : ℝ ↦ (2 / ω₀ * C) * (ω₀ * t) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num)).comp
        (tendsto_id.const_mul_atTop hω₀)).const_mul (2 / ω₀ * C)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hlim)
  let g : ℝ → ℝ := fun x ↦
    x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      (ergodicDenom_pos hω₀ hω hcrit hx).ne'
  let f : ℝ → ℂ := indicator (Ioc 0 1) (fun x : ℝ ↦ (g x : ℂ))
  have hf_int : Integrable f := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (hg_cont.intervalIntegrable_of_Icc zero_le_one).1.ofReal
  have hw_tend : Tendsto (fun t : ℝ ↦ -(ω₀ * t) / (2 * Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hω₀)).atBot_div_const
      (by positivity : 0 < 2 * Real.pi)).mono_right atBot_le_cocompact
  have hlim_im : Tendsto (fun t : ℝ ↦ (∫ v : ℝ, 𝐞 (-(v * (-(ω₀ * t) / (2 * Real.pi)))) • f v).im)
      atTop (𝓝 0) :=
    (Complex.continuous_im.tendsto 0).comp
      ((Real.tendsto_integral_exp_smul_cocompact f).comp hw_tend)
  have hformula : ∀ t : ℝ,
      ergodicGreen ω₀ ω t =
        4 / (Real.pi * ω₀) * (∫ v : ℝ, 𝐞 (-(v * (-(ω₀ * t) / (2 * Real.pi)))) • f v).im := by
    intro t
    have hint_c :
        (∫ v : ℝ, 𝐞 (-(v * (-(ω₀ * t) / (2 * Real.pi)))) • f v).im =
          ∫ v : ℝ, (𝐞 (-(v * (-(ω₀ * t) / (2 * Real.pi)))) • f v).im :=
      (Complex.imCLM.integral_comp_comm (hf_int.bdd_mul (c := 1)
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun v ↦ by simp [Circle.norm_coe]))).symm
    rw [hint_c, ergodicGreen_def]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ Ioc (0 : ℝ) 1
    · simp only [f, indicator_of_mem hv, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      have harg : (2 * Real.pi * (-(v * (-(ω₀ * t) / (2 * Real.pi)))) : ℝ) = v * ω₀ * t := by
        field_simp [Real.pi_ne_zero]
      rw [harg, Complex.exp_ofReal_mul_I]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      dsimp [g]; ring
    · simp [f, indicator_of_notMem hv]
  rw [show ergodicGreen ω₀ ω = fun t : ℝ ↦
      4 / (Real.pi * ω₀) * (∫ v : ℝ, 𝐞 (-(v * (-(ω₀ * t) / (2 * Real.pi)))) • f v).im from
    funext hformula]
  simpa using hlim_im.const_mul (4 / (Real.pi * ω₀))

end Papers.arxiv_2304_07371

end
end
