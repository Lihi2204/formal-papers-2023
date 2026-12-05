module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Moments.Isserlis
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Asymptotic Order Calculus and Gaussian Wick Moment Recursions

This module develops the asymptotic order predicate `isOrderNO`
($A = O_N(H)$, i.e. $|A(N)| \le K N^{-H/2}$ for $N \ge 1$), univariate and bivariate centered
Gaussian moment functions extended by $0$ to negative integer exponents together with their
Stein/Wick recursions and variance-scaling laws, the two-step linear elimination lemma resolving
coupled cavity moment relations into decoupled Gaussian Wick recursions, and the inductive
univariate and bivariate Gaussian moment-matching theorems.

## Main declarations

- **Asymptotic order calculus**: `isOrderNO`, `isOrderNO_def`, `isOrderNO_iff`,
  `isOrderNO_congr`, `isOrderNO_zero`, `isOrderNO_const`, `isOrderNO_inv_rpow`,
  `isOrderNO_inv_nat`, `isOrderNO_neg`, `isOrderNO_add`, `isOrderNO_sub`, `isOrderNO_const_mul`,
  `isOrderNO_sum`, `isOrderNO_mono`, `isOrderNO_mul`, `isOrderNO_mul_bdd`, `isOrderNO_div_nat`,
  `tendsto_rpow_mul_zero_of_isOrderNO`, `tendsto_zero_of_isOrderNO`, `isOrderNO_one_of_rpow_mul`.
- **Univariate Gaussian moments and peel-off matching**: `stdGaussianMoment`,
  `stdGaussianMoment_def`, `stdGaussianMoment_of_odd`, `stdGaussianMoment_eq_mul_sub_two`,
  `stdGaussianMoment_two`, `integral_pow_gaussianReal_zero`, `univar_moment_approx_of_recurse`,
  `univar_moment_approx_of_recurse_int`.
- **Bivariate Gaussian moments and Wick recursions**: `bivarGaussianMoment`,
  `bivarGaussianMoment_def`, `bivarGaussianMoment_of_odd`, `bivarGaussianMoment_recurse_left`,
  `bivarGaussianMoment_recurse_right`, `bivarGaussianMoment_two_zero`,
  `bivarGaussianMoment_zero_two`, `bivarGaussianMoment_one_one`, `bivarGaussianMoment_smul_of_even`,
  `abs_bivarGaussianMoment_one_div_smul_le`, `isOrderNO_bivarGaussianMoment_one_div_smul`.
- **Coupled cavity recursion resolution and bivariate moment matching**: `recurseC20`,
  `recurseC02`, `recurseC11`, `lem_recurse_condition`, `bivar_moment_approx_of_recurse`,
  `bivar_moment_approx_of_recurse_int`.

## Source correspondence

- `main.tex`:
  - Line 451 / `\label{def: order of a function}` (lines 553–555): `isOrderNO` and its algebraic
    and limit properties.
  - `\label{thm: general T12}` / `\label{eq: recursive T12}` (lines 1333–1384):
    `stdGaussianMoment`, `stdGaussianMoment_eq_mul_sub_two`, `univar_moment_approx_of_recurse`,
    `univar_moment_approx_of_recurse_int`.
  - `\label{eq: gaussian intuition}` (lines 1390–1393): `bivarGaussianMoment`,
    `bivarGaussianMoment_recurse_left`, `bivarGaussianMoment_recurse_right`.
  - `\label{lem: recurse condition}` / `\label{eq: recurse1}` / `\label{eq: recurse2}` /
    `\label{eq: consistency cond}` (lines 1412–1482): `recurseC20`, `recurseC02`, `recurseC11`,
    `lem_recurse_condition`.
  - `\label{thm: ST moments}` (lines 1756–1771, 2005–2050): `bivar_moment_approx_of_recurse`,
    `bivar_moment_approx_of_recurse_int`.
-/

@[expose] public section

open Finset Filter MeasureTheory Matrix
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Asymptotic Order Predicate `isOrderNO` -/

section OrderNO

/-- Asymptotic order predicate $A = O_N(H)$, meaning there exists $K \ge 0$ such that
$|A(N)| \le K N^{-H/2}$ for all $N \ge 1$. -/
def isOrderNO (H : ℝ) (A : ℕ → ℝ) : Prop :=
  ∃ K ≥ 0, ∀ N : ℕ, 1 ≤ N → |A N| ≤ K * (N : ℝ) ^ (-H / 2)

theorem isOrderNO_def (H : ℝ) (A : ℕ → ℝ) :
    isOrderNO H A = (∃ K ≥ 0, ∀ N : ℕ, 1 ≤ N → |A N| ≤ K * (N : ℝ) ^ (-H / 2)) := rfl

@[simp, grind =]
theorem isOrderNO_iff {H : ℝ} {A : ℕ → ℝ} :
    isOrderNO H A ↔ ∃ K ≥ 0, ∀ N : ℕ, 1 ≤ N → |A N| ≤ K * (N : ℝ) ^ (-H / 2) := Iff.rfl

/-- Two sequences agreeing for all $N \ge 1$ satisfy the same `isOrderNO` bounds. -/
theorem isOrderNO_congr {H : ℝ} {A B : ℕ → ℝ} (h : ∀ N, 1 ≤ N → A N = B N) :
    isOrderNO H A ↔ isOrderNO H B :=
  ⟨fun ⟨K, hK, hA⟩ ↦ ⟨K, hK, fun N hN ↦ h N hN ▸ hA N hN⟩,
    fun ⟨K, hK, hB⟩ ↦ ⟨K, hK, fun N hN ↦ (h N hN).symm ▸ hB N hN⟩⟩

/-- The identically zero sequence has order $O_N(H)$ for every $H \in \mathbb{R}$. -/
theorem isOrderNO_zero (H : ℝ) : isOrderNO H (fun _ ↦ 0) :=
  ⟨0, le_rfl, fun _ _ ↦ by simp⟩

/-- Any constant sequence has order $O_N(0)$. -/
theorem isOrderNO_const (c : ℝ) : isOrderNO 0 (fun _ ↦ c) :=
  ⟨|c|, abs_nonneg c, fun N _ ↦ by simp⟩

/-- The sequence $N \mapsto N^{-H/2}$ has order $O_N(H)$. -/
theorem isOrderNO_inv_rpow (H : ℝ) : isOrderNO H (fun N : ℕ ↦ (N : ℝ) ^ (-H / 2)) := by
  refine ⟨1, zero_le_one, fun N _ ↦ ?_⟩
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]

/-- The sequence $N \mapsto 1 / N$ has order $O_N(2)$. -/
theorem isOrderNO_inv_nat : isOrderNO 2 (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  refine (isOrderNO_congr fun N _ ↦ ?_).mpr (isOrderNO_inv_rpow 2)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [show (-2 : ℝ) / 2 = -1 by ring, Real.rpow_neg hN0, Real.rpow_one, one_div]

/-- Negation preserves `isOrderNO H`. -/
theorem isOrderNO_neg {H : ℝ} {A : ℕ → ℝ} (hA : isOrderNO H A) :
    isOrderNO H (fun N ↦ -A N) := by
  obtain ⟨K, hK, hbound⟩ := hA
  exact ⟨K, hK, fun N hN ↦ by simpa only [abs_neg] using hbound N hN⟩

/-- Pointwise addition preserves `isOrderNO H`. -/
theorem isOrderNO_add {H : ℝ} {A B : ℕ → ℝ} (hA : isOrderNO H A) (hB : isOrderNO H B) :
    isOrderNO H (fun N ↦ A N + B N) := by
  obtain ⟨K₁, hK₁, h₁⟩ := hA
  obtain ⟨K₂, hK₂, h₂⟩ := hB
  refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun N hN ↦ ?_⟩
  calc |A N + B N| ≤ |A N| + |B N| := abs_add_le _ _
    _ ≤ K₁ * (N : ℝ) ^ (-H / 2) + K₂ * (N : ℝ) ^ (-H / 2) := add_le_add (h₁ N hN) (h₂ N hN)
    _ = (K₁ + K₂) * (N : ℝ) ^ (-H / 2) := (add_mul _ _ _).symm

/-- Pointwise subtraction preserves `isOrderNO H`. -/
theorem isOrderNO_sub {H : ℝ} {A B : ℕ → ℝ} (hA : isOrderNO H A) (hB : isOrderNO H B) :
    isOrderNO H (fun N ↦ A N - B N) := by
  simpa only [sub_eq_add_neg] using isOrderNO_add hA (isOrderNO_neg hB)

/-- Scalar multiplication by a constant preserves `isOrderNO H`. -/
theorem isOrderNO_const_mul {H : ℝ} (c : ℝ) {A : ℕ → ℝ} (hA : isOrderNO H A) :
    isOrderNO H (fun N ↦ c * A N) := by
  obtain ⟨K, hK, hbound⟩ := hA
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK, fun N hN ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound N hN) (abs_nonneg c)

/-- A finite sum of sequences of order $O_N(H)$ over a fixed `Finset` has order $O_N(H)$. -/
theorem isOrderNO_sum {ι : Type*} {H : ℝ} (s : Finset ι) {F : ι → ℕ → ℝ}
    (hF : ∀ i ∈ s, isOrderNO H (F i)) :
    isOrderNO H (fun N ↦ ∑ i ∈ s, F i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isOrderNO_congr fun _ _ ↦ by simp).mpr (isOrderNO_zero H)
  | insert a s ha ih =>
    have hsum : (fun N ↦ ∑ i ∈ insert a s, F i N) = fun N ↦ F a N + ∑ i ∈ s, F i N := by
      ext N; exact Finset.sum_insert ha
    rw [hsum]
    exact isOrderNO_add (hF a (mem_insert_self a s))
      (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

/-- Monotonicity of `isOrderNO`: if $H_1 \le H_2$, then $O_N(H_2)$ implies $O_N(H_1)$. -/
theorem isOrderNO_mono {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) {A : ℕ → ℝ} (hA : isOrderNO H₂ A) :
    isOrderNO H₁ A := by
  obtain ⟨K, hK, hbound⟩ := hA
  refine ⟨K, hK, fun N hN ↦ (hbound N hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (by linarith)) hK

/-- Pointwise multiplication adds asymptotic orders:
$O_N(H_1) \cdot O_N(H_2) \subseteq O_N(H_1 + H_2)$. -/
theorem isOrderNO_mul {H₁ H₂ : ℝ} {A B : ℕ → ℝ} (hA : isOrderNO H₁ A) (hB : isOrderNO H₂ B) :
    isOrderNO (H₁ + H₂) (fun N ↦ A N * B N) := by
  obtain ⟨K₁, hK₁, h₁⟩ := hA
  obtain ⟨K₂, hK₂, h₂⟩ := hB
  refine ⟨K₁ * K₂, mul_nonneg hK₁ hK₂, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  calc |A N * B N| = |A N| * |B N| := abs_mul _ _
    _ ≤ (K₁ * (N : ℝ) ^ (-H₁ / 2)) * (K₂ * (N : ℝ) ^ (-H₂ / 2)) :=
      mul_le_mul (h₁ N hN) (h₂ N hN) (abs_nonneg _)
        (mul_nonneg hK₁ (Real.rpow_nonneg hN_pos.le _))
    _ = K₁ * K₂ * ((N : ℝ) ^ (-H₁ / 2) * (N : ℝ) ^ (-H₂ / 2)) := by ring
    _ = K₁ * K₂ * (N : ℝ) ^ (-(H₁ + H₂) / 2) := by
      rw [← Real.rpow_add hN_pos, show -H₁ / 2 + -H₂ / 2 = -(H₁ + H₂) / 2 by ring]

/-- Multiplying an $O_N(H)$ sequence by a uniformly bounded sequence for $N \ge 1$ preserves
$O_N(H)$. -/
theorem isOrderNO_mul_bdd {H : ℝ} {A B : ℕ → ℝ} (hA : isOrderNO H A)
    (hB : ∃ M ≥ 0, ∀ N, 1 ≤ N → |B N| ≤ M) :
    isOrderNO H (fun N ↦ A N * B N) := by
  obtain ⟨M, hM, hBM⟩ := hB
  have hB0 : isOrderNO 0 B := ⟨M, hM, fun N hN ↦ by simpa using hBM N hN⟩
  simpa only [add_zero] using isOrderNO_mul hA hB0

/-- Dividing an $O_N(H)$ sequence by $N$ raises its asymptotic order to $O_N(H + 2)$. -/
theorem isOrderNO_div_nat {H : ℝ} {A : ℕ → ℝ} (hA : isOrderNO H A) :
    isOrderNO (H + 2) (fun N ↦ A N / (N : ℝ)) :=
  (isOrderNO_congr fun N _ ↦ div_eq_mul_one_div (A N) (N : ℝ)).mpr
    (isOrderNO_mul hA isOrderNO_inv_nat)

/-- If $A = O_N(H)$ and $\alpha < H / 2$, then $N^\alpha A(N) \to 0$ as $N \to \infty$. -/
theorem tendsto_rpow_mul_zero_of_isOrderNO {H α : ℝ} (hα : α < H / 2) {A : ℕ → ℝ}
    (hA : isOrderNO H A) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ α * A N) atTop (𝓝 0) := by
  obtain ⟨K, _, hbound⟩ := hA
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun N : ℕ ↦ K * (N : ℝ) ^ (-(H / 2 - α)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_) ?_
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    calc ‖(N : ℝ) ^ α * A N‖
        = (N : ℝ) ^ α * |A N| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
      _ ≤ (N : ℝ) ^ α * (K * (N : ℝ) ^ (-H / 2)) :=
          mul_le_mul_of_nonneg_left (hbound N hN) (Real.rpow_nonneg hN_pos.le _)
      _ = K * ((N : ℝ) ^ α * (N : ℝ) ^ (-H / 2)) := by ring
      _ = K * (N : ℝ) ^ (-(H / 2 - α)) := by
          rw [← Real.rpow_add hN_pos, show α + -H / 2 = -(H / 2 - α) by ring]
  · simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < H / 2 - α)).comp
        tendsto_natCast_atTop_atTop).const_mul K

/-- Every sequence of positive order $O_N(H)$ ($H > 0$) converges to $0$ as $N \to \infty$. -/
theorem tendsto_zero_of_isOrderNO {H : ℝ} (hH : 0 < H) {A : ℕ → ℝ} (hA : isOrderNO H A) :
    Tendsto A atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_zero_of_isOrderNO (α := 0) (by linarith) hA

/-- If $A = O_N(m + 1)$, then $N^{m/2} A(N)$ has order $O_N(1)$. -/
theorem isOrderNO_one_of_rpow_mul {m : ℝ} {A : ℕ → ℝ} (h : isOrderNO (m + 1) A) :
    isOrderNO 1 (fun N : ℕ ↦ (N : ℝ) ^ (m / 2) * A N) := by
  have hm : isOrderNO (-m) (fun N : ℕ ↦ (N : ℝ) ^ (m / 2)) := by
    simpa only [neg_neg] using isOrderNO_inv_rpow (-m)
  simpa only [neg_add_cancel_left] using isOrderNO_mul hm h

private lemma isOrderNO_div_of_abs_ge {H : ℝ} {A D : ℕ → ℝ} (hA : isOrderNO H A)
    (hD : ∃ c₀ > 0, ∀ N, 1 ≤ N → c₀ ≤ |D N|) :
    isOrderNO H (fun N ↦ A N / D N) := by
  obtain ⟨c₀, hc₀, hD_ge⟩ := hD
  simpa only [div_eq_mul_inv] using isOrderNO_mul_bdd hA ⟨c₀⁻¹, inv_nonneg.mpr hc₀.le,
    fun N hN ↦ by rw [abs_inv]; exact inv_anti₀ hc₀ (hD_ge N hN)⟩

end OrderNO

/-! ### 2. Univariate and Bivariate Centered Gaussian Moments and Wick Recursion -/

section UnivariateMoments

/-- Raw moment of the standard real Gaussian law $\mathcal{N}(0, 1)$ extended by $0$ to negative
integer exponents: $0$ for $k < 0$, and $\int x^k \, d\gamma_{0,1}(x)$ for $k \ge 0$. -/
noncomputable def stdGaussianMoment (k : ℤ) : ℝ :=
  if k < 0 then 0 else ∫ x : ℝ, x ^ k.toNat ∂(gaussianReal 0 1)

theorem stdGaussianMoment_def (k : ℤ) :
    stdGaussianMoment k = if k < 0 then 0 else ∫ x : ℝ, x ^ k.toNat ∂(gaussianReal 0 1) := rfl

@[simp, grind =]
theorem stdGaussianMoment_of_neg {k : ℤ} (hk : k < 0) : stdGaussianMoment k = 0 := by
  simp [stdGaussianMoment_def, hk]

/-- On nonnegative integer casts, `stdGaussianMoment` is $\int x^k \, d\gamma_{0,1}(x)$. -/
theorem stdGaussianMoment_natCast (k : ℕ) :
    stdGaussianMoment k = ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) := by
  simp [stdGaussianMoment_def]

@[simp, grind =]
theorem stdGaussianMoment_zero : stdGaussianMoment 0 = 1 := by
  simp [stdGaussianMoment_def]

@[simp, grind =]
theorem stdGaussianMoment_one : stdGaussianMoment 1 = 0 := by
  simp [stdGaussianMoment_def]

/-- Odd moments of the standard Gaussian law vanish. -/
theorem stdGaussianMoment_of_odd {k : ℕ} (hk : Odd k) : stdGaussianMoment k = 0 := by
  obtain ⟨n, rfl⟩ := hk
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n
  rw [stdGaussianMoment_natCast]
  simpa [centralMoment] using h

private lemma integrable_pow_gaussianReal_std (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have h2 : Integrable (fun x : ℝ ↦ Real.exp ((-1) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  refine ((h1.add h2).const_mul (Nat.factorial n : ℝ)).mono'
    (continuous_pow n).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow, Pi.add_apply, one_mul, neg_one_mul]
  have hle : |x| ^ n / (Nat.factorial n : ℝ) ≤ Real.exp |x| := by
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg x) (n + 1)
    exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (abs_nonneg x) i)
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans hsum
  have hexp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  have hfact : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfact] at hle
  nlinarith

/-- Stein recursion for standard Gaussian moments: for $k \ge 1$,
$a(k) = (k - 1) \, a(k - 2)$. -/
theorem stdGaussianMoment_eq_mul_sub_two {k : ℤ} (hk : 1 ≤ k) :
    stdGaussianMoment k = ((k - 1 : ℤ) : ℝ) * stdGaussianMoment (k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 2 : ℕ) := ⟨(k - 2).toNat, by omega⟩
    have hder : deriv (fun y : ℝ ↦ y ^ (m + 1)) = fun y ↦ ((m + 1 : ℕ) : ℝ) * y ^ m := by
      ext y
      simp [(hasDerivAt_pow (m + 1) y).deriv]
    have hrec : ∫ x : ℝ, x * x ^ (m + 1) ∂(gaussianReal 0 1) =
        ∫ x : ℝ, deriv (fun y : ℝ ↦ y ^ (m + 1)) x ∂(gaussianReal 0 1) := by
      refine TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
        (fun y : ℝ ↦ y ^ (m + 1)) (by fun_prop) ?_ ?_
      · simpa only [← pow_succ'] using integrable_pow_gaussianReal_std (m + 2)
      · rw [hder]
        exact (integrable_pow_gaussianReal_std m).const_mul _
    have hpow : (fun x : ℝ ↦ x ^ (m + 2)) = fun x : ℝ ↦ x * x ^ (m + 1) := by
      ext x; ring
    rw [stdGaussianMoment_natCast, show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
      stdGaussianMoment_natCast, hpow, hrec, hder, integral_const_mul]
    congr 1
    push_cast
    ring

@[simp, grind =]
theorem stdGaussianMoment_two : stdGaussianMoment 2 = 1 := by
  simpa using stdGaussianMoment_eq_mul_sub_two (k := 2) (by omega)

/-- Variance scaling of centered univariate Gaussian moments: for $v \ge 0$ and $k \in \mathbb{N}$,
$\int x^k \, d\gamma_{0, v}(x) = a(k) \, (\sqrt{v})^k$. -/
theorem integral_pow_gaussianReal_zero {v : ℝ} (hv : 0 ≤ v) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(gaussianReal 0 ⟨v, hv⟩) = stdGaussianMoment k * Real.sqrt v ^ k := by
  have hmap : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 ⟨v, hv⟩ := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · exact Subtype.ext (by simp [Real.sq_sqrt hv])
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, stdGaussianMoment_natCast, mul_comm]

/-- Inductive univariate Gaussian peel-off matching: if $f(N, 0) = M(N) + O_N(H + 1)$ with
$M = O_N(H)$, $V(N) = v / N$ ($v \ge 0$) for $N \ge 1$, and
$f(N, k) = (k - 1) V(N) f(N, k - 2) + O_N(k + H + 1)$ for all $k \ge 1$, then for every
$k \in \mathbb{N}$ both $f(N, k) = O_N(k + H)$ and
$f(N, k) = a(k) (\sqrt{V(N)})^k M(N) + O_N(k + H + 1)$. -/
theorem univar_moment_approx_of_recurse {f : ℕ → ℤ → ℝ} {H : ℝ} {M : ℕ → ℝ}
    (hM : isOrderNO H M) (hf0 : isOrderNO (H + 1) (fun N ↦ f N 0 - M N))
    {v : ℝ} (hv : 0 ≤ v) {V : ℕ → ℝ} (hV : ∀ N, 1 ≤ N → V N = v / (N : ℝ))
    (hrec : ∀ k : ℤ, 1 ≤ k →
      isOrderNO ((k : ℝ) + H + 1) (fun N ↦ f N k - ((k - 1 : ℤ) : ℝ) * V N * f N (k - 2)))
    (k : ℕ) :
    isOrderNO ((k : ℝ) + H) (fun N ↦ f N k) ∧
      isOrderNO ((k : ℝ) + H + 1)
        (fun N ↦ f N k - stdGaussianMoment k * Real.sqrt (V N) ^ k * M N) := by
  have hV_ord : isOrderNO 2 V :=
    (isOrderNO_congr fun N hN ↦ by rw [hV N hN, div_eq_mul_one_div]).mpr
      (isOrderNO_const_mul v isOrderNO_inv_nat)
  have happrox : ∀ n : ℕ, isOrderNO ((n : ℝ) + H + 1)
      (fun N ↦ f N n - stdGaussianMoment n * Real.sqrt (V N) ^ n * M N) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 =>
        simpa using hf0
      | 1 =>
        simpa using hrec 1 le_rfl
      | m + 2 =>
        have hstep := hrec (m + 2 : ℕ) (by omega)
        have hih := isOrderNO_mul
          (isOrderNO_const_mul ((((m + 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) hV_ord) (ih m (by omega))
        rw [show (2 : ℝ) + ((m : ℝ) + H + 1) = ((m + 2 : ℕ) : ℝ) + H + 1 by push_cast; ring]
          at hih
        have hsum' : isOrderNO (((m + 2 : ℕ) : ℝ) + H + 1)
            (fun N ↦ (f N (m + 2 : ℕ) -
                ((((m + 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * V N *
                  f N (((m + 2 : ℕ) : ℤ) - 2)) +
              ((((m + 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * V N *
                (f N m - stdGaussianMoment m * Real.sqrt (V N) ^ m * M N)) :=
          isOrderNO_add hstep hih
        refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum'
        have hVN_nonneg : 0 ≤ V N := by rw [hV N hN]; positivity
        have hpow : V N * Real.sqrt (V N) ^ m = Real.sqrt (V N) ^ (m + 2) := by
          rw [pow_add, sq, Real.mul_self_sqrt hVN_nonneg]; ring
        have hmom := stdGaussianMoment_eq_mul_sub_two (k := ((m + 2 : ℕ) : ℤ)) (by omega)
        rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega] at hmom ⊢
        rw [hmom, ← hpow]
        ring
  have hk_approx := happrox k
  refine ⟨?_, hk_approx⟩
  have hsqrt_ord : isOrderNO (k : ℝ) (fun N ↦ Real.sqrt (V N) ^ k) := by
    refine (isOrderNO_congr fun N hN ↦ ?_).mpr
      (isOrderNO_const_mul (Real.sqrt v ^ k) (isOrderNO_inv_rpow k))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [hV N hN, Real.sqrt_div hv, div_pow, div_eq_mul_inv, Real.sqrt_eq_rpow (N : ℝ),
      ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) k, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_neg hN_pos.le]
    congr 2
    ring
  have hterm : isOrderNO ((k : ℝ) + H)
      (fun N ↦ stdGaussianMoment k * Real.sqrt (V N) ^ k * M N) := by
    simpa only [mul_assoc] using
      isOrderNO_const_mul (stdGaussianMoment k) (isOrderNO_mul hsqrt_ord hM)
  have hadd := isOrderNO_add (isOrderNO_mono (by linarith) hk_approx) hterm
  exact (isOrderNO_congr fun N _ ↦ by ring).mp hadd

/-- Integer-indexed univariate Gaussian peel-off matching: when $f(N, k) = 0$ for $k < 0$, the
order and Gaussian moment approximations hold for all $k \in \mathbb{Z}$. -/
theorem univar_moment_approx_of_recurse_int {f : ℕ → ℤ → ℝ}
    (hf_neg : ∀ N k, k < 0 → f N k = 0) {H : ℝ} {M : ℕ → ℝ}
    (hM : isOrderNO H M) (hf0 : isOrderNO (H + 1) (fun N ↦ f N 0 - M N))
    {v : ℝ} (hv : 0 ≤ v) {V : ℕ → ℝ} (hV : ∀ N, 1 ≤ N → V N = v / (N : ℝ))
    (hrec : ∀ k : ℤ, 1 ≤ k →
      isOrderNO ((k : ℝ) + H + 1) (fun N ↦ f N k - ((k - 1 : ℤ) : ℝ) * V N * f N (k - 2)))
    (k : ℤ) :
    isOrderNO ((k : ℝ) + H) (fun N ↦ f N k) ∧
      isOrderNO ((k : ℝ) + H + 1)
        (fun N ↦ f N k - stdGaussianMoment k * Real.sqrt (V N) ^ k.toNat * M N) := by
  rcases lt_or_ge k 0 with hk | hk
  · refine ⟨(isOrderNO_congr fun N _ ↦ hf_neg N k hk).mpr (isOrderNO_zero ((k : ℝ) + H)),
      (isOrderNO_congr fun N _ ↦ ?_).mpr (isOrderNO_zero ((k : ℝ) + H + 1))⟩
    simp [hf_neg N k hk, stdGaussianMoment_of_neg hk]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, by omega⟩
    simpa using univar_moment_approx_of_recurse hM hf0 hv hV hrec n

end UnivariateMoments

section BivariateMoments

/-- Joint moment of the centered bivariate Gaussian law $\mathcal{N}(0, S)$ extended by $0$ when
either exponent is negative: $0$ if $m_1 < 0 \lor m_2 < 0$, and
$\int x_0^{m_1} x_1^{m_2} \, d\gamma_{0, S}(x)$ for $m_1, m_2 \ge 0$. -/
noncomputable def bivarGaussianMoment (S : Matrix (Fin 2) (Fin 2) ℝ) (m : ℤ × ℤ) : ℝ :=
  if m.1 < 0 ∨ m.2 < 0 then 0
  else ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ m.1.toNat * x 1 ^ m.2.toNat
    ∂(multivariateGaussian 0 S)

theorem bivarGaussianMoment_def (S : Matrix (Fin 2) (Fin 2) ℝ) (m : ℤ × ℤ) :
    bivarGaussianMoment S m =
      if m.1 < 0 ∨ m.2 < 0 then 0
      else ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ m.1.toNat * x 1 ^ m.2.toNat
        ∂(multivariateGaussian 0 S) := rfl

@[simp, grind =]
theorem bivarGaussianMoment_of_neg_left {S : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℤ} (ha : a < 0) :
    bivarGaussianMoment S (a, b) = 0 := by
  simp [bivarGaussianMoment_def, ha]

@[simp, grind =]
theorem bivarGaussianMoment_of_neg_right {S : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℤ} (hb : b < 0) :
    bivarGaussianMoment S (a, b) = 0 := by
  simp [bivarGaussianMoment_def, hb]

/-- On nonnegative integer casts, `bivarGaussianMoment S (a, b)` is
$\int x_0^a x_1^b \, d\gamma_{0, S}(x)$. -/
theorem bivarGaussianMoment_natCast (S : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℕ) :
    bivarGaussianMoment S (a, b) =
      ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ a * x 1 ^ b ∂(multivariateGaussian 0 S) := by
  simp [bivarGaussianMoment_def]

@[simp, grind =]
theorem bivarGaussianMoment_zero_zero (S : Matrix (Fin 2) (Fin 2) ℝ) :
    bivarGaussianMoment S (0, 0) = 1 := by
  simp [bivarGaussianMoment_def]

@[simp, grind =]
theorem bivarGaussianMoment_one_zero (S : Matrix (Fin 2) (Fin 2) ℝ) :
    bivarGaussianMoment S (1, 0) = 0 := by
  simp [bivarGaussianMoment_def]

@[simp, grind =]
theorem bivarGaussianMoment_zero_one (S : Matrix (Fin 2) (Fin 2) ℝ) :
    bivarGaussianMoment S (0, 1) = 0 := by
  simp [bivarGaussianMoment_def]

private def natSumIdx : ℕ ⊕ ℕ → Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private lemma prod_natSumIdx_disjSum (t₁ t₂ : Finset ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∏ u ∈ t₁.disjSum t₂, x (natSumIdx u)) = x 0 ^ #t₁ * x 1 ^ #t₂ := by
  rw [Finset.prod_disjSum]
  simp [natSumIdx]

private lemma bivarGaussianMoment_card_eq_sum_isPairing {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (t₁ t₂ : Finset ℕ) :
    bivarGaussianMoment S (#t₁, #t₂) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (t₁.disjSum t₂) ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun u v ↦ S (natSumIdx u) (natSumIdx v)) B := by
  rw [bivarGaussianMoment_natCast]
  have hlhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ #t₁ * x 1 ^ #t₂) =
      fun x ↦ ∏ u ∈ t₁.disjSum t₂, x (natSumIdx u) := by
    ext x; exact (prod_natSumIdx_disjSum t₁ t₂ x).symm
  rw [hlhs, integral_prod_eval_multivariateGaussian_zero hS]

private lemma disjSum_erase_inl (t₁ t₂ : Finset ℕ) (x : ℕ) :
    (t₁.disjSum t₂).erase (Sum.inl x) = (t₁.erase x).disjSum t₂ := by
  ext (a | b) <;> simp

private lemma disjSum_erase_inr (t₁ t₂ : Finset ℕ) (y : ℕ) :
    (t₁.disjSum t₂).erase (Sum.inr y) = t₁.disjSum (t₂.erase y) := by
  ext (a | b) <;> simp

/-- Odd total-degree moments of a centered bivariate Gaussian vanish. -/
theorem bivarGaussianMoment_of_odd {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {a b : ℕ} (hab : Odd (a + b)) :
    bivarGaussianMoment S (a, b) = 0 := by
  rw [bivarGaussianMoment_natCast]
  have hlhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ a * x 1 ^ b) =
      fun x ↦ ∏ u ∈ (range a).disjSum (range b), x (natSumIdx u) := by
    ext x; simpa using (prod_natSumIdx_disjSum (range a) (range b) x).symm
  have hcard : Odd #((range a).disjSum (range b)) := by simpa using hab
  rw [hlhs, integral_prod_eval_multivariateGaussian_zero_of_odd hS hcard]

/-- First bivariate Gaussian Wick / Stein recursion: for positive-semidefinite $S$, $a \ge 1$, and
$b \ge 0$,
$\mathbb{E}[g_0^a g_1^b] = (a - 1) S_{0,0} \mathbb{E}[g_0^{a-2} g_1^b]
  + b S_{0,1} \mathbb{E}[g_0^{a-1} g_1^{b-1}]$. -/
theorem bivarGaussianMoment_recurse_left {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {a b : ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    bivarGaussianMoment S (a, b) =
      ((a - 1 : ℤ) : ℝ) * S 0 0 * bivarGaussianMoment S (a - 2, b) +
        (b : ℝ) * S 0 1 * bivarGaussianMoment S (a - 1, b - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = (m + 1 : ℕ) := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = n := ⟨b.toNat, by omega⟩
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let t₁ := range (m + 1)
  let t₂ := range n
  let K : ℕ ⊕ ℕ → ℕ ⊕ ℕ → ℝ := fun u v ↦ S (natSumIdx u) (natSumIdx v)
  have hK_symm : ∀ u v, K u v = K v u := fun u v ↦ hSymm.apply _ _
  have hx₀ : (Sum.inl 0 : ℕ ⊕ ℕ) ∈ t₁.disjSum t₂ := by simp [t₁]
  have hcard₁ : #t₁ = m + 1 := card_range (m + 1)
  have hcard₂ : #t₂ = n := card_range n
  rw [← hcard₁, ← hcard₂, bivarGaussianMoment_card_eq_sum_isPairing hS t₁ t₂,
    Finpartition.sum_filter_isPairing_eq_sum_erase hx₀ (pairBlockWeight K)]
  have hsplit := Finset.sum_disjSum (t₁.erase 0) t₂
    (fun y ↦ pairBlockWeight K {Sum.inl 0, y} *
      ∑ Q ∈ Finset.univ.filter
        (fun Q : Finpartition (((t₁.disjSum t₂).erase (Sum.inl 0)).erase y) ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, pairBlockWeight K B)
  have her0 : (t₁.disjSum t₂).erase (Sum.inl 0) = (t₁.erase 0).disjSum t₂ :=
    disjSum_erase_inl t₁ t₂ 0
  rw [sum_congr her0 (fun _ _ ↦ rfl), hsplit, hcard₁, hcard₂]
  refine congrArg₂ (· + ·) ?_ ?_
  · rcases eq_zero_or_pos m with rfl | hm
    · have hemp : t₁.erase 0 = ∅ := by ext k; simp [t₁]
      rw [hemp]; simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hterm : ∀ i ∈ t₁.erase 0,
          pairBlockWeight K {Sum.inl 0, Sum.inl i} *
            (∑ Q ∈ Finset.univ.filter
              (fun Q : Finpartition (((t₁.disjSum t₂).erase (Sum.inl 0)).erase (Sum.inl i)) ↦
                Q.IsPairing),
              ∏ B ∈ Q.parts, pairBlockWeight K B) =
            S 0 0 * bivarGaussianMoment S (m', n) := by
        intro i hi
        have hne : (Sum.inl 0 : ℕ ⊕ ℕ) ≠ Sum.inl i :=
          fun h ↦ (mem_erase.mp hi).1 (Sum.inl.inj h).symm
        have hK0 : K (Sum.inl 0) (Sum.inl i) = S 0 0 := rfl
        have hset : ((t₁.disjSum t₂).erase (Sum.inl 0)).erase (Sum.inl i) =
            ((t₁.erase 0).erase i).disjSum t₂ := by
          rw [disjSum_erase_inl, disjSum_erase_inl]
        have hc_er : #((t₁.erase 0).erase i) = m' := by
          rw [card_erase_of_mem hi, card_erase_of_mem (by simp [t₁]), hcard₁]; omega
        rw [pairBlockWeight_pair hne (hK_symm _ _), hK0, hset,
          ← bivarGaussianMoment_card_eq_sum_isPairing hS ((t₁.erase 0).erase i) t₂, hc_er, hcard₂]
      rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (by simp [t₁]), hcard₁,
        nsmul_eq_mul, show (((m' + 1 + 1 : ℕ) : ℤ) - 2) = (m' : ℤ) by omega]
      push_cast; ring
  · rcases eq_zero_or_pos n with rfl | hn
    · have hemp : t₂ = ∅ := by simp [t₂]
      rw [hemp]; simp
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hterm : ∀ j ∈ t₂,
          pairBlockWeight K {Sum.inl 0, Sum.inr j} *
            (∑ Q ∈ Finset.univ.filter
              (fun Q : Finpartition (((t₁.disjSum t₂).erase (Sum.inl 0)).erase (Sum.inr j)) ↦
                Q.IsPairing),
              ∏ B ∈ Q.parts, pairBlockWeight K B) =
            S 0 1 * bivarGaussianMoment S (m, n') := by
        intro j hj
        have hne : (Sum.inl 0 : ℕ ⊕ ℕ) ≠ Sum.inr j := by simp
        have hK0 : K (Sum.inl 0) (Sum.inr j) = S 0 1 := rfl
        have hset : ((t₁.disjSum t₂).erase (Sum.inl 0)).erase (Sum.inr j) =
            (t₁.erase 0).disjSum (t₂.erase j) := by
          rw [disjSum_erase_inl, disjSum_erase_inr]
        have hc1 : #(t₁.erase 0) = m := by
          rw [card_erase_of_mem (by simp [t₁]), hcard₁]; omega
        have hc2 : #(t₂.erase j) = n' := by
          rw [card_erase_of_mem hj, hcard₂]; omega
        rw [pairBlockWeight_pair hne (hK_symm _ _), hK0, hset,
          ← bivarGaussianMoment_card_eq_sum_isPairing hS (t₁.erase 0) (t₂.erase j), hc1, hc2]
      rw [sum_congr rfl hterm, sum_const, hcard₂, nsmul_eq_mul,
        show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
        show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by omega]
      push_cast; ring

private lemma bivarGaussianMoment_submatrix_swap {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (hS' : (S.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)).PosSemidef)
    (a b : ℤ) :
    bivarGaussianMoment (S.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) (b, a) =
      bivarGaussianMoment S (a, b) := by
  by_cases hab : a < 0 ∨ b < 0
  · rcases hab with ha | hb
    · simp [ha]
    · simp [hb]
  · push Not at hab
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m := ⟨a.toNat, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = n := ⟨b.toNat, by omega⟩
    have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
    have hSymm' : (S.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp hS'.isHermitian
    have hm : #(range m) = m := card_range m
    have hn : #(range n) = n := card_range n
    rw [← hm, ← hn, bivarGaussianMoment_card_eq_sum_isPairing hS' (range n) (range m),
      bivarGaussianMoment_card_eq_sum_isPairing hS (range m) (range n)]
    let e : ((range n).disjSum (range m)) ≃ ((range m).disjSum (range n)) :=
      { toFun u := ⟨Equiv.sumComm ℕ ℕ u.1, by rcases u with ⟨_ | _, hu⟩ <;> simpa using hu⟩
        invFun v := ⟨Equiv.sumComm ℕ ℕ v.1, by rcases v with ⟨_ | _, hv⟩ <;> simpa using hv⟩
        left_inv u := by ext1; simp
        right_inv v := by ext1; simp }
    refine sum_isPairing_pairBlockWeight_equiv e (fun _ _ ↦ hSymm'.apply _ _)
      (fun _ _ ↦ hSymm.apply _ _) fun u v _ ↦ ?_
    rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp [e, natSumIdx]

/-- Second bivariate Gaussian Wick / Stein recursion: for positive-semidefinite $S$, $a \ge 0$, and
$b \ge 1$,
$\mathbb{E}[g_0^a g_1^b] = a S_{0,1} \mathbb{E}[g_0^{a-1} g_1^{b-1}]
  + (b - 1) S_{1,1} \mathbb{E}[g_0^a g_1^{b-2}]$. -/
theorem bivarGaussianMoment_recurse_right {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    bivarGaussianMoment S (a, b) =
      (a : ℝ) * S 0 1 * bivarGaussianMoment S (a - 1, b - 1) +
        ((b - 1 : ℤ) : ℝ) * S 1 1 * bivarGaussianMoment S (a, b - 2) := by
  let S' : Matrix (Fin 2) (Fin 2) ℝ := S.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)
  have hS' : S'.PosSemidef := hS.submatrix (Equiv.swap 0 1)
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [← bivarGaussianMoment_submatrix_swap hS hS' a b,
    bivarGaussianMoment_recurse_left hS' hb ha,
    bivarGaussianMoment_submatrix_swap hS hS' a (b - 2),
    bivarGaussianMoment_submatrix_swap hS hS' (a - 1) (b - 1)]
  have h00 : S' 0 0 = S 1 1 := by simp [S']
  have h01 : S' 0 1 = S 0 1 := by simp [S', hSymm.apply 1 0]
  rw [h00, h01, add_comm]

/-- Second raw moment $\mathbb{E}[g_0^2] = S_{0,0}$ for positive-semidefinite $S$. -/
theorem bivarGaussianMoment_two_zero {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    bivarGaussianMoment S (2, 0) = S 0 0 := by
  simpa using bivarGaussianMoment_recurse_left hS (a := 2) (b := 0) (by omega) le_rfl

/-- Second raw moment $\mathbb{E}[g_1^2] = S_{1,1}$ for positive-semidefinite $S$. -/
theorem bivarGaussianMoment_zero_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    bivarGaussianMoment S (0, 2) = S 1 1 := by
  simpa using bivarGaussianMoment_recurse_right hS (a := 0) (b := 2) le_rfl (by omega)

/-- Cross moment $\mathbb{E}[g_0 g_1] = S_{0,1}$ for positive-semidefinite $S$. -/
theorem bivarGaussianMoment_one_one {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    bivarGaussianMoment S (1, 1) = S 0 1 := by
  simpa using bivarGaussianMoment_recurse_left hS (a := 1) (b := 1) le_rfl (by omega)

/-- Even-degree scaling of centered bivariate Gaussian moments: if $a + b = 2r$ and $c \ge 0$,
then `bivarGaussianMoment (c • S) (a, b) = c ^ r * bivarGaussianMoment S (a, b)`. -/
theorem bivarGaussianMoment_smul_of_even {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) {a b r : ℕ} (hab : a + b = 2 * r) :
    bivarGaussianMoment (c • S) (a, b) = c ^ r * bivarGaussianMoment S (a, b) := by
  have hcS : (c • S).PosSemidef := hS.smul hc
  have ha : #(range a) = a := card_range a
  have hb : #(range b) = b := card_range b
  rw [← ha, ← hb, bivarGaussianMoment_card_eq_sum_isPairing hcS (range a) (range b),
    bivarGaussianMoment_card_eq_sum_isPairing hS (range a) (range b), mul_sum]
  refine sum_congr rfl fun P hP ↦ ?_
  have hcard_parts : #P.parts = r := by
    have h2 := (mem_filter.mp hP).2.card_eq_two_mul
    rw [card_disjSum, card_range, card_range] at h2
    omega
  have hweight : ∀ B ∈ P.parts,
      pairBlockWeight (fun u v ↦ (c • S) (natSumIdx u) (natSumIdx v)) B =
        c * pairBlockWeight (fun u v ↦ S (natSumIdx u) (natSumIdx v)) B := by
    intro B _
    rw [pairBlockWeight_def, pairBlockWeight_def]
    simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [prod_congr rfl hweight, prod_mul_distrib, prod_const, hcard_parts]

/-- Uniform $N^{-(a+b)/2}$ bound on bivariate Gaussian moments with covariance $(1 / N) \cdot S$
for every $N \ge 1$ and all $a, b \in \mathbb{N}$. -/
theorem abs_bivarGaussianMoment_one_div_smul_le {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a b : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |bivarGaussianMoment ((1 / (N : ℝ)) • S) (a, b)| ≤
      |bivarGaussianMoment S (a, b)| * (N : ℝ) ^ (-(a + b : ℝ) / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rcases Nat.even_or_odd (a + b) with ⟨r, hr⟩ | hodd
  · have h2r : a + b = 2 * r := by omega
    rw [bivarGaussianMoment_smul_of_even hS (by positivity) h2r, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 / (N : ℝ)) ^ r), mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
    have hexp : -(a + b : ℝ) / 2 = -(r : ℝ) := by
      have : (a : ℝ) + b = 2 * (r : ℝ) := by exact_mod_cast h2r
      linarith
    rw [hexp, Real.rpow_neg hN_pos.le, Real.rpow_natCast, one_div, inv_pow]
  · have hcS : ((1 / (N : ℝ)) • S).PosSemidef := hS.smul (by positivity)
    rw [bivarGaussianMoment_of_odd hcS hodd, bivarGaussianMoment_of_odd hS hodd]
    simp

/-- For any positive-semidefinite $S$ and $a, b \in \mathbb{N}$, the scaled bivariate Gaussian
moment $N \mapsto \mathbb{E}_{\mathcal{N}(0, N^{-1} S)}[g_0^a g_1^b]$ has order $O_N(a + b)$. -/
theorem isOrderNO_bivarGaussianMoment_one_div_smul {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a b : ℕ) :
    isOrderNO (a + b : ℝ) (fun N ↦ bivarGaussianMoment ((1 / (N : ℝ)) • S) (a, b)) :=
  ⟨|bivarGaussianMoment S (a, b)|, abs_nonneg _,
    fun _ hN ↦ abs_bivarGaussianMoment_one_div_smul_le hS a b hN⟩

end BivariateMoments

/-! ### 3. Resolution of Coupled Cavity Moment Recursions -/

section RecurseCondition

/-- Solved $(2, 0)$ variance coefficient
$C(2, 0)(N) = \frac{\alpha_2(N) + \alpha_0(N)\beta_1(N)}{1 - \alpha_0(N)\beta_0(N)}$. -/
noncomputable def recurseC20 (α₀ α₂ β₀ β₁ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (α₂ N + α₀ N * β₁ N) / (1 - α₀ N * β₀ N)

theorem recurseC20_def (α₀ α₂ β₀ β₁ : ℕ → ℝ) (N : ℕ) :
    recurseC20 α₀ α₂ β₀ β₁ N = (α₂ N + α₀ N * β₁ N) / (1 - α₀ N * β₀ N) := rfl

/-- Solved $(0, 2)$ variance coefficient
$C(0, 2)(N) = \frac{\beta_2(N) + \beta_0(N)\alpha_1(N)}{1 - \alpha_0(N)\beta_0(N)}$. -/
noncomputable def recurseC02 (α₀ α₁ β₀ β₂ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (β₂ N + β₀ N * α₁ N) / (1 - α₀ N * β₀ N)

theorem recurseC02_def (α₀ α₁ β₀ β₂ : ℕ → ℝ) (N : ℕ) :
    recurseC02 α₀ α₁ β₀ β₂ N = (β₂ N + β₀ N * α₁ N) / (1 - α₀ N * β₀ N) := rfl

/-- Solved $(1, 1)$ covariance coefficient
$C(1, 1)(N) = \frac{\alpha_1(N) + \alpha_0(N)\beta_2(N)}{1 - \alpha_0(N)\beta_0(N)}$. -/
noncomputable def recurseC11 (α₀ α₁ β₀ β₂ : ℕ → ℝ) (N : ℕ) : ℝ :=
  (α₁ N + α₀ N * β₂ N) / (1 - α₀ N * β₀ N)

theorem recurseC11_def (α₀ α₁ β₀ β₂ : ℕ → ℝ) (N : ℕ) :
    recurseC11 α₀ α₁ β₀ β₂ N = (α₁ N + α₀ N * β₂ N) / (1 - α₀ N * β₀ N) := rfl

/-- Elimination of the mixed-shift terms $f(h - 1, h' + 1)$ and $f(h + 1, h' - 1)$ from a pair of
coupled cavity recursions satisfying the consistency identity
$\alpha_1 + \alpha_0 \beta_2 = \beta_1 + \beta_0 \alpha_2$, yielding both decoupled bivariate
Gaussian Wick recursions with coefficients `recurseC20`, `recurseC02`, and `recurseC11`
(without needing any vanishing assumption on negative indices since every negative-index term
carries a zero prefactor). -/
theorem lem_recurse_condition {f : ℕ → ℤ × ℤ → ℝ} {H : ℝ}
    {α₀ α₁ α₂ β₀ β₁ β₂ : ℕ → ℝ}
    (hbdd : ∃ B ≥ 0, ∀ N, 1 ≤ N → |α₀ N| ≤ B ∧ |β₀ N| ≤ B)
    (hden : ∃ c₀ > 0, ∀ N, 1 ≤ N → c₀ ≤ |1 - α₀ N * β₀ N|)
    (hcons : ∀ N, 1 ≤ N → α₁ N + α₀ N * β₂ N = β₁ N + β₀ N * α₂ N)
    (hrec1 : ∀ h h' : ℤ, 1 ≤ h → 0 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') - (α₂ N * ((h - 1 : ℤ) : ℝ) * f N (h - 2, h') +
          α₁ N * (h' : ℝ) * f N (h - 1, h' - 1) + α₀ N * f N (h - 1, h' + 1))))
    (hrec2 : ∀ h h' : ℤ, 0 ≤ h → 1 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') - (β₂ N * ((h' - 1 : ℤ) : ℝ) * f N (h, h' - 2) +
          β₁ N * (h : ℝ) * f N (h - 1, h' - 1) + β₀ N * f N (h + 1, h' - 1)))) :
    (∀ h h' : ℤ, 1 ≤ h → 0 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          (((h - 1 : ℤ) : ℝ) * recurseC20 α₀ α₂ β₀ β₁ N * f N (h - 2, h') +
            (h' : ℝ) * recurseC11 α₀ α₁ β₀ β₂ N * f N (h - 1, h' - 1)))) ∧
      (∀ h h' : ℤ, 0 ≤ h → 1 ≤ h' →
        isOrderNO ((h + h' : ℝ) + H + 1)
          (fun N ↦ f N (h, h') -
            (((h' - 1 : ℤ) : ℝ) * recurseC02 α₀ α₁ β₀ β₂ N * f N (h, h' - 2) +
              (h : ℝ) * recurseC11 α₀ α₁ β₀ β₂ N * f N (h - 1, h' - 1)))) := by
  obtain ⟨B, hB, hαβ⟩ := hbdd
  obtain ⟨c₀, hc₀, hden_ge⟩ := hden
  refine ⟨fun h h' hh hh' ↦ ?_, fun h h' hh hh' ↦ ?_⟩
  · have hE1 := hrec1 h h' hh hh'
    have hE2 := hrec2 (h - 1) (h' + 1) (by omega) (by omega)
    rw [show (((h - 1 : ℤ) : ℝ) + ((h' + 1 : ℤ) : ℝ) + H + 1) = (h + h' : ℝ) + H + 1 by
      push_cast; ring] at hE2
    have hαE2 : isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ α₀ N * (f N (h - 1, h' + 1) -
          (β₂ N * ((h' + 1 - 1 : ℤ) : ℝ) * f N (h - 1, h' + 1 - 2) +
            β₁ N * ((h - 1 : ℤ) : ℝ) * f N (h - 1 - 1, h' + 1 - 1) +
            β₀ N * f N (h - 1 + 1, h' + 1 - 1)))) := by
      simpa only [mul_comm (α₀ _)] using
        isOrderNO_mul_bdd hE2 ⟨B, hB, fun N hN ↦ (hαβ N hN).1⟩
    have hcomb := isOrderNO_div_of_abs_ge (isOrderNO_add hE1 hαE2) ⟨c₀, hc₀, hden_ge⟩
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hcomb
    have hne : 1 - α₀ N * β₀ N ≠ 0 := fun h0 ↦ by
      have := hden_ge N hN; rw [h0, abs_zero] at this; linarith
    rw [show h' + 1 - 1 = h' by omega, show h' + 1 - 2 = h' - 1 by omega,
      show h - 1 - 1 = h - 2 by omega, show h - 1 + 1 = h by omega,
      recurseC20_def, recurseC11_def, div_eq_iff hne]
    have h1 := div_mul_cancel₀ (α₂ N + α₀ N * β₁ N) hne
    have h2 := div_mul_cancel₀ (α₁ N + α₀ N * β₂ N) hne
    linear_combination ((h - 1 : ℤ) : ℝ) * f N (h - 2, h') * h1 +
      (h' : ℝ) * f N (h - 1, h' - 1) * h2
  · have hE2 := hrec2 h h' hh hh'
    have hE1 := hrec1 (h + 1) (h' - 1) (by omega) (by omega)
    rw [show (((h + 1 : ℤ) : ℝ) + ((h' - 1 : ℤ) : ℝ) + H + 1) = (h + h' : ℝ) + H + 1 by
      push_cast; ring] at hE1
    have hβE1 : isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ β₀ N * (f N (h + 1, h' - 1) -
          (α₂ N * ((h + 1 - 1 : ℤ) : ℝ) * f N (h + 1 - 2, h' - 1) +
            α₁ N * ((h' - 1 : ℤ) : ℝ) * f N (h + 1 - 1, h' - 1 - 1) +
            α₀ N * f N (h + 1 - 1, h' - 1 + 1)))) := by
      simpa only [mul_comm (β₀ _)] using
        isOrderNO_mul_bdd hE1 ⟨B, hB, fun N hN ↦ (hαβ N hN).2⟩
    have hcomb := isOrderNO_div_of_abs_ge (isOrderNO_add hE2 hβE1) ⟨c₀, hc₀, hden_ge⟩
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hcomb
    have hne : 1 - α₀ N * β₀ N ≠ 0 := fun h0 ↦ by
      have := hden_ge N hN; rw [h0, abs_zero] at this; linarith
    have hc := hcons N hN
    rw [show h + 1 - 1 = h by omega, show h + 1 - 2 = h - 1 by omega,
      show h' - 1 - 1 = h' - 2 by omega, show h' - 1 + 1 = h' by omega,
      recurseC02_def, recurseC11_def, hc, div_eq_iff hne]
    have h1 := div_mul_cancel₀ (β₂ N + β₀ N * α₁ N) hne
    have h2 := div_mul_cancel₀ (β₁ N + β₀ N * α₂ N) hne
    linear_combination ((h' - 1 : ℤ) : ℝ) * f N (h, h' - 2) * h1 +
      (h : ℝ) * f N (h - 1, h' - 1) * h2

end RecurseCondition

/-! ### 4. Inductive Bivariate Gaussian Moment Matching -/

section BivariateMatching

private lemma isOrderNO_mul_sub_div_nat {G : ℝ} {C A B : ℕ → ℝ} (c : ℝ)
    (hC : isOrderNO 3 (fun N ↦ C N - c / (N : ℝ)))
    (hA : isOrderNO G A) (hAB : isOrderNO (G + 1) (fun N ↦ A N - B N)) :
    isOrderNO (G + 3) (fun N ↦ C N * A N - c / (N : ℝ) * B N) := by
  have h1 : isOrderNO (G + 3) (fun N ↦ (C N - c / (N : ℝ)) * A N) := by
    rw [add_comm]; exact isOrderNO_mul hC hA
  have hcN : isOrderNO 2 (fun N : ℕ ↦ c / (N : ℝ)) :=
    (isOrderNO_congr fun N _ ↦ div_eq_mul_one_div c (N : ℝ)).mpr
      (isOrderNO_const_mul c isOrderNO_inv_nat)
  have h2 : isOrderNO (G + 3) (fun N ↦ c / (N : ℝ) * (A N - B N)) := by
    rw [show G + 3 = 2 + (G + 1) by ring]
    exact isOrderNO_mul hcN hAB
  exact (isOrderNO_congr fun N _ ↦ by ring).mp (isOrderNO_add h1 h2)

/-- Inductive bivariate Gaussian moment-matching theorem: if $f(N, (0, 0)) = M(N) + O_N(H + 1)$
with $M = O_N(H)$, $S$ is positive-semidefinite, $C_{20}(N) = S_{0,0}/N + O_N(3)$,
$C_{02}(N) = S_{1,1}/N + O_N(3)$, $C_{11}(N) = S_{0,1}/N + O_N(3)$, and $f$ satisfies both
solved bivariate Wick recursions, then for all $h, h' \in \mathbb{N}$:
1. $f(N, (h, h')) = O_N(h + h' + H)$, and
2. $f(N, (h, h')) = \mathbb{E}_{\mathcal{N}(0, N^{-1} S)}[g_0^h g_1^{h'}] M(N)
   + O_N(h + h' + H + 1)$. -/
theorem bivar_moment_approx_of_recurse {f : ℕ → ℤ × ℤ → ℝ} {H : ℝ} {M : ℕ → ℝ}
    (hM : isOrderNO H M) (hf0 : isOrderNO (H + 1) (fun N ↦ f N (0, 0) - M N))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {C20 C02 C11 : ℕ → ℝ}
    (hC20 : isOrderNO 3 (fun N ↦ C20 N - S 0 0 / (N : ℝ)))
    (hC02 : isOrderNO 3 (fun N ↦ C02 N - S 1 1 / (N : ℝ)))
    (hC11 : isOrderNO 3 (fun N ↦ C11 N - S 0 1 / (N : ℝ)))
    (hrec1 : ∀ h h' : ℤ, 1 ≤ h → 0 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          (((h - 1 : ℤ) : ℝ) * C20 N * f N (h - 2, h') +
            (h' : ℝ) * C11 N * f N (h - 1, h' - 1))))
    (hrec2 : ∀ h h' : ℤ, 0 ≤ h → 1 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          (((h' - 1 : ℤ) : ℝ) * C02 N * f N (h, h' - 2) +
            (h : ℝ) * C11 N * f N (h - 1, h' - 1))))
    (h h' : ℕ) :
    isOrderNO ((h + h' : ℝ) + H) (fun N ↦ f N (h, h')) ∧
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          bivarGaussianMoment ((1 / (N : ℝ)) • S) (h, h') * M N) := by
  have hbnd_of_approx : ∀ a b : ℕ,
      isOrderNO ((a + b : ℝ) + H + 1)
        (fun N ↦ f N (a, b) - bivarGaussianMoment ((1 / (N : ℝ)) • S) (a, b) * M N) →
      isOrderNO ((a + b : ℝ) + H) (fun N ↦ f N (a, b)) := by
    intro a b hab
    have hgm := isOrderNO_mul (isOrderNO_bivarGaussianMoment_one_div_smul hS a b) hM
    exact (isOrderNO_congr fun _ _ ↦ by ring).mp
      (isOrderNO_add (isOrderNO_mono (by linarith) hab) hgm)
  have hmain : ∀ s : ℕ, ∀ a b : ℕ, a + b = s →
      isOrderNO ((a + b : ℝ) + H + 1)
        (fun N ↦ f N (a, b) - bivarGaussianMoment ((1 / (N : ℝ)) • S) (a, b) * M N) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b hs
      match a, b with
      | 0, 0 =>
        simpa using hf0
      | 0, b' + 1 =>
        have hstep := hrec2 (0 : ℕ) (b' + 1 : ℕ) (by omega) (by omega)
        have hB : isOrderNO (((0 : ℕ) + (b' + 1 : ℕ) : ℝ) + H + 1)
            (fun N ↦ (b' : ℝ) * (C02 N * f N (0, (b' : ℤ) - 1) -
              S 1 1 / (N : ℝ) *
                (bivarGaussianMoment ((1 / (N : ℝ)) • S) (0, (b' : ℤ) - 1) * M N))) := by
          cases b' with
          | zero => exact (isOrderNO_congr fun _ _ ↦ by simp).mpr (isOrderNO_zero _)
          | succ b'' =>
            have hih := ih (0 + b'') (by omega) 0 b'' rfl
            have hbnd := hbnd_of_approx 0 b'' hih
            have htel := isOrderNO_const_mul ((b'' + 1 : ℕ) : ℝ)
              (isOrderNO_mul_sub_div_nat (S 1 1) hC02 hbnd hih)
            rw [show ((0 : ℕ) + (b'' : ℕ) : ℝ) + H + 3 =
              ((0 : ℕ) + (b'' + 1 + 1 : ℕ) : ℝ) + H + 1 by push_cast; ring] at htel
            exact (isOrderNO_congr fun _ _ ↦ by
              rw [show ((b'' + 1 : ℕ) : ℤ) - 1 = (b'' : ℤ) by omega]; rfl).mpr htel
        refine (isOrderNO_congr fun N _ ↦ ?_).mp (isOrderNO_add hstep hB)
        have hcS : ((1 / (N : ℝ)) • S).PosSemidef := hS.smul (by positivity)
        have hwick := bivarGaussianMoment_recurse_right hcS (a := (0 : ℕ)) (b := (b' + 1 : ℕ))
          (by omega) (by omega)
        rw [Nat.cast_zero] at hwick hstep ⊢
        rw [hwick, show (((b' + 1 : ℕ) : ℤ) - 1) = (b' : ℤ) by omega,
          show (((b' + 1 : ℕ) : ℤ) - 2) = (b' : ℤ) - 1 by omega]
        simp only [Int.cast_zero, Int.cast_natCast, Matrix.smul_apply, smul_eq_mul,
          div_eq_mul_inv, one_mul]
        ring
      | a' + 1, b =>
        have hstep := hrec1 (a' + 1 : ℕ) b (by omega) (by omega)
        have hP1 : isOrderNO (((a' + 1 : ℕ) + (b : ℕ) : ℝ) + H + 1)
            (fun N ↦ (a' : ℝ) * (C20 N * f N ((a' : ℤ) - 1, b) -
              S 0 0 / (N : ℝ) *
                (bivarGaussianMoment ((1 / (N : ℝ)) • S) ((a' : ℤ) - 1, b) * M N))) := by
          cases a' with
          | zero => exact (isOrderNO_congr fun _ _ ↦ by simp).mpr (isOrderNO_zero _)
          | succ a'' =>
            have hih := ih (a'' + b) (by omega) a'' b rfl
            have hbnd := hbnd_of_approx a'' b hih
            have htel := isOrderNO_const_mul ((a'' + 1 : ℕ) : ℝ)
              (isOrderNO_mul_sub_div_nat (S 0 0) hC20 hbnd hih)
            rw [show ((a'' : ℕ) + (b : ℕ) : ℝ) + H + 3 =
              ((a'' + 1 + 1 : ℕ) + (b : ℕ) : ℝ) + H + 1 by push_cast; ring] at htel
            exact (isOrderNO_congr fun _ _ ↦ by
              rw [show ((a'' + 1 : ℕ) : ℤ) - 1 = (a'' : ℤ) by omega]).mpr htel
        have hP2 : isOrderNO (((a' + 1 : ℕ) + (b : ℕ) : ℝ) + H + 1)
            (fun N ↦ (b : ℝ) * (C11 N * f N (a', (b : ℤ) - 1) -
              S 0 1 / (N : ℝ) *
                (bivarGaussianMoment ((1 / (N : ℝ)) • S) (a', (b : ℤ) - 1) * M N))) := by
          cases b with
          | zero => exact (isOrderNO_congr fun _ _ ↦ by simp).mpr (isOrderNO_zero _)
          | succ b' =>
            have hih := ih (a' + b') (by omega) a' b' rfl
            have hbnd := hbnd_of_approx a' b' hih
            have htel := isOrderNO_const_mul ((b' + 1 : ℕ) : ℝ)
              (isOrderNO_mul_sub_div_nat (S 0 1) hC11 hbnd hih)
            rw [show ((a' : ℕ) + (b' : ℕ) : ℝ) + H + 3 =
              ((a' + 1 : ℕ) + (b' + 1 : ℕ) : ℝ) + H + 1 by push_cast; ring] at htel
            exact (isOrderNO_congr fun _ _ ↦ by
              rw [show ((b' + 1 : ℕ) : ℤ) - 1 = (b' : ℤ) by omega]).mpr htel
        refine (isOrderNO_congr fun N _ ↦ ?_).mp (isOrderNO_add hstep (isOrderNO_add hP1 hP2))
        have hcS : ((1 / (N : ℝ)) • S).PosSemidef := hS.smul (by positivity)
        have hwick := bivarGaussianMoment_recurse_left hcS (a := (a' + 1 : ℕ)) (b := b)
          (by omega) (by omega)
        rw [hwick, show (((a' + 1 : ℕ) : ℤ) - 1) = (a' : ℤ) by omega,
          show (((a' + 1 : ℕ) : ℤ) - 2) = (a' : ℤ) - 1 by omega]
        simp only [Int.cast_natCast, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul]
        ring
  have happrox := hmain (h + h') h h' rfl
  exact ⟨hbnd_of_approx h h' happrox, happrox⟩

/-- Integer-indexed bivariate Gaussian moment-matching theorem: when $f(N, (h, h')) = 0$ whenever
$h < 0 \lor h' < 0$, both the order bound and the Gaussian moment approximation hold for all
$h, h' \in \mathbb{Z}$. -/
theorem bivar_moment_approx_of_recurse_int {f : ℕ → ℤ × ℤ → ℝ}
    (hf_neg : ∀ N h h', (h < 0 ∨ h' < 0) → f N (h, h') = 0)
    {H : ℝ} {M : ℕ → ℝ}
    (hM : isOrderNO H M) (hf0 : isOrderNO (H + 1) (fun N ↦ f N (0, 0) - M N))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {C20 C02 C11 : ℕ → ℝ}
    (hC20 : isOrderNO 3 (fun N ↦ C20 N - S 0 0 / (N : ℝ)))
    (hC02 : isOrderNO 3 (fun N ↦ C02 N - S 1 1 / (N : ℝ)))
    (hC11 : isOrderNO 3 (fun N ↦ C11 N - S 0 1 / (N : ℝ)))
    (hrec1 : ∀ h h' : ℤ, 1 ≤ h → 0 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          (((h - 1 : ℤ) : ℝ) * C20 N * f N (h - 2, h') +
            (h' : ℝ) * C11 N * f N (h - 1, h' - 1))))
    (hrec2 : ∀ h h' : ℤ, 0 ≤ h → 1 ≤ h' →
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          (((h' - 1 : ℤ) : ℝ) * C02 N * f N (h, h' - 2) +
            (h : ℝ) * C11 N * f N (h - 1, h' - 1))))
    (h h' : ℤ) :
    isOrderNO ((h + h' : ℝ) + H) (fun N ↦ f N (h, h')) ∧
      isOrderNO ((h + h' : ℝ) + H + 1)
        (fun N ↦ f N (h, h') -
          bivarGaussianMoment ((1 / (N : ℝ)) • S) (h, h') * M N) := by
  by_cases hneg : h < 0 ∨ h' < 0
  · refine ⟨(isOrderNO_congr fun N _ ↦ hf_neg N h h' hneg).mpr
        (isOrderNO_zero ((h + h' : ℝ) + H)),
      (isOrderNO_congr fun N _ ↦ ?_).mpr (isOrderNO_zero ((h + h' : ℝ) + H + 1))⟩
    have hf0' := hf_neg N h h' hneg
    rcases hneg with hh | hh'
    · simp [hf0', hh]
    · simp [hf0', hh']
  · push Not at hneg
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, h = a := ⟨h.toNat, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, h' = b := ⟨h'.toNat, by omega⟩
    simpa using bivar_moment_approx_of_recurse hM hf0 hS hC20 hC02 hC11 hrec1 hrec2 a b

end BivariateMatching

end Papers.arxiv_2312_15774
