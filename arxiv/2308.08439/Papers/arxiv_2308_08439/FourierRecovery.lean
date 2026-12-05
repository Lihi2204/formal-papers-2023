module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2308_08439.CharacteristicFunction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier $L^2$ Kernel Recovery for Two-Delay Dirac Operators

This module formalizes Section 3 Fourier $L^2((0, \pi))$ recovery of the characteristic kernels
$K^m(x)$ and $G^m(x)$ from the characteristic functions $\Delta_1^m$ and $\Delta_2^m$ in
`arXiv:2308.08439v1` (under standard Lean axioms).

## Main declarations

* **Integer-frequency evaluations of $\Theta_1^m, \dots, \Theta_4^m$ and Fourier coefficients**:
  `theta1_charFun_int`, `theta2_charFun_int`, `theta3_charFun_int`, `theta4_charFun_int`,
  `fourierCoeffOn_kernelK_eq`, `fourierCoeffOn_kernelG_eq`.
* **Fourier $L^2((0, \pi))$ convergence and spectral determination of kernels**:
  `tendsto_fourier_kernelK_L2`, `tendsto_fourier_kernelG_L2` (`\label{20j}`
  repaired), `kernels_ae_eq_of_charFun_eq`, `summable_sq_fourierCoeffOn_Icc`.
* **Source erratum witness for `\label{20j}`**:
  `eq_20j_transposed_theta_counterexample`, showing that the printed combination
  $\Theta_3^m(n) + i \Theta_4^m(n)$ in `\eqref{20j}` converges in $L^2((0, \pi))$ to
  $x \mapsto i\, G^m(\pi - x)$ (and to $i\, G^m(x)$ when $a_1 = \pi / 2$) rather than $G^m(x)$.

## Source correspondence

* Section 3 (`\label{sec3}`, lines 327–346 of `DiracTwoDelays.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

/-! ### 1. Support Vanishing and Integer-Frequency Identities for $\Theta_1^m, \dots, \Theta_4^m$ -/

private lemma notMem_Ioo_of_subset {s t : Set ℝ} (hst : s ⊆ t) {x : ℝ} (hx : x ∉ t) : x ∉ s :=
  fun h ↦ hx (hst h)

/-- Outside $(a_1 / 2, \pi - a_1 / 2)$, the total characteristic kernel `kernelK P Q a₁ a₂ m`
vanishes identically whenever $0 \le a_1 \le a_2$. -/
theorem kernelK_eq_zero_of_notMem_Ioo {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (m : Fin 2) {x : ℝ}
    (hx : x ∉ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    kernelK P Q a₁ a₂ m x = 0 := by
  have hx2 : x ∉ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
    notMem_Ioo_of_subset (Set.Ioo_subset_Ioo (by linarith) (by linarith)) hx
  have hx12 : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
    notMem_Ioo_of_subset
      (Set.Ioo_subset_Ioo (by linarith) (by linarith)) hx
  rw [kernelK_def, kernelK1_of_notMem P a₁ m hx, kernelK2_of_notMem Q a₂ hx2,
    kernelK12_of_notMem P Q a₁ a₂ m hx12, kernelK21_of_notMem P Q a₁ a₂ m hx12]
  simp

/-- Outside $(a_1 / 2, \pi - a_1 / 2)$, the complementary characteristic kernel
`kernelG P Q a₁ a₂ m` vanishes identically whenever $0 \le a_1 \le a_2$. -/
theorem kernelG_eq_zero_of_notMem_Ioo {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (m : Fin 2) {x : ℝ}
    (hx : x ∉ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)) :
    kernelG P Q a₁ a₂ m x = 0 := by
  have hx2 : x ∉ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
    notMem_Ioo_of_subset (Set.Ioo_subset_Ioo (by linarith) (by linarith)) hx
  have hx12 : x ∉ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
    notMem_Ioo_of_subset
      (Set.Ioo_subset_Ioo (by linarith) (by linarith)) hx
  rw [kernelG_def, kernelG1_of_notMem P a₁ m hx, kernelG2_of_notMem Q a₂ hx2,
    kernelG12_of_notMem P Q a₁ a₂ m hx12, kernelG21_of_notMem P Q a₁ a₂ m hx12]
  simp

private lemma integral_Ioo_half_eq_zero_pi {f : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hf0 : ∀ x, x ∉ Set.Ioo b (Real.pi - b) → f x = 0) (g : ℝ → ℂ) :
    (∫ x in b..(Real.pi - b), f x * g x) = ∫ x in (0 : ℝ)..Real.pi, f x * g x := by
  have hb_le : b ≤ Real.pi - b := by linarith
  have hsub : Set.Ioc b (Real.pi - b) ⊆ Set.Ioc 0 Real.pi :=
    Set.Ioc_subset_Ioc hb0 (by linarith)
  rw [intervalIntegral.integral_of_le hb_le, intervalIntegral.integral_of_le Real.pi_nonneg]
  have hind : (∫ x in Set.Ioc 0 Real.pi,
      (Set.Ioc b (Real.pi - b)).indicator (fun y ↦ f y * g y) x) =
      ∫ x in Set.Ioc b (Real.pi - b), f x * g x := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  rw [← hind]
  refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
  have hnull : ({b, Real.pi - b} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
    MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
  filter_upwards [hnull] with x _ _
  by_cases hmem : x ∈ Set.Ioc b (Real.pi - b)
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    have hnot : x ∉ Set.Ioo b (Real.pi - b) := fun h ↦ hmem (Set.Ioo_subset_Ioc_self h)
    simp [hf0 x hnot]

private lemma complex_cos_int_mul_pi (n : ℤ) :
    Complex.cos ((n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
  have h : ((n : ℂ) * (Real.pi : ℂ)) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
  push_cast
  ring

private lemma complex_sin_int_mul_pi (n : ℤ) :
    Complex.sin ((n : ℂ) * (Real.pi : ℂ)) = 0 := by
  have h : ((n : ℂ) * (Real.pi : ℂ)) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]

private lemma cos_int_mul_pi_sub_two_mul (n : ℤ) (x : ℝ) :
    Complex.cos ((n : ℂ) * ((Real.pi : ℂ) - 2 * (x : ℂ))) =
      (-1 : ℂ) ^ n * Complex.cos (2 * (n : ℂ) * (x : ℂ)) := by
  have harg : (n : ℂ) * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
      (n : ℂ) * (Real.pi : ℂ) - 2 * (n : ℂ) * (x : ℂ) := by ring
  rw [harg, Complex.cos_sub, complex_cos_int_mul_pi, complex_sin_int_mul_pi]
  ring

private lemma sin_int_mul_pi_sub_two_mul (n : ℤ) (x : ℝ) :
    Complex.sin ((n : ℂ) * ((Real.pi : ℂ) - 2 * (x : ℂ))) =
      -((-1 : ℂ) ^ n * Complex.sin (2 * (n : ℂ) * (x : ℂ))) := by
  have harg : (n : ℂ) * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
      (n : ℂ) * (Real.pi : ℂ) - 2 * (n : ℂ) * (x : ℂ) := by ring
  rw [harg, Complex.sin_sub, complex_cos_int_mul_pi, complex_sin_int_mul_pi]
  ring

private lemma neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-- At $n \in \mathbb{Z}$, $(-1)^n \Theta_1^m(n) = \int_0^\pi K^m(x)\cos(2nx)\,dx$. -/
theorem theta1_charFun_int {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    (-1 : ℂ) ^ n * theta1 (charFun P Q a₁ a₂ m 0) n =
      ∫ x in (0 : ℝ)..Real.pi, kernelK P Q a₁ a₂ m x * Complex.cos (2 * n * x) := by
  have hpi := Real.pi_pos
  have heq : charFun P Q a₁ a₂ m 0 =
      charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
    ext lam; exact charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
  rw [heq, theta1_charIntegral1,
    integral_Ioo_half_eq_zero_pi (by linarith) (by linarith)
      (fun x hx ↦ kernelK_eq_zero_of_notMem_Ioo (by linarith) ha₁₂ m hx)]
  simp_rw [cos_int_mul_pi_sub_two_mul n]
  have hcongr : (fun x : ℝ ↦ kernelK P Q a₁ a₂ m x * ((-1 : ℂ) ^ n * Complex.cos (2 * n * x))) =
      fun x : ℝ ↦ (-1 : ℂ) ^ n * (kernelK P Q a₁ a₂ m x * Complex.cos (2 * n * x)) := by
    ext x; ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc, neg_one_zpow_sq, one_mul]

/-- At $n \in \mathbb{Z}$, $(-1)^n \Theta_2^m(n) = -\int_0^\pi K^m(x)\sin(2nx)\,dx$. -/
theorem theta2_charFun_int {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    (-1 : ℂ) ^ n * theta2 (charFun P Q a₁ a₂ m 1) n =
      -∫ x in (0 : ℝ)..Real.pi, kernelK P Q a₁ a₂ m x * Complex.sin (2 * n * x) := by
  have hpi := Real.pi_pos
  have heq : charFun P Q a₁ a₂ m 1 =
      charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
    ext lam; exact charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam
  rw [heq, theta2_charIntegral2,
    integral_Ioo_half_eq_zero_pi (by linarith) (by linarith)
      (fun x hx ↦ kernelK_eq_zero_of_notMem_Ioo (by linarith) ha₁₂ m hx)]
  simp_rw [sin_int_mul_pi_sub_two_mul n]
  have hcongr : (fun x : ℝ ↦ kernelK P Q a₁ a₂ m x * -((-1 : ℂ) ^ n * Complex.sin (2 * n * x))) =
      fun x : ℝ ↦ -(-1 : ℂ) ^ n * (kernelK P Q a₁ a₂ m x * Complex.sin (2 * n * x)) := by
    ext x; ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  calc (-1 : ℂ) ^ n * (-(-1 : ℂ) ^ n *
          ∫ x in (0 : ℝ)..Real.pi, kernelK P Q a₁ a₂ m x * Complex.sin (2 * n * x))
      = -((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          ∫ x in (0 : ℝ)..Real.pi, kernelK P Q a₁ a₂ m x * Complex.sin (2 * n * x) := by ring
    _ = -∫ x in (0 : ℝ)..Real.pi, kernelK P Q a₁ a₂ m x * Complex.sin (2 * n * x) := by
          rw [neg_one_zpow_sq]; ring

/-- At $n \in \mathbb{Z}$, $(-1)^n \Theta_3^m(n) = -\int_0^\pi G^m(x)\sin(2nx)\,dx$. -/
theorem theta3_charFun_int {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    (-1 : ℂ) ^ n * theta3 (charFun P Q a₁ a₂ m 0) n =
      -∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.sin (2 * n * x) := by
  have hpi := Real.pi_pos
  have heq : charFun P Q a₁ a₂ m 0 =
      charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
    ext lam; exact charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
  rw [heq, theta3_charIntegral1,
    integral_Ioo_half_eq_zero_pi (by linarith) (by linarith)
      (fun x hx ↦ kernelG_eq_zero_of_notMem_Ioo (by linarith) ha₁₂ m hx)]
  simp_rw [sin_int_mul_pi_sub_two_mul n]
  have hcongr : (fun x : ℝ ↦ kernelG P Q a₁ a₂ m x * -((-1 : ℂ) ^ n * Complex.sin (2 * n * x))) =
      fun x : ℝ ↦ -(-1 : ℂ) ^ n * (kernelG P Q a₁ a₂ m x * Complex.sin (2 * n * x)) := by
    ext x; ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  calc (-1 : ℂ) ^ n * (-(-1 : ℂ) ^ n *
          ∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.sin (2 * n * x))
      = -((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          ∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.sin (2 * n * x) := by ring
    _ = -∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.sin (2 * n * x) := by
          rw [neg_one_zpow_sq]; ring

/-- At $n \in \mathbb{Z}$, $(-1)^n \Theta_4^m(n) = \int_0^\pi G^m(x)\cos(2nx)\,dx$. -/
theorem theta4_charFun_int {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    (-1 : ℂ) ^ n * theta4 (charFun P Q a₁ a₂ m 1) n =
      ∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.cos (2 * n * x) := by
  have hpi := Real.pi_pos
  have heq : charFun P Q a₁ a₂ m 1 =
      charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
    ext lam; exact charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam
  rw [heq, theta4_charIntegral2,
    integral_Ioo_half_eq_zero_pi (by linarith) (by linarith)
      (fun x hx ↦ kernelG_eq_zero_of_notMem_Ioo (by linarith) ha₁₂ m hx)]
  simp_rw [cos_int_mul_pi_sub_two_mul n]
  have hcongr : (fun x : ℝ ↦ kernelG P Q a₁ a₂ m x * ((-1 : ℂ) ^ n * Complex.cos (2 * n * x))) =
      fun x : ℝ ↦ (-1 : ℂ) ^ n * (kernelG P Q a₁ a₂ m x * Complex.cos (2 * n * x)) := by
    ext x; ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc, neg_one_zpow_sq, one_mul]

private lemma integrableOn_mul_cos_two_int {f : ℝ → ℂ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi)) (n : ℤ) :
    IntervalIntegrable (fun x ↦ f x * Complex.cos (2 * (n : ℂ) * (x : ℂ)))
      MeasureTheory.volume 0 Real.pi := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.cos (2 * (n : ℂ) * (x : ℂ))) := by fun_prop
  have hint : MeasureTheory.IntegrableOn (fun x ↦ f x * Complex.cos (2 * (n : ℂ) * (x : ℂ)))
      (Set.uIcc 0 Real.pi) := by
    rw [Set.uIcc_of_le Real.pi_nonneg]
    exact hf.mul_continuousOn hcont.continuousOn isCompact_Icc
  exact hint.intervalIntegrable

private lemma integrableOn_mul_sin_two_int {f : ℝ → ℂ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi)) (n : ℤ) :
    IntervalIntegrable (fun x ↦ f x * Complex.sin (2 * (n : ℂ) * (x : ℂ)))
      MeasureTheory.volume 0 Real.pi := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.sin (2 * (n : ℂ) * (x : ℂ))) := by fun_prop
  have hint : MeasureTheory.IntegrableOn (fun x ↦ f x * Complex.sin (2 * (n : ℂ) * (x : ℂ)))
      (Set.uIcc 0 Real.pi) := by
    rw [Set.uIcc_of_le Real.pi_nonneg]
    exact hf.mul_continuousOn hcont.continuousOn isCompact_Icc
  exact hint.intervalIntegrable

private lemma fourierCoeffOn_pi_eq_cos_sub_sin {f : ℝ → ℂ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.pi_pos f n =
      (1 / (Real.pi : ℂ)) *
        ((∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) -
          Complex.I * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)) := by
  rw [fourierCoeffOn_eq_integral, sub_zero]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  congr 1
  have hcongr : (fun x : ℝ ↦ fourier (-n) (x : AddCircle Real.pi) * f x) =
      fun x : ℝ ↦ f x * Complex.cos (2 * (n : ℂ) * (x : ℂ)) -
        Complex.I * (f x * Complex.sin (2 * (n : ℂ) * (x : ℂ))) := by
    ext x
    rw [fourier_coe_apply]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (Real.pi : ℂ) =
        -(2 * (n : ℂ) * (x : ℂ)) * Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [hexp, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [intervalIntegral.integral_congr fun x _ ↦ congrFun hcongr x,
    intervalIntegral.integral_sub (integrableOn_mul_cos_two_int hf n)
      ((integrableOn_mul_sin_two_int hf n).const_mul Complex.I),
    intervalIntegral.integral_const_mul]

/-- The $n$-th Fourier coefficient of `kernelK P Q a₁ a₂ m` on $(0, \pi)$ equals
`((-1 : ℂ) ^ n / Real.pi) *
(theta1 (charFun P Q a₁ a₂ m 0) n + Complex.I * theta2 (charFun P Q a₁ a₂ m 1) n)`. -/
theorem fourierCoeffOn_kernelK_eq {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    ((-1 : ℂ) ^ n / Real.pi) *
        (theta1 (charFun P Q a₁ a₂ m 0) n + Complex.I * theta2 (charFun P Q a₁ a₂ m 1) n) =
      fourierCoeffOn Real.pi_pos (kernelK P Q a₁ a₂ m) n := by
  have hpi := Real.pi_pos
  have hK := integrableOn_kernelK (by linarith) (by linarith) hP hQ m
  rw [fourierCoeffOn_pi_eq_cos_sub_sin hK n]
  have h1 := theta1_charFun_int ha₁ ha₁₂ ha₂pi hP hQ m n
  have h2 := theta2_charFun_int ha₁ ha₁₂ ha₂pi hP hQ m n
  linear_combination (h1 + Complex.I * h2) / (Real.pi : ℂ)

/-- The $n$-th Fourier coefficient of `kernelG P Q a₁ a₂ m` on $(0, \pi)$ equals
`((-1 : ℂ) ^ n / Real.pi) *
(theta4 (charFun P Q a₁ a₂ m 1) n + Complex.I * theta3 (charFun P Q a₁ a₂ m 0) n)`. -/
theorem fourierCoeffOn_kernelG_eq {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    ((-1 : ℂ) ^ n / Real.pi) *
        (theta4 (charFun P Q a₁ a₂ m 1) n + Complex.I * theta3 (charFun P Q a₁ a₂ m 0) n) =
      fourierCoeffOn Real.pi_pos (kernelG P Q a₁ a₂ m) n := by
  have hpi := Real.pi_pos
  have hG := integrableOn_kernelG (by linarith) (by linarith) hP hQ m
  rw [fourierCoeffOn_pi_eq_cos_sub_sin hG n]
  have h3 := theta3_charFun_int ha₁ ha₁₂ ha₂pi hP hQ m n
  have h4 := theta4_charFun_int ha₁ ha₁₂ ha₂pi hP hQ m n
  linear_combination (h4 + Complex.I * h3) / (Real.pi : ℂ)

/-! ### 2. $L^2((0, \pi))$ Fourier Convergence and Kernel Uniqueness -/

/-- For any $f \in L^2([0, \pi]; \mathbb{C})$, the sequence of squared norms of its Fourier
coefficients on $(0, \pi)$ is summable over $\mathbb{Z}$. -/
theorem summable_sq_fourierCoeffOn_Icc {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2) :=
  (hasSum_sq_fourierCoeffOn Real.pi_pos
    (hf.mono_measure (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))).summable

private lemma tendsto_Icc_neg_natCast_atTop :
    Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  rw [Filter.eventually_atTop]
  refine ⟨s.sup Int.natAbs, fun N hN n hn ↦ Finset.mem_Icc.mpr ?_⟩
  have hle : (n.natAbs : ℤ) ≤ (N : ℤ) :=
    Int.ofNat_le.mpr ((Finset.le_sup hn).trans hN)
  exact ⟨by linarith [neg_abs_le (n : ℤ), Int.natCast_natAbs n],
    by linarith [le_abs_self (n : ℤ), Int.natCast_natAbs n]⟩

private lemma intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 Real.pi) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume 0 Real.pi := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, ∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..Real.pi, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (f := f a) (g := fun x ↦ ∑ i ∈ s, f i x)
      (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_complex s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma star_complex_eq_re_sub_I_mul_im (z : ℂ) :
    star z = ((Complex.reCLM z : ℝ) : ℂ) - Complex.I * ((Complex.imCLM z : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.ext_iff]
  simp

private lemma integrableOn_star_Icc {f : ℝ → ℂ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi)) :
    MeasureTheory.IntegrableOn (fun x ↦ star (f x)) (Set.Icc 0 Real.pi) := by
  simp_rw [star_complex_eq_re_sub_I_mul_im]
  exact (Complex.reCLM.integrable_comp hf).ofReal.sub
    ((Complex.imCLM.integrable_comp hf).ofReal.const_mul Complex.I)

private lemma intervalIntegral_star {f : ℝ → ℂ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 Real.pi) :
    (∫ x in (0 : ℝ)..Real.pi, star (f x)) = star (∫ x in (0 : ℝ)..Real.pi, f x) := by
  have hre : IntervalIntegrable (fun x : ℝ ↦ ((Complex.reCLM (f x) : ℝ) : ℂ))
      MeasureTheory.volume 0 Real.pi :=
    ⟨(Complex.reCLM.integrable_comp hf.1).ofReal, (Complex.reCLM.integrable_comp hf.2).ofReal⟩
  have him : IntervalIntegrable (fun x : ℝ ↦ Complex.I * ((Complex.imCLM (f x) : ℝ) : ℂ))
      MeasureTheory.volume 0 Real.pi :=
    ⟨(Complex.imCLM.integrable_comp hf.1).ofReal.const_mul Complex.I,
      (Complex.imCLM.integrable_comp hf.2).ofReal.const_mul Complex.I⟩
  simp_rw [star_complex_eq_re_sub_I_mul_im]
  rw [intervalIntegral.integral_sub hre him, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    Complex.reCLM.intervalIntegral_comp_comm hf, Complex.imCLM.intervalIntegral_comp_comm hf]

private lemma integral_exp_two_mul_int_sub (m n : ℤ) :
    (∫ x in (0 : ℝ)..Real.pi,
      Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ)) *
        star (Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)))) =
      if m = n then (Real.pi : ℂ) else 0 := by
  have hcongr : (fun x : ℝ ↦
      Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ)) *
        star (Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)))) =
      fun x : ℝ ↦ Complex.exp ((2 * Complex.I * ((m - n : ℤ) : ℂ)) * (x : ℂ)) := by
    ext x
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_I, map_intCast, Complex.conj_ofReal,
      Int.cast_sub]
    ring
  rw [hcongr]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn)]
    let c : ℂ := 2 * Complex.I * ((m - n : ℤ) : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn))
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc 0 Real.pi) :
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      exact (((Complex.hasDerivAt_exp _).comp x h1).div_const c).congr_deriv
        (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume 0 Real.pi :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).intervalIntegrable 0 Real.pi
    change (∫ x in (0 : ℝ)..Real.pi, Complex.exp (c * (x : ℂ))) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hpi_eq : c * (Real.pi : ℂ) =
        (((2 * (m - n) : ℤ) : ℂ) * (Real.pi : ℂ)) * Complex.I := by
      dsimp only [c]; push_cast; ring
    rw [hpi_eq, Complex.exp_mul_I, complex_cos_int_mul_pi, complex_sin_int_mul_pi]
    have hpow : (-1 : ℂ) ^ (2 * (m - n) : ℤ) = 1 := by rw [zpow_mul]; norm_num
    rw [hpow]
    simp

private lemma integral_norm_sq_fourier_partialSum (c : ℤ → ℂ) (s : Finset ℤ) :
    (∫ x in (0 : ℝ)..Real.pi,
      ‖∑ n ∈ s, c n * Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) =
      Real.pi * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  classical
  have hint_term (m n : ℤ) :
      IntervalIntegrable (fun x : ℝ ↦
        (c m * Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ))) *
          star (c n * Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))))
        MeasureTheory.volume 0 Real.pi := by
    have hcont : Continuous (fun x : ℝ ↦
        (c m * Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ))) *
          star (c n * Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)))) := by fun_prop
    exact hcont.intervalIntegrable 0 Real.pi
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc_int : ((((∫ x in (0 : ℝ)..Real.pi,
        ‖∑ n ∈ s, c n * Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) : ℝ) : ℂ)) =
      (((Real.pi * ∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_sq, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [intervalIntegral_finset_sum_complex s _ fun m _ ↦
      intervalIntegrable_finset_sum_complex s _ fun n _ ↦ hint_term m n]
    simp_rw [intervalIntegral_finset_sum_complex s _ fun n _ ↦ hint_term _ n]
    have hinner (m n : ℤ) :
        (∫ x in (0 : ℝ)..Real.pi,
          (c m * Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ))) *
            star (c n * Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)))) =
          (c m * star (c n)) * (if m = n then (Real.pi : ℂ) else 0) := by
      have heq : (fun x : ℝ ↦
          (c m * Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ))) *
            star (c n * Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)))) =
          fun x : ℝ ↦ (c m * star (c n)) *
            (Complex.exp (2 * Complex.I * (m : ℂ) * (x : ℂ)) *
              star (Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)))) := by
        ext x; rw [star_mul]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_exp_two_mul_int_sub]
    simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq]
    push_cast
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, ← hnorm_sq]
    push_cast
    ring
  exact Complex.ofReal_injective hc_int

private lemma integral_re_fourier_partialSum_mul_star {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (s : Finset ℤ) :
    (∫ x in (0 : ℝ)..Real.pi,
      ((∑ n ∈ s, fourierCoeffOn Real.pi_pos f n *
          Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))) * star (f x)).re) =
      Real.pi * ∑ n ∈ s, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2 := by
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hf_int : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi) := hf.integrable one_le_two
  have hint_term (n : ℤ) :
      IntervalIntegrable (fun x : ℝ ↦
        (fourierCoeffOn Real.pi_pos f n *
          Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))) * star (f x))
        MeasureTheory.volume 0 Real.pi := by
    have hcont : Continuous (fun x : ℝ ↦
        fourierCoeffOn Real.pi_pos f n *
          Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))) := by fun_prop
    have hf_star : MeasureTheory.IntegrableOn (fun x ↦ star (f x)) (Set.Icc 0 Real.pi) :=
      integrableOn_star_Icc hf_int
    have h_uIcc : MeasureTheory.IntegrableOn (fun x : ℝ ↦
        (fourierCoeffOn Real.pi_pos f n *
          Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))) * star (f x))
        (Set.uIcc 0 Real.pi) := by
      rw [Set.uIcc_of_le Real.pi_nonneg]
      simpa only [mul_comm] using hf_star.mul_continuousOn hcont.continuousOn isCompact_Icc
    exact h_uIcc.intervalIntegrable
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc_int :
      (∫ x in (0 : ℝ)..Real.pi,
        (∑ n ∈ s, fourierCoeffOn Real.pi_pos f n *
            Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))) * star (f x)) =
      (((Real.pi * ∑ n ∈ s, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral_finset_sum_complex s _ fun n _ ↦ hint_term n]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heq : (fun x : ℝ ↦
        (fourierCoeffOn Real.pi_pos f n *
          Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ))) * star (f x)) =
        fun x : ℝ ↦ fourierCoeffOn Real.pi_pos f n *
          star (fourier (-n) (x : AddCircle Real.pi) * f x) := by
      ext x
      have hconj_exp : star (fourier (-n) (x : AddCircle Real.pi)) =
          Complex.exp (2 * Complex.I * (n : ℂ) * (x : ℂ)) := by
        rw [Complex.star_def, fourier_coe_apply, ← Complex.exp_conj]
        congr 1
        have hconj_n : (starRingEnd ℂ) ((-n : ℤ) : ℂ) = -(n : ℂ) := by
          rw [Int.cast_neg, map_neg]
          exact congrArg Neg.neg (Complex.conj_ofReal (n : ℝ))
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hconj_n]
        field_simp [Real.pi_ne_zero]
      rw [star_mul, hconj_exp]
      ring
    rw [heq, intervalIntegral.integral_const_mul]
    have hint_conj : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-n) (x : AddCircle Real.pi) * f x)
        MeasureTheory.volume 0 Real.pi := by
      have hcont : Continuous (fun x : ℝ ↦ fourier (-n) (x : AddCircle Real.pi)) := by
        simp_rw [fourier_coe_apply]; fun_prop
      have h_uIcc : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ fourier (-n) (x : AddCircle Real.pi) * f x) (Set.uIcc 0 Real.pi) := by
        rw [Set.uIcc_of_le Real.pi_nonneg]
        simpa only [mul_comm] using hf_int.mul_continuousOn hcont.continuousOn isCompact_Icc
      exact h_uIcc.intervalIntegrable
    have hint_eq_pi : (∫ x in (0 : ℝ)..Real.pi, fourier (-n) (x : AddCircle Real.pi) * f x) =
        (Real.pi : ℂ) * fourierCoeffOn Real.pi_pos f n := by
      rw [fourierCoeffOn_eq_integral, sub_zero]
      simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
      field_simp [Real.pi_ne_zero]
    rw [intervalIntegral_star hint_conj, hint_eq_pi, star_mul, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc, mul_comm, ← Complex.star_def, ← hnorm_sq]
    push_cast
    rfl
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_finset_sum_complex s _ fun n _ ↦ hint_term n)
  simp only [Complex.reCLM_apply] at hre_comm
  have hre_val := congrArg Complex.re hc_int
  simp only [Complex.ofReal_re, Finset.sum_mul] at hre_val ⊢
  rw [← hre_val]
  exact hre_comm

/-- General $L^2((0, \pi))$ convergence of symmetric Fourier partial sums for any
$f \in L^2([0, \pi]; \mathbb{C})$. -/
theorem tendsto_eLpNorm_fourier_partialSum_sub {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    Filter.Tendsto
      (fun N : ℕ ↦
        MeasureTheory.eLpNorm
          (fun x : ℝ ↦
            (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
              fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x)) -
              f x)
          2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
      Filter.atTop (nhds 0) := by
  have hf_Ioc : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)) :=
    hf.mono_measure (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hf_sq_int : IntervalIntegrable (fun x : ℝ ↦ ‖f x‖ ^ 2) MeasureTheory.volume 0 Real.pi := by
    have h2 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ ‖f x‖ ^ (2 : ℝ)) (Set.uIcc 0 Real.pi) := by
      rw [Set.uIcc_of_le Real.pi_nonneg]
      exact hf.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [Real.rpow_two] using h2.intervalIntegrable
  have hparseval := hasSum_sq_fourierCoeffOn Real.pi_pos hf_Ioc
  simp only [sub_zero, smul_eq_mul] at hparseval
  have htend_sum : Filter.Tendsto
      (fun N : ℕ ↦
        (∫ x in (0 : ℝ)..Real.pi, ‖f x‖ ^ 2) -
          Real.pi * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hsum_N : Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2)
        Filter.atTop (nhds (Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, ‖f x‖ ^ 2)) :=
      hparseval.comp tendsto_Icc_neg_natCast_atTop
    have hmul : Filter.Tendsto
        (fun N : ℕ ↦ Real.pi * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2)
        Filter.atTop (nhds (∫ x in (0 : ℝ)..Real.pi, ‖f x‖ ^ 2)) := by
      have h := hsum_N.const_mul Real.pi
      rwa [mul_inv_cancel_left₀ Real.pi_ne_zero] at h
    have hsub := (tendsto_const_nhds (x := ∫ x in (0 : ℝ)..Real.pi, ‖f x‖ ^ 2)).sub hmul
    rwa [sub_self] at hsub
  have hint_sq (N : ℕ) :
      (∫ x in (0 : ℝ)..Real.pi,
        ‖(∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x)) -
            f x‖ ^ 2) =
      (∫ x in (0 : ℝ)..Real.pi, ‖f x‖ ^ 2) -
        Real.pi * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2 := by
    let S : ℝ → ℂ := fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x)
    have hS_cont : Continuous S := by dsimp only [S]; fun_prop
    have hS_sq : IntervalIntegrable (fun x : ℝ ↦ ‖S x‖ ^ 2) MeasureTheory.volume 0 Real.pi :=
      (hS_cont.norm.pow 2).intervalIntegrable 0 Real.pi
    have hcross_int : IntervalIntegrable (fun x : ℝ ↦ 2 * (S x * star (f x)).re)
        MeasureTheory.volume 0 Real.pi := by
      have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
        ⟨isCompact_Icc.measure_lt_top⟩
      have hf_int : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi) := hf.integrable one_le_two
      have h_uIcc : MeasureTheory.IntegrableOn (fun x : ℝ ↦ S x * star (f x))
          (Set.uIcc 0 Real.pi) := by
        rw [Set.uIcc_of_le Real.pi_nonneg]
        simpa only [mul_comm] using
          (integrableOn_star_Icc hf_int).mul_continuousOn hS_cont.continuousOn isCompact_Icc
      have hre : MeasureTheory.IntegrableOn (fun x : ℝ ↦ 2 * (S x * star (f x)).re)
          (Set.uIcc 0 Real.pi) :=
        (Complex.reCLM.integrable_comp h_uIcc).const_mul 2
      exact hre.intervalIntegrable
    have hexp (x : ℝ) :
        ‖S x - f x‖ ^ 2 = ‖S x‖ ^ 2 - 2 * (S x * star (f x)).re + ‖f x‖ ^ 2 := by
      have h1 : (((‖S x - f x‖ ^ 2 : ℝ)) : ℂ) = (S x - f x) * star (S x - f x) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : (((‖S x‖ ^ 2 : ℝ)) : ℂ) = S x * star (S x) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h3 : (((‖f x‖ ^ 2 : ℝ)) : ℂ) = f x * star (f x) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre : (((2 * (S x * star (f x)).re : ℝ)) : ℂ) =
          S x * star (f x) + f x * star (S x) := by
        have hconj : star (S x * star (f x)) = f x * star (S x) := by
          rw [star_mul, star_star, mul_comm]
        rw [← hconj, Complex.star_def, Complex.add_conj]
      have hsq : (((‖S x - f x‖ ^ 2 : ℝ)) : ℂ) =
          (((‖S x‖ ^ 2 - 2 * (S x * star (f x)).re + ‖f x‖ ^ 2 : ℝ)) : ℂ) := by
        push_cast at h1 h2 h3 hre ⊢
        rw [h1, h2, h3, hre, star_sub]
        ring
      exact Complex.ofReal_injective hsq
    rw [intervalIntegral.integral_congr fun x _ ↦ hexp x,
      intervalIntegral.integral_add (hS_sq.sub hcross_int) hf_sq_int,
      intervalIntegral.integral_sub hS_sq hcross_int, intervalIntegral.integral_const_mul,
      integral_norm_sq_fourier_partialSum, integral_re_fourier_partialSum_mul_star hf]
    ring
  have heLp_eq (N : ℕ) :
      MeasureTheory.eLpNorm
        (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x)) -
            f x)
        2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)) =
      ENNReal.ofReal (Real.sqrt
        ((∫ x in (0 : ℝ)..Real.pi, ‖f x‖ ^ 2) -
          Real.pi * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖fourierCoeffOn Real.pi_pos f n‖ ^ 2)) := by
    let g : ℝ → ℂ := fun x ↦
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x)) - f x
    have hg_cont : Continuous (fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x)) := by fun_prop
    have hg_mem : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)) := by
      have : Fact (MeasureTheory.volume (Set.Ioo (0 : ℝ) Real.pi) < ⊤) :=
        ⟨lt_of_le_of_lt (MeasureTheory.measure_mono Set.Ioo_subset_Icc_self)
          isCompact_Icc.measure_lt_top⟩
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      have hS_mem : MeasureTheory.MemLp
          (fun x : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            fourierCoeffOn Real.pi_pos f n * Complex.exp (2 * Complex.I * n * x))
          2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)) := by
        refine MeasureTheory.MemLp.of_bound hg_cont.aestronglyMeasurable C ?_
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun x hx ↦ hC x (Set.Ioo_subset_Icc_self hx)
      exact hS_mem.sub
        (hf.mono_measure (MeasureTheory.Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl))
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      hg_mem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hg_sq : MeasureTheory.IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2) (Set.Ioo 0 Real.pi) := by
      have h2 := hg_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      exact h2
    have hlint_congr : (∫⁻ x in Set.Ioo 0 Real.pi, ‖g x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x in Set.Ioo 0 Real.pi, ENNReal.ofReal (‖g x‖ ^ 2) := by
      refine MeasureTheory.lintegral_congr fun x ↦ ?_
      simp [ENNReal.ofReal_pow (norm_nonneg _)]
    have hlint : (∫⁻ x in Set.Ioo 0 Real.pi, ‖g x‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∫ x in (0 : ℝ)..Real.pi, ‖g x‖ ^ 2) := by
      rw [hlint_congr, MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          (hg_sq.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
        intervalIntegral.integral_of_le Real.pi_nonneg]
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, ‖g x‖ ^ 2 :=
      intervalIntegral.integral_nonneg Real.pi_nonneg fun _ _ ↦ sq_nonneg _
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num),
      ← Real.sqrt_eq_rpow, hint_sq N]
  simp_rw [heLp_eq]
  have h0 : (0 : ENNReal) = ENNReal.ofReal 0 := by simp
  rw [h0]
  refine ENNReal.tendsto_ofReal ?_
  simpa using htend_sum.sqrt

/-- Section 3 Fourier $L^2((0, \pi))$ recovery formula `\label{20i}` for $K^m(x)$: the symmetric
partial sums
$\sum_{n = -N}^N \frac{(-1)^n}{\pi}\bigl(\Theta_1^m(n) + i \Theta_2^m(n)\bigr) e^{2inx}$
converge to $K^m$ in $L^2((0, \pi))$. -/
theorem tendsto_fourier_kernelK_L2 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        MeasureTheory.eLpNorm
          (fun x : ℝ ↦
            (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
              (((-1 : ℂ) ^ n / Real.pi) *
                (theta1 (charFun P Q a₁ a₂ m 0) n +
                  Complex.I * theta2 (charFun P Q a₁ a₂ m 1) n)) *
                Complex.exp (2 * Complex.I * n * x)) -
              kernelK P Q a₁ a₂ m x)
          2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
      Filter.atTop (nhds 0) := by
  have hpi := Real.pi_pos
  have hK := memLp_kernelK (by linarith) (by linarith) hP hQ m
  simpa only [fourierCoeffOn_kernelK_eq ha₁ ha₁₂ ha₂pi hP hQ m] using
    tendsto_eLpNorm_fourier_partialSum_sub hK

/-- Section 3 repaired Fourier $L^2((0, \pi))$ recovery formula `\label{20j}` for $G^m(x)$: the
symmetric partial sums
$\sum_{n = -N}^N \frac{(-1)^n}{\pi}\bigl(\Theta_4^m(n) + i \Theta_3^m(n)\bigr) e^{2inx}$
converge to $G^m$ in $L^2((0, \pi))$. -/
theorem tendsto_fourier_kernelG_L2 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        MeasureTheory.eLpNorm
          (fun x : ℝ ↦
            (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
              (((-1 : ℂ) ^ n / Real.pi) *
                (theta4 (charFun P Q a₁ a₂ m 1) n +
                  Complex.I * theta3 (charFun P Q a₁ a₂ m 0) n)) *
                Complex.exp (2 * Complex.I * n * x)) -
              kernelG P Q a₁ a₂ m x)
          2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
      Filter.atTop (nhds 0) := by
  have hpi := Real.pi_pos
  have hG := memLp_kernelG (by linarith) (by linarith) hP hQ m
  simpa only [fourierCoeffOn_kernelG_eq ha₁ ha₁₂ ha₂pi hP hQ m] using
    tendsto_eLpNorm_fourier_partialSum_sub hG

private lemma ae_eq_Ioo_pi_of_tendsto_eLpNorm {S : ℕ → ℝ → ℂ} {f g : ℝ → ℂ}
    (hf : Filter.Tendsto
      (fun N ↦ MeasureTheory.eLpNorm (fun x ↦ S N x - f x) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
      Filter.atTop (nhds 0))
    (hg : Filter.Tendsto
      (fun N ↦ MeasureTheory.eLpNorm (fun x ↦ S N x - g x) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
      Filter.atTop (nhds 0)) :
    f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)] g := by
  let μ := MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)
  have hbound (N : ℕ) :
      MeasureTheory.eLpNorm (f - g) 2 μ ≤
        MeasureTheory.eLpNorm (fun x ↦ S N x - f x) 2 μ +
          MeasureTheory.eLpNorm (fun x ↦ S N x - g x) 2 μ := by
    have hsplit : f - g = (fun x ↦ f x - S N x) + (fun x ↦ S N x - g x) := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; abel
    have hneg : MeasureTheory.eLpNorm (fun x ↦ f x - S N x) 2 μ =
        MeasureTheory.eLpNorm (fun x ↦ S N x - f x) 2 μ := by
      have : (fun x ↦ f x - S N x) = -(fun x ↦ S N x - f x) := by
        ext x; simp only [Pi.neg_apply]; abel
      rw [this, MeasureTheory.eLpNorm_neg]
    rw [hsplit]
    have hle := MeasureTheory.eLpNorm_add_le (p := 2) (μ := μ)
      (f := fun x ↦ f x - S N x) (g := fun x ↦ S N x - g x) one_le_two
    rwa [hneg] at hle
  have htend_add : Filter.Tendsto
      (fun N ↦ MeasureTheory.eLpNorm (fun x ↦ S N x - f x) 2 μ +
        MeasureTheory.eLpNorm (fun x ↦ S N x - g x) 2 μ)
      Filter.atTop (nhds 0) := by
    simpa using hf.add hg
  have hzero : MeasureTheory.eLpNorm (f - g) 2 μ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend_add
      (Filter.Eventually.of_forall hbound)) bot_le
  have hae_sub := (MeasureTheory.eLpNorm_eq_zero_iff (by norm_num)).mp hzero
  filter_upwards [hae_sub] with x hx
  exact sub_eq_zero.mp hx

/-- Equality of the two characteristic functions $\Delta_0^m$ and $\Delta_1^m$ determines both
characteristic kernels $K^m$ and $G^m$ almost everywhere on $(a_1 / 2, \pi - a_1 / 2)$. -/
theorem kernels_ae_eq_of_charFun_eq
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m : Fin 2)
    (h0 : charFun P Q a₁ a₂ m 0 = charFun P' Q' a₁ a₂ m 0)
    (h1 : charFun P Q a₁ a₂ m 1 = charFun P' Q' a₁ a₂ m 1) :
    kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2))]
        kernelK P' Q' a₁ a₂ m ∧
      kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2))]
        kernelG P' Q' a₁ a₂ m := by
  have hpi := Real.pi_pos
  have hsub : Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Ioo 0 Real.pi :=
    Set.Ioo_subset_Ioo (by linarith) (by linarith)
  have hK_Ioo : kernelK P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelK P' Q' a₁ a₂ m := by
    refine ae_eq_Ioo_pi_of_tendsto_eLpNorm
      (tendsto_fourier_kernelK_L2 ha₁ ha₁₂ ha₂pi hP hQ m) ?_
    have hK' := tendsto_fourier_kernelK_L2 ha₁ ha₁₂ ha₂pi hP' hQ' m
    rwa [← h0, ← h1] at hK'
  have hG_Ioo : kernelG P Q a₁ a₂ m =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)]
      kernelG P' Q' a₁ a₂ m := by
    refine ae_eq_Ioo_pi_of_tendsto_eLpNorm
      (tendsto_fourier_kernelG_L2 ha₁ ha₁₂ ha₂pi hP hQ m) ?_
    have hG' := tendsto_fourier_kernelG_L2 ha₁ ha₁₂ ha₂pi hP' hQ' m
    rwa [← h0, ← h1] at hG'
  exact ⟨MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hK_Ioo,
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hG_Ioo⟩

/-! ### 3. Counterexample for Transposed $\Theta_3^m, \Theta_4^m$ in Printed `\eqref{20j}` -/

private lemma measurePreserving_sub_left_pi :
    MeasureTheory.MeasurePreserving (fun y : ℝ ↦ Real.pi - y)
      MeasureTheory.volume MeasureTheory.volume :=
  ⟨measurable_const.sub measurable_id,
    MeasureTheory.Measure.map_sub_left_eq_self MeasureTheory.volume Real.pi⟩

private lemma preimage_sub_left_Icc_zero_pi :
    (fun y : ℝ ↦ Real.pi - y) ⁻¹' Set.Icc 0 Real.pi = Set.Icc 0 Real.pi := by
  ext y; simp only [Set.mem_preimage, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma fourierCoeffOn_pi_reflect {f : ℝ → ℂ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi)) (n : ℤ) :
    fourierCoeffOn Real.pi_pos (fun x ↦ f (Real.pi - x)) n =
      (1 / (Real.pi : ℂ)) *
        ((∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) +
          Complex.I * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)) := by
  have href : MeasureTheory.IntegrableOn (fun x ↦ f (Real.pi - x)) (Set.Icc 0 Real.pi) := by
    have hcomp := (measurePreserving_sub_left_pi.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft Real.pi).measurableEmbedding).mpr hf
    rwa [preimage_sub_left_Icc_zero_pi] at hcomp
  rw [fourierCoeffOn_pi_eq_cos_sub_sin href n]
  have hcos : (∫ x in (0 : ℝ)..Real.pi, f (Real.pi - x) * Complex.cos (2 * n * x)) =
      ∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x) := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun x ↦ f x * Complex.cos (2 * (n : ℂ) * (Real.pi - x))) Real.pi
    push_cast at hsub
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [hsub]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1
    have harg : 2 * (n : ℂ) * ((Real.pi : ℂ) - (x : ℂ)) =
        (2 * n : ℤ) * (Real.pi : ℂ) - 2 * (n : ℂ) * (x : ℂ) := by push_cast; ring
    have hneg1 : (-1 : ℂ) ^ (2 * n : ℤ) = 1 := by rw [zpow_mul]; norm_num
    rw [harg, Complex.cos_sub, complex_cos_int_mul_pi, complex_sin_int_mul_pi, hneg1]
    ring
  have hsin : (∫ x in (0 : ℝ)..Real.pi, f (Real.pi - x) * Complex.sin (2 * n * x)) =
      -∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x) := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun x ↦ f x * Complex.sin (2 * (n : ℂ) * (Real.pi - x))) Real.pi
    push_cast at hsub
    simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
    rw [hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have harg : 2 * (n : ℂ) * ((Real.pi : ℂ) - (x : ℂ)) =
        (2 * n : ℤ) * (Real.pi : ℂ) - 2 * (n : ℂ) * (x : ℂ) := by push_cast; ring
    have hneg1 : (-1 : ℂ) ^ (2 * n : ℤ) = 1 := by rw [zpow_mul]; norm_num
    rw [harg, Complex.sin_sub, complex_cos_int_mul_pi, complex_sin_int_mul_pi, hneg1]
    ring
  rw [hcos, hsin]
  ring

private lemma fourierCoeffOn_eq_20j_printed {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (n : ℤ) :
    ((-1 : ℂ) ^ n / Real.pi) *
        (theta3 (charFun P Q a₁ a₂ m 0) n + Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n) =
      fourierCoeffOn Real.pi_pos (fun x ↦ Complex.I * kernelG P Q a₁ a₂ m (Real.pi - x)) n := by
  have hpi := Real.pi_pos
  have hG := integrableOn_kernelG (by linarith) (by linarith) hP hQ m
  rw [fourierCoeffOn.const_mul, fourierCoeffOn_pi_reflect hG n]
  have h3 := theta3_charFun_int ha₁ ha₁₂ ha₂pi hP hQ m n
  have h4 := theta4_charFun_int ha₁ ha₁₂ ha₂pi hP hQ m n
  have hlin : Complex.I *
      ((1 / (Real.pi : ℂ)) *
        ((-1 : ℂ) ^ n * theta4 (charFun P Q a₁ a₂ m 1) n +
          Complex.I * (-((-1 : ℂ) ^ n * theta3 (charFun P Q a₁ a₂ m 0) n)))) =
      ((-1 : ℂ) ^ n / Real.pi) *
        (theta3 (charFun P Q a₁ a₂ m 0) n + Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n) := by
    calc Complex.I *
          ((1 / (Real.pi : ℂ)) *
            ((-1 : ℂ) ^ n * theta4 (charFun P Q a₁ a₂ m 1) n +
              Complex.I * (-((-1 : ℂ) ^ n * theta3 (charFun P Q a₁ a₂ m 0) n))))
        = ((-1 : ℂ) ^ n / Real.pi) *
            (-(Complex.I * Complex.I) * theta3 (charFun P Q a₁ a₂ m 0) n +
              Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n) := by ring
      _ = ((-1 : ℂ) ^ n / Real.pi) *
            (theta3 (charFun P Q a₁ a₂ m 0) n + Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n) := by
            rw [Complex.I_mul_I]; ring
  calc ((-1 : ℂ) ^ n / Real.pi) *
        (theta3 (charFun P Q a₁ a₂ m 0) n + Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n)
      = Complex.I * ((1 / (Real.pi : ℂ)) *
          ((-1 : ℂ) ^ n * theta4 (charFun P Q a₁ a₂ m 1) n +
            Complex.I * (-((-1 : ℂ) ^ n * theta3 (charFun P Q a₁ a₂ m 0) n)))) := hlin.symm
    _ = Complex.I * ((1 / (Real.pi : ℂ)) *
          ((∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.cos (2 * n * x)) +
            Complex.I *
              ∫ x in (0 : ℝ)..Real.pi, kernelG P Q a₁ a₂ m x * Complex.sin (2 * n * x))) := by
        rw [h3, h4, neg_neg]

private lemma isDiracPotential_indicator_diracPotentialMatrix_zero_one (a : ℝ) :
    IsDiracPotential a ((Set.Ioo a Real.pi).indicator (diracPotentialMatrix 0 1)) := by
  rw [isDiracPotential_iff]
  have hp1 : potEntry1 ((Set.Ioo a Real.pi).indicator (diracPotentialMatrix 0 1)) = 0 := by
    ext x
    rw [potEntry1_apply]
    by_cases hx : x ∈ Set.Ioo a Real.pi
    · rw [Set.indicator_of_mem hx]; simp [diracPotentialMatrix_zero_zero]
    · rw [Set.indicator_of_notMem hx]; rfl
  have hp2 : potEntry2 ((Set.Ioo a Real.pi).indicator (diracPotentialMatrix 0 1)) =
      (Set.Ioo a Real.pi).indicator 1 := by
    ext x
    rw [potEntry2_apply]
    by_cases hx : x ∈ Set.Ioo a Real.pi
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp [diracPotentialMatrix_zero_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; rfl
  refine ⟨fun x _ ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hx' : x ∈ Set.Ioo a Real.pi
    · rw [Set.indicator_of_mem hx', hp1, hp2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx']
    · rw [Set.indicator_of_notMem hx', hp1, hp2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx']
  · rw [hp1]; exact MeasureTheory.MemLp.zero
  · rw [hp2]
    have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
      ⟨isCompact_Icc.measure_lt_top⟩
    exact (MeasureTheory.memLp_const (1 : ℂ)).indicator measurableSet_Ioo.nullMeasurableSet
  · have hnot : x ∉ Set.Ioo a Real.pi := fun h ↦ not_lt_of_ge hx.2.le h.1
    exact Set.indicator_of_notMem hnot _

private lemma kernelG_counterexample_im_eq_zero {a₁ a₂ : ℝ}
    (m : Fin 2) (y : ℝ) :
    (kernelG ((Set.Ioo a₁ Real.pi).indicator (diracPotentialMatrix 0 1)) 0 a₁ a₂ m y).im = 0 := by
  let P := (Set.Ioo a₁ Real.pi).indicator (diracPotentialMatrix 0 1)
  have hp1 : potEntry1 P = 0 := by
    ext x; rw [potEntry1_apply]
    change ((Set.Ioo a₁ Real.pi).indicator (diracPotentialMatrix 0 1) x) 0 0 = 0
    by_cases hx : x ∈ Set.Ioo a₁ Real.pi
    · rw [Set.indicator_of_mem hx]; simp [diracPotentialMatrix_zero_zero]
    · rw [Set.indicator_of_notMem hx]; rfl
  have hp2_eq : potEntry2 P = (Set.Ioo a₁ Real.pi).indicator 1 := by
    ext x; rw [potEntry2_apply]
    change ((Set.Ioo a₁ Real.pi).indicator (diracPotentialMatrix 0 1) x) 0 1 = _
    by_cases hx : x ∈ Set.Ioo a₁ Real.pi
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp [diracPotentialMatrix_zero_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; rfl
  have hp2_im : ∀ x, (potEntry2 P x).im = 0 := by
    intro x; rw [hp2_eq]; by_cases hx : x ∈ Set.Ioo a₁ Real.pi <;> simp [hx]
  have hm_im : (paritySign m).im = 0 := by fin_cases m <;> simp
  have halpha_im (z : ℝ) : (alpha1 (potEntry2 P) (potEntry2 P) a₁ z).im = 0 := by
    rw [alpha1_def, ← Complex.imCLM_apply]
    have hint : IntervalIntegrable (fun t : ℝ ↦ potEntry2 P t * potEntry2 P (t - z))
        MeasureTheory.volume (z + a₁) Real.pi := by
      have hb : MeasureTheory.IntegrableOn (fun t : ℝ ↦ potEntry2 P t * potEntry2 P (t - z))
          (Set.uIcc (z + a₁) Real.pi) := by
        refine MeasureTheory.Integrable.mono'
          (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))) ?_ ?_
        · have hmeas2 : MeasureTheory.AEStronglyMeasurable (potEntry2 P) MeasureTheory.volume := by
            rw [hp2_eq]; exact MeasureTheory.aestronglyMeasurable_const.indicator measurableSet_Ioo
          have hmeas2_map : MeasureTheory.AEStronglyMeasurable (potEntry2 P)
              (MeasureTheory.Measure.map (fun t : ℝ ↦ t - z) MeasureTheory.volume) := by
            rwa [(MeasureTheory.measurePreserving_sub_right MeasureTheory.volume z).map_eq]
          have hmeas2_sub : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ potEntry2 P (t - z))
              MeasureTheory.volume :=
            hmeas2_map.comp_measurable (measurable_id.sub measurable_const)
          exact (hmeas2.mul hmeas2_sub).restrict
        · refine Filter.Eventually.of_forall fun t ↦ ?_
          rw [norm_mul]
          have hle (u : ℝ) : ‖potEntry2 P u‖ ≤ 1 := by
            rw [hp2_eq]; by_cases hu : u ∈ Set.Ioo a₁ Real.pi <;> simp [hu]
          exact (mul_le_mul (hle t) (hle (t - z)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact hb.intervalIntegrable
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hint]
    have h0 : (fun t : ℝ ↦ Complex.imCLM (potEntry2 P t * potEntry2 P (t - z))) = 0 := by
      ext t
      simp [Complex.mul_im, hp2_im t, hp2_im (t - z)]
    rw [h0]
    exact intervalIntegral.integral_zero
  change (kernelG P 0 a₁ a₂ m y).im = 0
  have hG2 : kernelG2 (0 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) a₂ y = 0 := by
    rw [kernelG2_def]; simp [potEntry1_zero, potEntry2_zero]
  have hG12 : kernelG12 P 0 a₁ a₂ m y = 0 := by
    rw [kernelG12_def]; simp [potEntry1_zero, potEntry2_zero, alpha12PQ_zero_right]
  have hG21 : kernelG21 P 0 a₁ a₂ m y = 0 := by
    rw [kernelG21_def]; simp [potEntry1_zero, potEntry2_zero, alpha12QP_zero_left]
  rw [kernelG_def, hG2, hG12, hG21, add_zero, add_zero, add_zero, kernelG1_def]
  by_cases hy : y ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2)
  · rw [Set.indicator_of_mem hy, Complex.sub_im, Complex.mul_im, hm_im, hp2_im]
    by_cases hy' : y ∈ Set.Ioo a₁ (Real.pi - a₁)
    · rw [Set.indicator_of_mem hy', Complex.add_im, hp1, alpha1_zero_left, Complex.zero_im,
        halpha_im y]
      ring
    · rw [Set.indicator_of_notMem hy', Complex.zero_im]
      ring
  · rw [Set.indicator_of_notMem hy, Complex.zero_im]

private lemma memLp_Icc_zero_pi_reflect {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    MeasureTheory.MemLp (fun x ↦ f (Real.pi - x)) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hmp : MeasureTheory.MeasurePreserving (fun x : ℝ ↦ Real.pi - x)
      (MeasureTheory.volume.restrict ((fun y : ℝ ↦ Real.pi - y) ⁻¹' Set.Icc 0 Real.pi))
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) :=
    measurePreserving_sub_left_pi.restrict_preimage_emb
      (MeasurableEquiv.subLeft Real.pi).measurableEmbedding (Set.Icc 0 Real.pi)
  rw [preimage_sub_left_Icc_zero_pi] at hmp
  exact hf.comp_measurePreserving hmp

/-- Concrete standing-assumption counterexample for printed `\eqref{20j}`: for
$P = \mathbf{1}_{(a_1, \pi)} \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ and $Q = 0$, the
transposed combination $\Theta_3^m(n) + i \Theta_4^m(n)$ converges in $L^2((0, \pi))$ to
$x \mapsto i\, G^m(\pi - x)$ (which equals $i \cdot G^m$ when $a_1 = \pi / 2$) and does not
converge in $L^2((0, \pi))$ to $G^m$. -/
theorem eq_20j_transposed_theta_counterexample {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi) (m : Fin 2) :
    let P := (Set.Ioo a₁ Real.pi).indicator (diracPotentialMatrix 0 1)
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
    IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          MeasureTheory.eLpNorm
            (fun x : ℝ ↦
              (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                (((-1 : ℂ) ^ n / Real.pi) *
                  (theta3 (charFun P Q a₁ a₂ m 0) n +
                    Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n)) *
                  Complex.exp (2 * Complex.I * n * x)) -
                Complex.I * kernelG P Q a₁ a₂ m (Real.pi - x))
            2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
        Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto
        (fun N : ℕ ↦
          MeasureTheory.eLpNorm
            (fun x : ℝ ↦
              (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                (((-1 : ℂ) ^ n / Real.pi) *
                  (theta3 (charFun P Q a₁ a₂ m 0) n +
                    Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n)) *
                  Complex.exp (2 * Complex.I * n * x)) -
                kernelG P Q a₁ a₂ m x)
            2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
        Filter.atTop (nhds 0) := by
  intro P Q
  have hpi := Real.pi_pos
  have hP : IsDiracPotential a₁ P := isDiracPotential_indicator_diracPotentialMatrix_zero_one a₁
  have hQ : IsDiracPotential a₂ Q := IsDiracPotential.zero a₂
  have hG_mem : MeasureTheory.MemLp (kernelG P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) :=
    memLp_kernelG (by linarith) (by linarith) hP hQ m
  have hG_ref_mem : MeasureTheory.MemLp
      (fun x : ℝ ↦ Complex.I * kernelG P Q a₁ a₂ m (Real.pi - x)) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) :=
    (memLp_Icc_zero_pi_reflect hG_mem).const_mul Complex.I
  have htend_ref : Filter.Tendsto
      (fun N : ℕ ↦
        MeasureTheory.eLpNorm
          (fun x : ℝ ↦
            (∑ n ∈ Finset.Icc (-(N : ℤ)) N,
              (((-1 : ℂ) ^ n / Real.pi) *
                (theta3 (charFun P Q a₁ a₂ m 0) n +
                  Complex.I * theta4 (charFun P Q a₁ a₂ m 1) n)) *
                Complex.exp (2 * Complex.I * n * x)) -
              Complex.I * kernelG P Q a₁ a₂ m (Real.pi - x))
          2 (MeasureTheory.volume.restrict (Set.Ioo 0 Real.pi)))
      Filter.atTop (nhds 0) := by
    simpa only [fourierCoeffOn_eq_20j_printed ha₁ ha₁₂ ha₂pi hP hQ m] using
      tendsto_eLpNorm_fourier_partialSum_sub hG_ref_mem
  refine ⟨hP, hQ, htend_ref, fun htend_bad ↦ ?_⟩
  have hae := ae_eq_Ioo_pi_of_tendsto_eLpNorm htend_ref htend_bad
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo] at hae
  let b_hi := min a₁ (Real.pi - a₁ / 2)
  have hb_lt : a₁ / 2 < b_hi := lt_min (by linarith) (by linarith)
  have hpos_vol : 0 < MeasureTheory.volume (Set.Ioo (a₁ / 2) b_hi) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb_lt)
  have hnonempty : (Set.Ioo (a₁ / 2) b_hi ∩ {x | Complex.I * kernelG P Q a₁ a₂ m (Real.pi - x) =
      kernelG P Q a₁ a₂ m x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_compl : Set.Ioo (a₁ / 2) b_hi ⊆
        {x | x ∈ Set.Ioo 0 Real.pi →
          Complex.I * kernelG P Q a₁ a₂ m (Real.pi - x) = kernelG P Q a₁ a₂ m x}ᶜ := by
      intro x hx hmem
      have hx0pi : x ∈ Set.Ioo 0 Real.pi :=
        ⟨by linarith [hx.1], lt_of_lt_of_le hx.2 ((min_le_right _ _).trans (by linarith))⟩
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hmem hx0pi⟩
    have hzero_vol : MeasureTheory.volume (Set.Ioo (a₁ / 2) b_hi) = 0 :=
      MeasureTheory.measure_mono_null hsub_compl hae
    exact hpos_vol.ne' hzero_vol
  obtain ⟨x, hx_band, hx_eq⟩ := hnonempty
  have hx_lt_a₁ : x < a₁ := lt_of_lt_of_le hx_band.2 (min_le_left _ _)
  have hx_lt_half : x < Real.pi - a₁ / 2 := lt_of_lt_of_le hx_band.2 (min_le_right _ _)
  have hx_shift : x + a₁ / 2 ∈ Set.Ioo a₁ Real.pi :=
    ⟨by linarith [hx_band.1], by linarith⟩
  have hG_val : kernelG P Q a₁ a₂ m x = paritySign m := by
    have hnot_a1 : x ∉ Set.Ioo a₁ (Real.pi - a₁) := fun h ↦ not_lt_of_ge hx_lt_a₁.le h.1
    have hG2_zero : kernelG2 Q a₂ x = 0 := by
      rw [kernelG2_def]; simp [Q, potEntry1_zero, potEntry2_zero]
    have hG12_zero : kernelG12 P Q a₁ a₂ m x = 0 := by
      rw [kernelG12_def]; simp [Q, potEntry1_zero, potEntry2_zero, alpha12PQ_zero_right]
    have hG21_zero : kernelG21 P Q a₁ a₂ m x = 0 := by
      rw [kernelG21_def]; simp [Q, potEntry1_zero, potEntry2_zero, alpha12QP_zero_left]
    rw [kernelG_def, kernelG1_of_mem P a₁ m ⟨hx_band.1, hx_lt_half⟩,
      hG2_zero, hG12_zero, hG21_zero, Set.indicator_of_notMem hnot_a1]
    simp [P, potEntry2_apply, hx_shift]
  have hre_eq := congrArg Complex.re hx_eq
  rw [Complex.mul_re, Complex.I_re, Complex.I_im,
    kernelG_counterexample_im_eq_zero m (Real.pi - x), hG_val] at hre_eq
  fin_cases m <;> simp at hre_eq

end Papers.arxiv_2308_08439
