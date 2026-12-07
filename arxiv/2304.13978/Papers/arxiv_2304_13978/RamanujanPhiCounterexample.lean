module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v2),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2304_13978.LambertMoments

import PaperLib.NumberTheory.ModularForms.QuasiModular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexample to Polynomiality of $\Phi_{1,1}$ in $(P, Q, R)$

This module formalizes `Papers.«arxiv-2304.13978».ramanujanPhi_one_one_not_mvPolynomial`,
refuting the literal parity condition "$r + s$ is even" in Ramanujan's polynomiality claim
$\Phi_{r,s} \in \mathbb{Q}[P, Q, R]$ (`main.tex`, lines 1827 and
1844–1845) at $(r, s) = (1, 1)$ strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Using the $S$-inversion laws for $P, Q, R$ at $q = e^{-2\pi/y}$ as $y \to +\infty$, any polynomial
$F(P(e^{-2\pi/y}), Q(e^{-2\pi/y}), R(e^{-2\pi/y}))$ is exponentially close to a univariate
polynomial $Q(y) = F(\tfrac{6}{\pi}y - y^2, y^4, -y^6)$. Since
$\Phi_{1,1}(e^{-2\pi/y}) = O(y^2 \log y) = o(y^3)$, we force $\deg Q \le 2$ and hence
$\Phi_{1,1}(e^{-2\pi/y}) = O(y^2)$, contradicting the harmonic lower bound
$\Phi_{1,1}(e^{-2\pi/y}) \ge \frac{y^2}{256\pi^2} \sum_{k=1}^K \frac{1}{k}$.
-/

public section

namespace Papers.arxiv_2304_13978

open Filter ModularForm Topology UpperHalfPlane

private def pnatSuccEquiv : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.pos)

@[simp]
private lemma coe_pnatSuccEquiv (k : ℕ) : ((pnatSuccEquiv k : ℕ+) : ℕ) = k + 1 := rfl

private lemma summable_pnat_pow_geom (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ+ ↦ (n : ℝ) ^ m * r ^ (n : ℕ) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  exact (summable_pow_mul_geometric_of_norm_lt_one m hnorm).subtype (fun n : ℕ ↦ 0 < n)

private lemma norm_sigma_le (k : ℕ) (n : ℕ+) :
    ‖(ArithmeticFunction.sigma k n : ℂ)‖ ≤ (n : ℝ) ^ (k + 1) := by
  rw [Complex.norm_natCast, ArithmeticFunction.sigma_apply]
  have hsum : ((∑ d ∈ (n : ℕ).divisors, d ^ k : ℕ) : ℝ) =
      ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k := by push_cast; rfl
  rw [hsum]
  have hle : ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k ≤ ∑ _d ∈ (n : ℕ).divisors, (n : ℝ) ^ k :=
    Finset.sum_le_sum fun d hd ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))) k
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hcard : ((n : ℕ).divisors.card : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (Nat.card_divisors_le_self (n : ℕ))
  calc ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k
      ≤ ((n : ℕ).divisors.card : ℝ) * (n : ℝ) ^ k := hle
    _ ≤ (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (n : ℝ) ^ (k + 1) := by ring

private lemma ramanujanPQR_inv_real {y : ℝ} (hy : 0 < y) :
    ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ) =
      6 / (Real.pi : ℂ) * y - (y : ℂ) ^ 2 * ramanujanP (Real.exp (-2 * Real.pi * y) : ℂ) ∧
    ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ) =
      (y : ℂ) ^ 4 * ramanujanQ (Real.exp (-2 * Real.pi * y) : ℂ) ∧
    ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ) =
      -(y : ℂ) ^ 6 * ramanujanR (Real.exp (-2 * Real.pi * y) : ℂ) := by
  have him_inv : 0 < (Complex.I / (y : ℂ)).im := by simp [hy]
  have him_dir : 0 < (Complex.I * (y : ℂ)).im := by simp [hy]
  set τ : ℍ := ⟨Complex.I / (y : ℂ), him_inv⟩
  set τ' : ℍ := ⟨Complex.I * (y : ℂ), him_dir⟩
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hq_inv : Function.Periodic.qParam 1 (τ : ℂ) = (Real.exp (-2 * Real.pi / y) : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, τ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I / (y : ℂ)) =
        ((-2 * Real.pi / y : ℝ) : ℂ) by
      push_cast; field_simp [hyc]; rw [Complex.I_sq], Complex.ofReal_exp]
  have hq_dir : Function.Periodic.qParam 1 (τ' : ℂ) = (Real.exp (-2 * Real.pi * y) : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, τ']
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (y : ℂ)) =
        ((-2 * Real.pi * y : ℝ) : ℂ) by
      push_cast; linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I_sq, Complex.ofReal_exp]
  have hS_act : ModularGroup.S • τ = τ' := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp [ModularGroup.S, τ, τ']
    field_simp [hyc]; rw [Complex.I_sq]
  have hdenom : UpperHalfPlane.denom ModularGroup.S τ = Complex.I / (y : ℂ) := by
    rw [ModularGroup.denom_S]
  have hP : ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ) =
      6 / (Real.pi : ℂ) * y - (y : ℂ) ^ 2 * ramanujanP (Real.exp (-2 * Real.pi * y) : ℂ) := by
    rw [← hq_inv, ← hq_dir, ramanujanP_qParam, ramanujanP_qParam]
    have hS_slash : (EisensteinSeries.E2 ∣[(2 : ℤ)] ModularGroup.S) τ =
        -(y : ℂ) ^ 2 * EisensteinSeries.E2 τ' := by
      rw [ModularForm.SL_slash_apply, hS_act, hdenom, zpow_neg, zpow_two]
      field_simp [hyc]; rw [Complex.I_sq]; ring
    have hS_eq := congrFun
      (ModularForm.E2_slash_eq_add_twelve_smul_slAutomorphicDefect ModularGroup.S) τ
    rw [hS_slash, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ModularForm.slAutomorphicDefect_apply, hdenom] at hS_eq
    have hc : (ModularGroup.S 1 0 : ℂ) = 1 := by simp [ModularGroup.S]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hterm : (12 : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (1 / (Complex.I / (y : ℂ)))) =
        -6 * (y : ℂ) / (Real.pi : ℂ) := by
      field_simp [hpi, hyc]; rw [Complex.I_sq]; ring
    rw [hc, hterm] at hS_eq
    linear_combination -hS_eq
  have hQ : ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ) =
      (y : ℂ) ^ 4 * ramanujanQ (Real.exp (-2 * Real.pi * y) : ℂ) := by
    rw [← hq_inv, ← hq_dir, ramanujanQ_qParam, ramanujanQ_qParam]
    have hslash := congrFun (SlashInvariantFormClass.slash_action_eq E₄
      (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩) τ
    change (⇑E₄ ∣[(4 : ℤ)] ModularGroup.S) τ = E₄ τ at hslash
    rw [ModularForm.SL_slash_apply, hS_act, hdenom] at hslash
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hpow : (Complex.I / (y : ℂ)) ^ (-(4 : ℤ)) = (y : ℂ) ^ 4 := by
      rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, div_pow, hI4]
      field_simp [hyc]
    rw [hpow, mul_comm] at hslash
    exact hslash.symm
  have hR : ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ) =
      -(y : ℂ) ^ 6 * ramanujanR (Real.exp (-2 * Real.pi * y) : ℂ) := by
    rw [← hq_inv, ← hq_dir, ramanujanR_qParam, ramanujanR_qParam]
    have hslash := congrFun (SlashInvariantFormClass.slash_action_eq E₆
      (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩) τ
    change (⇑E₆ ∣[(6 : ℤ)] ModularGroup.S) τ = E₆ τ at hslash
    rw [ModularForm.SL_slash_apply, hS_act, hdenom] at hslash
    have hI6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    have hpow : (Complex.I / (y : ℂ)) ^ (-(6 : ℤ)) = -(y : ℂ) ^ 6 := by
      rw [zpow_neg, show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast, div_pow, hI6]
      field_simp [hyc]
    rw [hpow, mul_comm] at hslash
    exact hslash.symm
  exact ⟨hP, hQ, hR⟩

private lemma poly_aeval_eval (p : Fin 3 → Polynomial ℂ) (y : ℂ)
    (F : MvPolynomial (Fin 3) ℚ) :
    (MvPolynomial.aeval p F).eval y = MvPolynomial.aeval (fun i ↦ (p i).eval y) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

private lemma exp_neg_two_pi_mul_le_half {y : ℝ} (hy : 4 ≤ y) :
    Real.exp (-2 * Real.pi * y) ≤ 1 / 2 := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hle : -2 * Real.pi * y ≤ -1 := by nlinarith
  calc Real.exp (-2 * Real.pi * y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr hle
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp1.le
    _ = 1 / 2 := by norm_num

private lemma norm_exp_neg_two_pi_mul_lt_one {y : ℝ} (hy : 0 < y) :
    ‖(Real.exp (-2 * Real.pi * y) : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma norm_exp_neg_two_pi_div_lt_one {y : ℝ} (hy : 0 < y) :
    ‖(Real.exp (-2 * Real.pi / y) : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hy

private lemma norm_tsum_sigma_tail_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 4 ≤ y →
      ‖∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) *
        (Real.exp (-2 * Real.pi * y) : ℂ) ^ (n : ℕ)‖ ≤ C * Real.exp (-2 * Real.pi * y) := by
  have hsum_maj : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := by
    have h0 := (@summable_pnat_pow_geom (k + 1) (1 / 2) (by norm_num) (by norm_num)).mul_left
      (2 : ℝ)
    refine h0.congr fun n ↦ ?_
    have hpow : (1 / 2 : ℝ) ^ (n : ℕ) = (1 / 2 : ℝ) ^ ((n : ℕ) - 1) * (1 / 2 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel n.pos]
    rw [hpow]; ring
  set C : ℝ := ∑' n : ℕ+, (n : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ ((n : ℕ) - 1)
  have hC0 : 0 ≤ C := tsum_nonneg fun n ↦ by positivity
  refine ⟨C, hC0, fun y hy ↦ ?_⟩
  set q : ℂ := (Real.exp (-2 * Real.pi * y) : ℂ)
  have hq_norm : ‖q‖ = Real.exp (-2 * Real.pi * y) :=
    Complex.norm_of_nonneg (Real.exp_pos _).le
  have hq_half : ‖q‖ ≤ 1 / 2 := hq_norm.symm ▸ exp_neg_two_pi_mul_le_half hy
  have hterm_maj : ∀ n : ℕ+, ‖(ArithmeticFunction.sigma k n : ℂ) * q ^ ((n : ℕ) - 1)‖ ≤
      (n : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := by
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_sigma_le k n) (pow_le_pow_left₀ (norm_nonneg _) hq_half _)
      (pow_nonneg (norm_nonneg _) _) (by positivity)
  have hsum_tail : Summable fun n : ℕ+ ↦
      (ArithmeticFunction.sigma k n : ℂ) * q ^ ((n : ℕ) - 1) :=
    Summable.of_norm_bounded hsum_maj hterm_maj
  have hfactor : (∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * q ^ (n : ℕ)) =
      q * ∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * q ^ ((n : ℕ) - 1) := by
    rw [← hsum_tail.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpow : q ^ (n : ℕ) = q * q ^ ((n : ℕ) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel n.pos]
    rw [hpow]; ring
  rw [hfactor, norm_mul, hq_norm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc ‖∑' n : ℕ+, (ArithmeticFunction.sigma k n : ℂ) * q ^ ((n : ℕ) - 1)‖
      ≤ ∑' n : ℕ+, ‖(ArithmeticFunction.sigma k n : ℂ) * q ^ ((n : ℕ) - 1)‖ :=
        norm_tsum_le_tsum_norm hsum_tail.norm
    _ ≤ C := hsum_tail.norm.tsum_le_tsum hterm_maj hsum_maj

private lemma norm_ramanujanPQR_sub_one_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 4 ≤ y →
      ‖ramanujanP (Real.exp (-2 * Real.pi * y) : ℂ) - 1‖ ≤ C * Real.exp (-2 * Real.pi * y) ∧
      ‖ramanujanQ (Real.exp (-2 * Real.pi * y) : ℂ) - 1‖ ≤ C * Real.exp (-2 * Real.pi * y) ∧
      ‖ramanujanR (Real.exp (-2 * Real.pi * y) : ℂ) - 1‖ ≤ C * Real.exp (-2 * Real.pi * y) := by
  obtain ⟨C1, hC1, h1⟩ := norm_tsum_sigma_tail_le 1
  obtain ⟨C3, hC3, h3⟩ := norm_tsum_sigma_tail_le 3
  obtain ⟨C5, hC5, h5⟩ := norm_tsum_sigma_tail_le 5
  set C : ℝ := 504 * (C1 + C3 + C5)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · have hq := norm_exp_neg_two_pi_mul_lt_one (by linarith : 0 < y)
    rw [ramanujanP_eq_tsum hq, sub_sub_cancel_left, norm_neg, norm_mul]
    have hnorm24 : ‖(24 : ℂ)‖ = 24 := by norm_num
    rw [hnorm24]
    calc 24 * ‖∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
            (Real.exp (-2 * Real.pi * y) : ℂ) ^ (n : ℕ)‖
        ≤ 24 * (C1 * Real.exp (-2 * Real.pi * y)) := by gcongr; exact h1 y hy
      _ ≤ C * Real.exp (-2 * Real.pi * y) := by
          have hexp : 0 ≤ Real.exp (-2 * Real.pi * y) := (Real.exp_pos _).le
          nlinarith
  · have hq := norm_exp_neg_two_pi_mul_lt_one (by linarith : 0 < y)
    rw [ramanujanQ_eq_tsum hq, add_sub_cancel_left, norm_mul]
    have hnorm240 : ‖(240 : ℂ)‖ = 240 := by norm_num
    rw [hnorm240]
    calc 240 * ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
            (Real.exp (-2 * Real.pi * y) : ℂ) ^ (n : ℕ)‖
        ≤ 240 * (C3 * Real.exp (-2 * Real.pi * y)) := by gcongr; exact h3 y hy
      _ ≤ C * Real.exp (-2 * Real.pi * y) := by
          have hexp : 0 ≤ Real.exp (-2 * Real.pi * y) := (Real.exp_pos _).le
          nlinarith
  · have hq := norm_exp_neg_two_pi_mul_lt_one (by linarith : 0 < y)
    rw [ramanujanR_eq_tsum hq, sub_sub_cancel_left, norm_neg, norm_mul]
    have hnorm504 : ‖(504 : ℂ)‖ = 504 := by norm_num
    rw [hnorm504]
    calc 504 * ‖∑' n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) *
            (Real.exp (-2 * Real.pi * y) : ℂ) ^ (n : ℕ)‖
        ≤ 504 * (C5 * Real.exp (-2 * Real.pi * y)) := by gcongr; exact h5 y hy
      _ ≤ C * Real.exp (-2 * Real.pi * y) := by
          have hexp : 0 ≤ Real.exp (-2 * Real.pi * y) := (Real.exp_pos _).le
          nlinarith

private lemma norm_u_vec_le (y : ℝ) (hy : 4 ≤ y) (i : Fin 3) :
    ‖(![6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2,
      (y : ℂ) ^ 4, -(y : ℂ) ^ 6] : Fin 3 → ℂ) i‖ ≤ 4 * y ^ 6 := by
  have hy0 : 0 ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change ‖6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2‖ ≤ 4 * y ^ 6
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have h6pi : ‖6 / (Real.pi : ℂ) * (y : ℂ)‖ ≤ 3 * y := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_of_nonneg hy0]
      have hdiv : 6 / Real.pi ≤ 3 := by rw [div_le_iff₀ Real.pi_pos]; linarith
      exact mul_le_mul_of_nonneg_right hdiv hy0
    have hy2norm : ‖(y : ℂ) ^ 2‖ = y ^ 2 := by
      rw [norm_pow, Complex.norm_of_nonneg hy0]
    have hp1 : y ≤ y ^ 6 := by simpa using pow_le_pow_right₀ hy1 (by decide : 1 ≤ 6)
    have hp2 : y ^ 2 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by decide : 2 ≤ 6)
    calc ‖6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2‖
        ≤ ‖6 / (Real.pi : ℂ) * (y : ℂ)‖ + ‖(y : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ 3 * y + y ^ 2 := by rw [hy2norm]; linarith
      _ ≤ 4 * y ^ 6 := by linarith
  · change ‖(y : ℂ) ^ 4‖ ≤ 4 * y ^ 6
    have hy6_nonneg : 0 ≤ y ^ 6 := by positivity
    have hp4 : y ^ 4 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by decide : 4 ≤ 6)
    calc ‖(y : ℂ) ^ 4‖ = y ^ 4 := by rw [norm_pow, Complex.norm_of_nonneg hy0]
      _ ≤ y ^ 6 := hp4
      _ ≤ 4 * y ^ 6 := by linarith
  · change ‖-(y : ℂ) ^ 6‖ ≤ 4 * y ^ 6
    have hy6_nonneg : 0 ≤ y ^ 6 := by positivity
    calc ‖-(y : ℂ) ^ 6‖ = y ^ 6 := by rw [norm_neg, norm_pow, Complex.norm_of_nonneg hy0]
      _ ≤ 4 * y ^ 6 := by linarith

private lemma mvPolynomial_eval_u_bound (F : MvPolynomial (Fin 3) ℚ) :
    ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ y : ℝ, 4 ≤ y →
      ‖MvPolynomial.aeval (![6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2,
        (y : ℂ) ^ 4, -(y : ℂ) ^ 6] : Fin 3 → ℂ) F‖ ≤ D * y ^ N := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖(a : ℂ)‖, 0, norm_nonneg _, fun y _ ↦ ?_⟩
    simp
  | add a b ha hb =>
    obtain ⟨D1, N1, hD1, ha'⟩ := ha
    obtain ⟨D2, N2, hD2, hb'⟩ := hb
    refine ⟨D1 + D2, max N1 N2, add_nonneg hD1 hD2, fun y hy ↦ ?_⟩
    have hy1 : 1 ≤ y := by linarith
    have hp1 : y ^ N1 ≤ y ^ max N1 N2 := pow_le_pow_right₀ hy1 (le_max_left N1 N2)
    have hp2 : y ^ N2 ≤ y ^ max N1 N2 := pow_le_pow_right₀ hy1 (le_max_right N1 N2)
    calc ‖MvPolynomial.aeval _ (a + b)‖
        ≤ ‖MvPolynomial.aeval _ a‖ + ‖MvPolynomial.aeval _ b‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ D1 * y ^ N1 + D2 * y ^ N2 := add_le_add (ha' y hy) (hb' y hy)
      _ ≤ D1 * y ^ max N1 N2 + D2 * y ^ max N1 N2 := by gcongr
      _ = (D1 + D2) * y ^ max N1 N2 := by ring
  | mul_X a i ha =>
    obtain ⟨D1, N1, hD1, ha'⟩ := ha
    refine ⟨4 * D1, N1 + 6, by positivity, fun y hy ↦ ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, norm_mul]
    calc ‖MvPolynomial.aeval _ a‖ * ‖(![6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2,
            (y : ℂ) ^ 4, -(y : ℂ) ^ 6] : Fin 3 → ℂ) i‖
        ≤ (D1 * y ^ N1) * (4 * y ^ 6) :=
          mul_le_mul (ha' y hy) (norm_u_vec_le y hy i) (norm_nonneg _) (by positivity)
      _ = 4 * D1 * y ^ (N1 + 6) := by rw [pow_add]; ring

private lemma ramanujanPhi_one_one_poly_approx (F : MvPolynomial (Fin 3) ℚ) :
    ∃ (Q : Polynomial ℂ) (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ y : ℝ, 4 ≤ y →
      ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)‖ ≤
        C * y ^ M * Real.exp (-2 * Real.pi * y) := by
  let p₀ : Fin 3 → Polynomial ℂ :=
    ![Polynomial.C (6 / (Real.pi : ℂ)) * Polynomial.X - Polynomial.X ^ 2,
      Polynomial.X ^ 4, -Polynomial.X ^ 6]
  set Q : Polynomial ℂ := MvPolynomial.aeval p₀ F
  obtain ⟨C0, hC0, hPQR⟩ := norm_ramanujanPQR_sub_one_le
  have hmain : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ y : ℝ, 4 ≤ y →
      ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F -
        MvPolynomial.aeval (![6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2,
          (y : ℂ) ^ 4, -(y : ℂ) ^ 6] : Fin 3 → ℂ) F‖ ≤
        C * y ^ M * Real.exp (-2 * Real.pi * y) := by
    induction F using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, 0, le_rfl, fun y _ ↦ ?_⟩
      simp
    | add a b ha hb =>
      obtain ⟨C1, M1, hC1, ha'⟩ := ha
      obtain ⟨C2, M2, hC2, hb'⟩ := hb
      refine ⟨C1 + C2, max M1 M2, add_nonneg hC1 hC2, fun y hy ↦ ?_⟩
      have hy1 : 1 ≤ y := by linarith
      have hexp : 0 ≤ Real.exp (-2 * Real.pi * y) := (Real.exp_pos _).le
      have hp1 : y ^ M1 ≤ y ^ max M1 M2 := pow_le_pow_right₀ hy1 (le_max_left M1 M2)
      have hp2 : y ^ M2 ≤ y ^ max M1 M2 := pow_le_pow_right₀ hy1 (le_max_right M1 M2)
      rw [map_add, map_add, add_sub_add_comm]
      calc ‖(MvPolynomial.aeval _ a - MvPolynomial.aeval _ a) +
              (MvPolynomial.aeval _ b - MvPolynomial.aeval _ b)‖
          ≤ ‖MvPolynomial.aeval _ a - MvPolynomial.aeval _ a‖ +
              ‖MvPolynomial.aeval _ b - MvPolynomial.aeval _ b‖ := norm_add_le _ _
        _ ≤ C1 * y ^ M1 * Real.exp (-2 * Real.pi * y) +
              C2 * y ^ M2 * Real.exp (-2 * Real.pi * y) := add_le_add (ha' y hy) (hb' y hy)
        _ ≤ C1 * y ^ max M1 M2 * Real.exp (-2 * Real.pi * y) +
              C2 * y ^ max M1 M2 * Real.exp (-2 * Real.pi * y) := by gcongr
        _ = (C1 + C2) * y ^ max M1 M2 * Real.exp (-2 * Real.pi * y) := by ring
    | mul_X a i ha =>
      obtain ⟨C1, M1, hC1, ha'⟩ := ha
      obtain ⟨D1, N1, hD1, ha_u⟩ := mvPolynomial_eval_u_bound a
      refine ⟨C1 * (4 + C0) + D1 * C0, max M1 N1 + 6, by positivity, fun y hy ↦ ?_⟩
      have hy0 : 0 ≤ y := by linarith
      have hy1 : 1 ≤ y := by linarith
      have hexp : 0 ≤ Real.exp (-2 * Real.pi * y) := (Real.exp_pos _).le
      have hexp1 : Real.exp (-2 * Real.pi * y) ≤ 1 := by
        linarith [exp_neg_two_pi_mul_le_half hy]
      obtain ⟨hPinv, hQinv, hRinv⟩ := ramanujanPQR_inv_real (by linarith : 0 < y)
      obtain ⟨hPsub, hQsub, hRsub⟩ := hPQR y hy
      set v : Fin 3 → ℂ := ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)]
      set u : Fin 3 → ℂ := ![6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2,
        (y : ℂ) ^ 4, -(y : ℂ) ^ 6]
      have hdiff_i : ‖v i - u i‖ ≤ C0 * y ^ 6 * Real.exp (-2 * Real.pi * y) := by
        rcases i with ⟨i, hi⟩
        interval_cases i
        · change ‖ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ) -
              (6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2)‖ ≤
              C0 * y ^ 6 * Real.exp (-2 * Real.pi * y)
          have hsub : ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ) -
              (6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2) =
              -(y : ℂ) ^ 2 * (ramanujanP (Real.exp (-2 * Real.pi * y) : ℂ) - 1) := by
            rw [hPinv]; ring
          rw [hsub, norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg hy0]
          have hp2 : y ^ 2 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by decide : 2 ≤ 6)
          calc y ^ 2 * ‖ramanujanP (Real.exp (-2 * Real.pi * y) : ℂ) - 1‖
              ≤ y ^ 2 * (C0 * Real.exp (-2 * Real.pi * y)) := by gcongr
            _ ≤ y ^ 6 * (C0 * Real.exp (-2 * Real.pi * y)) := by gcongr
            _ = C0 * y ^ 6 * Real.exp (-2 * Real.pi * y) := by ring
        · change ‖ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ) - (y : ℂ) ^ 4‖ ≤
              C0 * y ^ 6 * Real.exp (-2 * Real.pi * y)
          have hsub : ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ) - (y : ℂ) ^ 4 =
              (y : ℂ) ^ 4 * (ramanujanQ (Real.exp (-2 * Real.pi * y) : ℂ) - 1) := by
            rw [hQinv]; ring
          rw [hsub, norm_mul, norm_pow, Complex.norm_of_nonneg hy0]
          have hp4 : y ^ 4 ≤ y ^ 6 := pow_le_pow_right₀ hy1 (by decide : 4 ≤ 6)
          calc y ^ 4 * ‖ramanujanQ (Real.exp (-2 * Real.pi * y) : ℂ) - 1‖
              ≤ y ^ 4 * (C0 * Real.exp (-2 * Real.pi * y)) := by gcongr
            _ ≤ y ^ 6 * (C0 * Real.exp (-2 * Real.pi * y)) := by gcongr
            _ = C0 * y ^ 6 * Real.exp (-2 * Real.pi * y) := by ring
        · change ‖ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ) - (-(y : ℂ) ^ 6)‖ ≤
              C0 * y ^ 6 * Real.exp (-2 * Real.pi * y)
          have hsub : ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ) - (-(y : ℂ) ^ 6) =
              -(y : ℂ) ^ 6 * (ramanujanR (Real.exp (-2 * Real.pi * y) : ℂ) - 1) := by
            rw [hRinv]; ring
          rw [hsub, norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg hy0]
          calc y ^ 6 * ‖ramanujanR (Real.exp (-2 * Real.pi * y) : ℂ) - 1‖
              ≤ y ^ 6 * (C0 * Real.exp (-2 * Real.pi * y)) := by gcongr
            _ = C0 * y ^ 6 * Real.exp (-2 * Real.pi * y) := by ring
      have hu_i : ‖u i‖ ≤ 4 * y ^ 6 := norm_u_vec_le y hy i
      have hv_i : ‖v i‖ ≤ (4 + C0) * y ^ 6 := by
        calc ‖v i‖ = ‖u i + (v i - u i)‖ := by congr 1; ring
          _ ≤ ‖u i‖ + ‖v i - u i‖ := norm_add_le _ _
          _ ≤ 4 * y ^ 6 + C0 * y ^ 6 * Real.exp (-2 * Real.pi * y) := add_le_add hu_i hdiff_i
          _ ≤ 4 * y ^ 6 + C0 * y ^ 6 * 1 := by gcongr
          _ = (4 + C0) * y ^ 6 := by ring
      have hid : MvPolynomial.aeval v (a * MvPolynomial.X i) -
          MvPolynomial.aeval u (a * MvPolynomial.X i) =
          (MvPolynomial.aeval v a - MvPolynomial.aeval u a) * v i +
            MvPolynomial.aeval u a * (v i - u i) := by
        simp only [map_mul, MvPolynomial.aeval_X]; ring
      have hpM : y ^ M1 ≤ y ^ max M1 N1 := pow_le_pow_right₀ hy1 (le_max_left M1 N1)
      have hpN : y ^ N1 ≤ y ^ max M1 N1 := pow_le_pow_right₀ hy1 (le_max_right M1 N1)
      rw [hid]
      calc ‖(MvPolynomial.aeval v a - MvPolynomial.aeval u a) * v i +
              MvPolynomial.aeval u a * (v i - u i)‖
          ≤ ‖(MvPolynomial.aeval v a - MvPolynomial.aeval u a) * v i‖ +
              ‖MvPolynomial.aeval u a * (v i - u i)‖ := norm_add_le _ _
        _ = ‖MvPolynomial.aeval v a - MvPolynomial.aeval u a‖ * ‖v i‖ +
              ‖MvPolynomial.aeval u a‖ * ‖v i - u i‖ := by rw [norm_mul, norm_mul]
        _ ≤ (C1 * y ^ M1 * Real.exp (-2 * Real.pi * y)) * ((4 + C0) * y ^ 6) +
              (D1 * y ^ N1) * (C0 * y ^ 6 * Real.exp (-2 * Real.pi * y)) :=
            add_le_add (mul_le_mul (ha' y hy) hv_i (norm_nonneg _) (by positivity))
              (mul_le_mul (ha_u y hy) hdiff_i (norm_nonneg _) (by positivity))
        _ = (C1 * (4 + C0) * y ^ M1 + D1 * C0 * y ^ N1) * y ^ 6 * Real.exp (-2 * Real.pi * y) := by
            ring
        _ ≤ (C1 * (4 + C0) * y ^ max M1 N1 + D1 * C0 * y ^ max M1 N1) * y ^ 6 *
              Real.exp (-2 * Real.pi * y) := by gcongr
        _ = (C1 * (4 + C0) + D1 * C0) * y ^ (max M1 N1 + 6) * Real.exp (-2 * Real.pi * y) := by
            rw [pow_add]; ring
  obtain ⟨C, M, hC, hmain'⟩ := hmain
  refine ⟨Q, C, M, hC, fun y hy ↦ ?_⟩
  have hQeq : Q.eval (y : ℂ) = MvPolynomial.aeval (![6 / (Real.pi : ℂ) * (y : ℂ) - (y : ℂ) ^ 2,
      (y : ℂ) ^ 4, -(y : ℂ) ^ 6] : Fin 3 → ℂ) F := by
    rw [poly_aeval_eval]
    congr 1; ext i; fin_cases i <;> simp [p₀]
  rw [hQeq]
  exact hmain' y hy

private lemma polynomial_natDegree_le_two_of_div_cube (Q : Polynomial ℂ)
    (hlim : Tendsto (fun y : ℝ ↦ ‖Q.eval (y : ℂ)‖ / y ^ 3) atTop (𝓝 0)) :
    Q.natDegree ≤ 2 := by
  by_contra hdeg
  have hd3 : 3 ≤ Q.natDegree := by omega
  set d : ℕ := Q.natDegree
  have hind : ∀ m : ℕ, m ≤ d + 1 →
      Tendsto (fun y : ℝ ↦ ∑ i ∈ Finset.range m, Q.coeff i / (y : ℂ) ^ (d - i))
        atTop (𝓝 (∑ i ∈ Finset.range m, if i = d then Q.coeff d else 0)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact tendsto_const_nhds
    | succ k ih =>
      have hk : k ≤ d := by omega
      have ih' := ih (by omega)
      simp only [Finset.sum_range_succ]
      refine ih'.add ?_
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp only [Nat.sub_self, pow_zero, div_one, ↓reduceIte]
        exact tendsto_const_nhds
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.ne)]
        have hpos : 1 ≤ d - k := by omega
        have htend : Tendsto (fun y : ℝ ↦ ‖Q.coeff k‖ / y ^ (d - k)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun y : ℝ ↦ (y ^ (d - k))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
          simpa [div_eq_mul_inv] using hinv.const_mul ‖Q.coeff k‖
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
          ((eventually_ge_atTop (1 : ℝ)).mono fun y _ ↦ norm_nonneg _)
          ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
        have hy0 : 0 < y := by linarith
        rw [norm_div, norm_pow, Complex.norm_of_nonneg hy0.le]
  have hdiv_d : Tendsto (fun y : ℝ ↦ Q.eval (y : ℂ) / (y : ℂ) ^ d) atTop (𝓝 (Q.coeff d)) := by
    have hsum_eq : (fun y : ℝ ↦ Q.eval (y : ℂ) / (y : ℂ) ^ d) =ᶠ[atTop]
        (fun y : ℝ ↦ ∑ i ∈ Finset.range (d + 1), Q.coeff i / (y : ℂ) ^ (d - i)) := by
      refine (eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_
      dsimp only
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [Polynomial.eval_eq_sum_range (y : ℂ), Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (y : ℂ) ^ d = (y : ℂ) ^ i * (y : ℂ) ^ (d - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      rw [hpow]
      field_simp [hyc]
    have hind_d := hind (d + 1) le_rfl
    have hsum_lim : (∑ i ∈ Finset.range (d + 1), if i = d then Q.coeff d else 0) = Q.coeff d := by
      rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d (fun _ ↦ Q.coeff d)]
      simp
    rw [hsum_lim] at hind_d
    exact hind_d.congr' hsum_eq.symm
  have hnorm_d : Tendsto (fun y : ℝ ↦ ‖Q.eval (y : ℂ)‖ / y ^ d) atTop (𝓝 ‖Q.coeff d‖) := by
    have h1 := hdiv_d.norm
    refine h1.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
    have hy0 : 0 ≤ y := by linarith
    rw [norm_div, norm_pow, Complex.norm_of_nonneg hy0]
  have hnorm_zero : Tendsto (fun y : ℝ ↦ ‖Q.eval (y : ℂ)‖ / y ^ d) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ div_nonneg (norm_nonneg _)
        (pow_nonneg (by linarith) _))
      ((eventually_ge_atTop (1 : ℝ)).mono fun y hy ↦ ?_)
    have hy3 : 0 < y ^ 3 := pow_pos (by linarith) 3
    exact div_le_div_of_nonneg_left (norm_nonneg _) hy3 (pow_le_pow_right₀ hy hd3)
  have hcoeff_zero : ‖Q.coeff d‖ = 0 := tendsto_nhds_unique hnorm_d hnorm_zero
  have hd_pos : 0 < d := by omega
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [d, h] at hd_pos
  have hlead : Q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  exact hlead (norm_eq_zero.mp hcoeff_zero)

private lemma sigma_zero_le_add_div (n M : ℕ+) :
    ArithmeticFunction.sigma 0 n ≤ (M : ℕ) + (n : ℕ) / (M : ℕ) := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_zero, Finset.sum_const, smul_eq_mul, mul_one]
  set S₁ : Finset ℕ := (n : ℕ).divisors.filter (fun d ↦ d ≤ (M : ℕ))
  set S₂ : Finset ℕ := (n : ℕ).divisors.filter (fun d ↦ ¬ d ≤ (M : ℕ))
  have hsplit : (n : ℕ).divisors.card = S₁.card + S₂.card :=
    ((n : ℕ).divisors.card_filter_add_card_filter_not (fun d ↦ d ≤ (M : ℕ))).symm
  have hS1 : S₁.card ≤ (M : ℕ) := by
    have hsub : S₁ ⊆ Finset.Icc 1 (M : ℕ) := fun d hd ↦ by
      rw [Finset.mem_filter] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
    calc S₁.card ≤ (Finset.Icc 1 (M : ℕ)).card := Finset.card_le_card hsub
      _ = (M : ℕ) := by simp
  have hS2 : S₂.card ≤ (n : ℕ) / (M : ℕ) := by
    have hinj : ∀ d₁ ∈ S₂, ∀ d₂ ∈ S₂, (n : ℕ) / d₁ = (n : ℕ) / d₂ → d₁ = d₂ := by
      intro d₁ hd₁ d₂ hd₂ hdiv
      rw [Finset.mem_filter] at hd₁ hd₂
      have hd1_dvd : d₁ ∣ (n : ℕ) := Nat.dvd_of_mem_divisors hd₁.1
      have hd2_dvd : d₂ ∣ (n : ℕ) := Nat.dvd_of_mem_divisors hd₂.1
      have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hd₁.1
      have hq_pos : 0 < (n : ℕ) / d₁ :=
        Nat.div_pos (Nat.le_of_dvd n.pos hd1_dvd) hd1_pos
      have hm1 : d₁ * ((n : ℕ) / d₁) = (n : ℕ) := Nat.mul_div_cancel' hd1_dvd
      have hm2 : d₂ * ((n : ℕ) / d₂) = (n : ℕ) := Nat.mul_div_cancel' hd2_dvd
      rw [← hdiv] at hm2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (hm1.trans hm2.symm)
    have himg : S₂.image (fun d ↦ (n : ℕ) / d) ⊆ Finset.Icc 1 ((n : ℕ) / (M : ℕ)) := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      rw [Finset.mem_filter] at hd
      have hd_dvd : d ∣ (n : ℕ) := Nat.dvd_of_mem_divisors hd.1
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
      have hd_le : d ≤ (n : ℕ) := Nat.le_of_dvd n.pos hd_dvd
      have hM_le : (M : ℕ) ≤ d := by omega
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_left hM_le M.pos⟩
    calc S₂.card = (S₂.image (fun d ↦ (n : ℕ) / d)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ((n : ℕ) / (M : ℕ))).card := Finset.card_le_card himg
      _ = (n : ℕ) / (M : ℕ) := by simp
  omega

private lemma tsum_nat_add_one_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) * r ^ k) = (1 - r)⁻¹ ^ 2 := by
  have hg : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0 hr1
  have hmul : Summable fun x : ℕ × ℕ ↦ r ^ x.1 * r ^ x.2 :=
    hg.mul_of_nonneg hg (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  have hanti := hg.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hmul
  rw [tsum_geometric_of_lt_one hr0 hr1, ← sq] at hanti
  rw [hanti]
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ kl ∈ Finset.antidiagonal k, r ^ kl.1 * r ^ kl.2 = r ^ k := fun kl hkl ↦ by
    rw [← pow_add, Finset.mem_antidiagonal.mp hkl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

private lemma tsum_nat_add_one_sq_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, (k + 1 : ℝ) ^ 2 * r ^ k) ≤ 2 * (1 - r)⁻¹ ^ 3 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [tsum_eq_single 0 (fun k hk ↦ by simp [hk])]
    norm_num
  have hg : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0 hr1
  have hg1 : Summable fun k : ℕ ↦ (k + 1 : ℝ) * r ^ k := by
    have h0 := ((summable_pnat_pow_geom 1 hr0 hr1).comp_injective
      pnatSuccEquiv.injective).mul_left r⁻¹
    refine h0.congr fun k ↦ ?_
    simp only [Function.comp_def, coe_pnatSuccEquiv, Nat.cast_add, Nat.cast_one, pow_succ']
    field_simp [hr_pos.ne']
  have hg2 : Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ 2 * r ^ k := by
    have h0 := ((summable_pnat_pow_geom 2 hr0 hr1).comp_injective
      pnatSuccEquiv.injective).mul_left r⁻¹
    refine h0.congr fun k ↦ ?_
    simp only [Function.comp_def, coe_pnatSuccEquiv, Nat.cast_add, Nat.cast_one, pow_succ']
    field_simp [hr_pos.ne']
  have hmul : Summable fun x : ℕ × ℕ ↦ ((x.1 + 1 : ℝ) * r ^ x.1) * r ^ x.2 :=
    hg1.mul_of_nonneg hg (fun k ↦ by positivity) (fun k ↦ pow_nonneg hr0 _)
  have hanti := hg1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hmul
  rw [tsum_nat_add_one_mul_geom hr0 hr1, tsum_geometric_of_lt_one hr0 hr1,
    show (1 - r)⁻¹ ^ 2 * (1 - r)⁻¹ = (1 - r)⁻¹ ^ 3 by ring] at hanti
  have hterm_eq : ∀ k : ℕ,
      (∑ kl ∈ Finset.antidiagonal k, ((kl.1 + 1 : ℝ) * r ^ kl.1) * r ^ kl.2) =
        (∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) * r ^ k := fun k ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hkl]
  have hdouble_eq : ∀ k : ℕ,
      2 * (∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) = (k + 1 : ℝ) * (k + 2 : ℝ) := by
    intro k
    have hswap : (∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) =
        ∑ kl ∈ Finset.antidiagonal k, (kl.2 + 1 : ℝ) := by
      refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun kl ↦ ?_) (fun _ _ ↦ rfl)
      simp [add_comm]
    calc 2 * (∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ))
        = (∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) +
            (∑ kl ∈ Finset.antidiagonal k, (kl.2 + 1 : ℝ)) := by rw [← hswap]; ring
      _ = ∑ kl ∈ Finset.antidiagonal k, ((kl.1 + 1 : ℝ) + (kl.2 + 1 : ℝ)) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _kl ∈ Finset.antidiagonal k, (k + 2 : ℝ) := by
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          have hadd : (kl.1 : ℝ) + (kl.2 : ℝ) = (k : ℝ) := by
            exact_mod_cast Finset.mem_antidiagonal.mp hkl
          linarith
      _ = (k + 1 : ℝ) * (k + 2 : ℝ) := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast; ring
  have hanti_sum : Summable fun k : ℕ ↦
      ∑ kl ∈ Finset.antidiagonal k, ((kl.1 + 1 : ℝ) * r ^ kl.1) * r ^ kl.2 := by
    refine Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (fun k ↦ ?_) hg2
    rw [hterm_eq k]
    have hd := hdouble_eq k
    have hle1 : (∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) ≤ (k + 1 : ℝ) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr0 _)
  rw [hanti, ← hanti_sum.tsum_mul_left]
  refine hg2.tsum_le_tsum (fun k ↦ ?_) (hanti_sum.mul_left 2)
  rw [hterm_eq k]
  have hd := hdouble_eq k
  have hsq : (k + 1 : ℝ) ^ 2 ≤ 2 * ∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ) := by
    rw [hd]; nlinarith
  calc (k + 1 : ℝ) ^ 2 * r ^ k
      ≤ (2 * ∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) * r ^ k :=
        mul_le_mul_of_nonneg_right hsq (pow_nonneg hr0 _)
    _ = 2 * ((∑ kl ∈ Finset.antidiagonal k, (kl.1 + 1 : ℝ)) * r ^ k) := by ring

private lemma tendsto_ramanujanPhi_one_one_div_cube :
    Tendsto (fun y : ℝ ↦ ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)‖ / y ^ 3)
      atTop (𝓝 0) := by
  set C1 : ℝ := (3 / (2 * Real.pi)) ^ 2
  set C2 : ℝ := 2 * (3 / (2 * Real.pi)) ^ 3
  have hC2_pos : 0 < C2 := by positivity
  have hbound : ∀ (M : ℕ+) (y : ℝ), 4 ≤ y →
      ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)‖ / y ^ 3 ≤
        (M : ℝ) * C1 / y + C2 / (M : ℝ) := by
    intro M y hy
    have hy0 : 0 < y := by linarith
    set r : ℝ := Real.exp (-2 * Real.pi / y)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hy0
    have hq : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_of_nonneg hr0]; exact hr1
    have hnorm_le : ‖ramanujanPhi 1 1 (r : ℂ)‖ ≤
        ∑' n : ℕ+, (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ) := by
      rw [ramanujanPhi_apply]
      calc ‖∑' n : ℕ+, (n : ℂ) ^ 1 * (ArithmeticFunction.sigma (1 - 1) n : ℂ) *
              (r : ℂ) ^ (n : ℕ)‖
          ≤ ∑' n : ℕ+, ‖(n : ℂ) ^ 1 * (ArithmeticFunction.sigma (1 - 1) n : ℂ) *
              (r : ℂ) ^ (n : ℕ)‖ :=
            norm_tsum_le_tsum_norm (summable_ramanujanPhi_term 1 1 hq).norm
        _ = ∑' n : ℕ+, (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ) := by
            refine tsum_congr fun n ↦ ?_
            simp only [Nat.sub_self, pow_one, norm_mul, norm_pow, Complex.norm_natCast,
              Complex.norm_of_nonneg hr0]
    have hterm_le : ∀ n : ℕ+, (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ) ≤
        (M : ℝ) * ((n : ℝ) * r ^ (n : ℕ)) + (1 / (M : ℝ)) * ((n : ℝ) ^ 2 * r ^ (n : ℕ)) := by
      intro n
      have hsigN := sigma_zero_le_add_div n M
      have hsigR : (ArithmeticFunction.sigma 0 n : ℝ) ≤
          (M : ℝ) + ((n : ℕ) / (M : ℕ) : ℕ) := by
        exact_mod_cast hsigN
      have hdivR : (((n : ℕ) / (M : ℕ) : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
      have hsig' : (ArithmeticFunction.sigma 0 n : ℝ) ≤ (M : ℝ) + (n : ℝ) / (M : ℝ) :=
        hsigR.trans (add_le_add_right hdivR (M : ℝ))
      have hn0 : 0 ≤ (n : ℝ) * r ^ (n : ℕ) := by positivity
      calc (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ)
          = (ArithmeticFunction.sigma 0 n : ℝ) * ((n : ℝ) * r ^ (n : ℕ)) := by ring
        _ ≤ ((M : ℝ) + (n : ℝ) / (M : ℝ)) * ((n : ℝ) * r ^ (n : ℕ)) :=
            mul_le_mul_of_nonneg_right hsig' hn0
        _ = (M : ℝ) * ((n : ℝ) * r ^ (n : ℕ)) +
              (1 / (M : ℝ)) * ((n : ℝ) ^ 2 * r ^ (n : ℕ)) := by ring
    have hs1 : Summable fun n : ℕ+ ↦ (n : ℝ) * r ^ (n : ℕ) := by
      simpa [pow_one] using summable_pnat_pow_geom 1 hr0 hr1
    have hs2 : Summable fun n : ℕ+ ↦ (n : ℝ) ^ 2 * r ^ (n : ℕ) :=
      summable_pnat_pow_geom 2 hr0 hr1
    have hs_lhs : Summable fun n : ℕ+ ↦
        (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ) :=
      Summable.of_nonneg_of_le (fun n ↦ by positivity) hterm_le
        ((hs1.mul_left _).add (hs2.mul_left _))
    have htsum_bound : (∑' n : ℕ+, (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ)) ≤
        (M : ℝ) * (∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ)) +
          (1 / (M : ℝ)) * (∑' n : ℕ+, (n : ℝ) ^ 2 * r ^ (n : ℕ)) := by
      rw [← hs1.tsum_mul_left (M : ℝ), ← hs2.tsum_mul_left (1 / (M : ℝ)),
        ← (hs1.mul_left (M : ℝ)).tsum_add (hs2.mul_left (1 / (M : ℝ)))]
      exact hs_lhs.tsum_le_tsum hterm_le ((hs1.mul_left _).add (hs2.mul_left _))
    have hp1_le : (∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ)) ≤ (1 - r)⁻¹ ^ 2 := by
      have hs1' : Summable fun n : ℕ+ ↦ (n : ℝ) * r ^ ((n : ℕ) - 1) := by
        refine (hs1.mul_left r⁻¹).congr fun n ↦ ?_
        have hr_pos : 0 < r := Real.exp_pos _
        have hpow : r ^ (n : ℕ) = r * r ^ ((n : ℕ) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel n.pos]
        rw [hpow, ← mul_assoc, mul_comm r⁻¹ (n : ℝ), mul_assoc, ← mul_assoc r⁻¹ r,
          inv_mul_cancel₀ hr_pos.ne', one_mul]
      have hrew : (∑' n : ℕ+, (n : ℝ) * r ^ ((n : ℕ) - 1)) =
          ∑' k : ℕ, (k + 1 : ℝ) * r ^ k := by
        rw [← pnatSuccEquiv.tsum_eq (fun n : ℕ+ ↦ (n : ℝ) * r ^ ((n : ℕ) - 1))]
        refine tsum_congr fun k ↦ ?_
        simp only [coe_pnatSuccEquiv, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      have hle_nat : (∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ)) ≤
          ∑' n : ℕ+, (n : ℝ) * r ^ ((n : ℕ) - 1) :=
        hs1.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0 hr1.le (Nat.sub_le (n : ℕ) 1)) (Nat.cast_nonneg _)) hs1'
      exact (hle_nat.trans_eq hrew).trans_eq (tsum_nat_add_one_mul_geom hr0 hr1)
    have hp2_le : (∑' n : ℕ+, (n : ℝ) ^ 2 * r ^ (n : ℕ)) ≤ 2 * (1 - r)⁻¹ ^ 3 := by
      have hs2' : Summable fun n : ℕ+ ↦ (n : ℝ) ^ 2 * r ^ ((n : ℕ) - 1) := by
        refine (hs2.mul_left r⁻¹).congr fun n ↦ ?_
        have hr_pos : 0 < r := Real.exp_pos _
        have hpow : r ^ (n : ℕ) = r * r ^ ((n : ℕ) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel n.pos]
        rw [hpow, ← mul_assoc, mul_comm r⁻¹ ((n : ℝ) ^ 2), mul_assoc, ← mul_assoc r⁻¹ r,
          inv_mul_cancel₀ hr_pos.ne', one_mul]
      have hrew : (∑' n : ℕ+, (n : ℝ) ^ 2 * r ^ ((n : ℕ) - 1)) =
          ∑' k : ℕ, (k + 1 : ℝ) ^ 2 * r ^ k := by
        rw [← pnatSuccEquiv.tsum_eq (fun n : ℕ+ ↦ (n : ℝ) ^ 2 * r ^ ((n : ℕ) - 1))]
        refine tsum_congr fun k ↦ ?_
        simp only [coe_pnatSuccEquiv, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      have hle_nat : (∑' n : ℕ+, (n : ℝ) ^ 2 * r ^ (n : ℕ)) ≤
          ∑' n : ℕ+, (n : ℝ) ^ 2 * r ^ ((n : ℕ) - 1) :=
        hs2.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0 hr1.le (Nat.sub_le (n : ℕ) 1)) (by positivity)) hs2'
      exact (hle_nat.trans_eq hrew).trans (tsum_nat_add_one_sq_mul_geom_le hr0 hr1)
    have hinv_le : (1 - r)⁻¹ ≤ (3 / (2 * Real.pi)) * y := by
      set t : ℝ := 2 * Real.pi / y
      have ht_pos : 0 < t := div_pos (by positivity) hy0
      have ht_le : t ≤ 2 := by
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        rw [div_le_iff₀ hy0]; linarith
      have hexp_ge : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hr_eq : r = (Real.exp t)⁻¹ := by
        simp only [r, t, ← Real.exp_neg]; congr 1; ring
      have hr_le : r ≤ (1 + t)⁻¹ := by
        rw [hr_eq]; exact inv_anti₀ (by linarith) hexp_ge
      have h1r : t / 3 ≤ 1 - r := by
        have h1t : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ (by linarith)
        have hsub : 1 - (1 + t)⁻¹ = t / (1 + t) := by
          field_simp [show 1 + t ≠ 0 by linarith]; ring
        have hdiv3 : t / 3 ≤ t / (1 + t) :=
          div_le_div_of_nonneg_left ht_pos.le (by linarith) (by linarith)
        linarith
      have ht3_pos : 0 < t / 3 := by positivity
      calc (1 - r)⁻¹ ≤ (t / 3)⁻¹ := inv_anti₀ ht3_pos h1r
        _ = (3 / (2 * Real.pi)) * y := by simp only [t]; field_simp [Real.pi_ne_zero, hy0.ne']
    have hinv_nonneg : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr1.le)
    have hnum_le : ‖ramanujanPhi 1 1 (r : ℂ)‖ ≤
        (M : ℝ) * C1 * y ^ 2 + (1 / (M : ℝ)) * C2 * y ^ 3 := by
      calc ‖ramanujanPhi 1 1 (r : ℂ)‖
          ≤ ∑' n : ℕ+, (n : ℝ) * (ArithmeticFunction.sigma 0 n : ℝ) * r ^ (n : ℕ) := hnorm_le
        _ ≤ (M : ℝ) * (∑' n : ℕ+, (n : ℝ) * r ^ (n : ℕ)) +
              (1 / (M : ℝ)) * (∑' n : ℕ+, (n : ℝ) ^ 2 * r ^ (n : ℕ)) := htsum_bound
        _ ≤ (M : ℝ) * (1 - r)⁻¹ ^ 2 + (1 / (M : ℝ)) * (2 * (1 - r)⁻¹ ^ 3) :=
            add_le_add (mul_le_mul_of_nonneg_left hp1_le (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hp2_le (by positivity))
        _ ≤ (M : ℝ) * ((3 / (2 * Real.pi)) * y) ^ 2 +
              (1 / (M : ℝ)) * (2 * ((3 / (2 * Real.pi)) * y) ^ 3) := by
            gcongr
        _ = (M : ℝ) * C1 * y ^ 2 + (1 / (M : ℝ)) * C2 * y ^ 3 := by
            simp only [C1, C2]; ring
    calc ‖ramanujanPhi 1 1 (r : ℂ)‖ / y ^ 3
        ≤ ((M : ℝ) * C1 * y ^ 2 + (1 / (M : ℝ)) * C2 * y ^ 3) / y ^ 3 :=
          div_le_div_of_nonneg_right hnum_le (pow_nonneg hy0.le 3)
      _ = (M : ℝ) * C1 / y + C2 / (M : ℝ) := by
          field_simp [hy0.ne', show (M : ℝ) ≠ 0 by positivity]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M_nat, hM_nat⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (C2 + 1)) by positivity)
  set M : ℕ+ := ⟨M_nat + 1, Nat.succ_pos M_nat⟩
  have hM_bound : C2 / (M : ℝ) < ε / 2 := by
    have hM1 : ((M_nat : ℝ) + 1)⁻¹ < ε / (2 * (C2 + 1)) := by
      simpa [one_div] using hM_nat
    have hMcast : (M : ℝ) = (M_nat : ℝ) + 1 := by simp [M]
    rw [hMcast, div_eq_mul_inv]
    have hC2_lt : C2 < C2 + 1 := lt_add_one C2
    have hmul1 : C2 * ((M_nat : ℝ) + 1)⁻¹ < (C2 + 1) * (ε / (2 * (C2 + 1))) :=
      mul_lt_mul'' hC2_lt hM1 hC2_pos.le (by positivity)
    have hring : (C2 + 1) * (ε / (2 * (C2 + 1))) = ε / 2 := by
      field_simp [show C2 + 1 ≠ 0 by positivity]
    linarith
  refine ⟨max 4 (4 * (M : ℝ) * C1 / ε), fun y hy ↦ ?_⟩
  have hy4 : 4 ≤ y := (le_max_left _ _).trans hy
  have hy_eps : 4 * (M : ℝ) * C1 / ε ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := by linarith
  have hMC_bound : (M : ℝ) * C1 / y < ε / 2 := by
    have h1 : (M : ℝ) * C1 ≤ (ε / 4) * y := by
      have hmul := mul_le_mul_of_nonneg_right hy_eps hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at hmul
      linarith
    calc (M : ℝ) * C1 / y ≤ ((ε / 4) * y) / y := div_le_div_of_nonneg_right h1 hy0.le
      _ = ε / 4 := by field_simp [hy0.ne']
      _ < ε / 2 := by linarith
  have hle : ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)‖ / y ^ 3 < ε := by
    linarith [hbound M y hy4]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hy0.le 3))]
  exact hle

private lemma sum_Icc_nat_ge_sq_div_two :
    ∀ N : ℕ, (N : ℝ) ^ 2 / 2 ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)
  | 0 => by simp
  | N + 1 => by
    have ih := sum_Icc_nat_ge_sq_div_two N
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    have hinsert : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hinsert, Finset.sum_insert hnot]
    push_cast
    nlinarith

private lemma ramanujanPhi_one_one_harmonic_le (K : ℕ) (hK : 1 ≤ K) :
    ∃ Y : ℝ, 4 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
      (y ^ 2 / (256 * Real.pi ^ 2)) * (∑ k ∈ Finset.range K, (1 : ℝ) / (k + 1)) ≤
        (ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)).re := by
  refine ⟨8 * Real.pi * (K : ℝ), ?_, fun y hy ↦ ?_⟩
  · have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have hKR : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
    nlinarith
  · have hy0 : 0 < y := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hKR : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
      nlinarith
    set q : ℂ := (Real.exp (-2 * Real.pi / y) : ℂ)
    have hq : ‖q‖ < 1 := norm_exp_neg_two_pi_div_lt_one hy0
    have hdouble := ramanujanPhi_eq_double_tsum (by omega : 1 ≤ 1) hq
    set r : ℝ := Real.exp (-2 * Real.pi / y)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hy0
    have hsqrt_nonneg : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
    have hsqrt_lt : Real.sqrt r < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hr0 hr1
    have hs_sqrt : Summable fun a : ℕ+ ↦ (a : ℝ) * (Real.sqrt r) ^ (a : ℕ) := by
      simpa [pow_one] using summable_pnat_pow_geom 1 hsqrt_nonneg hsqrt_lt
    have hprod_real : Summable fun p : ℕ+ × ℕ+ ↦
        (p.1 : ℝ) * (p.2 : ℝ) * r ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
      refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
        (hs_sqrt.mul_of_nonneg hs_sqrt (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      have hab : (p.1 : ℕ) + (p.2 : ℕ) ≤ 2 * ((p.1 : ℕ) * (p.2 : ℕ)) := by
        have h1 : 1 ≤ (p.1 : ℕ) := p.1.pos
        have h2 : 1 ≤ (p.2 : ℕ) := p.2.pos
        nlinarith
      have hpow_le : r ^ ((p.1 : ℕ) * (p.2 : ℕ)) ≤
          (Real.sqrt r) ^ (p.1 : ℕ) * (Real.sqrt r) ^ (p.2 : ℕ) := by
        have hsq : r = Real.sqrt r ^ 2 := (Real.sq_sqrt hr0).symm
        calc r ^ ((p.1 : ℕ) * (p.2 : ℕ))
            = (Real.sqrt r ^ 2) ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by rw [← hsq]
          _ = (Real.sqrt r) ^ (2 * ((p.1 : ℕ) * (p.2 : ℕ))) := by rw [← pow_mul]
          _ ≤ (Real.sqrt r) ^ ((p.1 : ℕ) + (p.2 : ℕ)) :=
              pow_le_pow_of_le_one hsqrt_nonneg hsqrt_lt.le hab
          _ = (Real.sqrt r) ^ (p.1 : ℕ) * (Real.sqrt r) ^ (p.2 : ℕ) := pow_add _ _ _
      calc (p.1 : ℝ) * (p.2 : ℝ) * r ^ ((p.1 : ℕ) * (p.2 : ℕ))
          ≤ (p.1 : ℝ) * (p.2 : ℝ) * ((Real.sqrt r) ^ (p.1 : ℕ) * (Real.sqrt r) ^ (p.2 : ℕ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((p.1 : ℝ) * (Real.sqrt r) ^ (p.1 : ℕ)) *
              ((p.2 : ℝ) * (Real.sqrt r) ^ (p.2 : ℕ)) := by ring
    have hexp_r : ∀ p : ℕ+ × ℕ+, r ^ ((p.1 : ℕ) * (p.2 : ℕ)) =
        Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) := fun p ↦ by
      simp only [r, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hprod_sum : Summable fun p : ℕ+ × ℕ+ ↦
        (p.1 : ℂ) ^ 1 * (p.2 : ℂ) ^ 1 * q ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
      refine Summable.of_norm_bounded hprod_real fun p ↦ ?_
      have hexp' : ((q ^ ((p.1 : ℕ) * (p.2 : ℕ))) : ℂ) =
          (Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) : ℂ) := by
        simp only [q, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hexp', pow_one, pow_one, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, Complex.norm_of_nonneg (Real.exp_pos _).le, hexp_r p]
    have hprod_exp : Summable fun p : ℕ+ × ℕ+ ↦
        (p.1 : ℝ) * (p.2 : ℝ) * Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) :=
      hprod_real.congr fun p ↦ by rw [hexp_r p]
    have hdouble_re : (ramanujanPhi 1 1 q).re = ∑' p : ℕ+ × ℕ+,
        (p.1 : ℝ) * (p.2 : ℝ) * Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) := by
      rw [hdouble,
        ← hprod_sum.tsum_prod' (fun m ↦ hprod_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
        Complex.re_tsum hprod_sum]
      refine tsum_congr fun p ↦ ?_
      have hexp : ((q ^ ((p.1 : ℕ) * (p.2 : ℕ))) : ℂ) =
          (Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) : ℂ) := by
        simp only [q, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have hcast : ((p.1 : ℂ) ^ 1 * (p.2 : ℂ) ^ 1 *
          (Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) : ℂ)) =
          (((p.1 : ℝ) * (p.2 : ℝ) *
            Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp, hcast, Complex.ofReal_re]
    rw [hdouble_re]
    let N : ℕ → ℕ := fun k ↦ Nat.floor (y / (4 * Real.pi * ((k + 1 : ℕ) : ℝ)))
    let mkPair : ℕ → ℕ ↪ ℕ+ × ℕ+ := fun k ↦
      ⟨fun j ↦ (pnatSuccEquiv k, pnatSuccEquiv j), fun a b h ↦ by
        have h' := (Prod.mk.inj h).2
        exact pnatSuccEquiv.injective h'⟩
    set S : Finset (ℕ+ × ℕ+) :=
      (Finset.range K).biUnion fun k ↦ (Finset.range (N k)).map (mkPair k)
    have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
        fun k ↦ (Finset.range (N k)).map (mkPair k) := by
      intro k₁ _ k₂ _ hk12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_map] at hp1 hp2
      obtain ⟨j₁, _, rfl⟩ := hp1
      obtain ⟨j₂, _, hEq⟩ := hp2
      exact hk12 (pnatSuccEquiv.injective (Prod.mk.inj hEq).1.symm)
    have hS_le : (∑ p ∈ S,
        (p.1 : ℝ) * (p.2 : ℝ) * Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y)) ≤
        ∑' p : ℕ+ × ℕ+,
          (p.1 : ℝ) * (p.2 : ℝ) * Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y) :=
      hprod_exp.sum_le_tsum S fun p _ ↦ by positivity
    have hsum_split : (∑ p ∈ S,
        (p.1 : ℝ) * (p.2 : ℝ) * Real.exp (-2 * Real.pi * (p.1 : ℝ) * (p.2 : ℝ) / y)) =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (N k),
          (k + 1 : ℝ) * (j + 1 : ℝ) *
            Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((pnatSuccEquiv k : ℕ+) : ℝ) * ((pnatSuccEquiv j : ℕ+) : ℝ) *
          Real.exp (-2 * Real.pi * ((pnatSuccEquiv k : ℕ+) : ℝ) *
            ((pnatSuccEquiv j : ℕ+) : ℝ) / y) =
        (k + 1 : ℝ) * (j + 1 : ℝ) *
          Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y)
      rw [coe_pnatSuccEquiv, coe_pnatSuccEquiv]
      push_cast; ring
    have hinner_ge : ∀ k ∈ Finset.range K,
        (y ^ 2 / (256 * Real.pi ^ 2)) * ((1 : ℝ) / (k + 1)) ≤
          ∑ j ∈ Finset.range (N k), (k + 1 : ℝ) * (j + 1 : ℝ) *
            Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) := by
      intro k hk
      have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
      have hy_ge_8pi : 8 * Real.pi * (k + 1 : ℝ) ≤ y := by
        have hkR : (k + 1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      have hN_ge : y / (8 * Real.pi * (k + 1 : ℝ)) ≤ (N k : ℝ) := by
        have hlt : y / (4 * Real.pi * ((k + 1 : ℕ) : ℝ)) - 1 < (N k : ℝ) :=
          Nat.sub_one_lt_floor (y / (4 * Real.pi * ((k + 1 : ℕ) : ℝ)))
        have hlt' : y / (4 * Real.pi * (k + 1 : ℝ)) - 1 < (N k : ℝ) := by
          simpa using hlt
        have hden : (0 : ℝ) < 8 * Real.pi * (k + 1 : ℝ) := by positivity
        have h1 : y / (4 * Real.pi * (k + 1 : ℝ)) = 2 * (y / (8 * Real.pi * (k + 1 : ℝ))) := by
          field_simp; ring
        have h2 : 1 ≤ y / (8 * Real.pi * (k + 1 : ℝ)) := by
          rw [le_div_iff₀ hden]; linarith
        linarith
      have hexp_half : ∀ j ∈ Finset.range (N k),
          (1 / 2 : ℝ) ≤ Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) := by
        intro j hj
        have hjN : j + 1 ≤ N k := Finset.mem_range.mp hj
        have hjR : (j + 1 : ℝ) ≤ y / (4 * Real.pi * (k + 1 : ℝ)) := by
          have h1 : (j + 1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hjN
          have h2 : (N k : ℝ) ≤ y / (4 * Real.pi * ((k + 1 : ℕ) : ℝ)) :=
            Nat.floor_le (by positivity)
          have h2' : (N k : ℝ) ≤ y / (4 * Real.pi * (k + 1 : ℝ)) := by simpa using h2
          exact h1.trans h2'
        have harg : -1 / 2 ≤ -2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y := by
          have hmul : (k + 1 : ℝ) * (j + 1 : ℝ) ≤ y / (4 * Real.pi) := by
            calc (k + 1 : ℝ) * (j + 1 : ℝ)
                ≤ (k + 1 : ℝ) * (y / (4 * Real.pi * (k + 1 : ℝ))) := by gcongr
              _ = y / (4 * Real.pi) := by field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
          have hmul2 : 4 * Real.pi * ((k + 1 : ℝ) * (j + 1 : ℝ)) ≤ y :=
            (le_div_iff₀' (show (0 : ℝ) < 4 * Real.pi by positivity)).mp hmul
          rw [le_div_iff₀ hy0]
          linarith
        have hle_exp : Real.exp (-1 / 2) ≤
            Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) :=
          Real.exp_le_exp.mpr harg
        have h12 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        exact h12.trans hle_exp
      have hterm : ∀ j ∈ Finset.range (N k),
          (k + 1 : ℝ) * (j + 1 : ℝ) * (1 / 2 : ℝ) ≤
            (k + 1 : ℝ) * (j + 1 : ℝ) *
              Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) := fun j hj ↦
        mul_le_mul_of_nonneg_left (hexp_half j hj) (by positivity)
      have hsum1 := Finset.sum_le_sum hterm
      have hIcc : (∑ j ∈ Finset.range (N k), (k + 1 : ℝ) * (j + 1 : ℝ) * (1 / 2 : ℝ)) =
          (k + 1 : ℝ) * (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 (N k), (m : ℝ)) := by
        have hIcc_eq : (∑ j ∈ Finset.range (N k), (j + 1 : ℝ)) =
            ∑ m ∈ Finset.Icc 1 (N k), (m : ℝ) := by
          have hbij : Finset.Icc 1 (N k) =
              (Finset.range (N k)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hx
              refine ⟨x - 1, by omega, by omega⟩
            · rintro ⟨a, ha, rfl⟩
              omega
          rw [hbij, Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
        rw [← hIcc_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hIcc] at hsum1
      have hsq := sum_Icc_nat_ge_sq_div_two (N k)
      have halg : (y ^ 2 / (256 * Real.pi ^ 2)) * ((1 : ℝ) / (k + 1)) ≤
          (k + 1 : ℝ) * (1 / 2 : ℝ) * ((N k : ℝ) ^ 2 / 2) := by
        have hNsq : (y / (8 * Real.pi * (k + 1 : ℝ))) ^ 2 ≤ (N k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hN_ge 2
        calc (y ^ 2 / (256 * Real.pi ^ 2)) * ((1 : ℝ) / (k + 1))
            = (k + 1 : ℝ) * (1 / 2 : ℝ) * ((y / (8 * Real.pi * (k + 1 : ℝ))) ^ 2 / 2) := by
              field_simp [Real.pi_ne_zero, show (k + 1 : ℝ) ≠ 0 by positivity]; ring
          _ ≤ (k + 1 : ℝ) * (1 / 2 : ℝ) * ((N k : ℝ) ^ 2 / 2) := by gcongr
      calc (y ^ 2 / (256 * Real.pi ^ 2)) * ((1 : ℝ) / (k + 1))
          ≤ (k + 1 : ℝ) * (1 / 2 : ℝ) * ((N k : ℝ) ^ 2 / 2) := halg
        _ ≤ (k + 1 : ℝ) * (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 (N k), (m : ℝ)) := by gcongr
        _ ≤ ∑ j ∈ Finset.range (N k), (k + 1 : ℝ) * (j + 1 : ℝ) *
              Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) := hsum1
    have houter : (y ^ 2 / (256 * Real.pi ^ 2)) *
        (∑ k ∈ Finset.range K, (1 : ℝ) / (k + 1)) ≤
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (N k),
          (k + 1 : ℝ) * (j + 1 : ℝ) *
            Real.exp (-2 * Real.pi * (k + 1 : ℝ) * (j + 1 : ℝ) / y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hinner_ge
    linarith

/-- Counterexample refuting the literal parity condition "$r + s$ is even" in Ramanujan's
polynomiality claim $\Phi_{r,s} \in \mathbb{Q}[P, Q, R]$ (`main.tex:1827, 1844-1845`) at
$(r, s) = (1, 1)$. -/
theorem ramanujanPhi_one_one_not_mvPolynomial :
    ¬ ∃ F : MvPolynomial (Fin 3) ℚ, ∀ q : ℂ, ‖q‖ < 1 →
      ramanujanPhi 1 1 q = MvPolynomial.aeval ![ramanujanP q, ramanujanQ q, ramanujanR q] F := by
  rintro ⟨F, hF⟩
  obtain ⟨Q, C, M, hC, happrox⟩ := ramanujanPhi_one_one_poly_approx F
  have hdiff_lim : Tendsto (fun y : ℝ ↦
      ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)‖ / y ^ 3)
      atTop (𝓝 0) := by
    have hpow_exp : Tendsto (fun y : ℝ ↦ C * y ^ M * Real.exp (-2 * Real.pi * y))
        atTop (𝓝 0) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have htend := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).comp
        (tendsto_id.const_mul_atTop h2pi)
      have hscale := htend.const_mul (C * (2 * Real.pi)⁻¹ ^ M)
      rw [mul_zero] at hscale
      refine hscale.congr fun y ↦ ?_
      simp only [Function.comp_def, id_eq]
      have hinv : (2 * Real.pi)⁻¹ ^ M * (2 * Real.pi) ^ M = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ h2pi.ne', one_pow]
      calc C * (2 * Real.pi)⁻¹ ^ M * ((2 * Real.pi * y) ^ M * Real.exp (-(2 * Real.pi * y)))
          = C * (((2 * Real.pi)⁻¹ ^ M * (2 * Real.pi) ^ M) * y ^ M) *
              Real.exp (-(2 * Real.pi * y)) := by rw [mul_pow]; ring
        _ = C * y ^ M * Real.exp (-2 * Real.pi * y) := by
            rw [hinv, one_mul, neg_mul, neg_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_exp
      ((eventually_ge_atTop (4 : ℝ)).mono fun y hy ↦ div_nonneg (norm_nonneg _)
        (pow_nonneg (by linarith) _))
      ((eventually_ge_atTop (4 : ℝ)).mono fun y hy ↦ ?_)
    have hy1 : 1 ≤ y ^ 3 := one_le_pow₀ (by linarith : 1 ≤ y)
    calc ‖MvPolynomial.aeval _ F - Q.eval (y : ℂ)‖ / y ^ 3
        ≤ ‖MvPolynomial.aeval _ F - Q.eval (y : ℂ)‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hy1
      _ = ‖MvPolynomial.aeval _ F - Q.eval (y : ℂ)‖ := div_one _
      _ ≤ C * y ^ M * Real.exp (-2 * Real.pi * y) := happrox y hy
  have hQ_lim : Tendsto (fun y : ℝ ↦ ‖Q.eval (y : ℂ)‖ / y ^ 3) atTop (𝓝 0) := by
    have hphi_lim := tendsto_ramanujanPhi_one_one_div_cube
    have hsum := hphi_lim.add hdiff_lim
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      ((eventually_ge_atTop (4 : ℝ)).mono fun y hy ↦ div_nonneg (norm_nonneg _)
        (pow_nonneg (by linarith) _))
      ((eventually_ge_atTop (4 : ℝ)).mono fun y hy ↦ ?_)
    have hy0 : 0 < y := by linarith
    have hq : ‖(Real.exp (-2 * Real.pi / y) : ℂ)‖ < 1 := norm_exp_neg_two_pi_div_lt_one hy0
    have hFeq := hF (Real.exp (-2 * Real.pi / y) : ℂ) hq
    have htri : ‖Q.eval (y : ℂ)‖ ≤
        ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)‖ +
          ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
            ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
            ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)‖ := by
      rw [← hFeq]
      have hdecomp : Q.eval (y : ℂ) =
          ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ) -
            (ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ) - Q.eval (y : ℂ)) := by ring
      calc ‖Q.eval (y : ℂ)‖
          = ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ) -
              (ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ) - Q.eval (y : ℂ))‖ := by
            rw [← hdecomp]
        _ ≤ ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)‖ +
              ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ) - Q.eval (y : ℂ)‖ :=
            norm_sub_le _ _
    rw [← add_div]
    exact div_le_div_of_nonneg_right htri (pow_nonneg hy0.le 3)
  have hQdeg : Q.natDegree ≤ 2 := polynomial_natDegree_le_two_of_div_cube Q hQ_lim
  set B : ℝ := (∑ i ∈ Finset.range 3, ‖Q.coeff i‖) + C * (M.factorial : ℝ) + 1
  have hB : ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      (ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)).re ≤ B * y ^ 2 := by
    refine ⟨4, le_rfl, fun y hy ↦ ?_⟩
    have hy0 : 0 < y := by linarith
    have hy1 : 1 ≤ y := by linarith
    have hq : ‖(Real.exp (-2 * Real.pi / y) : ℂ)‖ < 1 := norm_exp_neg_two_pi_div_lt_one hy0
    have hre_le : (ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)).re ≤
        ‖ramanujanPhi 1 1 (Real.exp (-2 * Real.pi / y) : ℂ)‖ := Complex.re_le_norm _
    have hQ_le : ‖Q.eval (y : ℂ)‖ ≤ (∑ i ∈ Finset.range 3, ‖Q.coeff i‖) * y ^ 2 := by
      rw [Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < 3) (y : ℂ)]
      calc ‖∑ i ∈ Finset.range 3, Q.coeff i * (y : ℂ) ^ i‖
          ≤ ∑ i ∈ Finset.range 3, ‖Q.coeff i * (y : ℂ) ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range 3, ‖Q.coeff i‖ * y ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_of_nonneg hy0.le]
        _ ≤ ∑ i ∈ Finset.range 3, ‖Q.coeff i‖ * y ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi2 : i ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            gcongr
        _ = (∑ i ∈ Finset.range 3, ‖Q.coeff i‖) * y ^ 2 := (Finset.sum_mul _ _ _).symm
    have h_err : ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)‖ ≤
        C * (M.factorial : ℝ) * y ^ 2 := by
      have h1 : y ^ M * Real.exp (-2 * Real.pi * y) ≤ (M.factorial : ℝ) := by
        have hpow_exp : (2 * Real.pi * y) ^ M ≤
            Real.exp (2 * Real.pi * y) * (M.factorial : ℝ) := by
          have h := Real.pow_div_factorial_le_exp (2 * Real.pi * y) (by positivity) M
          exact (div_le_iff₀ (by positivity)).mp h
        have h2pi1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        have hyM : y ^ M ≤ (2 * Real.pi * y) ^ M :=
          pow_le_pow_left₀ hy0.le (by nlinarith) M
        have hneg : Real.exp (-2 * Real.pi * y) = (Real.exp (2 * Real.pi * y))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hneg]
        have hexp_pos : 0 < Real.exp (2 * Real.pi * y) := Real.exp_pos _
        calc y ^ M * (Real.exp (2 * Real.pi * y))⁻¹
            ≤ (Real.exp (2 * Real.pi * y) * (M.factorial : ℝ)) *
                (Real.exp (2 * Real.pi * y))⁻¹ :=
              mul_le_mul_of_nonneg_right (hyM.trans hpow_exp) (inv_nonneg.mpr hexp_pos.le)
          _ = (M.factorial : ℝ) * (Real.exp (2 * Real.pi * y) *
                (Real.exp (2 * Real.pi * y))⁻¹) := by ring
          _ = (M.factorial : ℝ) * 1 := by rw [mul_inv_cancel₀ hexp_pos.ne']
          _ = (M.factorial : ℝ) := mul_one _
      have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
      have hCM : 0 ≤ C * (M.factorial : ℝ) := by positivity
      calc ‖MvPolynomial.aeval _ F - Q.eval (y : ℂ)‖
          ≤ C * (y ^ M * Real.exp (-2 * Real.pi * y)) := by
            have := happrox y hy; linarith
        _ ≤ C * (M.factorial : ℝ) := mul_le_mul_of_nonneg_left h1 hC
        _ ≤ (C * (M.factorial : ℝ)) * y ^ 2 := le_mul_of_one_le_right hCM hy2
    have htri : ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F‖ ≤
        ‖Q.eval (y : ℂ)‖ + ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
          ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
          ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)‖ := by
      have hdecomp : MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
          ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
          ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F =
          Q.eval (y : ℂ) + (MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
            ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
            ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)) := by ring
      calc ‖MvPolynomial.aeval _ F‖
          = ‖Q.eval (y : ℂ) + (MvPolynomial.aeval _ F - Q.eval (y : ℂ))‖ := by
              rw [← hdecomp]
        _ ≤ ‖Q.eval (y : ℂ)‖ + ‖MvPolynomial.aeval _ F - Q.eval (y : ℂ)‖ := norm_add_le _ _
    have hval_eq := hF (Real.exp (-2 * Real.pi / y) : ℂ) hq
    have hnorm_F : ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
        ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F‖ ≤
        ‖Q.eval (y : ℂ)‖ + C * (M.factorial : ℝ) * y ^ 2 := by
      calc ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
              ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
              ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F‖
          ≤ ‖Q.eval (y : ℂ)‖ + ‖MvPolynomial.aeval ![ramanujanP (Real.exp (-2 * Real.pi / y) : ℂ),
              ramanujanQ (Real.exp (-2 * Real.pi / y) : ℂ),
              ramanujanR (Real.exp (-2 * Real.pi / y) : ℂ)] F - Q.eval (y : ℂ)‖ := htri
        _ ≤ ‖Q.eval (y : ℂ)‖ + C * (M.factorial : ℝ) * y ^ 2 := by gcongr
    rw [← hval_eq] at hnorm_F
    have hy2_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    have hB_eq : B * y ^ 2 =
        (∑ i ∈ Finset.range 3, ‖Q.coeff i‖) * y ^ 2 +
          C * (M.factorial : ℝ) * y ^ 2 + y ^ 2 := by
      simp only [B]; ring
    linarith
  obtain ⟨Y₀, hY₀, hB_le⟩ := hB
  obtain ⟨K₀, hK₀⟩ := tendsto_atTop_atTop.mp
    Real.tendsto_sum_range_one_div_nat_succ_atTop (256 * Real.pi ^ 2 * B + 1)
  set K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK_ge := hK₀ K (le_max_left K₀ 1)
  obtain ⟨Y₁, hY₁, hharm⟩ := ramanujanPhi_one_one_harmonic_le K hK1
  set y : ℝ := max Y₀ Y₁
  have hy0 : 0 < y := by linarith [le_max_left Y₀ Y₁]
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy0
  have h1 := hharm y (le_max_right Y₀ Y₁)
  have h2 := hB_le y (le_max_left Y₀ Y₁)
  have h3 : (y ^ 2 / (256 * Real.pi ^ 2)) * (∑ k ∈ Finset.range K, (1 : ℝ) / (k + 1)) ≤
      B * y ^ 2 := h1.trans h2
  have h4 : ∑ k ∈ Finset.range K, (1 : ℝ) / (k + 1) ≤ 256 * Real.pi ^ 2 * B := by
    have hmul := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hy2_pos.le)
    have hcancel : (y ^ 2)⁻¹ * (y ^ 2 / (256 * Real.pi ^ 2)) = (256 * Real.pi ^ 2)⁻¹ := by
      field_simp [hy2_pos.ne', Real.pi_ne_zero]
    have hcancel2 : (y ^ 2)⁻¹ * (B * y ^ 2) = B := by field_simp [hy2_pos.ne']
    rw [← mul_assoc, hcancel, hcancel2] at hmul
    have hpi2 : 0 < 256 * Real.pi ^ 2 := by positivity
    rw [inv_mul_le_iff₀ hpi2] at hmul
    simpa [one_div] using hmul
  linarith

end Papers.arxiv_2304_13978

end
