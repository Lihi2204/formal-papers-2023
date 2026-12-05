module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03342.MainTheorem

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Double Finite Series and Product Evaluations of Hurwitz–Lerch, Gamma, and Trigonometric Functions

Formalizes the Section 4 finite double-series and double-product evaluations of
`arXiv:2309.03342v1` (`amsproc-template.tex:294-401`) from `lerchZeta_double_sum`,
`deriv_lerchZeta_double_sum`, and `exp_lerchZetaDeriv_neg_one_zero` under standard Lean axioms:
* `secant_double_sum_degenerate`: degenerate secant double finite sum (Example 4.2).
* `gamma_quotient_double_prod`, `gamma_quotient_prod_eq_sqrt`: Gamma-quotient double product and
  even-$z$ square-root specialization (`\label{eq1}`, Examples 4.3–4.4).
* `lerchZeta_functional_eq_two_thirds`, `lerchZeta_functional_eq_cube_root`: cubic-root functional
  equations for `Complex.lerchZeta` (`\label{eq3}`, Examples 4.5 and 4.7).
* `trig_double_sum_tan_sec`, `trig_double_sum_repaired`: tangent-secant double finite sum in
  derivative and multi-sine forms with repaired $-2 e^{i\pi(j+z)}$ sign (`\label{eq4}`,
  Example 4.6).
* `lerchZeta_trig_double_prod`: exponential-Lerch and tangent-cotangent double finite product
  (Example 4.8).
-/

public section

namespace Papers.arxiv_2309_03342

open Complex Filter Set
open scoped Topology

/-! ### 1. Shared Algebraic, Trigonometric, and Entire-Continuation Helpers -/

private lemma two_mul_nat_add_one_ne_zero (z : ℕ) : 2 * (z : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (Nat.succ_pos (2 * z)).ne'

private lemma exp_I_pi_mul_nat (k : ℕ) : exp (I * Real.pi * k) = (-1 : ℂ) ^ k := by
  rw [show I * (Real.pi : ℂ) * (k : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * I) by ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma exp_I_pi_mul_add_nat (j z : ℕ) :
    exp (I * Real.pi * ((j : ℂ) + z)) = (-1 : ℂ) ^ (j + z) := by
  rw [← Nat.cast_add, exp_I_pi_mul_nat]

private lemma eq_of_entire_of_eq_on_strip {F₁ F₂ : ℂ → ℂ} (hF₁ : Differentiable ℂ F₁)
    (hF₂ : Differentiable ℂ F₂) {R : ℝ} (hR : 0 < R)
    (heq : ∀ w : ℂ, |w.re| < R → F₁ w = F₂ w) (w : ℂ) : F₁ w = F₂ w := by
  have h₁ : AnalyticOnNhd ℂ F₁ univ := hF₁.differentiableOn.analyticOnNhd isOpen_univ
  have h₂ : AnalyticOnNhd ℂ F₂ univ := hF₂.differentiableOn.analyticOnNhd isOpen_univ
  have hopen : IsOpen {z : ℂ | |z.re| < R} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hnhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F₁ z = F₂ z :=
    (Eventually.mono (hopen.mem_nhds (by simp [hR])) heq).filter_mono nhdsWithin_le_nhds
  exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ isPreconnected_univ (mem_univ 0)
    hnhds.frequently (mem_univ w)

private lemma strip_theta_bounds {m : ℂ} {n z : ℕ}
    (hm : |m.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    |(m / (2 * (z : ℂ) + 1)).re| < Real.pi / 2 ∧
      ∀ p ≤ n, |(m * (2 * (z : ℂ) + 1) ^ p).re| < Real.pi / 2 := by
  have hq_ge : (1 : ℝ) ≤ 2 * (z : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) z]
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  refine ⟨?_, fun p hpn ↦ ?_⟩
  · rw [show m / (2 * (z : ℂ) + 1) = m * (((2 * (z : ℝ) + 1)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.re_mul_ofReal, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]
    have hpow_ge : (1 : ℝ) ≤ (2 * (z : ℝ) + 1) ^ n := one_le_pow₀ hq_ge
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hq_ge)).trans_lt
      (hm.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)))
  · rw [show m * (2 * (z : ℂ) + 1) ^ p = m * (((2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ) by
        push_cast; ring,
      Complex.re_mul_ofReal, abs_mul, abs_of_pos (pow_pos hq_pos p)]
    calc |m.re| * (2 * (z : ℝ) + 1) ^ p ≤ |m.re| * (2 * (z : ℝ) + 1) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge hpn) (abs_nonneg _)
      _ < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n) * (2 * (z : ℝ) + 1) ^ n :=
          mul_lt_mul_of_pos_right hm (pow_pos hq_pos n)
      _ = Real.pi / 2 := by field_simp [(pow_pos hq_pos n).ne']

private lemma two_mul_cos_mul_exp (θ : ℂ) :
    2 * Complex.cos θ * exp (I * θ) = 1 + exp (2 * I * θ) := by
  rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero, add_mul, ← exp_add, ← exp_add,
    show θ * I + I * θ = 2 * I * θ by ring, show -θ * I + I * θ = 0 by ring, exp_zero, add_comm]

private lemma two_mul_I_mul_sin_mul_exp (θ : ℂ) :
    2 * I * Complex.sin θ * exp (I * θ) = exp (2 * I * θ) - 1 := by
  rw [Complex.sin, show 2 * I * ((exp (-θ * I) - exp (θ * I)) * I / 2) * exp (I * θ) =
    (I ^ 2) * (exp (-θ * I) * exp (I * θ) - exp (θ * I) * exp (I * θ)) by ring, I_sq,
    ← exp_add, ← exp_add, show -θ * I + I * θ = 0 by ring, show θ * I + I * θ = 2 * I * θ by ring,
    exp_zero]
  ring

private lemma one_add_exp_two_I_ne_zero {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    1 + exp (2 * I * θ) ≠ 0 := fun h0 ↦
  Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ
    ⟨1, le_rfl, by rw [ofReal_one]; linear_combination h0⟩

private lemma cos_ne_zero_of_abs_re_lt {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    Complex.cos θ ≠ 0 := fun h0 ↦
  one_add_exp_two_I_ne_zero hθ (by rw [← two_mul_cos_mul_exp, h0]; ring)

private lemma exp_mul_inv_one_add_exp {θ : ℂ} :
    exp (I * θ) * (1 - -exp (2 * I * θ))⁻¹ = (2 * Complex.cos θ)⁻¹ := by
  rw [sub_neg_eq_add, ← two_mul_cos_mul_exp, mul_inv,
    mul_left_comm (exp (I * θ)) (2 * Complex.cos θ)⁻¹, mul_inv_cancel₀ (exp_ne_zero _), mul_one]

/-! ### 2. Degenerate Secant Double Finite Sum -/

private lemma secant_double_sum_of_strip {m : ℂ} {n z : ℕ}
    (hm : |m.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    (∑ p ∈ Finset.range (n + 1), (Complex.cos (m * (2 * z + 1) ^ p))⁻¹ *
        ((∑ j ∈ Finset.Icc 1 z, 2 * exp (I * Real.pi * (j + z)) *
            Complex.cos (2 * j * m * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1)))) +
          exp (I * Real.pi * z) - 1)) =
      (Complex.cos (m / (2 * z + 1)))⁻¹ - (Complex.cos (m * (2 * z + 1) ^ n))⁻¹ := by
  let q : ℂ := 2 * (z : ℂ) + 1
  have hq_ne : q ≠ 0 := two_mul_nat_add_one_ne_zero z
  have ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * 1 + (2 * (l : ℂ) + 1) ≠ 0 := fun l ↦ by
    exact_mod_cast (by omega : 2 * z + 1 + (2 * l + 1) ≠ 0)
  obtain ⟨hbot_re, hstep_re⟩ := strip_theta_bounds hm
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := lerchZeta_third_arg_ne_zero ha
  simp only [one_mul, mul_one] at ha₁ ha₂ ha₃ ha₄
  have hsum := lerchZeta_double_sum_strip 0 1 m n z hm ha
  simp only [cpow_zero, one_mul, mul_one, neg_zero] at hsum
  have heval_pt (θ V : ℂ) (hθ : |θ.re| < Real.pi / 2) (hV : ∀ l : ℕ, V + l ≠ 0) :
      exp (I * θ) * lerchZeta (-exp (2 * I * θ)) 0 V = (2 * Complex.cos θ)⁻¹ := by
    rw [Complex.lerchZeta_zero_snd (Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ) hV,
      exp_mul_inv_one_add_exp]
  refine mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0))) ?_
  refine Eq.trans ?_ (Eq.trans hsum ?_)
  · rw [Finset.mul_sum]
    have hsplit : ∀ p ∈ Finset.range (n + 1),
        -(2⁻¹ : ℂ) * ((Complex.cos (m * (2 * (z : ℂ) + 1) ^ p))⁻¹ *
          ((∑ j ∈ Finset.Icc 1 z, 2 * exp (I * Real.pi * ((j : ℂ) + z)) *
              Complex.cos (2 * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) +
            exp (I * Real.pi * z) - 1)) =
        -(2⁻¹ : ℂ) * ((Complex.cos (m * (2 * (z : ℂ) + 1) ^ p))⁻¹ * (exp (I * Real.pi * z) - 1)) +
          ∑ j ∈ Finset.Icc 1 z, -(2⁻¹ : ℂ) * ((Complex.cos (m * (2 * (z : ℂ) + 1) ^ p))⁻¹ *
            (2 * exp (I * Real.pi * ((j : ℂ) + z)) *
              Complex.cos (2 * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))) := fun p _ ↦ by
      simp_rw [← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      symm
      rw [mul_assoc, show I * m * (2 * (z : ℂ) + 1) ^ p = I * (m * (2 * (z : ℂ) + 1) ^ p) by ring,
        show 2 * I * m * (2 * (z : ℂ) + 1) ^ p = 2 * I * (m * (2 * (z : ℂ) + 1) ^ p) by ring,
        heval_pt _ _ (hstep_re p hpn) (ha₁ p), exp_I_pi_mul_nat, pow_succ, mul_inv]
      ring
    · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hcut : -exp (2 * I * m * q ^ p) ∉ ofReal '' Ici (1 : ℝ) := by
        simpa [q, mul_assoc] using Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt (hstep_re p hpn)
      have hqpow : q * (q ^ ((p : ℤ) - 1)) = q ^ p := by
        rw [← zpow_one_add₀ hq_ne, show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring, zpow_natCast]
      let φ : ℂ := 2 * (j : ℂ) * m * (q ^ ((p : ℤ) - 1))
      have hexp_split : exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) *
          (1 + exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1)))) =
          exp (I * (m * q ^ p)) * (2 * Complex.cos φ) := by
        rw [mul_add _ 1, mul_one, ← exp_add, Complex.cos, mul_div_cancel₀ _ two_ne_zero,
          add_comm (exp (φ * I)), mul_add (exp (I * (m * q ^ p))), ← exp_add, ← exp_add]
        congr 1 <;> congr 1 <;> dsimp only [φ, q] <;> linear_combination I * m * hqpow
      symm
      change (-1 : ℂ) ^ (j + z + 1) *
          exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) *
          (lerchZeta (-exp (2 * I * m * q ^ p)) 0 (((q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
            exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1))) *
              lerchZeta (-exp (2 * I * m * q ^ p)) 0 ((j : ℂ) / q + ((q ^ p)⁻¹ + 1) / 2)) =
        -(2⁻¹ : ℂ) * ((Complex.cos (m * q ^ p))⁻¹ * (2 * exp (I * Real.pi * ((j : ℂ) + z)) *
          Complex.cos φ))
      rw [Complex.lerchZeta_zero_snd hcut (ha₂ p j hj),
        Complex.lerchZeta_zero_snd hcut (ha₃ p j hj),
        show (1 - -exp (2 * I * m * q ^ p))⁻¹ +
            exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1))) * (1 - -exp (2 * I * m * q ^ p))⁻¹ =
          (1 + exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1)))) *
            (1 - -exp (2 * I * m * q ^ p))⁻¹ by ring,
        mul_assoc ((-1 : ℂ) ^ (j + z + 1)), ← mul_assoc (exp _), hexp_split,
        show 2 * I * m * q ^ p = 2 * I * (m * q ^ p) by ring,
        mul_right_comm (exp (I * (m * q ^ p))) (2 * Complex.cos φ), exp_mul_inv_one_add_exp,
        exp_I_pi_mul_add_nat, pow_succ (-1 : ℂ), mul_inv]
      ring
  · rw [show I * m * (2 * (z : ℂ) + 1) ^ n = I * (m * (2 * (z : ℂ) + 1) ^ n) by ring,
      show 2 * I * m * (2 * (z : ℂ) + 1) ^ n = 2 * I * (m * (2 * (z : ℂ) + 1) ^ n) by ring,
      show I * m / (2 * (z : ℂ) + 1) = I * (m / (2 * (z : ℂ) + 1)) by ring,
      show 2 * I * m / (2 * (z : ℂ) + 1) = 2 * I * (m / (2 * (z : ℂ) + 1)) by ring,
      heval_pt _ _ (hstep_re n le_rfl) (ha₁ n), heval_pt _ _ hbot_re ha₄, mul_inv, mul_inv]
    ring

/-- Degenerate secant double finite sum: evaluates the finite double sum of secants and cosines to
$\sec(m / (2z + 1)) - \sec(m(2z + 1)^n)$ outside the cosine zeros. -/
theorem secant_double_sum_degenerate (m : ℂ) (n z : ℕ)
    (hm_bot : Complex.cos (m / (2 * z + 1)) ≠ 0)
    (hm_step : ∀ p ≤ n, Complex.cos (m * (2 * z + 1) ^ p) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1), (Complex.cos (m * (2 * z + 1) ^ p))⁻¹ *
        ((∑ j ∈ Finset.Icc 1 z,
            2 * Complex.exp (I * Real.pi * (j + z)) *
              Complex.cos (2 * j * m * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1)))) +
          Complex.exp (I * Real.pi * z) - 1)) =
      (Complex.cos (m / (2 * z + 1)))⁻¹ - (Complex.cos (m * (2 * z + 1) ^ n))⁻¹ := by
  let C : ℂ → ℕ → ℂ := fun w p ↦ Complex.cos (w * (2 * (z : ℂ) + 1) ^ p)
  let C₀ : ℂ → ℂ := fun w ↦ Complex.cos (w / (2 * (z : ℂ) + 1))
  let A : ℂ → ℕ → ℂ := fun w p ↦
    (∑ j ∈ Finset.Icc 1 z, 2 * exp (I * Real.pi * ((j : ℂ) + z)) *
        Complex.cos (2 * (j : ℂ) * w * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) +
      exp (I * Real.pi * z) - 1
  let F₁ : ℂ → ℂ := fun w ↦ ∑ p ∈ Finset.range (n + 1),
    C₀ w * (∏ r ∈ (Finset.range (n + 1)).erase p, C w r) * A w p
  let F₂ : ℂ → ℂ := fun w ↦
    (∏ r ∈ Finset.range (n + 1), C w r) - C₀ w * ∏ r ∈ (Finset.range (n + 1)).erase n, C w r
  have hF₁_diff : Differentiable ℂ F₁ := by dsimp only [F₁, C₀, C, A]; fun_prop
  have hF₂_diff : Differentiable ℂ F₂ := by dsimp only [F₂, C₀, C]; fun_prop
  have hclear (w : ℂ) (hw₀ : C₀ w ≠ 0) (hw : ∀ p ≤ n, C w p ≠ 0) :
      ((∑ p ∈ Finset.range (n + 1), (C w p)⁻¹ * A w p) *
          (C₀ w * ∏ r ∈ Finset.range (n + 1), C w r) = F₁ w) ∧
        (((C₀ w)⁻¹ - (C w n)⁻¹) * (C₀ w * ∏ r ∈ Finset.range (n + 1), C w r) = F₂ w) := by
    refine ⟨?_, ?_⟩
    · dsimp only [F₁]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hcp := hw p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      rw [← Finset.prod_erase_mul (Finset.range (n + 1)) (C w) hp]; field_simp [hcp]
    · have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      dsimp only [F₂]; rw [← Finset.prod_erase_mul (Finset.range (n + 1)) (C w) hn_mem]
      field_simp [hw₀, hw n le_rfl]
  have hR_pos : 0 < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n) :=
    div_pos Real.pi_pos (mul_pos zero_lt_two (pow_pos (by positivity) n))
  have hF_eq : F₁ m = F₂ m := eq_of_entire_of_eq_on_strip hF₁_diff hF₂_diff hR_pos (fun w hw ↦ by
    obtain ⟨hb, hs⟩ := strip_theta_bounds hw
    have hc := hclear w (cos_ne_zero_of_abs_re_lt hb) fun p hp ↦ cos_ne_zero_of_abs_re_lt (hs p hp)
    rw [← hc.1, ← hc.2, secant_double_sum_of_strip hw]) m
  have hden_ne : C₀ m * ∏ r ∈ Finset.range (n + 1), C m r ≠ 0 :=
    mul_ne_zero hm_bot (Finset.prod_ne_zero_iff.mpr fun r hr ↦
      hm_step r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  obtain ⟨hc1, hc2⟩ := hclear m hm_bot hm_step
  exact mul_right_cancel₀ hden_ne (by rw [hc1, hc2, hF_eq])

/-! ### 3. Gamma-Quotient Double Product and Square-Root Specialization -/

private lemma sum_Icc_neg_one_pow_of_even {z : ℕ} (hz : Even z) :
    ∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ j = 0 := by
  obtain ⟨r, rfl⟩ := hz; rw [← two_mul]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, zero_add, pow_succ (-1 : ℂ) (2 * r + 1)]
    ring

private lemma prod_Icc_zpow_neg_one_pow_of_even {z : ℕ} (hz : Even z) {c : ℂ} (hc : c ≠ 0) :
    ∏ j ∈ Finset.Icc 1 z, c ^ ((-1 : ℤ) ^ j) = 1 := by
  obtain ⟨r, rfl⟩ := hz; rw [← two_mul]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), ih, one_mul,
      Odd.neg_one_pow (⟨r, rfl⟩ : Odd (2 * r + 1)),
      Even.neg_one_pow (⟨r + 1, by omega⟩ : Even ((2 * r + 1) + 1)), zpow_neg_one, zpow_one,
      inv_mul_cancel₀ hc]

private lemma exp_neg_one_pow_mul (j : ℕ) (w : ℂ) :
    exp ((-1 : ℂ) ^ j * w) = (exp w) ^ ((-1 : ℤ) ^ j) := by
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_one_pow, hj.neg_one_pow, one_mul, zpow_one]
  · rw [hj.neg_one_pow, hj.neg_one_pow, neg_one_mul, exp_neg, zpow_neg_one]

private lemma gamma_half_ne_zero {V : ℂ} (hv : ∀ l : ℕ, V + l ≠ 0) :
    Complex.Gamma (V / 2) ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hv (2 * m) (by push_cast; linear_combination 2 * hm)

private lemma gamma_add_one_half_ne_zero {V : ℂ} (hv : ∀ l : ℕ, V + l ≠ 0) :
    Complex.Gamma ((V + 1) / 2) ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hv (2 * m + 1) (by push_cast; linear_combination 2 * hm)

/-- Double finite product of Gamma-function quotients for even $z$ and
$(2z + 1)a + (2l + 1) \ne 0$. -/
theorem gamma_quotient_double_prod (a : ℂ) (n z : ℕ) (hz : Even z)
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        ((Complex.Gamma ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 4) *
            Complex.Gamma ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 + 2 * (j : ℂ) / (2 * z + 1)) / 4)) /
          (Complex.Gamma ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 3 - 2 * (j : ℂ) / (2 * z + 1)) / 4) *
            Complex.Gamma ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 3 + 2 * (j : ℂ) / (2 * z + 1)) / 4))) ^
          ((-1 : ℤ) ^ j)) =
      ((2 * (z : ℂ) + 1) ^ (((n : ℂ) + 1) / 2) *
          Complex.Gamma ((2 * (z : ℂ) * a + a + 1) / 4) *
          Complex.Gamma ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 3) / 4)) /
        (Complex.Gamma ((2 * (z : ℂ) * a + a + 3) / 4) *
          Complex.Gamma ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 4)) := by
  let q : ℂ := 2 * (z : ℂ) + 1
  have hq_ne : q ≠ 0 := two_mul_nat_add_one_ne_zero z
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := lerchZeta_third_arg_ne_zero ha
  have hcut0 : -exp (2 * I * (0 : ℂ) / (2 * z + 1)) ∉ ofReal '' Ici (1 : ℝ) := by
    simpa using Complex.neg_one_not_mem_ofReal_Ici_one
  have hcut_p : ∀ p ≤ n, -exp (2 * I * (0 : ℂ) * (2 * z + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ) :=
    fun _ _ ↦ by simpa using Complex.neg_one_not_mem_ofReal_Ici_one
  have hder := deriv_lerchZeta_double_sum 0 a 0 n z hcut0 hcut_p ha
  simp only [cpow_zero, mul_zero, zero_mul, zero_div, exp_zero, mul_one, one_mul, neg_zero] at hder
  have hz_zero : (-1 : ℂ) ^ (z + 1) + 1 = 0 := by rw [pow_succ, hz.neg_one_pow]; ring
  simp only [hz_zero, zero_mul, Finset.sum_const_zero, zero_add] at hder
  have hcongr (p j : ℕ) (hj : j ∈ Finset.Icc 1 z) :
      (-1 : ℂ) ^ (j + z + 1) *
        (log (q ^ p) * (lerchZeta (-1) 0 ((a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
            lerchZeta (-1) 0 ((j : ℂ) / q + (a * (q ^ p)⁻¹ + 1) / 2)) -
          (lerchZetaDeriv (-1) 0 ((a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
            lerchZetaDeriv (-1) 0 ((j : ℂ) / q + (a * (q ^ p)⁻¹ + 1) / 2))) =
      -((-1 : ℂ) ^ j * log (q ^ p)) + (-1 : ℂ) ^ j *
        (lerchZetaDeriv (-1) 0 ((a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
          lerchZetaDeriv (-1) 0 ((j : ℂ) / q + (a * (q ^ p)⁻¹ + 1) / 2)) := by
    rw [Complex.lerchZeta_zero_snd Complex.neg_one_not_mem_ofReal_Ici_one (ha₂ p j hj),
      Complex.lerchZeta_zero_snd Complex.neg_one_not_mem_ofReal_Ici_one (ha₃ p j hj),
      pow_succ (-1 : ℂ) (j + z), pow_add (-1 : ℂ) j z, hz.neg_one_pow]
    norm_num; ring
  have hlog_rhs : log (q ^ n) * lerchZeta (-1) 0 ((a * (q ^ n)⁻¹ + 1) / 2) -
      log (1 / q) * lerchZeta (-1) 0 ((2 * (z : ℂ) * a + a + 1) / 2) =
      log q * (((n : ℂ) + 1) / 2) := by
    let qr : ℝ := 2 * (z : ℝ) + 1
    have hqr : 0 < qr := by dsimp [qr]; positivity
    have hcast : q = (qr : ℂ) := by dsimp [q, qr]; push_cast; rfl
    rw [Complex.lerchZeta_zero_snd Complex.neg_one_not_mem_ofReal_Ici_one (ha₁ n),
      Complex.lerchZeta_zero_snd Complex.neg_one_not_mem_ofReal_Ici_one ha₄, hcast,
      ← Complex.ofReal_pow, ← Complex.ofReal_log (pow_nonneg hqr.le n), Real.log_pow,
      show (1 : ℂ) / (qr : ℂ) = ((qr⁻¹ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (inv_nonneg.mpr hqr.le), Real.log_inv, ← Complex.ofReal_log hqr.le]
    push_cast; norm_num; ring
  have hder_rhs : (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ j *
      (lerchZetaDeriv (-1) 0 ((a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
        lerchZetaDeriv (-1) 0 ((j : ℂ) / q + (a * (q ^ p)⁻¹ + 1) / 2))) =
      log q * (((n : ℂ) + 1) / 2) + lerchZetaDeriv (-1) 0 ((2 * (z : ℂ) * a + a + 1) / 2) -
        lerchZetaDeriv (-1) 0 ((a * (q ^ n)⁻¹ + 1) / 2) := by
    trans ((log (q ^ n) * lerchZeta (-1) 0 ((a * (q ^ n)⁻¹ + 1) / 2) -
        lerchZetaDeriv (-1) 0 ((a * (q ^ n)⁻¹ + 1) / 2)) -
      (log (1 / q) * lerchZeta (-1) 0 ((2 * (z : ℂ) * a + a + 1) / 2) -
        lerchZetaDeriv (-1) 0 ((2 * (z : ℂ) * a + a + 1) / 2)))
    · dsimp only [q] at hcongr ⊢
      rw [← hder]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      symm
      rw [Finset.sum_congr rfl (hcongr p), Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul, sum_Icc_neg_one_pow_of_even hz, zero_mul, neg_zero, zero_add]
    · linear_combination hlog_rhs
  have hexp := congrArg Complex.exp hder_rhs
  rw [Complex.exp_sum] at hexp
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  refine Eq.trans ?_ (Eq.trans hexp ?_)
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    symm; rw [Complex.exp_sum]
    have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 z) :
        exp ((-1 : ℂ) ^ j * (lerchZetaDeriv (-1) 0 ((a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2) +
          lerchZetaDeriv (-1) 0 ((j : ℂ) / q + (a * (q ^ p)⁻¹ + 1) / 2))) =
        ((2⁻¹ : ℂ) ^ ((-1 : ℤ) ^ j)) *
          (((Gamma ((a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 4) *
              Gamma ((a * (q ^ p)⁻¹ + 1 + 2 * (j : ℂ) / q) / 4)) /
            (Gamma ((a * (q ^ p)⁻¹ + 3 - 2 * (j : ℂ) / q) / 4) *
              Gamma ((a * (q ^ p)⁻¹ + 3 + 2 * (j : ℂ) / q) / 4))) ^ ((-1 : ℤ) ^ j)) := by
      rw [exp_neg_one_pow_mul, exp_add, exp_lerchZetaDeriv_neg_one_zero (ha₂ p j hj),
        exp_lerchZetaDeriv_neg_one_zero (ha₃ p j hj), ← mul_zpow]
      congr 1
      rw [div_mul_div_comm,
        show (Real.sqrt 2 : ℂ) *
            Gamma ((((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 -
              2 * (j : ℂ) / (2 * z + 1)) / 2) + 1) / 2) *
            ((Real.sqrt 2 : ℂ) * Gamma ((((j : ℂ) / (2 * z + 1) +
              (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2) + 1) / 2)) =
          2 * (Gamma ((a * (q ^ p)⁻¹ + 3 - 2 * (j : ℂ) / q) / 4) *
            Gamma ((a * (q ^ p)⁻¹ + 3 + 2 * (j : ℂ) / q) / 4)) by
          rw [mul_mul_mul_comm (Real.sqrt 2 : ℂ), hsqrt_sq]
          dsimp only [q]; congr 1; congr 1 <;> [congr 1; congr 1] <;> ring,
        show ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) / 2 =
          (a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 4 by dsimp only [q]; ring,
        show (((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) / 2 =
          (a * (q ^ p)⁻¹ + 1 + 2 * (j : ℂ) / q) / 4 by dsimp only [q]; ring,
        inv_mul_eq_div, div_div]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      prod_Icc_zpow_neg_one_pow_of_even hz (inv_ne_zero two_ne_zero), one_mul]
  · have hg_n1 : Gamma ((a * (q ^ n)⁻¹ + 1) / 4) ≠ 0 := by
      simpa [q, show ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) / 2 =
        (a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 4 by ring] using gamma_half_ne_zero (ha₁ n)
    have hg_n2 : Gamma ((a * (q ^ n)⁻¹ + 3) / 4) ≠ 0 := by
      simpa [q, show (((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) + 1) / 2 =
        (a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 3) / 4 by ring] using gamma_add_one_half_ne_zero (ha₁ n)
    have hg_02 : Gamma ((2 * (z : ℂ) * a + a + 3) / 4) ≠ 0 := by
      simpa [show (((2 * (z : ℂ) * a + a + 1) / 2) + 1) / 2 =
        (2 * (z : ℂ) * a + a + 3) / 4 by ring] using gamma_add_one_half_ne_zero ha₄
    rw [exp_sub, exp_add, ← Complex.cpow_def_of_ne_zero hq_ne,
      exp_lerchZetaDeriv_neg_one_zero ha₄, exp_lerchZetaDeriv_neg_one_zero (ha₁ n),
      show ((2 * (z : ℂ) * a + a + 1) / 2) / 2 = (2 * (z : ℂ) * a + a + 1) / 4 by ring,
      show (((2 * (z : ℂ) * a + a + 1) / 2) + 1) / 2 = (2 * (z : ℂ) * a + a + 3) / 4 by ring,
      show ((a * (q ^ n)⁻¹ + 1) / 2) / 2 = (a * (q ^ n)⁻¹ + 1) / 4 by ring,
      show (((a * (q ^ n)⁻¹ + 1) / 2) + 1) / 2 = (a * (q ^ n)⁻¹ + 3) / 4 by ring]
    dsimp only [q]; field_simp [hsqrt_ne, hg_n1, hg_n2, hg_02]

/-- Single finite Gamma-quotient product evaluating to $\sqrt{2z + 1}$ for even $z \in \mathbb{N}$
by specializing `gamma_quotient_double_prod` at $n = 0$. -/
theorem gamma_quotient_prod_eq_sqrt (a : ℂ) (z : ℕ) (hz : Even z)
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    ((Complex.Gamma ((a + 1) / 4) * Complex.Gamma ((2 * (z : ℂ) * a + a + 3) / 4)) /
        (Complex.Gamma ((a + 3) / 4) * Complex.Gamma ((2 * (z : ℂ) * a + a + 1) / 4))) *
      (∏ j ∈ Finset.Icc 1 z,
        ((Complex.Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 1) / 4) *
            Complex.Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 1) / 4)) /
          (Complex.Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 3) / 4) *
            Complex.Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 3) / 4))) ^ ((-1 : ℤ) ^ j)) =
      Real.sqrt (2 * z + 1) := by
  have h0 := gamma_quotient_double_prod a 0 z hz ha
  obtain ⟨ha₁, _, _, ha₄⟩ := lerchZeta_third_arg_ne_zero ha
  have hg_a1 : Gamma ((a + 1) / 4) ≠ 0 := by
    simpa [show ((a + 1) / 2) / 2 = (a + 1) / 4 by ring] using gamma_half_ne_zero (ha₁ 0)
  have hg_a3 : Gamma ((a + 3) / 4) ≠ 0 := by
    simpa [show (((a + 1) / 2) + 1) / 2 = (a + 3) / 4 by ring] using
      gamma_add_one_half_ne_zero (ha₁ 0)
  have hg_z1 : Gamma ((2 * (z : ℂ) * a + a + 1) / 4) ≠ 0 := by
    simpa [show ((2 * (z : ℂ) * a + a + 1) / 2) / 2 = (2 * (z : ℂ) * a + a + 1) / 4 by ring] using
      gamma_half_ne_zero ha₄
  have hg_z3 : Gamma ((2 * (z : ℂ) * a + a + 3) / 4) ≠ 0 := by
    simpa [show (((2 * (z : ℂ) * a + a + 1) / 2) + 1) / 2 = (2 * (z : ℂ) * a + a + 3) / 4 by ring]
      using gamma_add_one_half_ne_zero ha₄
  simp only [Finset.range_one, Finset.prod_singleton, pow_zero, inv_one, mul_one,
    CharP.cast_eq_zero, zero_add] at h0
  have hprod_eq : (∏ j ∈ Finset.Icc 1 z,
      ((Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 1) / 4) *
          Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 1) / 4)) /
        (Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 3) / 4) *
          Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 3) / 4))) ^ ((-1 : ℤ) ^ j)) =
      ((2 * (z : ℂ) + 1) ^ ((1 : ℂ) / 2) * Gamma ((2 * (z : ℂ) * a + a + 1) / 4) *
        Gamma ((a + 3) / 4)) /
      (Gamma ((2 * (z : ℂ) * a + a + 3) / 4) * Gamma ((a + 1) / 4)) := by
    rw [← h0]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; congr 1 <;> congr 1 <;> [congr 1; congr 1; congr 1; congr 1] <;> ring
  have hsqrt : (2 * (z : ℂ) + 1) ^ ((1 : ℂ) / 2) = (Real.sqrt (2 * (z : ℝ) + 1) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * (z : ℝ) + 1)]
    push_cast; rfl
  rw [hprod_eq, hsqrt, div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero hg_a3 hg_z1) (mul_ne_zero hg_z3 hg_a1))]
  ring

/-! ### 4. Cubic-Root Functional Equations for the Hurwitz–Lerch Transcendent -/

private lemma lerchZeta_zero_fst {s v : ℂ} (hv : ∀ k : ℕ, v + k ≠ 0) :
    lerchZeta 0 s v = v ^ (-s) := by
  rw [Complex.lerchZeta_shift (Complex.not_mem_ofReal_Ici_one_of_norm_lt_one (by simp)) hv,
    zero_mul, add_zero]

private lemma lerchZeta_zero_div_three {s a : ℂ} (ha : ∀ k : ℕ, a + k ≠ 0) :
    lerchZeta 0 s a = (3 : ℂ) ^ (-s) * lerchZeta 0 s (a / 3) := by
  have ha3 : ∀ k : ℕ, a / 3 + k ≠ 0 := fun k h0 ↦ ha (3 * k) (by
    push_cast; linear_combination 3 * h0)
  have hcp := TauCeti.ofReal_mul_cpow (r := 3) (by norm_num) (a / 3) (-s)
  rw [show ((3 : ℝ) : ℂ) * (a / 3) = a by push_cast; ring, ofReal_ofNat] at hcp
  rwa [lerchZeta_zero_fst ha, lerchZeta_zero_fst ha3]

private lemma three_inv_cpow_neg (s : ℂ) : (1 / 3 : ℂ) ^ (-s) = (3 : ℂ) ^ s := by
  rw [show (1 / 3 : ℂ) = ((3⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
    show (3 : ℂ) = ((3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
    ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num), Real.log_inv]
  congr 1; push_cast; ring

private lemma three_cpow_mul_neg (s : ℂ) : (3 : ℂ) ^ (-s) * (3 : ℂ) ^ s = 1 := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
    ← exp_add, show log 3 * -s + log 3 * s = 0 by ring, exp_zero]

private lemma nine_cpow_neg_eq_sq (s : ℂ) : (9 : ℂ) ^ (-s) = (3 : ℂ) ^ (-s) * (3 : ℂ) ^ (-s) := by
  have h := TauCeti.ofReal_mul_cpow (r := 3) (by norm_num) (3 : ℂ) (-s)
  push_cast at h; norm_num at h; exact h

/-- Functional equation for $\Phi(-(i z)^{2/3}, s, a)$ in terms of $\Phi(z^2, s, \cdot)$ and
$\Phi(z^6, s, \cdot)$ across the slit plane. -/
theorem lerchZeta_functional_eq_two_thirds (z s a : ℂ)
    (hz1 : -(I * z) ^ (2 / 3 : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hz2 : z ^ 2 ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hz6 : z ^ 6 ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (ha : ∀ k : ℕ, a + k ≠ 0) :
    Complex.lerchZeta (-(I * z) ^ (2 / 3 : ℂ)) s a =
      (9 : ℂ) ^ (-s) * ((3 : ℂ) ^ s * Complex.lerchZeta (z ^ 2) s (a / 3) +
        (I * z) ^ (2 / 3 : ℂ) * (Complex.lerchZeta (z ^ 6) s ((a + 1) / 9) -
          2 * (3 : ℂ) ^ s * Complex.lerchZeta (z ^ 2) s ((a + 1) / 3) +
          (3 : ℂ) ^ s * (I * z) ^ (2 / 3 : ℂ) * Complex.lerchZeta (z ^ 2) s ((a + 2) / 3) +
          z ^ 4 * Complex.lerchZeta (z ^ 6) s ((a + 7) / 9) +
          z ^ 2 * Complex.lerchZeta (z ^ 6) s ((a + 4) / 9))) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [mul_zero, Complex.zero_cpow (by norm_num : (2 / 3 : ℂ) ≠ 0), neg_zero,
      zero_pow two_ne_zero, zero_mul, add_zero, nine_cpow_neg_eq_sq, lerchZeta_zero_div_three ha]
    linear_combination -lerchZeta 0 s (a / 3) * (3 : ℂ) ^ (-s) * three_cpow_mul_neg s
  · have hIz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz0
    let L : ℂ := Complex.log (I * z)
    let u : ℂ := exp (L / 3)
    have hu_ne : u ≠ 0 := exp_ne_zero _
    have hu3 : u ^ 3 = I * z := by
      dsimp only [u, L]; rw [← Complex.exp_nat_mul,
        show ((3 : ℕ) : ℂ) * (log (I * z) / 3) = log (I * z) by push_cast; ring,
        Complex.exp_log hIz]
    have hu2 : u ^ 2 = (I * z) ^ (2 / 3 : ℂ) := by
      dsimp only [u, L]; rw [Complex.cpow_def_of_ne_zero hIz, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hu6 : u ^ 6 = -(z ^ 2) := by
      rw [show 6 = 3 * 2 by rfl, pow_mul, hu3, mul_pow, I_sq]; ring
    have hu18 : u ^ 18 = -(z ^ 6) := by rw [show 18 = 6 * 3 by rfl, pow_mul, hu6]; ring
    let m : ℂ := -I * L
    let a' : ℂ := (2 * a - 1) / 3
    have ha' : ∀ l : ℕ, (2 * ((1 : ℕ) : ℂ) + 1) * a' + (2 * (l : ℂ) + 1) ≠ 0 := fun l h0 ↦
      ha l (by rw [Nat.cast_one] at h0; dsimp only [a'] at h0; linear_combination h0 / 2)
    have hexp_bot : -exp (2 * I * m / (2 * (1 : ℂ) + 1)) = -(I * z) ^ (2 / 3 : ℂ) := by
      rw [← hu2]; dsimp only [u, m]; rw [← Complex.exp_nat_mul]
      congr 2; push_cast; ring_nf; rw [I_sq]; ring
    have hexp_0 : -exp (2 * I * m * (2 * (1 : ℂ) + 1) ^ 0) = z ^ 2 := by
      rw [show exp (2 * I * m * (2 * (1 : ℂ) + 1) ^ 0) = u ^ 6 by
        dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1
        push_cast; ring_nf; rw [I_sq]; ring, hu6, neg_neg]
    have hexp_1 : -exp (2 * I * m * (2 * (1 : ℂ) + 1) ^ 1) = z ^ 6 := by
      rw [show exp (2 * I * m * (2 * (1 : ℂ) + 1) ^ 1) = u ^ 18 by
        dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1
        push_cast; ring_nf; rw [I_sq]; ring, hu18, neg_neg]
    have hm_bot : -exp (2 * I * m / (2 * ((1 : ℕ) : ℂ) + 1)) ∉ ofReal '' Ici (1 : ℝ) := by
      rw [Nat.cast_one, hexp_bot]; exact hz1
    have hm_step : ∀ p ≤ 1,
        -exp (2 * I * m * (2 * ((1 : ℕ) : ℂ) + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ) := fun p hp ↦ by
      rw [Nat.cast_one]; interval_cases p <;> [exact hexp_0 ▸ hz2; exact hexp_1 ▸ hz6]
    have hsum := lerchZeta_double_sum (-s) a' m 1 1 hm_bot hm_step ha'
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
      at hsum
    simp only [Finset.Icc_self, Finset.sum_singleton, neg_neg, Nat.cast_zero, Nat.cast_one] at hsum
    have he1 : exp (I * m * (2 * (1 : ℂ) + 1) ^ 0) = u ^ 3 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
    have he2 : exp (I * m * (2 * (1 : ℂ) + 1) ^ 1) = u ^ 9 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
    have he3 : exp (I * m * (-2 * (1 : ℂ) + 2 * 1 + 1) * ((2 * (1 : ℂ) + 1) ^ ((0 : ℤ) - 1))) =
        u := by
      dsimp only [u, m]; congr 1; norm_num; ring_nf; rw [I_sq]; ring
    have he4 : exp (4 * I * (1 : ℂ) * m * ((2 * (1 : ℂ) + 1) ^ ((0 : ℤ) - 1))) = u ^ 4 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; norm_num; ring_nf; rw [I_sq]; ring
    have he5 : exp (I * m * (-2 * (1 : ℂ) + 2 * 1 + 1) * ((2 * (1 : ℂ) + 1) ^ ((1 : ℤ) - 1))) =
        u ^ 3 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; norm_num; ring_nf; rw [I_sq]; ring
    have he6 : exp (4 * I * (1 : ℂ) * m * ((2 * (1 : ℂ) + 1) ^ ((1 : ℤ) - 1))) = u ^ 12 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; norm_num; ring_nf; rw [I_sq]; ring
    have he7 : exp (I * m / (2 * (1 : ℂ) + 1)) = u := by
      dsimp only [u, m]; congr 1; ring_nf; rw [I_sq]; ring
    rw [hexp_bot, hexp_0, hexp_1, he1, he2, he3, he4, he5, he6, he7,
      show (2 * (1 : ℂ) + 1) ^ 0 = 1 by norm_num, Complex.one_cpow,
      show (2 * (1 : ℂ) + 1) ^ 1 = 3 by norm_num,
      show (1 : ℂ) / (2 * (1 : ℂ) + 1) = 1 / 3 by norm_num, three_inv_cpow_neg,
      show (a' * (1 : ℂ)⁻¹ + 1) / 2 = (a + 1) / 3 by dsimp [a']; ring,
      show (a' * (3 : ℂ)⁻¹ + 1) / 2 = (a + 4) / 9 by dsimp [a']; ring,
      show (a' * (1 : ℂ)⁻¹ + 1 - 2 * 1 / (2 * (1 : ℂ) + 1)) / 2 = a / 3 by dsimp [a']; ring,
      show (1 / 3 : ℂ) + (a + 1) / 3 = (a + 2) / 3 by ring,
      show (a' * (3 : ℂ)⁻¹ + 1 - 2 * 1 / (2 * (1 : ℂ) + 1)) / 2 = (a + 1) / 9 by dsimp [a']; ring,
      show (1 / 3 : ℂ) + (a + 4) / 9 = (a + 7) / 9 by ring,
      show (2 * (1 : ℂ) * a' + a' + 1) / 2 = a by dsimp [a']; ring,
      show u ^ 9 = u ^ 3 * -(z ^ 2) by rw [← hu6]; ring,
      show u ^ 12 = z ^ 4 by rw [show 12 = 6 * 2 by rfl, pow_mul, hu6]; ring, ← hu2] at hsum
    have hmul := three_cpow_mul_neg s
    have h3 : (3 : ℂ) ^ (-s) * (3 : ℂ) ^ (-s) * (3 : ℂ) ^ s = (3 : ℂ) ^ (-s) := by
      rw [mul_assoc, hmul, mul_one]
    rw [nine_cpow_neg_eq_sq, ← hu2]
    refine mul_left_cancel₀ hu_ne ?_
    linear_combination (3 : ℂ) ^ (-s) * hsum - u * lerchZeta (-(u ^ 2)) s a * hmul -
      (u * lerchZeta (z ^ 2) s (a / 3) - 2 * u ^ 3 * lerchZeta (z ^ 2) s ((a + 1) / 3) +
        u ^ 5 * lerchZeta (z ^ 2) s ((a + 2) / 3)) * h3

/-- Functional equation for $\Phi(-\sqrt[3]{-z}, s, a)$ across the slit plane. -/
theorem lerchZeta_functional_eq_cube_root (z s a : ℂ)
    (hw : -(-z) ^ (1 / 3 : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (ha : ∀ k : ℕ, a + k ≠ 0) :
    Complex.lerchZeta (-(-z) ^ (1 / 3 : ℂ)) s a =
      (3 : ℂ) ^ (-s) * (Complex.lerchZeta z s (a / 3) -
        (-z) ^ (1 / 3 : ℂ) * Complex.lerchZeta z s ((a + 1) / 3) +
        (-z) ^ (2 / 3 : ℂ) * Complex.lerchZeta z s ((a + 2) / 3)) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [neg_zero, Complex.zero_cpow (by norm_num : (1 / 3 : ℂ) ≠ 0),
      Complex.zero_cpow (by norm_num : (2 / 3 : ℂ) ≠ 0), zero_mul, sub_zero, add_zero,
      lerchZeta_zero_div_three ha]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz0
    let L : ℂ := Complex.log (-z)
    let u : ℂ := exp (L / 6)
    have hu_ne : u ≠ 0 := exp_ne_zero _
    have hu2 : u ^ 2 = (-z) ^ (1 / 3 : ℂ) := by
      dsimp only [u, L]; rw [Complex.cpow_def_of_ne_zero hnz, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hu4 : u ^ 4 = (-z) ^ (2 / 3 : ℂ) := by
      dsimp only [u, L]; rw [Complex.cpow_def_of_ne_zero hnz, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hu6 : u ^ 6 = -z := by
      dsimp only [u, L]; rw [← Complex.exp_nat_mul,
        show ((6 : ℕ) : ℂ) * (log (-z) / 6) = log (-z) by push_cast; ring, Complex.exp_log hnz]
    let m : ℂ := -I * L / 2
    let a' : ℂ := (2 * a - 1) / 3
    have ha' : ∀ l : ℕ, (2 * ((1 : ℕ) : ℂ) + 1) * a' + (2 * (l : ℂ) + 1) ≠ 0 := fun l h0 ↦
      ha l (by rw [Nat.cast_one] at h0; dsimp only [a'] at h0; linear_combination h0 / 2)
    have hexp_bot : -exp (2 * I * m / (2 * (1 : ℂ) + 1)) = -(-z) ^ (1 / 3 : ℂ) := by
      rw [← hu2]; dsimp only [u, m]; rw [← Complex.exp_nat_mul]
      congr 2; push_cast; ring_nf; rw [I_sq]; ring
    have hexp_0 : -exp (2 * I * m * (2 * (1 : ℂ) + 1) ^ 0) = z := by
      rw [show exp (2 * I * m * (2 * (1 : ℂ) + 1) ^ 0) = u ^ 6 by
        dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1
        push_cast; ring_nf; rw [I_sq]; ring, hu6, neg_neg]
    have hm_bot : -exp (2 * I * m / (2 * ((1 : ℕ) : ℂ) + 1)) ∉ ofReal '' Ici (1 : ℝ) := by
      rw [Nat.cast_one, hexp_bot]; exact hw
    have hm_step : ∀ p ≤ 0,
        -exp (2 * I * m * (2 * ((1 : ℕ) : ℂ) + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ) := fun p hp ↦ by
      obtain rfl : p = 0 := Nat.le_zero.mp hp; rw [Nat.cast_one, hexp_0]; exact hz
    have hsum := lerchZeta_double_sum (-s) a' m 0 1 hm_bot hm_step ha'
    rw [Finset.sum_range_one, Finset.sum_range_one] at hsum
    simp only [Finset.Icc_self, Finset.sum_singleton, neg_neg, Nat.cast_zero, Nat.cast_one] at hsum
    have he1 : exp (I * m * (2 * (1 : ℂ) + 1) ^ 0) = u ^ 3 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
    have he2 : exp (I * m * (-2 * (1 : ℂ) + 2 * 1 + 1) * ((2 * (1 : ℂ) + 1) ^ ((0 : ℤ) - 1))) =
        u := by
      dsimp only [u, m]; congr 1; norm_num; ring_nf; rw [I_sq]; ring
    have he3 : exp (4 * I * (1 : ℂ) * m * ((2 * (1 : ℂ) + 1) ^ ((0 : ℤ) - 1))) = u ^ 4 := by
      dsimp only [u, m]; rw [← Complex.exp_nat_mul]; congr 1; norm_num; ring_nf; rw [I_sq]; ring
    have he4 : exp (I * m / (2 * (1 : ℂ) + 1)) = u := by
      dsimp only [u, m]; congr 1; ring_nf; rw [I_sq]; ring
    rw [hexp_bot, hexp_0, he1, he2, he3, he4,
      show (2 * (1 : ℂ) + 1) ^ 0 = 1 by norm_num, Complex.one_cpow,
      show (1 : ℂ) / (2 * (1 : ℂ) + 1) = 1 / 3 by norm_num, three_inv_cpow_neg,
      show (a' * (1 : ℂ)⁻¹ + 1) / 2 = (a + 1) / 3 by dsimp [a']; ring,
      show (a' * (1 : ℂ)⁻¹ + 1 - 2 * 1 / (2 * (1 : ℂ) + 1)) / 2 = a / 3 by dsimp [a']; ring,
      show (1 / 3 : ℂ) + (a + 1) / 3 = (a + 2) / 3 by ring,
      show (2 * (1 : ℂ) * a' + a' + 1) / 2 = a by dsimp [a']; ring, ← hu2] at hsum
    have hmul := three_cpow_mul_neg s
    rw [← hu2, ← hu4]
    refine mul_left_cancel₀ hu_ne ?_
    linear_combination (3 : ℂ) ^ (-s) * hsum - u * lerchZeta (-(u ^ 2)) s a * hmul

/-! ### 5. Repaired Trigonometric Double Finite Sum -/

private lemma exp_mul_lerchZeta_neg_one_half {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    exp (I * θ) * lerchZeta (-exp (2 * I * θ)) (-1) (1 / 2) =
      -(I / 4) * Complex.tan θ * (Complex.cos θ)⁻¹ := by
  have hcut := Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ
  have hv : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc := cos_ne_zero_of_abs_re_lt hθ
  have h1 := one_add_exp_two_I_ne_zero hθ
  have he := exp_ne_zero (I * θ)
  have hcomb : (1 / 2 : ℂ) / (1 + exp (2 * I * θ)) + -exp (2 * I * θ) / (1 + exp (2 * I * θ)) ^ 2 =
      -(exp (2 * I * θ) - 1) / (2 * (1 + exp (2 * I * θ)) ^ 2) := by
    field_simp [h1]; ring
  rw [Complex.lerchZeta_neg_one_snd hcut hv, sub_neg_eq_add, hcomb,
    ← two_mul_I_mul_sin_mul_exp, ← two_mul_cos_mul_exp, Complex.tan_eq_sin_div_cos]
  field_simp [hc, he]; ring

private lemma trig_double_sum_tan_sec_of_strip {x : ℂ} {n z : ℕ}
    (hx : |x.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        -2 * exp (I * Real.pi * ((j : ℂ) + z)) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) *
          (Complex.cos (x * (2 * z + 1) ^ p))⁻¹ *
          ((2 * (z : ℂ) + 1) * Complex.tan (x * (2 * z + 1) ^ p) *
              Complex.cos (2 * (j : ℂ) * x * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) -
            2 * (j : ℂ) * Complex.sin (2 * (j : ℂ) * x * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))) +
      (∑ p ∈ Finset.range (n + 1),
        (1 - exp (I * Real.pi * z)) * (2 * (z : ℂ) + 1) ^ p *
          Complex.tan (x * (2 * z + 1) ^ p) * (Complex.cos (x * (2 * z + 1) ^ p))⁻¹) =
      (2 * (z : ℂ) + 1) ^ n * Complex.tan (x * (2 * z + 1) ^ n) *
          (Complex.cos (x * (2 * z + 1) ^ n))⁻¹ -
        (2 * (z : ℂ) + 1)⁻¹ * Complex.tan (x / (2 * z + 1)) *
          (Complex.cos (x / (2 * z + 1)))⁻¹ := by
  let q : ℂ := 2 * (z : ℂ) + 1
  have hq_ne : q ≠ 0 := two_mul_nat_add_one_ne_zero z
  have ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * 0 + (2 * (l : ℂ) + 1) ≠ 0 := fun l ↦ by
    rw [mul_zero, zero_add]; exact_mod_cast (Nat.succ_pos (2 * l)).ne'
  obtain ⟨hbot_re, hstep_re⟩ := strip_theta_bounds hx
  obtain ⟨ha₁, ha₂, ha₃, _⟩ := lerchZeta_third_arg_ne_zero ha
  have hsum := lerchZeta_double_sum_strip 1 0 x n z hx ha
  simp only [cpow_one, zero_mul, mul_zero, add_zero, zero_add] at hsum
  refine mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero I_ne_zero (by norm_num : (4 : ℂ) ≠ 0))) ?_
  rw [mul_add, add_comm, mul_sub]
  refine Eq.trans ?_ (Eq.trans hsum ?_)
  · congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      symm
      rw [mul_assoc (((-1 : ℂ) ^ (z + 1) + 1) * (2 * (z : ℂ) + 1) ^ p),
        show I * x * (2 * (z : ℂ) + 1) ^ p = I * (x * (2 * (z : ℂ) + 1) ^ p) by ring,
        show 2 * I * x * (2 * (z : ℂ) + 1) ^ p = 2 * I * (x * (2 * (z : ℂ) + 1) ^ p) by ring,
        exp_mul_lerchZeta_neg_one_half (hstep_re p hpn), exp_I_pi_mul_nat, pow_succ (-1 : ℂ)]
      ring
    · simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      let θ : ℂ := x * q ^ p
      let φ : ℂ := 2 * (j : ℂ) * x * (q ^ ((p : ℤ) - 1))
      have hθ_re : |θ.re| < Real.pi / 2 := hstep_re p hpn
      have hcut : -exp (2 * I * θ) ∉ ofReal '' Ici (1 : ℝ) :=
        Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ_re
      have h1 : 1 - -exp (2 * I * θ) ≠ 0 := by
        rw [sub_neg_eq_add]; exact one_add_exp_two_I_ne_zero hθ_re
      have hv_half : ∀ l : ℕ, (1 / 2 : ℂ) + l ≠ 0 := by simpa using ha₁ p
      have hv_m : ∀ l : ℕ, (1 - 2 * (j : ℂ) / q) / 2 + l ≠ 0 := by simpa [q] using ha₂ p j hj
      have hv_p : ∀ l : ℕ, (j : ℂ) / q + 1 / 2 + l ≠ 0 := by simpa [q] using ha₃ p j hj
      have hdiff_m : lerchZeta (-exp (2 * I * θ)) (-1) ((1 - 2 * (j : ℂ) / q) / 2) =
          lerchZeta (-exp (2 * I * θ)) (-1) (1 / 2) - ((j : ℂ) / q) * (1 - -exp (2 * I * θ))⁻¹ := by
        rw [Complex.lerchZeta_neg_one_snd hcut hv_m, Complex.lerchZeta_neg_one_snd hcut hv_half]
        field_simp [h1]; ring
      have hdiff_p : lerchZeta (-exp (2 * I * θ)) (-1) ((j : ℂ) / q + 1 / 2) =
          lerchZeta (-exp (2 * I * θ)) (-1) (1 / 2) + ((j : ℂ) / q) * (1 - -exp (2 * I * θ))⁻¹ := by
        rw [Complex.lerchZeta_neg_one_snd hcut hv_p, Complex.lerchZeta_neg_one_snd hcut hv_half]
        field_simp [h1]; ring
      have hqpow : q * (q ^ ((p : ℤ) - 1)) = q ^ p := by
        rw [← zpow_one_add₀ hq_ne, show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring, zpow_natCast]
      have hexp_m : exp (I * x * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) =
          exp (I * θ) * exp (-φ * I) := by
        rw [← exp_add]; congr 1; dsimp only [θ, φ, q]; linear_combination I * x * hqpow
      have hexp_4 : exp (4 * I * (j : ℂ) * x * (q ^ ((p : ℤ) - 1))) = exp (2 * (φ * I)) := by
        congr 1; dsimp only [φ]; ring
      have hcos_φ : exp (-φ * I) * (1 + exp (2 * (φ * I))) = 2 * Complex.cos φ := by
        rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero, mul_add, mul_one, ← exp_add,
          show -φ * I + 2 * (φ * I) = φ * I by ring, add_comm]
      have hsin_φ : exp (-φ * I) * (exp (2 * (φ * I)) - 1) = 2 * I * Complex.sin φ := by
        rw [Complex.sin, show 2 * I * ((exp (-φ * I) - exp (φ * I)) * I / 2) =
          (I ^ 2) * (exp (-φ * I) - exp (φ * I)) by ring, I_sq, mul_sub, mul_one, ← exp_add,
          show -φ * I + 2 * (φ * I) = φ * I by ring]
        ring
      symm
      change (-1 : ℂ) ^ (j + z + 1) * (q ^ p) *
          exp (I * x * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) *
          (lerchZeta (-exp (2 * I * x * q ^ p)) (-1) ((1 - 2 * (j : ℂ) / q) / 2) +
            exp (4 * I * (j : ℂ) * x * (q ^ ((p : ℤ) - 1))) *
              lerchZeta (-exp (2 * I * x * q ^ p)) (-1) ((j : ℂ) / q + 1 / 2)) =
        -(I / 4) * (-2 * exp (I * Real.pi * ((j : ℂ) + z)) * (q ^ ((p : ℤ) - 1)) *
          (Complex.cos θ)⁻¹ * (q * Complex.tan θ * Complex.cos φ - 2 * (j : ℂ) * Complex.sin φ))
      rw [show 2 * I * x * q ^ p = 2 * I * θ by dsimp [θ]; ring, hdiff_m, hdiff_p, hexp_m, hexp_4,
        mul_assoc ((-1 : ℂ) ^ (j + z + 1) * q ^ p),
        show exp (I * θ) * exp (-φ * I) *
            (lerchZeta (-exp (2 * I * θ)) (-1) (1 / 2) - (j : ℂ) / q * (1 - -exp (2 * I * θ))⁻¹ +
            exp (2 * (φ * I)) * (lerchZeta (-exp (2 * I * θ)) (-1) (1 / 2) +
              (j : ℂ) / q * (1 - -exp (2 * I * θ))⁻¹)) =
          (exp (I * θ) * lerchZeta (-exp (2 * I * θ)) (-1) (1 / 2)) *
              (exp (-φ * I) * (1 + exp (2 * (φ * I)))) +
            (exp (I * θ) * (1 - -exp (2 * I * θ))⁻¹) * ((j : ℂ) / q) *
              (exp (-φ * I) * (exp (2 * (φ * I)) - 1)) by ring,
        exp_mul_lerchZeta_neg_one_half hθ_re, exp_mul_inv_one_add_exp, hcos_φ, hsin_φ,
        exp_I_pi_mul_add_nat, pow_succ (-1 : ℂ), ← hqpow, mul_inv (2 : ℂ) (Complex.cos θ),
        div_eq_mul_inv (j : ℂ)]
      field_simp [hq_ne]; ring
  · congr 1
    · rw [mul_assoc ((2 * (z : ℂ) + 1) ^ n),
        show I * x * (2 * (z : ℂ) + 1) ^ n = I * (x * (2 * (z : ℂ) + 1) ^ n) by ring,
        show 2 * I * x * (2 * (z : ℂ) + 1) ^ n = 2 * I * (x * (2 * (z : ℂ) + 1) ^ n) by ring,
        exp_mul_lerchZeta_neg_one_half (hstep_re n le_rfl)]
      ring
    · rw [one_div, mul_assoc (2 * (z : ℂ) + 1)⁻¹,
        show I * x / (2 * (z : ℂ) + 1) = I * (x / (2 * (z : ℂ) + 1)) by ring,
        show 2 * I * x / (2 * (z : ℂ) + 1) = 2 * I * (x / (2 * (z : ℂ) + 1)) by ring,
        exp_mul_lerchZeta_neg_one_half hbot_re]
      ring

/-- Trigonometric tangent-secant double finite sum in derivative form (with repaired
$-2 e^{i\pi(j+z)}$ sign) outside the cosine zeros. -/
theorem trig_double_sum_tan_sec (x : ℂ) (n z : ℕ)
    (hx_bot : Complex.cos (x / (2 * z + 1)) ≠ 0)
    (hx_step : ∀ p ≤ n, Complex.cos (x * (2 * z + 1) ^ p) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        -2 * Complex.exp (I * Real.pi * (j + z)) * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1)) *
          (Complex.cos (x * (2 * z + 1) ^ p))⁻¹ *
          ((2 * z + 1 : ℂ) * Complex.tan (x * (2 * z + 1) ^ p) *
              Complex.cos (2 * j * x * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1))) -
            2 * j * Complex.sin (2 * j * x * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1))))) +
      (∑ p ∈ Finset.range (n + 1),
        (1 - Complex.exp (I * Real.pi * z)) * (2 * z + 1 : ℂ) ^ p *
          Complex.tan (x * (2 * z + 1) ^ p) * (Complex.cos (x * (2 * z + 1) ^ p))⁻¹) =
      (2 * z + 1 : ℂ) ^ n * Complex.tan (x * (2 * z + 1) ^ n) *
          (Complex.cos (x * (2 * z + 1) ^ n))⁻¹ -
        (2 * z + 1 : ℂ)⁻¹ * Complex.tan (x / (2 * z + 1)) *
          (Complex.cos (x / (2 * z + 1)))⁻¹ := by
  let q : ℂ := 2 * (z : ℂ) + 1
  let S : ℂ → ℕ → ℂ := fun w p ↦ Complex.cos (w * q ^ p) ^ 2
  let S₀ : ℂ → ℂ := fun w ↦ Complex.cos (w / q) ^ 2
  let lhs : ℂ → ℂ := fun w ↦
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        -2 * exp (I * Real.pi * ((j : ℂ) + z)) * (q ^ ((p : ℤ) - 1)) *
          (Complex.cos (w * q ^ p))⁻¹ *
          (q * Complex.tan (w * q ^ p) * Complex.cos (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))) -
            2 * (j : ℂ) * Complex.sin (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))))) +
      ∑ p ∈ Finset.range (n + 1),
        (1 - exp (I * Real.pi * z)) * q ^ p * Complex.tan (w * q ^ p) * (Complex.cos (w * q ^ p))⁻¹
  let rhs : ℂ → ℂ := fun w ↦
    q ^ n * Complex.tan (w * q ^ n) * (Complex.cos (w * q ^ n))⁻¹ -
      q⁻¹ * Complex.tan (w / q) * (Complex.cos (w / q))⁻¹
  let B : ℂ → ℕ → ℂ := fun w p ↦
    (∑ j ∈ Finset.Icc 1 z,
        -2 * exp (I * Real.pi * ((j : ℂ) + z)) * (q ^ ((p : ℤ) - 1)) *
          (q * Complex.sin (w * q ^ p) * Complex.cos (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))) -
            2 * (j : ℂ) * Complex.cos (w * q ^ p) *
              Complex.sin (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))))) +
      (1 - exp (I * Real.pi * z)) * q ^ p * Complex.sin (w * q ^ p)
  let F₁ : ℂ → ℂ := fun w ↦ ∑ p ∈ Finset.range (n + 1),
    S₀ w * (∏ r ∈ (Finset.range (n + 1)).erase p, S w r) * B w p
  let F₂ : ℂ → ℂ := fun w ↦
    S₀ w * (∏ r ∈ (Finset.range (n + 1)).erase n, S w r) * (q ^ n * Complex.sin (w * q ^ n)) -
      (∏ r ∈ Finset.range (n + 1), S w r) * (q⁻¹ * Complex.sin (w / q))
  have hF₁_diff : Differentiable ℂ F₁ := by dsimp only [F₁, S₀, S, B, q]; fun_prop
  have hF₂_diff : Differentiable ℂ F₂ := by dsimp only [F₂, S₀, S, q]; fun_prop
  have hclear (w : ℂ) (hw₀ : Complex.cos (w / q) ≠ 0) (hw : ∀ p ≤ n, Complex.cos (w * q ^ p) ≠ 0) :
      (lhs w * (S₀ w * ∏ r ∈ Finset.range (n + 1), S w r) = F₁ w) ∧
        (rhs w * (S₀ w * ∏ r ∈ Finset.range (n + 1), S w r) = F₂ w) := by
    refine ⟨?_, ?_⟩
    · dsimp only [lhs, F₁]; rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      let cp : ℂ := Complex.cos (w * q ^ p)
      let sp : ℂ := Complex.sin (w * q ^ p)
      have hcp : cp ≠ 0 := hw p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      have hp_term : ((∑ j ∈ Finset.Icc 1 z,
            -2 * exp (I * Real.pi * ((j : ℂ) + z)) * (q ^ ((p : ℤ) - 1)) * cp⁻¹ *
              (q * (sp / cp) * Complex.cos (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))) -
                2 * (j : ℂ) * Complex.sin (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))))) +
          (1 - exp (I * Real.pi * z)) * q ^ p * (sp / cp) * cp⁻¹) * (cp ^ 2) =
          (∑ j ∈ Finset.Icc 1 z,
              -2 * exp (I * Real.pi * ((j : ℂ) + z)) * (q ^ ((p : ℤ) - 1)) *
                (q * sp * Complex.cos (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))) -
                  2 * (j : ℂ) * cp * Complex.sin (2 * (j : ℂ) * w * (q ^ ((p : ℤ) - 1))))) +
            (1 - exp (I * Real.pi * z)) * q ^ p * sp := by
        rw [add_mul, Finset.sum_mul]; congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hcp]
        · field_simp [hcp]
      rw [← Finset.prod_erase_mul (Finset.range (n + 1)) (S w) hp]
      change _ * (S₀ w * ((∏ r ∈ (Finset.range (n + 1)).erase p, S w r) * cp ^ 2)) = _
      rw [Complex.tan_eq_sin_div_cos]; dsimp only [B]
      linear_combination (S₀ w * ∏ r ∈ (Finset.range (n + 1)).erase p, S w r) * hp_term
    · have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      let cn : ℂ := Complex.cos (w * q ^ n); let sn : ℂ := Complex.sin (w * q ^ n)
      let c0 : ℂ := Complex.cos (w / q); let s0 : ℂ := Complex.sin (w / q)
      have hcn : cn ≠ 0 := hw n le_rfl
      have hc0 : c0 ≠ 0 := hw₀
      dsimp only [rhs, F₂]
      rw [← Finset.prod_erase_mul (Finset.range (n + 1)) (S w) hn_mem,
        Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos]
      change (q ^ n * (sn / cn) * cn⁻¹ - q⁻¹ * (s0 / c0) * c0⁻¹) *
          (c0 ^ 2 * ((∏ r ∈ (Finset.range (n + 1)).erase n, S w r) * cn ^ 2)) =
        c0 ^ 2 * (∏ r ∈ (Finset.range (n + 1)).erase n, S w r) * (q ^ n * sn) -
          ((∏ r ∈ (Finset.range (n + 1)).erase n, S w r) * cn ^ 2) * (q⁻¹ * s0)
      field_simp [hc0, hcn]
  have hR_pos : 0 < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n) :=
    div_pos Real.pi_pos (mul_pos zero_lt_two (pow_pos (by positivity) n))
  have hF_eq : F₁ x = F₂ x := eq_of_entire_of_eq_on_strip hF₁_diff hF₂_diff hR_pos (fun w hw ↦ by
    obtain ⟨hb, hs⟩ := strip_theta_bounds hw
    have hc := hclear w (cos_ne_zero_of_abs_re_lt hb) fun p hp ↦ cos_ne_zero_of_abs_re_lt (hs p hp)
    rw [← hc.1, ← hc.2]; dsimp only [lhs, rhs, q]; rw [trig_double_sum_tan_sec_of_strip hw]) x
  have hden_ne : S₀ x * ∏ r ∈ Finset.range (n + 1), S x r ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx_bot) (Finset.prod_ne_zero_iff.mpr fun r hr ↦
      pow_ne_zero 2 (hx_step r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))))
  obtain ⟨hc1, hc2⟩ := hclear x hx_bot hx_step
  exact mul_right_cancel₀ hden_ne (by dsimp only [lhs, rhs, q] at hc1 hc2; rw [hc1, hc2, hF_eq])

/-- Trigonometric tangent-secant double finite sum in multi-sine closed form (with repaired
$-2 e^{i\pi(j+z)}$ sign on the double sum). -/
theorem trig_double_sum_repaired (x : ℂ) (n z : ℕ)
    (hx_bot : Complex.cos (x / (2 * z + 1)) ≠ 0)
    (hx_step : ∀ p ≤ n, Complex.cos (x * (2 * z + 1) ^ p) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        -2 * Complex.exp (I * Real.pi * (j + z)) * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1)) *
          (Complex.cos (x * (2 * z + 1) ^ p))⁻¹ *
          ((2 * z + 1 : ℂ) * Complex.tan (x * (2 * z + 1) ^ p) *
              Complex.cos (2 * j * x * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1))) -
            2 * j * Complex.sin (2 * j * x * ((2 * z + 1 : ℂ) ^ ((p : ℤ) - 1))))) +
      (∑ p ∈ Finset.range (n + 1),
        (1 - Complex.exp (I * Real.pi * z)) * (2 * z + 1 : ℂ) ^ p *
          Complex.tan (x * (2 * z + 1) ^ p) * (Complex.cos (x * (2 * z + 1) ^ p))⁻¹) =
      (1 / (8 * (z : ℂ) + 4)) * ((Complex.cos (x / (2 * z + 1)))⁻¹ ^ 2 *
        ((2 * (z : ℂ) + 1) ^ (n + 1) *
            (2 * Complex.sin (x * (2 * z + 1) ^ n) -
              Complex.sin (x * (2 / (2 * (z : ℂ) + 1) - (2 * z + 1) ^ n)) +
              Complex.sin (x * ((2 * (z : ℂ) + 1) ^ n + 2 / (2 * z + 1)))) -
          Complex.sin (x * (1 / (2 * (z : ℂ) + 1) - 2 * (2 * z + 1) ^ n)) -
          Complex.sin (x * (2 * (2 * (z : ℂ) + 1) ^ n + 1 / (2 * z + 1))) -
          2 * Complex.sin (x / (2 * z + 1))) *
        (Complex.cos (x * (2 * z + 1) ^ n))⁻¹ ^ 2) := by
  rw [trig_double_sum_tan_sec x n z hx_bot hx_step]
  let q : ℂ := 2 * (z : ℂ) + 1
  have hq_ne : q ≠ 0 := two_mul_nat_add_one_ne_zero z
  have h8z : (8 * (z : ℂ) + 4) = 4 * q := by dsimp [q]; ring
  let A : ℂ := x * q ^ n
  let B : ℂ := x / q
  have hcosA : Complex.cos A ≠ 0 := hx_step n le_rfl
  have hcosB : Complex.cos B ≠ 0 := hx_bot
  have hsin1 : 2 * Complex.sin A - Complex.sin (2 * B - A) + Complex.sin (A + 2 * B) =
      4 * Complex.sin A * Complex.cos B ^ 2 := by
    rw [sub_eq_add_neg (2 * B) A, Complex.sin_add, Complex.sin_neg, Complex.cos_neg,
      Complex.sin_add A (2 * B), Complex.cos_two_mul]
    ring
  have hsin2 : Complex.sin (B - 2 * A) + Complex.sin (2 * A + B) + 2 * Complex.sin B =
      4 * Complex.sin B * Complex.cos A ^ 2 := by
    rw [sub_eq_add_neg B (2 * A), Complex.sin_add, Complex.sin_neg, Complex.cos_neg,
      Complex.sin_add (2 * A) B, Complex.cos_two_mul]
    ring
  change q ^ n * Complex.tan A * (Complex.cos A)⁻¹ - q⁻¹ * Complex.tan B * (Complex.cos B)⁻¹ =
    (1 / (8 * (z : ℂ) + 4)) * ((Complex.cos B)⁻¹ ^ 2 *
      (q ^ (n + 1) * (2 * Complex.sin A - Complex.sin (x * (2 / q - q ^ n)) +
          Complex.sin (x * (q ^ n + 2 / q))) -
        Complex.sin (x * (1 / q - 2 * q ^ n)) -
        Complex.sin (x * (2 * q ^ n + 1 / q)) - 2 * Complex.sin B) *
      (Complex.cos A)⁻¹ ^ 2)
  rw [show x * (2 / q - q ^ n) = 2 * B - A by dsimp [A, B]; ring,
    show x * (q ^ n + 2 / q) = A + 2 * B by dsimp [A, B]; ring,
    show x * (1 / q - 2 * q ^ n) = B - 2 * A by dsimp [A, B]; ring,
    show x * (2 * q ^ n + 1 / q) = 2 * A + B by dsimp [A, B]; ring, hsin1,
    show q ^ (n + 1) * (4 * Complex.sin A * Complex.cos B ^ 2) - Complex.sin (B - 2 * A) -
        Complex.sin (2 * A + B) - 2 * Complex.sin B =
      q ^ (n + 1) * (4 * Complex.sin A * Complex.cos B ^ 2) -
        (Complex.sin (B - 2 * A) + Complex.sin (2 * A + B) + 2 * Complex.sin B) by ring,
    hsin2, h8z, pow_succ q n, Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos]
  field_simp [hq_ne, hcosA, hcosB]

/-! ### 6. Hurwitz–Lerch and Trigonometric Double Finite Product -/

private lemma one_add_sub_I_exp_ne_zero {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    1 + I * exp (I * θ) ≠ 0 ∧ 1 - I * exp (I * θ) ≠ 0 := by
  have hre : 0 < (exp (I * θ)).re := by
    rw [exp_re, show (I * θ).im = θ.re by simp [mul_im]]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;>
    (have := congrArg Complex.im h0; simp at this; linarith)

private lemma neg_I_mul_tan_ne_zero {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    -I * Complex.tan ((2 * θ + Real.pi) / 4) ≠ 0 := by
  obtain ⟨hp, hm⟩ := one_add_sub_I_exp_ne_zero hθ
  let α : ℂ := (2 * θ + Real.pi) / 4
  have hsq : exp (α * I) * exp (α * I) = I * exp (I * θ) := by
    rw [← exp_add, show α * I + α * I = (Real.pi : ℂ) / 2 * I + I * θ by dsimp [α]; ring,
      exp_add, exp_pi_div_two_mul_I]
  have hneg : exp (-α * I) * exp (α * I) = 1 := by
    rw [← exp_add, show -α * I + α * I = 0 by ring, exp_zero]
  have hsin_ne : Complex.sin α ≠ 0 := fun h0 ↦ hm <| by
    have h1 := congrArg (· * (-2 * I)) h0
    rw [Complex.sin, zero_mul, show ((exp (-α * I) - exp (α * I)) * I / 2) * (-2 * I) =
      exp (-α * I) - exp (α * I) by ring_nf; rw [I_sq]; ring] at h1
    have hmul := congrArg (· * exp (α * I)) h1
    rw [sub_mul, hneg, hsq, zero_mul] at hmul; exact hmul
  have hcos_ne : Complex.cos α ≠ 0 := fun h0 ↦ hp <| by
    have h1 := congrArg (· * 2) h0
    rw [Complex.cos, zero_mul, div_mul_cancel₀ _ two_ne_zero] at h1
    have hmul := congrArg (· * exp (α * I)) h1
    rw [add_mul, hsq, hneg, zero_mul, add_comm] at hmul; exact hmul
  rw [Complex.tan_eq_sin_div_cos]
  exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (div_ne_zero hsin_ne hcos_ne)

/-- Double finite product identity relating the Hurwitz–Lerch transcendent at $s = 1$ to products
of linear-exponential powers and boundary tangent-cotangent powers on the strip
$|\mathrm{Re}(m)| < \pi / (2(2z + 1)^n)$. -/
theorem lerchZeta_trig_double_prod (m : ℂ) (n z : ℕ)
    (hm : |m.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        Complex.exp (I * (-1 : ℂ) ^ (j + z) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) 1
              (1 / 2 - (j : ℂ) / (2 * z + 1)) +
            Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) 1
                 ((j : ℂ) / (2 * z + 1) + 1 / 2)))) *
      (∏ p ∈ Finset.range (n + 1),
        (1 - I * Complex.exp (I * m * (2 * z + 1) ^ p)) ^
            (((-1 : ℂ) ^ (z + 1) + 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹) *
          (1 + I * Complex.exp (I * m * (2 * z + 1) ^ p)) ^
            (((-1 : ℂ) ^ z - 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹)) =
      (I * Complex.cot ((2 * m + 2 * Real.pi * z + Real.pi) / (8 * z + 4))) ^ (2 * z + 1) *
        (-I * Complex.tan ((2 * m * (2 * z + 1) ^ n + Real.pi) / 4)) ^
          (((2 * (z : ℂ) + 1) ^ n)⁻¹) := by
  have hq_ne := two_mul_nat_add_one_ne_zero z
  have ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * 0 + (2 * (l : ℂ) + 1) ≠ 0 := fun l ↦ by
    rw [mul_zero, zero_add]; exact_mod_cast (Nat.succ_pos (2 * l)).ne'
  obtain ⟨hbot_re, hstep_re⟩ := strip_theta_bounds hm
  have hsum := lerchZeta_double_sum_strip (-1) 0 m n z hm ha
  simp only [Complex.cpow_neg_one, zero_mul, mul_zero, zero_add, neg_neg,
    one_div (2 * (z : ℂ) + 1), inv_inv] at hsum
  have hexp_eq := congrArg (fun w : ℂ ↦ exp (-I * w)) hsum
  rw [mul_add, exp_add, mul_comm (exp _), Finset.mul_sum, Finset.mul_sum, Complex.exp_sum,
    Complex.exp_sum] at hexp_eq
  refine Eq.trans ?_ (Eq.trans hexp_eq ?_)
  · congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      symm; rw [Finset.mul_sum, Complex.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [pow_succ (-1 : ℂ) (j + z),
        show (1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 = 1 / 2 - (j : ℂ) / (2 * z + 1) by ring]
      congr 1; ring
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      let θ : ℂ := m * (2 * (z : ℂ) + 1) ^ p
      obtain ⟨hp_ne, hm_ne⟩ := one_add_sub_I_exp_ne_zero (hstep_re p hpn)
      have hlerch := Complex.exp_mul_lerchZeta_one_one_half (hstep_re p hpn)
      symm
      rw [show I * m * (2 * (z : ℂ) + 1) ^ p = I * θ by dsimp [θ]; ring,
        show 2 * I * m * (2 * (z : ℂ) + 1) ^ p = 2 * I * θ by dsimp [θ]; ring,
        mul_assoc (((-1 : ℂ) ^ (z + 1) + 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹), hlerch,
        show -I * (((-1 : ℂ) ^ (z + 1) + 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹ *
            (-I * (log (1 + I * exp (I * θ)) - log (1 - I * exp (I * θ))))) =
          log (1 - I * exp (I * θ)) * (((-1 : ℂ) ^ (z + 1) + 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹) +
            log (1 + I * exp (I * θ)) * (((-1 : ℂ) ^ z - 1) * ((2 * (z : ℂ) + 1) ^ p)⁻¹) by
          rw [pow_succ (-1 : ℂ) z]; ring_nf; rw [I_sq]; ring,
        exp_add, ← Complex.cpow_def_of_ne_zero hm_ne, ← Complex.cpow_def_of_ne_zero hp_ne]
  · have htan_eq := Complex.exp_mul_lerchZeta_one_one_half_eq_log_tan (hstep_re n le_rfl)
    have hcot_eq := Complex.exp_mul_lerchZeta_one_one_half_eq_log_cot hbot_re
    have htan_ne : -I * Complex.tan ((2 * m * (2 * (z : ℂ) + 1) ^ n + Real.pi) / 4) ≠ 0 := by
      simpa [mul_assoc] using neg_I_mul_tan_ne_zero (hstep_re n le_rfl)
    have hcot_arg : (2 * (m / (2 * (z : ℂ) + 1)) + Real.pi) / 4 =
        (2 * m + 2 * Real.pi * z + Real.pi) / (8 * z + 4) := by
      rw [show (8 * (z : ℂ) + 4) = 4 * (2 * (z : ℂ) + 1) by ring]; field_simp [hq_ne]; ring
    have hcot_inv : I * Complex.cot ((2 * (m / (2 * (z : ℂ) + 1)) + Real.pi) / 4) =
        (-I * Complex.tan ((2 * (m / (2 * (z : ℂ) + 1)) + Real.pi) / 4))⁻¹ := by
      rw [Complex.tan_eq_sin_div_cos, Complex.cot_eq_cos_div_sin, mul_inv, inv_div,
        show (-I : ℂ)⁻¹ = I by rw [inv_eq_iff_eq_inv, inv_I]]
    have hcot_ne : I * Complex.cot ((2 * m + 2 * Real.pi * z + Real.pi) / (8 * z + 4)) ≠ 0 := by
      rw [← hcot_arg, hcot_inv]; exact inv_ne_zero (neg_I_mul_tan_ne_zero hbot_re)
    rw [mul_assoc (((2 * (z : ℂ) + 1) ^ n)⁻¹),
      show I * m * (2 * (z : ℂ) + 1) ^ n = I * (m * (2 * (z : ℂ) + 1) ^ n) by ring,
      show 2 * I * m * (2 * (z : ℂ) + 1) ^ n = 2 * I * (m * (2 * (z : ℂ) + 1) ^ n) by ring,
      htan_eq, mul_assoc (2 * (z : ℂ) + 1),
      show I * m / (2 * (z : ℂ) + 1) = I * (m / (2 * (z : ℂ) + 1)) by ring,
      show 2 * I * m / (2 * (z : ℂ) + 1) = 2 * I * (m / (2 * (z : ℂ) + 1)) by ring,
      hcot_eq, hcot_arg,
      show 2 * (m * (2 * (z : ℂ) + 1) ^ n) + Real.pi = 2 * m * (2 * (z : ℂ) + 1) ^ n + Real.pi by
        ring,
      show -I * (((2 * (z : ℂ) + 1) ^ n)⁻¹ *
            (I * log (-I * Complex.tan ((2 * m * (2 * (z : ℂ) + 1) ^ n + Real.pi) / 4))) -
          (2 * (z : ℂ) + 1) *
            (-I * log (I * Complex.cot ((2 * m + 2 * Real.pi * z + Real.pi) / (8 * z + 4))))) =
        ((2 * z + 1 : ℕ) : ℂ) *
            log (I * Complex.cot ((2 * m + 2 * Real.pi * z + Real.pi) / (8 * z + 4))) +
          log (-I * Complex.tan ((2 * m * (2 * (z : ℂ) + 1) ^ n + Real.pi) / 4)) *
            (((2 * (z : ℂ) + 1) ^ n)⁻¹) by
        push_cast; ring_nf; rw [I_sq]; ring,
      exp_add, Complex.exp_nat_mul, Complex.exp_log hcot_ne,
      ← Complex.cpow_def_of_ne_zero htan_ne]

end Papers.arxiv_2309_03342
