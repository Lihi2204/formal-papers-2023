module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Functional Equations for the Hurwitz–Lerch Zeta and Polylogarithm Functions

Formalizes the odd-modulus multisection functional equation for `Complex.hurwitzLerchCont` and
derives Theorem 4.1, Examples 1, 3, 4, 16,
23 (Case-1 counterexample + sharp repair), and 28 from `arXiv:2306.12565` under standard Lean
axioms. See `README.md#formalization-notes` for Example 23.
-/

public section

open Set Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2306_12565

private lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz), Complex.cpow_def_of_ne_zero hrC,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hr hz,
    ← Complex.ofReal_log hr.le, add_mul]

private lemma cos_eq_exp_add (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + (Complex.exp (Complex.I * z))⁻¹) / 2 := by
  rw [Complex.cos, ← Complex.exp_neg]; congr 1; congr 1 <;> congr 1 <;> ring

private lemma sin_eq_exp_sub (z : ℂ) :
    Complex.sin z =
      (Complex.exp (Complex.I * z) - (Complex.exp (Complex.I * z))⁻¹) / (2 * Complex.I) := by
  rw [Complex.sin, ← Complex.exp_neg, show -z * Complex.I = -(Complex.I * z) by ring,
    show z * Complex.I = Complex.I * z by ring]
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private lemma trig_two_eq (z : ℂ) :
    Complex.cos (2 * z) =
      (Complex.exp (2 * Complex.I * z) + (Complex.exp (2 * Complex.I * z))⁻¹) / 2 ∧
    Complex.sin (2 * z) =
      (Complex.exp (2 * Complex.I * z) - (Complex.exp (2 * Complex.I * z))⁻¹) /
        (2 * Complex.I) := by
  refine ⟨?_, ?_⟩ <;> [rw [cos_eq_exp_add]; rw [sin_eq_exp_sub]] <;>
    rw [mul_left_comm, ← mul_assoc]

private lemma trig_two_pi_div (n j : ℕ) :
    Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))) =
      (Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) +
        (Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))⁻¹) / 2 ∧
    Complex.sin (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))) =
      (Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) -
        (Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))⁻¹) /
        (2 * Complex.I) := by
  have harg : Complex.I * (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))) =
      2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) := by ring
  refine ⟨?_, ?_⟩ <;> [rw [cos_eq_exp_add]; rw [sin_eq_exp_sub]] <;> rw [harg]

private lemma nat_add_nat_add_one_ne_zero (r n : ℕ) : (r : ℂ) + ((n : ℂ) + 1) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) n]

private lemma norm_neg_exp_two_I_mul_le_one {θ : ℂ} (hθ : 0 ≤ θ.im) :
    ‖-Complex.exp (2 * Complex.I * θ)‖ ≤ 1 := by
  rw [norm_neg, Complex.norm_exp, show (2 * Complex.I * θ).re = -2 * θ.im by simp [Complex.mul_re]]
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma neg_exp_two_I_mul_odd_ne_one (n : ℕ) {m : ℂ}
    (hm_cos : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0) :
    -Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1)) ≠ 1 := by
  intro h; have hexp : Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1)) = -1 := by
    linear_combination -h
  set e := Complex.exp (Complex.I * ((2 * (n : ℂ) + 1) * m))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hw : e * e = -1 := by dsimp [e]; rw [← Complex.exp_add]; convert hexp using 2; ring
  have hsum : e + e⁻¹ = 0 :=
    mul_left_cancel₀ he (by rw [mul_add, mul_inv_cancel₀ he, hw, neg_add_cancel, mul_zero])
  exact hm_cos (by rw [cos_eq_exp_add, hsum, zero_div])

private lemma neg_exp_two_I_shift_ne_one (n j : ℕ) {m : ℂ}
    (hm_cos : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0) :
    -Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) ≠ 1 := by
  intro h; have hN : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  have hpow := congrArg (fun z : ℂ ↦ z ^ (2 * n + 1)) (by linear_combination -h :
    Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) = -1)
  rw [← Complex.exp_nat_mul, show ((2 * n + 1 : ℕ) : ℂ) *
      (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) =
      (j : ℂ) * (2 * Real.pi * Complex.I) + 2 * Complex.I * m * (2 * (n : ℂ) + 1) by
        push_cast; field_simp [hN], Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, one_mul, Odd.neg_one_pow ⟨n, rfl⟩] at hpow
  exact neg_exp_two_I_mul_odd_ne_one n hm_cos (by linear_combination -hpow)

private lemma im_pi_div (n j : ℕ) : (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)).im = 0 := by
  rw [show Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) =
    ((Real.pi * (j : ℝ) / (2 * (n : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

private lemma cos_two_I_mul_half_ne_zero {w : ℂ} (k : ℕ) (hk : w ^ k ≠ -1) :
    Complex.cos ((k : ℂ) * (-Complex.I * Complex.log w / 2)) ≠ 0 := by
  intro hc; have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hc
  rw [cos_eq_exp_add] at hc
  set e := Complex.exp (Complex.I * ((k : ℂ) * (-Complex.I * Complex.log w / 2)))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have h0 : e + e⁻¹ = 0 := (div_eq_zero_iff.mp hc).resolve_right two_ne_zero
  have hw_sq : e ^ 2 = -1 := by
    have h1 : e ^ 2 + 1 = e * (e + e⁻¹) := by field_simp [he]
    rw [h0, mul_zero] at h1; linear_combination h1
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
  dsimp [e] at hw_sq
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) *
      (Complex.I * ((k : ℂ) * (-Complex.I * Complex.log w / 2))) = (k : ℂ) * Complex.log w by
        calc _ = (k : ℂ) * (Complex.I * -Complex.I) * Complex.log w := by push_cast; ring
          _ = _ := by rw [hI, mul_one],
    Complex.exp_nat_mul, Complex.exp_log hw0] at hw_sq
  exact hk hw_sq

private lemma im_neg_I_log_nonneg_and_exp {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    0 ≤ (-Complex.I * Complex.log w).im ∧
      Complex.exp (Complex.I * (-Complex.I * Complex.log w)) = w := by
  refine ⟨?_, ?_⟩
  · rw [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.log_re, neg_nonneg]
    exact Real.log_nonpos (norm_pos_iff.mpr hw0).le hw1
  · have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
    rw [← mul_assoc, hI, one_mul, Complex.exp_log hw0]

private lemma neg_one_cpow_div (n j : ℕ) :
    (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) =
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show Real.pi * Complex.I * ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) =
      Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + (j : ℂ) * (Real.pi * Complex.I) by
        ring, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; ring

private lemma neg_one_cpow_mul_odd (n j : ℕ) :
    (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) =
      (-1 : ℂ) ^ j * ((-1 : ℂ) ^ (1 / (2 * (n : ℂ) + 1))) ^ j := by
  rw [neg_one_cpow_div, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    ← Complex.exp_nat_mul]; congr 2; ring

private lemma neg_exp_two_pi_div_odd (n j : ℕ) (m : ℂ) :
    -Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) =
      -((-1 : ℂ) ^ (1 / (2 * (n : ℂ) + 1))) ^ (2 * j) * Complex.exp (Complex.I * m) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, ← Complex.exp_nat_mul,
    neg_mul, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma exp_pi_I_div_odd_props (d : ℕ) (hd : 3 ≤ d) :
    let η := (-1 : ℂ) ^ (1 / (d : ℂ))
    η = Complex.exp (Real.pi * Complex.I / (d : ℂ)) ∧ η ^ d = -1 ∧ 1 + η ≠ 0 ∧
      ∀ k : ℕ, (-1 : ℂ) ^ ((k : ℂ) / (d : ℂ)) = η ^ k := by
  intro η; have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hη : η = Complex.exp (Real.pi * Complex.I / (d : ℂ)) := by
    dsimp [η]; rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]; congr 1; ring
  refine ⟨hη, ?_, ?_, fun k ↦ ?_⟩
  · rw [hη, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_pi_mul_I]
  · intro h; have hre := congrArg Complex.re h
    rw [hη, show Real.pi * Complex.I / (d : ℂ) = ((Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.zero_re] at hre
    have hc := Real.cos_pos_of_mem_Ioo (x := Real.pi / (d : ℝ))
      ⟨by linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < d), Real.pi_pos],
        div_lt_div_of_pos_left Real.pi_pos (by positivity) (by exact_mod_cast (by omega : 2 < d))⟩
    linarith
  · rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one, hη,
      ← Complex.exp_nat_mul]; congr 1; ring

private lemma hurwitzLerchCont_zero_left_eq (s a : ℂ) (ha : ∀ r : ℕ, (r : ℂ) + a ≠ 0) :
    Complex.hurwitzLerchCont 0 s a = (a ^ s)⁻¹ := by
  rw [Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_norm_lt_one (by simp),
    hurwitzLerchZeta_zero_left s ha, one_div]

/-! ### General Multisection Functional Equation -/

/-- General odd-modulus $(2n+1)$-section functional equation for `Complex.hurwitzLerchCont`. -/
theorem hurwitzLerchCont_multisection (n : ℕ) (s v m : ℂ)
    (hm_im : 0 ≤ m.im) (hm_cos : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0)
    (hv : ∀ r : ℕ, (r : ℂ) + v ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m))) s v =
      (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - s) *
        Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1))) s
          ((v + (n : ℂ)) / (2 * (n : ℂ) + 1)) := by
  let N : ℕ := 2 * n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_cast : (N : ℂ) = 2 * (n : ℂ) + 1 := by dsimp [N]; push_cast; ring
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN_ne : (2 * (n : ℂ) + 1) ≠ 0 := hN_cast ▸ hN0
  let θ : ℕ → ℂ := fun j ↦ Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m
  let zj : ℕ → ℂ := fun j ↦ -Complex.exp (2 * Complex.I * θ j)
  let Z : ℂ := -Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1))
  let v' : ℂ := (v + (n : ℂ)) / (2 * (n : ℂ) + 1)
  have hzj_norm (j : ℕ) : ‖zj j‖ ≤ 1 :=
    norm_neg_exp_two_I_mul_le_one (by simp [θ, im_pi_div, hm_im])
  have hzj_ne (j : ℕ) : zj j ≠ 1 := neg_exp_two_I_shift_ne_one n j hm_cos
  have hZ_norm : ‖Z‖ ≤ 1 := by
    dsimp [Z]; rw [show 2 * Complex.I * m * (2 * (n : ℂ) + 1) = 2 * Complex.I * (m * (N : ℂ)) by
      rw [hN_cast]; ring]
    exact norm_neg_exp_two_I_mul_le_one (by
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, mul_zero, zero_add]
      exact mul_nonneg hm_im (by positivity))
  have hZ_ne : Z ≠ 1 := neg_exp_two_I_mul_odd_ne_one n hm_cos
  have hv' (q : ℕ) : (q : ℂ) + v' ≠ 0 := fun h ↦ hv (N * q + n) (by
    have hm := congrArg (fun x ↦ (2 * (n : ℂ) + 1) * x) h; simp only [mul_zero] at hm
    convert hm using 1; dsimp [v', N]; push_cast; field_simp [hN_ne]; ring)
  let lhs : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range N,
    (-1 : ℂ) ^ j * Complex.exp (Complex.I * θ j) * Complex.hurwitzLerchCont (zj j) w v
  let rhs : ℂ → ℂ := fun w ↦ (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - w) *
    Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1)) * Complex.hurwitzLerchCont Z w v'
  have hlhs_an : AnalyticOnNhd ℂ lhs univ :=
    (Differentiable.differentiableOn (Differentiable.fun_sum fun j _ ↦
      (differentiable_const _).mul (Complex.differentiable_hurwitzLerchCont
        (.inr ⟨hzj_norm j, hzj_ne j⟩) hv))).analyticOnNhd isOpen_univ
  have hrhs_an : AnalyticOnNhd ℂ rhs univ :=
    (Differentiable.differentiableOn ((((differentiable_const _).mul
      ((differentiable_id.const_sub 1).const_cpow (.inl hN_ne))).mul
      (differentiable_const _)).mul
      (Complex.differentiable_hurwitzLerchCont (.inr ⟨hZ_norm, hZ_ne⟩) hv'))).analyticOnNhd
      isOpen_univ
  have hfreq : lhs =ᶠ[𝓝 (2 : ℂ)] rhs := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
    have hL : HasSum (fun r : ℕ ↦ ∑ j ∈ Finset.range N,
        ((-1 : ℂ) ^ j * Complex.exp (Complex.I * θ j)) * ((zj j) ^ r / ((r : ℂ) + v) ^ w))
        (lhs w) := hasSum_sum fun j _ ↦ by
      rw [Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re
        (hzj_norm j) (hzj_ne j) hw hv]
      exact (hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re (hzj_norm j) hw hv).mul_left _
    have hR : HasSum (fun q : ℕ ↦ ((-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - w) *
        Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1))) * (Z ^ q / ((q : ℂ) + v') ^ w))
        (rhs w) := by
      dsimp [rhs]
      rw [Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re hZ_norm hZ_ne hw hv']
      exact (hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re hZ_norm hw hv').mul_left _
    let ι : ℕ → ℕ := fun q ↦ N * q + n
    have hι_inj : Function.Injective ι := fun a b h ↦
      Nat.mul_left_cancel (by omega : 0 < N) (by dsimp [ι] at h; omega)
    have hterm_rew (r : ℕ) : ∑ j ∈ Finset.range N,
        ((-1 : ℂ) ^ j * Complex.exp (Complex.I * θ j)) * ((zj j) ^ r / ((r : ℂ) + v) ^ w) =
        ((-1 : ℂ) ^ r * Complex.exp (Complex.I * m * (2 * (r : ℂ) + 1)) / ((r : ℂ) + v) ^ w) *
          ∑ j ∈ Finset.range N,
            (Complex.exp (2 * Real.pi * Complex.I * ((r + n + 1 : ℕ) : ℂ) / (N : ℂ))) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [zj, θ]; rw [neg_pow (Complex.exp _), ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        show (-1 : ℂ) ^ j = Complex.exp ((j : ℂ) * (Real.pi * Complex.I)) by
          rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]]
      have hexp : Complex.exp ((j : ℂ) * (Real.pi * Complex.I)) *
          Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) *
          Complex.exp ((r : ℂ) * (2 * Complex.I *
            (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m))) =
          Complex.exp (Complex.I * m * (2 * (r : ℂ) + 1)) * Complex.exp ((j : ℂ) *
            (2 * Real.pi * Complex.I * ((r + n + 1 : ℕ) : ℂ) / (N : ℂ))) := by
        simp only [← Complex.exp_add]; congr 1; rw [hN_cast]; push_cast; field_simp [hN_ne]; ring
      linear_combination ((-1 : ℂ) ^ r / ((r : ℂ) + v) ^ w) * hexp
    have hsum_zero : ∀ r : ℕ, r ∉ Set.range ι →
        ∑ j ∈ Finset.range N, ((-1 : ℂ) ^ j * Complex.exp (Complex.I * θ j)) *
          ((zj j) ^ r / ((r : ℂ) + v) ^ w) = 0 := fun r hr ↦ by
      rw [hterm_rew r]
      set ω := Complex.exp (2 * Real.pi * Complex.I * ((r + n + 1 : ℕ) : ℂ) / (N : ℂ))
      have hωN : ω ^ N = 1 := by
        dsimp [ω]; rw [← Complex.exp_nat_mul, show (N : ℂ) *
            (2 * Real.pi * Complex.I * ((r + n + 1 : ℕ) : ℂ) / (N : ℂ)) =
            ((r + n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0],
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      have hω1 : ω ≠ 1 := fun h1 ↦ by
        rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
        have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hdiv : ((r + n + 1 : ℕ) : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by
          rw [← mul_div_assoc,
            show 2 * Real.pi * Complex.I * ((r + n + 1 : ℕ) : ℂ) / (N : ℂ) =
              (k : ℂ) * (2 * Real.pi * Complex.I) from hk]; ring)
        have hint : ((r + n + 1 : ℕ) : ℤ) = k * (N : ℤ) := by
          exact_mod_cast (div_eq_iff hN0).mp hdiv
        have hpos : (0 : ℤ) < ((r + n + 1 : ℕ) : ℤ) := by omega
        have hkpos : 1 ≤ k := by nlinarith [show (0 : ℤ) < (N : ℤ) by omega]
        obtain ⟨q, hq⟩ : ∃ q : ℕ, k = (q : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
        have hnat : r + n + 1 = (q + 1) * N := by exact_mod_cast (hq ▸ hint)
        rw [show (q + 1) * N = N * q + (2 * n + 1) by dsimp [N]; ring] at hnat
        exact hr ⟨q, by dsimp [ι]; omega⟩
      rw [geom_sum_eq hω1 N, hωN, sub_self, zero_div, mul_zero]
    refine ((Function.Injective.hasSum_iff hι_inj hsum_zero).mpr hL).unique
      (hR.congr_fun fun q ↦ ?_)
    change ∑ j ∈ Finset.range N, ((-1 : ℂ) ^ j * Complex.exp (Complex.I * θ j)) *
      ((zj j) ^ (ι q) / (((ι q : ℕ) : ℂ) + v) ^ w) = _
    rw [hterm_rew (ι q)]
    have hω :
        Complex.exp (2 * Real.pi * Complex.I * ((ι q + n + 1 : ℕ) : ℂ) / (N : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((ι q + n + 1 : ℕ) : ℂ) / (N : ℂ) =
          ((q + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
            dsimp [ι, N]; push_cast; field_simp [hN_ne]; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp only [hω, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    dsimp [Z]
    rw [show (((ι q : ℕ) : ℂ) + v) ^ w = (2 * (n : ℂ) + 1) ^ w * ((q : ℂ) + v') ^ w by
        rw [show ((ι q : ℕ) : ℂ) + v = ((N : ℝ) : ℂ) * ((q : ℂ) + v') by
            dsimp [ι, v', N]; push_cast; field_simp [hN_ne]; ring,
          ofReal_pos_mul_cpow hN_pos (hv' q) w, Complex.ofReal_natCast, hN_cast],
      show (-1 : ℂ) ^ (ι q) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ q by
        dsimp [ι, N]; rw [pow_add, pow_mul, Odd.neg_one_pow ⟨n, rfl⟩, mul_comm],
      show Complex.exp (Complex.I * m * (2 * ((ι q : ℕ) : ℂ) + 1)) =
        Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1)) *
          (Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1))) ^ q by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; dsimp [ι, N]; push_cast; ring,
      neg_pow (Complex.exp _), ← show (N : ℂ) / (2 * (n : ℂ) + 1) ^ w =
        (2 * (n : ℂ) + 1) ^ (1 - w) by
        rw [hN_cast, sub_eq_add_neg, Complex.cpow_add _ _ hN_ne, Complex.cpow_one,
          Complex.cpow_neg, div_eq_mul_inv]]
    ring
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an isPreconnected_univ
    (mem_univ (2 : ℂ)) hfreq (mem_univ s)

/-! ### Theorem 4.1 and Example 1 -/

/-- Extended Blumberg–Dieckmann functional equation for `Complex.hurwitzLerchCont`. -/
theorem extended_blumberg_dieckmann_fslf (n : ℕ) (k a m : ℂ)
    (hm_im : 0 ≤ m.im) (hm_cos : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0)
    (ha : ∀ r : ℕ, (r : ℂ) + 1 / 2 * (1 - Complex.I * Complex.log a) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
          (-k) (1 / 2 * (1 - Complex.I * Complex.log a)) =
      Complex.I ^ (-k) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
        (Complex.I * (2 * (n : ℂ) + 1)) ^ k *
        Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1))) (-k)
          ((2 * (n : ℂ) - Complex.I * Complex.log a + 1) / (4 * (n : ℂ) + 2)) := by
  have h := hurwitzLerchCont_multisection n (-k) (1 / 2 * (1 - Complex.I * Complex.log a))
    m hm_im hm_cos ha
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hN_cast : ((2 * (n : ℝ) + 1 : ℝ) : ℂ) = 2 * (n : ℂ) + 1 := by push_cast; ring
  have hN_ne : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hIpow : Complex.I ^ (-k) * (Complex.I * (2 * (n : ℂ) + 1)) ^ k =
      (2 * (n : ℂ) + 1) ^ k := by
    rw [mul_comm Complex.I _, ← hN_cast, ofReal_pos_mul_cpow hN_pos Complex.I_ne_zero k, hN_cast,
      ← mul_assoc, mul_comm (Complex.I ^ (-k)), mul_assoc, ← Complex.cpow_add _ _ Complex.I_ne_zero]
    simp
  rw [show (1 / 2 * (1 - Complex.I * Complex.log a) + (n : ℂ)) / (2 * (n : ℂ) + 1) =
      (2 * (n : ℂ) - Complex.I * Complex.log a + 1) / (4 * (n : ℂ) + 2) by
        rw [show 4 * (n : ℂ) + 2 = 2 * (2 * (n : ℂ) + 1) by ring]; field_simp [hN_ne]; ring,
    show (2 * (n : ℂ) + 1) ^ (1 - -k) = (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 1) ^ k by
      rw [sub_neg_eq_add, Complex.cpow_add _ _ hN_ne, Complex.cpow_one], ← hIpow] at h
  linear_combination h

/-- Alternate form of the odd-modulus Hurwitz–Lerch functional equation. -/
theorem hurwitzLerchCont_alternate_fe (n : ℕ) (k a m : ℂ)
    (hm_im : 0 ≤ m.im) (hm_cos : Complex.cos ((2 * (n : ℂ) + 1) * (m / 2)) ≠ 0)
    (ha : ∀ r : ℕ, (r : ℂ) + a ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
          (-k) a =
      (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (k + 1) * Complex.exp (Complex.I * m * (n : ℂ)) *
        Complex.hurwitzLerchCont (-Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1)))
          (-k) ((a + (n : ℂ)) / (2 * (n : ℂ) + 1)) := by
  have h := hurwitzLerchCont_multisection n (-k) a (m / 2) (by simp; linarith) hm_cos ha
  have hL : ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m / 2)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m / 2)))
          (-k) a =
      Complex.exp (Complex.I * m / 2) * ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * (n : ℂ) + 1) + 1)) *
          Complex.hurwitzLerchCont
            (-Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
            (-k) a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_one_cpow_div n j,
      show Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m / 2)) =
        Complex.exp (Complex.I * m / 2) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) by
        rw [← Complex.exp_add]; congr 1; ring,
      show 2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m / 2) =
        Complex.I * (2 * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m) by ring]; ring
  rw [hL, show Complex.exp (Complex.I * (m / 2) * (2 * (n : ℂ) + 1)) =
      Complex.exp (Complex.I * m / 2) * Complex.exp (Complex.I * m * (n : ℂ)) by
        rw [← Complex.exp_add]; congr 1; ring,
    show 2 * Complex.I * (m / 2) * (2 * (n : ℂ) + 1) =
      Complex.I * m * (2 * (n : ℂ) + 1) by ring, show (1 : ℂ) - -k = k + 1 by ring] at h
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination h)

/-! ### Examples 3 and 4: Cubic and Quintic Functional Equations -/

/-- Cubic functional equation for `Complex.hurwitzLerchCont`. -/
theorem hurwitzLerchCont_cubic_fe {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz3 : z ^ 3 ≠ 1)
    (ha : ∀ r : ℕ, (r : ℂ) + a ≠ 0) :
    Complex.hurwitzLerchCont z s a =
      (3 : ℂ) ^ (1 - s) * z * Complex.hurwitzLerchCont (z ^ 3) s ((a + 1) / 3) -
        (-1 : ℂ) ^ (2 / 3 : ℂ) *
          Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (1 / 3 : ℂ) * z) s a +
        (-1 : ℂ) ^ (1 / 3 : ℂ) *
          Complex.hurwitzLerchCont ((-1 : ℂ) ^ (2 / 3 : ℂ) * z) s a := by
  set η : ℂ := (-1 : ℂ) ^ (1 / 3 : ℂ)
  obtain ⟨_, hη3, hη_ne, hηk⟩ := exp_pi_I_div_odd_props 3 (by decide)
  rw [show ((3 : ℕ) : ℂ) = 3 from Nat.cast_ofNat] at hη3 hη_ne hηk
  have hη_cyc : 1 - η + η ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hη3 : (1 + η) * (1 - η + η ^ 2) = 0)).resolve_left hη_ne
  rw [show (-1 : ℂ) ^ (2 / 3 : ℂ) = η ^ 2 by rw [← hηk 2]; norm_num]
  by_cases hz0 : z = 0
  · subst hz0; simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul,
      hurwitzLerchCont_zero_left_eq s a ha]; linear_combination (a ^ s)⁻¹ * hη_cyc
  · set m : ℂ := -Complex.I * Complex.log (-z)
    obtain ⟨hm_im, hexp_m⟩ := im_neg_I_log_nonneg_and_exp (neg_ne_zero.mpr hz0) (by rwa [norm_neg])
    have hm_n3 : (-z) ^ 3 ≠ -1 := fun h ↦ hz3 (by linear_combination -h)
    have hm_cos : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (m / 2)) ≠ 0 := by
      convert cos_two_I_mul_half_ne_zero 3 hm_n3 using 2; dsimp [m]; push_cast; ring
    have hfe := hurwitzLerchCont_alternate_fe 1 (-s) a m hm_im hm_cos ha
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hfe
    have hc (j : ℕ) : (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * ((1 : ℕ) : ℂ) + 1) + 1)) =
        (-1 : ℂ) ^ j * η ^ j := by convert neg_one_cpow_mul_odd 1 j using 2; simp [η]; norm_num
    have ha_p (j : ℕ) : -Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) /
        (2 * ((1 : ℕ) : ℂ) + 1) + m)) = η ^ (2 * j) * z := by
      convert neg_exp_two_pi_div_odd 1 j m using 1; rw [hexp_m]; simp [η]; norm_num
    rw [ha_p 0, ha_p 1, ha_p 2, hc 0, hc 1, hc 2,
      show -Complex.exp (Complex.I * m * (2 * ((1 : ℕ) : ℂ) + 1)) = z ^ 3 by
        rw [show Complex.I * m * (2 * ((1 : ℕ) : ℂ) + 1) = ((3 : ℕ) : ℂ) * (Complex.I * m) by
          push_cast; ring, Complex.exp_nat_mul, hexp_m]; ring,
      show Complex.exp (Complex.I * m * ((1 : ℕ) : ℂ)) = -z by rw [Nat.cast_one, mul_one, hexp_m],
      show η ^ (2 * 0) * z = z by simp, show η ^ (2 * 1) * z = η ^ 2 * z by simp,
      show η ^ (2 * 2) * z = -η * z by linear_combination η * z * hη3] at hfe
    simp only [pow_zero, one_mul, pow_one, neg_one_mul, neg_neg] at hfe
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) = 3 by norm_num, show (-s + 1 : ℂ) = 1 - s by ring,
      show (a + ((1 : ℕ) : ℂ)) / 3 = (a + 1) / 3 by norm_num] at hfe
    linear_combination hfe

/-- Quintic functional equation for `Complex.hurwitzLerchCont`. -/
theorem hurwitzLerchCont_quintic_fe {z s a : ℂ} (hz : ‖z‖ ≤ 1) (hz5 : z ^ 5 ≠ -1)
    (ha : ∀ r : ℕ, (r : ℂ) + a ≠ 0) :
    Complex.hurwitzLerchCont (-z) s a =
      (5 : ℂ) ^ (1 - s) * z ^ 2 * Complex.hurwitzLerchCont (-z ^ 5) s ((a + 2) / 5) +
        (-1 : ℂ) ^ (3 / 5 : ℂ) *
          Complex.hurwitzLerchCont ((-1 : ℂ) ^ (1 / 5 : ℂ) * z) s a +
        (-1 : ℂ) ^ (1 / 5 : ℂ) *
          Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (2 / 5 : ℂ) * z) s a -
        (-1 : ℂ) ^ (2 / 5 : ℂ) *
          ((-1 : ℂ) ^ (2 / 5 : ℂ) *
            Complex.hurwitzLerchCont ((-1 : ℂ) ^ (3 / 5 : ℂ) * z) s a +
            Complex.hurwitzLerchCont (-(-1 : ℂ) ^ (4 / 5 : ℂ) * z) s a) := by
  set η : ℂ := (-1 : ℂ) ^ (1 / 5 : ℂ)
  obtain ⟨_, hη5, hη_ne, hηk⟩ := exp_pi_I_div_odd_props 5 (by decide)
  rw [show ((5 : ℕ) : ℂ) = 5 from Nat.cast_ofNat] at hη5 hη_ne hηk
  have hη_cyc : 1 - η + η ^ 2 - η ^ 3 + η ^ 4 = 0 :=
    (mul_eq_zero.mp (by linear_combination hη5 :
      (1 + η) * (1 - η + η ^ 2 - η ^ 3 + η ^ 4) = 0)).resolve_left hη_ne
  rw [show (-1 : ℂ) ^ (2 / 5 : ℂ) = η ^ 2 by rw [← hηk 2]; norm_num,
    show (-1 : ℂ) ^ (3 / 5 : ℂ) = η ^ 3 by rw [← hηk 3]; norm_num,
    show (-1 : ℂ) ^ (4 / 5 : ℂ) = η ^ 4 by rw [← hηk 4]; norm_num]
  by_cases hz0 : z = 0
  · subst hz0; simp only [neg_zero, zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, hurwitzLerchCont_zero_left_eq s a ha]
    linear_combination (a ^ s)⁻¹ * hη_cyc
  · set m : ℂ := -Complex.I * Complex.log z
    obtain ⟨hm_im, hexp_m⟩ := im_neg_I_log_nonneg_and_exp hz0 hz
    have hm_cos : Complex.cos ((2 * ((2 : ℕ) : ℂ) + 1) * (m / 2)) ≠ 0 := by
      convert cos_two_I_mul_half_ne_zero 5 hz5 using 2; ring
    have hfe := hurwitzLerchCont_alternate_fe 2 (-s) a m hm_im hm_cos ha
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hfe
    have hc (j : ℕ) : (-1 : ℂ) ^ ((j : ℂ) * (1 / (2 * ((2 : ℕ) : ℂ) + 1) + 1)) =
        (-1 : ℂ) ^ j * η ^ j := by convert neg_one_cpow_mul_odd 2 j using 2; simp [η]; norm_num
    have ha_p (j : ℕ) : -Complex.exp (Complex.I * (2 * Real.pi * (j : ℂ) /
        (2 * ((2 : ℕ) : ℂ) + 1) + m)) = -(η ^ (2 * j)) * z := by
      convert neg_exp_two_pi_div_odd 2 j m using 1; rw [hexp_m]; simp [η]; norm_num
    rw [ha_p 0, ha_p 1, ha_p 2, ha_p 3, ha_p 4, hc 0, hc 1, hc 2, hc 3, hc 4,
      show -Complex.exp (Complex.I * m * (2 * ((2 : ℕ) : ℂ) + 1)) = -z ^ 5 by
        rw [show Complex.I * m * (2 * ((2 : ℕ) : ℂ) + 1) = ((5 : ℕ) : ℂ) * (Complex.I * m) by
          push_cast; ring, Complex.exp_nat_mul, hexp_m],
      show Complex.exp (Complex.I * m * ((2 : ℕ) : ℂ)) = z ^ 2 by
        rw [show Complex.I * m * ((2 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * (Complex.I * m) by ring,
          Complex.exp_nat_mul, hexp_m],
      show -(η ^ (2 * 0)) * z = -z by simp, show -(η ^ (2 * 1)) * z = -η ^ 2 * z by ring,
      show -(η ^ (2 * 2)) * z = -η ^ 4 * z by ring,
      show -(η ^ (2 * 3)) * z = η * z by linear_combination -η * z * hη5,
      show -(η ^ (2 * 4)) * z = η ^ 3 * z by linear_combination -η ^ 3 * z * hη5] at hfe
    simp only [pow_zero, one_mul, pow_one, neg_one_mul, neg_neg] at hfe
    rw [show (2 * ((2 : ℕ) : ℂ) + 1) = 5 by norm_num, show (-s + 1 : ℂ) = 1 - s by ring,
      show (a + ((2 : ℕ) : ℂ)) / 5 = (a + 2) / 5 by norm_num,
      show ((-1 : ℂ) ^ 2) = 1 by norm_num, one_mul, show ((-1 : ℂ) ^ 3) = -1 by norm_num,
      neg_one_mul, show ((-1 : ℂ) ^ 4) = 1 by norm_num, one_mul] at hfe
    linear_combination hfe

/-! ### Example 16: Polylogarithm Specialization -/

/-- Specialization of the multisection equation to `Complex.polylogCont`. -/
theorem sum_hurwitzLerchCont_eq_polylogCont (n : ℕ) (k m : ℂ)
    (hm_im : 0 ≤ m.im) (hm_cos : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
          k ((n : ℂ) + 1) =
      -(-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - k) *
        Complex.exp (-2 * Complex.I * m * ((n : ℂ) + 1)) *
        Complex.polylogCont k (-Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1))) := by
  have h := hurwitzLerchCont_multisection n k ((n : ℂ) + 1) m hm_im hm_cos
    (fun r ↦ nat_add_nat_add_one_ne_zero r n)
  have hN : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  rw [(div_eq_one_iff_eq hN).mpr (by ring)] at h
  have hL : ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
          k ((n : ℂ) + 1) =
      Complex.exp (Complex.I * m) * ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
            k ((n : ℂ) + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) =
        Complex.exp (Complex.I * m) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) by
      rw [← Complex.exp_add]; congr 1; ring]; ring
  rw [Complex.polylogCont_def]
  rw [hL, show Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1)) =
      Complex.exp (Complex.I * m) * Complex.exp (-2 * Complex.I * m * ((n : ℂ) + 1)) *
        Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1)) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring] at h
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (by linear_combination h)

/-! ### Example 23: Sharp Repair and Literal Counterexample -/

private lemma cos_two_add_cos_ne_zero (n j : ℕ) {m : ℂ}
    (hm_cos : Complex.cos ((1 + 2 * (n : ℂ)) * m) ≠ 0) :
    Complex.cos (2 * m) + Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))) ≠ 0 := by
  intro h; have hN : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  set t := Complex.exp (2 * Complex.I * m)
  set u := Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))
  have ht : t ≠ 0 := Complex.exp_ne_zero _; have hu : u ≠ 0 := Complex.exp_ne_zero _
  have htrig : (t + u) * (t + u⁻¹) = 0 := by
    calc (t + u) * (t + u⁻¹) = 2 * t * ((t + t⁻¹) / 2 + (u + u⁻¹) / 2) := by
          field_simp [ht, hu]; ring
      _ = 2 * t * (Complex.cos (2 * m) +
            Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) := by
          rw [(trig_two_eq m).1, (trig_two_pi_div n j).1]
      _ = 0 := by rw [h, mul_zero]
  have huN : u ^ (2 * n + 1) = 1 := by
    dsimp [u]; rw [← Complex.exp_nat_mul, show ((2 * n + 1 : ℕ) : ℂ) *
        (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hcase (v : ℂ) (hv : v ^ (2 * n + 1) = 1) (htv : t = -v) :
      Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1)) = -1 := by
    have hp := congrArg (fun z : ℂ ↦ z ^ (2 * n + 1)) htv; dsimp [t] at hp
    rwa [← Complex.exp_nat_mul, neg_pow, hv, Odd.neg_one_pow ⟨n, rfl⟩, mul_one,
      show ((2 * n + 1 : ℕ) : ℂ) * (2 * Complex.I * m) =
        2 * Complex.I * m * (2 * (n : ℂ) + 1) by push_cast; ring] at hp
  have hpow := (mul_eq_zero.mp htrig).elim
    (fun h1 ↦ hcase u huN (by linear_combination h1))
    (fun h1 ↦ hcase u⁻¹ (by rw [inv_pow, huN, inv_one]) (by linear_combination h1))
  exact neg_exp_two_I_mul_odd_ne_one n (by rwa [show (2 * (n : ℂ) + 1) * m = (1 + 2 * (n : ℂ)) * m
    by ring]) (by linear_combination -hpow)

private lemma exp_shift_div (n j : ℕ) :
    Complex.exp (Complex.I * (j : ℂ) * (1 + 1 / (1 + 2 * (n : ℂ))) * Real.pi) =
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) := by
  have hN : 1 + 2 * (n : ℂ) ≠ 0 := by exact_mod_cast (show 1 + 2 * n ≠ 0 by omega)
  have hN' : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  rw [show Complex.I * (j : ℂ) * (1 + 1 / (1 + 2 * (n : ℂ))) * Real.pi =
      (j : ℂ) * (Real.pi * Complex.I) + Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) by
        field_simp [hN, hN']; ring, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private noncomputable def ex23Term (n j : ℕ) (m : ℂ) : ℂ :=
  Complex.exp (Complex.I * (j : ℂ) * (1 + 1 / (1 + 2 * (n : ℂ))) * Real.pi) /
    (Complex.cos (2 * m) + Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) ^ 2 *
    ((1 + (n : ℂ)) *
      (Complex.cos (2 * m) + Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) -
      Complex.I * Complex.sin (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))))

private noncomputable def ex23RHS (n : ℕ) (m : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) ^ 2 * Complex.sin (2 * m * (1 + (n : ℂ))) /
    (2 * (Complex.sin (2 * m) * Complex.cos (m * (1 + 2 * (n : ℂ))) ^ 2))

private lemma sum_trig_quotient_sq_of_real (n : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx_lt : x < Real.pi / (4 * (n : ℝ) + 2)) :
    ∑ j ∈ Finset.range (2 * n + 1), ex23Term n j (x : ℂ) = ex23RHS n (x : ℂ) := by
  let m : ℂ := (x : ℂ)
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hcos_pos : 0 < Real.cos ((2 * (n : ℝ) + 1) * x) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_pos hN_pos hx0, Real.pi_pos], by
      calc (2 * (n : ℝ) + 1) * x < (2 * (n : ℝ) + 1) * (Real.pi / (4 * (n : ℝ) + 2)) :=
          mul_lt_mul_of_pos_left hx_lt hN_pos
        _ = Real.pi / 2 := by field_simp [hN_pos.ne']; ring⟩
  have hsin_pos : 0 < Real.sin (2 * x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by
    rw [lt_div_iff₀ (by positivity)] at hx_lt; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n])
  have hcos_m : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0 := by
    rw [show (2 * (n : ℂ) + 1) * m = (((2 * (n : ℝ) + 1) * x : ℝ) : ℂ) by
        dsimp [m]; push_cast; ring, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hcos_neg : Complex.cos ((2 * (n : ℂ) + 1) * (-m)) ≠ 0 := by
    rw [mul_neg, Complex.cos_neg]; exact hcos_m
  have hsin_m : Complex.sin (2 * m) ≠ 0 := by
    rw [show 2 * m = ((2 * x : ℝ) : ℂ) by dsimp [m]; push_cast; ring, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hdiff := congrArg₂ (· - ·)
    (sum_hurwitzLerchCont_eq_polylogCont n (-1) m (by simp [m]) hcos_m)
    (sum_hurwitzLerchCont_eq_polylogCont n (-1) (-m) (by simp [m]) hcos_neg)
  rw [← Finset.sum_sub_distrib] at hdiff
  have hL_eq : (∑ j ∈ Finset.range (2 * n + 1),
      ((-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)))
          (-1) ((n : ℂ) + 1) -
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + -m)))
          (-1) ((n : ℂ) + 1))) =
      (-Complex.I * Complex.sin (2 * m)) * ∑ j ∈ Finset.range (2 * n + 1), ex23Term n j m := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw_p := neg_exp_two_I_shift_ne_one n j hcos_m
    have hw_n := neg_exp_two_I_shift_ne_one n j hcos_neg
    have ha_ne := fun r ↦ nat_add_nat_add_one_ne_zero r n
    rw [Complex.hurwitzLerchCont_neg_one_weight (.inr ⟨norm_neg_exp_two_I_mul_le_one
        (by simp [im_pi_div, m]), hw_p⟩) ha_ne,
      Complex.hurwitzLerchCont_neg_one_weight (.inr ⟨norm_neg_exp_two_I_mul_le_one
        (by simp [im_pi_div, m]), hw_n⟩) ha_ne]
    set u := Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))
    set t := Complex.exp (2 * Complex.I * m)
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _; have ht_ne : t ≠ 0 := Complex.exp_ne_zero _
    have hwp : -Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m)) =
        -(u * t) := by dsimp [u, t]; rw [← Complex.exp_add]; congr 2; ring
    have hwn : -Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + -m)) =
        -(u * t⁻¹) := by dsimp [u, t]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 2; ring
    have h1p : 1 + u * t ≠ 0 :=
      sub_neg_eq_add (1 : ℂ) (u * t) ▸ sub_ne_zero.mpr (hwp ▸ hw_p.symm)
    have h1n : (u + t) / t ≠ 0 := by
      have hn : 1 - -(u * t⁻¹) ≠ 0 := sub_ne_zero.mpr (hwn ▸ hw_n.symm)
      convert hn using 1; field_simp [ht_ne]; ring
    have hut : u + t ≠ 0 := fun h0 ↦ h1n (by rw [h0, zero_div])
    dsimp [ex23Term]
    rw [exp_shift_div, (trig_two_eq m).1, (trig_two_eq m).2,
      (trig_two_pi_div n j).1, (trig_two_pi_div n j).2, hwp, hwn]
    change _ * ((_ : ℂ) / (1 - -(u * t)) + -(u * t) / (1 - -(u * t)) ^ 2) -
      _ * (_ / (1 - -(u * t⁻¹)) + -(u * t⁻¹) / (1 - -(u * t⁻¹)) ^ 2) =
      (-Complex.I * ((t - t⁻¹) / (2 * Complex.I))) *
        (_ / ((t + t⁻¹) / 2 + (u + u⁻¹) / 2) ^ 2 *
          ((1 + (n : ℂ)) * ((t + t⁻¹) / 2 + (u + u⁻¹) / 2) -
            Complex.I * ((u - u⁻¹) / (2 * Complex.I))))
    rw [show (t + t⁻¹) / 2 + (u + u⁻¹) / 2 = (1 + u * t) * (u + t) / (2 * u * t) by
        field_simp [hu_ne, ht_ne]; ring, show 1 - -(u * t) = 1 + u * t by ring,
      show 1 - -(u * t⁻¹) = (u + t) / t by field_simp [ht_ne]; ring]
    field_simp [h1p, hut, hu_ne, ht_ne, Complex.I_ne_zero]; ring
  rw [hL_eq, Complex.polylogCont_neg_one (.inr ⟨by
      rw [show 2 * Complex.I * m * (2 * (n : ℂ) + 1) = 2 * Complex.I * (m * (2 * (n : ℂ) + 1)) by
        ring]; exact norm_neg_exp_two_I_mul_le_one (by simp [m]),
      neg_exp_two_I_mul_odd_ne_one n hcos_m⟩),
    Complex.polylogCont_neg_one (.inr ⟨by
      rw [show 2 * Complex.I * (-m) * (2 * (n : ℂ) + 1) =
        2 * Complex.I * ((-m) * (2 * (n : ℂ) + 1)) by ring]
      exact norm_neg_exp_two_I_mul_le_one (by simp [m]),
      neg_exp_two_I_mul_odd_ne_one n hcos_neg⟩)] at hdiff
  set W := Complex.exp (Complex.I * m * (2 * (n : ℂ) + 1))
  set E := Complex.exp (Complex.I * m * ((n : ℂ) + 1))
  have hW_ne : W ≠ 0 := Complex.exp_ne_zero _; have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hcos_eq : Complex.cos (m * (1 + 2 * (n : ℂ))) = (W + W⁻¹) / 2 := by
    rw [cos_eq_exp_add]; dsimp [W]
    rw [show Complex.I * (m * (1 + 2 * (n : ℂ))) = Complex.I * m * (2 * (n : ℂ) + 1) by ring]
  have hcos_W : (W + W⁻¹) / 2 ≠ 0 := by
    rw [← hcos_eq, show m * (1 + 2 * (n : ℂ)) = (2 * (n : ℂ) + 1) * m by ring]; exact hcos_m
  have hRHS_eq : -(-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - (-1 : ℂ)) *
      Complex.exp (-2 * Complex.I * m * ((n : ℂ) + 1)) *
      (-Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1)) /
        (1 - -Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1))) ^ 2) -
      -(-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - (-1 : ℂ)) *
        Complex.exp (-2 * Complex.I * (-m) * ((n : ℂ) + 1)) *
        (-Complex.exp (2 * Complex.I * (-m) * (2 * (n : ℂ) + 1)) /
          (1 - -Complex.exp (2 * Complex.I * (-m) * (2 * (n : ℂ) + 1))) ^ 2) =
      (-Complex.I * Complex.sin (2 * m)) * ex23RHS n m := by
    dsimp [ex23RHS]
    rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      show Complex.exp (-2 * Complex.I * m * ((n : ℂ) + 1)) = E⁻¹ ^ 2 by
        dsimp [E]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (-2 * Complex.I * (-m) * ((n : ℂ) + 1)) = E ^ 2 by
        dsimp [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * Complex.I * m * (2 * (n : ℂ) + 1)) = W ^ 2 by
        dsimp [W]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * Complex.I * (-m) * (2 * (n : ℂ) + 1)) = W⁻¹ ^ 2 by
        dsimp [W]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show 1 - -(W ^ 2) = W * (W + W⁻¹) by field_simp [hW_ne]; ring,
      show 1 - -(W⁻¹ ^ 2) = W⁻¹ * (W + W⁻¹) by field_simp [hW_ne]; ring,
      show Complex.sin (2 * m * (1 + (n : ℂ))) = (E ^ 2 - (E ^ 2)⁻¹) / (2 * Complex.I) by
        rw [sin_eq_exp_sub, show Complex.exp (Complex.I * (2 * m * (1 + (n : ℂ)))) = E ^ 2 by
          dsimp [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring], hcos_eq]
    field_simp [hsin_m, hcos_W, hW_ne, hE_ne, Complex.I_ne_zero]; ring
  rw [hRHS_eq] at hdiff
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsin_m) hdiff

/-- Sharp repair of Example 23 across the full nonvanishing complex domain. -/
theorem sum_trig_quotient_sq (n : ℕ) {m : ℂ}
    (hm_sin : Complex.sin (2 * m) ≠ 0)
    (hm_cos : Complex.cos ((1 + 2 * (n : ℂ)) * m) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      Complex.exp (Complex.I * (j : ℂ) * (1 + 1 / (1 + 2 * (n : ℂ))) * Real.pi) /
        (Complex.cos (2 * m) +
          Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) ^ 2 *
        ((1 + (n : ℂ)) *
          (Complex.cos (2 * m) +
            Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) -
          Complex.I * Complex.sin (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) =
      (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) ^ 2 * Complex.sin (2 * m * (1 + (n : ℂ))) /
        (2 * (Complex.sin (2 * m) * Complex.cos (m * (1 + 2 * (n : ℂ))) ^ 2)) := by
  change ∑ j ∈ Finset.range (2 * n + 1), ex23Term n j m = ex23RHS n m
  let U : Set ℂ := {w : ℂ | Complex.sin (2 * w) ≠ 0 ∧ Complex.cos ((1 + 2 * (n : ℂ)) * w) ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (Complex.continuous_sin.comp (continuous_const.mul continuous_id))).inter
      (isOpen_ne.preimage (Complex.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hU_pre : IsPreconnected U := by
    have hUc : (Uᶜ).Countable := ((Set.countable_range (fun k : ℤ ↦ (k : ℂ) * Real.pi / 2)).union
        (Set.countable_range (fun k : ℤ ↦ (2 * (k : ℂ) + 1) * Real.pi / 2 /
          (1 + 2 * (n : ℂ))))).mono fun w hw ↦ by
      simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not, U] at hw
      rcases hw with hsin | hcos
      · exact Or.inl (let ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
          ⟨k, by linear_combination -hk / 2⟩)
      · have hN : 1 + 2 * (n : ℂ) ≠ 0 := by exact_mod_cast (show 1 + 2 * n ≠ 0 by omega)
        exact Or.inr (let ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
          ⟨k, (div_eq_iff hN).mpr (by linear_combination -hk)⟩)
    simpa only [compl_compl] using
      (hUc.isConnected_compl_of_one_lt_rank
        (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  let lhs : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (2 * n + 1), ex23Term n j w
  have hlhs_an : AnalyticOnNhd ℂ lhs U :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ DifferentiableAt.differentiableWithinAt
      (DifferentiableAt.fun_sum fun j _ ↦ by
        change DifferentiableAt ℂ (fun z ↦ ex23Term n j z) w; dsimp only [ex23Term]
        have hD : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.cos (2 * z) +
            Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) w :=
          ((Complex.differentiable_cos.comp (differentiable_id.const_mul 2)).add
            (differentiable_const _)).differentiableAt (x := w)
        exact ((differentiableAt_const _).div (hD.pow 2)
          (pow_ne_zero 2 (cos_two_add_cos_ne_zero n j hw.2))).mul
          (((differentiableAt_const _).mul hD).sub (differentiableAt_const _)))) hU_open
  have hrhs_an : AnalyticOnNhd ℂ (ex23RHS n) U :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ DifferentiableAt.differentiableWithinAt (by
      change DifferentiableAt ℂ (fun z ↦ ex23RHS n z) w; dsimp only [ex23RHS]
      exact (((differentiableAt_const _).mul ((Complex.differentiable_sin.comp
        ((differentiable_id.const_mul 2).mul (differentiable_const _))).differentiableAt)).div
        (((differentiableAt_const 2).mul ((Complex.differentiable_sin.comp
          (differentiable_id.const_mul 2)).differentiableAt.mul ((Complex.differentiable_cos.comp
            (differentiable_id.mul (differentiable_const _))).pow 2).differentiableAt)))
        (mul_ne_zero two_ne_zero (mul_ne_zero hw.1 (pow_ne_zero 2
          (by rw [mul_comm]; exact hw.2))))))) hU_open
  let x₀ : ℝ := Real.pi / (8 * (n : ℝ) + 4)
  have hx0_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have h2x0 : 2 * x₀ = Real.pi / (4 * (n : ℝ) + 2) := by
    dsimp [x₀]; field_simp [show (4 * (n : ℝ) + 2) ≠ 0 by positivity]; ring
  let z₀ : ℂ := (x₀ : ℂ)
  have hz₀U : z₀ ∈ U := by
    have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hsin : 0 < Real.sin (2 * x₀) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (h2x0 ▸ div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hcos : 0 < Real.cos ((1 + 2 * (n : ℝ)) * x₀) := by
      rw [show (1 + 2 * (n : ℝ)) * x₀ = Real.pi / 4 by dsimp [x₀]; field_simp [hN_pos.ne']; ring]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine ⟨?_, ?_⟩
    · rw [show 2 * z₀ = ((2 * x₀ : ℝ) : ℂ) by dsimp [z₀]; push_cast; rfl, ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hsin.ne'
    · rw [show (1 + 2 * (n : ℂ)) * z₀ = (((1 + 2 * (n : ℝ)) * x₀ : ℝ) : ℂ) by
          dsimp [z₀]; push_cast; rfl, ← Complex.ofReal_cos]
      exact Complex.ofReal_ne_zero.mpr hcos.ne'
  let seq : ℕ → ℂ := fun k ↦ ((x₀ + x₀ / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] z₀) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun k h ↦ ?_⟩
    · have ht0 : Tendsto (fun k : ℕ ↦ x₀ + x₀ / ((k : ℝ) + 2)) atTop (𝓝 x₀) := by
        simpa using (tendsto_const_nhds (x := x₀)).add ((tendsto_const_nhds (x := x₀)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    · have hr := congrArg Complex.re h; simp only [seq, z₀, Complex.ofReal_re] at hr
      linarith [div_pos hx0_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hseq_eq : ∀ k : ℕ, lhs (seq k) = ex23RHS n (seq k) := fun k ↦
    sum_trig_quotient_sq_of_real n (by positivity) (by
      have hle : x₀ / ((k : ℝ) + 2) ≤ x₀ / 2 :=
        div_le_div_of_nonneg_left hx0_pos.le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith [h2x0])
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an hU_pre hz₀U
    (hseq_tend.frequently (Frequently.of_forall hseq_eq)) ⟨hm_sin, hm_cos⟩

/-- Counterexample showing the literal denominator `cos (m * (1 + 2) * n)^2` in Example 23
differs from the evaluated sum (`n = 2`, `m = 1 / 4`). -/
theorem ex23_literal_counterexample :
    ∃ (n : ℕ) (m : ℂ), 0 < n ∧ Complex.sin (2 * m) ≠ 0 ∧
      Complex.cos (m * (1 + 2 * (n : ℂ))) ≠ 0 ∧ Complex.cos (m * (1 + 2) * (n : ℂ)) ≠ 0 ∧
      (∀ j ∈ Finset.range (2 * n + 1),
        Complex.cos (2 * m) + Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))) ≠ 0) ∧
      (∑ j ∈ Finset.range (2 * n + 1),
        Complex.exp (Complex.I * (j : ℂ) * (1 + 1 / (1 + 2 * (n : ℂ))) * Real.pi) /
          (Complex.cos (2 * m) +
            Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) ^ 2 *
          ((1 + (n : ℂ)) *
            (Complex.cos (2 * m) +
              Complex.cos (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ)))) -
            Complex.I * Complex.sin (2 * (j : ℂ) * Real.pi / (1 + 2 * (n : ℂ))))) ≠
        (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) ^ 2 * Complex.sin (2 * m * (1 + (n : ℂ))) /
          (2 * (Complex.sin (2 * m) * Complex.cos (m * (1 + 2) * (n : ℂ)) ^ 2)) := by
  have hs12 : Real.sin (1 / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  have hs32 : Real.sin (3 / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  have hc54 : 0 < Real.cos (5 / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hc32 : 0 < Real.cos (3 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_m : Complex.sin (2 * ((1 / 4 : ℝ) : ℂ)) ≠ 0 := by
    rw [show 2 * ((1 / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hs12
  have hcos_m : Complex.cos ((1 + 2 * ((2 : ℕ) : ℂ)) * ((1 / 4 : ℝ) : ℂ)) ≠ 0 := by
    rw [show (1 + 2 * ((2 : ℕ) : ℂ)) * ((1 / 4 : ℝ) : ℂ) = ((5 / 4 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hc54.ne'
  refine ⟨2, (1 / 4 : ℝ), by omega, hsin_m, by rwa [mul_comm], ?_,
    fun j _ ↦ cos_two_add_cos_ne_zero 2 j hcos_m, ?_⟩
  · rw [show ((1 / 4 : ℝ) : ℂ) * (1 + 2) * ((2 : ℕ) : ℂ) = ((3 / 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hc32.ne'
  · have hcos_lt : Real.cos (3 / 2) < Real.cos (5 / 4) := Real.strictAntiOn_cos
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num)
    have hsq_ne : (Real.cos (5 / 4)) ^ 2 ≠ (Real.cos (3 / 2)) ^ 2 := by nlinarith
    rw [sum_trig_quotient_sq 2 hsin_m hcos_m,
      show 2 * ((1 / 4 : ℝ) : ℂ) * (1 + ((2 : ℕ) : ℂ)) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      show 2 * ((1 / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((1 / 4 : ℝ) : ℂ) * (1 + 2 * ((2 : ℕ) : ℂ)) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring,
      show ((1 / 4 : ℝ) : ℂ) * (1 + 2) * ((2 : ℕ) : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cos]
    intro heq
    have hden1 : 2 * ((Real.sin (1 / 2) : ℂ) * (Real.cos (5 / 4) : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (by exact_mod_cast hs12)
        (pow_ne_zero 2 (by exact_mod_cast hc54.ne')))
    have hden2 : 2 * ((Real.sin (1 / 2) : ℂ) * (Real.cos (3 / 2) : ℂ) ^ 2) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (by exact_mod_cast hs12)
        (pow_ne_zero 2 (by exact_mod_cast hc32.ne')))
    have hnum : (-1 : ℂ) ^ 2 * (1 + 2 * ((2 : ℕ) : ℂ)) ^ 2 * (Real.sin (3 / 2) : ℂ) *
        (2 * (Real.sin (1 / 2) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
        (by exact_mod_cast hs32)) (mul_ne_zero two_ne_zero (by exact_mod_cast hs12))
    have hcos_r := congrArg Complex.re
      (mul_left_cancel₀ hnum (by linear_combination (div_eq_div_iff hden1 hden2).mp heq :
        _ * (Real.cos (3 / 2) : ℂ) ^ 2 = _ * (Real.cos (5 / 4) : ℂ) ^ 2))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hcos_r
    exact hsq_ne hcos_r.symm

/-! ### Example 28: Alternating Polylogarithm Sum via Hurwitz Zeta -/

/-- Finite alternating polylogarithm sum evaluated in terms of Hurwitz zeta values. -/
theorem sum_alternating_polylogCont (n : ℕ) {k : ℂ} (hk : k ≠ -1) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        Complex.polylogCont (-k)
          (-Complex.exp (2 * Complex.I * (j : ℂ) * Real.pi / (2 * (n : ℂ) + 1))) =
      Complex.I * (Complex.I / 2) ^ (-k) * (-1 : ℂ) ^ n *
        (Complex.I * (2 * (n : ℂ) + 1)) ^ (k + 1) *
        (HurwitzZeta.hurwitzZeta ((((n : ℝ) + 1) / (4 * (n : ℝ) + 2) : ℝ) : UnitAddCircle) (-k) -
         HurwitzZeta.hurwitzZeta
           (((3 * (n : ℝ) + 2) / (4 * (n : ℝ) + 2) : ℝ) : UnitAddCircle) (-k)) := by
  let S : Set ℂ := {(-1 : ℂ)}ᶜ
  have hS_pre : IsPreconnected S := (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (-1 : ℂ)).isPreconnected
  let lhs : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (2 * n + 1),
    (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
      Complex.polylogCont (-w)
        (-Complex.exp (2 * Complex.I * (j : ℂ) * Real.pi / (2 * (n : ℂ) + 1)))
  let a₀ : UnitAddCircle := ((((n : ℝ) + 1) / (4 * (n : ℝ) + 2) : ℝ) : UnitAddCircle)
  let a₁ : UnitAddCircle := (((3 * (n : ℝ) + 2) / (4 * (n : ℝ) + 2) : ℝ) : UnitAddCircle)
  let rhs : ℂ → ℂ := fun w ↦ Complex.I * (Complex.I / 2) ^ (-w) * (-1 : ℂ) ^ n *
    (Complex.I * (2 * (n : ℂ) + 1)) ^ (w + 1) *
    (HurwitzZeta.hurwitzZeta a₀ (-w) - HurwitzZeta.hurwitzZeta a₁ (-w))
  have hlhs_an : AnalyticOnNhd ℂ lhs S :=
    (Differentiable.differentiableOn (Differentiable.fun_sum fun j _ ↦ by
      have harg : -Complex.exp (2 * Complex.I * (j : ℂ) * Real.pi / (2 * (n : ℂ) + 1)) =
          -Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0)) := by
        congr 2; ring
      exact (differentiable_const _).mul ((Complex.differentiable_polylogCont (.inr
        ⟨harg ▸ norm_neg_exp_two_I_mul_le_one (by simp [im_pi_div]),
          harg ▸ neg_exp_two_I_shift_ne_one n j (by simp)⟩)).comp
        differentiable_id.neg))).analyticOnNhd isOpen_compl_singleton
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hN_ne : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hrhs_an : AnalyticOnNhd ℂ rhs S :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦ DifferentiableAt.differentiableWithinAt (by
      have hnw : -w ≠ 1 := fun h ↦ mem_compl_singleton_iff.mp hw (by linear_combination -h)
      exact (((((differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow
        (.inl (div_ne_zero Complex.I_ne_zero two_ne_zero)))).mul (differentiableAt_const _)).mul
        ((differentiableAt_id.add_const 1).const_cpow
          (.inl (mul_ne_zero Complex.I_ne_zero hN_ne))))).mul
        (((HurwitzZeta.differentiableAt_hurwitzZeta a₀ hnw).comp w differentiableAt_id.neg).sub
          ((HurwitzZeta.differentiableAt_hurwitzZeta a₁ hnw).comp w differentiableAt_id.neg))))
      isOpen_compl_singleton
  have hfreq : lhs =ᶠ[𝓝 (-2 : ℂ)] rhs := by
    have hop : IsOpen {w : ℂ | (1 : ℝ) < (-w).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_neg)
    filter_upwards [hop.mem_nhds (by norm_num : (1 : ℝ) < (-(-2 : ℂ)).re)] with w (hw : 1 < (-w).re)
    have hnw1 : -w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw; exact lt_irrefl 1 hw
    have hms := hurwitzLerchCont_multisection n (-w) 1 0 (by simp) (by simp)
      (fun r ↦ by simpa using nat_add_nat_add_one_ne_zero r 0)
    have hL : lhs w = -(∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0)) *
          Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0)))
            (-w) 1) := by
      dsimp [lhs]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.polylogCont_def,
        show Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0)) =
          Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
            Complex.exp (2 * Complex.I * (j : ℂ) * Real.pi / (2 * (n : ℂ) + 1)) by
          rw [← Complex.exp_add]; congr 1; ring]
      rw [show 2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0) =
          2 * Complex.I * (j : ℂ) * Real.pi / (2 * (n : ℂ) + 1) by ring]; ring
    rw [hL, hms, show Complex.exp (Complex.I * 0 * (2 * (n : ℂ) + 1)) = 1 by simp,
      show -Complex.exp (2 * Complex.I * 0 * (2 * (n : ℂ) + 1)) = -1 by simp, mul_one]
    let a : ℝ := ((n : ℝ) + 1) / (2 * (n : ℝ) + 1)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have ha_le : a ≤ 1 := (div_le_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hreg := hurwitzLerchCont_neg_one_eq_hurwitzZetaReg (Complex.ofReal_re a ▸ ha_pos)
      (s := -w) (by linarith)
    rw [Complex.hurwitzZetaReg_eq_sub_inv hnw1, Complex.hurwitzZetaReg_eq_sub_inv hnw1,
      sub_sub_sub_cancel_right, show ((a : ℂ) / 2) = ((a / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (((a : ℂ) + 1) / 2) = (((a + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.hurwitzZetaCont_eq_hurwitzZeta ⟨by linarith, by linarith⟩ (by linarith) hnw1,
      Complex.hurwitzZetaCont_eq_hurwitzZeta ⟨by linarith, by linarith⟩ (by linarith) hnw1,
      show ((a / 2 : ℝ) : UnitAddCircle) = a₀ by
        dsimp [a, a₀]; congr 1; field_simp [hN_pos.ne']; ring,
      show (((a + 1) / 2 : ℝ) : UnitAddCircle) = a₁ by
        dsimp [a, a₁]; congr 1; field_simp [hN_pos.ne']; ring,
      show -(-w) = w by ring] at hreg
    rw [show ((1 : ℂ) + (n : ℂ)) / (2 * (n : ℂ) + 1) = (a : ℂ) by
        dsimp [a]; push_cast; exact (div_eq_div_iff hN_ne hN_ne).mpr (by ring), hreg]
    have hN_cast : ((2 * (n : ℝ) + 1 : ℝ) : ℂ) = 2 * (n : ℂ) + 1 := by push_cast; ring
    have hI2 : (Complex.I / 2) ^ (-w) = (2 : ℂ) ^ w * Complex.I ^ (-w) := by
      rw [show Complex.I / 2 = (((1 / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2) Complex.I_ne_zero (-w),
        show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by norm_num, Complex.inv_cpow 2 (-w) (by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm),
        Complex.cpow_neg, inv_inv]
    have hIN : (Complex.I * (2 * (n : ℂ) + 1)) ^ (w + 1) =
        (2 * (n : ℂ) + 1) ^ (w + 1) * Complex.I ^ (w + 1) := by
      rw [mul_comm Complex.I _, ← hN_cast, ofReal_pos_mul_cpow hN_pos Complex.I_ne_zero _, hN_cast]
    have hI_prod : Complex.I * Complex.I ^ (-w) * Complex.I ^ (w + 1) = -1 := by
      rw [mul_assoc, ← Complex.cpow_add _ _ Complex.I_ne_zero, show -w + (w + 1) = 1 by ring,
        Complex.cpow_one, ← sq, Complex.I_sq]
    dsimp [rhs]; rw [hI2, hIN, show (1 : ℂ) - -w = w + 1 by ring]
    linear_combination -((2 : ℂ) ^ w * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (w + 1) *
      (HurwitzZeta.hurwitzZeta a₀ (-w) - HurwitzZeta.hurwitzZeta a₁ (-w))) * hI_prod
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hS_pre
    (mem_compl_singleton_iff.mpr (by norm_num : (-2 : ℂ) ≠ -1)) hfreq
    (mem_compl_singleton_iff.mpr hk)

end Papers.arxiv_2306_12565
