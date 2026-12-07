module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092,
   https://arxiv.org/abs/2302.12092v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Trigonometric and Box-Integral Identities for Damped Wave Bifurcation

Exact $[0, 2\pi]$ Fourier vanishing identities, Wallis/binomial integrals, $(0, 2\pi)^2$ product
integrals, Fourier-mode decompositions, and $L^\infty$/$L^2$ projection bounds for the
Lyapunov–Schmidt reduction of the damped nonlinear wave equation.

## Main declarations

* High-frequency vanishing: `Papers.arxiv_2302_12092.kpVal`,
  `Papers.arxiv_2302_12092.one_le_kpVal`,
  `Papers.arxiv_2302_12092.integral_two_pi_exp_int_mul_I`,
  `Papers.arxiv_2302_12092.ofReal_sin_pow_eq_sum`,
  `Papers.arxiv_2302_12092.integral_sin_pow_nat_mul_exp_eq_zero`,
  `Papers.arxiv_2302_12092.integral_sin_pow_odd_mul_exp_eq_zero`,
  `Papers.arxiv_2302_12092.integral_sin_pow_mul_sin_eq_zero`,
  `Papers.arxiv_2302_12092.integral_sin_pow_odd_mul_sin_eq_zero`,
  `Papers.arxiv_2302_12092.integral_sin_pow_mul_cos_eq_zero`,
  `Papers.arxiv_2302_12092.integral_sin_pow_odd_mul_cos_eq_zero`,
  `Papers.arxiv_2302_12092.integral_two_pi_sin_pow_odd`.
* $\theta(p)$ and $L^2$ norms: `Papers.arxiv_2302_12092.integral_two_pi_sin_pow_odd_mul_cos`,
  `Papers.arxiv_2302_12092.integral_two_pi_sin_pow_even`,
  `Papers.arxiv_2302_12092.integral_two_pi_sin_pow_even_eq_choose`,
  `Papers.arxiv_2302_12092.integral_two_pi_sin_sq`,
  `Papers.arxiv_2302_12092.integral_two_pi_cos_sq`,
  `Papers.arxiv_2302_12092.integral_two_pi_cos_mul_sin`, `Papers.arxiv_2302_12092.thetaUnnorm`,
  `Papers.arxiv_2302_12092.thetaNorm`.
* Box integrals, modes, and bounds: `Papers.arxiv_2302_12092.twoPiBox`,
  `Papers.arxiv_2302_12092.setIntegral_pi_Ioo_finTwo_eq_prod`,
  `Papers.arxiv_2302_12092.setIntegral_pi_Ioo_finTwo_eq_iterated`,
  `Papers.arxiv_2302_12092.setIntegral_pi_Ioo_finTwo_mul`,
  `Papers.arxiv_2302_12092.integral_twoPiBox_mul`,
  `Papers.arxiv_2302_12092.integral_box_sin_pow_mul_sin_sin`,
  `Papers.arxiv_2302_12092.integral_box_sin_pow_mul_cos_sin`,
  `Papers.arxiv_2302_12092.integral_box_sin_sin_sq`,
  `Papers.arxiv_2302_12092.integral_box_cos_sin_sq`,
  `Papers.arxiv_2302_12092.integral_box_cos_sin_mul_sin_sin`,
  `Papers.arxiv_2302_12092.integral_twoPiBox_sin_pow_mul_exp_eq_zero`,
  `Papers.arxiv_2302_12092.integral_twoPiBox_mul_cos_sin_eq_fourier`,
  `Papers.arxiv_2302_12092.integral_twoPiBox_mul_sin_sin_eq_fourier`,
  `Papers.arxiv_2302_12092.abs_integral_twoPiBox_mul_le`,
  `Papers.arxiv_2302_12092.abs_integral_twoPiBox_mul_le_L2`.

## Source correspondence
* `revision_2023.tex`:  (`kpVal`,
  `integral_sin_pow_mul_sin_eq_zero`),  (`integral_sin_pow_odd_mul_exp_eq_zero`,
  `integral_twoPiBox_sin_pow_mul_exp_eq_zero`), `\eqref{bifeqLHS}`–`\eqref{be2}` (`thetaUnnorm`,
  `thetaNorm`, `integral_box_sin_pow_mul_sin_sin`, `integral_box_sin_pow_mul_cos_sin`).

## Formalization notes
* `\eqref{bifeqRHS}`–`\eqref{be2}` uses $\theta(p) = (\binom{2p+1}{p}\pi / 2^{2p})^2$ on
  $(0, 2\pi)^2$ without dividing by $\int_{(0,2\pi)^2} (\sin t \sin x)^2 = \pi^2$. Here
  `Papers.arxiv_2302_12092.thetaUnnorm` is unnormalized and
  `Papers.arxiv_2302_12092.thetaNorm` is
  $\theta_{\mathrm{unnorm}}(p)/\pi^2 = (\binom{2p+1}{p}/2^{2p})^2$.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2302_12092
open MeasureTheory Set
open scoped Real

/-! ### 1. Exponential Orthogonality and Large-$k$ Vanishing -/
section LargeKVanishing

/-- Spatial frequency cutoff $K_p = 2p + 1$ for vanishing of high-mode trigonometric integrals. -/
def kpVal (p : ℕ) : ℕ := 2 * p + 1

/-- Definitional expansion of `Papers.arxiv_2302_12092.kpVal`. -/
theorem kpVal_def (p : ℕ) : kpVal p = 2 * p + 1 := rfl

/-- The frequency cutoff `Papers.arxiv_2302_12092.kpVal p` satisfies $1 \le K_p$. -/
theorem one_le_kpVal (p : ℕ) : 1 ≤ kpVal p := by rw [kpVal_def]; omega

private lemma exp_pos_neg_I_mul (x : ℝ) :
    Complex.exp (Complex.I * x) = (Real.cos x : ℂ) + Complex.I * Real.sin x ∧
      Complex.exp (-Complex.I * x) = (Real.cos x : ℂ) - Complex.I * Real.sin x :=
  ⟨by simpa [mul_comm, Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (x : ℂ),
   by simpa [mul_comm, neg_mul, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
     Complex.ofReal_sin, sub_eq_add_neg] using Complex.exp_mul_I (-x : ℂ)⟩

private lemma ofReal_sin_eq_exp (x : ℝ) : (Real.sin x : ℂ) =
    (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x)) := by
  obtain ⟨hp, hm⟩ := exp_pos_neg_I_mul x; rw [hp, hm]; have := Complex.I_ne_zero; field_simp; ring

private lemma ofReal_cos_eq_exp (x : ℝ) : (Real.cos x : ℂ) =
    (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x)) := by
  obtain ⟨hp, hm⟩ := exp_pos_neg_I_mul x; rw [hp, hm]; ring

/-- On $[0, 2\pi]$, $\int_0^{2\pi} e^{imx}\,dx$ equals $2\pi$ when $m = 0$ and $0$ otherwise. -/
theorem integral_two_pi_exp_int_mul_I (m : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (m : ℝ) * x) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℝ) * x)) = fun x : ℝ ↦
        Complex.exp ((Complex.I * (m : ℂ)) * x) by ext x; push_cast; ring,
      _root_.integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)),
      show Complex.exp ((Complex.I * (m : ℂ)) * (2 * π : ℝ)) = 1 by
        rw [show (Complex.I * (m : ℂ)) * (2 * π : ℝ) = (m : ℂ) * (2 * π * Complex.I) by
          push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I m]; simp [hm]

/-- Complex exponential expansion of $(\sin x)^n$ into modes $2j - n$ for $0 \le j \le n$. -/
theorem ofReal_sin_pow_eq_sum (n : ℕ) (x : ℝ) :
    ((Real.sin x ^ n : ℝ) : ℂ) = (2 * Complex.I)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℂ) * (-1 : ℂ) ^ (n - j) *
        Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * x)) := by
  rw [Complex.ofReal_pow, ofReal_sin_eq_exp, mul_pow, sub_eq_add_neg, add_pow]
  refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← show Complex.exp ((j : ℂ) *
      (Complex.I * x)) * Complex.exp (((n - j : ℕ) : ℂ) * (-Complex.I * x)) = Complex.exp
      (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * x)) by
    rw [← Complex.exp_add]; congr 1; push_cast [Nat.cast_sub hjle]; ring]; ring

/-- General vanishing of $\int_0^{2\pi} (\sin x)^n e^{ikx}\,dx$ whenever $|k| > n$. -/
theorem integral_sin_pow_nat_mul_exp_eq_zero (n : ℕ) {k : ℤ} (hk : (n : ℤ) < |k|) :
    ∫ x in (0 : ℝ)..(2 * π), ((Real.sin x ^ n : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((k : ℝ) * x)) = 0 := by
  simp_rw [show ∀ x : ℝ, ((Real.sin x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * ((k : ℝ) * x)) =
      (2 * Complex.I)⁻¹ ^ n * ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℂ) *
        (-1 : ℂ) ^ (n - j)) * Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) + k : ℤ) : ℝ) *
        x)) from fun x ↦ by
    rw [ofReal_sin_pow_eq_sum n x, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * π), Finset.sum_eq_zero fun j hj ↦ ?_,
    mul_zero]
  have hjle : (j : ℤ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hne : 2 * (j : ℤ) - (n : ℤ) + k ≠ 0 := by rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hint := integral_two_pi_exp_int_mul_I (2 * (j : ℤ) - (n : ℤ) + k)
  simp only [hne, ↓reduceIte, mul_assoc] at hint
  rw [intervalIntegral.integral_const_mul, hint, mul_zero]

/-- For $|k| > K_p$, $\int_0^{2\pi} \sin^{2p+1}(x) e^{-ikx}\,dx = 0$. -/
theorem integral_sin_pow_odd_mul_exp_eq_zero (p : ℕ) {k : ℤ} (hk : (kpVal p : ℤ) < |k|) :
    ∫ x in (0 : ℝ)..(2 * π), ((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((k : ℝ) * x)) = 0 := by
  rw [show (fun x : ℝ ↦ ((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((k : ℝ) * x))) = fun x ↦ ((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((-k : ℤ) : ℝ) * x)) by ext x; congr 2; push_cast; ring]
  exact integral_sin_pow_nat_mul_exp_eq_zero (2 * p + 1)
    (by rw [abs_neg]; simpa [kpVal_def] using hk)

private lemma integral_sin_pow_odd_comb_zero (p : ℕ) {k : ℤ} (hk : (kpVal p : ℤ) < |k|) (c s : ℂ) :
    ∫ x in (0 : ℝ)..(2 * π), c * (((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((k : ℝ) * x)) + s * (((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((k : ℝ) * x)))) = 0 := by
  have hpos := integral_sin_pow_nat_mul_exp_eq_zero (2 * p + 1) (by simpa [kpVal_def] using hk)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)) (Continuous.intervalIntegrable
    (by fun_prop) 0 (2 * π)), intervalIntegral.integral_const_mul, hpos,
    integral_sin_pow_odd_mul_exp_eq_zero p hk, mul_zero, add_zero, mul_zero]

/-- For $|k| > K_p$, $\int_0^{2\pi} \sin^{2p+1}(x)\sin(kx)\,dx = 0$. -/
theorem integral_sin_pow_mul_sin_eq_zero (p : ℕ) {k : ℤ} (hk : (kpVal p : ℤ) < |k|) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 1) * Real.sin ((k : ℝ) * x) = 0 := by
  rw [← Complex.ofReal_inj, ← intervalIntegral.integral_ofReal, Complex.ofReal_zero,
    show (fun x : ℝ ↦ ((Real.sin x ^ (2 * p + 1) * Real.sin ((k : ℝ) * x) : ℝ) : ℂ)) = fun x ↦
      (2 * Complex.I)⁻¹ * (((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (Complex.I *
      ((k : ℝ) * x)) + (-1 : ℂ) * (((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp
      (-Complex.I * ((k : ℝ) * x)))) by
      ext x; rw [Complex.ofReal_mul, ofReal_sin_eq_exp]; push_cast; ring]
  exact integral_sin_pow_odd_comb_zero p hk (2 * Complex.I)⁻¹ (-1)

/-- Natural-number form: for $k > K_p$, $\int_0^{2\pi} \sin^{2p+1}(x)\sin(kx)\,dx = 0$. -/
theorem integral_sin_pow_odd_mul_sin_eq_zero (p : ℕ) {k : ℕ} (hk : kpVal p < k) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 1) * Real.sin ((k : ℝ) * x) = 0 :=
  integral_sin_pow_mul_sin_eq_zero p
    (by rw [abs_of_nonneg (Int.natCast_nonneg k)]; exact Int.ofNat_lt.mpr hk)

/-- For $|k| > K_p$, $\int_0^{2\pi} \sin^{2p+1}(x)\cos(kx)\,dx = 0$. -/
theorem integral_sin_pow_mul_cos_eq_zero (p : ℕ) {k : ℤ} (hk : (kpVal p : ℤ) < |k|) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 1) * Real.cos ((k : ℝ) * x) = 0 := by
  rw [← Complex.ofReal_inj, ← intervalIntegral.integral_ofReal, Complex.ofReal_zero,
    show (fun x : ℝ ↦ ((Real.sin x ^ (2 * p + 1) * Real.cos ((k : ℝ) * x) : ℝ) : ℂ)) = fun x ↦
      (2 : ℂ)⁻¹ * (((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (Complex.I *
      ((k : ℝ) * x)) + (1 : ℂ) * (((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp
      (-Complex.I * ((k : ℝ) * x)))) by
      ext x; rw [Complex.ofReal_mul, ofReal_cos_eq_exp]; push_cast; ring]
  exact integral_sin_pow_odd_comb_zero p hk (2 : ℂ)⁻¹ 1

/-- Natural-number form: for $k > K_p$, $\int_0^{2\pi} \sin^{2p+1}(x)\cos(kx)\,dx = 0$. -/
theorem integral_sin_pow_odd_mul_cos_eq_zero (p : ℕ) {k : ℕ} (hk : kpVal p < k) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 1) * Real.cos ((k : ℝ) * x) = 0 :=
  integral_sin_pow_mul_cos_eq_zero p
    (by rw [abs_of_nonneg (Int.natCast_nonneg k)]; exact Int.ofNat_lt.mpr hk)

private lemma integral_two_pi_split_pi {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in (0 : ℝ)..(2 * π), f x = (∫ x in (0 : ℝ)..π, f x) + ∫ x in (0 : ℝ)..π, f (x + π) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 π) (hf.intervalIntegrable π (2 * π))]
  have hadd := (intervalIntegral.integral_comp_add_right (a := 0) (b := π) f π).symm
  simp only [zero_add, ← two_mul] at hadd; rw [hadd]

/-- Every odd power of $\sin x$ has zero mean over $[0, 2\pi]$. -/
theorem integral_two_pi_sin_pow_odd (p : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 1) = 0 := by
  rw [integral_two_pi_split_pi (by fun_prop), show (fun x : ℝ ↦ Real.sin (x + π) ^ (2 * p + 1)) =
      fun x ↦ -Real.sin x ^ (2 * p + 1) by ext x; rw [Real.sin_add_pi, Odd.neg_pow ⟨p, rfl⟩],
    intervalIntegral.integral_neg, add_neg_cancel]

end LargeKVanishing

/-! ### 2. Exact $\theta(p)$, Normalized $\theta_{\mathrm{norm}}(p)$, and $[0, 2\pi]$ Integrals -/
section ThetaIntegrals

/-- $\int_0^{2\pi} \sin^{2p+1}(t)\cos(t)\,dt = 0$ by periodicity of $\sin^{2p+2}$. -/
theorem integral_two_pi_sin_pow_odd_mul_cos (p : ℕ) :
    ∫ t in (0 : ℝ)..(2 * π), Real.sin t ^ (2 * p + 1) * Real.cos t = 0 := by
  simpa using _root_.integral_sin_pow_mul_cos_pow_odd (a := 0) (b := 2 * π) (2 * p + 1) 0

/-- Symmetry of even powers: $\int_0^{2\pi} \sin^{2p+2}(x)\,dx = 2\int_0^\pi \sin^{2p+2}(x)\,dx$. -/
theorem integral_two_pi_sin_pow_even_eq_two_mul (p : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2) =
      2 * ∫ x in (0 : ℝ)..π, Real.sin x ^ (2 * p + 2) := by
  rw [integral_two_pi_split_pi (by fun_prop), show (fun x : ℝ ↦ Real.sin (x + π) ^ (2 * p + 2)) =
      fun x ↦ Real.sin x ^ (2 * p + 2) by ext x; rw [Real.sin_add_pi, Even.neg_pow ⟨p + 1,
      by ring⟩], ← two_mul]

/-- Wallis product formula for $\int_0^{2\pi} \sin^{2p+2}(x)\,dx$. -/
theorem integral_two_pi_sin_pow_even (p : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2) =
      2 * π * ∏ i ∈ Finset.range (p + 1), (2 * (i : ℝ) + 1) / (2 * i + 2) := by
  rw [integral_two_pi_sin_pow_even_eq_two_mul,
    show 2 * p + 2 = 2 * (p + 1) by ring, integral_sin_pow_even (p + 1)]; ring

private lemma choose_two_mul_succ_rel (p : ℕ) :
    ((p : ℝ) + 1) * ((p : ℝ) + 2) * (Nat.choose (2 * (p + 1) + 1) (p + 1) : ℝ) =
      (2 * (p : ℝ) + 3) * (2 * (p : ℝ) + 2) * (Nat.choose (2 * p + 1) p : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * p + 1) p
  have h2 := Nat.add_one_mul_choose_eq (2 * p + 2) (p + 1)
  simp only [Nat.add_assoc] at h1 h2; exact_mod_cast by
    rw [show 2 * (p + 1) + 1 = 2 * p + 3 by ring,
      Nat.choose_symm_of_eq_add (by omega : 2 * p + 3 = (p + 1) + (p + 2))]
    calc (p + 1) * (p + 2) * Nat.choose (2 * p + 3) (p + 2)
        = (p + 1) * (Nat.choose (2 * p + 3) (p + 2) * (p + 2)) := by ring
      _ = (2 * p + 3) * (Nat.choose (2 * p + 2) (p + 1) * (p + 1)) := by rw [← h2]; ring
      _ = (2 * p + 3) * (2 * p + 2) * Nat.choose (2 * p + 1) p := by rw [← h1]; ring

/-- Exact binomial formula: $\int_0^{2\pi} \sin^{2p+2}(x)\,dx = \binom{2p+1}{p}\pi / 2^{2p}$. -/
theorem integral_two_pi_sin_pow_even_eq_choose (p : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2) =
      (Nat.choose (2 * p + 1) p : ℝ) * π / (2 : ℝ) ^ (2 * p) := by
  rw [integral_two_pi_sin_pow_even]; induction p with
  | zero => simp; ring
  | succ p ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hpow : (2 : ℝ) ^ (2 * (p + 1)) = (2 : ℝ) ^ (2 * p) * 4 := by
      rw [show 2 * (p + 1) = 2 * p + 2 by ring, pow_add]; norm_num
    obtain ⟨h1, h2, h3, h4⟩ : (2 * ((p + 1 : ℕ) : ℝ) + 2) ≠ 0 ∧ (2 : ℝ) ^ (2 * (p + 1)) ≠ 0 ∧
        (2 : ℝ) ^ (2 * p) ≠ 0 ∧ ((p : ℝ) + 1) * ((p : ℝ) + 2) ≠ 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
    calc (Nat.choose (2 * p + 1) p : ℝ) * π / (2 : ℝ) ^ (2 * p) * ((2 * ((p + 1 : ℕ) : ℝ) + 1) /
          (2 * ((p + 1 : ℕ) : ℝ) + 2))
        = (2 * (p : ℝ) + 3) * (2 * (p : ℝ) + 2) * (Nat.choose (2 * p + 1) p : ℝ) * π /
            ((2 : ℝ) ^ (2 * p) * 4 * (((p : ℝ) + 1) * ((p : ℝ) + 2))) := by
          push_cast; field_simp [h1, h3, h4]; ring
      _ = ((p : ℝ) + 1) * ((p : ℝ) + 2) * (Nat.choose (2 * (p + 1) + 1) (p + 1) : ℝ) * π / ((2 :
          ℝ) ^ (2 * p) * 4 * (((p : ℝ) + 1) * ((p : ℝ) + 2))) := by rw [choose_two_mul_succ_rel]
      _ = (Nat.choose (2 * (p + 1) + 1) (p + 1) : ℝ) * π / (2 : ℝ) ^ (2 * (p + 1)) := by
          rw [hpow]; field_simp [h2, h4]

/-- Exact $L^2(0, 2\pi)$ squared norm of $\sin$: $\int_0^{2\pi} \sin^2(x)\,dx = \pi$. -/
theorem integral_two_pi_sin_sq :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ 2 = π := by simp [Real.sin_two_mul]

/-- Exact $L^2(0, 2\pi)$ squared norm of $\cos$: $\int_0^{2\pi} \cos^2(x)\,dx = \pi$. -/
theorem integral_two_pi_cos_sq :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos x ^ 2 = π := by simp [Real.sin_two_mul]

/-- Orthogonality of $\cos$ and $\sin$ on $[0, 2\pi]$: $\int_0^{2\pi} \cos(x)\sin(x)\,dx = 0$. -/
theorem integral_two_pi_cos_mul_sin : ∫ x in (0 : ℝ)..(2 * π), Real.cos x * Real.sin x = 0 := by
  rw [show (fun x : ℝ ↦ Real.cos x * Real.sin x) = fun x ↦ Real.sin x ^ (2 * 0 + 1) * Real.cos x
      by ext x; ring, integral_two_pi_sin_pow_odd_mul_cos 0]

/-- Unnormalized coefficient
$\theta_{\mathrm{unnorm}}(p) = (\int_0^{2\pi} \sin^{2p+2}(x)\,dx)^2$. -/
def thetaUnnorm (p : ℕ) : ℝ := (∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2)) ^ 2

/-- Definitional expansion of `Papers.arxiv_2302_12092.thetaUnnorm`. -/
theorem thetaUnnorm_def (p : ℕ) :
    thetaUnnorm p = (∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2)) ^ 2 := rfl

/-- Exact binomial value $\theta_{\mathrm{unnorm}}(p) = (\binom{2p+1}{p}\pi / 2^{2p})^2$. -/
theorem thetaUnnorm_eq_choose (p : ℕ) :
    thetaUnnorm p = ((Nat.choose (2 * p + 1) p : ℝ) * π / (2 : ℝ) ^ (2 * p)) ^ 2 := by
  rw [thetaUnnorm_def, integral_two_pi_sin_pow_even_eq_choose]

/-- Positivity of `Papers.arxiv_2302_12092.thetaUnnorm p`. -/
theorem thetaUnnorm_pos (p : ℕ) : 0 < thetaUnnorm p := by
  rw [thetaUnnorm_eq_choose]; have := Nat.choose_pos (by omega : p ≤ 2 * p + 1); positivity

/-- Normalized coefficient $\theta_{\mathrm{norm}}(p) = \theta_{\mathrm{unnorm}}(p)/\pi^2$. -/
def thetaNorm (p : ℕ) : ℝ := thetaUnnorm p / π ^ 2

/-- Definitional expansion of `Papers.arxiv_2302_12092.thetaNorm`. -/
theorem thetaNorm_def (p : ℕ) : thetaNorm p = thetaUnnorm p / π ^ 2 := rfl

/-- Exact binomial value $\theta_{\mathrm{norm}}(p) = (\binom{2p+1}{p} / 2^{2p})^2$. -/
theorem thetaNorm_eq_choose (p : ℕ) :
    thetaNorm p = ((Nat.choose (2 * p + 1) p : ℝ) / (2 : ℝ) ^ (2 * p)) ^ 2 := by
  rw [thetaNorm_def, thetaUnnorm_eq_choose]; have := Real.pi_ne_zero; field_simp

/-- Positivity of `Papers.arxiv_2302_12092.thetaNorm p`. -/
theorem thetaNorm_pos (p : ℕ) : 0 < thetaNorm p :=
  div_pos (thetaUnnorm_pos p) (sq_pos_of_pos Real.pi_pos)

end ThetaIntegrals

/-! ### 3. Two-Dimensional $(0, 2\pi)^2$ Box Integrals and $L^2$ Inner Products -/
section BoxIntegrals

/-- The open periodic domain $(0, 2\pi)^2 \subset (\mathrm{Fin}\ 2 \to \mathbb{R})$. -/
def twoPiBox : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo 0 (2 * π)

/-- Definitional expansion of `Papers.arxiv_2302_12092.twoPiBox`. -/
theorem twoPiBox_def : twoPiBox = Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo 0 (2 * π) := rfl

/-- Membership characterization for `Papers.arxiv_2302_12092.twoPiBox`. -/
@[simp] theorem mem_twoPiBox {z : Fin 2 → ℝ} :
    z ∈ twoPiBox ↔ ∀ i : Fin 2, 0 < z i ∧ z i < 2 * π := by simp [twoPiBox_def]

/-- Measurability of `Papers.arxiv_2302_12092.twoPiBox`. -/
theorem measurableSet_twoPiBox : MeasurableSet twoPiBox :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Exact Lebesgue volume of `Papers.arxiv_2302_12092.twoPiBox`. -/
theorem volume_twoPiBox : volume twoPiBox = ENNReal.ofReal (4 * π ^ 2) := by
  rw [twoPiBox_def, volume_pi_pi]; simp_rw [Real.volume_Ioo, sub_zero, Fin.prod_univ_two]
  rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two Real.pi_nonneg)]; congr 1; ring

/-- Exact real Lebesgue volume `volume.real twoPiBox = 4 * π ^ 2`. -/
theorem measureReal_twoPiBox : volume.real twoPiBox = 4 * π ^ 2 := by
  rw [measureReal_def, volume_twoPiBox, ENNReal.toReal_ofReal (by positivity)]

/-- Transfer a set integral over $\prod_{i=0}^1 (a_i, b_i)$ to $(a_0, b_0) \times (a_1, b_1)$. -/
theorem setIntegral_pi_Ioo_finTwo_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → E) :
    ∫ z in Set.univ.pi fun i : Fin 2 ↦ Set.Ioo (a i) (b i), f z =
      ∫ p in Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1), f ![p.1, p.2] := by
  let e := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  rw [← (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb e.measurableEmbedding f _,
    show e ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ Set.Ioo (a i) (b i)) =
      Set.Ioo (a 0) (b 0) ×ˢ Set.Ioo (a 1) (b 1) by ext p; simp [e, Fin.forall_fin_two]]
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) (fun _ _ ↦ by congr 1)

/-- Transfer an integrable set integral over $\prod_{i=0}^1 (a_i, b_i)$ to an iterated integral. -/
theorem setIntegral_pi_Ioo_finTwo_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {f : (Fin 2 → ℝ) → E}
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f ![p.1, p.2]) (Set.Ioo (a 0) (b 0) ×ˢ
      Set.Ioo (a 1) (b 1))) : ∫ z in Set.univ.pi fun i : Fin 2 ↦ Set.Ioo (a i) (b i), f z =
      ∫ t in a 0..b 0, ∫ x in a 1..b 1, f ![t, x] := by
  rw [setIntegral_pi_Ioo_finTwo_eq_prod]; rw [Measure.volume_eq_prod, IntegrableOn,
    ← Measure.volume_eq_prod] at hf
  rw [Measure.volume_eq_prod, setIntegral_prod _ hf, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hab 0)]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab 1)]

/-- Factorization of separable integrals on $\prod_{i=0}^1 (a_i, b_i)$ into 1D integrals. -/
theorem setIntegral_pi_Ioo_finTwo_mul {L : Type*} [RCLike L] {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i ≤ b i) (f g : ℝ → L) :
    ∫ z in Set.univ.pi fun i : Fin 2 ↦ Set.Ioo (a i) (b i), f (z 0) * g (z 1) =
      (∫ t in a 0..b 0, f t) * ∫ x in a 1..b 1, g x := by
  rw [setIntegral_pi_Ioo_finTwo_eq_prod]; simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using by rw [Measure.volume_eq_prod, setIntegral_prod_mul,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hab 0), ← intervalIntegral.integral_of_le (hab 1)]

/-- Factorization of separable integrals on `Papers.arxiv_2302_12092.twoPiBox`. -/
theorem integral_twoPiBox_mul {L : Type*} [RCLike L] (f g : ℝ → L) :
    ∫ z in twoPiBox, f (z 0) * g (z 1) =
      (∫ t in (0 : ℝ)..(2 * π), f t) * ∫ x in (0 : ℝ)..(2 * π), g x :=
  setIntegral_pi_Ioo_finTwo_mul (fun _ ↦ Real.two_pi_pos.le) f g

private lemma setIntegral_box_eq_twoPiBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) : ∫ z in Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) (2 * π), f z =
      ∫ z in twoPiBox, f (z 0, z 1) := by
  rw [twoPiBox_def, setIntegral_pi_Ioo_finTwo_eq_prod]; rfl

/-- `Papers.arxiv_2302_12092.twoPiBox` bifurcation integral for $\sin(t)\sin(x)$: equals
`thetaUnnorm p`. -/
theorem integral_twoPiBox_sin_pow_mul_sin_sin (p : ℕ) :
    ∫ z in twoPiBox, Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) *
        (Real.sin (z 0) * Real.sin (z 1)) = thetaUnnorm p := by
  rw [show (fun z : Fin 2 → ℝ ↦ Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) *
        (Real.sin (z 0) * Real.sin (z 1))) = fun z ↦ Real.sin (z 0) ^ (2 * p + 2) *
        Real.sin (z 1) ^ (2 * p + 2) by ext z; ring, integral_twoPiBox_mul (fun t ↦
      Real.sin t ^ (2 * p + 2)) (fun x ↦ Real.sin x ^ (2 * p + 2)), ← sq, thetaUnnorm_def]

/-- `Papers.arxiv_2302_12092.twoPiBox` bifurcation integral for $\cos(t)\sin(x)$ vanishes
identically. -/
theorem integral_twoPiBox_sin_pow_mul_cos_sin (p : ℕ) :
    ∫ z in twoPiBox, Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) *
        (Real.cos (z 0) * Real.sin (z 1)) = 0 := by
  rw [show (fun z : Fin 2 → ℝ ↦ Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) *
        (Real.cos (z 0) * Real.sin (z 1))) = fun z ↦ (Real.sin (z 0) ^ (2 * p + 1) *
        Real.cos (z 0)) * Real.sin (z 1) ^ (2 * p + 2) by ext z; ring, integral_twoPiBox_mul
      (fun t ↦ Real.sin t ^ (2 * p + 1) * Real.cos t) (fun x ↦ Real.sin x ^ (2 * p + 2)),
    integral_two_pi_sin_pow_odd_mul_cos, zero_mul]

/-- Product-domain bifurcation integral for $\sin(t)\sin(x)$: equals `thetaUnnorm p`. -/
theorem integral_box_sin_pow_mul_sin_sin (p : ℕ) :
    ∫ z in Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) (2 * π), Real.sin z.1 ^ (2 * p + 1) *
      Real.sin z.2 ^ (2 * p + 1) * (Real.sin z.1 * Real.sin z.2) = thetaUnnorm p := by
  rw [setIntegral_box_eq_twoPiBox]; exact integral_twoPiBox_sin_pow_mul_sin_sin p

/-- Product-domain bifurcation integral for $\cos(t)\sin(x)$ vanishes identically. -/
theorem integral_box_sin_pow_mul_cos_sin (p : ℕ) :
    ∫ z in Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) (2 * π), Real.sin z.1 ^ (2 * p + 1) *
      Real.sin z.2 ^ (2 * p + 1) * (Real.cos z.1 * Real.sin z.2) = 0 := by
  rw [setIntegral_box_eq_twoPiBox]; exact integral_twoPiBox_sin_pow_mul_cos_sin p

/-- `Papers.arxiv_2302_12092.twoPiBox` $L^2$ squared norm of $\sin(t)\sin(x)$ equals $\pi^2$. -/
theorem integral_twoPiBox_sin_sin_sq : ∫ z in twoPiBox, (Real.sin (z 0) * Real.sin (z 1)) ^ 2 =
    π ^ 2 := by
  simp_rw [mul_pow]; rw [integral_twoPiBox_mul (fun t ↦ Real.sin t ^ 2) (fun x ↦ Real.sin x ^ 2),
    integral_two_pi_sin_sq, sq]

/-- `Papers.arxiv_2302_12092.twoPiBox` $L^2$ squared norm of $\cos(t)\sin(x)$ equals $\pi^2$. -/
theorem integral_twoPiBox_cos_sin_sq : ∫ z in twoPiBox, (Real.cos (z 0) * Real.sin (z 1)) ^ 2 =
    π ^ 2 := by
  simp_rw [mul_pow]; rw [integral_twoPiBox_mul (fun t ↦ Real.cos t ^ 2) (fun x ↦ Real.sin x ^ 2),
    integral_two_pi_cos_sq, integral_two_pi_sin_sq, sq]

/-- `Papers.arxiv_2302_12092.twoPiBox` $L^2$ orthogonality of $\cos(t)\sin(x)$ and
$\sin(t)\sin(x)$. -/
theorem integral_twoPiBox_cos_sin_mul_sin_sin : ∫ z in twoPiBox,
    (Real.cos (z 0) * Real.sin (z 1)) * (Real.sin (z 0) * Real.sin (z 1)) = 0 := by
  rw [show (fun z : Fin 2 → ℝ ↦ (Real.cos (z 0) * Real.sin (z 1)) * (Real.sin (z 0) *
        Real.sin (z 1))) = fun z ↦ (Real.cos (z 0) * Real.sin (z 0)) * Real.sin (z 1) ^ 2 by
      ext z; ring, integral_twoPiBox_mul (fun t ↦ Real.cos t * Real.sin t)
      (fun x ↦ Real.sin x ^ 2), integral_two_pi_cos_mul_sin, zero_mul]

/-- $L^2((0, 2\pi)^2)$ normalization: $\int_{(0,2\pi)^2} (\sin t \sin x)^2\,dt\,dx = \pi^2$. -/
theorem integral_box_sin_sin_sq : ∫ z in Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) (2 * π),
    (Real.sin z.1 * Real.sin z.2) ^ 2 = π ^ 2 := by
  rw [setIntegral_box_eq_twoPiBox]; exact integral_twoPiBox_sin_sin_sq

/-- $L^2((0, 2\pi)^2)$ normalization: $\int_{(0,2\pi)^2} (\cos t \sin x)^2\,dt\,dx = \pi^2$. -/
theorem integral_box_cos_sin_sq : ∫ z in Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) (2 * π),
    (Real.cos z.1 * Real.sin z.2) ^ 2 = π ^ 2 := by
  rw [setIntegral_box_eq_twoPiBox]; exact integral_twoPiBox_cos_sin_sq

/-- $L^2((0, 2\pi)^2)$ orthogonality of $\cos(t)\sin(x)$ and $\sin(t)\sin(x)$. -/
theorem integral_box_cos_sin_mul_sin_sin :
    ∫ z in Set.Ioo (0 : ℝ) (2 * π) ×ˢ Set.Ioo (0 : ℝ) (2 * π),
      (Real.cos z.1 * Real.sin z.2) * (Real.sin z.1 * Real.sin z.2) = 0 := by
  rw [setIntegral_box_eq_twoPiBox]; exact integral_twoPiBox_cos_sin_mul_sin_sin

/-- Two-dimensional Fourier vanishing for $\sin^{2p+1}(t)\sin^{2p+1}(x)$ when
$|n| > K_p$ or $|k| > K_p$. -/
theorem integral_twoPiBox_sin_pow_mul_exp_eq_zero (p : ℕ) {n k : ℤ}
    (hk : (kpVal p : ℤ) < |n| ∨ (kpVal p : ℤ) < |k|) :
    ∫ z in twoPiBox, ((Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((n : ℝ) * z 0 + (k : ℝ) * z 1)) = 0 := by
  rw [show (fun z : Fin 2 → ℝ ↦ ((Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) :
        ℝ) : ℂ) * Complex.exp (-Complex.I * ((n : ℝ) * z 0 + (k : ℝ) * z 1))) = fun z ↦
      (((Real.sin (z 0) ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((n : ℝ) * z 0))) *
      (((Real.sin (z 1) ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℝ) * z 1))) by
      ext z; rw [Complex.ofReal_mul, mul_add, Complex.exp_add]; ring, integral_twoPiBox_mul
    (fun t ↦ ((Real.sin t ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((n : ℝ) * t)))
    (fun x ↦ ((Real.sin x ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k : ℝ) * x)))]
  rcases hk with hn | hk
  · rw [integral_sin_pow_odd_mul_exp_eq_zero p hn, zero_mul]
  · rw [integral_sin_pow_odd_mul_exp_eq_zero p hk, mul_zero]

/-- Two-dimensional mixed exponential-sine vanishing for
$\sin^{2p+1}(t)\sin^{2p+1}(x)e^{int}\sin(kx)$ when $|k| > K_p$. -/
theorem integral_twoPiBox_sin_pow_mul_exp_sin_eq_zero (p : ℕ) (n : ℤ) {k : ℤ}
    (hk : (kpVal p : ℤ) < |k|) :
    ∫ z in twoPiBox, ((Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((n : ℝ) * z 0)) * (Real.sin ((k : ℝ) * z 1) : ℂ) = 0 := by
  rw [show (fun z : Fin 2 → ℝ ↦ ((Real.sin (z 0) ^ (2 * p + 1) * Real.sin (z 1) ^ (2 * p + 1) :
        ℝ) : ℂ) * Complex.exp (Complex.I * ((n : ℝ) * z 0)) * (Real.sin ((k : ℝ) * z 1) : ℂ)) =
      fun z ↦ (((Real.sin (z 0) ^ (2 * p + 1) : ℝ) : ℂ) * Complex.exp (Complex.I * ((n : ℝ) *
        z 0))) * ((Real.sin (z 1) ^ (2 * p + 1) * Real.sin ((k : ℝ) * z 1) : ℝ) : ℂ) by
      ext z; push_cast; ring, integral_twoPiBox_mul (fun t ↦ ((Real.sin t ^ (2 * p + 1) : ℝ) : ℂ)
      * Complex.exp (Complex.I * ((n : ℝ) * t))) (fun x ↦ ((Real.sin x ^ (2 * p + 1) * Real.sin
      ((k : ℝ) * x) : ℝ) : ℂ)), intervalIntegral.integral_ofReal,
    integral_sin_pow_mul_sin_eq_zero p hk, Complex.ofReal_zero, mul_zero]

end BoxIntegrals

/-! ### 4. Fourier Mode Identities and $L^\infty$/$L^2$ Bounds on $(0, 2\pi)^2$ -/
section FourierAndBounds

private lemma inv_two_mul_I : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
  have := Complex.I_ne_zero; field_simp; rw [Complex.I_sq]; ring

private lemma exp_neg_I_four_rw (t x : ℝ) :
    Complex.exp (-Complex.I * ((t : ℂ) + x)) = Complex.exp (-Complex.I * t) *
      Complex.exp (-Complex.I * x) ∧
    Complex.exp (-Complex.I * ((t : ℂ) - x)) = Complex.exp (-Complex.I * t) *
      Complex.exp (Complex.I * x) ∧
    Complex.exp (-Complex.I * (-(t : ℂ) + x)) = Complex.exp (Complex.I * t) *
      Complex.exp (-Complex.I * x) ∧
    Complex.exp (-Complex.I * (-(t : ℂ) - x)) = Complex.exp (Complex.I * t) *
      Complex.exp (Complex.I * x) := by
  have h (a b : ℂ) : Complex.exp (-Complex.I * (a + b)) = Complex.exp (-Complex.I * a) *
      Complex.exp (-Complex.I * b) := by rw [← Complex.exp_add]; congr 1; ring
  exact ⟨h t x, by simpa [sub_eq_add_neg, mul_neg] using h (t : ℂ) (-x),
   by simpa [mul_neg] using h (-(t : ℂ)) x,
   by simpa [sub_eq_add_neg, mul_neg] using h (-(t : ℂ)) (-x)⟩

/-- Pointwise expansion of $\cos(t)\sin(x)$ in conjugate characters $e^{-i(\pm t \pm x)}$. -/
theorem ofReal_cos_mul_sin_eq_exp_neg (t x : ℝ) :
    ((Real.cos t * Real.sin x : ℝ) : ℂ) = (Complex.I / 4) *
      (Complex.exp (-Complex.I * ((t : ℝ) + x)) - Complex.exp (-Complex.I * ((t : ℝ) - x)) +
        Complex.exp (-Complex.I * (-(t : ℝ) + x)) - Complex.exp (-Complex.I * (-(t : ℝ) - x))) := by
  obtain ⟨e1, e2, e3, e4⟩ := exp_neg_I_four_rw t x
  rw [Complex.ofReal_mul, ofReal_cos_eq_exp, ofReal_sin_eq_exp, inv_two_mul_I, e1, e2, e3, e4]; ring

/-- Pointwise expansion of $\sin(t)\sin(x)$ in conjugate characters $e^{-i(\pm t \pm x)}$. -/
theorem ofReal_sin_mul_sin_eq_exp_neg (t x : ℝ) :
    ((Real.sin t * Real.sin x : ℝ) : ℂ) = -(1 / 4 : ℂ) *
      (Complex.exp (-Complex.I * ((t : ℝ) + x)) - Complex.exp (-Complex.I * ((t : ℝ) - x)) -
        Complex.exp (-Complex.I * (-(t : ℝ) + x)) + Complex.exp (-Complex.I * (-(t : ℝ) - x))) := by
  obtain ⟨e1, e2, e3, e4⟩ := exp_neg_I_four_rw t x
  rw [Complex.ofReal_mul, ofReal_sin_eq_exp, ofReal_sin_eq_exp, inv_two_mul_I, e1, e2, e3, e4]
  ring_nf; rw [Complex.I_sq]; ring

private lemma integrableOn_twoPiBox_mul_exp {g : (Fin 2 → ℝ) → ℝ} (hg : IntegrableOn g twoPiBox)
    (σ τ : ℤ) : IntegrableOn (fun z : Fin 2 → ℝ ↦
      (g z : ℂ) * Complex.exp (-Complex.I * ((σ : ℂ) * z 0 + (τ : ℂ) * z 1))) twoPiBox := by
  have hc : Continuous fun z : Fin 2 → ℝ ↦ Complex.exp (-Complex.I * ((σ : ℂ) * z 0 +
      (τ : ℂ) * z 1)) := by fun_prop
  have hgC : Integrable (fun z : Fin 2 → ℝ ↦ (g z : ℂ)) (volume.restrict twoPiBox) := hg.ofReal
  refine (hgC.norm.mul_const 1).mono' (hgC.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [show -Complex.I * ((σ : ℂ) * (z 0 : ℂ) + (τ : ℂ) * (z 1 : ℂ)) =
      (-((σ : ℝ) * z 0 + (τ : ℝ) * z 1) : ℝ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integral_twoPiBox_four_fourier {g : (Fin 2 → ℝ) → ℝ} (hg : IntegrableOn g twoPiBox)
    (w : ℝ → ℝ → ℂ) (c s₃ s₄ : ℂ) (hw : ∀ t x : ℝ, w t x = (c / 4) *
      (Complex.exp (-Complex.I * ((t : ℝ) + x)) - Complex.exp (-Complex.I * ((t : ℝ) - x)) +
        s₃ * Complex.exp (-Complex.I * (-(t : ℝ) + x)) +
        s₄ * Complex.exp (-Complex.I * (-(t : ℝ) - x)))) :
    ((π ^ 2 : ℝ) : ℂ)⁻¹ * ∫ z in twoPiBox, (g z : ℂ) * w (z 0) (z 1) =
      c * (((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
            Complex.exp (-Complex.I * ((1 : ℤ) * z 0 + (1 : ℤ) * z 1))) -
          ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
            Complex.exp (-Complex.I * ((1 : ℤ) * z 0 + (-1 : ℤ) * z 1))) +
          s₃ * (((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
            Complex.exp (-Complex.I * ((-1 : ℤ) * z 0 + (1 : ℤ) * z 1)))) +
          s₄ * (((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
            Complex.exp (-Complex.I * ((-1 : ℤ) * z 0 + (-1 : ℤ) * z 1))))) := by
  let e := fun (σ τ : ℤ) (z : Fin 2 → ℝ) ↦
    (g z : ℂ) * Complex.exp (-Complex.I * ((σ : ℂ) * z 0 + (τ : ℂ) * z 1))
  have h11 := integrableOn_twoPiBox_mul_exp hg 1 1
  have h1m := integrableOn_twoPiBox_mul_exp hg 1 (-1)
  have hm1 := (integrableOn_twoPiBox_mul_exp hg (-1) 1).const_mul s₃
  have hmm := (integrableOn_twoPiBox_mul_exp hg (-1) (-1)).const_mul s₄
  have hs1 : IntegrableOn (fun z ↦ e 1 1 z - e 1 (-1) z) twoPiBox := h11.sub h1m
  have hs2 : IntegrableOn (fun z ↦ e 1 1 z - e 1 (-1) z + s₃ * e (-1) 1 z) twoPiBox := hs1.add hm1
  rw [show (fun z : Fin 2 → ℝ ↦ (g z : ℂ) * w (z 0) (z 1)) = fun z ↦ (c / 4) * (e 1 1 z -
      e 1 (-1) z + s₃ * e (-1) 1 z + s₄ * e (-1) (-1) z) by ext z; rw [hw]; simp only [e,
      Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, ← sub_eq_add_neg]; ring,
    integral_const_mul, integral_add hs2 hmm, integral_add hs1 hm1, integral_sub h11 h1m,
    integral_const_mul, integral_const_mul]; push_cast; ring

/-- Express the normalized $\cos(t)\sin(x)$ projection integral via the four $(\pm 1, \pm 1)$ box
Fourier integrals. -/
theorem integral_twoPiBox_mul_cos_sin_eq_fourier {g : (Fin 2 → ℝ) → ℝ}
    (hg : IntegrableOn g twoPiBox) : ((π ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ z in twoPiBox, (g z : ℂ) * (Real.cos (z 0) * Real.sin (z 1) : ℝ) = Complex.I *
      (((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((1 : ℤ) * z 0 + (1 : ℤ) * z 1))) -
        ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((1 : ℤ) * z 0 + (-1 : ℤ) * z 1))) +
        ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((-1 : ℤ) * z 0 + (1 : ℤ) * z 1))) -
        ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((-1 : ℤ) * z 0 + (-1 : ℤ) * z 1)))) := by
  rw [integral_twoPiBox_four_fourier hg (fun t x ↦ (Real.cos t * Real.sin x : ℝ)) Complex.I 1 (-1)
    fun t x ↦ by rw [ofReal_cos_mul_sin_eq_exp_neg]; ring]; ring

/-- Express the normalized $\sin(t)\sin(x)$ projection integral via the four $(\pm 1, \pm 1)$ box
Fourier integrals. -/
theorem integral_twoPiBox_mul_sin_sin_eq_fourier {g : (Fin 2 → ℝ) → ℝ}
    (hg : IntegrableOn g twoPiBox) : ((π ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ z in twoPiBox, (g z : ℂ) * (Real.sin (z 0) * Real.sin (z 1) : ℝ) =
      -(((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((1 : ℤ) * z 0 + (1 : ℤ) * z 1))) -
        ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((1 : ℤ) * z 0 + (-1 : ℤ) * z 1))) -
        ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((-1 : ℤ) * z 0 + (1 : ℤ) * z 1))) +
        ((4 * π ^ 2 : ℝ) : ℂ)⁻¹ * (∫ z in twoPiBox, (g z : ℂ) *
          Complex.exp (-Complex.I * ((-1 : ℤ) * z 0 + (-1 : ℤ) * z 1)))) := by
  rw [integral_twoPiBox_four_fourier hg (fun t x ↦ (Real.sin t * Real.sin x : ℝ)) (-1) (-1) 1
    fun t x ↦ by rw [ofReal_sin_mul_sin_eq_exp_neg]; ring]; ring

/-- General $L^\infty$ integral bound on `Papers.arxiv_2302_12092.twoPiBox` when $|g| \le C$ and
$|w| \le 1$. -/
theorem abs_integral_twoPiBox_mul_le {g w : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (hg : ∀ z ∈ twoPiBox, |g z| ≤ C) (hw : ∀ z ∈ twoPiBox, |w z| ≤ 1) :
    |∫ z in twoPiBox, g z * w z| ≤ 4 * π ^ 2 * C := by
  have hvol : volume twoPiBox < ⊤ := by rw [volume_twoPiBox]; exact ENNReal.ofReal_lt_top
  have hbound : ∀ z ∈ twoPiBox, ‖g z * w z‖ ≤ C := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (hg z hz) (hw z hz) (abs_nonneg _)
      ((abs_nonneg _).trans (hg z hz))).trans_eq (mul_one C)
  simpa only [Real.norm_eq_abs, measureReal_twoPiBox, mul_comm C (4 * π ^ 2)] using
    norm_setIntegral_le_of_norm_le_const hvol hbound

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- $L^\infty$ bound on `twoPiBox` against $\sin(t)\sin(x)$. -/
theorem abs_integral_twoPiBox_mul_sin_sin_le {g : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (hg : ∀ z ∈ twoPiBox, |g z| ≤ C) : |∫ z in twoPiBox, g z * (Real.sin (z 0) * Real.sin (z 1))| ≤
      4 * π ^ 2 * C := abs_integral_twoPiBox_mul_le hg fun _ _ ↦ abs_mul_le_one
  (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)

/-- $L^\infty$ bound on `twoPiBox` against $\cos(t)\sin(x)$. -/
theorem abs_integral_twoPiBox_mul_cos_sin_le {g : (Fin 2 → ℝ) → ℝ} {C : ℝ}
    (hg : ∀ z ∈ twoPiBox, |g z| ≤ C) : |∫ z in twoPiBox, g z * (Real.cos (z 0) * Real.sin (z 1))| ≤
      4 * π ^ 2 * C := abs_integral_twoPiBox_mul_le hg fun _ _ ↦ abs_mul_le_one
  (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)

/-- Cauchy–Schwarz inequality on `Papers.arxiv_2302_12092.twoPiBox`. -/
theorem abs_integral_twoPiBox_mul_le_L2 {g h : (Fin 2 → ℝ) → ℝ}
    (hg : MemLp g 2 (volume.restrict twoPiBox)) (hh : MemLp h 2 (volume.restrict twoPiBox)) :
    |∫ z in twoPiBox, g z * h z| ≤
      Real.sqrt (∫ z in twoPiBox, g z ^ 2) * Real.sqrt (∫ z in twoPiBox, h z ^ 2) := by
  have hcs := integral_mul_norm_le_Lp_mul_Lq (by rw [Real.holderConjugate_iff]; norm_num :
      (2 : ℝ).HolderConjugate 2) (by simpa [ENNReal.ofReal_ofNat] using hg)
      (by simpa [ENNReal.ofReal_ofNat] using hh)
  have hle : |∫ z in twoPiBox, g z * h z| ≤ ∫ z in twoPiBox, ‖g z‖ * ‖h z‖ := by
    simpa only [Real.norm_eq_abs, abs_mul] using (norm_integral_le_integral_norm
      (fun z ↦ g z * h z) : ‖∫ z in twoPiBox, g z * h z‖ ≤ ∫ z in twoPiBox, ‖g z * h z‖)
  have hsq (f : (Fin 2 → ℝ) → ℝ) : (∫ z in twoPiBox, ‖f z‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ z in twoPiBox, f z ^ 2) := by
    rw [Real.sqrt_eq_rpow]; exact congrArg (· ^ (1 / (2 : ℝ))) (integral_congr_ae
      (Filter.Eventually.of_forall fun z ↦ by dsimp only; rw [Real.norm_eq_abs, Real.rpow_two,
        sq_abs]))
  exact hle.trans (hcs.trans_eq (by rw [hsq g, hsq h]))

private lemma memLp_twoPiBox_of_continuous {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f)
    (hf1 : ∀ z, |f z| ≤ 1) : MemLp f 2 (volume.restrict twoPiBox) := by
  have : IsFiniteMeasure (volume.restrict twoPiBox) :=
    isFiniteMeasure_restrict.2 (by rw [volume_twoPiBox]; exact ENNReal.ofReal_ne_top)
  exact MemLp.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
    simpa [Real.norm_eq_abs] using hf1 z)

/-- $L^2$ Cauchy–Schwarz bound on `twoPiBox` against $\sin(t)\sin(x)$ with exact constant $\pi$. -/
theorem abs_integral_twoPiBox_mul_sin_sin_le_L2 {g : (Fin 2 → ℝ) → ℝ}
    (hg : MemLp g 2 (volume.restrict twoPiBox)) : |∫ z in twoPiBox, g z * (Real.sin (z 0) *
      Real.sin (z 1))| ≤ π * Real.sqrt (∫ z in twoPiBox, g z ^ 2) := by
  have h := abs_integral_twoPiBox_mul_le_L2 hg (memLp_twoPiBox_of_continuous (by fun_prop :
      Continuous fun z : Fin 2 → ℝ ↦ Real.sin (z 0) * Real.sin (z 1))
    fun _ ↦ abs_mul_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
  rw [integral_twoPiBox_sin_sin_sq, Real.sqrt_sq Real.pi_nonneg, mul_comm] at h; exact h

/-- $L^2$ Cauchy–Schwarz bound on `twoPiBox` against $\cos(t)\sin(x)$ with exact constant $\pi$. -/
theorem abs_integral_twoPiBox_mul_cos_sin_le_L2 {g : (Fin 2 → ℝ) → ℝ}
    (hg : MemLp g 2 (volume.restrict twoPiBox)) : |∫ z in twoPiBox, g z * (Real.cos (z 0) *
      Real.sin (z 1))| ≤ π * Real.sqrt (∫ z in twoPiBox, g z ^ 2) := by
  have h := abs_integral_twoPiBox_mul_le_L2 hg (memLp_twoPiBox_of_continuous (by fun_prop :
      Continuous fun z : Fin 2 → ℝ ↦ Real.cos (z 0) * Real.sin (z 1))
    fun _ ↦ abs_mul_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
  rw [integral_twoPiBox_cos_sin_sq, Real.sqrt_sq Real.pi_nonneg, mul_comm] at h; exact h

end FourierAndBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/
section Witnesses

/-- Concrete frequency cutoff at $p = 1$: $K_1 = 3$. -/
theorem kpVal_one : kpVal 1 = 3 := rfl
/-- Concrete unnormalized bifurcation constant at $p = 0$: $\theta_{\mathrm{unnorm}}(0) = \pi^2$. -/
theorem thetaUnnorm_zero : thetaUnnorm 0 = π ^ 2 := by rw [thetaUnnorm_eq_choose]; norm_num
/-- Concrete normalized bifurcation constant at $p = 0$: $\theta_{\mathrm{norm}}(0) = 1$. -/
theorem thetaNorm_zero : thetaNorm 0 = 1 := by
  rw [thetaNorm_def, thetaUnnorm_zero, div_self (pow_ne_zero 2 Real.pi_ne_zero)]
/-- Concrete unnormalized constant at $p = 1$: $\theta_{\mathrm{unnorm}}(1) = (3\pi/4)^2$. -/
theorem thetaUnnorm_one : thetaUnnorm 1 = (3 * π / 4) ^ 2 := by rw [thetaUnnorm_eq_choose]; norm_num
/-- Concrete normalized bifurcation constant at $p = 1$: $\theta_{\mathrm{norm}}(1) = 9/16$. -/
theorem thetaNorm_one : thetaNorm 1 = 9 / 16 := by rw [thetaNorm_eq_choose]; norm_num

/-- Non-vanishing witness at $p = 1, k = 1$: $\int_0^{2\pi} \sin^3(x)\sin(x)\,dx \neq 0$. -/
theorem integral_sin_pow_three_mul_sin_one_ne_zero :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * 1 + 1) * Real.sin ((1 : ℝ) * x) ≠ 0 := by
  rw [show (fun x : ℝ ↦ Real.sin x ^ (2 * 1 + 1) * Real.sin ((1 : ℝ) * x)) = fun x : ℝ ↦
      Real.sin x ^ (2 * 1 + 2) by ext x; rw [one_mul]; ring,
    integral_two_pi_sin_pow_even_eq_choose 1,
    show (Nat.choose (2 * 1 + 1) 1 : ℝ) * π / (2 : ℝ) ^ (2 * 1) = 3 * π / 4 by norm_num]; positivity

/-- Vanishing witness at $p = 1, k = 4$: $\int_0^{2\pi} \sin^3(x)\sin(4x)\,dx = 0$. -/
theorem integral_sin_pow_three_mul_sin_four_eq_zero :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * 1 + 1) * Real.sin ((4 : ℝ) * x) = 0 :=
  integral_sin_pow_odd_mul_sin_eq_zero 1 (k := 4) (by rw [kpVal_one]; omega)

end Witnesses
end Papers.arxiv_2302_12092
end
