module

public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic
public import PaperLib.NumberTheory.ModularForms.MumfordTheta.Duplication
public import Papers.arxiv_2305_08618.Defs
public import Papers.arxiv_2305_08618.ModularTransformations
public import Papers.arxiv_2305_08618.ThetaQuotients

/-!
# Small-$\tau$ Asymptotics of $f_i, g_i, h_i$ Along the Imaginary Axis

This module formalizes Proposition 4.2 of Minoru Wakimoto's paper
*A note on Appell's functions related to the denominators of affine Lie superalgebras
$\widehat{sl}(2|1)$ and $\widehat{osp}(3|2)$* (`arXiv:2305.08618`):

- **Small-$\tau$ asymptotics along the positive imaginary axis** (Proposition 4.2, lines 1485–1565):
  `Papers.arxiv_2305_08618.isEquivalent_wakimotoF1_resToImagAxis` ..
  `Papers.arxiv_2305_08618.isEquivalent_wakimotoH4_resToImagAxis` along
  `UpperHalfPlane.resToImagAxis` as $t \to 0^+$ ($\tau = it \downarrow 0$).
- **Concrete Gaussian witness**:
  `Papers.arxiv_2305_08618.wakimoto_modular_asymptotics_I_witness` instantiating the modular
  $S$- and $T$-transformations at $(\tau, z) = (i, 1/3)$ and small-$\tau$ asymptotics at
  $a = 1/3$.

## Source correspondence

- Minoru Wakimoto, *A note on Appell's functions related to the denominators of affine Lie
  superalgebras $\widehat{\mathfrak{sl}}(2|1)$ and $\widehat{\mathfrak{osp}}(3|2)$*,
  `main.tex` (`arXiv:2305.08618`), Section `\label{sec:fi:gi:hi}`,
  Proposition `\label{App:prop:2023-507a}` (lines 1485–1565).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter PeriodPair Topology UpperHalfPlane PaperLib.UpperHalfPlane
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2305_08618

/-! ### 1. Period-Lattice Avoidance Along $\tau = it \downarrow 0$ -/

private lemma imag_ray_lattice_eq (t : ℝ) (ht : 0 < t) (a : ℂ) (m n : ℤ)
    (h : a * (Complex.I * (t : ℂ)) = (m : ℂ) * (Complex.I * (t : ℂ)) + (n : ℂ)) :
    a.re = (m : ℝ) ∧ -a.im * t = (n : ℝ) := by
  have ht0 : t ≠ 0 := ht.ne'
  have him : a.re * t = (m : ℝ) * t := by
    have h1 := congrArg Complex.im h
    simpa [Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_comm] using h1
  have hre : -a.im * t = (n : ℝ) := by
    have h1 := congrArg Complex.re h
    simpa [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im] using h1
  exact ⟨mul_right_cancel₀ ht0 him, hre⟩

private lemma eventually_notMem_imag_lattice_zero {a : ℂ}
    (hsin : Complex.sin (a * π) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (ht : 0 < t),
        a * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) ∉
          (⟨Complex.I * t, by simpa using ht⟩ : ℍ).periodPair.lattice := by
  have hε : 0 < 1 / (|a.im| + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht ht0 hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  obtain ⟨hre, him⟩ := imag_ray_lattice_eq t ht0 a m n hmn.symm
  have hlt1 : |(n : ℝ)| < 1 := by
    rw [← him, abs_mul, abs_neg, abs_of_pos ht0]
    have h1 : |a.im| * t ≤ |a.im| * (1 / (|a.im| + 1)) :=
      mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
    have h2 : |a.im| * (1 / (|a.im| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
  have haim0 : a.im = 0 := by
    rw [hn0, Int.cast_zero] at him
    exact neg_eq_zero.mp ((mul_eq_zero.mp him).resolve_right ht0.ne')
  have ha : a = (m : ℂ) := Complex.ext hre haim0
  exact hsin (by rw [ha]; exact Complex.sin_int_mul_pi m)

private lemma eventually_notMem_imag_lattice_half_tau {a : ℂ}
    (hcos : Complex.cos (a * π) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (ht : 0 < t),
        a * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) +
            ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) / 2 ∉
          (⟨Complex.I * t, by simpa using ht⟩ : ℍ).periodPair.lattice := by
  have hsin' : Complex.sin ((a + 1 / 2) * π) ≠ 0 := by
    rw [show (a + 1 / 2) * π = a * π + π / 2 by ring, Complex.sin_add_pi_div_two]
    exact hcos
  filter_upwards [eventually_notMem_imag_lattice_zero hsin'] with t ht ht0 hmem
  apply ht ht0
  convert hmem using 1
  ring

private lemma eventually_notMem_imag_lattice_half (a : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (ht : 0 < t),
        a * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) + 1 / 2 ∉
          (⟨Complex.I * t, by simpa using ht⟩ : ℍ).periodPair.lattice := by
  have hε : 0 < 1 / (2 * (|a.im| + 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht ht0 hmem
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hmn
  have hre : -a.im * t + 1 / 2 = (n : ℝ) := by
    have h1 := congrArg Complex.re hmn.symm
    simpa [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im] using h1
  have hlt : |a.im| * t < 1 / 2 := by
    have h1 : |a.im| * t ≤ |a.im| * (1 / (2 * (|a.im| + 1))) :=
      mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
    have h2 : |a.im| * (1 / (2 * (|a.im| + 1))) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hsub : |(n : ℝ) - 1 / 2| = |a.im| * t := by
    rw [← hre, show -a.im * t + 1 / 2 - 1 / 2 = -(a.im * t) by ring, abs_neg, abs_mul,
      abs_of_pos ht0]
  have hge : (1 / 2 : ℝ) ≤ |(n : ℝ) - 1 / 2| := by
    rcases le_or_gt n 0 with hn | hn
    · have hn' : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]; linarith
  linarith

private lemma eventually_notMem_imag_lattice_one_add_tau_div_two (a : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ (ht : 0 < t),
        a * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ) +
            (1 + ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) / 2 ∉
          (⟨Complex.I * t, by simpa using ht⟩ : ℍ).periodPair.lattice := by
  filter_upwards [eventually_notMem_imag_lattice_half (a + 1 / 2)] with t ht ht0 hmem
  apply ht ht0
  convert hmem using 1
  ring

/-! ### 2. Asymptotic Helper Lemmas Along `resToImagAxis` -/

private lemma resToImagAxis_neg (f : ℍ → ℂ) :
    resToImagAxis (fun τ ↦ -f τ) = -resToImagAxis f := by
  ext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_nonpos, resToImagAxis_of_pos, ht]

private lemma resToImagAxis_mul (f g : ℍ → ℂ) :
    resToImagAxis (fun τ ↦ f τ * g τ) = resToImagAxis f * resToImagAxis g := by
  ext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_nonpos, resToImagAxis_of_pos, ht]

private lemma resToImagAxis_div (f g : ℍ → ℂ) :
    resToImagAxis (fun τ ↦ f τ / g τ) = resToImagAxis f / resToImagAxis g := by
  ext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_nonpos, resToImagAxis_of_pos, ht]

private lemma resToImagAxis_const_mul (c : ℂ) (f : ℍ → ℂ) :
    resToImagAxis (fun τ ↦ c * f τ) = fun t ↦ c * resToImagAxis f t := by
  ext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_nonpos, resToImagAxis_of_pos, ht]

private lemma isEquivalent_const_mul {c : ℂ} (hc : c ≠ 0) {f g : ℝ → ℂ}
    (h : f ~[𝓝[>] (0 : ℝ)] g) :
    (fun t ↦ c * f t) ~[𝓝[>] (0 : ℝ)] (fun t ↦ c * g t) := by
  have hg : g =O[𝓝[>] (0 : ℝ)] (fun t ↦ c * g t) := by
    refine IsBigO.of_bound ‖c‖⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [norm_mul]
    have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
    exact le_of_eq (by field_simp [hc0.ne'])
  have h1 : (fun t ↦ c * f t - c * g t) =o[𝓝[>] (0 : ℝ)] (fun t ↦ c * g t) := by
    convert (h.const_smul_left c).trans_isBigO hg using 1
    ext t
    simp [smul_eq_mul, mul_sub]
  exact h1

private lemma isEquivalent_resToImagAxis_const_mul {c : ℂ} (hc : c ≠ 0) {f g : ℍ → ℂ}
    (h : resToImagAxis f ~[𝓝[>] (0 : ℝ)] resToImagAxis g) :
    resToImagAxis (fun τ ↦ c * f τ) ~[𝓝[>] (0 : ℝ)] resToImagAxis (fun τ ↦ c * g τ) := by
  rw [resToImagAxis_const_mul, resToImagAxis_const_mul]
  exact isEquivalent_const_mul hc h

private lemma isEquivalent_resToImagAxis_const_mul_triple_div {c : ℂ} (hc : c ≠ 0)
    {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℍ → ℂ}
    (h₁ : resToImagAxis f₁ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₁)
    (h₂ : resToImagAxis f₂ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₂)
    (h₃ : resToImagAxis f₃ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₃)
    (h₄ : resToImagAxis f₄ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₄) :
    resToImagAxis (fun τ ↦ c * (f₁ τ * (f₂ τ * f₃ τ / f₄ τ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ c * (g₁ τ * (g₂ τ * g₃ τ / g₄ τ))) := by
  have hmul1 : resToImagAxis (fun τ ↦ c * (f₁ τ * (f₂ τ * f₃ τ / f₄ τ))) =
      fun t ↦ c * ((resToImagAxis f₁ * (resToImagAxis f₂ * resToImagAxis f₃) /
        resToImagAxis f₄) t) := by
    ext t
    simp only [resToImagAxis_const_mul, resToImagAxis_mul, resToImagAxis_div, Pi.mul_apply,
      Pi.div_apply, mul_div_assoc]
  have hmul2 : resToImagAxis (fun τ ↦ c * (g₁ τ * (g₂ τ * g₃ τ / g₄ τ))) =
      fun t ↦ c * ((resToImagAxis g₁ * (resToImagAxis g₂ * resToImagAxis g₃) /
        resToImagAxis g₄) t) := by
    ext t
    simp only [resToImagAxis_const_mul, resToImagAxis_mul, resToImagAxis_div, Pi.mul_apply,
      Pi.div_apply, mul_div_assoc]
  rw [hmul1, hmul2]
  exact isEquivalent_const_mul hc ((h₁.mul (h₂.mul h₃)).div h₄)

private lemma isEquivalent_resToImagAxis_const_mul₂_triple_div {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℍ → ℂ}
    (h₁ : resToImagAxis f₁ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₁)
    (h₂ : resToImagAxis f₂ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₂)
    (h₃ : resToImagAxis f₃ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₃)
    (h₄ : resToImagAxis f₄ ~[𝓝[>] (0 : ℝ)] resToImagAxis g₄) :
    resToImagAxis (fun τ ↦ c₁ * (c₂ * f₁ τ * (f₂ τ * f₃ τ / f₄ τ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (c₁ * c₂) * (g₁ τ * (g₂ τ * g₃ τ / g₄ τ))) := by
  have heq : (fun τ ↦ c₁ * (c₂ * f₁ τ * (f₂ τ * f₃ τ / f₄ τ))) =
      (fun τ ↦ (c₁ * c₂) * (f₁ τ * (f₂ τ * f₃ τ / f₄ τ))) := by
    ext τ; ring
  rw [heq]
  exact isEquivalent_resToImagAxis_const_mul_triple_div (mul_ne_zero hc₁ hc₂) h₁ h₂ h₃ h₄

private lemma isEquivalent_theta00_zero_resToImagAxis :
    resToImagAxis (fun τ ↦ τ.theta00 0) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  simpa using isEquivalent_theta00_resToImagAxis 0

private lemma isEquivalent_theta10_zero_resToImagAxis :
    resToImagAxis (fun τ ↦ τ.theta10 0) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  simpa using isEquivalent_theta10_resToImagAxis 0

private lemma isEquivalent_theta01_zero_resToImagAxis :
    resToImagAxis (fun τ ↦ τ.theta01 0) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
        cexp (-π * Complex.I / (4 * (τ : ℂ)))) := by
  simpa using isEquivalent_theta01_resToImagAxis 0

private lemma neg_I_mul_cpow_neg_half_sq (τ : ℍ) :
    (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) =
      (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) := by
  have hne : -Complex.I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) τ.ne_zero
  rw [← Complex.cpow_add _ _ hne]; congr 1; norm_num

private lemma rpow_neg_half_isLittleO_rpow_neg_one :
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-1 : ℝ)) := by
  rw [isLittleO_iff_tendsto']
  · have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Set.Ioi 0) 0 :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousWithinAt
    rw [ContinuousWithinAt, Real.zero_rpow (by norm_num)] at hcont
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_sub ht]; congr 1; norm_num
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (Real.rpow_pos_of_pos ht _).ne'

private lemma rpow_neg_one_mul_exp_three_isLittleO_rpow_neg_half :
    (fun t : ℝ ↦ t ^ (-1 : ℝ) * Real.exp (-3 * π / (4 * t))) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
  have hT : (fun T : ℝ ↦ Real.exp (-(3 * π / 4) * T)) =o[atTop]
      (fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ))) :=
    isLittleO_exp_neg_mul_rpow_atTop (by positivity) (-(1 / 2))
  have hmul : (fun T : ℝ ↦ T * Real.exp (-(3 * π / 4) * T)) =o[atTop]
      (fun T : ℝ ↦ T * T ^ (-(1 / 2 : ℝ))) :=
    (isBigO_refl (fun T : ℝ ↦ T) atTop).mul_isLittleO hT
  have hcomp := hmul.comp_tendsto tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  · simp only [Function.comp_def, Real.rpow_neg_one]; congr 2; ring
  · simp only [Function.comp_def, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    rw [inv_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_neg ht.le]; congr 1; norm_num

private lemma norm_imag_cpow_eq {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ‖(-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (s : ℂ)‖ = t ^ s := by
  rw [coe_mk, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
    ← Complex.ofReal_cpow ht.le, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]

private lemma norm_imag_exp_quarter_eq {t : ℝ} (ht : 0 < t) :
    ‖cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))‖ =
      Real.exp (-π / (4 * t)) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [coe_mk, show -π * Complex.I / (4 * (Complex.I * (t : ℂ))) =
      ((-π / (4 * t) : ℝ) : ℂ) by push_cast; field_simp [Complex.I_ne_zero, ht0],
    Complex.norm_exp, Complex.ofReal_re]

private lemma isBigO_of_isEquivalent_imag_rpow_neg_half {f : ℍ → ℂ}
    (h : resToImagAxis f ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)))) :
    resToImagAxis f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
  refine h.isBigO.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [one_mul, resToImagAxis_of_pos _ ht, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    norm_imag_cpow_eq ht (-(1 / 2 : ℝ))]

private lemma isBigO_of_isEquivalent_imag_rpow_neg_half_exp {f : ℍ → ℂ} {c : ℂ}
    (h : resToImagAxis f ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ c * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))))) :
    resToImagAxis f =O[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
  refine h.isBigO.trans (IsBigO.of_bound ‖c‖ ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [resToImagAxis_of_pos _ ht, norm_mul, norm_mul,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    norm_imag_cpow_eq ht (-(1 / 2 : ℝ)), norm_imag_exp_quarter_eq ht,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le), mul_assoc]

private lemma isBigO_q_neg_eighth_resToImagAxis :
    resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4)) =O[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (Real.exp (π / 4)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [resToImagAxis_of_pos _ ht.1, coe_mk,
    show -π * Complex.I * (Complex.I * (t : ℂ)) / 4 = ((π * t / 4 : ℝ) : ℂ) by
      push_cast; linear_combination -(π * (t : ℂ) / 4) * Complex.I_sq,
    Complex.norm_exp, Complex.ofReal_re, norm_one, mul_one, Real.exp_le_exp]
  nlinarith [Real.pi_pos, ht.2]

private lemma isBigO_rpow_neg_half_exp_le_rpow_neg_half :
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) =O[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hexp1 : Real.exp (-π / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos])
      (by positivity)
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) hexp1

private lemma isLittleO_rpow_neg_half_resToImagAxis_rpow_neg_one {c : ℂ} (hc : c ≠ 0) :
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ c * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ)) := by
  refine rpow_neg_half_isLittleO_rpow_neg_one.trans_isBigO (IsBigO.of_bound ‖c‖⁻¹ ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [resToImagAxis_of_pos _ ht, norm_mul,
    show (-1 : ℂ) = (((-1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    norm_imag_cpow_eq ht (-1 : ℝ), Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  exact le_of_eq (by field_simp [hc0.ne'])

private lemma isLittleO_of_isBigO_rpow_neg_half_resToImagAxis_rpow_neg_one
    {f : ℝ → ℂ} {c₁ c₂ : ℂ} (hc : c₁ * c₂ ≠ 0)
    (hb : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))) :
    f =o[𝓝[>] (0 : ℝ)] resToImagAxis (fun τ ↦ c₁ * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * c₂) := by
  refine hb.trans_isLittleO ((isLittleO_rpow_neg_half_resToImagAxis_rpow_neg_one hc).congr'
    EventuallyEq.rfl ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [resToImagAxis_of_pos _ ht]; ring

private lemma isLittleO_rpow_neg_half_exp_resToImagAxis_rpow_neg_one_exp {c : ℂ} (hc : c ≠ 0) :
    (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * c) := by
  have h1 : (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ (-1 : ℝ) * Real.exp (-π / (4 * t))) :=
    rpow_neg_half_isLittleO_rpow_neg_one.mul_isBigO
      (isBigO_refl (fun t : ℝ ↦ Real.exp (-π / (4 * t))) _)
  refine h1.trans_isBigO (IsBigO.of_bound ‖c‖⁻¹ ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [resToImagAxis_of_pos _ ht,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  have hrhs : ‖(-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) *
      cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) * c‖ =
      t ^ (-1 : ℝ) * Real.exp (-π / (4 * t)) * ‖c‖ := by
    rw [norm_mul, norm_mul, show (-1 : ℂ) = (((-1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      norm_imag_cpow_eq ht (-1 : ℝ), norm_imag_exp_quarter_eq ht]
  rw [hrhs]
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  exact le_of_eq (by field_simp [hc0.ne'])

private lemma isLittleO_rpow_neg_one_exp_three_resToImagAxis_rpow_neg_half :
    (fun t : ℝ ↦ t ^ (-1 : ℝ) * Real.exp (-3 * π / (4 * t))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  refine rpow_neg_one_mul_exp_three_isLittleO_rpow_neg_half.trans_isBigO (IsBigO.of_bound 2 ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [resToImagAxis_of_pos _ ht, norm_mul,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    norm_imag_cpow_eq ht (-(1 / 2 : ℝ)), Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  norm_num; linarith [Real.rpow_nonneg ht.le (-(1 / 2 : ℝ))]

private lemma imag_neg_I_cpow_neg_half_ne_zero {t : ℝ} (ht : 0 < t) :
    (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')))

private lemma imag_sin_quotient_eval {t : ℝ} (ht : 0 < t) {s c : ℂ} (hs : s ≠ 0) :
    1 / 2 * -Complex.I *
      ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (2 * c *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) /
          (-2 * Complex.I * s *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))))) =
    1 / 2 * (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) *
      (c / s) := by
  set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
  set E := cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))
  set Binv := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)
  have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
  field_simp [Complex.I_ne_zero, hs, hB0, Complex.exp_ne_zero E]
  rw [show B ^ 2 = Binv by rw [sq]; exact neg_I_mul_cpow_neg_half_sq _,
    mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]; ring

private lemma imag_cos_exp_quotient_eval {t : ℝ} (ht : 0 < t) (c : ℂ) :
    1 / 2 *
      ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
        (2 * c *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) /
          (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)))) =
    (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) *
      cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) * c := by
  set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
  set Binv := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)
  have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
  field_simp [hB0]
  rw [show B ^ 2 = Binv by rw [sq]; exact neg_I_mul_cpow_neg_half_sq _]; ring

private lemma imag_cos_quotient_eval {t : ℝ} (ht : 0 < t) {s c : ℂ} (hc : c ≠ 0) :
    1 / 2 * -Complex.I *
      ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
        ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            (-2 * Complex.I * s *
              (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
              cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))) /
          (2 * c *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))))) =
    -(1 / 2) * (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) *
      (s / c) := by
  set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
  set E := cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))
  set Binv := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)
  have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
  field_simp [hc, hB0, Complex.exp_ne_zero E]
  rw [show B ^ 2 = Binv by rw [sq]; exact neg_I_mul_cpow_neg_half_sq _,
    mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  ring_nf; rw [Complex.I_sq]; ring

private lemma imag_sin_exp_quotient_eval {t : ℝ} (ht : 0 < t) (s : ℂ) :
    1 / 2 * Complex.I *
      ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
        ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            (-2 * Complex.I * s *
              (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
              cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))) /
          (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)))) =
    (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) *
      cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) * s := by
  set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
  set Binv := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)
  have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
  field_simp [hB0]
  rw [show B ^ 2 = Binv by rw [sq]; exact neg_I_mul_cpow_neg_half_sq _]
  ring_nf; rw [Complex.I_sq]; ring

/-! ### 3. Small-$\tau$ Asymptotics of $f_1, \dots, f_4$ (Proposition 4.2) -/

/-- Small-$\tau$ asymptotics of $f_1(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1493):
$f_1(\tau, a\tau) \sim \frac{1}{2}(-i\tau)^{-1}\cot(a\pi)$. -/
theorem isEquivalent_wakimotoF1_resToImagAxis {a : ℂ}
    (hsin : Complex.sin (a * π) ≠ 0) (hcos : Complex.cos (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoF1 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.cot (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoF1 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * τ.theta00 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta00 0 *
          (τ.theta01 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) / τ.theta11 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_zero hsin, self_mem_nhdsWithin] with t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoF1_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta00 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) /
          τ.theta11 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.cot (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (neg_ne_zero.mpr Complex.I_ne_zero)
      isEquivalent_theta00_zero_resToImagAxis
      (isEquivalent_theta01_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht, Complex.cot_eq_cos_div_sin]
    exact imag_sin_quotient_eval ht hsin
  have hrem : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta00 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.cot (a * π)) := by
    have hb : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta00 (a * (τ : ℂ))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
      rw [resToImagAxis_const_mul]
      simpa using (isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans
        (isBigO_of_isEquivalent_imag_rpow_neg_half (isEquivalent_theta00_resToImagAxis a))
    have hc : (1 / 2 : ℂ) * Complex.cot (a * π) ≠ 0 := by
      rw [Complex.cot_eq_cos_div_sin]; exact mul_ne_zero (by norm_num) (div_ne_zero hcos hsin)
    exact isLittleO_of_isBigO_rpow_neg_half_resToImagAxis_rpow_neg_one hc hb
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $f_2(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1497):
$f_2(\tau, a\tau) \sim (-i\tau)^{-1} e^{-\pi i / (4\tau)} \cos(a\pi)$. -/
theorem isEquivalent_wakimotoF2_resToImagAxis {a : ℂ} (hcos : Complex.cos (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoF2 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.cos (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoF2 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ -(1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ))))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (τ.theta00 0 *
          (τ.theta01 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) / τ.theta00 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_one_add_tau_div_two a, self_mem_nhdsWithin] with
      t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoF2_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (τ.theta00 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) /
          τ.theta00 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.cos (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul_triple_div (by norm_num : (1 / 2 : ℂ) ≠ 0)
      isEquivalent_theta00_zero_resToImagAxis
      (isEquivalent_theta01_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)
      (isEquivalent_theta00_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
    exact imag_cos_exp_quotient_eval ht _
  have hrem :
      resToImagAxis (fun τ ↦ -(1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ))))) =o[𝓝[>] (0 : ℝ)]
        resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
          cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.cos (a * π)) := by
    have hb :
        resToImagAxis (fun τ ↦ -(1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ))))) =O[𝓝[>] (0 : ℝ)]
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
      rw [resToImagAxis_neg (fun τ ↦ 1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ)))),
        resToImagAxis_const_mul, resToImagAxis_const_mul]
      refine IsBigO.neg_left ?_
      refine (isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans ?_
      simpa using (isBigO_const_mul_self Complex.I _ _).trans
        (isBigO_of_isEquivalent_imag_rpow_neg_half_exp (isEquivalent_theta11_resToImagAxis a))
    exact hb.trans_isLittleO (isLittleO_rpow_neg_half_exp_resToImagAxis_rpow_neg_one_exp hcos)
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $f_3(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1500):
$f_3(\tau, a\tau) \sim (-i\tau)^{-1} e^{-\pi i / (4\tau)} \sin(a\pi)$. -/
theorem isEquivalent_wakimotoF3_resToImagAxis {a : ℂ} (hsin : Complex.sin (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoF3 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.sin (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoF3 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * τ.theta01 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta00 0 *
          (τ.theta00 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) / τ.theta10 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_half a, self_mem_nhdsWithin] with t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoF3_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta00 0 *
        (τ.theta00 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) /
          τ.theta10 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.sin (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) Complex.I_ne_zero
      isEquivalent_theta00_zero_resToImagAxis
      (isEquivalent_theta00_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
    exact imag_sin_exp_quotient_eval ht _
  have hrem : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta01 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.sin (a * π)) := by
    have hb : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta01 (a * (τ : ℂ))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
      rw [resToImagAxis_const_mul]
      simpa using (isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans
        (isBigO_of_isEquivalent_imag_rpow_neg_half_exp (isEquivalent_theta01_resToImagAxis a))
    exact hb.trans_isLittleO (isLittleO_rpow_neg_half_exp_resToImagAxis_rpow_neg_one_exp hsin)
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $f_4(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1503):
$f_4(\tau, a\tau) \sim -\frac{1}{2}(-i\tau)^{-1}\tan(a\pi)$. -/
theorem isEquivalent_wakimotoF4_resToImagAxis {a : ℂ}
    (hcos : Complex.cos (a * π) ≠ 0) (hsin : Complex.sin (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoF4 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -(1 / 2) * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.tan (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoF4 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * τ.theta10 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta00 0 *
          (τ.theta00 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) / τ.theta01 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_half_tau hcos, self_mem_nhdsWithin] with
      t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoF4_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta00 0 *
        (τ.theta00 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) /
          τ.theta01 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -(1 / 2) * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.tan (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (neg_ne_zero.mpr Complex.I_ne_zero)
      isEquivalent_theta00_zero_resToImagAxis
      (isEquivalent_theta00_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
      (isEquivalent_theta01_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht, Complex.tan_eq_sin_div_cos]
    exact imag_cos_quotient_eval ht hcos
  have hrem : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta10 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -(1 / 2) * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.tan (a * π)) := by
    have hb : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta10 (a * (τ : ℂ))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
      rw [resToImagAxis_const_mul]
      simpa using (isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans
        (isBigO_of_isEquivalent_imag_rpow_neg_half (isEquivalent_theta10_resToImagAxis a))
    have hc : -(1 / 2 : ℂ) * Complex.tan (a * π) ≠ 0 := by
      rw [Complex.tan_eq_sin_div_cos]; exact mul_ne_zero (by norm_num) (div_ne_zero hsin hcos)
    exact isLittleO_of_isBigO_rpow_neg_half_resToImagAxis_rpow_neg_one hc hb
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-! ### 4. Small-$\tau$ Asymptotics of $g_1, \dots, g_4$ (Proposition 4.2) -/

/-- Small-$\tau$ asymptotics of $g_1(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1507):
$g_1(\tau, a\tau) \sim \frac{1}{2}(-i\tau)^{-1}\cot(a\pi)$. -/
theorem isEquivalent_wakimotoG1_resToImagAxis {a : ℂ}
    (hsin : Complex.sin (a * π) ≠ 0) (hcos : Complex.cos (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoG1 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.cot (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoG1 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta10 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta10 0 *
          (τ.theta01 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) / τ.theta11 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_zero hsin, self_mem_nhdsWithin] with t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoG1_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta10 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) /
          τ.theta11 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.cot (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (neg_ne_zero.mpr Complex.I_ne_zero)
      isEquivalent_theta10_zero_resToImagAxis
      (isEquivalent_theta01_resToImagAxis a)
      (isEquivalent_theta00_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht, Complex.cot_eq_cos_div_sin]
    exact imag_sin_quotient_eval ht hsin
  have hrem :
      resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.theta10 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.cot (a * π)) := by
    rw [resToImagAxis_mul (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4))]
    have hb : (fun t : ℝ ↦ resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4)) t *
        resToImagAxis (fun τ ↦ τ.theta10 (a * (τ : ℂ))) t) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
      simpa only [one_mul] using isBigO_q_neg_eighth_resToImagAxis.mul
        (isBigO_of_isEquivalent_imag_rpow_neg_half (isEquivalent_theta10_resToImagAxis a))
    have hc : (1 / 2 : ℂ) * Complex.cot (a * π) ≠ 0 := by
      rw [Complex.cot_eq_cos_div_sin]; exact mul_ne_zero (by norm_num) (div_ne_zero hcos hsin)
    exact isLittleO_of_isBigO_rpow_neg_half_resToImagAxis_rpow_neg_one hc hb
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $g_2(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1510):
$g_2(\tau, a\tau) \sim -(-i\tau)^{-1} e^{-\pi i / (4\tau)} \cos(a\pi)$. -/
theorem isEquivalent_wakimotoG2_resToImagAxis {a : ℂ} (hcos : Complex.cos (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoG2 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ -((-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.cos (a * π))) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoG2 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ Complex.I * (cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.theta11 (a * (τ : ℂ)))) +
      resToImagAxis (fun τ ↦ -(1 / 2 * (τ.theta10 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) / τ.theta10 (a * (τ : ℂ)))))) := by
    filter_upwards [eventually_notMem_imag_lattice_half a, self_mem_nhdsWithin] with t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoG2_eq_theta _ (hlat ht)]
    ring
  have hlead :
      resToImagAxis (fun τ ↦ -(1 / 2 * (τ.theta10 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) /
          τ.theta10 (a * (τ : ℂ)))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ -((-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.cos (a * π))) := by
    rw [resToImagAxis_neg (fun τ ↦ 1 / 2 * (τ.theta10 0 *
      (τ.theta01 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) / τ.theta10 (a * (τ : ℂ)))))]
    have hq := (isEquivalent_resToImagAxis_const_mul_triple_div (by norm_num : (1 / 2 : ℂ) ≠ 0)
      isEquivalent_theta10_zero_resToImagAxis
      (isEquivalent_theta01_resToImagAxis a)
      (isEquivalent_theta00_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)).neg
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
    rw [imag_cos_exp_quotient_eval ht _]
  have hrem : resToImagAxis (fun τ ↦ Complex.I * (cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.theta11 (a * (τ : ℂ)))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ -((-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.cos (a * π))) := by
    rw [resToImagAxis_const_mul, resToImagAxis_mul]
    have hb : (fun t : ℝ ↦ Complex.I *
        (resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4)) t *
          resToImagAxis (fun τ ↦ τ.theta11 (a * (τ : ℂ))) t)) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
      refine (isBigO_const_mul_self Complex.I _ _).trans ?_
      simpa only [one_mul] using isBigO_q_neg_eighth_resToImagAxis.mul
        (isBigO_of_isEquivalent_imag_rpow_neg_half_exp (isEquivalent_theta11_resToImagAxis a))
    refine hb.trans_isLittleO
      ((isLittleO_rpow_neg_half_exp_resToImagAxis_rpow_neg_one_exp hcos).neg_right.congr'
        EventuallyEq.rfl ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $g_3(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1513):
$g_3(\tau, a\tau) \sim -\frac{1}{2}(-i\tau)^{-1}\tan(a\pi)$. -/
theorem isEquivalent_wakimotoG3_resToImagAxis {a : ℂ}
    (hcos : Complex.cos (a * π) ≠ 0) (hsin : Complex.sin (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoG3 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -(1 / 2) * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.tan (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoG3 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta00 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta10 0 *
          (τ.theta10 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) / τ.theta01 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_half_tau hcos, self_mem_nhdsWithin] with
      t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoG3_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta10 0 *
        (τ.theta10 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) /
          τ.theta01 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -(1 / 2) * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.tan (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (neg_ne_zero.mpr Complex.I_ne_zero)
      isEquivalent_theta10_zero_resToImagAxis
      (isEquivalent_theta10_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
      (isEquivalent_theta01_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht, Complex.tan_eq_sin_div_cos]
    exact imag_cos_quotient_eval ht hcos
  have hrem :
      resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.theta00 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        -(1 / 2) * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * Complex.tan (a * π)) := by
    rw [resToImagAxis_mul (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4))]
    have hb : (fun t : ℝ ↦ resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4)) t *
        resToImagAxis (fun τ ↦ τ.theta00 (a * (τ : ℂ))) t) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
      simpa only [one_mul] using isBigO_q_neg_eighth_resToImagAxis.mul
        (isBigO_of_isEquivalent_imag_rpow_neg_half (isEquivalent_theta00_resToImagAxis a))
    have hc : -(1 / 2 : ℂ) * Complex.tan (a * π) ≠ 0 := by
      rw [Complex.tan_eq_sin_div_cos]; exact mul_ne_zero (by norm_num) (div_ne_zero hsin hcos)
    exact isLittleO_of_isBigO_rpow_neg_half_resToImagAxis_rpow_neg_one hc hb
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $g_4(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1516):
$g_4(\tau, a\tau) \sim (-i\tau)^{-1} e^{-\pi i / (4\tau)} \sin(a\pi)$. -/
theorem isEquivalent_wakimotoG4_resToImagAxis {a : ℂ} (hsin : Complex.sin (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoG4 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.sin (a * π)) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoG4 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4) * τ.theta01 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta10 0 *
          (τ.theta11 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) / τ.theta00 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_one_add_tau_div_two a, self_mem_nhdsWithin] with
      t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoG4_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta10 0 *
        (τ.theta11 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) /
          τ.theta00 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.sin (a * π)) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) Complex.I_ne_zero
      isEquivalent_theta10_zero_resToImagAxis
      (isEquivalent_theta11_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)
      (isEquivalent_theta00_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      imag_sin_exp_quotient_eval ht (Complex.sin (a * π))
  have hrem :
      resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4) *
        τ.theta01 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        cexp (-π * Complex.I / (4 * (τ : ℂ))) * Complex.sin (a * π)) := by
    rw [resToImagAxis_mul (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4))]
    have hb : (fun t : ℝ ↦ resToImagAxis (fun τ ↦ cexp (-π * Complex.I * (τ : ℂ) / 4)) t *
        resToImagAxis (fun τ ↦ τ.theta01 (a * (τ : ℂ))) t) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
      simpa only [one_mul] using isBigO_q_neg_eighth_resToImagAxis.mul
        (isBigO_of_isEquivalent_imag_rpow_neg_half_exp (isEquivalent_theta01_resToImagAxis a))
    exact hb.trans_isLittleO (isLittleO_rpow_neg_half_exp_resToImagAxis_rpow_neg_one_exp hsin)
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-! ### 5. Small-$\tau$ Asymptotics of $h_1, \dots, h_4$ (Proposition 4.2) -/

/-- Small-$\tau$ asymptotics of $h_1(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1522):
$h_1(\tau, a\tau) \sim (-i\tau)^{-1} \cdot \frac{1}{2\sin(a\pi)}$. -/
theorem isEquivalent_wakimotoH1_resToImagAxis {a : ℂ} (hsin : Complex.sin (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoH1 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * (1 / (2 * Complex.sin (a * π)))) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoH1 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * τ.theta01 (a * (τ : ℂ))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta01 0 *
          (τ.theta10 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) / τ.theta11 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_zero hsin, self_mem_nhdsWithin] with t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoH1_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta01 0 *
        (τ.theta10 (a * (τ : ℂ)) * τ.theta00 (a * (τ : ℂ)) /
          τ.theta11 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * (1 / (2 * Complex.sin (a * π)))) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (neg_ne_zero.mpr Complex.I_ne_zero)
      isEquivalent_theta01_zero_resToImagAxis
      (isEquivalent_theta10_resToImagAxis a)
      (isEquivalent_theta00_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
    have h1 := imag_sin_quotient_eval (c := 1) ht hsin
    rw [show 1 / 2 * -Complex.I *
        (2 * (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
          cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) *
          ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) /
            (-2 * Complex.I * Complex.sin (a * π) *
              (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
              cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))))) =
        1 / 2 * -Complex.I *
          ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            (2 * 1 *
                (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
                cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ))) *
                (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) /
              (-2 * Complex.I * Complex.sin (a * π) *
                (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ)) *
                cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))))) by
      ring, h1]; ring
  have hrem : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta01 (a * (τ : ℂ))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * (1 / (2 * Complex.sin (a * π)))) := by
    have hb : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta01 (a * (τ : ℂ))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
      rw [resToImagAxis_const_mul]
      simpa using (isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans
        (isBigO_of_isEquivalent_imag_rpow_neg_half_exp (isEquivalent_theta01_resToImagAxis a))
    have hc : 1 / (2 * Complex.sin (a * π)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero two_ne_zero hsin)
    refine (hb.trans isBigO_rpow_neg_half_exp_le_rpow_neg_half).trans_isLittleO
      ((isLittleO_rpow_neg_half_resToImagAxis_rpow_neg_one hc).congr' EventuallyEq.rfl ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]; ring
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $h_2(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1525):
$h_2(\tau, a\tau) \sim (-i\tau)^{-1} \cdot \frac{1}{2\cos(a\pi)}$. -/
theorem isEquivalent_wakimotoH2_resToImagAxis {a : ℂ} (hcos : Complex.cos (a * π) ≠ 0) :
    resToImagAxis (fun τ ↦ wakimotoH2 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * (1 / (2 * Complex.cos (a * π)))) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoH2 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ -(1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ))))) +
        resToImagAxis (fun τ ↦ 1 / 2 * (τ.theta01 0 *
          (τ.theta00 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) / τ.theta01 (a * (τ : ℂ))))) := by
    filter_upwards [eventually_notMem_imag_lattice_half_tau hcos, self_mem_nhdsWithin] with
      t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoH2_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * (τ.theta01 0 *
        (τ.theta00 (a * (τ : ℂ)) * τ.theta10 (a * (τ : ℂ)) /
          τ.theta01 (a * (τ : ℂ))))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * (1 / (2 * Complex.cos (a * π)))) := by
    have hq := isEquivalent_resToImagAxis_const_mul_triple_div (by norm_num : (1 / 2 : ℂ) ≠ 0)
      isEquivalent_theta01_zero_resToImagAxis
      (isEquivalent_theta00_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)
      (isEquivalent_theta01_resToImagAxis a)
    refine hq.trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]
    set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
    set E := cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))
    set Binv := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)
    have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
    field_simp [hcos, hB0, Complex.exp_ne_zero E]
    rw [show B ^ 2 = Binv by rw [sq]; exact neg_I_mul_cpow_neg_half_sq _,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hrem :
      resToImagAxis (fun τ ↦ -(1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ))))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦
        (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) * (1 / (2 * Complex.cos (a * π)))) := by
    have hb :
        resToImagAxis (fun τ ↦ -(1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ))))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-π / (4 * t))) := by
      rw [resToImagAxis_neg (fun τ ↦ 1 / 2 * (Complex.I * τ.theta11 (a * (τ : ℂ)))),
        resToImagAxis_const_mul, resToImagAxis_const_mul]
      refine IsBigO.neg_left ?_
      refine (isBigO_const_mul_self (1 / 2 : ℂ) _ _).trans ?_
      simpa using (isBigO_const_mul_self Complex.I _ _).trans
        (isBigO_of_isEquivalent_imag_rpow_neg_half_exp (isEquivalent_theta11_resToImagAxis a))
    have hc : 1 / (2 * Complex.cos (a * π)) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero two_ne_zero hcos)
    refine (hb.trans isBigO_rpow_neg_half_exp_le_rpow_neg_half).trans_isLittleO
      ((isLittleO_rpow_neg_half_resToImagAxis_rpow_neg_one hc).congr' EventuallyEq.rfl ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [resToImagAxis_of_pos _ ht]; ring
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $h_3(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1528):
$h_3(\tau, a\tau) \sim \frac{1}{2}(-i\tau)^{-1/2}$ for all $a \in \mathbb{C}$. -/
theorem isEquivalent_wakimotoH3_resToImagAxis (a : ℂ) :
    resToImagAxis (fun τ ↦ wakimotoH3 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoH3 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta01 0 *
        (τ.theta11 (a * (τ : ℂ)) * τ.theta01 (a * (τ : ℂ)) / τ.theta10 (a * (τ : ℂ))))) +
      resToImagAxis (fun τ ↦ 1 / 2 * τ.theta00 (a * (τ : ℂ))) := by
    filter_upwards [eventually_notMem_imag_lattice_half a, self_mem_nhdsWithin] with t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoH3_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta00 (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) :=
    isEquivalent_resToImagAxis_const_mul (by norm_num) (isEquivalent_theta00_resToImagAxis a)
  have hrem : resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta01 0 *
        (τ.theta11 (a * (τ : ℂ)) * τ.theta01 (a * (τ : ℂ)) /
          τ.theta10 (a * (τ : ℂ))))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) Complex.I_ne_zero
      isEquivalent_theta01_zero_resToImagAxis
      (isEquivalent_theta11_resToImagAxis a)
      (isEquivalent_theta01_resToImagAxis a)
      (isEquivalent_theta10_resToImagAxis a)
    have hb : resToImagAxis (fun τ ↦ 1 / 2 * (Complex.I * τ.theta01 0 *
        (τ.theta11 (a * (τ : ℂ)) * τ.theta01 (a * (τ : ℂ)) /
          τ.theta10 (a * (τ : ℂ))))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-1 : ℝ) * Real.exp (-3 * π / (4 * t))) := by
      refine hq.isBigO.trans (IsBigO.of_bound
        ‖(4 * Complex.sin (a * π) * Complex.cos (a * π) : ℂ)‖ ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [resToImagAxis_of_pos _ ht]
      set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
      set E := cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))
      have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
      have hsim : (1 / 2 * Complex.I) * ((2 * B * E) *
          ((-2 * Complex.I * Complex.sin (a * π) * B * E) *
            (2 * Complex.cos (a * π) * B * E) / B)) =
          (4 * Complex.sin (a * π) * Complex.cos (a * π)) * ((B * B) * (E * E * E)) := by
        field_simp [hB0]; ring_nf; rw [Complex.I_sq]; ring
      rw [hsim, norm_mul (4 * Complex.sin (a * π) * Complex.cos (a * π)),
        show B * B = (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) from
          neg_I_mul_cpow_neg_half_sq _,
        norm_mul ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)),
        show (-1 : ℂ) = (((-1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_imag_cpow_eq ht (-1 : ℝ),
        show E * E * E = E ^ 3 by ring, norm_pow, norm_imag_exp_quarter_eq ht,
        ← Real.exp_nat_mul,
        show (3 : ℕ) * (-π / (4 * t)) = -3 * π / (4 * t) by push_cast; ring,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    exact hb.trans_isLittleO isLittleO_rpow_neg_one_exp_three_resToImagAxis_rpow_neg_half
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-- Small-$\tau$ asymptotics of $h_4(\tau, a\tau)$ as $\tau = it \downarrow 0$
(Proposition 4.2, line 1531):
$h_4(\tau, a\tau) \sim \frac{1}{2}(-i\tau)^{-1/2}$ for all $a \in \mathbb{C}$. -/
theorem isEquivalent_wakimotoH4_resToImagAxis (a : ℂ) :
    resToImagAxis (fun τ ↦ wakimotoH4 τ (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  have hev : resToImagAxis (fun τ ↦ wakimotoH4 τ (a * (τ : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta01 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) / τ.theta00 (a * (τ : ℂ))))) +
      resToImagAxis (fun τ ↦ 1 / 2 * τ.theta10 (a * (τ : ℂ))) := by
    filter_upwards [eventually_notMem_imag_lattice_one_add_tau_div_two a, self_mem_nhdsWithin] with
      t hlat ht
    rw [Pi.add_apply, resToImagAxis_of_pos _ ht, resToImagAxis_of_pos _ ht,
      resToImagAxis_of_pos _ ht, wakimotoH4_eq_theta _ (hlat ht)]
    ring
  have hlead : resToImagAxis (fun τ ↦ 1 / 2 * τ.theta10 (a * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) :=
    isEquivalent_resToImagAxis_const_mul (by norm_num) (isEquivalent_theta10_resToImagAxis a)
  have hrem : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta01 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) /
          τ.theta00 (a * (τ : ℂ))))) =o[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
    have hq := isEquivalent_resToImagAxis_const_mul₂_triple_div
      (by norm_num : (1 / 2 : ℂ) ≠ 0) (neg_ne_zero.mpr Complex.I_ne_zero)
      isEquivalent_theta01_zero_resToImagAxis
      (isEquivalent_theta01_resToImagAxis a)
      (isEquivalent_theta11_resToImagAxis a)
      (isEquivalent_theta00_resToImagAxis a)
    have hb : resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * τ.theta01 0 *
        (τ.theta01 (a * (τ : ℂ)) * τ.theta11 (a * (τ : ℂ)) /
          τ.theta00 (a * (τ : ℂ))))) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ (-1 : ℝ) * Real.exp (-3 * π / (4 * t))) := by
      refine hq.isBigO.trans (IsBigO.of_bound
        ‖(-4 * Complex.sin (a * π) * Complex.cos (a * π) : ℂ)‖ ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [resToImagAxis_of_pos _ ht]
      set B := (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-(1 / 2 : ℂ))
      set E := cexp (-π * Complex.I / (4 * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)))
      have hB0 : B ≠ 0 := imag_neg_I_cpow_neg_half_ne_zero ht
      have hsim : (1 / 2 * -Complex.I) * ((2 * B * E) *
          ((2 * Complex.cos (a * π) * B * E) *
            (-2 * Complex.I * Complex.sin (a * π) * B * E) / B)) =
          (-4 * Complex.sin (a * π) * Complex.cos (a * π)) * ((B * B) * (E * E * E)) := by
        field_simp [hB0]; ring_nf; rw [Complex.I_sq]; ring
      rw [hsim, norm_mul (-4 * Complex.sin (a * π) * Complex.cos (a * π)),
        show B * B = (-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ) from
          neg_I_mul_cpow_neg_half_sq _,
        norm_mul ((-Complex.I * ((⟨Complex.I * t, by simpa using ht⟩ : ℍ) : ℂ)) ^ (-1 : ℂ)),
        show (-1 : ℂ) = (((-1 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        norm_imag_cpow_eq ht (-1 : ℝ),
        show E * E * E = E ^ 3 by ring, norm_pow, norm_imag_exp_quarter_eq ht,
        ← Real.exp_nat_mul,
        show (3 : ℕ) * (-π / (4 * t)) = -3 * π / (4 * t) by push_cast; ring,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
    exact hb.trans_isLittleO isLittleO_rpow_neg_one_exp_three_resToImagAxis_rpow_neg_half
  exact hev.trans_isEquivalent (hrem.add_isEquivalent hlead)

/-! ### 6. Concrete Gaussian Non-Vacuity Witness at $(\tau, z, a) = (i, 1/3, 1/3)$ -/

private lemma notMem_I_lattice_of_re_unit {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    w ∉ UpperHalfPlane.I.periodPair.lattice := by
  intro hmem
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hab
  have hre : w.re = (b : ℝ) := by
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im] using
      (congrArg Complex.re hab).symm
  rw [hre] at h0 h1
  have hb0 : (0 : ℤ) < b := by exact_mod_cast h0
  have hb1 : b < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Concrete non-vacuity witness instantiating representative modular $S$- and $T$-transformations
at $(\tau, z) = (i, 1/3)$ and small-$\tau$ asymptotics ($f_1, h_3$) at $a = 1/3$. -/
theorem wakimoto_modular_asymptotics_I_witness :
    wakimotoF1 (ModularGroup.S • UpperHalfPlane.I) ((1 / 3 : ℂ) / (UpperHalfPlane.I : ℂ)) =
      cexp (π * Complex.I * (1 / 3 : ℂ) ^ 2 / (UpperHalfPlane.I : ℂ)) *
        ((UpperHalfPlane.I : ℂ) * wakimotoF1 UpperHalfPlane.I (1 / 3) -
          1 / 2 * (UpperHalfPlane.I : ℂ) * UpperHalfPlane.I.theta00 (1 / 3) +
          1 / 2 * (-Complex.I * (UpperHalfPlane.I : ℂ)) ^ (1 / 2 : ℂ) *
            UpperHalfPlane.I.theta00 (1 / 3)) ∧
    wakimotoF1 (ModularGroup.T • UpperHalfPlane.I) (1 / 3) =
      wakimotoH1 UpperHalfPlane.I (1 / 3) ∧
    resToImagAxis (fun τ ↦ wakimotoF1 τ ((1 / 3 : ℂ) * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-1 : ℂ) *
        Complex.cot ((1 / 3 : ℂ) * π)) ∧
    resToImagAxis (fun τ ↦ wakimotoH3 τ ((1 / 3 : ℂ) * (τ : ℂ))) ~[𝓝[>] (0 : ℝ)]
      resToImagAxis (fun τ ↦ 1 / 2 * (-Complex.I * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by
  have hz0 : (1 / 3 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice :=
    notMem_I_lattice_of_re_unit (by norm_num) (by norm_num)
  have hsin : Complex.sin ((1 / 3 : ℂ) * π) ≠ 0 := by
    rw [show (1 / 3 : ℂ) * π = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
      Complex.ofReal_ne_zero]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hcos : Complex.cos ((1 / 3 : ℂ) * π) ≠ 0 := by
    rw [show (1 / 3 : ℂ) * π = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
      Complex.ofReal_ne_zero]
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  exact ⟨wakimotoF1_S UpperHalfPlane.I hz0,
    wakimotoF1_T UpperHalfPlane.I (1 / 3),
    isEquivalent_wakimotoF1_resToImagAxis hsin hcos,
    isEquivalent_wakimotoH3_resToImagAxis (1 / 3)⟩

end Papers.arxiv_2305_08618

end
