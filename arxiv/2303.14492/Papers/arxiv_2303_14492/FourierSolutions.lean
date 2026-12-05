module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_14492.BernoulliFourier
public import Papers.arxiv_2303_14492.FourierSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Fourier-Series Solutions of the Raabe Functional Equation

This module characterizes the real $1$-periodic Fourier-expandable solutions of the Raabe
functional equation $(\mathbb{E}_{n, a})$ (`Theorem \ref{t5}`) and of the simultaneous system
$(\mathbb{E}_{n, a})$ for all $a \ge 2$ (`Corollary \ref{coll2}`), both globally on $\mathbb{R}$
and on $\mathbb{R} \setminus \mathbb{Z}$ / $\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$ for
singular $n = 1$ series, following `arXiv:2303.14492v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.hasTrigFourierExpansionOn_satisfiesRaabe_coeff`,
  `Papers.arxiv_2303_14492.hasTrigFourierExpansionOn_satisfiesRaabeOn_coeff`: Fourier-coefficient
  recurrence $a_0 = 0$, $A_{a k} = A_k / a^n$, $B_{a k} = B_k / a^n$ for solutions of
  $(\mathbb{E}_{n, a})$.
- `Papers.arxiv_2303_14492.fourier_satisfiesRaabe_iff`,
  `Papers.arxiv_2303_14492.fourier_satisfiesRaabeOn_iff`: characterization (`Theorem \ref{t5}`)
  of real $1$-periodic Fourier-expandable solutions of $(\mathbb{E}_{n, a})$ ($n \ge 1$, $a \ge 2$)
  via $a$-invariant coefficient sequences $u_{a k} = u_k$, $v_{a k} = v_k$.
- `Papers.arxiv_2303_14492.fourier_satisfiesRaabe_all_iff`,
  `Papers.arxiv_2303_14492.fourier_satisfiesRaabe_all_iff_bernoulli`,
  `Papers.arxiv_2303_14492.fourier_satisfiesRaabeOn_all_iff`,
  `Papers.arxiv_2303_14492.fourier_satisfiesRaabeOn_all_iff_bernoulli`: characterization
  (`Corollary \ref{coll2}`) of real $1$-periodic Fourier-expandable functions solving
  $(\mathbb{E}_{n, a})$ for all $a \ge 2$, in both $(\alpha, \beta)$ cosine/sine form and
  $\lambda B_n + \mu \overline{B}_n$ form.

## Source correspondence

- Theorem `\ref{t5}` (`main.tex:408-474`): `fourier_satisfiesRaabe_iff`,
  `fourier_satisfiesRaabeOn_iff`.
- Corollary `\ref{coll2}` (`main.tex:501-531`): `fourier_satisfiesRaabe_all_iff`,
  `fourier_satisfiesRaabe_all_iff_bernoulli`, `fourier_satisfiesRaabeOn_all_iff`,
  `fourier_satisfiesRaabeOn_all_iff_bernoulli`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2303_14492

/-! ### Roots-of-Unity Cancellation and Partial-Sum Scaling Identity -/

private lemma sum_roots_of_unity_exp {a : ℕ} (ha : 1 ≤ a) (m : ℤ) :
    ∑ j ∈ Finset.range a,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * (j : ℝ) / (a : ℝ))) =
      if (a : ℤ) ∣ m then (a : ℂ) else 0 := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haC_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) / (a : ℝ)))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * (j : ℝ) / (a : ℝ))) = ζ ^ j := by
    intro j; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_int_mul_two_pi_mul_I q]
      congr 1
      push_cast
      field_simp [haC_ne]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      rcases hζ1 with ⟨q, hq⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : (((m : ℝ) / (a : ℝ) : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2piI
        simpa [mul_comm, mul_left_comm, mul_assoc] using hq
      have hreal : (m : ℝ) / (a : ℝ) = (q : ℝ) := Complex.ofReal_injective hq'
      have hint : m = (a : ℤ) * q := by
        have hmul : (m : ℝ) = ((a : ℤ) * q : ℤ) := by
          push_cast; field_simp [ha_ne] at hreal; linarith
        exact Int.cast_injective hmul
      exact hdiv ⟨q, hint⟩
    rw [geom_sum_eq hζ_ne]
    have hζa : ζ ^ a = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I m]
      congr 1
      field_simp [haC_ne]
    rw [hζa, sub_self, zero_div]

private lemma sum_roots_of_unity_exp_mul {a : ℕ} (ha : 1 ≤ a) (m : ℤ) (x : ℝ) :
    ∑ j ∈ Finset.range a,
      ((Real.cos (2 * Real.pi * (m : ℝ) * (x + (j : ℝ) / (a : ℝ))) : ℂ) +
        (Real.sin (2 * Real.pi * (m : ℝ) * (x + (j : ℝ) / (a : ℝ))) : ℂ) * Complex.I) =
      Complex.exp ((2 * Real.pi * (m : ℝ) * x : ℝ) * Complex.I) *
        (if (a : ℤ) ∣ m then (a : ℂ) else 0) := by
  have hterm : ∀ j : ℕ,
      (Real.cos (2 * Real.pi * (m : ℝ) * (x + (j : ℝ) / (a : ℝ))) : ℂ) +
        (Real.sin (2 * Real.pi * (m : ℝ) * (x + (j : ℝ) / (a : ℝ))) : ℂ) * Complex.I =
        Complex.exp ((2 * Real.pi * (m : ℝ) * x : ℝ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * (j : ℝ) / (a : ℝ))) := by
    intro j; rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_roots_of_unity_exp ha m]

private lemma sum_roots_of_unity_cos {a : ℕ} (ha : 1 ≤ a) (m : ℤ) (x : ℝ) :
    ∑ j ∈ Finset.range a, Real.cos (2 * Real.pi * (m : ℝ) * (x + (j : ℝ) / (a : ℝ))) =
      if (a : ℤ) ∣ m then (a : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * x) else 0 := by
  have hre := congrArg Complex.re (sum_roots_of_unity_exp_mul ha m x)
  simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at hre
  rw [hre]
  split_ifs with hdiv
  · rw [Complex.exp_ofReal_mul_I_re]; simp [mul_comm]
  · simp

private lemma sum_roots_of_unity_sin {a : ℕ} (ha : 1 ≤ a) (m : ℤ) (x : ℝ) :
    ∑ j ∈ Finset.range a, Real.sin (2 * Real.pi * (m : ℝ) * (x + (j : ℝ) / (a : ℝ))) =
      if (a : ℤ) ∣ m then (a : ℝ) * Real.sin (2 * Real.pi * (m : ℝ) * x) else 0 := by
  have him := congrArg Complex.im (sum_roots_of_unity_exp_mul ha m x)
  simp only [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at him
  rw [him]
  split_ifs with hdiv
  · rw [Complex.exp_ofReal_mul_I_im]; simp [mul_comm]
  · simp

private lemma raabe_partialSum_identity {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (u v : ℕ → ℝ)
    (N : ℕ) (hu : ∀ k : ℕ, 1 ≤ k → k ≤ N → u (a * k) = u k)
    (hv : ∀ k : ℕ, 1 ≤ k → k ≤ N → v (a * k) = v k) (x : ℝ) :
    (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a,
      (∑ k ∈ Finset.Icc 1 (a * N),
        (u k * (Real.cos (2 * Real.pi * (k : ℝ) * (x + (j : ℝ) / (a : ℝ))) / (k : ℝ) ^ n) +
         v k * (Real.sin (2 * Real.pi * (k : ℝ) * (x + (j : ℝ) / (a : ℝ))) / (k : ℝ) ^ n))) =
    ∑ l ∈ Finset.Icc 1 N,
      (u l * (Real.cos (2 * Real.pi * (l : ℝ) * ((a : ℝ) * x)) / (l : ℝ) ^ n) +
       v l * (Real.sin (2 * Real.pi * (l : ℝ) * ((a : ℝ) * x)) / (l : ℝ) ^ n)) := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzpow : (a : ℝ) ^ ((n : ℤ) - 1) = (a : ℝ) ^ (n - 1) := by
    have hz : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]
  rw [hzpow, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc 1 (a * N),
      ∑ j ∈ Finset.range a,
        (u k * (Real.cos (2 * Real.pi * (k : ℝ) * (x + (j : ℝ) / (a : ℝ))) / (k : ℝ) ^ n) +
         v k * (Real.sin (2 * Real.pi * (k : ℝ) * (x + (j : ℝ) / (a : ℝ))) / (k : ℝ) ^ n)) =
      if a ∣ k then
        (a : ℝ) * (u k * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
          v k * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n))
      else 0 := by
    intro k _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_c : ∑ j ∈ Finset.range a,
        Real.cos (2 * Real.pi * (k : ℝ) * (x + (j : ℝ) / (a : ℝ))) / (k : ℝ) ^ n =
        (if a ∣ k then (a : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * x) else 0) / (k : ℝ) ^ n := by
      rw [← Finset.sum_div]
      have hc := sum_roots_of_unity_cos ha (k : ℤ) x
      have hdiv_eq : ((a : ℤ) ∣ (k : ℤ)) ↔ a ∣ k := Int.ofNat_dvd
      simp only [Int.cast_natCast, hdiv_eq] at hc; rw [hc]
    have hsum_s : ∑ j ∈ Finset.range a,
        Real.sin (2 * Real.pi * (k : ℝ) * (x + (j : ℝ) / (a : ℝ))) / (k : ℝ) ^ n =
        (if a ∣ k then (a : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * x) else 0) / (k : ℝ) ^ n := by
      rw [← Finset.sum_div]
      have hs := sum_roots_of_unity_sin ha (k : ℤ) x
      have hdiv_eq : ((a : ℤ) ∣ (k : ℤ)) ↔ a ∣ k := Int.ofNat_dvd
      simp only [Int.cast_natCast, hdiv_eq] at hs; rw [hs]
    rw [hsum_c, hsum_s]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hbij : Finset.filter (fun k ↦ a ∣ k) (Finset.Icc 1 (a * N)) =
      Finset.image (fun l ↦ a * l) (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, ⟨l, rfl⟩⟩; exact ⟨l, ⟨by nlinarith, by nlinarith⟩, rfl⟩
    · rintro ⟨l, ⟨hl1, hlN⟩, rfl⟩; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨l, rfl⟩⟩
  rw [hbij, Finset.sum_image (fun l₁ _ l₂ _ h ↦ Nat.mul_left_cancel (by omega) h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [hu l hl.1 hl.2, hv l hl.1 hl.2]
  have hpow_eq : (a : ℝ) ^ (n - 1) * (a : ℝ) = (a : ℝ) ^ n := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have hcast : ((a * l : ℕ) : ℝ) = (a : ℝ) * (l : ℝ) := Nat.cast_mul a l
  rw [hcast, mul_pow, show 2 * Real.pi * ((a : ℝ) * (l : ℝ)) * x =
    2 * Real.pi * (l : ℝ) * ((a : ℝ) * x) by ring]
  have ha_pow_ne : (a : ℝ) ^ n ≠ 0 := pow_ne_zero n ha_ne
  have hl_pow_ne : (l : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  rw [← mul_assoc, hpow_eq]
  field_simp [ha_pow_ne, hl_pow_ne]

/-! ### Periodicity Integral Lemmas and Coefficient Recurrence -/

private lemma periodic_integral_comp_nat_mul {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_int : IntervalIntegrable g volume 0 1) {a : ℕ} (ha : 1 ≤ a) :
    ∫ t in (0 : ℝ)..1, g ((a : ℝ) * t) = ∫ t in (0 : ℝ)..1, g t := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscale : (a : ℝ) * ∫ t in (0 : ℝ)..1, g ((a : ℝ) * t) =
      ∫ u in (0 : ℝ)..(a : ℝ), g u := by
    simpa [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left g (a := 0) (b := 1) (a : ℝ))
  have hsum_int : ∀ m : ℕ, ∫ u in (0 : ℝ)..(m : ℝ), g u = (m : ℝ) * ∫ t in (0 : ℝ)..1, g t := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : IntervalIntegrable g volume 0 (m : ℝ) :=
        hg_per.intervalIntegrable₀ one_ne_zero hg_int 0 (m : ℝ)
      have hm2 : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        hg_per.intervalIntegrable₀ one_ne_zero hg_int (m : ℝ) ((m + 1 : ℕ) : ℝ)
      rw [← intervalIntegral.integral_add_adjacent_intervals hm1 hm2, ih]
      have hstep : ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), g u = ∫ t in (0 : ℝ)..1, g t := by
        have hshift := hg_per.intervalIntegral_add_eq (m : ℝ) 0
        have h1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have h0 : (0 : ℝ) + 1 = 1 := zero_add 1
        rw [h1, h0] at hshift
        exact hshift
      rw [hstep]; push_cast; ring
  rw [hsum_int a] at hscale
  exact mul_left_cancel₀ ha_ne hscale

private lemma periodic_integral_comp_add_div {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (j a : ℕ) :
    ∫ t in (0 : ℝ)..1, g (t + (j : ℝ) / (a : ℝ)) = ∫ t in (0 : ℝ)..1, g t := by
  have hshift := hg_per.intervalIntegral_add_eq ((j : ℝ) / (a : ℝ)) 0
  rw [zero_add, add_comm ((j : ℝ) / (a : ℝ)) 1] at hshift
  have hcongr : ∫ t in ((j : ℝ) / (a : ℝ))..(1 + (j : ℝ) / (a : ℝ)), g t =
      ∫ t in (0 : ℝ)..1, g (t + (j : ℝ) / (a : ℝ)) := by
    simp [add_comm]
  rw [← hcongr, hshift]

private lemma periodic_intervalIntegrable_comp_add_div {g : ℝ → ℝ}
    (hg_per : Function.Periodic g 1) (hg_int : IntervalIntegrable g volume 0 1) (j a : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ g (t + (j : ℝ) / (a : ℝ))) volume 0 1 := by
  have h0 := hg_per.intervalIntegrable₀ one_ne_zero hg_int
    ((j : ℝ) / (a : ℝ)) (1 + (j : ℝ) / (a : ℝ))
  have h1 := h0.comp_add_right ((j : ℝ) / (a : ℝ))
  simpa using h1

private lemma fourier_coeff_of_satisfiesRaabe_trig {n a k : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f φ : ℝ → ℝ} (hf_per : Function.Periodic f 1) (hf_int : IntervalIntegrable f volume 0 1)
    (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ 1)
    (hr_ae : ∀ᵐ t ∂volume, f ((a : ℝ) * t) =
      (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ))) :
    ∫ t in (0 : ℝ)..1, f t * φ (((a * k : ℕ) : ℝ) * t) =
      (∫ t in (0 : ℝ)..1, f t * φ ((k : ℝ) * t)) / (a : ℝ) ^ n := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_pow_ne : (a : ℝ) ^ n ≠ 0 := pow_ne_zero n ha_ne
  have hzpow : (a : ℝ) ^ ((n : ℤ) - 1) = (a : ℝ) ^ (n - 1) := by
    have hz : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]
  have hpow_eq : (a : ℝ) ^ (n - 1) * (a : ℝ) = (a : ℝ) ^ n := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  let g : ℝ → ℝ := fun t ↦ f t * φ ((k : ℝ) * t)
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    dsimp [g]; rw [hf_per t, show (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) * 1 by ring,
      hφ_per.nat_mul k]
  have hg_int : IntervalIntegrable g volume 0 1 :=
    hf_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hlhs : ∫ t in (0 : ℝ)..1, f ((a : ℝ) * t) * φ (((a * k : ℕ) : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, g t := by
    have heq : (fun t : ℝ ↦ f ((a : ℝ) * t) * φ (((a * k : ℕ) : ℝ) * t)) =
        fun t : ℝ ↦ g ((a : ℝ) * t) := by
      ext t; dsimp [g]; congr 2; push_cast; ring
    rw [heq, periodic_integral_comp_nat_mul hg_per hg_int (by omega)]
  let h : ℝ → ℝ := fun t ↦ f t * φ (((a * k : ℕ) : ℝ) * t)
  have hh_per : Function.Periodic h 1 := fun t ↦ by
    dsimp [h]; rw [hf_per t, show ((a * k : ℕ) : ℝ) * (t + 1) =
      ((a * k : ℕ) : ℝ) * t + ((a * k : ℕ) : ℝ) * 1 by ring,
      hφ_per.nat_mul (a * k)]
  have hh_int : IntervalIntegrable h volume 0 1 :=
    hf_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hrhs : ∫ t in (0 : ℝ)..1,
      ((a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ))) *
        φ (((a * k : ℕ) : ℝ) * t) =
      (a : ℝ) ^ n * ∫ t in (0 : ℝ)..1, h t := by
    have hrewrite : (fun t : ℝ ↦
        ((a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ))) *
          φ (((a * k : ℕ) : ℝ) * t)) =
        fun t : ℝ ↦ (a : ℝ) ^ (n - 1) * ∑ j ∈ Finset.range a, h (t + (j : ℝ) / (a : ℝ)) := by
      ext t; rw [hzpow, mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [h]; congr 1
      have harg : ((a * k : ℕ) : ℝ) * (t + (j : ℝ) / (a : ℝ)) =
          ((a * k : ℕ) : ℝ) * t + ((k * j : ℕ) : ℝ) * 1 := by
        push_cast; field_simp [ha_ne]
      rw [harg, hφ_per.nat_mul (k * j)]
    rw [hrewrite, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun j _ ↦
        periodic_intervalIntegrable_comp_add_div hh_per hh_int j a)]
    simp_rw [periodic_integral_comp_add_div hh_per]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hpow_eq]
  have heq : ∫ t in (0 : ℝ)..1, f ((a : ℝ) * t) * φ (((a * k : ℕ) : ℝ) * t) =
      ∫ t in (0 : ℝ)..1,
        ((a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ))) *
          φ (((a * k : ℕ) : ℝ) * t) :=
    intervalIntegral.integral_congr_ae (hr_ae.mono fun t ht _ ↦ by rw [ht])
  rw [hlhs, hrhs] at heq
  dsimp [g, h] at heq
  rw [eq_div_iff ha_pow_ne, mul_comm]
  exact heq.symm

private lemma fourier_coeff_of_satisfiesRaabe_ae {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) (hf_int : IntervalIntegrable f volume 0 1)
    (hr_ae : ∀ᵐ t ∂volume, f ((a : ℝ) * t) =
      (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ))) :
    (∫ t in (0 : ℝ)..1, f t = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * ((a * k : ℕ) : ℝ) * t) =
        (∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (k : ℝ) * t)) / (a : ℝ) ^ n) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * ((a * k : ℕ) : ℝ) * t) =
        (∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * (k : ℝ) * t)) / (a : ℝ) ^ n) := by
  have hzpow : (a : ℝ) ^ ((n : ℤ) - 1) = (a : ℝ) ^ (n - 1) := by
    have hz : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]
  have hpow_eq : (a : ℝ) ^ (n - 1) * (a : ℝ) = (a : ℝ) ^ n := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ, mul_comm]
  have h0 : ∫ t in (0 : ℝ)..1, f t = 0 := by
    have hlhs : ∫ t in (0 : ℝ)..1, f ((a : ℝ) * t) = ∫ t in (0 : ℝ)..1, f t :=
      periodic_integral_comp_nat_mul hf_per hf_int (by omega)
    have hrhs : ∫ t in (0 : ℝ)..1,
        (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ)) =
        (a : ℝ) ^ n * ∫ t in (0 : ℝ)..1, f t := by
      simp_rw [hzpow]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun j _ ↦
          periodic_intervalIntegrable_comp_add_div hf_per hf_int j a)]
      simp_rw [periodic_integral_comp_add_div hf_per]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hpow_eq]
    have heq : ∫ t in (0 : ℝ)..1, f ((a : ℝ) * t) =
        ∫ t in (0 : ℝ)..1,
          (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ)) :=
      intervalIntegral.integral_congr_ae (hr_ae.mono fun t ht _ ↦ ht)
    rw [hlhs, hrhs] at heq
    have ha_pow_gt : (1 : ℝ) < (a : ℝ) ^ n := by
      calc (1 : ℝ) = (1 : ℝ) ^ n := (one_pow n).symm
        _ < (a : ℝ) ^ n := pow_lt_pow_left₀ (by exact_mod_cast ha) zero_le_one (by omega)
    nlinarith
  have hcos_per : Function.Periodic (fun u : ℝ ↦ Real.cos (2 * Real.pi * u)) 1 := fun u ↦ by
    dsimp only
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hsin_per : Function.Periodic (fun u : ℝ ↦ Real.sin (2 * Real.pi * u)) 1 := fun u ↦ by
    dsimp only
    rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  refine ⟨h0, fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · simpa [mul_assoc] using fourier_coeff_of_satisfiesRaabe_trig (k := k) hn ha hf_per hf_int
      (by fun_prop) hcos_per hr_ae
  · simpa [mul_assoc] using fourier_coeff_of_satisfiesRaabe_trig (k := k) hn ha hf_per hf_int
      (by fun_prop) hsin_per hr_ae

private lemma nonint_div_nat_null (a : ℕ) (ha : 1 ≤ a) :
    volume ({x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)}ᶜ) = 0 := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)}ᶜ ⊆
      Set.range (fun m : ℤ ↦ (m : ℝ) / (a : ℝ)) := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at ht
    rcases ht with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    field_simp [ha_ne]; linarith
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

private lemma fourier_coeffs_of_satisfiesRaabeOn_null {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ} {S T : Set ℝ}
    (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B) (hT_null : volume Tᶜ = 0)
    (hr : SatisfiesRaabeOn T n a f) :
    a₀ = 0 ∧ (∀ k : ℕ, 1 ≤ k → A (a * k) = A k / (a : ℝ) ^ n) ∧
      (∀ k : ℕ, 1 ≤ k → B (a * k) = B k / (a : ℝ) ^ n) := by
  rcases (hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hf_fourier with ⟨hf_int, ha₀, hA, hB, _⟩
  rw [satisfiesRaabeOn_def] at hr
  have hae : ∀ᵐ t ∂volume, f ((a : ℝ) * t) =
      (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ)) := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ f ((a : ℝ) * t) =
        (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, f (t + (j : ℝ) / (a : ℝ))} ⊆ Tᶜ :=
      fun t ht htT ↦ ht (hr t htT)
    exact measure_mono_null hsub hT_null
  have hcoeff := fourier_coeff_of_satisfiesRaabe_ae hn ha hf_per hf_int hae
  refine ⟨by rw [ha₀, hcoeff.1], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hA (a * k) (by nlinarith), hA k hk, hcoeff.2.1 k hk]
    ring
  · rw [hB (a * k) (by nlinarith), hB k hk, hcoeff.2.2 k hk]
    ring

/-- Fourier-coefficient recurrence $a_0 = 0$, $A_{a k} = A_k / a^n$, $B_{a k} = B_k / a^n$ for
any $1$-periodic Fourier-expandable solution of $(\mathbb{E}_{n, a})$ ($n \ge 1$, $a \ge 2$). -/
theorem hasTrigFourierExpansionOn_satisfiesRaabe_coeff {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ} {S : Set ℝ}
    (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B) (hr : SatisfiesRaabe ℝ n a f) :
    a₀ = 0 ∧ (∀ k : ℕ, 1 ≤ k → A (a * k) = A k / (a : ℝ) ^ n) ∧
      (∀ k : ℕ, 1 ≤ k → B (a * k) = B k / (a : ℝ) ^ n) :=
  fourier_coeffs_of_satisfiesRaabeOn_null hn ha hf_per hf_fourier (by simp) (hr.toOn Set.univ)

/-- Domain-restricted Fourier-coefficient recurrence $a_0 = 0$, $A_{a k} = A_k / a^n$,
$B_{a k} = B_k / a^n$ for solutions of $(\mathbb{E}_{n, a})$ on
$\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$. -/
theorem hasTrigFourierExpansionOn_satisfiesRaabeOn_coeff {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ} {S : Set ℝ}
    (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B)
    (hr : SatisfiesRaabeOn {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)} n a f) :
    a₀ = 0 ∧ (∀ k : ℕ, 1 ≤ k → A (a * k) = A k / (a : ℝ) ^ n) ∧
      (∀ k : ℕ, 1 ≤ k → B (a * k) = B k / (a : ℝ) ^ n) :=
  fourier_coeffs_of_satisfiesRaabeOn_null hn ha hf_per hf_fourier
    (nonint_div_nat_null a (by omega)) hr

/-! ### Theorem `\ref{t5}`: Fourier-Expandable Solutions of $(\mathbb{E}_{n, a})$ -/

private lemma satisfiesRaabe_iff_on_univ (n a : ℕ) (f : ℝ → ℝ) :
    SatisfiesRaabe ℝ n a f ↔ SatisfiesRaabeOn Set.univ n a f := by
  rw [satisfiesRaabe_def, satisfiesRaabeOn_def]
  simp

private lemma nonint_div_nat_mul_mem {a : ℕ} {x : ℝ}
    (hx : x ∈ {y : ℝ | ∀ m : ℤ, (a : ℝ) * y ≠ (m : ℝ)}) :
    (a : ℝ) * x ∈ {y : ℝ | ∀ m : ℤ, y ≠ (m : ℝ)} :=
  hx

private lemma nonint_div_nat_shift_mem {a : ℕ} (ha : 1 ≤ a) {x : ℝ}
    (hx : x ∈ {y : ℝ | ∀ m : ℤ, (a : ℝ) * y ≠ (m : ℝ)}) (j : ℕ) :
    x + (j : ℝ) / (a : ℝ) ∈ {y : ℝ | ∀ m : ℤ, y ≠ (m : ℝ)} := by
  intro m heq
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply hx ((a : ℤ) * m - (j : ℤ))
  have hmul : (a : ℝ) * (x + (j : ℝ) / (a : ℝ)) = (a : ℝ) * (m : ℝ) := by rw [heq]
  have hsimpl : (a : ℝ) * (x + (j : ℝ) / (a : ℝ)) = (a : ℝ) * x + (j : ℝ) := by
    field_simp [ha_ne]
  push_cast
  linarith

private lemma fourier_satisfiesRaabe_aux {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    {S T : Set ℝ} (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B)
    (hT_null : volume Tᶜ = 0)
    (hTS_mul : ∀ x ∈ T, (a : ℝ) * x ∈ S)
    (hTS_shift : ∀ x ∈ T, ∀ j : ℕ, x + (j : ℝ) / (a : ℝ) ∈ S) :
    SatisfiesRaabeOn T n a f ↔
      ∃ u v : ℕ → ℝ,
        (∀ k : ℕ, 1 ≤ k → u (a * k) = u k) ∧
        (∀ k : ℕ, 1 ≤ k → v (a * k) = v k) ∧
        ∀ x ∈ S, Filter.Tendsto
          (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
            (u k * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
             v k * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n)))
          Filter.atTop (nhds (f x)) := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hr
    have hcoeff := fourier_coeffs_of_satisfiesRaabeOn_null hn ha hf_per hf_fourier hT_null hr
    have hconv := ((hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hf_fourier).2.2.2.2
    refine ⟨fun k ↦ (k : ℝ) ^ n * A k, fun k ↦ (k : ℝ) ^ n * B k, ?_, ?_, ?_⟩
    · intro k hk
      dsimp only
      rw [hcoeff.2.1 k hk]
      have ha_pow_ne : (a : ℝ) ^ n ≠ 0 := pow_ne_zero n ha_ne
      push_cast; rw [mul_pow]; field_simp [ha_pow_ne]
    · intro k hk
      dsimp only
      rw [hcoeff.2.2 k hk]
      have ha_pow_ne : (a : ℝ) ^ n ≠ 0 := pow_ne_zero n ha_ne
      push_cast; rw [mul_pow]; field_simp [ha_pow_ne]
    · intro x hx
      refine (hconv x hx).congr fun N ↦ ?_
      rw [trigPartialSum_apply, hcoeff.1, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk_pow_ne : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
      field_simp [hk_pow_ne]
  · rintro ⟨u, v, hu, hv, hsum⟩
    rw [satisfiesRaabeOn_def]
    intro x hx
    let P : ℕ → ℝ → ℝ := fun N y ↦ ∑ k ∈ Finset.Icc 1 N,
      (u k * (Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ) ^ n) +
       v k * (Real.sin (2 * Real.pi * (k : ℝ) * y) / (k : ℝ) ^ n))
    have hlim_lhs : Filter.Tendsto (fun N : ℕ ↦ P N ((a : ℝ) * x))
        Filter.atTop (nhds (f ((a : ℝ) * x))) := hsum ((a : ℝ) * x) (hTS_mul x hx)
    have hlim_sum : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j ∈ Finset.range a, P (a * N) (x + (j : ℝ) / (a : ℝ)))
        Filter.atTop (nhds (∑ j ∈ Finset.range a, f (x + (j : ℝ) / (a : ℝ)))) := by
      have hind : ∀ s : Finset ℕ, Filter.Tendsto
          (fun N : ℕ ↦ ∑ j ∈ s, P (a * N) (x + (j : ℝ) / (a : ℝ)))
          Filter.atTop (nhds (∑ j ∈ s, f (x + (j : ℝ) / (a : ℝ)))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hjs ih =>
          simpa [Finset.sum_insert hjs] using
            ((hsum (x + (j : ℝ) / (a : ℝ)) (hTS_shift x hx j)).comp
              (tendsto_id.const_mul_atTop' (by positivity))).add ih
      exact hind (Finset.range a)
    have hlim_rhs : Filter.Tendsto
        (fun N : ℕ ↦ (a : ℝ) ^ ((n : ℤ) - 1) *
          ∑ j ∈ Finset.range a, P (a * N) (x + (j : ℝ) / (a : ℝ)))
        Filter.atTop
        (nhds ((a : ℝ) ^ ((n : ℤ) - 1) *
          ∑ j ∈ Finset.range a, f (x + (j : ℝ) / (a : ℝ)))) :=
      tendsto_const_nhds.mul hlim_sum
    have heq_seq : (fun N : ℕ ↦
        (a : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Finset.range a, P (a * N) (x + (j : ℝ) / (a : ℝ))) =
        fun N : ℕ ↦ P N ((a : ℝ) * x) :=
      funext fun N ↦ raabe_partialSum_identity hn (by omega) u v N
        (fun k hk _ ↦ hu k hk) (fun k hk _ ↦ hv k hk) x
    rw [heq_seq] at hlim_rhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Theorem `\ref{t5}` (`main.tex:408-474`): characterization of real $1$-periodic functions
expandable as Fourier series on $\mathbb{R}$ that solve Equation $(\mathbb{E}_{n, a})$ ($n \ge 1$,
$a \ge 2$). -/
theorem fourier_satisfiesRaabe_iff {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    (hf_fourier : HasTrigFourierExpansionOn Set.univ f a₀ A B) :
    SatisfiesRaabe ℝ n a f ↔
      ∃ u v : ℕ → ℝ,
        (∀ k : ℕ, 1 ≤ k → u (a * k) = u k) ∧
        (∀ k : ℕ, 1 ≤ k → v (a * k) = v k) ∧
        ∀ x : ℝ, Filter.Tendsto
          (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
            (u k * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
             v k * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n)))
          Filter.atTop (nhds (f x)) := by
  have haux := fourier_satisfiesRaabe_aux hn ha hf_per hf_fourier
    (T := Set.univ) (by simp) (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _)
  rw [satisfiesRaabe_iff_on_univ]
  simpa using haux

/-- Domain-restricted version of Theorem `\ref{t5}` (`main.tex:408-474`) for Fourier series
converging on $\mathbb{R} \setminus \mathbb{Z}$, yielding $(\mathbb{E}_{n, a})$ on
$\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$. -/
theorem fourier_satisfiesRaabeOn_iff {n a : ℕ} (hn : 1 ≤ n) (ha : 2 ≤ a)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    (hf_fourier : HasTrigFourierExpansionOn {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} f a₀ A B) :
    SatisfiesRaabeOn {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)} n a f ↔
      ∃ u v : ℕ → ℝ,
        (∀ k : ℕ, 1 ≤ k → u (a * k) = u k) ∧
        (∀ k : ℕ, 1 ≤ k → v (a * k) = v k) ∧
        ∀ x : ℝ, (∀ m : ℤ, x ≠ (m : ℝ)) → Filter.Tendsto
          (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
            (u k * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
             v k * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n)))
          Filter.atTop (nhds (f x)) := by
  have haux := fourier_satisfiesRaabe_aux hn ha hf_per hf_fourier
    (nonint_div_nat_null a (by omega))
    (fun _ hx ↦ nonint_div_nat_mul_mem hx)
    (fun _ hx j ↦ nonint_div_nat_shift_mem (by omega) hx j)
  simpa using haux

/-! ### Corollary `\ref{coll2}`: Simultaneous Solutions for All $a \ge 2$ -/

private lemma bernoulli_comb_coeff_inversion (n : ℕ) (α β : ℝ) :
    ∃ lam μ : ℝ,
      α = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        (lam * Real.cos ((n : ℝ) * Real.pi / 2) - μ * Real.sin ((n : ℝ) * Real.pi / 2)) ∧
      β = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        (lam * Real.sin ((n : ℝ) * Real.pi / 2) + μ * Real.cos ((n : ℝ) * Real.pi / 2)) := by
  let cn : ℝ := -2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n
  let c : ℝ := Real.cos ((n : ℝ) * Real.pi / 2)
  let s : ℝ := Real.sin ((n : ℝ) * Real.pi / 2)
  have hcn_ne : cn ≠ 0 := by
    dsimp [cn]
    exact div_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      (pow_ne_zero n (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  refine ⟨(α * c + β * s) / cn, (-α * s + β * c) / cn, ?_, ?_⟩
  · calc α = α * (c ^ 2 + s ^ 2) := by rw [Real.cos_sq_add_sin_sq]; ring
      _ = cn * (((α * c + β * s) / cn) * c - ((-α * s + β * c) / cn) * s) := by
          field_simp [hcn_ne]; ring
  · calc β = β * (c ^ 2 + s ^ 2) := by rw [Real.cos_sq_add_sin_sq]; ring
      _ = cn * (((α * c + β * s) / cn) * s + ((-α * s + β * c) / cn) * c) := by
          field_simp [hcn_ne]; ring

private lemma fourier_satisfiesRaabe_all_coeffs {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    {S : Set ℝ} {T : ℕ → Set ℝ}
    (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B)
    (hT_null : ∀ a : ℕ, 2 ≤ a → volume (T a)ᶜ = 0)
    (hr : ∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn (T a) n a f) :
    a₀ = 0 ∧ (∀ k : ℕ, 1 ≤ k → A k = A 1 / (k : ℝ) ^ n) ∧
      (∀ k : ℕ, 1 ≤ k → B k = B 1 / (k : ℝ) ^ n) := by
  have h2 := fourier_coeffs_of_satisfiesRaabeOn_null hn (a := 2) le_rfl hf_per hf_fourier
    (hT_null 2 le_rfl) (hr 2 le_rfl)
  refine ⟨h2.1, ?_, ?_⟩
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · simpa using (fourier_coeffs_of_satisfiesRaabeOn_null hn hk2 hf_per hf_fourier
        (hT_null k hk2) (hr k hk2)).2.1 1 le_rfl
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · simpa using (fourier_coeffs_of_satisfiesRaabeOn_null hn hk2 hf_per hf_fourier
        (hT_null k hk2) (hr k hk2)).2.2 1 le_rfl

private lemma fourier_satisfiesRaabe_all_trig_aux {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    {S : Set ℝ} {T : ℕ → Set ℝ}
    (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B)
    (hT_null : ∀ a : ℕ, 2 ≤ a → volume (T a)ᶜ = 0)
    (hTS_mul : ∀ a : ℕ, 2 ≤ a → ∀ x ∈ T a, (a : ℝ) * x ∈ S)
    (hTS_shift : ∀ a : ℕ, 2 ≤ a → ∀ x ∈ T a, ∀ j : ℕ, x + (j : ℝ) / (a : ℝ) ∈ S) :
    (∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn (T a) n a f) ↔
      ∃ α β : ℝ, ∀ x ∈ S, Filter.Tendsto
        (fun N : ℕ ↦
          α * (∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
          β * (∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n))
        Filter.atTop (nhds (f x)) := by
  have hconv := ((hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hf_fourier).2.2.2.2
  constructor
  · intro hr
    have hc := fourier_satisfiesRaabe_all_coeffs hn hf_per hf_fourier hT_null hr
    refine ⟨A 1, B 1, fun x hx ↦ ?_⟩
    refine (hconv x hx).congr fun N ↦ ?_
    rw [trigPartialSum_apply, hc.1, zero_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hc.2.1 k hk.1, hc.2.2 k hk.1]
    ring
  · rintro ⟨α, β, hsum⟩ a ha
    refine (fourier_satisfiesRaabe_aux hn ha hf_per hf_fourier (hT_null a ha)
      (hTS_mul a ha) (hTS_shift a ha)).mpr ⟨fun _ ↦ α, fun _ ↦ β, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    refine (hsum x hx).congr fun N ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

private lemma fourier_satisfiesRaabe_all_bern_aux {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    {S D : Set ℝ} {T : ℕ → Set ℝ}
    (hf_fourier : HasTrigFourierExpansionOn S f a₀ A B)
    (hT_null : ∀ a : ℕ, 2 ≤ a → volume (T a)ᶜ = 0)
    (hTS_mul : ∀ a : ℕ, 2 ≤ a → ∀ x ∈ T a, (a : ℝ) * x ∈ S)
    (hTS_shift : ∀ a : ℕ, 2 ≤ a → ∀ x ∈ T a, ∀ j : ℕ, x + (j : ℝ) / (a : ℝ) ∈ S)
    (hIoo_D : Set.Ioo (0 : ℝ) 1 ⊆ D)
    (hD_S : D ⊆ S)
    (hD_bern : ∀ x ∈ D, if n = 1 then x ∈ Set.Ioo (0 : ℝ) 1 else x ∈ Set.Ico (0 : ℝ) 1) :
    (∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn (T a) n a f) ↔
      ∃ lam μ : ℝ, ∀ x ∈ D,
        f x = lam * bernoulliFun n x + μ * conjugateBernoulliFun n x := by
  have hconv := ((hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hf_fourier).2.2.2.2
  constructor
  · intro hr
    have hc := fourier_satisfiesRaabe_all_coeffs hn hf_per hf_fourier hT_null hr
    rcases bernoulli_comb_coeff_inversion n (A 1) (B 1) with ⟨lam, μ, hα, hβ⟩
    refine ⟨lam, μ, fun x hx ↦ ?_⟩
    have hf_lim : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (A 1 * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
         B 1 * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n)))
        Filter.atTop (nhds (f x)) := by
      refine (hconv x (hD_S hx)).congr fun N ↦ ?_
      rw [trigPartialSum_apply, hc.1, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [hc.2.1 k hk.1, hc.2.2 k hk.1]
      ring
    have hb_lim := tendsto_bernoulli_comb_partialSum hn (A 1) (B 1) lam μ (hD_bern x hx) hα hβ
    exact tendsto_nhds_unique hf_lim hb_lim
  · rintro ⟨lam, μ, hcomb⟩ a ha
    have hcoeff := fourier_coeffs_of_eq_bernoulli_comb hn hf_fourier lam μ
      (fun x hx ↦ hcomb x (hIoo_D hx))
    dsimp only at hcoeff
    set cn : ℝ := -2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n
    set α : ℝ := cn * (lam * Real.cos ((n : ℝ) * Real.pi / 2) -
      μ * Real.sin ((n : ℝ) * Real.pi / 2))
    set β : ℝ := cn * (lam * Real.sin ((n : ℝ) * Real.pi / 2) +
      μ * Real.cos ((n : ℝ) * Real.pi / 2))
    refine (fourier_satisfiesRaabe_aux hn ha hf_per hf_fourier (hT_null a ha)
      (hTS_mul a ha) (hTS_shift a ha)).mpr ⟨fun _ ↦ α, fun _ ↦ β, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
    refine (hconv x hx).congr fun N ↦ ?_
    rw [trigPartialSum_apply, hcoeff.1, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hcoeff.2.1 k hk.1, hcoeff.2.2 k hk.1]
    ring

/-- Corollary `\ref{coll2}` (`main.tex:501-531`, cosine/sine form): a real $1$-periodic
function expandable as a Fourier series on $\mathbb{R}$ solves $(\mathbb{E}_{n, a})$ for all
$a \ge 2$ if and only if it has the form
$\alpha \sum_{k = 1}^\infty \frac{\cos(2\pi k x)}{k^n} +
 \beta \sum_{k = 1}^\infty \frac{\sin(2\pi k x)}{k^n}$. -/
theorem fourier_satisfiesRaabe_all_iff {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    (hf_fourier : HasTrigFourierExpansionOn Set.univ f a₀ A B) :
    (∀ a : ℕ, 2 ≤ a → SatisfiesRaabe ℝ n a f) ↔
      ∃ α β : ℝ, ∀ x : ℝ, Filter.Tendsto
        (fun N : ℕ ↦
          α * (∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
          β * (∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n))
        Filter.atTop (nhds (f x)) := by
  have haux := fourier_satisfiesRaabe_all_trig_aux hn hf_per hf_fourier (T := fun _ ↦ Set.univ)
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ ↦ Set.mem_univ _)
  have hsat : (∀ a : ℕ, 2 ≤ a → SatisfiesRaabe ℝ n a f) ↔
      ∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn Set.univ n a f :=
    forall₂_congr fun a _ ↦ satisfiesRaabe_iff_on_univ n a f
  simpa using hsat.trans haux

/-- Corollary `\ref{coll2}` (`main.tex:501-531`, Bernoulli/conjugate-Bernoulli form): a real
$1$-periodic function expandable as a Fourier series on $\mathbb{R}$ solves $(\mathbb{E}_{n, a})$
for all $a \ge 2$ if and only if $f(x) = \lambda B_n(x) + \mu \overline{B}_n(x)$ on $[0, 1)$ if
$n \ge 2$ and on $(0, 1)$ if $n = 1$. -/
theorem fourier_satisfiesRaabe_all_iff_bernoulli {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    (hf_fourier : HasTrigFourierExpansionOn Set.univ f a₀ A B) :
    (∀ a : ℕ, 2 ≤ a → SatisfiesRaabe ℝ n a f) ↔
      ∃ lam μ : ℝ, ∀ x : ℝ,
        (if n = 1 then x ∈ Set.Ioo (0 : ℝ) 1 else x ∈ Set.Ico (0 : ℝ) 1) →
        f x = lam * bernoulliFun n x + μ * conjugateBernoulliFun n x := by
  have haux := fourier_satisfiesRaabe_all_bern_aux hn hf_per hf_fourier
    (D := {x : ℝ | if n = 1 then x ∈ Set.Ioo (0 : ℝ) 1 else x ∈ Set.Ico (0 : ℝ) 1})
    (T := fun _ ↦ Set.univ) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ ↦ Set.mem_univ _)
    (fun x hx ↦ by dsimp; by_cases hn1 : n = 1 <;> simp [hn1, hx.1, hx.1.le, hx.2])
    (Set.subset_univ _) (fun _ hx ↦ hx)
  have hsat : (∀ a : ℕ, 2 ≤ a → SatisfiesRaabe ℝ n a f) ↔
      ∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn Set.univ n a f :=
    forall₂_congr fun a _ ↦ satisfiesRaabe_iff_on_univ n a f
  simpa using hsat.trans haux

private lemma Ioo_subset_nonint :
    Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} := by
  intro x hx m heq
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith [hx.1]
  · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [hx.2]

/-- Domain-restricted version of Corollary `\ref{coll2}` (`main.tex:501-531`, cosine/sine form) for
Fourier series converging on $\mathbb{R} \setminus \mathbb{Z}$, yielding $(\mathbb{E}_{n, a})$ on
$\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$ for all $a \ge 2$. -/
theorem fourier_satisfiesRaabeOn_all_iff {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    (hf_fourier : HasTrigFourierExpansionOn {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} f a₀ A B) :
    (∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)} n a f) ↔
      ∃ α β : ℝ, ∀ x : ℝ, (∀ m : ℤ, x ≠ (m : ℝ)) → Filter.Tendsto
        (fun N : ℕ ↦
          α * (∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
          β * (∑ k ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n))
        Filter.atTop (nhds (f x)) := by
  have haux := fourier_satisfiesRaabe_all_trig_aux hn hf_per hf_fourier
    (T := fun a ↦ {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)})
    (fun a ha ↦ nonint_div_nat_null a (by omega))
    (fun _ _ _ hx ↦ nonint_div_nat_mul_mem hx)
    (fun _ ha _ hx j ↦ nonint_div_nat_shift_mem (by omega) hx j)
  simpa using haux

/-- Domain-restricted version of Corollary `\ref{coll2}` (`main.tex:501-531`,
Bernoulli/conjugate-Bernoulli form) for Fourier series converging on
$\mathbb{R} \setminus \mathbb{Z}$, characterizing $(\mathbb{E}_{n, a})$ on
$\mathbb{R} \setminus \frac{1}{a}\mathbb{Z}$ for all $a \ge 2$ via agreement with
$\lambda B_n + \mu \overline{B}_n$ on $(0, 1)$. -/
theorem fourier_satisfiesRaabeOn_all_iff_bernoulli {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {a₀ : ℝ} {A B : ℕ → ℝ}
    (hf_fourier : HasTrigFourierExpansionOn {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)} f a₀ A B) :
    (∀ a : ℕ, 2 ≤ a → SatisfiesRaabeOn {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)} n a f) ↔
      ∃ lam μ : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        f x = lam * bernoulliFun n x + μ * conjugateBernoulliFun n x :=
  fourier_satisfiesRaabe_all_bern_aux hn hf_per hf_fourier
    (D := Set.Ioo (0 : ℝ) 1)
    (T := fun a ↦ {x : ℝ | ∀ m : ℤ, (a : ℝ) * x ≠ (m : ℝ)})
    (fun a ha ↦ nonint_div_nat_null a (by omega))
    (fun _ _ _ hx ↦ nonint_div_nat_mul_mem hx)
    (fun _ ha _ hx j ↦ nonint_div_nat_shift_mem (by omega) hx j)
    (Set.Subset.refl _) Ioo_subset_nonint
    (fun x hx ↦ by by_cases hn1 : n = 1 <;> simp [hn1, hx.1, hx.1.le, hx.2])

end Papers.arxiv_2303_14492
