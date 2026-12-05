module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gregoratti, Xavier Arteaga, Joaquim
   Broquetas, "Mathematical Properties of the Zadoff-Chu Sequences", arXiv:2311.01035 (v1),
   https://arxiv.org/abs/2311.01035. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01035.Discrete
public import Papers.arxiv_2311_01035.ContinuousChirp
public import Papers.arxiv_2311_01035.ContinuousLowPass
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Asymptotics.Defs
import PaperLib.NumberTheory.Harmonic.EulerConstant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Peak-Amplitude Bounds for Low-Pass Zadoff--Chu Signals

This module formalizes the peak-amplitude analysis of low-pass Zadoff--Chu signals from Section 4
and Appendix C.1 of Gregoratti, Arteaga, and Broquetas, *"Mathematical Properties of the
Zadoff--Chu Sequences"* (`arXiv:2311.01035v1`), under standard Lean axioms.

## Main declarations

- `sum_abs_zcDirichletKernel_periodic`: `1 / N`-periodicity of the shifted Dirichlet-kernel
  modulus sum `z ↦ ∑ n ∈ Finset.range N, |D_N(z - n / N)|`
- `sum_abs_zcDirichletKernel_le_midpoint`: midpoint extremal inequality showing that
  `∑ n ∈ Finset.range N, |D_N(z - n / N)|` attains its global maximum at the half-grid points
  `z = (2 * m + 1) / (2 * N)`
- `sum_abs_zcDirichletKernel_midpoint_eq`: exact trigonometric evaluation of the midpoint sum as
  `∑ n ∈ Finset.range N, 1 / (N * sin (pi * (2 * n + 1) / (2 * N)))`
- `mul_one_sub_div_pi_le_sin`: Jordan-type parabolic lower bound `z * (1 - z / pi) ≤ sin z` on
  `[0, pi]`
- `inv_sin_le_inv_mul_one_sub_div_pi_sub`: sharpened reciprocal sine bound
  `1 / sin z ≤ 1 / (z * (1 - z / pi)) - 1 / 6` on `(0, pi)`
- `sum_inv_sin_le_harmonic`: harmonic-number upper bound
  `(4 / pi) * (H_{2N - 1} - (1 / 2) * H_{N - 1})` via partial fractions and parity splitting
- `sum_inv_sin_le_log`: explicit non-asymptotic logarithmic upper bound
  `(2 / pi) * log N + (4 / pi) * log 2 + (2 / pi) * gamma` for all odd `N`
- `tendsto_harmonic_diff_sub_log`: asymptotic convergence of
  `H_{2N - 1} - (1 / 2) * H_{N - 1}` to `(1 / 2) * log N + log 2 + (1 / 2) * gamma`
- `norm_zcLowPass_le_sum_abs_dirichletKernel`, `norm_zcLowPass_le_log_eulerMascheroni`,
  `isBigO_zcLowPass_log`: Dirichlet-kernel amplitude bound, explicit Euler--Mascheroni peak bound,
  and `O(log N)` peak-amplitude growth bound for `zcLowPass`

## Source correspondence

- Low-pass continuous ZC signal `O(log N)` peak-amplitude bound
  (`norm_zcLowPass_le_log_eulerMascheroni`, `isBigO_zcLowPass_log`): Section 4
- Periodicity, midpoint extremum, and sine-sum evaluation (`sum_abs_zcDirichletKernel_periodic`,
  `sum_abs_zcDirichletKernel_le_midpoint`, `sum_abs_zcDirichletKernel_midpoint_eq`): Appendix C.1
- Parabolic sine bound, partial-fraction harmonic reduction, and Euler--Mascheroni logarithmic
  peak-amplitude bound (`mul_one_sub_div_pi_le_sin`, `inv_sin_le_inv_mul_one_sub_div_pi_sub`,
  `sum_inv_sin_le_harmonic`, `sum_inv_sin_le_log`, `tendsto_harmonic_diff_sub_log`): Appendix C.1

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_01035

/-! ### Periodicity and Midpoint Extremum of the Dirichlet Kernel Sum -/

/-- The shifted Dirichlet-kernel modulus sum `z ↦ ∑ n < N, |D_N(z - n / N)|` is periodic
with period `1 / N` for any nonzero `N`. -/
theorem sum_abs_zcDirichletKernel_periodic (N : ℕ) (hN : N ≠ 0) :
    Function.Periodic
      (fun z : ℝ => ∑ n ∈ Finset.range N, |zcDirichletKernel N (z - n / N)|) (1 / N) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  intro z
  dsimp only
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    push_cast
    ring
  · have h0 :
        z + 1 / ((M + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) + (-1 : ℤ) =
          z - (M : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring
    rw [← h0, zcDirichletKernel_add_int]

private lemma div_nat_not_intCast {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 < x) (hxN : x < N) :
    ∀ m : ℤ, x / N ≠ m := by
  intro m hm
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgt : (0 : ℝ) < x / N := div_pos hx0 hNpos
  have hlt : x / N < 1 := (div_lt_one hNpos).mpr hxN
  rcases le_or_gt m 0 with hm0 | hm1
  · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
    linarith

private lemma zcDirichletKernel_div_nonneg {N : ℕ} (hN : Odd N) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) : 0 ≤ zcDirichletKernel N (θ / N) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · have h0 : (0 : ℝ) / N = ((0 : ℤ) : ℝ) := by simp
    rw [h0, zcDirichletKernel_intCast N hN 0]
    norm_num
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
    have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN.pos
    have hnot := div_nat_not_intCast hN.pos hθpos (lt_of_lt_of_le hθ1 h1N)
    rw [zcDirichletKernel_of_not_intCast N hN hnot]
    have hpiθ : Real.pi * N * (θ / N) = Real.pi * θ := by field_simp [hNpos.ne']
    rw [hpiθ]
    have hsin1 : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθpos)
        (mul_lt_of_lt_one_right Real.pi_pos hθ1)
    have hsin2 : 0 < Real.sin (Real.pi * (θ / N)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos hθpos hNpos))
        (mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hNpos).mpr (lt_of_lt_of_le hθ1 h1N)))
    positivity

private lemma abs_zcDirichletKernel_sub_div {N : ℕ} (hN : Odd N) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    |zcDirichletKernel N (θ / N - n / N)| =
      (-1 : ℝ) ^ (n - 1) * zcDirichletKernel N (θ / N - n / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hnNR : (n : ℝ) < N := Nat.cast_lt.mpr hnN
  have harg : θ / N - (n : ℝ) / N = -(((n : ℝ) - θ) / N) := by ring
  rw [harg, zcDirichletKernel_neg]
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · have h0 : ((n : ℝ) - 0) / N = (n : ℝ) / N := by ring
    rw [h0]
    have hnot := div_nat_not_intCast hN.pos (by positivity : (0 : ℝ) < n) hnNR
    rw [zcDirichletKernel_of_not_intCast N hN hnot]
    have hsin : Real.sin (Real.pi * N * ((n : ℝ) / N)) = 0 := by
      have hpi : Real.pi * N * ((n : ℝ) / N) = (n : ℝ) * Real.pi := by field_simp [hNpos.ne']
      rw [hpi, Real.sin_nat_mul_pi]
    simp [hsin]
  · have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hsub_pos : 0 < (n : ℝ) - θ := by linarith
    have hsub_lt : (n : ℝ) - θ < N := by linarith
    have hnot := div_nat_not_intCast hN.pos hsub_pos hsub_lt
    rw [zcDirichletKernel_of_not_intCast N hN hnot]
    have hsin_num :
        Real.sin (Real.pi * N * (((n : ℝ) - θ) / N)) =
          (-1 : ℝ) ^ (n - 1) * Real.sin (Real.pi * θ) := by
      have hpi : Real.pi * N * (((n : ℝ) - θ) / N) = (n : ℝ) * Real.pi - Real.pi * θ := by
        field_simp [hNpos.ne']
      rw [hpi, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [pow_succ]
    have hsin1 : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθpos)
        (mul_lt_of_lt_one_right Real.pi_pos hθ1)
    have hsin2 : 0 < Real.sin (Real.pi * (((n : ℝ) - θ) / N)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos hsub_pos hNpos))
        (mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hNpos).mpr hsub_lt))
    rw [hsin_num, mul_div_assoc]
    have hq_pos :
        0 < Real.sin (Real.pi * θ) / (N * Real.sin (Real.pi * (((n : ℝ) - θ) / N))) := by
      positivity
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hq_pos, ← mul_assoc,
      ← pow_add]
    have heven : Even ((n - 1) + (n - 1)) := ⟨n - 1, by omega⟩
    rw [heven.neg_one_pow, one_mul]

private lemma sum_abs_zcDirichletKernel_div_eq_signed {N : ℕ} (hN : Odd N) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (∑ n ∈ Finset.range N, |zcDirichletKernel N (θ / N - n / N)|) =
      2 * zcDirichletKernel N (θ / N) -
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * zcDirichletKernel N (θ / N - n / N) := by
  have hNpos : 0 < N := hN.pos
  have h0 : |zcDirichletKernel N (θ / N - (0 : ℕ) / N)| = zcDirichletKernel N (θ / N) := by
    simpa using abs_of_nonneg (zcDirichletKernel_div_nonneg hN hθ0 hθ1)
  have hIco_abs :
      (∑ n ∈ Finset.Ico 1 N, |zcDirichletKernel N (θ / N - n / N)|) =
        ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n - 1) * zcDirichletKernel N (θ / N - n / N) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    exact abs_zcDirichletKernel_sub_div hN hθ0 hθ1 hn.1 hn.2
  have hIco_alt :
      (∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ n * zcDirichletKernel N (θ / N - n / N)) =
        - ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n - 1) * zcDirichletKernel N (θ / N - n / N) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ]
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hNpos,
    Finset.sum_eq_sum_Ico_succ_bot hNpos, h0, hIco_abs, hIco_alt]
  simp only [Nat.cast_zero, zero_div, sub_zero, pow_zero, one_mul]
  ring

private lemma one_add_exp_two_pi_mul_div_ne_zero (N M : ℕ) (hNM : N = 2 * M + 1) {k : ℤ}
    (hk1 : -(M : ℤ) ≤ k) (hk2 : k ≤ M) :
    1 + Complex.exp (2 * Complex.I * Real.pi * k / N) ≠ 0 := by
  intro h0
  have hexp :
      Complex.exp (2 * Complex.I * Real.pi * k / N) = Complex.exp (Real.pi * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    exact eq_neg_of_add_eq_zero_right h0
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hNne : (N : ℂ) ≠ 0 := by
    rw [hNM]
    exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
  have hpiI : (Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hmulN :
      2 * Complex.I * Real.pi * (k : ℂ) =
        ((2 * m + 1 : ℤ) : ℂ) * (Real.pi * Complex.I) * (N : ℂ) := by
    have h1 :
        2 * Complex.I * Real.pi * (k : ℂ) / (N : ℂ) =
          ((2 * m + 1 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      linear_combination hm
    exact (div_eq_iff hNne).mp h1
  push_cast at hmulN
  have h2kC :
      ((2 * k : ℤ) : ℂ) * (Real.pi * Complex.I) =
        (((2 * m + 1) * N : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    linear_combination hmulN
  have h2k : 2 * k = (2 * m + 1) * (N : ℤ) :=
    Int.cast_injective (mul_right_cancel₀ hpiI h2kC)
  have hN_eq : (N : ℤ) = 2 * M + 1 := by exact_mod_cast hNM
  rw [hN_eq] at h2k
  rcases le_or_gt 0 m with hm0 | hm1
  · nlinarith
  · nlinarith

private lemma geom_sum_neg_exp_eq (N M : ℕ) (hNM : N = 2 * M + 1) {k : ℤ}
    (hk1 : -(M : ℤ) ≤ k) (hk2 : k ≤ M) :
    (∑ n ∈ Finset.range N, (-Complex.exp (2 * Complex.I * Real.pi * k / N)) ^ n) =
      2 / (1 + Complex.exp (2 * Complex.I * Real.pi * k / N)) := by
  set w : ℂ := Complex.exp (2 * Complex.I * Real.pi * k / N)
  have h1w : 1 + w ≠ 0 := one_add_exp_two_pi_mul_div_ne_zero N M hNM hk1 hk2
  have hNne : (N : ℂ) ≠ 0 := by
    rw [hNM]
    exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
  have hwN : (-w) ^ N = -1 := by
    rw [neg_pow, show (-1 : ℂ) ^ N = -1 from Odd.neg_one_pow ⟨M, hNM⟩]
    have hwN1 : w ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp :
          (N : ℂ) * (2 * Complex.I * Real.pi * k / N) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hNne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [hwN1, mul_one]
  have hgeom : (∑ n ∈ Finset.range N, (-w) ^ n) * (-w - 1) = -2 := by
    rw [geom_sum_mul (-w) N, hwN]
    norm_num
  have hmul : (∑ n ∈ Finset.range N, (-w) ^ n) * (1 + w) = 2 := by
    linear_combination -hgeom
  exact eq_div_of_mul_eq h1w hmul

private lemma term_re_eq_cos_div_cos (N M : ℕ) (hNM : N = 2 * M + 1) (θ : ℝ) {k : ℤ}
    (hk1 : -(M : ℤ) ≤ k) (hk2 : k ≤ M) :
    (2 * Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) -
        ∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * Complex.exp (-2 * Complex.I * Real.pi * k * (θ - n) / N)).re =
      Real.cos (Real.pi * k * (2 * θ - 1) / N) / Real.cos (Real.pi * k / N) := by
  have hNne : (N : ℂ) ≠ 0 := by
    rw [hNM]
    exact_mod_cast (by omega : 2 * M + 1 ≠ 0)
  set w : ℂ := Complex.exp (2 * Complex.I * Real.pi * k / N)
  have h1w : 1 + w ≠ 0 := one_add_exp_two_pi_mul_div_ne_zero N M hNM hk1 hk2
  have hsum :
      (∑ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * Complex.exp (-2 * Complex.I * Real.pi * k * (θ - n) / N)) =
        Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) * (2 / (1 + w)) := by
    have hterm :
        ∀ n ∈ Finset.range N,
          (-1 : ℂ) ^ n * Complex.exp (-2 * Complex.I * Real.pi * k * (θ - n) / N) =
            Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) * (-w) ^ n := by
      intro n _
      rw [neg_pow w n, ← Complex.exp_nat_mul]
      conv_rhs => rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_neg_exp_eq N M hNM hk1 hk2]
  set u : ℂ := Complex.exp (Complex.I * Real.pi * k / N)
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hu2 : u ^ 2 = w := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcos_eq :
      1 + w = 2 * u * (Real.cos (Real.pi * k / N) : ℂ) := by
    have hcos_def :
        2 * (Real.cos (Real.pi * k / N) : ℂ) =
          Complex.exp (Complex.I * Real.pi * k / N) +
            Complex.exp (-Complex.I * Real.pi * k / N) := by
      rw [Complex.ofReal_cos, Complex.two_cos]
      congr 2 <;> push_cast <;> ring
    have hu_inv : u * Complex.exp (-Complex.I * Real.pi * k / N) = 1 := by
      have hexp0 : Complex.I * Real.pi * k / N + -Complex.I * Real.pi * k / N = 0 := by ring
      rw [← Complex.exp_add, hexp0, Complex.exp_zero]
    rw [mul_right_comm 2 u, hcos_def, ← hu2]
    linear_combination -hu_inv
  have hcos_ne : (Real.cos (Real.pi * k / N) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcos_eq
    exact h1w hcos_eq
  have hnum :
      2 * Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) -
          Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) * (2 / (1 + w)) =
        Complex.exp (-Complex.I * ((Real.pi * k * (2 * θ - 1) / N : ℝ) : ℂ)) /
          (Real.cos (Real.pi * k / N) : ℂ) := by
    have hmain :
        2 * Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) -
            Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) * (2 / (1 + w)) =
          2 * Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) * w / (1 + w) := by
      field_simp [h1w]
      ring
    have hexp_num :
        Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) * w =
          u * Complex.exp (-Complex.I * ((Real.pi * k * (2 * θ - 1) / N : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmain, mul_assoc 2, hexp_num, hcos_eq]
    field_simp [hu0, hcos_ne]
  rw [hsum, hnum, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  have hre :
      (Complex.exp (-Complex.I * ((Real.pi * k * (2 * θ - 1) / N : ℝ) : ℂ))).re =
        Real.cos (Real.pi * k * (2 * θ - 1) / N) := by
    have h1 :
        -Complex.I * ((Real.pi * k * (2 * θ - 1) / N : ℝ) : ℂ) =
          ((-(Real.pi * k * (2 * θ - 1) / N) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre, ← div_eq_mul_inv]

private lemma sum_abs_zcDirichletKernel_div_eq (N M : ℕ) (hNM : N = 2 * M + 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (∑ n ∈ Finset.range N, |zcDirichletKernel N (θ / N - n / N)|) =
      (1 / (N : ℝ)) *
        ∑ k ∈ Finset.Icc (- (M : ℤ)) (M : ℤ),
          Real.cos (Real.pi * k * (2 * θ - 1) / N) / Real.cos (Real.pi * k / N) := by
  have hN : Odd N := ⟨M, hNM⟩
  have hM : (N - 1) / 2 = M := by omega
  rw [sum_abs_zcDirichletKernel_div_eq_signed hN hθ0 hθ1]
  have hC :
      ((2 * zcDirichletKernel N (θ / N) -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * zcDirichletKernel N (θ / N - n / N) : ℝ) : ℂ) =
        (1 / (N : ℂ)) *
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (2 * Complex.exp (-2 * Complex.I * Real.pi * k * θ / N) -
              ∑ n ∈ Finset.range N,
                (-1 : ℂ) ^ n * Complex.exp (-2 * Complex.I * Real.pi * k * (θ - n) / N)) := by
    push_cast
    simp_rw [zcDirichletKernel_eq_sum_exp N hN, hM]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull :
        ∀ x ∈ Finset.range N,
          (-1 : ℂ) ^ x *
              (1 / (N : ℂ) * Complex.exp (-2 * Complex.I * Real.pi * k * ↑(θ / N - x / N))) =
            (1 / (N : ℂ)) *
              ((-1 : ℂ) ^ x * Complex.exp (-2 * Complex.I * Real.pi * k * (θ - x) / N)) := by
      intro x _
      rw [mul_left_comm ((-1 : ℂ) ^ x) (1 / (N : ℂ))]
      congr 3
      rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div]
      push_cast
      ring
    have h2 :
        2 * (1 / (N : ℂ) * Complex.exp (-2 * Complex.I * Real.pi * k * ↑(θ / N))) =
          (1 / (N : ℂ)) * (2 * Complex.exp (-2 * Complex.I * Real.pi * k * θ / N)) := by
      rw [mul_left_comm (2 : ℂ) (1 / (N : ℂ))]
      congr 3
      rw [Complex.ofReal_div]
      push_cast
      ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, h2, ← mul_sub]
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre
  have hinv : (1 / (N : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact term_re_eq_cos_div_cos N M hNM θ hk.1 hk.2

/-- For odd `N`, the shifted Dirichlet-kernel modulus sum `∑ n < N, |D_N(z - n / N)|` is
maximized at the half-grid points `(2 * m + 1) / (2 * N)`. -/
theorem sum_abs_zcDirichletKernel_le_midpoint (N : ℕ) (hN : Odd N) (z : ℝ) :
    ∑ n ∈ Finset.range N, |zcDirichletKernel N (z - n / N)| ≤
      ∑ n ∈ Finset.range N, |zcDirichletKernel N ((2 * n + 1 : ℝ) / (2 * N))| := by
  obtain ⟨M, hNM⟩ := hN
  have hOdd : Odd N := ⟨M, hNM⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hOdd.pos
  set m : ℤ := ⌊(N : ℝ) * z⌋
  set θ : ℝ := Int.fract ((N : ℝ) * z)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hz_eq : θ / N + m * (1 / (N : ℝ)) = z := by
    dsimp [θ, m]
    rw [Int.fract]
    field_simp [hNpos.ne']
    ring
  have hper1 :
      (∑ n ∈ Finset.range N, |zcDirichletKernel N (z - n / N)|) =
        ∑ n ∈ Finset.range N, |zcDirichletKernel N (θ / N - n / N)| := by
    have hp := (sum_abs_zcDirichletKernel_periodic N hOdd.pos.ne').int_mul m (θ / N)
    rw [hz_eq] at hp
    exact hp
  have hmid_eq :
      (∑ n ∈ Finset.range N, |zcDirichletKernel N ((1 / 2 : ℝ) / N - n / N)|) =
        ∑ n ∈ Finset.range N, |zcDirichletKernel N ((2 * n + 1 : ℝ) / (2 * N))| := by
    have hp := (sum_abs_zcDirichletKernel_periodic N hOdd.pos.ne') (-1 / (2 * (N : ℝ)))
    dsimp only at hp
    have hshift : -1 / (2 * (N : ℝ)) + 1 / (N : ℝ) = (1 / 2 : ℝ) / N := by
      field_simp [hNpos.ne']
      ring
    rw [hshift] at hp
    rw [hp]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : -1 / (2 * (N : ℝ)) - (n : ℝ) / N = -((2 * (n : ℝ) + 1) / (2 * N)) := by
      field_simp [hNpos.ne']
      ring
    rw [harg, zcDirichletKernel_neg]
  rw [hper1, ← hmid_eq, sum_abs_zcDirichletKernel_div_eq N M hNM hθ0 hθ1,
    sum_abs_zcDirichletKernel_div_eq N M hNM (by norm_num) (by norm_num)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
  rw [Finset.mem_Icc] at hk
  have hk1 : -(M : ℝ) ≤ k := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ M := by exact_mod_cast hk.2
  have hN_eq : (N : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hNM
  have hcos_pos : 0 < Real.cos (Real.pi * k / N) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have h1 : -(Real.pi / 2) = Real.pi * (-(1 / 2 : ℝ)) := by ring
      rw [h1, mul_div_assoc, mul_lt_mul_iff_right₀ Real.pi_pos, lt_div_iff₀ hNpos, hN_eq]
      linarith
    · have h2 : Real.pi / 2 = Real.pi * (1 / 2 : ℝ) := by ring
      rw [h2, mul_div_assoc, mul_lt_mul_iff_right₀ Real.pi_pos, div_lt_iff₀ hNpos, hN_eq]
      linarith
  have hmid_cos : Real.cos (Real.pi * k * (2 * (1 / 2 : ℝ) - 1) / N) = 1 := by
    simp
  rw [hmid_cos]
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) hcos_pos.le

/-- At the midpoint offset `z = 1 / (2 * N)`, the Dirichlet-kernel modulus sum evaluates to
`∑ n < N, 1 / (N * sin (pi * (2 * n + 1) / (2 * N)))`. -/
theorem sum_abs_zcDirichletKernel_midpoint_eq (N : ℕ) (hN : Odd N) :
    ∑ n ∈ Finset.range N, |zcDirichletKernel N ((2 * n + 1 : ℝ) / (2 * N))| =
      ∑ n ∈ Finset.range N, 1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  set z : ℝ := (2 * (n : ℝ) + 1) / (2 * N)
  have hlt : 2 * (n : ℝ) + 1 < 2 * N := by exact_mod_cast (by omega : 2 * n + 1 < 2 * N)
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := (div_lt_one (by positivity)).mpr hlt
  have hnot := div_nat_not_intCast (by omega : 0 < 2 * N) (by positivity : 0 < 2 * (n : ℝ) + 1)
    (by push_cast; exact hlt)
  have hnotz : ∀ m : ℤ, z ≠ m := by
    intro m hm
    apply hnot m
    dsimp [z] at hm
    push_cast
    exact hm
  rw [zcDirichletKernel_of_not_intCast N hN hnotz]
  have hnum : Real.sin (Real.pi * N * z) = (-1 : ℝ) ^ n := by
    have harg : Real.pi * N * z = (n : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [z]
      field_simp [hNpos.ne']
    rw [harg, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    ring
  have hpi_arg : Real.pi * z = Real.pi * (2 * (n : ℝ) + 1) / (2 * N) := by
    dsimp [z]
    ring
  have hsin_pos : 0 < Real.sin (Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [← hpi_arg]; exact mul_lt_of_lt_one_right Real.pi_pos hz1)
  have hden_pos : 0 < (N : ℝ) * Real.sin (Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) :=
    mul_pos hNpos hsin_pos
  rw [hnum, hpi_arg, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos]

/-! ### Trigonometric Sine Bounds and Harmonic Reduction -/

/-- Jordan-type parabolic lower bound `z * (1 - z / pi) ≤ sin z` for `z ∈ [0, pi]`. -/
theorem mul_one_sub_div_pi_le_sin {z : ℝ} (hz0 : 0 ≤ z) (hzpi : z ≤ Real.pi) :
    z * (1 - z / Real.pi) ≤ Real.sin z := by
  have hhalf : ∀ w : ℝ, 0 ≤ w → w ≤ Real.pi / 2 → w * (1 - w / Real.pi) ≤ Real.sin w := by
    intro w hw0 hw2
    have hcube := Real.sin_ge_sub_cube hw0
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hdiff : w * (1 - w / Real.pi) ≤ w - w ^ 3 / 6 := by
      have h1 : w - w ^ 3 / 6 - w * (1 - w / Real.pi) =
          w ^ 2 * (6 - Real.pi * w) / (6 * Real.pi) := by
        field_simp [Real.pi_ne_zero]
        ring
      have hnonneg : 0 ≤ w ^ 2 * (6 - Real.pi * w) / (6 * Real.pi) := by
        have hpw : Real.pi * w ≤ Real.pi * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hw2 Real.pi_pos.le
        have h6 : 0 ≤ 6 - Real.pi * w := by nlinarith [Real.pi_pos]
        positivity
      linarith
    exact hdiff.trans hcube
  rcases le_or_gt z (Real.pi / 2) with hz2 | hz2
  · exact hhalf z hz0 hz2
  · have hw0 : 0 ≤ Real.pi - z := by linarith
    have hw2 : Real.pi - z ≤ Real.pi / 2 := by linarith
    have hsym : (Real.pi - z) * (1 - (Real.pi - z) / Real.pi) = z * (1 - z / Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [← Real.sin_pi_sub z, ← hsym]
    exact hhalf (Real.pi - z) hw0 hw2

/-- Sharpened reciprocal sine upper bound `1 / sin z ≤ 1 / (z * (1 - z / pi)) - 1 / 6` for
`z ∈ (0, pi)`. -/
theorem inv_sin_le_inv_mul_one_sub_div_pi_sub {z : ℝ} (hz0 : 0 < z) (hzpi : z < Real.pi) :
    1 / Real.sin z ≤ 1 / (z * (1 - z / Real.pi)) - 1 / 6 := by
  have hhalf :
      ∀ w : ℝ, 0 < w → w ≤ Real.pi / 2 →
        1 / Real.sin w ≤ 1 / (w * (1 - w / Real.pi)) - 1 / 6 := by
    intro w hw0 hw2
    have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    set q : ℝ := w * (1 - w / Real.pi)
    have hq_pos : 0 < q := by
      have h1 : 0 < 1 - w / Real.pi := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr (by linarith))
      exact mul_pos hw0 h1
    have h6q_pos : 0 < 6 - q := by
      have hq_eq : q = w - w ^ 2 / Real.pi := by
        dsimp [q]
        ring
      have hdiv : 0 ≤ w ^ 2 / Real.pi := by positivity
      linarith
    have hpoly_pos :
        0 < 6 * (6 - Real.pi) - 6 * (Real.pi - 1) * w + Real.pi * w ^ 2 - w ^ 3 := by
      have hid :
          6 * (6 - Real.pi) - 6 * (Real.pi - 1) * w + Real.pi * w ^ 2 - w ^ 3 =
            (Real.pi / 2 - w) *
                (6 * Real.pi - 6 - 3 / 4 * Real.pi ^ 2 + Real.pi * (Real.pi / 2 - w) +
                  Real.pi / 2 * w + w ^ 2) +
              (36 - 3 * Real.pi - 3 * Real.pi ^ 2 + Real.pi ^ 3 / 8) := by
        ring
      have h1 : 0 ≤ Real.pi / 2 - w := by linarith
      have h2 :
          0 ≤ 6 * Real.pi - 6 - 3 / 4 * Real.pi ^ 2 + Real.pi * (Real.pi / 2 - w) +
            Real.pi / 2 * w + w ^ 2 := by
        have ha : 0 ≤ Real.pi * (Real.pi / 2 - w) := mul_nonneg Real.pi_pos.le h1
        have hb : 0 ≤ Real.pi / 2 * w := by positivity
        have hc : 0 ≤ w ^ 2 := sq_nonneg w
        nlinarith
      have h3 : 0 < 36 - 3 * Real.pi - 3 * Real.pi ^ 2 + Real.pi ^ 3 / 8 := by
        nlinarith [sq_nonneg (Real.pi - 3.14)]
      rw [hid]
      nlinarith
    have hcube_ineq : 6 * q ≤ (6 - q) * (w - w ^ 3 / 6) := by
      have hdiff :
          (6 - q) * (w - w ^ 3 / 6) - 6 * q =
            w ^ 2 / (6 * Real.pi) *
              (6 * (6 - Real.pi) - 6 * (Real.pi - 1) * w + Real.pi * w ^ 2 - w ^ 3) := by
        dsimp [q]
        field_simp [Real.pi_ne_zero]
        ring
      have hpos : 0 < (6 - q) * (w - w ^ 3 / 6) - 6 * q := by
        rw [hdiff]
        positivity
      linarith
    have hsin_gt := Real.sin_gt_sub_cube hw0
    have hsin_mul : 6 * q ≤ (6 - q) * Real.sin w :=
      hcube_ineq.trans (mul_lt_mul_of_pos_left hsin_gt h6q_pos).le
    have hsin_pos : 0 < Real.sin w :=
      Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith)
    have hdiv_le : 1 / Real.sin w ≤ (6 - q) / (6 * q) := by
      rw [div_le_div_iff₀ hsin_pos (by positivity)]
      linarith
    have hrhs : (6 - q) / (6 * q) = 1 / q - 1 / 6 := by
      field_simp [hq_pos.ne']
    rwa [hrhs] at hdiv_le
  rcases le_or_gt z (Real.pi / 2) with hz2 | hz2
  · exact hhalf z hz0 hz2
  · have hw0 : 0 < Real.pi - z := by linarith
    have hw2 : Real.pi - z ≤ Real.pi / 2 := by linarith
    have hsym : (Real.pi - z) * (1 - (Real.pi - z) / Real.pi) = z * (1 - z / Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [← Real.sin_pi_sub z, ← hsym]
    exact hhalf (Real.pi - z) hw0 hw2

private lemma sum_inv_two_mul_add_one_eq_harmonic_sub (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range N, 1 / (1 + 2 * (n : ℝ))) =
      (harmonic (2 * N - 1) : ℝ) - (1 / 2 : ℝ) * (harmonic (N - 1) : ℝ) := by
  have hdyad := Harmonic.genHarmonic_two_mul_sub_one hN 1
  rw [Harmonic.genHarmonic_one, Harmonic.genHarmonic_one,
    Harmonic.oddHarmonic_eq_sum_range] at hdyad
  have hsum :
      (∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) ^ (-1 : ℝ)) =
        ∑ n ∈ Finset.range N, 1 / (1 + 2 * (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.rpow_neg_one, one_div, add_comm]
  have htwo : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
  rw [hsum, htwo] at hdyad
  linarith

private lemma sum_inv_mul_one_sub_div_pi_eq (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range N,
        1 / ((N : ℝ) *
          ((Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) *
            (1 - (Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) / Real.pi)))) =
      (4 / Real.pi) * ((harmonic (2 * N - 1) : ℝ) - (1 / 2 : ℝ) * (harmonic (N - 1) : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpf :
      (∑ n ∈ Finset.range N,
          1 / ((N : ℝ) *
            ((Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) *
              (1 - (Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) / Real.pi)))) =
        (1 / Real.pi) *
          ((∑ n ∈ Finset.range N, 2 / (1 + 2 * (n : ℝ))) +
            ∑ n ∈ Finset.range N, 2 / (2 * (N : ℝ) - 1 - 2 * n)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hn1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    have hden1 : (1 + 2 * (n : ℝ)) ≠ 0 := by positivity
    have hden2 : (2 * (N : ℝ) - 1 - 2 * n) ≠ 0 := by linarith
    have hden_eq :
        (N : ℝ) * ((Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) *
            (1 - (Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) / Real.pi)) =
          Real.pi * (1 + 2 * (n : ℝ)) * (2 * (N : ℝ) - 1 - 2 * n) / (4 * N) := by
      field_simp [hNpos.ne', Real.pi_ne_zero]
      ring
    rw [hden_eq]
    field_simp [hNpos.ne', Real.pi_ne_zero, hden1, hden2]
    ring
  have hreflect :
      (∑ n ∈ Finset.range N, 2 / (2 * (N : ℝ) - 1 - 2 * n)) =
        ∑ n ∈ Finset.range N, 2 / (1 + 2 * (n : ℝ)) := by
    rw [← Finset.sum_range_reflect (fun n : ℕ => 2 / (2 * (N : ℝ) - 1 - 2 * n)) N]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hcast : ((N - 1 - n : ℕ) : ℝ) = (N : ℝ) - 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    congr 1
    ring
  rw [hpf, hreflect, ← two_mul]
  have hfactor :
      (1 / Real.pi) * (2 * ∑ n ∈ Finset.range N, 2 / (1 + 2 * (n : ℝ))) =
        (4 / Real.pi) * ∑ n ∈ Finset.range N, 1 / (1 + 2 * (n : ℝ)) := by
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hfactor, sum_inv_two_mul_add_one_eq_harmonic_sub N hN]

/-- Harmonic-number upper bound on the midpoint reciprocal-sine sum for any `1 ≤ N`. -/
theorem sum_inv_sin_le_harmonic (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, 1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N))) ≤
      (4 / Real.pi) * ((harmonic (2 * N - 1) : ℝ) - (1 / 2 : ℝ) * (harmonic (N - 1) : ℝ)) := by
  rw [← sum_inv_mul_one_sub_div_pi_eq N hN]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mem_range] at hn
  set z : ℝ := Real.pi * (2 * (n : ℝ) + 1) / (2 * N)
  have hz0 : 0 < z := by positivity
  have hzpi : z < Real.pi := by
    dsimp [z]
    rw [div_lt_iff₀ (by positivity)]
    have hn1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    nlinarith [Real.pi_pos]
  have hsin := mul_one_sub_div_pi_le_sin hz0.le hzpi.le
  have hq_pos : 0 < (N : ℝ) * (z * (1 - z / Real.pi)) := by
    have h1 : 0 < 1 - z / Real.pi := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hzpi)
    positivity
  exact one_div_le_one_div_of_le hq_pos (mul_le_mul_of_nonneg_left hsin hNpos.le)

/-! ### Logarithmic Peak-Amplitude Bound and Asymptotic Limit -/

private lemma log_diff_sub_log_eq {N : ℕ} (hN : 2 ≤ N) :
    Real.log (2 * (N : ℝ) - 1) - (1 / 2 : ℝ) * Real.log ((N : ℝ) - 1) -
        (1 / 2 : ℝ) * Real.log N - Real.log 2 =
      (1 / 2 : ℝ) * Real.log (1 + 1 / (4 * (N : ℝ) * ((N : ℝ) - 1))) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2N1 : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hN1 : 0 < (N : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hpow1 : 2 * Real.log (2 * (N : ℝ) - 1) = Real.log ((2 * (N : ℝ) - 1) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  have hpow2 : 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  have hcomb :
      2 * (Real.log (2 * (N : ℝ) - 1) - (1 / 2 : ℝ) * Real.log ((N : ℝ) - 1) -
          (1 / 2 : ℝ) * Real.log N - Real.log 2) =
        Real.log (1 + 1 / (4 * (N : ℝ) * ((N : ℝ) - 1))) := by
    have hlin :
        2 * (Real.log (2 * (N : ℝ) - 1) - (1 / 2 : ℝ) * Real.log ((N : ℝ) - 1) -
            (1 / 2 : ℝ) * Real.log N - Real.log 2) =
          2 * Real.log (2 * (N : ℝ) - 1) - Real.log ((N : ℝ) - 1) - Real.log N -
            2 * Real.log 2 := by
      ring
    rw [hlin, hpow1, hpow2, ← Real.log_div (by positivity) hN1.ne',
      ← Real.log_div (by positivity) hN0.ne', ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [hN1.ne', hN0.ne']
    ring
  linarith

private lemma sum_inv_sin_le_log_of_five_le {N : ℕ} (hN : 5 ≤ N) :
    ∑ n ∈ Finset.range N, 1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N))) ≤
      (2 / Real.pi) * Real.log N + (4 / Real.pi) * Real.log 2 +
        (2 / Real.pi) * Real.eulerMascheroniConstant := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN5 : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1R : 0 < (N : ℝ) - 1 := by linarith
  have h2N1R : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hsum_step :
      (∑ n ∈ Finset.range N, 1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N)))) ≤
        (4 / Real.pi) * ((harmonic (2 * N - 1) : ℝ) - (1 / 2 : ℝ) * (harmonic (N - 1) : ℝ)) -
          1 / 6 := by
    have hle :
        (∑ n ∈ Finset.range N, 1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N)))) ≤
          ∑ n ∈ Finset.range N,
            (1 / ((N : ℝ) *
              ((Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) *
                (1 - (Real.pi * (2 * (n : ℝ) + 1) / (2 * N)) / Real.pi))) -
              1 / (6 * (N : ℝ))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_range] at hn
      set z : ℝ := Real.pi * (2 * (n : ℝ) + 1) / (2 * N)
      have hz0 : 0 < z := by positivity
      have hzpi : z < Real.pi := by
        dsimp [z]
        rw [div_lt_iff₀ (by positivity)]
        have hn1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      have hinv := inv_sin_le_inv_mul_one_sub_div_pi_sub hz0 hzpi
      have hdiv := div_le_div_of_nonneg_right hinv hNpos.le
      have h1 : 1 / ((N : ℝ) * Real.sin z) = (1 / Real.sin z) / N := by
        rw [div_div, mul_comm (N : ℝ)]
      have h2 :
          (1 / (z * (1 - z / Real.pi)) - 1 / 6) / N =
            1 / ((N : ℝ) * (z * (1 - z / Real.pi))) - 1 / (6 * (N : ℝ)) := by
        rw [sub_div, div_div, mul_comm (z * (1 - z / Real.pi)) (N : ℝ), div_div (1 : ℝ) 6 (N : ℝ)]
      exact h1.trans_le (hdiv.trans_eq h2)
    rw [Finset.sum_sub_distrib, sum_inv_mul_one_sub_div_pi_eq N hN1, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hle
    have hsixth : (N : ℝ) * (1 / (6 * (N : ℝ))) = 1 / 6 := by
      field_simp [hNpos.ne']
    rwa [hsixth] at hle
  have hH_upper :
      (harmonic (2 * N - 1) : ℝ) ≤
        Real.log (2 * (N : ℝ) - 1) + Real.eulerMascheroniConstant + 1 / (2 * (N : ℝ) - 1) := by
    have hge := Real.genEulerSeq_sub_genEulerConstant_le zero_lt_one (by omega : 1 ≤ 2 * N - 1)
    rw [Real.genEulerSeq_one_left (by omega : 1 ≤ 2 * N - 1), Real.genEulerConstant_one,
      Real.rpow_neg_one, ← one_div] at hge
    have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at hge
    linarith
  have hH_lower :
      Real.log ((N : ℝ) - 1) + Real.eulerMascheroniConstant ≤ (harmonic (N - 1) : ℝ) := by
    have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (N - 1)
    rw [Real.eulerMascheroniSeq'] at hlt
    have hne : N - 1 ≠ 0 := by omega
    simp only [hne, ite_false] at hlt
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN1, Nat.cast_one]
    rw [hcast] at hlt
    linarith
  have hlog_bound :
      Real.log (2 * (N : ℝ) - 1) - (1 / 2 : ℝ) * Real.log ((N : ℝ) - 1) ≤
        (1 / 2 : ℝ) * Real.log N + Real.log 2 + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1)) := by
    have hpos : 0 < 1 + 1 / (4 * (N : ℝ) * ((N : ℝ) - 1)) := by positivity
    have hlog1 :
        Real.log (1 + 1 / (4 * (N : ℝ) * ((N : ℝ) - 1))) ≤
          1 / (4 * (N : ℝ) * ((N : ℝ) - 1)) := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hhalf :
        (1 / 2 : ℝ) * (1 / (4 * (N : ℝ) * ((N : ℝ) - 1))) =
          1 / (8 * (N : ℝ) * ((N : ℝ) - 1)) := by
      field_simp
      ring
    have hdiff := log_diff_sub_log_eq hN2
    linarith
  have hharm_bound :
      (harmonic (2 * N - 1) : ℝ) - (1 / 2 : ℝ) * (harmonic (N - 1) : ℝ) ≤
        (1 / 2 : ℝ) * Real.log N + Real.log 2 + (1 / 2 : ℝ) * Real.eulerMascheroniConstant +
          (1 / (2 * (N : ℝ) - 1) + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1))) := by
    linarith
  have herr_le :
      (4 / Real.pi) * (1 / (2 * (N : ℝ) - 1) + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1))) ≤ 1 / 6 := by
    have h1 : 1 / (2 * (N : ℝ) - 1) ≤ 1 / 9 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / (8 * (N : ℝ) * ((N : ℝ) - 1)) ≤ 1 / 160 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have h4pi : 4 / Real.pi ≤ 4 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le
    have hsum_nonneg : 0 ≤ 1 / (2 * (N : ℝ) - 1) + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1)) := by
      positivity
    calc
      (4 / Real.pi) * (1 / (2 * (N : ℝ) - 1) + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1)))
          ≤ (4 / 3) * (1 / 9 + 1 / 160) := by
            exact mul_le_mul h4pi (by linarith) hsum_nonneg (by norm_num)
      _ ≤ 1 / 6 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_left hharm_bound (by positivity : 0 ≤ 4 / Real.pi)
  have hdist :
      (4 / Real.pi) *
          ((1 / 2 : ℝ) * Real.log N + Real.log 2 + (1 / 2 : ℝ) * Real.eulerMascheroniConstant +
            (1 / (2 * (N : ℝ) - 1) + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1)))) =
        (2 / Real.pi) * Real.log N + (4 / Real.pi) * Real.log 2 +
          (2 / Real.pi) * Real.eulerMascheroniConstant +
          (4 / Real.pi) * (1 / (2 * (N : ℝ) - 1) + 1 / (8 * (N : ℝ) * ((N : ℝ) - 1))) := by
    ring
  rw [hdist] at hscaled
  linarith

/-- Explicit non-asymptotic logarithmic upper bound on the midpoint reciprocal-sine sum for
every odd `N`. -/
theorem sum_inv_sin_le_log (N : ℕ) (hN : Odd N) :
    ∑ n ∈ Finset.range N, 1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N))) ≤
      (2 / Real.pi) * Real.log N + (4 / Real.pi) * Real.log 2 +
        (2 / Real.pi) * Real.eulerMascheroniConstant := by
  rcases eq_or_ne N 1 with rfl | hN1
  · simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, Real.log_one,
      mul_zero, zero_add]
    have harg : Real.pi * 1 / (2 * 1) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    have hlhs : 1 / ((1 : ℝ) * 1) = 1 := by norm_num
    have hrhs :
        (4 / Real.pi) * Real.log 2 + (2 / Real.pi) * Real.eulerMascheroniConstant =
          (4 * Real.log 2 + 2 * Real.eulerMascheroniConstant) / Real.pi := by
      ring
    rw [hlhs, hrhs, le_div_iff₀ Real.pi_pos]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hgamma : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
    linarith
  · rcases eq_or_ne N 3 with rfl | hN3
    · have hlhs :
          (∑ n ∈ Finset.range 3,
              1 / (((3 : ℕ) : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * (3 : ℕ))))) =
            5 / 3 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have ha : Real.pi * (2 * ((0 : ℕ) : ℝ) + 1) / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by
          push_cast
          ring
        have hb : Real.pi * (2 * ((1 : ℕ) : ℝ) + 1) / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 2 := by
          push_cast
          ring
        have hc :
            Real.pi * (2 * ((2 : ℕ) : ℝ) + 1) / (2 * ((3 : ℕ) : ℝ)) = Real.pi - Real.pi / 6 := by
          push_cast
          ring
        rw [ha, hb, hc, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_two]
        norm_num
      rw [hlhs]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
      have hlog3 : 1 < Real.log 3 := by
        have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        simpa using Real.log_lt_log (Real.exp_pos 1) hexp
      have hgamma : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
      have hrhs :
          (2 / Real.pi) * Real.log (3 : ℕ) + (4 / Real.pi) * Real.log 2 +
              (2 / Real.pi) * Real.eulerMascheroniConstant =
            (2 * Real.log 3 + 4 * Real.log 2 + 2 * Real.eulerMascheroniConstant) / Real.pi := by
        norm_num
        ring
      rw [hrhs, le_div_iff₀ Real.pi_pos]
      linarith
    · have hN5 : 5 ≤ N := by
        obtain ⟨k, rfl⟩ := hN
        omega
      exact sum_inv_sin_le_log_of_five_le hN5

/-- Asymptotic convergence of `H_{2N - 1} - (1 / 2) * H_{N - 1}` to
`(1 / 2) * log N + log 2 + (1 / 2) * gamma`. -/
theorem tendsto_harmonic_diff_sub_log :
    Filter.Tendsto
      (fun N : ℕ =>
        ((harmonic (2 * N - 1) : ℝ) - (1 / 2 : ℝ) * (harmonic (N - 1) : ℝ)) -
          ((1 / 2 : ℝ) * Real.log N + Real.log 2 + (1 / 2 : ℝ) * Real.eulerMascheroniConstant))
      Filter.atTop (nhds 0) := by
  have ht2 :
      Filter.Tendsto (fun N : ℕ => 2 * N - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩
  have ht1 :
      Filter.Tendsto (fun N : ℕ => N - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩
  have h1 := Real.tendsto_harmonic_sub_log.comp ht2
  have h2 := Real.tendsto_harmonic_sub_log.comp ht1
  have hharm :
      Filter.Tendsto
        (fun N : ℕ =>
          ((harmonic (2 * N - 1) : ℝ) - Real.log ((2 * N - 1 : ℕ) : ℝ)) -
            (1 / 2 : ℝ) * ((harmonic (N - 1) : ℝ) - Real.log ((N - 1 : ℕ) : ℝ)) -
            (1 / 2 : ℝ) * Real.eulerMascheroniConstant)
        Filter.atTop (nhds 0) := by
    have hlim :
        Real.eulerMascheroniConstant - (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
          (1 / 2 : ℝ) * Real.eulerMascheroniConstant = 0 := by
      ring
    rw [← hlim]
    exact ((h1.sub (h2.const_mul (1 / 2 : ℝ))).sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.eulerMascheroniConstant)))
  have hlog :
      Filter.Tendsto
        (fun N : ℕ => (1 / 2 : ℝ) * Real.log (1 + 1 / (4 * (N : ℝ) * ((N : ℝ) - 1))))
        Filter.atTop (nhds 0) := by
    have hden :
        Filter.Tendsto (fun N : ℕ => 4 * (N : ℝ) * ((N : ℝ) - 1)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨K, hK⟩ := exists_nat_gt (max b 2)
      refine ⟨K + 2, fun n hn => ?_⟩
      have hnK : (K : ℝ) + 2 ≤ n := by exact_mod_cast hn
      have hbK : b < K := lt_of_le_of_lt (le_max_left _ _) hK
      have h2K : (2 : ℝ) < K := lt_of_le_of_lt (le_max_right _ _) hK
      nlinarith
    have hinv :
        Filter.Tendsto (fun N : ℕ => 1 + 1 / (4 * (N : ℝ) * ((N : ℝ) - 1)))
          Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
    rw [add_zero] at hinv
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    simpa using (hcont.tendsto.comp hinv).const_mul (1 / 2 : ℝ)
  simpa using (hharm.add hlog).congr' (by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast1, hcast2, ← log_diff_sub_log_eq hN]
    ring)

/-- Pointwise Dirichlet-kernel modulus sum bound on the amplitude of `zcLowPass N u T`. -/
theorem norm_zcLowPass_le_sum_abs_dirichletKernel (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ}
    (hT : T ≠ 0) (t : ℝ) :
    ‖zcLowPass N u T t‖ ≤ ∑ n ∈ Finset.range N, |zcDirichletKernel N (t / T - n / N)| := by
  rw [zcLowPass_eq_sum_dirichletKernel N hN u hT t]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, norm_zcSeq, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Explicit non-asymptotic peak-amplitude upper bound for `zcLowPass N u T` for all odd `N`:
`‖zcLowPass N u T t‖ ≤ (2 / pi) * log N + (4 / pi) * log 2 + (2 / pi) * gamma`. -/
theorem norm_zcLowPass_le_log_eulerMascheroni (N : ℕ) (hN : Odd N) (u : ℤ) {T : ℝ}
    (hT : T ≠ 0) (t : ℝ) :
    ‖zcLowPass N u T t‖ ≤
      (2 / Real.pi) * Real.log N + (4 / Real.pi) * Real.log 2 +
        (2 / Real.pi) * Real.eulerMascheroniConstant := by
  calc
    ‖zcLowPass N u T t‖
        ≤ ∑ n ∈ Finset.range N, |zcDirichletKernel N (t / T - n / N)| :=
          norm_zcLowPass_le_sum_abs_dirichletKernel N hN u hT t
    _ ≤ ∑ n ∈ Finset.range N, |zcDirichletKernel N ((2 * n + 1 : ℝ) / (2 * N))| :=
          sum_abs_zcDirichletKernel_le_midpoint N hN (t / T)
    _ = ∑ n ∈ Finset.range N,
          1 / ((N : ℝ) * Real.sin (Real.pi * (2 * n + 1) / (2 * N))) :=
          sum_abs_zcDirichletKernel_midpoint_eq N hN
    _ ≤ (2 / Real.pi) * Real.log N + (4 / Real.pi) * Real.log 2 +
          (2 / Real.pi) * Real.eulerMascheroniConstant :=
          sum_inv_sin_le_log N hN

/-- Asymptotic `O(log N)` peak-amplitude growth bound for odd-length low-pass Zadoff--Chu signals
`zcLowPass (2 * k + 1) u T`. -/
theorem isBigO_zcLowPass_log (u : ℤ) {T : ℝ} (hT : T ≠ 0) :
    (fun k : ℕ => ⨆ t : ℝ, ‖zcLowPass (2 * k + 1) u T t‖) =O[Filter.atTop]
      (fun k : ℕ => Real.log (2 * k + 1)) := by
  have hconst_nonneg :
      0 ≤ (4 / Real.pi) * Real.log 2 + (2 / Real.pi) * Real.eulerMascheroniConstant := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hgamma : 0 ≤ Real.eulerMascheroniConstant :=
      le_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant.le
    positivity
  refine Asymptotics.isBigO_iff.mpr
    ⟨(2 / Real.pi) + (4 / Real.pi) * Real.log 2 + (2 / Real.pi) * Real.eulerMascheroniConstant,
      ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  set N : ℕ := 2 * k + 1
  have hNodd : Odd N := ⟨k, rfl⟩
  have hBdd : BddAbove (Set.range fun t : ℝ => ‖zcLowPass N u T t‖) :=
    ⟨_, Set.forall_mem_range.mpr fun t => norm_zcLowPass_le_log_eulerMascheroni N hNodd u hT t⟩
  have hnonneg : 0 ≤ ⨆ t : ℝ, ‖zcLowPass N u T t‖ :=
    le_ciSup_of_le hBdd 0 (norm_nonneg _)
  have hsup :
      ⨆ t : ℝ, ‖zcLowPass N u T t‖ ≤
        (2 / Real.pi) * Real.log N + (4 / Real.pi) * Real.log 2 +
          (2 / Real.pi) * Real.eulerMascheroniConstant :=
    ciSup_le fun t => norm_zcLowPass_le_log_eulerMascheroni N hNodd u hT t
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by
    dsimp [N]
    exact_mod_cast (by omega : 3 ≤ 2 * k + 1)
  have hexp3 : Real.exp 1 ≤ (N : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
  have h1log : 1 ≤ Real.log N := by
    simpa using Real.log_le_log (Real.exp_pos 1) hexp3
  have hNcast : (N : ℝ) = 2 * (k : ℝ) + 1 := by
    dsimp [N]
    push_cast
    rfl
  rw [hNcast] at hsup h1log
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc
    ⨆ t : ℝ, ‖zcLowPass (2 * k + 1) u T t‖
        ≤ (2 / Real.pi) * Real.log (2 * (k : ℝ) + 1) +
            ((4 / Real.pi) * Real.log 2 + (2 / Real.pi) * Real.eulerMascheroniConstant) * 1 := by
          linarith
    _ ≤ (2 / Real.pi) * Real.log (2 * (k : ℝ) + 1) +
          ((4 / Real.pi) * Real.log 2 + (2 / Real.pi) * Real.eulerMascheroniConstant) *
            Real.log (2 * (k : ℝ) + 1) := by
          gcongr
    _ = ((2 / Real.pi) + (4 / Real.pi) * Real.log 2 +
          (2 / Real.pi) * Real.eulerMascheroniConstant) * Real.log (2 * (k : ℝ) + 1) := by
          ring

end Papers.arxiv_2311_01035

end

