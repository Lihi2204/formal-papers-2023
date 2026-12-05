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

public import Papers.arxiv_2306_12565.TrigonometricProducts
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Branch-Cut Trigonometric Products (Examples 8 and 9)

Real-domain proofs and complex branch-cut counterexamples for Examples 8 and 9 from Robert
Reynolds, *Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2306_12565.prod_alternating_exp_csec_sin_ratio` (Example 8, sharp real form)
- `Papers.arxiv_2306_12565.ex8_complex_counterexample` (Example 8, complex counterexample)
- `Papers.arxiv_2306_12565.prod_alternating_sin_ratio_quarter_half_one`
  (Example 9, sharp real form)
- `Papers.arxiv_2306_12565.ex9_complex_counterexample` (Example 9, complex counterexample)

## Source correspondence (`main.tex`)

- `main.tex:313-336` (Example 8), `main.tex:341-357` (Example 9).

## Formalization Notes

For general complex `x, b` (`Example 8`) and `x` (`Example 9`), principal-branch half-integer
powers `z ^ ((-1)^j / 2)` fail to multiply as `(∏ z_j) ^ (1/2)`. The real-parameter theorems
hold unconditionally under standard nonvanishing assumptions, and `ex8_complex_counterexample` /
`ex9_complex_counterexample` exhibit explicit complex non-real counterexamples.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-! ### Real-positivity lifting and shared branch-cut helpers -/

/-- Real-valued sine ratio `(sin t - 1) / (sin t + 1)`. -/
noncomputable def realSinRatio (t : ℝ) : ℝ :=
  (Real.sin t - 1) / (Real.sin t + 1)

/-- Definitional unfolding lemma for `realSinRatio`. -/
lemma realSinRatio_def (t : ℝ) : realSinRatio t = (Real.sin t - 1) / (Real.sin t + 1) := by
  rw [realSinRatio]

/-- Compatibility between `sinRatio` on real arguments and `realSinRatio`. -/
lemma sinRatio_ofReal (t : ℝ) : sinRatio (t : ℂ) = (realSinRatio t : ℂ) := by
  rw [sinRatio_def, realSinRatio_def]; push_cast; rfl

private lemma cos_ofReal_mul_ne_zero (n : ℕ) {r : ℝ}
    (hr : Real.cos ((2 * (n : ℝ) + 1) * r) ≠ 0) :
    Complex.cos ((2 * (n : ℂ) + 1) * (r : ℂ)) ≠ 0 := by
  intro h0; apply hr; apply Complex.ofReal_injective; simpa [Complex.ofReal_cos] using h0

private lemma real_cos_pi_div_add_ne_zero (n : ℕ) {x : ℝ}
    (hx : Real.cos ((2 * (n : ℝ) + 1) * x) ≠ 0) (j : ℕ) :
    Real.cos (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 1) + x) ≠ 0 := by
  have h := cos_pi_div_add_ne_zero n (cos_ofReal_mul_ne_zero n hx) j
  intro h0; apply h; rw [← Complex.ofReal_inj] at h0; simpa [Complex.ofReal_cos] using h0

/-- For real `t` with `Real.cos t ≠ 0`, `realSinRatio t` is strictly negative. -/
lemma realSinRatio_neg {t : ℝ} (ht : Real.cos t ≠ 0) : realSinRatio t < 0 := by
  have hsq : Real.sin t ^ 2 < 1 := by
    have h1 := Real.sin_sq_add_cos_sq t
    have hc : 0 < Real.cos t ^ 2 := sq_pos_of_ne_zero ht
    linarith
  have habs : |Real.sin t| < 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (Real.sin t)]
  rw [realSinRatio_def]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (abs_lt.mp habs).2) (by linarith [(abs_lt.mp habs).1])

private lemma prod_pos_cpow_mul_neg_one_pow {N : ℕ} (f : ℕ → ℝ) (g : ℝ)
    (hf : ∀ j ∈ Finset.range N, 0 < f j) (hg : 0 < g) (n : ℕ) (w : ℂ)
    (hprod : ∏ j ∈ Finset.range N, (f j : ℂ) ^ ((-1 : ℤ) ^ j) = (g : ℂ) ^ ((-1 : ℤ) ^ n)) :
    ∏ j ∈ Finset.range N, (f j : ℂ) ^ (w * (-1 : ℂ) ^ j) = (g : ℂ) ^ (w * (-1 : ℂ) ^ n) := by
  have hreal : ∏ j ∈ Finset.range N, f j ^ ((-1 : ℤ) ^ j) = g ^ ((-1 : ℤ) ^ n) := by
    apply Complex.ofReal_injective; simpa [← Complex.ofReal_zpow] using hprod
  have hlog : ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * Real.log (f j) =
      (-1 : ℝ) ^ n * Real.log g := by
    have h1 := congrArg Real.log hreal
    rw [Real.log_prod (fun j hj ↦ zpow_ne_zero _ (ne_of_gt (hf j hj)))] at h1
    simp_rw [Real.log_zpow] at h1; simpa using h1
  have hlhs : ∏ j ∈ Finset.range N, (f j : ℂ) ^ (w * (-1 : ℂ) ^ j) =
      Complex.exp (w * ((∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * Real.log (f j) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hf j hj))),
      ← Complex.ofReal_log (le_of_lt (hf j hj))]
    congr 1; push_cast; ring
  rw [hlhs, hlog, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hg)),
    ← Complex.ofReal_log (le_of_lt hg)]
  congr 1; ring

/-- Complex-power lifting of alternating odd-power `sinRatio` products for real parameters. -/
lemma prod_realSinRatio_pow_div_cpow (n : ℕ) {a b : ℝ}
    (ha : Real.cos ((2 * (n : ℝ) + 1) * a) ≠ 0)
    (hb : Real.cos ((2 * (n : ℝ) + 1) * b) ≠ 0)
    (p q : ℕ) (hp : Odd p) (hq : Odd q) (w : ℂ) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (a : ℂ)) ^ p /
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (b : ℂ)) ^ q) ^
        (w * (-1 : ℂ) ^ j) =
      (sinRatio ((2 * (n : ℂ) + 1) * (a : ℂ)) ^ p /
        sinRatio ((2 * (n : ℂ) + 1) * (b : ℂ)) ^ q) ^ (w * (-1 : ℂ) ^ n) := by
  let f : ℕ → ℝ := fun j ↦
    realSinRatio (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 1) + a) ^ p /
    realSinRatio (Real.pi * (j : ℝ) / (2 * (n : ℝ) + 1) + b) ^ q
  let g : ℝ := realSinRatio ((2 * (n : ℝ) + 1) * a) ^ p /
    realSinRatio ((2 * (n : ℝ) + 1) * b) ^ q
  have hf_eq : ∀ j : ℕ, (f j : ℂ) =
      sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (a : ℂ)) ^ p /
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (b : ℂ)) ^ q := fun j ↦ by
    dsimp [f]; push_cast; simp_rw [← sinRatio_ofReal]; push_cast; rfl
  have hg_eq : (g : ℂ) =
      sinRatio ((2 * (n : ℂ) + 1) * (a : ℂ)) ^ p /
        sinRatio ((2 * (n : ℂ) + 1) * (b : ℂ)) ^ q := by
    dsimp [g]; push_cast; simp_rw [← sinRatio_ofReal]; push_cast; rfl
  have hprod : ∏ j ∈ Finset.range (2 * n + 1), (f j : ℂ) ^ ((-1 : ℤ) ^ j) =
      (g : ℂ) ^ ((-1 : ℤ) ^ n) := by
    simp_rw [hf_eq, hg_eq]
    simpa only [zpow_natCast] using prod_sinRatio_div_zpow n (cos_ofReal_mul_ne_zero n ha)
      (cos_ofReal_mul_ne_zero n hb) p q
  have hcp := prod_pos_cpow_mul_neg_one_pow f g
    (fun j _ ↦ div_pos_of_neg_of_neg
      (hp.pow_neg (realSinRatio_neg (real_cos_pi_div_add_ne_zero n ha j)))
      (hq.pow_neg (realSinRatio_neg (real_cos_pi_div_add_ne_zero n hb j))))
    (div_pos_of_neg_of_neg (hp.pow_neg (realSinRatio_neg ha)) (hq.pow_neg (realSinRatio_neg hb)))
    n w hprod
  simpa only [hf_eq, hg_eq] using hcp

private lemma odd_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ (2 * n + 1) = -1 :=
  Odd.neg_one_pow ⟨n, rfl⟩

private lemma neg_one_zpow_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ ((-1 : ℤ) ^ n) = -1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Even.neg_one_pow ⟨k, rfl⟩, zpow_one]
  · rw [Odd.neg_one_pow ⟨k, rfl⟩, zpow_neg_one, inv_neg, inv_one]

private lemma prod_range_zpow_neg_one_pow {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n + 1), c ^ ((-1 : ℤ) ^ j) = c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Odd.neg_one_pow ⟨k, rfl⟩,
      Even.neg_one_pow ⟨k + 1, by ring⟩, zpow_neg_one, zpow_one, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]

private lemma arg_ne_pi_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.arg ≠ Real.pi := fun h ↦ by
  have hpi := Complex.arg_eq_pi_iff.mp h
  rcases Complex.mem_slitPlane_iff.mp hz with hr | hi
  · linarith
  · exact hi hpi.2

private lemma cpow_half_sq_eq_self {u : ℂ} (hu : 0 < u.re) : (u ^ 2) ^ (1 / 2 : ℂ) = u := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  let w : ℂ := (u ^ 2) ^ (1 / 2 : ℂ)
  have hw2 : w ^ 2 = u ^ 2 := by
    dsimp [w]; rw [sq, ← Complex.cpow_add _ _ hu2, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      Complex.cpow_one]
  have hslit : u ^ 2 ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr ?_
    by_cases him : (u ^ 2).im = 0
    · left
      have hre_im : (u ^ 2).im = 2 * u.re * u.im := by simp [sq, Complex.mul_im]; ring
      have hu_im : u.im = 0 := by
        rcases mul_eq_zero.mp (by rw [← hre_im, him] : 2 * u.re * u.im = 0) with h | h
        · linarith
        · exact h
      rw [show (u ^ 2).re = u.re ^ 2 - u.im ^ 2 by simp [sq, Complex.mul_re], hu_im]
      nlinarith
    · right; exact him
  have harg : (u ^ 2).arg ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne (arg_ne_pi_of_mem_slitPlane hslit)⟩
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_re]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu2) _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2]⟩)
  rcases mul_eq_zero.mp (by linear_combination hw2 : (w - u) * (w + u) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso; have hr := congrArg Complex.re h
    rw [Complex.add_re, Complex.zero_re] at hr; linarith

private lemma arg_pos_of_pos_im {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Set.Ioo 0 Real.pi := by
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]; exact div_pos hz (norm_pos_iff.mpr (fun h ↦ by simp [h] at hz))
  have hlt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  refine ⟨?_, hlt⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hneg
  · rw [h0, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
  · have hsin_neg := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
      (by linarith [Complex.neg_pi_lt_arg z])
    rw [Real.sin_neg] at hsin_neg; linarith

private lemma cpow_half_pos_im {z : ℂ} (hz : 0 < z.im) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ 0 < (z ^ (1 / 2 : ℂ)).im := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg := arg_pos_of_pos_im hz
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_re,
    Complex.cpow_ofReal_im]
  exact ⟨mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2]⟩),
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [harg.1]) (by linarith [harg.2, Real.pi_pos]))⟩

private lemma cpow_half_neg_im {z : ℂ} (hz : z.im < 0) :
    0 < (z ^ (1 / 2 : ℂ)).re ∧ (z ^ (1 / 2 : ℂ)).im < 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hsin : Real.sin z.arg < 0 := by
    rw [Complex.sin_arg]; exact div_neg_of_neg_of_pos hz (norm_pos_iff.mpr hz0)
  have hneg : z.arg < 0 := by
    by_contra hge; push Not at hge
    have hle : z.arg ≤ Real.pi := Complex.arg_le_pi z
    rcases eq_or_lt_of_le hle with hpi | hlt
    · rw [hpi, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
    · rcases eq_or_lt_of_le hge with h0 | hpos
      · rw [← h0, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
      · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_re,
    Complex.cpow_ofReal_im]
  refine ⟨mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩), ?_⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(z.arg * (1 / 2)))
    (by linarith [Real.pi_pos] : -(z.arg * (1 / 2)) < Real.pi)
  rw [Real.sin_neg] at hs
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _) (by linarith)

/-! ### Example 8 (`main.tex:313-336`) -/

private lemma ex8_exp_part (n : ℕ) {x b : ℂ} (hb : b ≠ 0)
    (hx1 : Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0)
    (hx2 : Complex.cos ((2 * (n : ℂ) + 1) * (x / b)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      Complex.exp (-2 * (-1 : ℂ) ^ j *
        csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x) *
        csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b) *
        Complex.sin ((-1 + b) * x / (2 * b)) *
        Complex.sin (1 / 2 * (2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x + x / b))) =
      Complex.exp (2 * (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) *
        (Complex.cos (x + 2 * (n : ℂ) * x) - Complex.cos ((x + 2 * (n : ℂ) * x) / b)) /
        (Complex.cos ((-1 + b) * (x + 2 * (n : ℂ) * x) / b) +
          Complex.cos ((1 + b) * (x + 2 * (n : ℂ) * x) / b))) := by
  rw [← Complex.exp_sum]; congr 1
  have hsum_term : ∑ j ∈ Finset.range (2 * n + 1),
      -2 * (-1 : ℂ) ^ j *
        csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x) *
        csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b) *
        Complex.sin ((-1 + b) * x / (2 * b)) *
        Complex.sin (1 / 2 * (2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x + x / b)) =
      (∑ j ∈ Finset.range (2 * n + 1), (-1 : ℂ) ^ j *
        csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / b)) -
      (∑ j ∈ Finset.range (2 * n + 1), (-1 : ℂ) ^ j *
        csec ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set A : ℂ := (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x
    set B : ℂ := (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / b
    have hcosA : Complex.cos A ≠ 0 := cos_pi_div_add_ne_zero n hx1 j
    have hcosB : Complex.cos B ≠ 0 := cos_pi_div_add_ne_zero n hx2 j
    have h1 : 2 * Complex.sin ((A - B) / 2) * Complex.sin ((A + B) / 2) =
        Complex.cos B - Complex.cos A := by
      have hs := Complex.cos_sub ((A + B) / 2) ((A - B) / 2)
      have ha := Complex.cos_add ((A + B) / 2) ((A - B) / 2)
      rw [show (A + B) / 2 - (A - B) / 2 = B by ring] at hs
      rw [show (A + B) / 2 + (A - B) / 2 = A by ring] at ha
      linear_combination ha - hs
    rw [show (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x = A by dsimp [A]; ring,
      show (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b = B by dsimp [B]; ring,
      show (-1 + b) * x / (2 * b) = (A - B) / 2 by dsimp [A, B]; field_simp [hb]; ring,
      show 1 / 2 * (2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x + x / b) =
        (A + B) / 2 by dsimp [A, B]; ring,
      show -2 * (-1 : ℂ) ^ j * csec A * csec B *
        Complex.sin ((A - B) / 2) * Complex.sin ((A + B) / 2) =
        -((-1 : ℂ) ^ j * csec A * csec B *
          (2 * Complex.sin ((A - B) / 2) * Complex.sin ((A + B) / 2))) by ring,
      h1, csec_eq_inv_cos, csec_eq_inv_cos]
    field_simp [hcosA, hcosB]; ring
  rw [hsum_term, sum_alternating_csec n hx2, sum_alternating_csec n hx1]
  set U : ℂ := x + 2 * (n : ℂ) * x
  set V : ℂ := (x + 2 * (n : ℂ) * x) / b
  have hcosU : Complex.cos U ≠ 0 := by
    rwa [show U = (2 * (n : ℂ) + 1) * x by dsimp [U]; ring]
  have hcosV : Complex.cos V ≠ 0 := by
    rwa [show V = (2 * (n : ℂ) + 1) * (x / b) by dsimp [V]; ring]
  have hcos_sum : Complex.cos (U - V) + Complex.cos (U + V) =
      2 * Complex.cos U * Complex.cos V := by rw [Complex.cos_sub U V, Complex.cos_add U V]; ring
  rw [show 2 * x * (n : ℂ) + x = U by dsimp [U]; ring,
    show 2 * (x / b) * (n : ℂ) + x / b = V by dsimp [V]; ring,
    show (-1 + b) * U / b = U - V by dsimp [U, V]; field_simp [hb]; ring,
    show (1 + b) * U / b = U + V by dsimp [U, V]; field_simp [hb]; ring,
    hcos_sum, csec_eq_inv_cos, csec_eq_inv_cos]
  field_simp [hcosU, hcosV]; ring

/-- **Example 8 (`main.tex:313-336`)**: mixed finite product of exponential secant/sine terms
and half-integer alternating sine-ratio powers for real parameters `x, b` (`b ≠ 0`). -/
theorem prod_alternating_exp_csec_sin_ratio (n : ℕ) {x b : ℝ} (hb : b ≠ 0)
    (hx1 : Real.cos ((2 * (n : ℝ) + 1) * x) ≠ 0)
    (hx2 : Real.cos ((2 * (n : ℝ) + 1) * (x / b)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      Complex.exp (-2 * (-1 : ℂ) ^ j *
        csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (x : ℂ)) *
        csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (x : ℂ) / (b : ℂ)) *
        Complex.sin ((-1 + (b : ℂ)) * (x : ℂ) / (2 * (b : ℂ))) *
        Complex.sin (1 / 2 * (2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) +
          (x : ℂ) + (x : ℂ) / (b : ℂ)))) *
      (((-1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (x : ℂ))) *
          (1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) +
            (x : ℂ) / (b : ℂ)))) /
        ((1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + (x : ℂ))) *
          (-1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) +
            (x : ℂ) / (b : ℂ))))) ^ ((-1 : ℂ) ^ j / 2) =
      Complex.exp (2 * (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) *
        (Complex.cos ((x : ℂ) + 2 * (n : ℂ) * (x : ℂ)) -
          Complex.cos (((x : ℂ) + 2 * (n : ℂ) * (x : ℂ)) / (b : ℂ))) /
        (Complex.cos ((-1 + (b : ℂ)) * ((x : ℂ) + 2 * (n : ℂ) * (x : ℂ)) / (b : ℂ)) +
          Complex.cos ((1 + (b : ℂ)) * ((x : ℂ) + 2 * (n : ℂ) * (x : ℂ)) / (b : ℂ)))) *
      (((-1 + Complex.sin ((x : ℂ) + 2 * (n : ℂ) * (x : ℂ))) *
          (1 + Complex.sin (((x : ℂ) + 2 * (n : ℂ) * (x : ℂ)) / (b : ℂ)))) /
        ((1 + Complex.sin ((x : ℂ) + 2 * (n : ℂ) * (x : ℂ))) *
          (-1 + Complex.sin (((x : ℂ) + 2 * (n : ℂ) * (x : ℂ)) / (b : ℂ))))) ^
        ((-1 : ℂ) ^ n / 2) := by
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hx1_c := cos_ofReal_mul_ne_zero n hx1
  have hx2_c : Complex.cos ((2 * (n : ℂ) + 1) * ((x : ℂ) / (b : ℂ))) ≠ 0 := by
    simpa [Complex.ofReal_div] using cos_ofReal_mul_ne_zero n hx2
  rw [Finset.prod_mul_distrib]; congr 1
  · exact ex8_exp_part n hb_c hx1_c hx2_c
  · have hcp := prod_realSinRatio_pow_div_cpow n hx1 hx2 1 1 odd_one odd_one (1 / 2)
    simp only [pow_one] at hcp
    simp_rw [sinRatio_div_eq_neg_one, show ∀ j : ℕ, (-1 : ℂ) ^ j / 2 = (1 / 2 : ℂ) * (-1 : ℂ) ^ j
      by intro j; ring,
      show ∀ j : ℕ, (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) =
        (Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) by intro j; ring]
    rw [show (x : ℂ) + 2 * (n : ℂ) * (x : ℂ) = (2 * (n : ℂ) + 1) * (x : ℂ) by ring,
      show (2 * (n : ℂ) + 1) * (x : ℂ) / (b : ℂ) = (2 * (n : ℂ) + 1) * ((x : ℂ) / (b : ℂ))
        by ring]
    simpa [Complex.ofReal_div] using hcp

/-- **Example 8 Complex Counterexample (`main.tex:313-336`)**: for `n = 1`,
`x = -I * log 2`, and `b = -1`, all trigonometric denominators are nonzero, yet the principal
branch square-root factors produce `LHS = -RHS ≠ RHS`. -/
theorem ex8_complex_counterexample :
    ∃ (n : ℕ) (x b : ℂ), b ≠ 0 ∧
      Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0 ∧
      Complex.cos ((2 * (n : ℂ) + 1) * (x / b)) ≠ 0 ∧
      Complex.cos ((-1 + b) * (x + 2 * (n : ℂ) * x) / b) +
        Complex.cos ((1 + b) * (x + 2 * (n : ℂ) * x) / b) ≠ 0 ∧
      (∀ j ∈ Finset.range (2 * n + 1),
        Complex.cos ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x) ≠ 0 ∧
        Complex.cos ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b) ≠ 0 ∧
        1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x) ≠ 0 ∧
        -1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b) ≠ 0) ∧
      1 + Complex.sin (x + 2 * (n : ℂ) * x) ≠ 0 ∧
      -1 + Complex.sin ((x + 2 * (n : ℂ) * x) / b) ≠ 0 ∧
      (∏ j ∈ Finset.range (2 * n + 1),
        Complex.exp (-2 * (-1 : ℂ) ^ j *
          csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x) *
          csec ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b) *
          Complex.sin ((-1 + b) * x / (2 * b)) *
          Complex.sin (1 / 2 * (2 * (j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x + x / b))) *
        (((-1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x)) *
            (1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b))) /
          ((1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x)) *
            (-1 + Complex.sin ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * (n : ℂ)) + x / b)))) ^
          ((-1 : ℂ) ^ j / 2) ≠
        Complex.exp (2 * (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) *
          (Complex.cos (x + 2 * (n : ℂ) * x) - Complex.cos ((x + 2 * (n : ℂ) * x) / b)) /
          (Complex.cos ((-1 + b) * (x + 2 * (n : ℂ) * x) / b) +
            Complex.cos ((1 + b) * (x + 2 * (n : ℂ) * x) / b))) *
        (((-1 + Complex.sin (x + 2 * (n : ℂ) * x)) *
            (1 + Complex.sin ((x + 2 * (n : ℂ) * x) / b))) /
          ((1 + Complex.sin (x + 2 * (n : ℂ) * x)) *
            (-1 + Complex.sin ((x + 2 * (n : ℂ) * x) / b)))) ^ ((-1 : ℂ) ^ n / 2)) := by
  let x : ℂ := -Complex.I * (Real.log 2 : ℂ)
  have hdiv_neg1 : ∀ z : ℂ, z / (-1 : ℂ) = -z := fun z ↦ by ring
  have hexp1 : Complex.exp (Complex.I * x) = 2 := by
    dsimp [x]; rw [show Complex.I * (-Complex.I * (Real.log 2 : ℂ)) = (Real.log 2 : ℂ) by
      ring_nf; rw [Complex.I_sq]; ring, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hexp1n : Complex.exp (-x * Complex.I) = 1 / 2 := by
    rw [show -x * Complex.I = -(Complex.I * x) by ring, Complex.exp_neg, hexp1, one_div]
  have hsin_x : Complex.sin x = -3 / 4 * Complex.I := by
    rw [Complex.sin, show x * Complex.I = Complex.I * x by ring, hexp1, hexp1n]
    field_simp [Complex.I_ne_zero]; norm_num
  have hcos_3x : Complex.cos (3 * x) = 65 / 16 := by
    have h3p : Complex.exp (3 * x * Complex.I) = 8 := by
      rw [show 3 * x * Complex.I = ((3 : ℕ) : ℂ) * (Complex.I * x) by push_cast; ring,
        Complex.exp_nat_mul, hexp1]; norm_num
    have h3n : Complex.exp (-(3 * x) * Complex.I) = 1 / 8 := by
      rw [show -(3 * x) * Complex.I = -(3 * x * Complex.I) by ring, Complex.exp_neg, h3p, one_div]
    rw [Complex.cos, h3p, h3n]; norm_num
  have hsin_3x : Complex.sin (3 * x) = -63 / 16 * Complex.I := by
    have h3p : Complex.exp (3 * x * Complex.I) = 8 := by
      rw [show 3 * x * Complex.I = ((3 : ℕ) : ℂ) * (Complex.I * x) by push_cast; ring,
        Complex.exp_nat_mul, hexp1]; norm_num
    have h3n : Complex.exp (-(3 * x) * Complex.I) = 1 / 8 := by
      rw [show -(3 * x) * Complex.I = -(3 * x * Complex.I) by ring, Complex.exp_neg, h3p, one_div]
    rw [Complex.sin, h3p, h3n]; field_simp [Complex.I_ne_zero]; norm_num
  have hx1 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * x) ≠ 0 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * x = 3 * x by push_cast; ring, hcos_3x]; norm_num
  have hx2 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (x / (-1))) ≠ 0 := by
    rwa [hdiv_neg1, mul_neg, Complex.cos_neg]
  have hcos_sum : Complex.cos ((-1 + (-1 : ℂ)) * (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1)) +
      Complex.cos ((1 + (-1 : ℂ)) * (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1)) ≠ 0 := by
    rw [show (-1 + (-1 : ℂ)) * (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1) = 2 * (3 * x) by
        push_cast; ring,
      show (1 + (-1 : ℂ)) * (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1) = 0 by ring,
      Complex.cos_zero, Complex.cos_two_mul, hcos_3x]; norm_num
  refine ⟨1, x, -1, by norm_num, hx1, hx2, hcos_sum, fun j _ ↦ ?_, ?_, ?_, ?_⟩
  · have hA : Complex.cos ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * ((1 : ℕ) : ℂ)) + x) ≠ 0 := by
      rw [show (1 + 2 * ((1 : ℕ) : ℂ)) = 2 * ((1 : ℕ) : ℂ) + 1 by ring,
        mul_comm (j : ℂ) (Real.pi : ℂ)]
      exact cos_pi_div_add_ne_zero 1 hx1 j
    have hB : Complex.cos ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * ((1 : ℕ) : ℂ)) + x / -1) ≠ 0 := by
      rw [show (1 + 2 * ((1 : ℕ) : ℂ)) = 2 * ((1 : ℕ) : ℂ) + 1 by ring,
        mul_comm (j : ℂ) (Real.pi : ℂ)]
      exact cos_pi_div_add_ne_zero 1 hx2 j
    refine ⟨hA, hB, ?_, ?_⟩
    · rw [add_comm]; exact (sin_pm_one_ne_zero_of_cos_ne_zero hA).2
    · rw [add_comm (-1 : ℂ) _]; exact (sin_pm_one_ne_zero_of_cos_ne_zero hB).1
  · rw [add_comm]
    exact (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rw [show x + 2 * ((1 : ℕ) : ℂ) * x = (2 * ((1 : ℕ) : ℂ) + 1) * x by ring]
      exact hx1)).2
  · rw [add_comm (-1 : ℂ) _]
    exact (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rw [show (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1) = (2 * ((1 : ℕ) : ℂ) + 1) * (x / (-1)) by ring]
      exact hx2)).1
  · rw [Finset.prod_mul_distrib, ex8_exp_part 1 (by norm_num) hx1 hx2]
    intro heq
    have hexp_ne : Complex.exp (2 * (-1 : ℂ) ^ 1 * (1 + 2 * ((1 : ℕ) : ℂ)) *
        (Complex.cos (x + 2 * ((1 : ℕ) : ℂ) * x) -
          Complex.cos ((x + 2 * ((1 : ℕ) : ℂ) * x) / (-1))) /
        (Complex.cos ((-1 + (-1 : ℂ)) * (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1)) +
          Complex.cos ((1 + (-1 : ℂ)) * (x + 2 * ((1 : ℕ) : ℂ) * x) / (-1)))) ≠ 0 :=
      Complex.exp_ne_zero _
    have hprod := mul_left_cancel₀ hexp_ne heq
    simp_rw [sinRatio_div_eq_neg_one, hdiv_neg1] at hprod
    have hLHS_rew : ∏ j ∈ Finset.range (2 * 1 + 1),
        (sinRatio ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * ((1 : ℕ) : ℂ)) + x) /
          sinRatio ((j : ℂ) * (Real.pi : ℂ) / (1 + 2 * ((1 : ℕ) : ℂ)) + -x)) ^
          ((-1 : ℂ) ^ j / 2) =
        (sinRatio x ^ 2) ^ (1 / 2 : ℂ) *
          (sinRatio ((Real.pi : ℂ) / 3 + x) / sinRatio ((Real.pi : ℂ) / 3 - x)) ^ (-1 / 2 : ℂ) *
          (sinRatio (2 * (Real.pi : ℂ) / 3 + x) /
            sinRatio (2 * (Real.pi : ℂ) / 3 - x)) ^ (1 / 2 : ℂ) := by
      rw [show 2 * 1 + 1 = 3 by norm_num, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, pow_zero, one_div, Nat.cast_one,
        one_mul, pow_one, Nat.cast_ofNat]
      rw [show (1 + 2 * (1 : ℂ)) = 3 by norm_num, sinRatio_neg x, div_inv_eq_mul, ← sq,
        show (-1 : ℂ) / 2 = -1 / 2 by ring,
        show (Real.pi : ℂ) / 3 + -x = (Real.pi : ℂ) / 3 - x by ring,
        show (-1 : ℂ) ^ 2 = 1 by norm_num, one_div,
        show 2 * (Real.pi : ℂ) / 3 + -x = 2 * (Real.pi : ℂ) / 3 - x by ring]
    have hA0 : sinRatio x ^ 2 = ((7 + 24 * Complex.I) / 25) ^ 2 := by
      rw [sinRatio_def, hsin_x]
      have h1 : -3 / 4 * Complex.I + 1 ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre
      rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 (by norm_num))]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
      ring_nf; simp only [hI4, hI3, Complex.I_sq]; ring
    have hsin_pi3 : Complex.sin ((Real.pi : ℂ) / 3 + x) =
        (5 * (Real.sqrt 3 : ℂ) - 3 * Complex.I) / 8 ∧
        Complex.sin ((Real.pi : ℂ) / 3 - x) = (5 * (Real.sqrt 3 : ℂ) + 3 * Complex.I) / 8 := by
      have hc : Complex.cos x = 5 / 4 := by
        rw [Complex.cos, show x * Complex.I = Complex.I * x by ring, hexp1, hexp1n]; norm_num
      have hsp : Complex.sin ((Real.pi : ℂ) / 3) = (Real.sqrt 3 : ℂ) / 2 := by
        rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; rfl
      have hcp : Complex.cos ((Real.pi : ℂ) / 3) = 1 / 2 := by
        rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; rfl
      rw [Complex.sin_add, Complex.sin_sub, hsp, hcp, hsin_x, hc]; constructor <;> ring
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hA1 : sinRatio ((Real.pi : ℂ) / 3 + x) / sinRatio ((Real.pi : ℂ) / 3 - x) =
        ((5 - 12 * Complex.I) / 13) ^ 2 := by
      rw [sinRatio_def, sinRatio_def, hsin_pi3.1, hsin_pi3.2, div_div_div_eq]
      have hd1 : ((5 * (Real.sqrt 3 : ℂ) - 3 * Complex.I) / 8 + 1) *
          ((5 * (Real.sqrt 3 : ℂ) + 3 * Complex.I) / 8 - 1) ≠ 0 := by
        have hval : ((5 * (Real.sqrt 3 : ℂ) - 3 * Complex.I) / 8 + 1) *
            ((5 * (Real.sqrt 3 : ℂ) + 3 * Complex.I) / 8 - 1) = (5 + 12 * Complex.I) / 16 := by
          linear_combination (25 / 64 : ℂ) * hsq3 - (9 / 64 : ℂ) * Complex.I_sq
        rw [hval]; intro h; have hr := congrArg Complex.re h; simp at hr
      rw [div_pow, div_eq_div_iff hd1 (pow_ne_zero 2 (by norm_num))]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
      ring_nf; simp only [hsq3, hI4, hI3, Complex.I_sq]; ring
    have hA2 : sinRatio (2 * (Real.pi : ℂ) / 3 + x) / sinRatio (2 * (Real.pi : ℂ) / 3 - x) =
        ((5 + 12 * Complex.I) / 13) ^ 2 := by
      have h1 : 2 * (Real.pi : ℂ) / 3 + x = (Real.pi : ℂ) - ((Real.pi : ℂ) / 3 - x) := by ring
      have h2 : 2 * (Real.pi : ℂ) / 3 - x = (Real.pi : ℂ) - ((Real.pi : ℂ) / 3 + x) := by ring
      rw [h1, h2, sinRatio_pi_sub, sinRatio_pi_sub, ← inv_div, hA1, ← inv_pow,
        show ((5 - 12 * Complex.I) / (13 : ℂ))⁻¹ = (5 + 12 * Complex.I) / 13 by
          rw [inv_div, div_eq_div_iff (by intro h; have hr := congrArg Complex.re h; simp at hr)
            (by norm_num)]
          ring_nf; rw [Complex.I_sq]; ring]
    have hR : sinRatio (x + 2 * ((1 : ℕ) : ℂ) * x) /
        sinRatio (-(x + 2 * ((1 : ℕ) : ℂ) * x)) =
        ((3713 - 2016 * Complex.I) / 4225) ^ 2 := by
      rw [show x + 2 * ((1 : ℕ) : ℂ) * x = 3 * x by push_cast; ring, sinRatio_neg,
        div_inv_eq_mul, ← sq, sinRatio_def, hsin_3x]
      have hd : -63 / 16 * Complex.I + 1 ≠ 0 := fun h ↦ by
        have hr := congrArg Complex.re h; simp at hr
      rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 (by norm_num))]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI4 : Complex.I ^ 4 = 1 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
      ring_nf; simp only [hI4, hI3, Complex.I_sq]; ring
    have hwA0 : (((7 + 24 * Complex.I) / 25 : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
        (7 + 24 * Complex.I) / 25 :=
      cpow_half_sq_eq_self (by norm_num)
    have hwA1 : (((5 - 12 * Complex.I) / 13 : ℂ) ^ 2) ^ (-1 / 2 : ℂ) =
        (5 + 12 * Complex.I) / 13 := by
      rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg,
        cpow_half_sq_eq_self (by norm_num), inv_div,
        div_eq_div_iff (by intro h; have hr := congrArg Complex.re h; simp at hr) (by norm_num)]
      ring_nf; rw [Complex.I_sq]; ring
    have hwA2 : (((5 + 12 * Complex.I) / 13 : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
        (5 + 12 * Complex.I) / 13 := cpow_half_sq_eq_self (by norm_num)
    have hwR : (((3713 - 2016 * Complex.I) / 4225 : ℂ) ^ 2) ^ ((-1 : ℂ) ^ 1 / 2) =
        (3713 + 2016 * Complex.I) / 4225 := by
      rw [pow_one, show (-1 : ℂ) / 2 = -(1 / 2 : ℂ) by ring, Complex.cpow_neg,
        cpow_half_sq_eq_self (by norm_num), inv_div,
        div_eq_div_iff (by intro h; have hr := congrArg Complex.re h; simp at hr) (by norm_num)]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hLHS_rew, hA0, hA1, hA2, hR] at hprod
    rw [hwA0, hwA1, hwA2, hwR] at hprod
    have hre := congrArg Complex.re hprod
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
      Complex.I_im] at hre
    norm_num at hre

/-! ### Example 9 (`main.tex:341-357`) -/

private lemma ex9_first_factor (n : ℕ) {x : ℂ}
    (hx4 : Complex.cos ((2 * (n : ℂ) + 1) * (x / 4)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (2 / (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 4) + 1) - 1) ^
        ((-1 : ℤ) ^ j) =
      (2 / (Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) + 1) - 1) ^ ((-1 : ℤ) ^ n) := by
  have htwo : ∀ {z : ℂ}, Complex.sin z + 1 ≠ 0 → 2 / (Complex.sin z + 1) - 1 = -sinRatio z :=
    fun {z} hz ↦ by rw [sinRatio_def, ← neg_div, div_sub_one hz]; ring_nf
  calc ∏ j ∈ Finset.range (2 * n + 1),
        (2 / (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 4) + 1) - 1) ^
          ((-1 : ℤ) ^ j)
      = (∏ j ∈ Finset.range (2 * n + 1), (-1 : ℂ) ^ ((-1 : ℤ) ^ j)) *
          ∏ j ∈ Finset.range (2 * n + 1),
            sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 4) ^ ((-1 : ℤ) ^ j) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [htwo (sin_pm_one_ne_zero_of_cos_ne_zero (cos_pi_div_add_ne_zero n hx4 j)).2,
            ← neg_one_mul, mul_zpow]
    _ = _ := by
        rw [prod_range_zpow_neg_one_pow (by norm_num) n, prod_alternating_sinRatio n hx4,
          show 1 / 4 * (2 * (n : ℂ) * x + x) = (2 * (n : ℂ) + 1) * (x / 4) by ring,
          htwo (sin_pm_one_ne_zero_of_cos_ne_zero hx4).2, ← neg_one_zpow_neg_one_pow n,
          ← mul_zpow, neg_one_mul]

/-- **Example 9 (`main.tex:341-357`)**: finite alternating product of sine ratios at
`x / 4`, `x / 2`, and `x` for real `x`. -/
theorem prod_alternating_sin_ratio_quarter_half_one (n : ℕ) {x : ℝ}
    (hx1 : Real.cos ((2 * (n : ℝ) + 1) * x) ≠ 0)
    (hx2 : Real.cos ((2 * (n : ℝ) + 1) * (x / 2)) ≠ 0)
    (hx4 : Real.cos ((2 * (n : ℝ) + 1) * (x / 4)) ≠ 0) :
    ∏ j ∈ Finset.range (2 * n + 1),
      (2 / (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ) / 4) + 1) -
        1) ^ ((-1 : ℤ) ^ j) *
      (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ) / 2) + 1) ^ 3 *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ)) - 1)) /
        ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ) / 2) - 1) ^ 3 *
          (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + (x : ℂ)) + 1))) ^
        ((-1 : ℂ) ^ j / 2) =
      (2 / (Complex.sin (1 / 4 * (2 * (n : ℂ) * (x : ℂ) + (x : ℂ))) + 1) - 1) ^
        ((-1 : ℤ) ^ n) *
      (((Complex.sin (((n : ℂ) + 1 / 2) * (x : ℂ)) + 1) ^ 3 *
          (Complex.sin (2 * (n : ℂ) * (x : ℂ) + (x : ℂ)) - 1)) /
        ((Complex.sin (((n : ℂ) + 1 / 2) * (x : ℂ)) - 1) ^ 3 *
          (Complex.sin (2 * (n : ℂ) * (x : ℂ) + (x : ℂ)) + 1))) ^ ((-1 : ℂ) ^ n / 2) := by
  have hx4_c : Complex.cos ((2 * (n : ℂ) + 1) * ((x : ℂ) / 4)) ≠ 0 := by
    simpa [Complex.ofReal_div] using cos_ofReal_mul_ne_zero n hx4
  rw [Finset.prod_mul_distrib]; congr 1
  · exact ex9_first_factor n hx4_c
  · have hpow3 : ∀ a b : ℂ, ((a + 1) ^ 3 * (b - 1)) / ((a - 1) ^ 3 * (b + 1)) =
        ((b - 1) / (b + 1)) / ((a - 1) / (a + 1)) ^ 3 := fun a b ↦ by
      rw [div_pow, div_div_div_eq]; ring
    have hcp := prod_realSinRatio_pow_div_cpow n hx1 hx2 1 3 odd_one (by decide) (1 / 2)
    simp only [pow_one] at hcp
    simp_rw [hpow3, show ∀ j : ℕ, (-1 : ℂ) ^ j / 2 = (1 / 2 : ℂ) * (-1 : ℂ) ^ j by intro j; ring]
    rw [show ((n : ℂ) + 1 / 2) * (x : ℂ) = (2 * (n : ℂ) + 1) * ((x : ℂ) / 2) by ring,
      show 2 * (n : ℂ) * (x : ℂ) + (x : ℂ) = (2 * (n : ℂ) + 1) * (x : ℂ) by ring]
    simpa [sinRatio_def, Complex.ofReal_div] using hcp

/-- **Example 9 Complex Counterexample (`main.tex:341-357`)**: for `n = 1` and
`x = 2 * I * log 2`, all trigonometric denominators are nonzero, yet principal-branch square
roots yield `LHS ≠ RHS`. -/
theorem ex9_complex_counterexample :
    ∃ (n : ℕ) (x : ℂ),
      Complex.cos ((2 * (n : ℂ) + 1) * x) ≠ 0 ∧
      Complex.cos ((2 * (n : ℂ) + 1) * (x / 2)) ≠ 0 ∧
      Complex.cos ((2 * (n : ℂ) + 1) * (x / 4)) ≠ 0 ∧
      (∀ j ∈ Finset.range (2 * n + 1),
        Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 4) + 1 ≠ 0 ∧
        Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) - 1 ≠ 0 ∧
        Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) + 1 ≠ 0) ∧
      Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) + 1 ≠ 0 ∧
      Complex.sin (((n : ℂ) + 1 / 2) * x) - 1 ≠ 0 ∧
      Complex.sin (2 * (n : ℂ) * x + x) + 1 ≠ 0 ∧
      (∏ j ∈ Finset.range (2 * n + 1),
        (2 / (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 4) + 1) - 1) ^
          ((-1 : ℤ) ^ j) *
        (((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) + 1) ^ 3 *
            (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) - 1)) /
          ((Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x / 2) - 1) ^ 3 *
            (Complex.sin ((Real.pi : ℂ) * (j : ℂ) / (2 * (n : ℂ) + 1) + x) + 1))) ^
          ((-1 : ℂ) ^ j / 2) ≠
        (2 / (Complex.sin (1 / 4 * (2 * (n : ℂ) * x + x)) + 1) - 1) ^ ((-1 : ℤ) ^ n) *
        (((Complex.sin (((n : ℂ) + 1 / 2) * x) + 1) ^ 3 *
            (Complex.sin (2 * (n : ℂ) * x + x) - 1)) /
          ((Complex.sin (((n : ℂ) + 1 / 2) * x) - 1) ^ 3 *
            (Complex.sin (2 * (n : ℂ) * x + x) + 1))) ^ ((-1 : ℂ) ^ n / 2)) := by
  let x : ℂ := 2 * Complex.I * (Real.log 2 : ℂ)
  have hcos_Imag : ∀ {r : ℝ}, 0 < r → Complex.cos (Complex.I * (Real.log r : ℂ)) ≠ 0 :=
    fun {r} hr h0 ↦ by
      have hexp : Complex.exp (Complex.I * (Real.log r : ℂ) * Complex.I) = (r : ℂ)⁻¹ := by
        rw [show Complex.I * (Real.log r : ℂ) * Complex.I = -((Real.log r : ℂ)) by
          ring_nf; rw [Complex.I_sq]; ring, Complex.exp_neg,
          ← Complex.ofReal_exp, Real.exp_log hr]
      have hexpn : Complex.exp (-(Complex.I * (Real.log r : ℂ)) * Complex.I) = (r : ℂ) := by
        rw [show -(Complex.I * (Real.log r : ℂ)) * Complex.I = (Real.log r : ℂ) by
          ring_nf; rw [Complex.I_sq]; ring, ← Complex.ofReal_exp, Real.exp_log hr]
      rw [Complex.cos, hexp, hexpn] at h0
      have hr2 : (r : ℂ)⁻¹ + (r : ℂ) = 0 := (div_eq_zero_iff.mp h0).resolve_right two_ne_zero
      have hre := congrArg Complex.re hr2
      simp only [Complex.add_re, Complex.inv_re, Complex.ofReal_re,
        Complex.normSq_ofReal, Complex.zero_re] at hre
      have : 0 < r⁻¹ + r := add_pos (inv_pos.mpr hr) hr
      have hin : (r : ℝ) / (r * r) = r⁻¹ := by field_simp [hr.ne']
      linarith
  have hx1 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * x) ≠ 0 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * x = Complex.I * (Real.log (64 : ℝ) : ℂ) by
      dsimp [x]; rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]; push_cast; ring]
    exact hcos_Imag (by norm_num)
  have hx2 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (x / 2)) ≠ 0 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) = Complex.I * (Real.log (8 : ℝ) : ℂ) by
      dsimp [x]; rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; ring]
    exact hcos_Imag (by norm_num)
  have hx4 : Complex.cos ((2 * ((1 : ℕ) : ℂ) + 1) * (x / 4)) ≠ 0 := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) * (x / 4) = Complex.I * (Real.log (2 * Real.sqrt 2 : ℝ) : ℂ)
      by dsimp [x]; rw [Real.log_mul (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)),
        Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]; push_cast; ring]
    exact hcos_Imag (by positivity)
  refine ⟨1, x, hx1, hx2, hx4, fun j _ ↦ ⟨
    (sin_pm_one_ne_zero_of_cos_ne_zero (cos_pi_div_add_ne_zero 1 hx4 j)).2,
    (sin_pm_one_ne_zero_of_cos_ne_zero (cos_pi_div_add_ne_zero 1 hx2 j)).1,
    (sin_pm_one_ne_zero_of_cos_ne_zero (cos_pi_div_add_ne_zero 1 hx1 j)).2⟩,
    (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rw [show 1 / 4 * (2 * ((1 : ℕ) : ℂ) * x + x) = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 4) by ring]
      exact hx4)).2,
    (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rw [show (((1 : ℕ) : ℂ) + 1 / 2) * x = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 2) by ring]
      exact hx2)).1,
    (sin_pm_one_ne_zero_of_cos_ne_zero (by
      rw [show 2 * ((1 : ℕ) : ℂ) * x + x = (2 * ((1 : ℕ) : ℂ) + 1) * x by ring]
      exact hx1)).2, ?_⟩
  rw [Finset.prod_mul_distrib, ex9_first_factor 1 hx4]
  have hf_ne : (2 / (Complex.sin (1 / 4 * (2 * ((1 : ℕ) : ℂ) * x + x)) + 1) - 1) ^
      ((-1 : ℤ) ^ 1) ≠ 0 := by
    have hc4 : Complex.cos (1 / 4 * (2 * ((1 : ℕ) : ℂ) * x + x)) ≠ 0 := by
      rw [show 1 / 4 * (2 * ((1 : ℕ) : ℂ) * x + x) = (2 * ((1 : ℕ) : ℂ) + 1) * (x / 4) by ring]
      exact hx4
    have hs := sin_pm_one_ne_zero_of_cos_ne_zero hc4
    refine zpow_ne_zero _ (fun h0 ↦ hs.1 ?_)
    have h2 : Complex.sin (1 / 4 * (2 * ((1 : ℕ) : ℂ) * x + x)) = 1 :=
      add_right_cancel (((div_eq_one_iff_eq hs.2).mp (sub_eq_zero.mp h0)).symm.trans
        (by norm_num : (2 : ℂ) = 1 + 1))
    exact sub_eq_zero.mpr h2
  intro heq
  have hprod := mul_left_cancel₀ hf_ne heq
  have hpow3 : ∀ a b : ℂ, ((Complex.sin a + 1) ^ 3 * (Complex.sin b - 1)) /
      ((Complex.sin a - 1) ^ 3 * (Complex.sin b + 1)) = sinRatio b / sinRatio a ^ 3 :=
    fun a b ↦ by rw [sinRatio_def, sinRatio_def, div_pow, div_div_div_eq]; ring
  simp_rw [hpow3] at hprod
  let r : ℕ → ℂ := fun j ↦
    sinRatio ((Real.pi : ℂ) * (j : ℂ) / 3 + x) /
      sinRatio ((Real.pi : ℂ) * (j : ℂ) / 3 + x / 2) ^ 3
  let R : ℂ := sinRatio (3 * x) / sinRatio (3 * x / 2) ^ 3
  have hr_lhs : ∏ j ∈ Finset.range (2 * 1 + 1),
      (sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1) + x) /
        sinRatio ((Real.pi : ℂ) * (j : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1) + x / 2) ^ 3) ^
        ((-1 : ℂ) ^ j / 2) =
      r 0 ^ (1 / 2 : ℂ) * r 1 ^ (-1 / 2 : ℂ) * r 2 ^ (1 / 2 : ℂ) := by
    rw [show 2 * 1 + 1 = 3 by norm_num, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one, show (2 * ((1 : ℕ) : ℂ) + 1) = 3 by norm_num]
    dsimp [r]
    simp
  have hR_rhs : (sinRatio (2 * ((1 : ℕ) : ℂ) * x + x) /
        sinRatio ((((1 : ℕ) : ℂ) + 1 / 2) * x) ^ 3) ^ ((-1 : ℂ) ^ 1 / 2) =
      R ^ (-1 / 2 : ℂ) := by
    rw [pow_one, show 2 * ((1 : ℕ) : ℂ) * x + x = 3 * x by push_cast; ring,
      show (((1 : ℕ) : ℂ) + 1 / 2) * x = 3 * x / 2 by push_cast; ring,
      show (-1 : ℂ) / 2 = -1 / 2 by ring]
  rw [hr_lhs, hR_rhs] at hprod
  have hexp_half : Complex.exp (Complex.I * (x / 2)) = 1 / 2 := by
    dsimp [x]
    rw [show Complex.I * (2 * Complex.I * (Real.log 2 : ℂ) / 2) = -(Real.log 2 : ℂ) by
      ring_nf; rw [Complex.I_sq]; ring,
      Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  have hsin_pow : ∀ (k : ℕ), k ≠ 0 →
      Complex.sin ((k : ℂ) * (x / 2)) =
        ((2 : ℂ) ^ (-k : ℤ) - (2 : ℂ) ^ (k : ℤ)) / (2 * Complex.I) :=
    fun k _ ↦ by
      rw [Complex.sin, show (k : ℂ) * (x / 2) * Complex.I = (k : ℂ) * (Complex.I * (x / 2)) by
          ring, Complex.exp_nat_mul, hexp_half,
        show -((k : ℂ) * (x / 2)) * Complex.I = -((k : ℂ) * (Complex.I * (x / 2))) by ring,
        Complex.exp_neg, Complex.exp_nat_mul, hexp_half,
        one_div, inv_pow, inv_inv, zpow_neg, zpow_natCast]
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hs1 : Complex.sin (x / 2) = 3 / 4 * Complex.I := by
    have h := hsin_pow 1 one_ne_zero
    rw [Nat.cast_one, one_mul] at h
    rw [h]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  have hs2 : Complex.sin x = 15 / 8 * Complex.I := by
    rw [show x = ((2 : ℕ) : ℂ) * (x / 2) by push_cast; ring, hsin_pow 2 (by omega)]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  have hs3 : Complex.sin (3 * x / 2) = 63 / 16 * Complex.I := by
    rw [show 3 * x / 2 = ((3 : ℕ) : ℂ) * (x / 2) by push_cast; ring, hsin_pow 3 (by omega)]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  have hs6 : Complex.sin (3 * x) = 4095 / 128 * Complex.I := by
    rw [show 3 * x = ((6 : ℕ) : ℂ) * (x / 2) by push_cast; ring, hsin_pow 6 (by omega)]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
  have hr0_val : r 0 = -578807 / 4515625 + 4478376 / 4515625 * Complex.I := by
    dsimp [r]; simp only [Nat.cast_zero, mul_zero, zero_div, zero_add]
    rw [sinRatio_def, sinRatio_def, hs1, hs2]
    have hd1 : 15 / 8 * Complex.I + 1 ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr
    have hd2 : 3 / 4 * Complex.I - 1 ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr
    rw [div_pow, div_div_div_eq, div_eq_iff (mul_ne_zero hd1 (pow_ne_zero 3 hd2))]
    ring_nf
    simp only [hI5, hI4, hI3, Complex.I_sq]
    ring
  have hR_val : R =
      177945482908589953 / 1265936925466890625 -
        1253368143991617696 / 1265936925466890625 * Complex.I := by
    dsimp [R]; rw [sinRatio_def, sinRatio_def, hs3, hs6]
    have hd1 : 4095 / 128 * Complex.I + 1 ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr
    have hd2 : 63 / 16 * Complex.I - 1 ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h; simp at hr
    rw [div_pow, div_div_div_eq, div_eq_iff (mul_ne_zero hd1 (pow_ne_zero 3 hd2))]
    ring_nf
    simp only [hI5, hI4, hI3, Complex.I_sq]
    ring
  have hr0_im : 0 < (r 0).im := by rw [hr0_val]; norm_num
  have hR_im : R.im < 0 := by rw [hR_val]; norm_num
  have hprod_im : 0 < (r 0 * R).im := by rw [hr0_val, hR_val]; norm_num
  have hw0 := cpow_half_pos_im hr0_im
  have hwR := cpow_half_neg_im hR_im
  have hR_ne : R ≠ 0 := fun h ↦ by simp [h] at hR_im
  have hR_neg : R ^ (-1 / 2 : ℂ) = (R ^ (1 / 2 : ℂ))⁻¹ := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg]
  have hR_half_ne : R ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by rw [h] at hwR; simp at hwR
  let u : ℂ := r 0 ^ (1 / 2 : ℂ) * R ^ (1 / 2 : ℂ)
  have hu_sq : u ^ 2 = r 0 * R := by
    dsimp [u]; rw [mul_pow, sq, sq, ← Complex.cpow_add _ _ (fun h ↦ by simp [h] at hr0_im),
      ← Complex.cpow_add _ _ hR_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      Complex.cpow_one, Complex.cpow_one]
  have hu_re : 0 < u.re := by
    dsimp [u]; rw [Complex.mul_re]; nlinarith [hw0.1, hw0.2, hwR.1, hwR.2]
  have hu_im : 0 < u.im := by
    have h2 : (u ^ 2).im = 2 * u.re * u.im := by simp [sq, Complex.mul_im]; ring
    rw [hu_sq] at h2; nlinarith [hprod_im, hu_re]
  have hsin_pi3_x2 : Complex.sin ((Real.pi : ℂ) / 3 + x / 2) =
      (5 * (Real.sqrt 3 : ℂ) + 3 * Complex.I) / 8 := by
    have hc : Complex.cos (x / 2) = 5 / 4 := by
      rw [Complex.cos, show x / 2 * Complex.I = Complex.I * (x / 2) by ring, hexp_half,
        show -(x / 2) * Complex.I = -(Complex.I * (x / 2)) by ring, Complex.exp_neg, hexp_half]
      norm_num
    have hsp : Complex.sin ((Real.pi : ℂ) / 3) = (Real.sqrt 3 : ℂ) / 2 := by
      rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; rfl
    have hcp : Complex.cos ((Real.pi : ℂ) / 3) = 1 / 2 := by
      rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; rfl
    rw [Complex.sin_add, hsp, hcp, hs1, hc]; ring
  have hsin_pi3_x : Complex.sin ((Real.pi : ℂ) / 3 + x) =
      (17 * (Real.sqrt 3 : ℂ) + 15 * Complex.I) / 16 := by
    have hc : Complex.cos x = 17 / 8 := by
      rw [Complex.cos, show x * Complex.I = ((2 : ℕ) : ℂ) * (Complex.I * (x / 2)) by
          push_cast; ring,
        show -x * Complex.I = -(((2 : ℕ) : ℂ) * (Complex.I * (x / 2))) by push_cast; ring,
        Complex.exp_neg, Complex.exp_nat_mul, hexp_half]
      norm_num
    have hsp : Complex.sin ((Real.pi : ℂ) / 3) = (Real.sqrt 3 : ℂ) / 2 := by
      rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; rfl
    have hcp : Complex.cos ((Real.pi : ℂ) / 3) = 1 / 2 := by
      rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; rfl
    rw [Complex.sin_add, hsp, hcp, hs2, hc]; ring
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr1_signs : (r 1).re < 0 ∧ (r 1).im < 0 := by
    dsimp [r]; simp only [Nat.cast_one, mul_one]
    rw [sinRatio_def, sinRatio_def, hsin_pi3_x, hsin_pi3_x2, div_pow, div_div_div_eq]
    set s1 : ℂ := (5 * (Real.sqrt 3 : ℂ) + 3 * Complex.I) / 8
    set s2 : ℂ := (17 * (Real.sqrt 3 : ℂ) + 15 * Complex.I) / 16
    set num : ℂ := (s2 - 1) * (s1 + 1) ^ 3
    set den : ℂ := (s2 + 1) * (s1 - 1) ^ 3
    have hden_ne : den ≠ 0 := by
      intro h0
      have h1 := (sin_pm_one_ne_zero_of_cos_ne_zero (cos_pi_div_add_ne_zero 1 hx1 1)).2
      have h2 := (sin_pm_one_ne_zero_of_cos_ne_zero (cos_pi_div_add_ne_zero 1 hx2 1)).1
      rw [show ((Real.pi : ℂ) * ((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) =
          (Real.pi : ℂ) / 3 by push_cast; ring, hsin_pi3_x] at h1
      rw [show ((Real.pi : ℂ) * ((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) =
          (Real.pi : ℂ) / 3 by push_cast; ring, hsin_pi3_x2] at h2
      exact mul_ne_zero h1 (pow_ne_zero 3 h2) h0
    have hnsq : 0 < Complex.normSq den := Complex.normSq_pos.mpr hden_ne
    have hnd_eq : num * star den = -524675 / 262144 - 17787 / 65536 * Complex.I := by
      dsimp [num, den, s1, s2]
      simp only [map_mul, map_add, map_sub, map_pow, map_div₀, map_one, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      have hsq3_4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, hsq3]; norm_num
      have hsq3_6 : (Real.sqrt 3 : ℂ) ^ 6 = 27 := by
        rw [show 6 = 2 * 3 by norm_num, pow_mul, hsq3]; norm_num
      have hsq3_8 : (Real.sqrt 3 : ℂ) ^ 8 = 81 := by
        rw [show 8 = 2 * 4 by norm_num, pow_mul, hsq3]; norm_num
      have hI6 : Complex.I ^ 6 = -1 := by
        rw [show 6 = 2 * 3 by norm_num, pow_mul, Complex.I_sq]; norm_num
      have hI7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, hI6]; ring
      have hI8 : Complex.I ^ 8 = 1 := by
        rw [show 8 = 2 * 4 by norm_num, pow_mul, Complex.I_sq]; norm_num
      ring_nf
      simp only [hsq3_8, hsq3_6, hsq3_4, hsq3, hI8, hI7, hI6, hI5, hI4, hI3, Complex.I_sq]
      ring
    rw [div_eq_mul_inv, Complex.inv_def, ← Complex.star_def, ← mul_assoc, hnd_eq,
      Complex.ofReal_inv, ← div_eq_mul_inv, Complex.div_ofReal_re, Complex.div_ofReal_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
      Complex.I_im]
    norm_num
    exact ⟨div_neg_of_neg_of_pos (by norm_num) hnsq, div_neg_of_neg_of_pos (by norm_num) hnsq⟩
  have hr2_conj : r 2 = star (r 1) := by
    have hx_conj : star x = -x := by
      change (starRingEnd ℂ) x = -x
      dsimp [x]
      rw [map_mul, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hx2_conj : star (x / 2) = -(x / 2) := by
      rw [star_div₀, hx_conj, star_ofNat, neg_div]
    have hsr_conj : ∀ {t : ℂ}, star t = -t →
        star (sinRatio ((Real.pi : ℂ) / 3 + t)) = sinRatio (2 * (Real.pi : ℂ) / 3 + t) :=
      fun {t} ht ↦ by
        rw [sinRatio_def, sinRatio_def, Complex.star_def, map_div₀, map_sub, map_add, map_one,
          ← Complex.sin_conj, map_add, map_div₀, Complex.conj_ofReal, map_ofNat,
          ← Complex.star_def, ht,
          show (Real.pi : ℂ) / 3 + -t = (Real.pi : ℂ) - (2 * (Real.pi : ℂ) / 3 + t) by ring,
          Complex.sin_pi_sub]
    dsimp [r]; simp only [Nat.cast_one]
    rw [show (Real.pi : ℂ) * 2 / 3 = 2 * (Real.pi : ℂ) / 3 by ring,
      show (Real.pi : ℂ) * 1 / 3 = (Real.pi : ℂ) / 3 by ring,
      ← Complex.star_def, ← hsr_conj hx_conj, ← hsr_conj hx2_conj, star_div₀, star_pow]
  have hr1_slit : r 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hr1_signs.2.ne)
  have hvw : r 1 ^ (-1 / 2 : ℂ) * r 2 ^ (1 / 2 : ℂ) = r 2 / (‖r 1‖ : ℂ) := by
    let w1 := r 1 ^ (1 / 2 : ℂ)
    have hw1_sq : w1 ^ 2 = r 1 := by
      dsimp [w1]
      rw [sq, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hr1_slit),
        show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
    have hstar : r 2 ^ (1 / 2 : ℂ) = star w1 := by
      have hconj := Complex.cpow_conj (r 1) (1 / 2 : ℂ) (arg_ne_pi_of_mem_slitPlane hr1_slit)
      rw [map_div₀, map_one, map_ofNat,
        show (starRingEnd ℂ) (r 1) = r 2 from hr2_conj.symm] at hconj
      rw [← Complex.star_def] at hconj
      exact (star_star (r 2 ^ (1 / 2 : ℂ))).symm.trans (congrArg star hconj.symm)
    rw [show (-1 / 2 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg, hstar]
    change w1⁻¹ * star w1 = r 2 / (‖r 1‖ : ℂ)
    rw [Complex.inv_def, ← Complex.star_def, Complex.normSq_eq_norm_sq, ← norm_pow w1 2, hw1_sq,
      Complex.ofReal_inv]
    calc star w1 * (‖r 1‖ : ℂ)⁻¹ * star w1
        = star w1 ^ 2 * (‖r 1‖ : ℂ)⁻¹ := by ring
      _ = star (w1 ^ 2) * (‖r 1‖ : ℂ)⁻¹ := by rw [← star_pow]
      _ = r 2 / (‖r 1‖ : ℂ) := by rw [hw1_sq, ← hr2_conj, div_eq_mul_inv]
  let z : ℂ := (r 2 / (‖r 1‖ : ℂ)) * u
  have hz_eq : z = 1 := by
    dsimp [z, u]
    calc (r 2 / (‖r 1‖ : ℂ)) * (r 0 ^ (1 / 2 : ℂ) * R ^ (1 / 2 : ℂ))
        = (r 0 ^ (1 / 2 : ℂ) * r 1 ^ (-1 / 2 : ℂ) * r 2 ^ (1 / 2 : ℂ)) *
            R ^ (1 / 2 : ℂ) := by rw [← hvw]; ring
      _ = R ^ (-1 / 2 : ℂ) * R ^ (1 / 2 : ℂ) := by rw [hprod]
      _ = 1 := by rw [hR_neg, inv_mul_cancel₀ hR_half_ne]
  have hz_re_neg : z.re < 0 := by
    have hr2_signs : (r 2).re < 0 ∧ 0 < (r 2).im := by
      rw [hr2_conj, Complex.star_def, Complex.conj_re, Complex.conj_im]
      exact ⟨hr1_signs.1, neg_pos.mpr hr1_signs.2⟩
    have hn1 : 0 < ‖r 1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hr1_slit)
    have hdiv_re : (r 2 / (‖r 1‖ : ℂ)).re < 0 := by
      rw [Complex.div_ofReal_re]; exact div_neg_of_neg_of_pos hr2_signs.1 hn1
    have hdiv_im : 0 < (r 2 / (‖r 1‖ : ℂ)).im := by
      rw [Complex.div_ofReal_im]; exact div_pos hr2_signs.2 hn1
    dsimp [z]; rw [Complex.mul_re]; nlinarith [hdiv_re, hdiv_im, hu_re, hu_im]
  rw [hz_eq, Complex.one_re] at hz_re_neg; linarith

end Papers.arxiv_2306_12565
