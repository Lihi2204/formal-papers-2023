module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.EulerSum
public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.NumberTheory.MultipleZeta.Trilogarithm
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2304_11614.Defs

/-!
# Logarithmic Moment Integrals and Power-Series Expansions

This module collects logarithmic moment integrals on `(0, 1)`, power-series expansions for
`\log(1 - x)^2`, `(-\log(1 - x))^3`, `\mathrm{artanh}(x) / (1 - x^2)`, `\mathrm{artanh}(x)^2`,
odd/even dilogarithm decompositions, termwise `Ioo 0 1` series integration helpers, and the
evaluation `\int_0^1 \frac{\log(1 - x)^2 \mathrm{Li}_2(x)}{x}\,dx = 2\zeta(2)\zeta(3) - \zeta(5)`,
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Set MeasureTheory Harmonic MultipleZeta

/-! ### Continuity and Elementary Estimates on `(0, 1)` -/

private lemma abs_lt_one_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

/-- Continuity of `Real.log` on `(0, 1)`. -/
theorem cont_log_Ioo : ContinuousOn Real.log (Ioo 0 1) :=
  fun _ hx ↦ (Real.continuousAt_log hx.1.ne').continuousWithinAt

/-- Continuity of `x ↦ Real.log (1 - x)` on `(0, 1)`. -/
theorem cont_log_one_sub_Ioo : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Ioo 0 1) :=
  fun _ hx ↦ ((continuous_const.sub continuous_id').continuousAt.log
    (by dsimp; linarith [hx.2])).continuousWithinAt

/-- Continuity of `x ↦ Real.log (1 + x)` on `(0, 1)`. -/
theorem cont_log_one_add_Ioo : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Ioo 0 1) :=
  fun _ hx ↦ ((continuous_const.add continuous_id').continuousAt.log
    (by dsimp; linarith [hx.1])).continuousWithinAt

/-- Continuity of `polylog 2` on `(0, 1)`. -/
theorem cont_polylog_two_Ioo : ContinuousOn (polylog 2) (Ioo 0 1) :=
  (continuousOn_polylog_of_two_le le_rfl).mono fun _ hy ↦ ⟨by linarith [hy.1], hy.2.le⟩

/-- Continuity of `x ↦ polylog 2 (-x)` on `(0, 1)`. -/
theorem cont_polylog_two_neg_Ioo : ContinuousOn (fun x : ℝ ↦ polylog 2 (-x)) (Ioo 0 1) :=
  (continuousOn_polylog_of_two_le le_rfl).comp continuous_neg.continuousOn
    fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- Elementary linear bound `|Real.log (1 - s)| ≤ 2 * s` on `[0, 1 / 2]`. -/
theorem abs_log_one_sub_le_two_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |Real.log (1 - s)| ≤ 2 * s := by
  have h1ms : 0 < 1 - s := by linarith
  rw [abs_of_nonpos (Real.log_nonpos h1ms.le (by linarith))]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1ms)
  rw [Real.log_inv, show (1 - s)⁻¹ - 1 = s / (1 - s) by field_simp [h1ms.ne']; ring,
    le_div_iff₀ h1ms] at h; nlinarith

/-- Fundamental theorem of calculus on open intervals `Ioo a b` for `a ≤ b`. -/
theorem integral_Ioo_eq_sub_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : IntegrableOn f' (Ioo a b)) : (∫ x in Ioo a b, f' x) = f b - f a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hfd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf')

/-- Change-of-variables equivalence for `IntegrableOn` and set integrals under `φ '' s = t`. -/
theorem integrableOn_and_integral_image_iff {s t : Set ℝ} {φ : ℝ → ℝ} (φ' g h : ℝ → ℝ)
    (hs : MeasurableSet s) (himg : φ '' s = t) (hd : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hinj : InjOn φ s) (hcongr : EqOn (fun x ↦ |φ' x| • g (φ x)) h s) :
    (IntegrableOn g t ↔ IntegrableOn h s) ∧
      (∫ y in t, g y) = ∫ x in s, h x := by
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj,
    integral_image_eq_integral_abs_deriv_smul hs hd hinj]
  exact ⟨integrableOn_congr_fun hcongr hs, setIntegral_congr_fun hs hcongr⟩

private lemma image_one_sub_Ioo : (fun u : ℝ ↦ 1 - u) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
  ext x; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨u, ⟨h0, h1⟩, h⟩ ↦ h ▸ ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- Derivative within `s` of the reflection `u ↦ 1 - u`. -/
theorem hasDerivWithinAt_one_sub (s : Set ℝ) :
    ∀ u ∈ s, HasDerivWithinAt (fun v : ℝ ↦ 1 - v) (-1 : ℝ) s u :=
  fun u _ ↦ ((hasDerivAt_id' u).const_sub 1).hasDerivWithinAt

private lemma integrableOn_and_integral_one_sub {g h : ℝ → ℝ}
    (hcongr : EqOn (fun u ↦ g (1 - u)) h (Ioo 0 1)) (hh : IntegrableOn h (Ioo 0 1)) :
    IntegrableOn g (Ioo 0 1) ∧ (∫ x in Ioo (0 : ℝ) 1, g x) = ∫ u in Ioo (0 : ℝ) 1, h u :=
  let ⟨hiff, heq⟩ := integrableOn_and_integral_image_iff (fun _ ↦ (-1 : ℝ)) g h measurableSet_Ioo
    image_one_sub_Ioo (hasDerivWithinAt_one_sub _) (fun _ _ _ _ h ↦ sub_right_injective h)
    (fun u hu ↦ by simpa only [abs_neg, abs_one, one_smul] using hcongr hu)
  ⟨hiff.mpr hh, heq⟩

/-! ### Beta–Gamma Logarithmic Moments and Series Expansions -/

/-- Integrability and closed-form Beta–Gamma evaluation of
`\int_0^1 (-\log u)^q u^n\,du = q! / (n + 1)^{q+1}`. -/
theorem integrableOn_and_integral_Ioo_neg_log_pow_mul_pow (q n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q * u ^ n) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ q * u ^ n) =
        (q.factorial : ℝ) / ((n + 1 : ℝ) ^ (q + 1)) := by
  have hb : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hgam_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ q) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (q : ℝ) + 1) (by positivity)
  have hgam_ev : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ q) = (q.factorial : ℝ) := by
    simpa only [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using
      (Real.Gamma_eq_integral (s := (q : ℝ) + 1) (by positivity)).symm
  have himg : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩,
      fun ⟨h0, h1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg h0 h1),
        by rw [neg_neg, Real.exp_log h0]⟩⟩
  let h_exp : ℝ → ℝ := fun u ↦ ((n + 1 : ℝ) ^ q)⁻¹ *
    (Real.exp (-((n + 1 : ℝ) * u)) * ((n + 1 : ℝ) * u) ^ q)
  have hcomp : IntegrableOn h_exp (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ q) 0 hb).mpr
      (by simpa only [mul_zero] using hgam_int)).const_mul _
  obtain ⟨hiff, he⟩ := integrableOn_and_integral_image_iff (fun u ↦ -Real.exp (-u))
    (fun u ↦ (-Real.log u) ^ q * u ^ n) h_exp measurableSet_Ioi himg
    (fun u _ ↦ (((hasDerivAt_neg u).exp).congr_deriv (by ring)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)) (fun u _ ↦ by
      dsimp only [h_exp]
      simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm (u ^ q), ← mul_assoc (Real.exp (-u)),
        ← Real.exp_add, show -u + ↑n * -u = -((↑n + 1) * u) by ring]
      field_simp [pow_ne_zero q hb.ne'])
  refine ⟨hiff.mpr hcomp, he.trans ?_⟩
  dsimp only [h_exp]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ q) 0 hb,
    mul_zero, smul_eq_mul, hgam_ev, pow_succ, div_eq_mul_inv, mul_inv]; ring

/-- Integrability of `x ↦ x ^ n * (-Real.log (1 - x)) ^ q` on `(0, 1)`. -/
theorem integrableOn_Ioo_pow_mul_log_one_sub_pow (n q : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * (-Real.log (1 - x)) ^ q) (Ioo 0 1) := by
  have hbase := (integrableOn_and_integral_one_sub (g := fun x : ℝ ↦ (-Real.log (1 - x)) ^ q)
    (h := fun u : ℝ ↦ (-Real.log u) ^ q) (fun _ _ ↦ by simp)
    (by simpa using (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow q 0).1)).1
  refine hbase.mono' (((continuousOn_id.pow n).mul
    (cont_log_one_sub_Ioo.neg.pow q)).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
  have hln : 0 ≤ (-Real.log (1 - x)) ^ q :=
    pow_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))) q
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le n), abs_of_nonneg hln]
  exact mul_le_of_le_one_left hln (pow_le_one₀ hx.1.le hx.2.le)

private lemma summable_mul_pow_of_le_pow {c : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hc : ∀ n : ℕ, |c n| ≤ C * ((n : ℝ) + 1) ^ d) {z : ℝ} (hz : |z| < 1) :
    Summable (fun n : ℕ ↦ c n * z ^ n) := by
  have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * |z| ^ n) := by
    by_cases hz0 : z = 0
    · subst hz0; exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [zero_pow (by simpa using hn : n ≠ 0)]
    · refine ((((summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (r := |z|)
          d (by simpa using hz))).mul_right |z|⁻¹)).congr fun n ↦ ?_
      rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hz0).ne', mul_one]
      push_cast; ring
  exact Summable.of_norm_bounded (h2.mul_left C) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg z) n)

private lemma hasSum_sum_range_mul_pow_div_one_sub {a : ℕ → ℝ} {S z : ℝ} (hz : |z| < 1)
    (ha : HasSum (fun k : ℕ ↦ a k * z ^ k) S) {C : ℝ} {d : ℕ}
    (hbnd : ∀ n : ℕ, |∑ k ∈ Finset.range n, a k| ≤ C * ((n : ℝ) + 1) ^ d) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) * z ^ n) (S / (1 - z)) := by
  have h1z : 1 - z ≠ 0 := by linarith [abs_lt.mp hz]
  have hC : 0 ≤ C := by simpa using le_trans (abs_nonneg _) (hbnd 0)
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have htel : ∀ N : ℕ, (1 - z) *
        (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k) * z ^ n) =
        (∑ n ∈ Finset.range N, a n * z ^ n) - (∑ k ∈ Finset.range N, a k) * z ^ N := fun N ↦ by
      induction N with | zero => simp | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ (f := fun n ↦ a n * z ^ n),
          Finset.sum_range_succ (f := a)]; ring
    have hlim : Tendsto (fun N : ℕ ↦ (1 - z) *
        (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k) * z ^ n)) atTop (𝓝 S) := by
      simp_rw [htel]
      simpa using ha.tendsto_sum_nat.sub (summable_mul_pow_of_le_pow hbnd hz).tendsto_atTop_zero
    exact (hlim.div_const (1 - z)).congr fun _ ↦ mul_div_cancel_left₀ _ h1z
  · refine (summable_mul_pow_of_le_pow (C := C * 2 ^ d) (d := d) (fun n ↦ by
        rw [abs_abs]
        have hpow := mul_pow 2 ((n : ℝ) + 1) d ▸ pow_le_pow_left₀ (by positivity)
          (show ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) by push_cast; linarith) d
        exact (hbnd (n + 1)).trans (le_trans (mul_le_mul_of_nonneg_left hpow hC) (by ring_nf; rfl)))
      (abs_abs z ▸ hz)).congr fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow]

private lemma hasSum_sum_range_mul_pow_succ_div_one_sub {a : ℕ → ℝ} {S z : ℝ} (hz : |z| < 1)
    (ha : HasSum (fun k : ℕ ↦ a k * z ^ (k + 1)) S) {C : ℝ} {d : ℕ}
    (hbnd : ∀ n : ℕ, |∑ k ∈ Finset.range n, a k| ≤ C * ((n : ℝ) + 1) ^ d) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) * z ^ (n + 1)) (S / (1 - z)) := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [zero_pow (Nat.succ_ne_zero _), mul_zero] at ha ⊢
    rw [ha.unique hasSum_zero, zero_div]; exact hasSum_zero
  · have hm := (hasSum_sum_range_mul_pow_div_one_sub hz
      ((ha.mul_left z⁻¹).congr_fun fun k ↦ by rw [pow_succ']; field_simp [hz0]) hbnd).mul_right z
    rw [show z⁻¹ * S / (1 - z) * z = S / (1 - z) by field_simp [hz0]] at hm
    exact hm.congr_fun fun n ↦ by rw [pow_succ, mul_assoc]

private lemma eq_tsum_pow_of_hasDerivAt {f : ℝ → ℝ} {c : ℕ → ℝ} (a b : ℕ) (ha : 1 ≤ a)
    (hf0 : f 0 = 0) (hderiv : ∀ z : ℝ, |z| < 1 → HasDerivAt f (∑' n : ℕ, c n * z ^ (a * n + b)) z)
    {C : ℝ} {d : ℕ} (hc : ∀ n : ℕ, |c n| ≤ C * ((n : ℝ) + 1) ^ d) {x : ℝ} (hx : |x| < 1) :
    f x = ∑' n : ℕ, c n / ((a : ℝ) * n + b + 1) * x ^ (a * n + b + 1) := by
  set r : ℝ := (|x| + 1) / 2 with hr_def
  have hr0 : 0 < r := by linarith [hr_def, abs_nonneg x]
  have hsu : Summable (fun n : ℕ ↦ |c n| * r ^ (a * n + b)) := by
    have hza : |r ^ a| < 1 := by
      rw [abs_pow, abs_of_pos hr0]; exact pow_lt_one₀ hr0.le (by linarith [hr_def]) (by omega)
    exact ((summable_mul_pow_of_le_pow (fun n ↦ by rw [abs_abs]; exact hc n) hza).mul_right
      (r ^ b)).congr fun n ↦ by rw [pow_add, ← pow_mul]; ring
  let g : ℝ → ℝ := fun z ↦ ∑' n : ℕ, c n / ((a : ℝ) * n + b + 1) * z ^ (a * n + b + 1)
  have hg_deriv : ∀ z ∈ Ioo (-r) r, HasDerivAt g (∑' n : ℕ, c n * z ^ (a * n + b)) z :=
    fun z hz ↦ hasDerivAt_tsum_of_isPreconnected
      (g := fun n w ↦ c n / ((a : ℝ) * n + b + 1) * w ^ (a * n + b + 1))
      (g' := fun n w ↦ c n * w ^ (a * n + b)) hsu isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ ((hasDerivAt_pow (a * n + b + 1) y).const_mul _).congr_deriv (by
        have hn : (a : ℝ) * n + b + 1 ≠ 0 := by positivity
        push_cast; field_simp [hn]))
      (fun n y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le _)
          (abs_nonneg _))
      ⟨by linarith, hr0⟩ (by simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, summable_zero]) hz
  have hh_const := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu ↦ ((hderiv u (lt_trans (abs_lt.mpr hu) (by linarith [hr_def]))).fun_sub
      (hg_deriv u hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by simpa using ((hderiv u (lt_trans (abs_lt.mpr hu)
      (by linarith [hr_def]))).fun_sub (hg_deriv u hu)).deriv)
    (abs_lt.mp (by linarith [hr_def] : |x| < r)) ⟨by linarith, hr0⟩
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma genHarmonic_le_succ (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    genHarmonic n s ≤ (n : ℝ) + 1 := by
  rw [genHarmonic_eq_sum_range]
  exact (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)).trans (by simp)

private lemma polylog_div_one_sub_eq_tsum (p : ℕ) {x : ℝ} (hx : |x| < 1) :
    polylog p x / (1 - x) = ∑' n : ℕ, genHarmonic (n + 1) p * x ^ (n + 1) := by
  have hbnd : ∀ n : ℕ, |∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ p| ≤ 1 * ((n : ℝ) + 1) ^ 1 :=
    fun n ↦ by
      rw [← genHarmonic_natCast_eq_sum_range, abs_of_nonneg (genHarmonic_nonneg _ _), one_mul,
        pow_one]; exact genHarmonic_le_succ n (by positivity)
  rw [← (hasSum_sum_range_mul_pow_succ_div_one_sub hx
    ((hasSum_polylog p hx).congr_fun fun k ↦ by ring) hbnd).tsum_eq]
  exact tsum_congr fun n ↦ by rw [genHarmonic_natCast_eq_sum_range (n + 1) p]

/-- Power-series expansion of `Real.log (1 - x) ^ 2` for `|x| < 1`. -/
theorem log_one_sub_sq_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Real.log (1 - x) ^ 2 = 2 * ∑' n : ℕ, genHarmonic n 1 / ((n : ℝ) + 1) * x ^ (n + 1) := by
  have hc_bnd : ∀ n : ℕ, |genHarmonic n 1| ≤ 1 * ((n : ℝ) + 1) ^ 1 := fun n ↦ by
    rw [abs_of_nonneg (genHarmonic_nonneg n 1), one_mul, pow_one]
    exact genHarmonic_le_succ n zero_le_one
  have hderiv : ∀ z : ℝ, |z| < 1 →
      HasDerivAt (fun w ↦ Real.log (1 - w) ^ 2 / 2) (∑' n : ℕ, genHarmonic n 1 * z ^ (1 * n + 0))
        z := fun z hz ↦ by
    have h1z : 0 < 1 - z := by linarith [abs_lt.mp hz]
    have hd : HasDerivAt (fun w ↦ Real.log (1 - w) ^ 2 / 2) (-Real.log (1 - z) / (1 - z)) z :=
      ((((hasDerivAt_id' z).const_sub (1 : ℝ)).log h1z.ne').fun_pow 2).div_const 2 |>.congr_deriv
        (by field_simp [h1z.ne']; ring)
    have hts : -Real.log (1 - z) / (1 - z) = ∑' n : ℕ, genHarmonic n 1 * z ^ (1 * n + 0) := by
      simp only [one_mul, add_zero]; rw [(summable_mul_pow_of_le_pow hc_bnd hz).tsum_eq_zero_add]
      simp only [genHarmonic_zero_left, zero_mul, zero_add, ← polylog_one_eq_neg_log hz]
      simpa only [Nat.cast_one] using polylog_div_one_sub_eq_tsum 1 hz
    exact hts ▸ hd
  have heq := eq_tsum_pow_of_hasDerivAt 1 0 le_rfl (by simp) hderiv hc_bnd hx
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at heq; linarith

/-- Finite identity `2 * ∑_{k<n} H_k / (k + 1) = H_n^2 - H_n^{(2)}`. -/
theorem two_mul_sum_genHarmonic_div_succ (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, genHarmonic k 1 / ((k : ℝ) + 1)) =
      genHarmonic n 1 ^ 2 - genHarmonic n 2 := by
  induction n with | zero => simp [genHarmonic_zero_left] | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, genHarmonic_succ n 1, genHarmonic_succ n 2,
      Real.rpow_neg_one, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring

/-- Nonnegativity of `H_n^2 - H_n^{(2)}` for all `n : ℕ`. -/
theorem genHarmonic_sq_sub_genHarmonic_two_nonneg (n : ℕ) :
    0 ≤ genHarmonic n 1 ^ 2 - genHarmonic n 2 := by
  rw [← two_mul_sum_genHarmonic_div_succ]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦
    div_nonneg (genHarmonic_nonneg k 1) (by positivity))

/-- Power-series expansion of `(-Real.log (1 - x)) ^ 3` for `|x| < 1`. -/
theorem neg_log_one_sub_cube_eq_tsum {x : ℝ} (hx : |x| < 1) :
    (-Real.log (1 - x)) ^ 3 =
      3 * ∑' n : ℕ, (genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) * x ^ (n + 1) := by
  have ha_bnd : ∀ n : ℕ, |∑ k ∈ Finset.range n, genHarmonic k 1 / ((k : ℝ) + 1)| ≤
      1 * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      div_nonneg (genHarmonic_nonneg k 1) (by positivity))]
    linarith [two_mul_sum_genHarmonic_div_succ n, genHarmonic_nonneg n 2, sq_nonneg ((n : ℝ) + 1),
      pow_le_pow_left₀ (genHarmonic_nonneg n 1) (genHarmonic_le_succ n zero_le_one) 2]
  let c : ℕ → ℝ := fun n ↦ genHarmonic n 1 ^ 2 - genHarmonic n 2
  have hc_bnd : ∀ n : ℕ, |c n| ≤ 1 * ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    dsimp only [c]; rw [abs_of_nonneg (genHarmonic_sq_sub_genHarmonic_two_nonneg n)]
    linarith [genHarmonic_nonneg n 2,
      pow_le_pow_left₀ (genHarmonic_nonneg n 1) (genHarmonic_le_succ n zero_le_one) 2]
  have hderiv : ∀ z : ℝ, |z| < 1 →
      HasDerivAt (fun w ↦ (-Real.log (1 - w)) ^ 3 / 3) (∑' n : ℕ, c n * z ^ (1 * n + 0)) z :=
    fun z hz ↦ by
      have h1z : 0 < 1 - z := by linarith [abs_lt.mp hz]
      have hd : HasDerivAt (fun w ↦ (-Real.log (1 - w)) ^ 3 / 3)
          (Real.log (1 - z) ^ 2 / (1 - z)) z :=
        (((((hasDerivAt_id' z).const_sub (1 : ℝ)).log h1z.ne').fun_neg).fun_pow 3).div_const 3
          |>.congr_deriv (by field_simp [h1z.ne']; ring)
      have h_in : Real.log (1 - z) ^ 2 / (1 - z) = ∑' n : ℕ, c n * z ^ (1 * n + 0) := by
        simp only [one_mul, add_zero]
        rw [(summable_mul_pow_of_le_pow hc_bnd hz).tsum_eq_zero_add]
        simp only [c, genHarmonic_zero_left, zero_pow two_ne_zero, zero_mul, sub_zero, zero_add]
        have hs1 : Summable (fun k : ℕ ↦ genHarmonic k 1 / ((k : ℝ) + 1) * z ^ (k + 1)) :=
          ((summable_mul_pow_of_le_pow (c := fun k ↦ genHarmonic k 1 / ((k : ℝ) + 1))
            (C := 1) (d := 1) (fun k ↦ by
            rw [abs_div, abs_of_nonneg (genHarmonic_nonneg k 1),
              abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), one_mul, pow_one]
            exact (div_le_self (genHarmonic_nonneg k 1) (by linarith)).trans
              (genHarmonic_le_succ k zero_le_one)) hz).mul_right z).congr fun k ↦ by
            rw [pow_succ, mul_assoc]
        have ha : HasSum (fun k : ℕ ↦ (genHarmonic k 1 / ((k : ℝ) + 1)) * z ^ (k + 1))
            (Real.log (1 - z) ^ 2 / 2) := by
          rw [log_one_sub_sq_eq_tsum hz]
          simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hs1.hasSum
        have hs2 := (hasSum_sum_range_mul_pow_succ_div_one_sub hz ha ha_bnd).mul_left 2
        rw [show 2 * (Real.log (1 - z) ^ 2 / 2 / (1 - z)) = Real.log (1 - z) ^ 2 / (1 - z)
          by ring] at hs2
        rw [← hs2.tsum_eq]
        exact tsum_congr fun n ↦ by rw [← mul_assoc, two_mul_sum_genHarmonic_div_succ]
      exact h_in ▸ hd
  have heq := eq_tsum_pow_of_hasDerivAt 1 0 le_rfl (by simp) hderiv hc_bnd hx
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at heq; dsimp only [c] at heq; linarith

private lemma odd_div_one_sub_sq_eq_tsum {f : ℝ → ℝ} {p : ℕ} {x : ℝ} (hx : |x| < 1)
    (hf0 : f 0 = 0) (hf : HasSum (fun k : ℕ ↦ x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ^ p) (f x)) :
    f x / (1 - x ^ 2) = ∑' n : ℕ, oddHarmonic (n + 1) (p : ℝ) * x ^ (2 * n + 1) := by
  have hx2 : |x ^ 2| < 1 := abs_pow x 2 ▸ pow_lt_one₀ (abs_nonneg x) hx two_ne_zero
  by_cases hx0 : x = 0
  · subst hx0; simp [hf0]
  · have hbnd : ∀ n : ℕ, |∑ k ∈ Finset.range n, 1 / (2 * (k : ℝ) + 1) ^ p| ≤
        1 * ((n : ℝ) + 1) ^ 1 := fun n ↦ by
      rw [← oddHarmonic_natCast_eq_sum_range, abs_of_nonneg (oddHarmonic_nonneg _ _), one_mul,
        pow_one]; exact (oddHarmonic_le_genHarmonic n (by positivity)).trans
          (genHarmonic_le_succ n (by positivity))
    have hs := (hasSum_sum_range_mul_pow_div_one_sub hx2
      ((hf.mul_right x⁻¹).congr_fun fun k ↦ by rw [pow_add, pow_one, ← pow_mul]; field_simp [hx0])
      hbnd).mul_right x
    rw [show f x * x⁻¹ / (1 - x ^ 2) * x = f x / (1 - x ^ 2) by field_simp [hx0]] at hs
    rw [← hs.tsum_eq]
    exact tsum_congr fun n ↦ by
      rw [oddHarmonic_natCast_eq_sum_range (n + 1) p, ← pow_mul, mul_assoc, ← pow_succ]

private lemma sum_range_two_mul_polylog_two (x s : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), (x ^ (j + 1) / ((j : ℝ) + 1) ^ 2 +
        s * ((-x) ^ (j + 1) / ((j : ℝ) + 1) ^ 2)) =
      ∑ k ∈ Finset.range N, ((1 - s) * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ^ 2 +
        (1 + s) * (x ^ 2) ^ (k + 1) / (4 * ((k : ℝ) + 1) ^ 2)) := by
  induction N with | zero => simp | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show (-x) ^ (2 * N + 1 + 1) = x ^ (2 * N + 1 + 1) by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul, pow_mul, neg_sq],
      show (-x) ^ (2 * N + 1) = -(x ^ (2 * N + 1)) by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ],
      show (x ^ 2) ^ (N + 1) = x ^ (2 * N + 1 + 1) by
        rw [← pow_mul, show 2 * (N + 1) = 2 * N + 1 + 1 by omega]]
    push_cast; rw [show (2 * (N : ℝ) + 1 + 1) = 2 * ((N : ℝ) + 1) by ring, add_assoc]; congr 1
    field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]; ring

/-- Odd-part `HasSum` series for `polylog 2 x - polylog 2 (-x)` on `|x| ≤ 1`. -/
theorem hasSum_polylog_two_odd {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦ 2 * x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ^ 2)
      (polylog 2 x - polylog 2 (-x)) := by
  have hsub := (hasSum_polylog_of_abs_le_one (k := 2) le_rfl hx).sub
    (hasSum_polylog_of_abs_le_one (k := 2) le_rfl (by simpa using hx : |-x| ≤ 1))
  have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · refine (hsub.tendsto_sum_nat.comp hmul2).congr fun N ↦ ?_
    simpa [sub_eq_add_neg, neg_one_mul] using
      (sum_range_two_mul_polylog_two x (-1) N).trans (Finset.sum_congr rfl fun k _ ↦ by ring)
  · refine Summable.of_norm_bounded ((summable_one_div_two_mul_add_one_pow
      (n := 2) le_rfl).mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_div, abs_mul,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
      show (2 : ℝ) * (1 / (2 * (k : ℝ) + 1) ^ 2) = 2 / (2 * (k : ℝ) + 1) ^ 2 by ring]
    exact div_le_div_of_nonneg_right
      (by linarith [pow_le_one₀ (abs_nonneg x) hx (n := 2 * k + 1)]) (by positivity)

/-- Series expansion of `(polylog 2 x - polylog 2 (-x)) / (2 * (1 - x ^ 2))` for `|x| < 1`. -/
theorem polylog_two_odd_div_one_sub_sq_eq_tsum {x : ℝ} (hx : |x| < 1) :
    (polylog 2 x - polylog 2 (-x)) / (2 * (1 - x ^ 2)) =
      ∑' n : ℕ, oddHarmonic (n + 1) 2 * x ^ (2 * n + 1) := by
  rw [show (polylog 2 x - polylog 2 (-x)) / (2 * (1 - x ^ 2)) =
    (polylog 2 x - polylog 2 (-x)) / 2 / (1 - x ^ 2) by rw [div_div, mul_comm 2]]
  simpa only [Nat.cast_ofNat] using
    odd_div_one_sub_sq_eq_tsum (f := fun z ↦ (polylog 2 z - polylog 2 (-z)) / 2) (p := 2) hx
      (by simp [polylog_zero_right]) (((hasSum_polylog_two_odd hx.le).div_const 2).congr_fun
        fun k ↦ by rw [div_div, mul_comm _ 2, mul_div_mul_left _ _ two_ne_zero])

/-- Power-series expansion of `Real.artanh x / (1 - x ^ 2)` for `|x| < 1`. -/
theorem artanh_div_one_sub_sq_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Real.artanh x / (1 - x ^ 2) = ∑' n : ℕ, oddHarmonic (n + 1) 1 * x ^ (2 * n + 1) := by
  have hat : HasSum (fun k : ℕ ↦ x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ^ 1) (Real.artanh x) := by
    have h1 := (Real.hasSum_log_sub_log_of_abs_lt_one hx).div_const 2
    rw [← artanh_eq_sub_log hx] at h1; exact h1.congr_fun fun k ↦ by norm_num; ring
  simpa only [Nat.cast_one] using odd_div_one_sub_sq_eq_tsum (f := Real.artanh) (p := 1) hx
    Real.artanh_zero hat

/-- Power-series expansion of `Real.artanh x ^ 2` for `|x| < 1`. -/
theorem artanh_sq_eq_tsum {x : ℝ} (hx : |x| < 1) :
    Real.artanh x ^ 2 = ∑' n : ℕ, oddHarmonic (n + 1) 1 / ((n : ℝ) + 1) * x ^ (2 * n + 2) := by
  let c : ℕ → ℝ := fun n ↦ 2 * oddHarmonic (n + 1) 1
  have hc_bnd : ∀ n : ℕ, |c n| ≤ 4 * ((n : ℝ) + 1) ^ 1 := fun n ↦ by
    dsimp only [c]; rw [abs_of_nonneg (mul_nonneg zero_le_two (oddHarmonic_nonneg _ _)), pow_one]
    have hoh := (oddHarmonic_le_genHarmonic (n + 1) zero_le_one).trans
      (genHarmonic_le_succ (n + 1) zero_le_one)
    push_cast at hoh ⊢; linarith
  have hderiv : ∀ z : ℝ, |z| < 1 → HasDerivAt (fun w ↦ Real.artanh w ^ 2)
      (∑' n : ℕ, c n * z ^ (2 * n + 1)) z := fun z hz ↦ by
    have hat := ((Real.hasDerivAt_artanh (abs_lt.mp hz)).fun_pow 2).congr_deriv
      (show (↑2 : ℝ) * Real.artanh z ^ (2 - 1) * (1 - z ^ 2)⁻¹ =
        2 * Real.artanh z / (1 - z ^ 2) by norm_num; ring)
    have hts : (2 : ℝ) * Real.artanh z / (1 - z ^ 2) = ∑' n : ℕ, c n * z ^ (2 * n + 1) := by
      rw [mul_div_assoc, artanh_div_one_sub_sq_eq_tsum hz, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by dsimp only [c]; ring
    exact hts ▸ hat
  rw [eq_tsum_pow_of_hasDerivAt 2 1 (by omega) (by simp [Real.artanh_zero]) hderiv hc_bnd hx]
  refine tsum_congr fun n ↦ ?_; dsimp only [c]; push_cast
  rw [show (2 : ℝ) * n + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]
  field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]

/-- Continuity of `polylog 2` on `[0, 1]`. -/
theorem continuousOn_polylog_two_Icc : ContinuousOn (polylog 2) (Icc 0 1) :=
  (continuousOn_polylog_of_two_le le_rfl).mono fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩

/-- Continuity of `x ↦ polylog 2 (-x)` on `[0, 1]`. -/
theorem continuousOn_polylog_two_neg_Icc :
    ContinuousOn (fun x : ℝ ↦ polylog 2 (-x)) (Icc 0 1) :=
  (continuousOn_polylog_of_two_le le_rfl).comp continuous_neg.continuousOn
    fun _ hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-! ### Series Integration and Positive Dilogarithm Moment -/

private lemma integrableOn_and_integral_Ioo_of_tsum_norm {g : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo 0 1)) (hcongr : EqOn g (fun u ↦ ∑' n : ℕ, F n u) (Ioo 0 1))
    (hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 1))
    (hF_sum : Summable (fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, ‖F n u‖)) :
    IntegrableOn g (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, g u) = ∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, F n u := by
  have hts : (∫⁻ u in Ioo (0 : ℝ) 1, ∑' n : ℕ, ‖F n u‖ₑ) =
      ∑' n : ℕ, ‖∫ u in Ioo (0 : ℝ) 1, ‖F n u‖‖ₑ := by
    rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
    exact tsum_congr fun n ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n),
        Real.eNorm_eq_ofReal (integral_nonneg fun u ↦ norm_nonneg (F n u))]
  have hint : IntegrableOn g (Ioo 0 1) := ⟨hg_cont.aestronglyMeasurable measurableSet_Ioo, by
    rw [hasFiniteIntegral_iff_eNorm]
    exact (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
      rw [hcongr hu]; exact eNorm_tsum_le_tsum_eNorm)).trans_lt
        (hts ▸ (tsum_eNorm_ne_top_iff_summable_norm.mpr hF_sum.norm).lt_top)⟩
  exact ⟨hint, by rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]⟩

/-- Termwise `Ioo 0 1` integration and integrability for a continuous limit of a nonnegative
series of integrable functions with summable integrals. -/
theorem integrableOn_and_integral_Ioo_of_tsum {g : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hg_cont : ContinuousOn g (Ioo 0 1)) (hcongr : EqOn g (fun u ↦ ∑' n : ℕ, F n u) (Ioo 0 1))
    (hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 1))
    (hF_nn : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ F n u)
    (hF_eval : ∀ n : ℕ, (∫ u in Ioo (0 : ℝ) 1, F n u) = a n) (ha_sum : Summable a) :
    IntegrableOn g (Ioo 0 1) ∧ (∫ u in Ioo (0 : ℝ) 1, g u) = ∑' n : ℕ, a n := by
  obtain ⟨hint, hev⟩ := integrableOn_and_integral_Ioo_of_tsum_norm hg_cont hcongr hF_int
    (ha_sum.congr fun n ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ Real.norm_of_nonneg (hF_nn n u hu)]
      exact (hF_eval n).symm)
  simp_rw [hF_eval] at hev; exact ⟨hint, hev⟩

/-- Termwise `Ioo 0 1` integration and integrability for a continuous limit of a sign-weighted
series `n ↦ s n * G n` with `|s n| = 1` and nonnegative `G n`. -/
theorem integrableOn_and_integral_Ioo_of_tsum_alt {g : ℝ → ℝ} {s a : ℕ → ℝ} {G : ℕ → ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo 0 1)) (hs_abs : ∀ n : ℕ, |s n| = 1)
    (hcongr : EqOn g (fun u ↦ ∑' n : ℕ, s n * G n u) (Ioo 0 1))
    (hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioo 0 1))
    (hG_nn : ∀ n : ℕ, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ G n u)
    (hG_eval : ∀ n : ℕ, (∫ u in Ioo (0 : ℝ) 1, G n u) = a n) (ha_sum : Summable a) :
    IntegrableOn g (Ioo 0 1) ∧ Summable (fun n : ℕ ↦ s n * a n) ∧
      (∫ u in Ioo (0 : ℝ) 1, g u) = ∑' n : ℕ, s n * a n := by
  have hF_sum : Summable (fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, ‖s n * G n u‖) :=
    ha_sum.congr fun n ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [norm_mul, Real.norm_eq_abs, hs_abs n, one_mul, Real.norm_of_nonneg (hG_nn n u hu)]]
      exact (hG_eval n).symm
  obtain ⟨hint, hev⟩ := integrableOn_and_integral_Ioo_of_tsum_norm hg_cont hcongr
    (fun n ↦ (hG_int n).const_mul (s n)) hF_sum
  have hsa : Summable (fun n : ℕ ↦ s n * a n) := Summable.of_norm_bounded ha_sum fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, hs_abs n, one_mul,
      abs_of_nonneg (hG_eval n ▸ setIntegral_nonneg measurableSet_Ioo (hG_nn n))]
  exact ⟨hint, hsa, hev.trans (tsum_congr fun n ↦ by rw [integral_const_mul, hG_eval n])⟩

/-- Termwise `Ioo 0 1` integration of a continuous function represented as
`∑' n, c n * ((-log y) ^ q * y ^ (m * n + k₀))` with `0 ≤ c n`. -/
theorem integrableOn_and_integral_neg_log_pow_mul_series {g : ℝ → ℝ} (q : ℕ)
    (c a : ℕ → ℝ) (m k₀ : ℕ) (hg_cont : ContinuousOn g (Ioo 0 1))
    (hcongr : EqOn g (fun y ↦ ∑' n : ℕ, c n * ((-Real.log y) ^ q * y ^ (m * n + k₀))) (Ioo 0 1))
    (hc_nn : ∀ n : ℕ, 0 ≤ c n)
    (heval : ∀ n : ℕ, c n * ((q.factorial : ℝ) / ((m * n + k₀ + 1 : ℕ) : ℝ) ^ (q + 1)) = a n)
    (ha_sum : Summable a) :
    IntegrableOn g (Ioo 0 1) ∧ (∫ y in Ioo (0 : ℝ) 1, g y) = ∑' n : ℕ, a n :=
  integrableOn_and_integral_Ioo_of_tsum hg_cont hcongr
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow q (m * n + k₀)).1.const_mul _)
    (fun n y hy ↦ mul_nonneg (hc_nn n) (mul_nonneg
      (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)) q) (pow_nonneg hy.1.le _)))
    (fun n ↦ by
      rw [integral_const_mul,
        (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow q (m * n + k₀)).2]
      exact_mod_cast heval n)
    ha_sum

/-- Even-part dilogarithm identity `polylog 2 x + polylog 2 (-x) = polylog 2 (x ^ 2) / 2` for
`|x| ≤ 1`. -/
theorem polylog_two_even {x : ℝ} (hx : |x| ≤ 1) :
    polylog 2 x + polylog 2 (-x) = polylog 2 (x ^ 2) / 2 := by
  have hadd := (hasSum_polylog_of_abs_le_one (k := 2) le_rfl hx).add
    (hasSum_polylog_of_abs_le_one (k := 2) le_rfl (by simpa using hx : |-x| ≤ 1))
  have hs_sq := (hasSum_polylog_of_abs_le_one (k := 2) le_rfl
    (z := x ^ 2) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx)).div_const 2
  have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  refine HasSum.unique ?_ hs_sq
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · refine (hadd.tendsto_sum_nat.comp hmul2).congr fun N ↦ ?_
    simpa using (sum_range_two_mul_polylog_two x 1 N).trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [sub_self, zero_mul, zero_div, zero_add, show (1 : ℝ) + 1 = 2 by norm_num]
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring)
  · exact hs_sq.summable.norm

private lemma integrableOn_and_integral_neg_log_pow_mul_polylog_div_one_sub {p q : ℕ}
    (hq : 1 ≤ q) (hp : 1 ≤ p) (hpq : p + q = 4)
    (hcont : ContinuousOn (fun u : ℝ ↦ (-Real.log u) ^ p * polylog q u / (1 - u)) (Ioo 0 1)) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ p * polylog q u / (1 - u)) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ p * polylog q u / (1 - u)) =
        (p.factorial : ℝ) * (linearEulerSum q (p + 1) - (riemannZeta 5).re) := by
  have hm : 2 ≤ p + 1 := by omega
  have hqm : q + (p + 1) = 5 := by omega
  have hs0 := summable_genHarmonic_sub_one_div_pow (n := q) (m := p + 1) hq hm
  obtain ⟨hint, heval⟩ := integrableOn_and_integral_Ioo_of_tsum
    (g := fun u ↦ (-Real.log u) ^ p * polylog q u / (1 - u))
    (F := fun n u ↦ genHarmonic (n + 1) q * ((-Real.log u) ^ p * u ^ (n + 1))) hcont
    (fun u hu ↦ by
      dsimp only; rw [mul_div_assoc, polylog_div_one_sub_eq_tsum q (abs_lt_one_Ioo hu),
        ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring)
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow p (n + 1)).1.const_mul _)
    (fun n u hu ↦ mul_nonneg (genHarmonic_nonneg _ _) (mul_nonneg (pow_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) p) (pow_nonneg hu.1.le _)))
    (fun n ↦ by
      rw [integral_const_mul, (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow p (n + 1)).2]
      push_cast; ring)
    (((summable_nat_add_iff 1).mpr hs0).mul_left (p.factorial : ℝ))
  have hshift := (hs0.mul_left (p.factorial : ℝ)).tsum_eq_zero_add
  simp only [genHarmonic_zero_left, zero_div, mul_zero, zero_add] at hshift
  rw [tsum_mul_left, tsum_genHarmonic_sub_one_div_pow hq hm, hqm] at hshift
  exact ⟨hint, heval.trans hshift.symm⟩

private lemma integrableOn_and_integral_log_sq_mul_polylog_two_div_one_sub :
    IntegrableOn (fun u : ℝ ↦ Real.log u ^ 2 * polylog 2 u / (1 - u)) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, Real.log u ^ 2 * polylog 2 u / (1 - u)) =
        2 * (linearEulerSum 2 3 - (riemannZeta 5).re) := by
  simpa [neg_sq, Nat.factorial] using
    integrableOn_and_integral_neg_log_pow_mul_polylog_div_one_sub (p := 2) (q := 2)
      (by omega) (by omega) rfl (((cont_log_Ioo.neg.pow 2).mul
        (continuousOn_polylog_two_Icc.mono Ioo_subset_Icc_self)).div
        (continuousOn_const.sub continuousOn_id) fun _ hu ↦ by dsimp; linarith [hu.2])

/-- Integrability and evaluation of `\int_0^1 \frac{\log(u)^3 \log(1 - u)}{1 - u}\,du`. -/
theorem integrableOn_and_integral_log_cube_mul_log_one_sub_div_one_sub :
    IntegrableOn (fun u : ℝ ↦ Real.log u ^ 3 * Real.log (1 - u) / (1 - u)) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, Real.log u ^ 3 * Real.log (1 - u) / (1 - u)) =
        6 * (linearEulerSum 1 4 - (riemannZeta 5).re) := by
  have hcont_pl1 : ContinuousOn (polylog 1) (Ioo 0 1) :=
    (cont_log_one_sub_Ioo.neg : ContinuousOn (fun x : ℝ ↦ -Real.log (1 - x)) _).congr
      fun u hu ↦ polylog_one_eq_neg_log (abs_lt_one_Ioo hu)
  have h := integrableOn_and_integral_neg_log_pow_mul_polylog_div_one_sub (p := 3) (q := 1) le_rfl
    (by omega) rfl (((cont_log_Ioo.neg.pow 3).mul hcont_pl1).div
      (continuousOn_const.sub continuousOn_id) fun _ hu ↦ by dsimp; linarith [hu.2])
  have heq : EqOn (fun u : ℝ ↦ (-Real.log u) ^ 3 * polylog 1 u / (1 - u))
      (fun u : ℝ ↦ Real.log u ^ 3 * Real.log (1 - u) / (1 - u)) (Ioo 0 1) := fun u hu ↦ by
    dsimp only; rw [polylog_one_eq_neg_log (abs_lt_one_Ioo hu)]; ring
  refine ⟨h.1.congr_fun heq measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo heq, h.2]; norm_num [Nat.factorial]

/-- Integrability and evaluation of `\int_0^1 \frac{(-\log u)^q}{1 - u}\,du = q!\,\zeta(q + 1)`
for `1 ≤ q`. -/
theorem integrableOn_and_integral_neg_log_pow_div_one_sub {q : ℕ} (hq : 1 ≤ q) :
    IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ q / (1 - u)) (Ioo 0 1) ∧
      (∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ q / (1 - u)) =
        (q.factorial : ℝ) * (riemannZeta ((q + 1 : ℕ) : ℂ)).re := by
  have hpoly := (summable_polylog_of_abs_le_one (k := q + 1) (by omega)
    (z := (1 : ℝ)) (by norm_num)).mul_left (q.factorial : ℝ)
  obtain ⟨hint, heval⟩ := integrableOn_and_integral_Ioo_of_tsum
    (g := fun u ↦ (-Real.log u) ^ q / (1 - u)) (F := fun n u ↦ (-Real.log u) ^ q * u ^ n)
    ((cont_log_Ioo.neg.pow q).div (continuousOn_const.sub continuousOn_id)
      fun _ hu ↦ by dsimp; linarith [hu.2])
    (fun u hu ↦ by dsimp only; rw [div_eq_mul_inv,
      ← (hasSum_geometric_of_lt_one hu.1.le hu.2).tsum_eq, ← tsum_mul_left])
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow q n).1)
    (fun n u hu ↦ mul_nonneg (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) q)
      (pow_nonneg hu.1.le n))
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow q n).2)
    (hpoly.congr fun n ↦ by rw [one_pow, mul_one_div])
  refine ⟨hint, heval.trans ?_⟩
  rw [show (∑' n : ℕ, (q.factorial : ℝ) / ((n + 1 : ℝ) ^ (q + 1))) =
    (q.factorial : ℝ) * polylog (q + 1) 1 by
      rw [polylog_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [one_pow, mul_one_div],
    polylog_eq_riemannZeta_re (by omega)]

/-- Integrability and evaluation of `\int_0^1 \frac{\log(1 - x)^2 \mathrm{Li}_2(x)}{x}\,dx =
2\zeta(2)\zeta(3) - \zeta(5)`. -/
theorem integrableOn_and_integral_log_one_sub_sq_mul_polylog_two_div :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - x) ^ 2 * polylog 2 x / x) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, Real.log (1 - x) ^ 2 * polylog 2 x / x) =
        2 * (riemannZeta 2).re * (riemannZeta 3).re - (riemannZeta 5).re := by
  obtain ⟨hi1, he1⟩ := integrableOn_and_integral_neg_log_pow_div_one_sub (q := 2) (by omega)
  obtain ⟨hi2, he2⟩ := integrableOn_and_integral_log_sq_mul_polylog_two_div_one_sub
  obtain ⟨hi3, he3⟩ := integrableOn_and_integral_log_cube_mul_log_one_sub_div_one_sub
  let R1 : ℝ → ℝ := fun u ↦ (riemannZeta 2).re * ((-Real.log u) ^ 2 / (1 - u))
  let R2 : ℝ → ℝ := fun u ↦ Real.log u ^ 2 * polylog 2 u / (1 - u)
  let R3 : ℝ → ℝ := fun u ↦ Real.log u ^ 3 * Real.log (1 - u) / (1 - u)
  have hR1 : IntegrableOn R1 (Ioo 0 1) := hi1.const_mul (riemannZeta 2).re
  obtain ⟨hint, hev⟩ := integrableOn_and_integral_one_sub
    (g := fun x ↦ Real.log (1 - x) ^ 2 * polylog 2 x / x) (h := fun u ↦ (R1 u - R2 u) - R3 u)
    (fun u hu ↦ by
      have hrefl := polylog_two_add_polylog_two_one_sub hu.1 hu.2
      rw [← Harmonic.riemannZeta_two_re] at hrefl
      simp only [R1, R2, R3, sub_sub_cancel]
      rw [show polylog 2 (1 - u) =
        (riemannZeta 2).re - polylog 2 u - Real.log u * Real.log (1 - u) by linarith]; ring)
    ((hR1.sub hi2).sub hi3)
  refine ⟨hint, hev.trans ?_⟩
  rw [integral_sub (f := fun u ↦ R1 u - R2 u) (hR1.sub hi2) hi3, integral_sub hR1 hi2]
  dsimp only [R1, R2, R3]
  rw [integral_const_mul, he1, he2, he3, linearEulerSum_two_three, linearEulerSum_one_four]
  norm_num [Nat.factorial]; ring

end Papers.arxiv_2304_11614
