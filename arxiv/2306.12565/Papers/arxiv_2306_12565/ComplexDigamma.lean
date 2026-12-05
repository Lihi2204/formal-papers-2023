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

public import Papers.arxiv_2306_12565.ComplexZetaGamma
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Complex Digamma Binet Asymptotics and Imaginary-Part Estimates (`arXiv:2306.12565`)

Derivatives and remainder estimates for `emRem` and `Complex.digamma` on `{a : ℂ | 0 < a.re}`,
used for the Example 20 complex logarithmic domain analysis and counterexample in
`Papers/arxiv_2306_12565/LogGammaEvaluations.lean`.

## Main declarations

- `Papers.arxiv_2306_12565.emRemDerivTerm`, `Papers.arxiv_2306_12565.hasDerivAt_emRem`,
  `Papers.arxiv_2306_12565.norm_deriv_emRem_le`: complex derivative and tail decay of `emRem`.
- `Papers.arxiv_2306_12565.norm_emRem_sub_add_half_le`: `|z.im| ^ (-3/2)` bound on
  `emRem (z + 1 / 2) - emRem z`.
- `Papers.arxiv_2306_12565.digamma_eq_binet_deriv`: Binet derivative formula for
  `Complex.digamma` on `0 < a.re`.
- `Papers.arxiv_2306_12565.im_digamma_add_half_sub_digamma_neg`: strict negativity of
  `(Complex.digamma (w + 1 / 2) - Complex.digamma w).im` in the first quadrant.
-/

public section

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-- Derivative with respect to `a` of the `n`-th Binet/Euler–Maclaurin remainder term. -/
noncomputable def emRemDerivTerm (n : ℕ) (a : ℂ) : ℂ :=
  2 * (Complex.log ((n : ℂ) + a + 1) - Complex.log ((n : ℂ) + a)) -
    (2 * ((n : ℂ) + a) + 1) / (((n : ℂ) + a) * ((n : ℂ) + a + 1))

private lemma emRemDerivTerm_eq_integral {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    emRemDerivTerm n a =
      ∫ u in (0 : ℝ)..1, (-2 * (u * (1 - u) : ℂ)) / ((n : ℂ) + a + (u : ℂ)) ^ 3 := by
  set A : ℂ := (n : ℂ) + a
  have hAu_slit : ∀ u ∈ uIcc (0 : ℝ) 1, A + (u : ℂ) ∈ Complex.slitPlane := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [A, Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]))
  have hAu_ne : ∀ u ∈ uIcc (0 : ℝ) 1, A + (u : ℂ) ≠ 0 :=
    fun u hu ↦ Complex.slitPlane_ne_zero (hAu_slit u hu)
  let G : ℝ → ℂ := fun u ↦ 2 * Complex.log (A + (u : ℂ)) +
    2 * (2 * A + 1) / (A + (u : ℂ)) - A * (A + 1) / (A + (u : ℂ)) ^ 2
  have hG : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((-2 * (u * (1 - u) : ℂ)) / (A + (u : ℂ)) ^ 3) u := fun u hu ↦ by
    have hAu_d : HasDerivAt (fun t : ℝ ↦ A + (t : ℂ)) (1 : ℂ) u :=
      Complex.ofRealCLM.hasDerivAt.const_add A
    have hG' := (((hAu_d.clog_real (hAu_slit u hu)).const_mul 2).fun_add
      ((hasDerivAt_const u (2 * (2 * A + 1))).fun_div hAu_d (hAu_ne u hu))).fun_sub
      ((hasDerivAt_const u (A * (A + 1))).fun_div (hAu_d.pow 2) (pow_ne_zero 2 (hAu_ne u hu)))
    refine hG'.congr_deriv ?_
    dsimp only [Pi.pow_apply]
    have hne := hAu_ne u hu
    field_simp [hne]; ring
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ (-2 * (u * (1 - u) : ℂ)) / (A + (u : ℂ)) ^ 3) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.div (continuousOn_const.mul (Complex.continuous_ofReal.mul
      (continuous_const.sub Complex.continuous_ofReal)).continuousOn)
      ((continuous_const.add Complex.continuous_ofReal).continuousOn.pow 3) fun u hu ↦ ?_
    rw [← uIcc_of_le zero_le_one] at hu
    exact pow_ne_zero 3 (hAu_ne u hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  dsimp only [G, emRemDerivTerm]
  have hA_eq : (n : ℂ) + a = A := rfl
  rw [hA_eq]
  have hA0 : A ≠ 0 := by
    simpa using hAu_ne 0 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hA1 : A + 1 ≠ 0 := by
    simpa using hAu_ne 1 (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  simp only [Complex.ofReal_zero, Complex.ofReal_one, add_zero]
  field_simp [hA0, hA1]; ring

private lemma norm_emRemDerivTerm_le {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    ‖emRemDerivTerm n a‖ ≤ 2 * ((n : ℝ) + a.re) ^ (-3 : ℝ) := by
  rw [emRemDerivTerm_eq_integral ha n]
  have hpos : 0 < (n : ℝ) + a.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * ((n : ℝ) + a.re) ^ (-3 : ℝ)) fun u hu ↦ ?_).trans
    (by simp [abs_of_nonneg zero_le_one])
  rw [uIoc_of_le zero_le_one] at hu
  have hre_le : (n : ℝ) + a.re ≤ ((n : ℂ) + a + (u : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
    linarith [hu.1.le]
  have hnorm_ge : (n : ℝ) + a.re ≤ ‖(n : ℂ) + a + (u : ℂ)‖ :=
    hre_le.trans (Complex.re_le_norm _)
  have hhu : ‖(-2 * ((u : ℝ) * (1 - u) : ℂ))‖ ≤ 2 := by
    rw [show (-2 * ((u : ℝ) * (1 - u) : ℂ)) = ((-2 * (u * (1 - u)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
      abs_of_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2))]
    nlinarith [hu.1.le, hu.2]
  rw [norm_div, norm_pow, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_natCast, div_eq_mul_inv]
  calc ‖-2 * ((u : ℝ) * (1 - u) : ℂ)‖ * (‖(n : ℂ) + a + (u : ℂ)‖ ^ 3)⁻¹
      ≤ 2 * (‖(n : ℂ) + a + (u : ℂ)‖ ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hhu (by positivity)
    _ ≤ 2 * (((n : ℝ) + a.re) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hnorm_ge 3))
          zero_le_two

private lemma norm_emRemDerivTerm_le_im {a : ℂ} (ha : 0 < a.re) (ha_im : a.im ≠ 0) (n : ℕ) :
    ‖emRemDerivTerm n a‖ ≤ 2 * ((n : ℝ) ^ 2 + a.im ^ 2) ^ (-3 / 2 : ℝ) := by
  rw [emRemDerivTerm_eq_integral ha n]
  set B : ℝ := (n : ℝ) ^ 2 + a.im ^ 2
  have hB : 0 < B := by positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * B ^ (-3 / 2 : ℝ))
    fun u hu ↦ ?_).trans (by simp [abs_of_nonneg zero_le_one])
  rw [uIoc_of_le zero_le_one] at hu
  have hhu : ‖(-2 * ((u : ℝ) * (1 - u) : ℂ))‖ ≤ 2 := by
    rw [show (-2 * ((u : ℝ) * (1 - u) : ℂ)) = ((-2 * (u * (1 - u)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
      abs_of_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2))]
    nlinarith [hu.1.le, hu.2]
  have hsq_le : B ≤ ‖(n : ℂ) + a + (u : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.add_im, Complex.natCast_im, Complex.ofReal_im, zero_add, add_zero]
    have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + a.re + u) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith [hu.1]) 2
    dsimp [B]; linarith
  have hpow3 : B ^ (3 / 2 : ℝ) ≤ ‖(n : ℂ) + a + (u : ℂ)‖ ^ 3 := by
    have hpow := Real.rpow_le_rpow hB.le hsq_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [← Real.rpow_natCast ‖(n : ℂ) + a + (u : ℂ)‖ 2,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hpow
  rw [norm_div, norm_pow, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hB.le,
    ← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) hhu (by positivity) hpow3

private lemma summable_emRemDerivTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ ↦ emRemDerivTerm n z) := by
  rw [← summable_nat_add_iff 1]
  have hps : Summable (fun n : ℕ ↦ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))).mul_left 2
  refine hps.of_norm_bounded fun n ↦ (norm_emRemDerivTerm_le hz (n + 1)).trans ?_
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by push_cast; linarith), Real.rpow_natCast, one_div]
  push_cast
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)) zero_le_two

lemma hasDerivAt_emRem {a : ℂ} (ha : 0 < a.re) :
    HasDerivAt emRem (∑' n : ℕ, emRemDerivTerm n a) a := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hg_eq : ∀ (n : ℕ) {z : ℂ}, 0 < z.re →
      HasDerivAt (emRemTerm n) (emRemDerivTerm n z) z := fun n {z} hz ↦ by
    have h1 : (n : ℂ) + z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by
        simp only [Complex.add_re, Complex.natCast_re]
        linarith [Nat.cast_nonneg (α := ℝ) n]))
    have h2 : (n : ℂ) + z + 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hd1 : HasDerivAt (fun w : ℂ ↦ (n : ℂ) + w) 1 z :=
      (hasDerivAt_id' z).const_add (n : ℂ)
    have hd2 : HasDerivAt (fun w : ℂ ↦ (n : ℂ) + w + 1) 1 z :=
      hd1.add_const (1 : ℂ)
    have htot := (((hd1.const_mul 2).add_const (1 : ℂ)).fun_mul
      ((hd2.clog h2).fun_sub (hd1.clog h1))).sub_const (2 : ℂ)
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
      emRemTerm_def n w)).congr_deriv ?_
    dsimp [emRemDerivTerm]
    have hne1 := Complex.slitPlane_ne_zero h1
    have hne2 := Complex.slitPlane_ne_zero h2
    field_simp [hne1, hne2]; ring
  have hderiv_tail : HasDerivAt (fun z ↦ ∑' n : ℕ, emRemTerm (n + 1) z)
      (∑' n : ℕ, emRemDerivTerm (n + 1) a) a := by
    have ht := tendstoLocallyUniformlyOn_emRem_tail.deriv (Eventually.of_forall fun N ↦
      DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_emRemTerm (n + 1)) hU_open
    have hpt := ht.tendsto_at ha
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, emRemDerivTerm (n + 1) a) atTop
        (𝓝 (∑' n : ℕ, emRemDerivTerm (n + 1) a)) :=
      ((summable_nat_add_iff 1).mpr (summable_emRemDerivTerm ha)).hasSum.tendsto_sum_nat
    have heq_f : ∀ N : ℕ, deriv (fun z ↦ ∑ n ∈ Finset.range N, emRemTerm (n + 1) z) a =
        ∑ n ∈ Finset.range N, emRemDerivTerm (n + 1) a := fun N ↦
      (HasDerivAt.fun_sum fun n _ ↦ hg_eq (n + 1) ha).deriv
    have hpt' : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, emRemDerivTerm (n + 1) a) atTop
        (𝓝 (deriv (fun z ↦ ∑' n : ℕ, emRemTerm (n + 1) z) a)) := by
      simpa only [Function.comp_apply, heq_f] using hpt
    rw [← tendsto_nhds_unique hpt' hlim]
    have hdiff_tail : DifferentiableOn ℂ (fun z ↦ ∑' n : ℕ, emRemTerm (n + 1) z) U :=
      tendstoLocallyUniformlyOn_emRem_tail.differentiableOn (Eventually.of_forall fun N ↦
        DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_emRemTerm (n + 1)) hU_open
    exact (hdiff_tail.differentiableAt (hU_open.mem_nhds ha)).hasDerivAt
  have hcomb : HasDerivAt (fun z ↦ emRemTerm 0 z + ∑' n : ℕ, emRemTerm (n + 1) z)
      (emRemDerivTerm 0 a + ∑' n : ℕ, emRemDerivTerm (n + 1) a) a := (hg_eq 0 ha).add hderiv_tail
  rw [(summable_emRemDerivTerm ha).tsum_eq_zero_add]
  refine hcomb.congr_of_eventuallyEq (eventually_of_mem (hU_open.mem_nhds ha)
    fun z (hz : 0 < z.re) ↦ ?_)
  have hsz : Summable (fun n : ℕ ↦ emRemTerm n z) := by
    rw [← summable_nat_add_iff 1]
    have hnorm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine hnorm.of_norm_bounded fun n ↦ (norm_emRemTerm_le hz (n + 1)).trans ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by push_cast; linarith),
      Real.rpow_natCast, one_div]
    push_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  exact (emRem_def z).trans hsz.tsum_eq_zero_add

lemma norm_deriv_emRem_le {a : ℂ} (ha : 1 < a.re) :
    ‖deriv emRem a‖ ≤ 1 / (a.re - 1) ^ 2 := by
  have ha0 : 0 < a.re := by linarith
  rw [(hasDerivAt_emRem ha0).deriv]
  have hterm : ∀ n : ℕ,
      ‖emRemDerivTerm n a‖ ≤ 1 / ((n : ℝ) + a.re - 1) ^ 2 - 1 / ((n : ℝ) + a.re) ^ 2 :=
    fun n ↦ (norm_emRemDerivTerm_le ha0 n).trans (by
      set r : ℝ := (n : ℝ) + a.re
      have hr : 1 < r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hp1 : 0 < r - 1 := by linarith
      have hp2 : 0 < r := by linarith
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp2.le, Real.rpow_natCast,
        ← div_eq_mul_inv, one_div, one_div,
        inv_sub_inv (pow_ne_zero 2 hp1.ne') (pow_ne_zero 2 hp2.ne'),
        div_le_div_iff₀ (pow_pos hp2 3) (mul_pos (pow_pos hp1 2) (pow_pos hp2 2))]
      nlinarith [sq_nonneg r])
  have hsum_tel : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + a.re - 1) ^ 2 - 1 / ((n : ℝ) + a.re) ^ 2)
      (1 / (a.re - 1) ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (one_div_le_one_div_of_le
      (pow_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) 2)
      (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith) 2)))]
    have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / ((n : ℝ) + a.re - 1) ^ 2 - 1 / ((n : ℝ) + a.re) ^ 2) =
        1 / (a.re - 1) ^ 2 - 1 / ((N : ℝ) + a.re - 1) ^ 2 := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, show ((k + 1 : ℕ) : ℝ) + a.re - 1 = (k : ℝ) + a.re by
          push_cast; ring]
        ring
    simp_rw [htel]
    have h0 : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + a.re - 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
    simpa using tendsto_const_nhds.sub h0
  have hsum_norm : Summable (fun n : ℕ ↦ ‖emRemDerivTerm n a‖) :=
    hsum_tel.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm hsum_tel.summable).trans_eq hsum_tel.tsum_eq)

lemma norm_emRem_sub_add_half_le {z : ℂ} (hz : 0 < z.re) (hz_im : 1 ≤ |z.im|) :
    ‖emRem (z + 1 / 2) - emRem z‖ ≤
      (1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) / |z.im| ^ (3 / 2 : ℝ) := by
  have hz_im0 : z.im ≠ 0 := abs_pos.mp (by linarith)
  have hU_open : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv emRem (z + (t : ℂ))) (uIcc 0 (1 / 2)) := by
    have hd_an : AnalyticOnNhd ℂ (deriv emRem) {w : ℂ | 0 < w.re} :=
      (differentiableOn_emRem.analyticOnNhd hU_open).deriv
    refine hd_an.continuousOn.comp
      (continuous_const.add Complex.continuous_ofReal).continuousOn fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]; linarith [ht.1]
  have hder : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ emRem (z + (s : ℂ))) (deriv emRem (z + (t : ℂ))) t := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have hre : 0 < (z + (t : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith [ht.1]
    have hd_em := (differentiableOn_emRem.differentiableAt (hU_open.mem_nhds hre)).hasDerivAt
    have hd_lin : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ)) 1 t :=
      Complex.ofRealCLM.hasDerivAt.const_add z
    simpa [Function.comp_def] using hd_em.scomp t hd_lin
  have heq_int : emRem (z + 1 / 2) - emRem z =
      ∫ t in (0 : ℝ)..(1 / 2), deriv emRem (z + (t : ℂ)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    simpa only [Complex.ofReal_zero, add_zero, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl]
      using h.symm
  have hps : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (summable_nat_add_iff 1).mpr
      ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num))
  have hbd_deriv : ∀ t ∈ uIoc (0 : ℝ) (1 / 2), ‖deriv emRem (z + (t : ℂ))‖ ≤
      (2 + 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) /
        |z.im| ^ (3 / 2 : ℝ) := fun t ht ↦ by
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have hre : 0 < (z + (t : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith [ht.1]
    have him : (z + (t : ℂ)).im = z.im := by simp
    rw [(hasDerivAt_emRem hre).deriv]
    have hsum_n : Summable (fun n : ℕ ↦ ‖emRemDerivTerm n (z + (t : ℂ))‖) :=
      (summable_emRemDerivTerm hre).norm
    have htail_bd : ∀ n : ℕ, ‖emRemDerivTerm (n + 1) (z + (t : ℂ))‖ ≤
        (2 / |z.im| ^ (3 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun n ↦ by
      refine (norm_emRemDerivTerm_le_im hre (by rwa [him]) (n + 1)).trans ?_
      rw [him]
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hsq_pos : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * z.im ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero hz_im0)
      have hsq_le : (((n + 1 : ℕ) : ℝ) ^ 2 * z.im ^ 2) ^ (3 / 4 : ℝ) ≤
          (((n + 1 : ℕ) : ℝ) ^ 2 + z.im ^ 2) ^ (3 / 2 : ℝ) := by
        have hbase : ((n + 1 : ℕ) : ℝ) ^ 2 * z.im ^ 2 ≤
            (((n + 1 : ℕ) : ℝ) ^ 2 + z.im ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) ^ 2), sq_nonneg (z.im ^ 2)]
        have hp := Real.rpow_le_rpow hsq_pos.le hbase (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ 2 + z.im ^ 2) 2,
          ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = (3 / 2 : ℝ) by norm_num] at hp
        exact hp
      have hlhs : (((n + 1 : ℕ) : ℝ) ^ 2 * z.im ^ 2) ^ (3 / 4 : ℝ) =
          ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * |z.im| ^ (3 / 2 : ℝ) := by
        rw [← sq_abs z.im, ← mul_pow, ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) * |z.im|) 2,
          ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = (3 / 2 : ℝ) by norm_num,
          Real.mul_rpow hn1.le (abs_nonneg _)]
      rw [hlhs] at hsq_le
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + z.im ^ 2),
        ← div_eq_mul_inv,
        show (2 / |z.im| ^ (3 / 2 : ℝ)) * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ =
          2 / (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * |z.im| ^ (3 / 2 : ℝ)) by ring]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) hsq_le
    have h0_bd : ‖emRemDerivTerm 0 (z + (t : ℂ))‖ ≤ 2 / |z.im| ^ (3 / 2 : ℝ) := by
      refine (norm_emRemDerivTerm_le_im hre (by rwa [him]) 0).trans ?_
      rw [him, Nat.cast_zero, zero_pow two_ne_zero, zero_add, ← sq_abs z.im,
        ← Real.rpow_natCast |z.im| 2, ← Real.rpow_mul (abs_nonneg _),
        show ((2 : ℕ) : ℝ) * (-3 / 2 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hz_im (by norm_num))
    have htail_sum := ((summable_nat_add_iff 1).mpr hsum_n).tsum_le_tsum htail_bd
      (hps.mul_left _)
    rw [tsum_mul_left] at htail_sum
    calc ‖∑' n : ℕ, emRemDerivTerm n (z + (t : ℂ))‖
        ≤ ∑' n : ℕ, ‖emRemDerivTerm n (z + (t : ℂ))‖ := norm_tsum_le_tsum_norm hsum_n
      _ = ‖emRemDerivTerm 0 (z + (t : ℂ))‖ + ∑' n : ℕ, ‖emRemDerivTerm (n + 1) (z + (t : ℂ))‖ :=
          hsum_n.tsum_eq_zero_add
      _ ≤ 2 / |z.im| ^ (3 / 2 : ℝ) +
            (2 / |z.im| ^ (3 / 2 : ℝ)) * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          add_le_add h0_bd htail_sum
      _ = (2 + 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) / |z.im| ^ (3 / 2 : ℝ) := by
          ring
  rw [heq_int]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd_deriv).trans ?_
  rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have heq : (2 + 2 * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) /
      |z.im| ^ (3 / 2 : ℝ) * (1 / 2) =
      (1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) / |z.im| ^ (3 / 2 : ℝ) := by
    ring
  exact heq.le

lemma hasDerivAt_deriv_hurwitzZetaCont_zero {a : ℂ} (ha : 0 < a.re) :
    HasDerivAt (fun u : ℂ ↦ deriv (fun s ↦ Complex.hurwitzZetaCont s u) 0)
      (Complex.digamma a) a := by
  let f : ℂ → ℂ := fun u ↦ deriv (fun s ↦ Complex.hurwitzZetaCont s u) 0
  have hf_diff : DifferentiableAt ℂ f a :=
    differentiableOn_deriv_hurwitzZetaCont_zero.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)
  have hlogD : logDeriv (fun u : ℂ ↦ Complex.exp (f u)) a = deriv f a := by
    rw [logDeriv_apply, (HasDerivAt.cexp hf_diff.hasDerivAt).deriv,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hgamD : logDeriv (fun u : ℂ ↦ Complex.Gamma u / (Real.sqrt (2 * Real.pi) : ℂ)) a =
      Complex.digamma a := by
    rw [logDeriv_apply, deriv_div_const, div_div_div_cancel_right₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))),
      ← logDeriv_apply, Complex.digamma_def]
  have heq_f : (fun u : ℂ ↦ Complex.exp (f u)) =ᶠ[𝓝 a]
      fun u : ℂ ↦ Complex.Gamma u / (Real.sqrt (2 * Real.pi) : ℂ) :=
    eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)
      fun u hu ↦ exp_deriv_hurwitzZetaCont_zero hu
  have hderiv_eq : deriv f a = Complex.digamma a := by
    rw [← hlogD, logDeriv_apply, heq_f.deriv_eq, heq_f.eq_of_nhds, ← logDeriv_apply, hgamD]
  rw [← hderiv_eq]
  exact hf_diff.hasDerivAt

lemma digamma_eq_binet_deriv {a : ℂ} (ha : 0 < a.re) :
    Complex.digamma a = Complex.log a - 1 / (2 * a) + (1 / 2) * deriv emRem a := by
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hbin : (fun u : ℂ ↦ deriv (fun s ↦ Complex.hurwitzZetaCont s u) 0) =ᶠ[𝓝 a]
      fun u : ℂ ↦ (u - 1 / 2) * Complex.log u - u + (1 / 2) * emRem u :=
    eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)
      fun u hu ↦ deriv_hurwitzZetaCont_zero_eq_binet hu
  have hd1 := (hasDerivAt_deriv_hurwitzZetaCont_zero ha).congr_of_eventuallyEq hbin.symm
  have hlog := (hasDerivAt_id' a).clog (Complex.mem_slitPlane_iff.mpr (Or.inl ha))
  have hd2 := ((((hasDerivAt_id' a).sub_const (1 / 2 : ℂ)).fun_mul hlog).fun_sub
    (hasDerivAt_id' a)).fun_add ((hasDerivAt_emRem ha).const_mul (1 / 2 : ℂ))
  rw [hd1.unique hd2, (hasDerivAt_emRem ha).deriv]
  field_simp [ha_ne]; ring

lemma log_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have hargA : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hargB : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hsub : (Complex.log a - Complex.log b).im = a.arg - b.arg := by
    simp [Complex.log_im]
  have him1 : -Real.pi < (Complex.log a - Complex.log b).im := by
    rw [hsub]; linarith [abs_lt.mp hargA, abs_lt.mp hargB]
  have him2 : (Complex.log a - Complex.log b).im ≤ Real.pi := by
    rw [hsub]; linarith [abs_lt.mp hargA, abs_lt.mp hargB]
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hb0 : b ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hb; exact lt_irrefl 0 hb
  rw [← Complex.log_exp him1 him2, Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hb0]

lemma tendsto_digamma_add_half_sub_digamma_atTop (w : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.digamma (w + (N : ℂ) + 1 / 2) - Complex.digamma (w + (N : ℂ)))
      atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 - w.re)
  have hlarge : ∀ᶠ N : ℕ in atTop, N₀ ≤ N := eventually_ge_atTop N₀
  have hre : ∀ {N : ℕ}, N₀ ≤ N → 1 < (w + (N : ℂ)).re := fun {N} hN ↦ by
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [Complex.add_re, Complex.natCast_re]; linarith
  have hev : (fun N : ℕ ↦
      Complex.digamma (w + (N : ℂ) + 1 / 2) - Complex.digamma (w + (N : ℂ))) =ᶠ[atTop]
      fun N : ℕ ↦ Complex.log ((w + (N : ℂ) + 1 / 2) / (w + (N : ℂ))) -
        (1 / (2 * (w + (N : ℂ) + 1 / 2)) - 1 / (2 * (w + (N : ℂ)))) +
        (1 / 2) * (deriv emRem (w + (N : ℂ) + 1 / 2) - deriv emRem (w + (N : ℂ))) := by
    filter_upwards [hlarge] with N hN
    have h1 : 1 < (w + (N : ℂ)).re := hre hN
    have h2 : 1 < (w + (N : ℂ) + 1 / 2).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      rw [← Complex.add_re w (N : ℂ)]; linarith [h1]
    rw [digamma_eq_binet_deriv (by linarith), digamma_eq_binet_deriv (by linarith),
      log_div_of_re_pos (by linarith) (by linarith)]
    ring
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (w + (N : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := w.re))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hlarge] with N hN
    have hp := hre hN
    rw [Complex.add_re, Complex.natCast_re] at hp
    rw [norm_div, norm_one, one_div, one_div]
    have hle : (N : ℝ) + w.re ≤ (w + (N : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    exact inv_anti₀ (by linarith) (hle.trans (Complex.re_le_norm _))
  have hinv_half : Tendsto (fun N : ℕ ↦ 1 / (w + (N : ℂ) + 1 / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := w.re + 1 / 2))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hlarge] with N hN
    have hp := hre hN
    rw [Complex.add_re, Complex.natCast_re] at hp
    have hle : (N : ℝ) + (w.re + 1 / 2) ≤ (w + (N : ℂ) + 1 / 2).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    rw [norm_div, norm_one, one_div]
    exact (inv_anti₀ (by linarith) (hle.trans (Complex.re_le_norm _))).trans_eq
      (one_div ((N : ℝ) + (w.re + 1 / 2))).symm
  have hlog : Tendsto (fun N : ℕ ↦ Complex.log ((w + (N : ℂ) + 1 / 2) / (w + (N : ℂ))))
      atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ ↦ (w + (N : ℂ) + 1 / 2) / (w + (N : ℂ))) atTop (𝓝 1) := by
      have heq : (fun N : ℕ ↦ (w + (N : ℂ) + 1 / 2) / (w + (N : ℂ))) =ᶠ[atTop]
          fun N : ℕ ↦ 1 + (1 / 2 : ℂ) * (1 / (w + (N : ℂ))) := by
        filter_upwards [hlarge] with N hN
        have hne : w + (N : ℂ) ≠ 0 := fun h ↦ by
          have := hre hN; rw [h, Complex.zero_re] at this; linarith
        field_simp [hne]
      rw [tendsto_congr' heq]
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hinv)
    have hclog :=
      (Complex.hasDerivAt_log (by norm_num : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt
    simpa only [Function.comp_def, Complex.log_one] using hclog.tendsto.comp hq
  have hrem : Tendsto (fun N : ℕ ↦ deriv emRem (w + (N : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := w.re))).atTop_add
            (tendsto_const_nhds (x := (-1 : ℝ))))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hlarge] with N hN
    have hbd := norm_deriv_emRem_le (hre hN)
    simp only [Complex.add_re, Complex.natCast_re] at hbd
    exact hbd.trans_eq (by dsimp [Function.comp_def]; ring)
  have hrem_half : Tendsto (fun N : ℕ ↦ deriv emRem (w + (N : ℂ) + 1 / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          ((tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := w.re + 1 / 2))).atTop_add
            (tendsto_const_nhds (x := (-1 : ℝ))))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hlarge] with N hN
    have hreN := hre hN
    rw [Complex.add_re, Complex.natCast_re] at hreN
    have hp : 1 < (w + (N : ℂ) + 1 / 2).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    have hbd := norm_deriv_emRem_le hp
    simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re] at hbd
    exact hbd.trans_eq (by dsimp [Function.comp_def]; ring)
  have h1 : Tendsto (fun N : ℕ ↦
      1 / (2 * (w + (N : ℂ) + 1 / 2)) - 1 / (2 * (w + (N : ℂ)))) atTop (𝓝 0) := by
    have hs1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℂ) * (1 / (w + (N : ℂ) + 1 / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hinv_half
    have hs2 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℂ) * (1 / (w + (N : ℂ)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul hinv
    simpa [div_eq_mul_inv, mul_comm, sub_self] using hs1.sub hs2
  have h2 : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℂ) * (deriv emRem (w + (N : ℂ) + 1 / 2) - deriv emRem (w + (N : ℂ))))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul (hrem_half.sub hrem)
  simpa using (hlog.sub h1).add h2

theorem im_digamma_add_half_sub_digamma_neg {w : ℂ} (hw_re : 0 < w.re) (hw_im : 0 < w.im) :
    (Complex.digamma (w + 1 / 2) - Complex.digamma w).im < 0 := by
  have hw_ne : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw12_ne : ∀ m : ℕ, w + 1 / 2 ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re,
      Complex.one_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let term : ℕ → ℂ := fun k ↦ (1 / 2 : ℂ) / ((w + (k : ℂ)) * (w + (k : ℂ) + 1 / 2))
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, term k =
      (Complex.digamma (w + 1 / 2) - Complex.digamma w) -
        (Complex.digamma (w + (N : ℂ) + 1 / 2) - Complex.digamma (w + (N : ℂ))) := fun N ↦ by
    rw [show w + (N : ℂ) + 1 / 2 = w + 1 / 2 + (N : ℂ) by ring,
      Complex.digamma_apply_add_nat hw12_ne N, Complex.digamma_apply_add_nat hw_ne N]
    have hdiff : ∑ k ∈ Finset.range N, (w + 1 / 2 + (k : ℂ))⁻¹ -
        ∑ k ∈ Finset.range N, (w + (k : ℂ))⁻¹ = -∑ k ∈ Finset.range N, term k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [term]
      have hne1 : w + (k : ℂ) ≠ 0 := by
        rw [add_comm]; exact natCast_add_ne_zero_of_re_pos hw_re k
      have hne2 : w + (k : ℂ) + 1 / 2 ≠ 0 := by
        have h : 0 < (w + 1 / 2).re := by simp; linarith
        rw [show w + (k : ℂ) + 1 / 2 = (k : ℂ) + (w + 1 / 2) by ring]
        exact natCast_add_ne_zero_of_re_pos h k
      rw [show w + 1 / 2 + (k : ℂ) = w + (k : ℂ) + 1 / 2 by ring, inv_sub_inv hne2 hne1]
      field_simp [hne1, hne2]; ring
    have hsub : (Complex.digamma (w + 1 / 2) - Complex.digamma w) -
        ((Complex.digamma (w + 1 / 2) + ∑ k ∈ Finset.range N, (w + 1 / 2 + (k : ℂ))⁻¹) -
          (Complex.digamma w + ∑ k ∈ Finset.range N, (w + (k : ℂ))⁻¹)) =
        -(∑ k ∈ Finset.range N, (w + 1 / 2 + (k : ℂ))⁻¹ -
          ∑ k ∈ Finset.range N, (w + (k : ℂ))⁻¹) := by ring
    rw [hsub, hdiff, neg_neg]
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, term k) atTop
      (𝓝 (Complex.digamma (w + 1 / 2) - Complex.digamma w)) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub (tendsto_digamma_add_half_sub_digamma_atTop w)
  have hsum_norm : Summable (fun k : ℕ ↦ ‖term k‖) := by
    rw [← summable_nat_add_iff 1]
    have hps : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left (1 / 2)
    refine hps.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    dsimp [term]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hre1 : ((k + 1 : ℕ) : ℝ) ≤ ‖w + ((k + 1 : ℕ) : ℂ)‖ :=
      le_trans (by simp only [Complex.add_re, Complex.natCast_re]; linarith)
        (Complex.re_le_norm _)
    have hre2 : ((k + 1 : ℕ) : ℝ) ≤ ‖w + ((k + 1 : ℕ) : ℂ) + 1 / 2‖ :=
      le_trans (by
        simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.one_re]
        linarith) (Complex.re_le_norm _)
    have hmul : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ‖w + ((k + 1 : ℕ) : ℂ)‖ * ‖w + ((k + 1 : ℕ) : ℂ) + 1 / 2‖ := by
      rw [sq]; exact mul_le_mul hre1 hre2 hk1.le (norm_nonneg _)
    have hinv : (‖w + ((k + 1 : ℕ) : ℂ)‖ * ‖w + ((k + 1 : ℕ) : ℂ) + 1 / 2‖)⁻¹ ≤
        (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hk1 2) hmul
    rw [norm_div, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, div_eq_mul_inv,
      one_div (((k + 1 : ℕ) : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hhas : HasSum term (Complex.digamma (w + 1 / 2) - Complex.digamma w) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr htend
  have hhas_im : HasSum (fun k : ℕ ↦ -(term k).im)
      (-(Complex.digamma (w + 1 / 2) - Complex.digamma w).im) :=
    (-Complex.imCLM).hasSum hhas
  have hterm_pos : ∀ k : ℕ, 0 < -(term k).im := fun k ↦ by
    set Z : ℂ := (w + (k : ℂ)) * (w + (k : ℂ) + 1 / 2)
    have hZ_im : 0 < Z.im := by
      dsimp [Z]
      rw [Complex.mul_im]
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
        Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div,
        add_zero]
      have hr : 0 < (w.re + (k : ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hZ_ne : Z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hZ_im; exact lt_irrefl 0 hZ_im
    dsimp [term]
    rw [show (1 / 2 : ℂ) / Z = ((1 / 2 : ℝ) : ℂ) * Z⁻¹ by norm_num; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im,
      neg_div, mul_neg, neg_neg]
    exact mul_pos (by norm_num) (div_pos hZ_im (Complex.normSq_pos.mpr hZ_ne))
  have hsum_pos := sum_le_hasSum ({0} : Finset ℕ) (fun k _ ↦ (hterm_pos k).le) hhas_im
  simp only [Finset.sum_singleton] at hsum_pos
  linarith [hterm_pos 0]

end Papers.arxiv_2306_12565
