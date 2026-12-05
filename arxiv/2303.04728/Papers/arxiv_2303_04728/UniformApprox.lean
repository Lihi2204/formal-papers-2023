module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2303_04728.Defs

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Papers.arxiv_2303_04728.LorentzBall
import Papers.arxiv_2303_04728.VolumeAsymptotics
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.Pi

/-!
# Uniform Approximation of Rearranged Coordinates in Normalized Lorentz Balls

This module proves the uniform approximation of the non-increasing absolute rearrangement
$(\widetilde{X}_1^{(n)})^*, \dots, (\widetilde{X}_n^{(n)})^*$ of a uniform random vector
$\widetilde{X}^{(n)}$ in $\widetilde{\mathbb{D}}_{q,1}^n$ ($1 < q \le \infty$) by the
limiting order curve $G_q((i - 1)/n)$ at scale $\delta_n$.

## Main declarations

- `tendsto_approxErrorScale_zero`: $\delta_n \to 0$ as $n \to \infty$ for $1 < q \le \infty$.
- `exists_seq_tendsto_atTop_mul_approxErrorScale_tendsto_zero`: existence of $a_n \to \infty$
  with $a_n \delta_n \to 0$ and $a_n \delta_n \le 1$.
- `tendsto_prob_sup_abs_rearr_sub_limitOrderCurve`: probability convergence
  $\mathbb{P}[\sup_{i < n} |(\widetilde{X}^{(n)})^*_i - G_q(i/n)| \ge a_n \delta_n] \to 0$
  for any $a_n \to \infty$.
- `tendsto_measure_sup_abs_rearr_sub_limitOrderCurve`,
  `tendsto_prob_sup_abs_rearr_sub_limitOrderCurve_of_finset_sup'`,
  `tendsto_prob_lInfNorm_sub_limitOrderCurve_zero`,
  `tendsto_prob_const_le_abs_lInfNorm_sub_limitOrderCurve_zero`: `Measure`, `Finset.sup'`, and
  $\ell_\infty$-norm corollaries.

## Source correspondence

Corresponds to `lem:uniform-app` in Section 3.2 of Zakhar Kabluchko, Joscha Prochno, and
Mathias Sonnleitner, "A probabilistic approach to Lorentz balls $\ell_{q,1}^n$"
(`arXiv:2303.04728`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_04728

/-! ### 1. Asymptotics of the Approximation Error Scale -/

private lemma invExp_two : invExp (2 : ℝ≥0∞) = 1 / 2 := by simp [invExp_def, one_div]

private lemma tendsto_log_div_sqrt_zero :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero

/-- For $1 < q \le \infty$, the approximation error scale $\delta_n$ converges to $0$ as
$n \to \infty$. -/
theorem tendsto_approxErrorScale_zero {q : ℝ≥0∞} (hq : 1 < q) :
    Tendsto (approxErrorScale q) atTop (𝓝 0) := by
  have hfn : approxErrorScale q = fun n : ℕ ↦
      if q = ⊤ then (Real.log n)⁻¹
      else if q < 2 then (n : ℝ) ^ (-(1 - invExp q))
      else if q = 2 then (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n
      else (n : ℝ) ^ (-invExp q) := funext (approxErrorScale_def q)
  rw [hfn]
  by_cases hqt : q = ⊤
  · simp only [hqt, ↓reduceIte]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  · simp only [hqt, ↓reduceIte]
    by_cases hq2 : q < 2
    · simp only [hq2, ↓reduceIte]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr (invExp_lt_one hq))).comp
        tendsto_natCast_atTop_atTop
    · simp only [hq2, ↓reduceIte]
      by_cases hq2eq : q = 2
      · simp only [hq2eq, ↓reduceIte]
        refine (tendsto_log_div_sqrt_zero.comp tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_apply]
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_mul_eq_div]
      · simp only [hq2eq, ↓reduceIte]
        exact (tendsto_rpow_neg_atTop (invExp_pos (zero_lt_one.trans hq).ne' hqt)).comp
          tendsto_natCast_atTop_atTop

private lemma tendsto_natCast_mul_approxErrorScale_sq_atTop {q : ℝ≥0∞} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * approxErrorScale q n ^ 2) atTop atTop := by
  by_cases hqt : q = ⊤
  · subst hqt
    have hlog_pos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x ^ (1 / 2 : ℝ) :=
      (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦
        div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_log_div_sqrt_zero hlog_pos)
    refine (((tendsto_pow_atTop two_ne_zero).comp hinv).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Function.comp_apply]
    rw [approxErrorScale_def, ite_eq_left rfl, inv_div, div_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num [div_eq_mul_inv]
  · by_cases hq2 : q < 2
    · have h2inv : (1 / 2 : ℝ) < invExp q := by
        have h := invExp_strictAnti_of_pos (zero_lt_one.trans hq).ne' hq2
        rw [invExp_two] at h; exact h
      refine ((tendsto_rpow_atTop (by linarith : 0 < 2 * invExp q - 1)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [Function.comp_apply]
      rw [approxErrorScale_def, ite_eq_right hqt, ite_eq_left hq2,
        ← Real.rpow_natCast ((n : ℝ) ^ (-(1 - invExp q))) 2, ← Real.rpow_mul hn_pos.le,
        show (n : ℝ) * (n : ℝ) ^ (-(1 - invExp q) * ((2 : ℕ) : ℝ)) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - invExp q) * ((2 : ℕ) : ℝ)) by simp,
        ← Real.rpow_add hn_pos]
      congr 1; ring
    · by_cases hq2eq : q = 2
      · subst hq2eq
        have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
        have hnotlt : ¬((2 : ℝ≥0∞) < 2) := lt_irrefl _
        refine ((tendsto_pow_atTop two_ne_zero).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp only [Function.comp_apply]
        rw [approxErrorScale_def, ite_eq_right h2ne, ite_eq_right hnotlt, ite_eq_left rfl,
          mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
        have hmul_one : (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = 1 := by
          norm_num [Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
        rw [← mul_assoc, hmul_one, one_mul]
      · have hq2_gt : 2 < q := lt_of_le_of_ne (not_lt.mp hq2) (Ne.symm hq2eq)
        have hinv_lt : invExp q < 1 / 2 := by
          have h := invExp_strictAnti_of_pos (by norm_num) hq2_gt
          rw [invExp_two] at h; exact h
        refine ((tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * invExp q)).comp
          tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp only [Function.comp_apply]
        rw [approxErrorScale_def, ite_eq_right hqt, ite_eq_right hq2, ite_eq_right hq2eq,
          ← Real.rpow_natCast ((n : ℝ) ^ (-invExp q)) 2, ← Real.rpow_mul hn_pos.le,
          show (n : ℝ) * (n : ℝ) ^ (-invExp q * ((2 : ℕ) : ℝ)) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-invExp q * ((2 : ℕ) : ℝ)) by simp,
          ← Real.rpow_add hn_pos]
        congr 1; ring

/-- For $1 < q \le \infty$, there exists a positive sequence $a_n \to \infty$ such that
$a_n \delta_n \to 0$ and $a_n \delta_n \le 1$ for all $n$. -/
theorem exists_seq_tendsto_atTop_mul_approxErrorScale_tendsto_zero {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n ↦ a n * approxErrorScale q n) atTop (𝓝 0) ∧
      (∀ n, a n * approxErrorScale q n ≤ 1) := by
  let a : ℕ → ℝ := fun n ↦
    if approxErrorScale q n ≤ 0 then (n : ℝ) + 1
    else min (approxErrorScale q n ^ (-(1 / 2 : ℝ))) (approxErrorScale q n)⁻¹
  have hev1 : ∀ᶠ n in atTop, 0 < approxErrorScale q n :=
    (eventually_ge_atTop 2).mono fun n hn ↦ approxErrorScale_pos hn
  have hev2 : ∀ᶠ n in atTop, approxErrorScale q n ≤ 1 :=
    (tendsto_approxErrorScale_zero hq).eventually (Iic_mem_nhds zero_lt_one)
  have hmin_eq : ∀ {n : ℕ}, 0 < approxErrorScale q n → approxErrorScale q n ≤ 1 →
      approxErrorScale q n ^ (-(1 / 2 : ℝ)) ≤ (approxErrorScale q n)⁻¹ := fun {n} hn_pos hn_le ↦ by
    have h1 : approxErrorScale q n ^ (1 : ℝ) ≤ approxErrorScale q n ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hn_pos hn_le (by norm_num)
    rw [Real.rpow_one] at h1
    rw [Real.rpow_neg hn_pos.le]
    exact inv_anti₀ hn_pos h1
  refine ⟨a, fun n ↦ ?_, ?_, ?_, fun n ↦ ?_⟩
  · dsimp only [a]; split_ifs with hle
    · positivity
    · exact lt_min (Real.rpow_pos_of_pos (lt_of_not_ge hle) _) (inv_pos.mpr (lt_of_not_ge hle))
  · have hlim : Tendsto (fun n : ℕ ↦ approxErrorScale q n ^ (-(1 / 2 : ℝ))) atTop atTop := by
      have hinv : Tendsto (fun n : ℕ ↦ (approxErrorScale q n)⁻¹) atTop atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_approxErrorScale_zero hq) hev1)
      refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv).congr' ?_
      filter_upwards [hev1] with n hn
      dsimp only [Function.comp_apply]
      rw [Real.inv_rpow hn.le, ← Real.rpow_neg hn.le]
    refine hlim.congr' ?_
    filter_upwards [hev1, hev2] with n hn_pos hn_le
    dsimp only [a]
    rw [ite_eq_right (not_le.mpr hn_pos), min_eq_left (hmin_eq hn_pos hn_le)]
  · have hlim : Tendsto (fun n : ℕ ↦ approxErrorScale q n ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : ContinuousAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousAt
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        h0.tendsto.comp (tendsto_approxErrorScale_zero hq)
    refine hlim.congr' ?_
    filter_upwards [hev1, hev2] with n hn_pos hn_le
    dsimp only [a]
    rw [ite_eq_right (not_le.mpr hn_pos), min_eq_left (hmin_eq hn_pos hn_le),
      show approxErrorScale q n ^ (1 / 2 : ℝ) =
        approxErrorScale q n ^ (-(1 / 2 : ℝ)) * approxErrorScale q n ^ (1 : ℝ) by
        rw [← Real.rpow_add hn_pos]; norm_num,
      Real.rpow_one]
  · dsimp only [a]; split_ifs with hle
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle).trans zero_le_one
    · have hpos : 0 < approxErrorScale q n := lt_of_not_ge hle
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq
        (inv_mul_cancel₀ hpos.ne')

/-! ### 2. Deterministic Approximation and Variance Bounds -/

private lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three

private lemma log_add_one_le_kappa_top (j : ℕ) : Real.log ((j : ℝ) + 1) ≤ kappa ⊤ j := by
  rw [kappa_top_eq_harmonic, show ∑ k ∈ Finset.Icc 1 j, (k : ℝ)⁻¹ = (harmonic j : ℝ) by
    simp [harmonic_eq_sum_Icc]]
  simpa using log_add_one_le_harmonic j

private lemma sum_fin_add_one_eq_sum_Icc (n : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin n, f ((j : ℕ) + 1) = ∑ k ∈ Finset.Icc 1 n, f k :=
  Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ) + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩,
      Finset.mem_univ _, by dsimp; have := Finset.mem_Icc.mp hk; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_three_split {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f (k + 1) = (f 2 + f 3) + ∑ k ∈ Finset.Ico 3 (n + 1), f (k + 1) := by
  have h12 : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Ico 3 (n + 1))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h12, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring

private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  let s : ℝ := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (zero_lt_one.trans_le hx)
  let u : ℝ := Real.sqrt s
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
  have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hls : Real.log s = 2 * Real.log u := by
    rw [show s = u ^ 2 from (Real.sq_sqrt hs_pos.le).symm, Real.log_pow]; norm_num
  have hls_nn : 0 ≤ Real.log s := Real.log_nonneg (Real.one_le_sqrt.mpr hx)
  have hls_sq : (Real.log s) ^ 2 ≤ 4 * s := by
    have h1 : Real.log s ≤ 2 * u := by linarith
    calc (Real.log s) ^ 2 ≤ (2 * u) ^ 2 := by nlinarith
      _ = 4 * u ^ 2 := by ring
      _ = 4 * s := by rw [Real.sq_sqrt hs_pos.le]
  have hlx : Real.log x = 2 * Real.log s := by
    rw [show x = s ^ 2 from (Real.sq_sqrt (zero_le_one.trans hx)).symm, Real.log_pow]; norm_num
  calc (Real.log x) ^ 2 = 4 * (Real.log s) ^ 2 := by rw [hlx]; ring
    _ ≤ 16 * s := by linarith

private lemma integral_inv_log_sq_le {m : ℕ} (hm : 9 ≤ m) :
    ∫ x in (3 : ℝ)..m, (Real.log x)⁻¹ ^ 2 ≤ 20 * m / (Real.log m) ^ 2 := by
  have hm_ge9 : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlog3 : 1 < Real.log 3 := log_three_gt_one
  have hlog3_pos : 0 < Real.log 3 := zero_lt_one.trans hlog3
  have hlogm_pos : 0 < Real.log m :=
    lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) (by linarith))
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.log x)⁻¹ ^ 2) (Set.Icc 3 m) := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_log : Real.log x ≠ 0 :=
      (lt_of_lt_of_le hlog3_pos (Real.log_le_log (by norm_num) hx.1)).ne'
    exact (((Real.continuousAt_log hx_pos.ne').inv₀ hx_log).pow 2).continuousWithinAt
  have hint_full : IntervalIntegrable (fun x : ℝ ↦ (Real.log x)⁻¹ ^ 2) volume 3 m :=
    hcont.intervalIntegrable_of_Icc (by linarith)
  let s : ℝ := Real.sqrt m
  have hs_ge3 : 3 ≤ s := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hm_ge9
  have hs_pos : 0 < s := by linarith
  have hs_le_m : s ≤ m := Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩
  have hsplit : ∫ x in (3 : ℝ)..m, (Real.log x)⁻¹ ^ 2 =
      (∫ x in (3 : ℝ)..s, (Real.log x)⁻¹ ^ 2) + ∫ x in s..m, (Real.log x)⁻¹ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_m⟩))))
      (hint_full.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_m⟩)) Set.right_mem_uIcc))).symm
  have hint1 : ∫ x in (3 : ℝ)..s, (Real.log x)⁻¹ ^ 2 ≤ s := by
    have hi1 := hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_m⟩)))
    have hbound1 : ∀ x ∈ Set.Icc (3 : ℝ) s, (Real.log x)⁻¹ ^ 2 ≤ 1 := fun x hx ↦ by
      have h1 : 1 ≤ Real.log x := hlog3.le.trans (Real.log_le_log (by norm_num) hx.1)
      have hinv := inv_le_one_of_one_le₀ h1
      have hnn := inv_nonneg.mpr (zero_le_one.trans h1); nlinarith
    calc ∫ x in (3 : ℝ)..s, (Real.log x)⁻¹ ^ 2
        ≤ ∫ _ in (3 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs_ge3 hi1 intervalIntegrable_const hbound1
      _ = s - 3 := by simp [intervalIntegral.integral_const]
      _ ≤ s := by linarith
  have hs_bound : s ≤ 16 * m / (Real.log m) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogm_pos)]
    have h16 := mul_le_mul_of_nonneg_left (log_sq_le_sixteen_sqrt (by linarith : (1 : ℝ) ≤ m))
      hs_pos.le
    calc s * (Real.log m) ^ 2 ≤ s * (16 * s) := h16
      _ = 16 * (s * s) := by ring
      _ = 16 * m := by rw [Real.mul_self_sqrt hm_pos.le]
  have hlogs : Real.log s = (1 / 2 : ℝ) * Real.log m := by
    rw [show s = (m : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow m, Real.log_rpow hm_pos]
  have hlogs_pos : 0 < Real.log s := by rw [hlogs]; positivity
  have hint2 : ∫ x in s..m, (Real.log x)⁻¹ ^ 2 ≤ 4 * m / (Real.log m) ^ 2 := by
    have hi2 := hint_full.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hs_ge3, hs_le_m⟩)) Set.right_mem_uIcc)
    have hbound2 : ∀ x ∈ Set.Icc s m, (Real.log x)⁻¹ ^ 2 ≤ 4 / (Real.log m) ^ 2 := fun x hx ↦ by
      have hle : (Real.log x)⁻¹ ≤ 2 / Real.log m :=
        (inv_anti₀ hlogs_pos (Real.log_le_log hs_pos hx.1)).trans_eq
          (by rw [hlogs]; field_simp [hlogm_pos.ne'])
      have hnn := inv_nonneg.mpr (hlogs_pos.le.trans (Real.log_le_log hs_pos hx.1))
      calc (Real.log x)⁻¹ ^ 2 ≤ (2 / Real.log m) ^ 2 := by nlinarith
        _ = 4 / (Real.log m) ^ 2 := by ring
    calc ∫ x in s..m, (Real.log x)⁻¹ ^ 2
        ≤ ∫ _ in s..m, 4 / (Real.log m) ^ 2 :=
          intervalIntegral.integral_mono_on hs_le_m hi2 intervalIntegrable_const hbound2
      _ = ((m : ℝ) - s) * (4 / (Real.log m) ^ 2) := by
          simp [intervalIntegral.integral_const, mul_div_assoc']
      _ ≤ (m : ℝ) * (4 / (Real.log m) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * m / (Real.log m) ^ 2 := by ring
  calc ∫ x in (3 : ℝ)..m, (Real.log x)⁻¹ ^ 2
      = (∫ x in (3 : ℝ)..s, (Real.log x)⁻¹ ^ 2) + ∫ x in s..m, (Real.log x)⁻¹ ^ 2 := hsplit
    _ ≤ 16 * m / (Real.log m) ^ 2 + 4 * m / (Real.log m) ^ 2 :=
        add_le_add (hint1.trans hs_bound) hint2
    _ = 20 * m / (Real.log m) ^ 2 := by ring

private lemma sum_Icc_inv_log_sq_le {n : ℕ} (hn : 8 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (Real.log ((k : ℝ) + 1))⁻¹ ^ 2 ≤
      (16 * ((Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2) + 20) * (n + 1 : ℝ) /
        (Real.log ((n : ℝ) + 1)) ^ 2 := by
  have hm9 : 9 ≤ n + 1 := by omega
  have hlog3 : 0 < Real.log 3 := zero_lt_one.trans log_three_gt_one
  have hlogn1 : 0 < Real.log ((n : ℝ) + 1) :=
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 1)))
  have hsplit := sum_Icc_three_split (by omega : 3 ≤ n) (fun k ↦ (Real.log (k : ℝ))⁻¹ ^ 2)
  have hanti : AntitoneOn (fun x : ℝ ↦ (Real.log x)⁻¹ ^ 2) (Set.Icc ((3 : ℕ) : ℝ) (n + 1 : ℕ)) :=
    fun x hx y hy hxy ↦ by
      have hx3 : (3 : ℝ) ≤ x := by simpa using hx.1
      have hx_log : 0 < Real.log x := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hx3)
      have hinv := inv_anti₀ hx_log (Real.log_le_log (by linarith) hxy)
      have hy_nn := inv_nonneg.mpr (hx_log.le.trans (Real.log_le_log (by linarith) hxy))
      nlinarith
  have hsum_int : ∑ k ∈ Finset.Ico 3 (n + 1), (Real.log (((k + 1 : ℕ) : ℝ)))⁻¹ ^ 2 ≤
      ∫ x in (3 : ℝ)..(n + 1 : ℕ), (Real.log x)⁻¹ ^ 2 := by
    simpa only [Nat.cast_ofNat] using hanti.sum_le_integral_Ico (by omega : 3 ≤ n + 1)
  have hint := integral_inv_log_sq_le hm9
  have hlog_sq_le : (Real.log ((n : ℝ) + 1)) ^ 2 ≤ 16 * ((n : ℝ) + 1) := by
    have h1 := log_sq_le_sixteen_sqrt (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩; linarith
  have hc0_le : (Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2 ≤
      16 * ((Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2) * (n + 1 : ℝ) /
        (Real.log ((n : ℝ) + 1)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlogn1)]
    exact (mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)).trans_eq (by ring)
  push_cast at hsplit hint hsum_int
  calc ∑ k ∈ Finset.Icc 1 n, (Real.log ((k : ℝ) + 1))⁻¹ ^ 2
      = ((Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2) +
          ∑ k ∈ Finset.Ico 3 (n + 1), (Real.log ((k : ℝ) + 1))⁻¹ ^ 2 := hsplit
    _ ≤ 16 * ((Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2) * (n + 1 : ℝ) /
          (Real.log ((n : ℝ) + 1)) ^ 2 + 20 * (n + 1 : ℝ) / (Real.log ((n : ℝ) + 1)) ^ 2 :=
        add_le_add hc0_le (hsum_int.trans hint)
    _ = (16 * ((Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2) + 20) * (n + 1 : ℝ) /
          (Real.log ((n : ℝ) + 1)) ^ 2 := by ring

private lemma sum_Icc_inv_log_le {n : ℕ} (hn : 8 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (Real.log ((k : ℝ) + 1))⁻¹ ≤
      (Real.log 2)⁻¹ + (Real.log 3)⁻¹ + (n + 1 : ℝ) / Real.log ((n : ℝ) + 1) +
        20 * (n + 1 : ℝ) / (Real.log ((n : ℝ) + 1)) ^ 2 := by
  have hm9 : 9 ≤ n + 1 := by omega
  have hlog3 : 0 < Real.log 3 := zero_lt_one.trans log_three_gt_one
  have hsplit := sum_Icc_three_split (by omega : 3 ≤ n) (fun k ↦ (Real.log (k : ℝ))⁻¹)
  have hanti : AntitoneOn (fun x : ℝ ↦ (Real.log x)⁻¹) (Set.Icc ((3 : ℕ) : ℝ) (n + 1 : ℕ)) :=
    fun x hx y hy hxy ↦ by
      have hx3 : (3 : ℝ) ≤ x := by simpa using hx.1
      exact inv_anti₀ (lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hx3))
        (Real.log_le_log (by linarith) hxy)
  have hsum_int : ∑ k ∈ Finset.Ico 3 (n + 1), (Real.log (((k + 1 : ℕ) : ℝ)))⁻¹ ≤
      ∫ x in (3 : ℝ)..(n + 1 : ℕ), (Real.log x)⁻¹ := by
    simpa only [Nat.cast_ofNat] using hanti.sum_le_integral_Ico (by omega : 3 ≤ n + 1)
  have hge3 : (3 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
  have hcont1 : ContinuousOn (fun x : ℝ ↦ (Real.log x)⁻¹) (Set.Icc 3 (n + 1 : ℕ)) := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_log : Real.log x ≠ 0 :=
      (lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hx.1)).ne'
    exact ((Real.continuousAt_log hx_pos.ne').inv₀ hx_log).continuousWithinAt
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (Real.log x)⁻¹) volume 3 (n + 1 : ℕ) :=
    hcont1.intervalIntegrable_of_Icc hge3
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (Real.log x)⁻¹ ^ 2) volume 3 (n + 1 : ℕ) :=
    (hcont1.pow 2).intervalIntegrable_of_Icc hge3
  have hderiv : ∀ x ∈ Set.uIcc (3 : ℝ) (n + 1 : ℕ),
      HasDerivAt (fun t : ℝ ↦ t / Real.log t) ((Real.log x)⁻¹ - (Real.log x)⁻¹ ^ 2) x :=
    fun x hx ↦ by
      rw [Set.uIcc_of_le hge3] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hx_log : Real.log x ≠ 0 :=
        (lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hx.1)).ne'
      refine ((hasDerivAt_id x).div (hasDerivAt_log hx_pos.ne') hx_log).congr_deriv ?_
      simp only [id_eq, one_mul]; field_simp [hx_pos.ne', hx_log]
  have hftc : (∫ x in (3 : ℝ)..(n + 1 : ℕ), (Real.log x)⁻¹) -
        (∫ x in (3 : ℝ)..(n + 1 : ℕ), (Real.log x)⁻¹ ^ 2) =
      ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) - 3 / Real.log 3 := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hint_sq := integral_inv_log_sq_le hm9; have h3pos : 0 ≤ 3 / Real.log 3 := by positivity
  push_cast at hsplit hsum_int hftc hint_sq; linarith

private lemma exists_sum_rpow_neg_two_invExp_le {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ⊤) :
    ∃ C > 0, ∀ n : ℕ, 8 ≤ n →
      (n : ℝ) ^ (invExp q - 1) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-2 * invExp q) ≤
        C * approxErrorScale q n := by
  let p : ℝ := invExp q
  have hp_pos : 0 < p := invExp_pos (zero_lt_one.trans hq).ne' hqt
  have hp_lt : p < 1 := invExp_lt_one hq
  by_cases hq2 : q < 2
  · have h2p : 1 < 2 * p := by
      have h := invExp_strictAnti_of_pos (zero_lt_one.trans hq).ne' hq2
      rw [invExp_two] at h; dsimp only [p]; linarith
    obtain ⟨C, hC, hsum⟩ := exists_sum_rpow_Icc_le_of_lt_neg_one (by linarith : -2 * p < -1)
    refine ⟨C, hC, fun n hn ↦ (mul_le_mul_of_nonneg_left (hsum n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by
        rw [approxErrorScale_def, ite_eq_right hqt, ite_eq_left hq2, mul_comm C]
        congr 2; ring)⟩
  · by_cases hq2eq : q = 2
    · subst hq2eq; refine ⟨2, two_pos, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlogn : 1 ≤ Real.log n := log_three_gt_one.le.trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
      have hharm : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-1 : ℝ) ≤ Real.log n + 1 := by
        have heq : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-1 : ℝ) = ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun j _ ↦ Real.rpow_neg_one (j : ℝ)
        rw [heq]; linarith [(abs_le.mp (abs_harmonic_sub_log_le hn1)).2]
      have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hnotlt : ¬((2 : ℝ≥0∞) < 2) := lt_irrefl _
      rw [approxErrorScale_def, ite_eq_right h2ne, ite_eq_right hnotlt, ite_eq_left rfl, invExp_two,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, show (-2 : ℝ) * (1 / 2) = -1 by ring]
      exact (mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg hn_pos.le _)).trans
        ((mul_le_mul_of_nonneg_left (by linarith : Real.log n + 1 ≤ 2 * Real.log n)
          (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring))
    · have hq2_gt : 2 < q := lt_of_le_of_ne (not_lt.mp hq2) (Ne.symm hq2eq)
      have h2p : 2 * p < 1 := by
        have h := invExp_strictAnti_of_pos (by norm_num) hq2_gt
        rw [invExp_two] at h; dsimp only [p]; linarith
      let α : ℝ := -2 * p
      have hα : -1 < α := by dsimp only [α]; linarith
      have hα1 : 0 < α + 1 := by linarith
      let C : ℝ := (α + 1)⁻¹ + max 1 (α + 1)⁻¹
      refine ⟨C, by dsimp only [C]; positivity, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hbound := (abs_le.mp (abs_sum_rpow_sub_le hα hn1)).2
      rw [max_eq_left (by dsimp only [α]; linarith : α ≤ 0), Real.rpow_zero, mul_one] at hbound
      have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (α + 1) :=
        Real.one_le_rpow (by exact_mod_cast hn1) hα1.le
      have hsum_le : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-2 * p) ≤ C * (n : ℝ) ^ (1 - 2 * p) := by
        rw [show (1 - 2 * p : ℝ) = α + 1 by dsimp only [α]; ring]; dsimp only [C]
        calc ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ α
            ≤ (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) + max 1 (α + 1)⁻¹ := by linarith
          _ ≤ (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) + max 1 (α + 1)⁻¹ * (n : ℝ) ^ (α + 1) := by
              gcongr; exact le_mul_of_one_le_right (by positivity) hpow_ge1
          _ = ((α + 1)⁻¹ + max 1 (α + 1)⁻¹) * (n : ℝ) ^ (α + 1) := by ring
      rw [approxErrorScale_def, ite_eq_right hqt, ite_eq_right hq2, ite_eq_right hq2eq]
      exact (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_pos.le _)).trans_eq (by
        rw [← mul_assoc, mul_comm ((n : ℝ) ^ _), mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring)

private lemma rpow_neg_one_add_invExp_le_approxErrorScale {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ⊤)
    {n : ℕ} (hn : 8 ≤ n) : (n : ℝ) ^ (invExp q - 1) ≤ approxErrorScale q n := by
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hq2 : q < 2
  · rw [approxErrorScale_def, ite_eq_right hqt, ite_eq_left hq2]; exact le_of_eq (by congr 1; ring)
  · by_cases hq2eq : q = 2
    · subst hq2eq
      have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have hnotlt : ¬((2 : ℝ≥0∞) < 2) := lt_irrefl _
      rw [approxErrorScale_def, ite_eq_right h2ne, ite_eq_right hnotlt, ite_eq_left rfl, invExp_two,
        show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le _)
        (log_three_gt_one.le.trans (Real.log_le_log (by norm_num)
          (by exact_mod_cast (by omega : 3 ≤ n))))
    · have hinv_lt : invExp q < 1 / 2 := by
        have h := invExp_strictAnti_of_pos (by norm_num)
          (lt_of_le_of_ne (not_lt.mp hq2) (Ne.symm hq2eq))
        rw [invExp_two] at h; exact h
      rw [approxErrorScale_def, ite_eq_right hqt, ite_eq_right hq2, ite_eq_right hq2eq]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)

private lemma sum_filter_ge_eq_sum_Ico {α : Type*} [AddCommMonoid α] {n : ℕ} (i : Fin n)
    (f : ℕ → α) : (∑ j : Fin n with i ≤ j, f (j : ℕ)) = ∑ j ∈ Finset.Ico (i : ℕ) n, f j :=
  Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Ico_sub_eq {n i : ℕ} (hi : i ≤ n) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico i n, (F (j + 1) - F j) = F n - F i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private lemma abs_rpow_neg_sub_telescoping_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, |((j + 1 : ℕ) : ℝ) ^ (-p) -
      (1 - p)⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p))| ≤ (1 - p)⁻¹ := by
  let F : ℝ → ℝ := fun x ↦ (1 - p)⁻¹ * x ^ (1 - p)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hterm : ∀ j : ℕ, 1 ≤ j →
      |((j + 1 : ℕ) : ℝ) ^ (-p) - (F (j + 1) - F j)| ≤ (j : ℝ) ^ (-p) - ((j + 1 : ℕ) : ℝ) ^ (-p) :=
    fun j hj ↦ by
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      have hcont : ContinuousOn F (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := fun x hx ↦
        (continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (hj_pos.trans_le hx.1).ne'))).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1), HasDerivAt F (x ^ (-p)) x := fun x hx ↦ by
        have hx_pos : 0 < x := hj_pos.trans hx.1
        refine (((hasDerivAt_id x).rpow_const (p := 1 - p)
          (Or.inl hx_pos.ne')).const_mul (1 - p)⁻¹).congr_deriv ?_
        simp only [id_eq, show (1 - p) - 1 = -p by ring]; field_simp [h1p.ne']
      obtain ⟨c, hc, hslope⟩ :=
        exists_hasDerivAt_eq_slope F (fun x ↦ x ^ (-p)) (lt_add_one (j : ℝ)) hcont hderiv
      have hc_eq : F ((j : ℝ) + 1) - F j = c ^ (-p) := by rw [hslope]; ring
      have hc_low : ((j + 1 : ℕ) : ℝ) ^ (-p) ≤ c ^ (-p) := by
        push_cast; exact Real.rpow_le_rpow_of_nonpos (hj_pos.trans hc.1) hc.2.le (by linarith)
      have hc_up : c ^ (-p) ≤ (j : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hj_pos hc.1.le (by linarith)
      rw [show ((j + 1 : ℕ) : ℝ) ^ (-p) - (F (j + 1) - F j) =
          ((j + 1 : ℕ) : ℝ) ^ (-p) - c ^ (-p) by push_cast at hc_eq ⊢; rw [hc_eq],
        abs_of_nonpos (sub_nonpos.mpr hc_low), neg_sub]; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [inv_nonneg.mpr h1p.le]
  · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
    have h0 : |(1 : ℝ) ^ (-p) - (1 - p)⁻¹ * ((1 : ℝ) ^ (1 - p) - (0 : ℝ) ^ (1 - p))| =
        (1 - p)⁻¹ - 1 := by
      rw [Real.zero_rpow h1p.ne', Real.one_rpow, Real.one_rpow, sub_zero, mul_one,
        abs_of_nonpos (sub_nonpos.mpr ((one_lt_inv₀ h1p).mpr (by linarith)).le), neg_sub]
    have hrest : ∑ j ∈ Finset.Ico 1 n, |((j + 1 : ℕ) : ℝ) ^ (-p) -
          (1 - p)⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p))| ≤
        (1 : ℝ) ^ (-p) - (n : ℝ) ^ (-p) := by
      calc ∑ j ∈ Finset.Ico 1 n, _
          ≤ ∑ j ∈ Finset.Ico 1 n, ((j : ℝ) ^ (-p) - ((j + 1 : ℕ) : ℝ) ^ (-p)) :=
            Finset.sum_le_sum fun j hj ↦ by
              simpa [F, mul_sub] using hterm j (Finset.mem_Ico.mp hj).1
        _ = (1 : ℝ) ^ (-p) - (n : ℝ) ^ (-p) := by
            simpa [sub_eq_add_neg, add_comm] using sum_Ico_sub_eq hn (fun k : ℕ ↦ -((k : ℝ) ^ (-p)))
    have hnonneg : 0 ≤ (n : ℝ) ^ (-p) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    norm_num at h0 hrest ⊢; linarith

private lemma exists_det_approx_bound_of_ne_top {q : ℝ≥0∞} (hq : 1 < q) (hqt : q ≠ ⊤) :
    ∃ C > 0, ∀ n : ℕ, 8 ≤ n → ∀ i : Fin n,
      |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, normScale q n / kappa q ((j : ℕ) + 1) -
        limitOrderCurve q ((i : ℝ) / n)| ≤ C * approxErrorScale q n := by
  let p : ℝ := invExp q
  have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
  have hp_pos : 0 < p := invExp_pos (zero_lt_one.trans hq).ne' hqt
  have hp_lt : p < 1 := invExp_lt_one hq
  have hp_inv : p⁻¹ = q.toReal := by rw [show p = q.toReal⁻¹ from invExp_eq_inv_toReal q, inv_inv]
  obtain ⟨c_kap, hc_kap, hkap_sub⟩ := exists_abs_kappa_sub_le hq hqt
  obtain ⟨c₁, _, hc₁_pos, _, hkap_pos⟩ := kappa_pos_bound hq.le hqt
  obtain ⟨C_Bsum, hC_Bsum, hBsum⟩ := exists_sum_rpow_neg_two_invExp_le hq hqt
  let C_B : ℝ := c_kap / (c₁ * q.toReal) * C_Bsum
  let C_C : ℝ := p / (1 - p)
  refine ⟨C_B + C_C, by dsimp only [C_B, C_C]; positivity, fun n hn i ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnp1 : (n : ℝ)⁻¹ * (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv, mul_comm]
  let M : ℝ := (n : ℝ)⁻¹ *
    ∑ j : Fin n with i ≤ j, (n : ℝ) ^ p / (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p)
  have hB : |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, normScale q n / kappa q ((j : ℕ) + 1) - M| ≤
      C_B * approxErrorScale q n := by
    rw [normScale_of_ne_top hqt]
    have hdiff : (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, (n : ℝ) ^ p / kappa q ((j : ℕ) + 1) - M =
        (n : ℝ) ^ (p - 1) * ∑ j : Fin n with i ≤ j,
          ((kappa q ((j : ℕ) + 1))⁻¹ - (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p)⁻¹) := by
      calc (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, (n : ℝ) ^ p / kappa q ((j : ℕ) + 1) - M
          = (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, ((n : ℝ) ^ p *
              ((kappa q ((j : ℕ) + 1))⁻¹ - (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p)⁻¹)) := by
            dsimp only [M]; rw [← mul_sub, ← Finset.sum_sub_distrib]
            exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
        _ = (n : ℝ) ^ (p - 1) * ∑ j : Fin n with i ≤ j, _ := by
            rw [← Finset.mul_sum, ← mul_assoc, hnp1]
    have hterm : ∀ j : Fin n,
        |(kappa q ((j : ℕ) + 1))⁻¹ - (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p)⁻¹| ≤
          (c_kap / (c₁ * q.toReal)) * ((j : ℕ) + 1 : ℝ) ^ (-2 * p) := fun j ↦ by
      have hj1 : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _
      have hj_pos : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) := by positivity
      have hk_pos : 0 < kappa q ((j : ℕ) + 1) := kappa_pos q hj1
      have hlow : c₁ * ((j : ℕ) + 1 : ℝ) ^ p ≤ kappa q ((j : ℕ) + 1) := by
        simpa using (hkap_pos ((j : ℕ) + 1) hj1).1
      have hnum : |q.toReal * ((j : ℕ) + 1 : ℝ) ^ p - kappa q ((j : ℕ) + 1)| ≤ c_kap := by
        rw [abs_sub_comm]; simpa using hkap_sub ((j : ℕ) + 1) hj1
      have hden_pos :
          0 < kappa q ((j : ℕ) + 1) * (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p) := by positivity
      rw [inv_sub_inv hk_pos.ne' (by positivity), abs_div, abs_of_pos hden_pos]
      calc |q.toReal * ((j : ℕ) + 1 : ℝ) ^ p - kappa q ((j : ℕ) + 1)| /
            (kappa q ((j : ℕ) + 1) * (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p))
          ≤ c_kap / (c₁ * ((j : ℕ) + 1 : ℝ) ^ p * (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p)) := by gcongr
        _ = (c_kap / (c₁ * q.toReal)) * (((j : ℕ) + 1 : ℝ) ^ p * ((j : ℕ) + 1 : ℝ) ^ p)⁻¹ := by
            field_simp [hc₁_pos.ne', (by linarith : q.toReal ≠ 0),
              (Real.rpow_pos_of_pos hj_pos p).ne']
        _ = (c_kap / (c₁ * q.toReal)) * ((j : ℕ) + 1 : ℝ) ^ (-2 * p) := by
            rw [← Real.rpow_add hj_pos, ← Real.rpow_neg hj_pos.le]; congr 2; ring
    have hsum_abs : |∑ j : Fin n with i ≤ j,
          ((kappa q ((j : ℕ) + 1))⁻¹ - (q.toReal * ((j : ℕ) + 1 : ℝ) ^ p)⁻¹)| ≤
        (c_kap / (c₁ * q.toReal)) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-2 * p) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity).trans_eq (by
          rw [← Finset.mul_sum]; congr 1
          simpa using sum_fin_add_one_eq_sum_Icc n (fun k ↦ (k : ℝ) ^ (-2 * p)))))
    rw [hdiff, abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    calc (n : ℝ) ^ (p - 1) * |∑ j : Fin n with i ≤ j, _|
        ≤ (c_kap / (c₁ * q.toReal)) *
            ((n : ℝ) ^ (p - 1) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-2 * p)) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ ≤ (c_kap / (c₁ * q.toReal)) * (C_Bsum * approxErrorScale q n) :=
          mul_le_mul_of_nonneg_left (hBsum n hn) (by positivity)
      _ = C_B * approxErrorScale q n := by ring
  have hC : |M - limitOrderCurve q ((i : ℝ) / n)| ≤ C_C * approxErrorScale q n := by
    have hM_eq : M = (n : ℝ) ^ (p - 1) * p *
        ∑ j ∈ Finset.Ico (i : ℕ) n, ((j + 1 : ℕ) : ℝ) ^ (-p) := by
      dsimp only [M]; simp_rw [Nat.cast_add, Nat.cast_one]
      rw [sum_filter_ge_eq_sum_Ico i fun j ↦ (n : ℝ) ^ p / (q.toReal * ((j : ℝ) + 1) ^ p)]
      have hterm : ∀ j : ℕ, (n : ℝ) ^ p / (q.toReal * ((j : ℝ) + 1) ^ p) =
          ((n : ℝ) ^ p * p) * ((j : ℝ) + 1) ^ (-p) := fun j ↦ by
        rw [div_eq_mul_inv, mul_inv, hp_inv.symm, inv_inv,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, hnp1]
    have hG_eq : limitOrderCurve q ((i : ℝ) / n) = (n : ℝ) ^ (p - 1) * p *
        ∑ j ∈ Finset.Ico (i : ℕ) n,
          (1 - p)⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p)) := by
      rw [limitOrderCurve_of_ne_top hqt, ← Finset.mul_sum,
        sum_Ico_sub_eq i.isLt.le (fun k : ℕ ↦ (k : ℝ) ^ (1 - p)),
        Real.div_rpow (Nat.cast_nonneg (i : ℕ)) hn_pos.le (1 - p),
        show (n : ℝ) ^ (p - 1) = ((n : ℝ) ^ (1 - p))⁻¹ by
          rw [← Real.rpow_neg hn_pos.le]; congr 1; ring,
        show (q.toReal - 1)⁻¹ = p * (1 - p)⁻¹ by
          rw [← hp_inv]; field_simp [(by linarith : p ≠ 0), (by linarith : 1 - p ≠ 0)]]
      field_simp [(Real.rpow_pos_of_pos hn_pos (1 - p)).ne']
    rw [hM_eq, hG_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hp_pos.le), ← Finset.sum_sub_distrib]
    have hsum_le : |∑ j ∈ Finset.Ico (i : ℕ) n, (((j + 1 : ℕ) : ℝ) ^ (-p) -
          (1 - p)⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (1 - p) - (j : ℝ) ^ (1 - p)))| ≤ (1 - p)⁻¹ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ abs_nonneg _).trans
        (abs_rpow_neg_sub_telescoping_le hp_pos hp_lt n))
    calc (n : ℝ) ^ (p - 1) * p * |∑ j ∈ Finset.Ico (i : ℕ) n, _|
        ≤ C_C * (n : ℝ) ^ (p - 1) := (mul_le_mul_of_nonneg_left hsum_le
          (by positivity : 0 ≤ (n : ℝ) ^ (p - 1) * p)).trans_eq (by dsimp only [C_C]; ring)
      _ ≤ C_C * approxErrorScale q n := mul_le_mul_of_nonneg_left
          (rpow_neg_one_add_invExp_le_approxErrorScale hq hqt hn) (by dsimp only [C_C]; positivity)
  exact (abs_sub_le _ M _).trans (by linarith)

private lemma exists_det_approx_bound_top :
    ∃ C > 0, ∀ n : ℕ, 8 ≤ n → ∀ i : Fin n,
      |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, normScale ⊤ n / kappa ⊤ ((j : ℕ) + 1) -
        limitOrderCurve ⊤ ((i : ℝ) / n)| ≤ C * approxErrorScale ⊤ n := by
  let c₀ : ℝ := (Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2
  let c₁ : ℝ := (Real.log 2)⁻¹ + (Real.log 3)⁻¹
  let C_B : ℝ := 2 * (16 * c₀ + 20); let C_C : ℝ := 32 * c₁ + 41
  refine ⟨C_B + C_C, by dsimp only [C_B, C_C, c₀, c₁]; positivity, fun n hn i ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlogn : 1 ≤ Real.log n := log_three_gt_one.le.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
  have hlogn_pos : 0 < Real.log n := zero_lt_one.trans_le hlogn
  have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) :=
    hlogn_pos.trans_le (Real.log_le_log hn_pos (by linarith))
  have hinv_log : (Real.log ((n : ℝ) + 1))⁻¹ ≤ (Real.log n)⁻¹ :=
    inv_anti₀ hlogn_pos (Real.log_le_log hn_pos (by linarith))
  have hn1_div_n : ((n : ℝ) + 1) / n ≤ 2 := by
    rw [div_le_iff₀ hn_pos]; have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  let M : ℝ := (n : ℝ)⁻¹ *
    ∑ j : Fin n with i ≤ j, Real.log ((n : ℝ) + 1) / Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ)
  have hB : |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, normScale ⊤ n / kappa ⊤ ((j : ℕ) + 1) - M| ≤
      C_B * approxErrorScale ⊤ n := by
    rw [normScale_top]
    have hdiff : (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, Real.log (n + 1) / kappa ⊤ ((j : ℕ) + 1) - M =
        (Real.log ((n : ℝ) + 1) / n) * ∑ j : Fin n with i ≤ j,
          ((kappa ⊤ ((j : ℕ) + 1))⁻¹ - (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹) := by
      calc (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, Real.log (n + 1) / kappa ⊤ ((j : ℕ) + 1) - M
          = (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, (Real.log ((n : ℝ) + 1) *
              ((kappa ⊤ ((j : ℕ) + 1))⁻¹ - (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹)) := by
            dsimp only [M]; rw [← mul_sub, ← Finset.sum_sub_distrib]
            exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by push_cast; ring)
        _ = (Real.log ((n : ℝ) + 1) / n) * ∑ j : Fin n with i ≤ j, _ := by
            rw [← Finset.mul_sum, ← mul_assoc, div_eq_inv_mul]
    have hterm : ∀ j : Fin n,
        |(kappa ⊤ ((j : ℕ) + 1))⁻¹ - (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹| ≤
          (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹ ^ 2 := fun j ↦ by
      have hj1 : 1 ≤ (j : ℕ) + 1 := Nat.succ_pos _
      have hlog_pos : 0 < Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < (j : ℕ) + 1 + 1))
      have hk_ge : Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ≤ kappa ⊤ ((j : ℕ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using log_add_one_le_kappa_top ((j : ℕ) + 1)
      have hk_pos : 0 < kappa ⊤ ((j : ℕ) + 1) := hlog_pos.trans_le hk_ge
      have hsub : |Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) - kappa ⊤ ((j : ℕ) + 1)| ≤ 1 := by
        rw [abs_sub_comm]; simpa [Nat.cast_add, Nat.cast_one] using abs_kappa_top_sub_log_le hj1
      rw [inv_sub_inv hk_pos.ne' hlog_pos.ne', abs_div, abs_of_pos (mul_pos hk_pos hlog_pos)]
      calc |Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) - kappa ⊤ ((j : ℕ) + 1)| /
            (kappa ⊤ ((j : ℕ) + 1) * Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))
          ≤ 1 / (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) *
              Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ)) := by gcongr
        _ = (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹ ^ 2 := by ring
    have hsum_le : |∑ j : Fin n with i ≤ j,
          ((kappa ⊤ ((j : ℕ) + 1))⁻¹ - (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹)| ≤
        (16 * c₀ + 20) * (n + 1 : ℝ) / (Real.log ((n : ℝ) + 1)) ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity).trans_eq (by
          simpa only [Nat.cast_add, Nat.cast_one] using
            sum_fin_add_one_eq_sum_Icc n (fun k ↦ (Real.log ((k : ℝ) + 1))⁻¹ ^ 2)) |>.trans
          (sum_Icc_inv_log_sq_le hn)))
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity), approxErrorScale_def, ite_eq_left rfl]
    calc (Real.log ((n : ℝ) + 1) / n) * |∑ j : Fin n with i ≤ j, _|
        ≤ (Real.log ((n : ℝ) + 1) / n) *
            ((16 * c₀ + 20) * (n + 1 : ℝ) / (Real.log ((n : ℝ) + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (16 * c₀ + 20) * (((n : ℝ) + 1) / n) * (Real.log ((n : ℝ) + 1))⁻¹ := by
          field_simp [hn_pos.ne', hlogn1_pos.ne']
      _ ≤ (16 * c₀ + 20) * 2 * (Real.log n)⁻¹ := by gcongr
      _ = C_B * (Real.log n)⁻¹ := by dsimp only [C_B]; ring
  have hC : |M - limitOrderCurve ⊤ ((i : ℝ) / n)| ≤ C_C * approxErrorScale ⊤ n := by
    have hG_eq : limitOrderCurve ⊤ ((i : ℝ) / n) = (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, (1 : ℝ) := by
      rw [limitOrderCurve_top, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun j : Fin n ↦ i ≤ j).card = n - i.1 := by
        rw [show Finset.univ.filter (fun j : Fin n ↦ i ≤ j) =
            (Finset.Ico (i : ℕ) n).attach.image fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Finset.mem_Ico, Fin.le_def, Subtype.exists]
          exact ⟨fun h ↦ ⟨j.1, ⟨h, j.isLt⟩, Fin.ext rfl⟩,
            fun ⟨k, hk, hjk⟩ ↦ by subst hjk; exact hk.1⟩,
          Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext (congrArg Fin.val h),
          Finset.card_attach, Nat.card_Ico]
      rw [hcard, Nat.cast_sub i.isLt.le]; field_simp [hn_pos.ne']
    have hterm_nn : ∀ j : Fin n,
        0 ≤ Real.log ((n : ℝ) + 1) / Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) - 1 := fun j ↦ by
      have hlog_pos : 0 < Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < (j : ℕ) + 1 + 1))
      have hlog_le : Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : (j : ℕ) + 1 + 1 ≤ n + 1))
      exact sub_nonneg.mpr ((one_le_div hlog_pos).mpr hlog_le)
    have hdiff_nn : 0 ≤ M - limitOrderCurve ⊤ ((i : ℝ) / n) := by
      rw [hG_eq]; dsimp only [M]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
    have hdiff_le : M - limitOrderCurve ⊤ ((i : ℝ) / n) ≤
        (Real.log ((n : ℝ) + 1) / n) * ∑ k ∈ Finset.Icc 1 n, (Real.log ((k : ℝ) + 1))⁻¹ - 1 := by
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun j : Fin n ↦ i ≤ j) Finset.univ) fun j _ _ ↦ hterm_nn j
      calc M - limitOrderCurve ⊤ ((i : ℝ) / n)
          = (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
              (Real.log ((n : ℝ) + 1) / Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) - 1) := by
            rw [hG_eq]; dsimp only [M]; rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
              (Real.log ((n : ℝ) + 1) / Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hn_pos.le)
        _ = (Real.log ((n : ℝ) + 1) / n) *
              ∑ j : Fin n, (Real.log (((j : ℕ) + 1 : ℕ) + 1 : ℝ))⁻¹ - 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_pos.ne']
            simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; ring
        _ = (Real.log ((n : ℝ) + 1) / n) *
              ∑ k ∈ Finset.Icc 1 n, (Real.log ((k : ℝ) + 1))⁻¹ - 1 := by
            congr 2; simpa only [Nat.cast_add, Nat.cast_one] using
              sum_fin_add_one_eq_sum_Icc n (fun k ↦ (Real.log ((k : ℝ) + 1))⁻¹)
    have hlog_n1_div : Real.log ((n : ℝ) + 1) / n ≤ 32 * (Real.log n)⁻¹ := by
      have h1 := log_sq_le_sixteen_sqrt (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
      have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hlog_le : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn_pos (by linarith)
      have hprod : Real.log ((n : ℝ) + 1) * Real.log n ≤ 32 * n :=
        (mul_le_mul_of_nonneg_left hlog_le hlogn1_pos.le).trans (by rw [← sq]; linarith)
      rw [div_le_iff₀ hn_pos, show 32 * (Real.log n)⁻¹ * n = (32 * n) * (Real.log n)⁻¹ by ring,
        ← div_eq_mul_inv, le_div_iff₀ hlogn_pos]; exact hprod
    have hinv_n : (n : ℝ)⁻¹ ≤ (Real.log n)⁻¹ :=
      inv_anti₀ hlogn_pos ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
    have hsum_top := mul_le_mul_of_nonneg_left (sum_Icc_inv_log_le hn)
      (by positivity : 0 ≤ Real.log ((n : ℝ) + 1) / n)
    have hrhs_eq : (Real.log ((n : ℝ) + 1) / n) * (c₁ + (n + 1 : ℝ) / Real.log ((n : ℝ) + 1) +
          20 * (n + 1 : ℝ) / (Real.log ((n : ℝ) + 1)) ^ 2) - 1 =
        c₁ * (Real.log ((n : ℝ) + 1) / n) + (n : ℝ)⁻¹ +
          20 * (((n : ℝ) + 1) / n) * (Real.log ((n : ℝ) + 1))⁻¹ := by
      field_simp [hn_pos.ne', hlogn1_pos.ne']; ring
    rw [abs_of_nonneg hdiff_nn, approxErrorScale_def, ite_eq_left rfl]
    calc M - limitOrderCurve ⊤ ((i : ℝ) / n)
        ≤ c₁ * (Real.log ((n : ℝ) + 1) / n) + (n : ℝ)⁻¹ +
            20 * (((n : ℝ) + 1) / n) * (Real.log ((n : ℝ) + 1))⁻¹ := by
          rw [← hrhs_eq]; dsimp only [c₁]; linarith
      _ ≤ c₁ * (32 * (Real.log n)⁻¹) + (Real.log n)⁻¹ + 20 * 2 * (Real.log n)⁻¹ := by gcongr
      _ = C_C * (Real.log n)⁻¹ := by dsimp only [C_C]; ring
  exact (abs_sub_le _ M _).trans (by linarith)

private lemma exists_det_approx_bound {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C > 0, ∀ n : ℕ, 8 ≤ n → ∀ i : Fin n,
      |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, normScale q n / kappa q ((j : ℕ) + 1) -
        limitOrderCurve q ((i : ℝ) / n)| ≤ C * approxErrorScale q n := by
  by_cases hqt : q = ⊤
  · subst hqt; exact exists_det_approx_bound_top
  · exact exists_det_approx_bound_of_ne_top hq hqt

private lemma exists_var_sum_bound {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C > 0, ∀ n : ℕ, 8 ≤ n →
      (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 n, (normScale q n / kappa q j) ^ 2 ≤
        C * approxErrorScale q n ^ 2 := by
  by_cases hqt : q = ⊤
  · subst hqt
    let c₀ : ℝ := (Real.log 2)⁻¹ ^ 2 + (Real.log 3)⁻¹ ^ 2
    refine ⟨32 * (16 * c₀ + 20), by dsimp only [c₀]; positivity, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlogn : 1 ≤ Real.log n := log_three_gt_one.le.trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
    have hlogn_pos : 0 < Real.log n := zero_lt_one.trans_le hlogn
    have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) :=
      hlogn_pos.trans_le (Real.log_le_log hn_pos (by linarith))
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        (normScale ⊤ n / kappa ⊤ j) ^ 2 ≤
          Real.log ((n : ℝ) + 1) ^ 2 * (Real.log ((j : ℝ) + 1))⁻¹ ^ 2 := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hlogj : 0 < Real.log ((j : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
      have hk_ge := log_add_one_le_kappa_top j
      rw [normScale_top, div_pow, div_eq_mul_inv, inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hlogj) (by nlinarith))
        (sq_nonneg _)
    have hlogn_sq : Real.log n ^ 2 ≤ 16 * n := by
      have h1 := log_sq_le_sixteen_sqrt hn_ge1
      have hsqrt : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩; linarith
    have hinv_n : (n : ℝ)⁻¹ ≤ 16 * (Real.log n)⁻¹ ^ 2 := by
      rw [← one_div, inv_pow, ← div_eq_mul_inv,
        div_le_div_iff₀ hn_pos (sq_pos_of_pos hlogn_pos)]; linarith
    have hn1_div_n : ((n : ℝ) + 1) / n ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith
    rw [approxErrorScale_def, ite_eq_left rfl]
    calc (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 n, (normScale ⊤ n / kappa ⊤ j) ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 n,
            (Real.log ((n : ℝ) + 1) ^ 2 * (Real.log ((j : ℝ) + 1))⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (n : ℝ)⁻¹ ^ 2 * (Real.log ((n : ℝ) + 1) ^ 2 *
            ∑ j ∈ Finset.Icc 1 n, (Real.log ((j : ℝ) + 1))⁻¹ ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ (n : ℝ)⁻¹ ^ 2 * (Real.log ((n : ℝ) + 1) ^ 2 *
            ((16 * c₀ + 20) * (n + 1 : ℝ) / Real.log ((n : ℝ) + 1) ^ 2)) := by
          gcongr; exact sum_Icc_inv_log_sq_le hn
      _ = (16 * c₀ + 20) * (((n : ℝ) + 1) / n) * (n : ℝ)⁻¹ := by
          field_simp [hn_pos.ne', hlogn1_pos.ne']
      _ ≤ (16 * c₀ + 20) * 2 * (16 * (Real.log n)⁻¹ ^ 2) := by gcongr
      _ = 32 * (16 * c₀ + 20) * (Real.log n)⁻¹ ^ 2 := by ring
  · obtain ⟨c₁, _, hc₁_pos, _, hkap_pos⟩ := kappa_pos_bound hq.le hqt
    obtain ⟨C_sum, hC_sum, hsum⟩ := exists_sum_rpow_neg_two_invExp_le hq hqt
    refine ⟨c₁⁻¹ ^ 2 * C_sum, by positivity, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        (normScale q n / kappa q j) ^ 2 ≤
          c₁⁻¹ ^ 2 * (n : ℝ) ^ (2 * invExp q) * (j : ℝ) ^ (-2 * invExp q) := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
      have hk_low : c₁ * (j : ℝ) ^ invExp q ≤ kappa q j := (hkap_pos j hj1).1
      have hck_pos : 0 < c₁ * (j : ℝ) ^ invExp q := mul_pos hc₁_pos (Real.rpow_pos_of_pos hj_pos _)
      rw [normScale_of_ne_top hqt, div_pow, div_eq_mul_inv]
      calc ((n : ℝ) ^ invExp q) ^ 2 * (kappa q j ^ 2)⁻¹
          ≤ ((n : ℝ) ^ invExp q) ^ 2 * ((c₁ * (j : ℝ) ^ invExp q) ^ 2)⁻¹ := by gcongr
        _ = c₁⁻¹ ^ 2 * ((n : ℝ) ^ invExp q) ^ 2 * (((j : ℝ) ^ invExp q) ^ 2)⁻¹ := by
            rw [mul_pow, mul_inv, ← inv_pow, ← inv_pow]; ring
        _ = c₁⁻¹ ^ 2 * (n : ℝ) ^ (2 * invExp q) * (j : ℝ) ^ (-2 * invExp q) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ invExp q) 2, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_natCast ((j : ℝ) ^ invExp q) 2, ← Real.rpow_mul hj_pos.le,
              ← Real.rpow_neg hj_pos.le,
              show invExp q * ((2 : ℕ) : ℝ) = 2 * invExp q by push_cast; ring,
              show -(2 * invExp q) = -2 * invExp q by ring]
    have hpow_split : (n : ℝ)⁻¹ ^ 2 * (n : ℝ) ^ (2 * invExp q) =
        (n : ℝ) ^ (invExp q - 1) * (n : ℝ) ^ (invExp q - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast ((n : ℝ) ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    calc (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 n, (normScale q n / kappa q j) ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.Icc 1 n,
            (c₁⁻¹ ^ 2 * (n : ℝ) ^ (2 * invExp q) * (j : ℝ) ^ (-2 * invExp q)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = c₁⁻¹ ^ 2 * ((n : ℝ)⁻¹ ^ 2 * (n : ℝ) ^ (2 * invExp q)) *
            ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-2 * invExp q) := by
          rw [← Finset.mul_sum]; ring
      _ = c₁⁻¹ ^ 2 * (n : ℝ) ^ (invExp q - 1) *
            ((n : ℝ) ^ (invExp q - 1) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-2 * invExp q)) := by
          rw [hpow_split]; ring
      _ ≤ c₁⁻¹ ^ 2 * (n : ℝ) ^ (invExp q - 1) * (C_sum * approxErrorScale q n) :=
          mul_le_mul_of_nonneg_left (hsum n hn) (by positivity)
      _ ≤ c₁⁻¹ ^ 2 * approxErrorScale q n * (C_sum * approxErrorScale q n) := by
          have hnn : 0 ≤ C_sum * approxErrorScale q n :=
            mul_nonneg hC_sum.le (approxErrorScale_pos (by omega)).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_neg_one_add_invExp_le_approxErrorScale hq hqt hn) (by positivity)) hnn
      _ = c₁⁻¹ ^ 2 * C_sum * approxErrorScale q n ^ 2 := by ring

/-! ### 3. Kolmogorov Maximal Inequality and Denominator Concentration -/

private def toEuc1 : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 fun _ : Fin 1 ↦ x
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma iIndepFun_reversed_pi {n : ℕ} (c : Fin n → ℝ) :
    let P := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1
    let ξ : ℕ → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) := fun k E ↦
      if hk : k < n then toEuc1 (c ⟨n - 1 - k, by omega⟩ * (E ⟨n - 1 - k, by omega⟩ - 1)) else 0
    iIndepFun ξ P := by
  intro P ξ
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let coord : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun m x ↦
    if hm : (m : ℕ) < n then toEuc1 (c ⟨m, hm⟩ * (x - 1)) else 0
  have hcoord_meas : ∀ m : Fin (n + 1), Measurable (coord m) := fun m ↦ by
    dsimp only [coord]; split_ifs
    · exact toEuc1.continuous.measurable.comp (measurable_const.mul (measurable_id.sub_const 1))
    · exact measurable_const
  have hind_coord : iIndepFun (fun m (E : Fin (n + 1) → ℝ) ↦ coord m (E m)) P :=
    iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ expMeasure 1) fun m ↦ (hcoord_meas m).aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hzero : ∃ k ∈ S, n ≤ k ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∉ sets k
  · obtain ⟨k₀, hk₀S, hk₀ge, hk₀not⟩ := hzero
    have hpre_empty : ξ k₀ ⁻¹' sets k₀ = ∅ := by
      ext E; simp only [Set.mem_preimage, ξ, dite_eq_right (not_lt.mpr hk₀ge),
        Set.mem_empty_iff_false, iff_false]; exact hk₀not
    have hinter_empty : (⋂ k ∈ S, ξ k ⁻¹' sets k) = ∅ :=
      Set.iInter₂_eq_empty_iff.mpr fun E ↦ ⟨k₀, hk₀S, by simp [hpre_empty]⟩
    rw [hinter_empty, measure_empty, Finset.prod_eq_zero hk₀S (by rw [hpre_empty, measure_empty])]
  · push Not at hzero
    let S₁ : Finset ℕ := S.filter (· < n)
    have hinter_eq : (⋂ k ∈ S, ξ k ⁻¹' sets k) = ⋂ k ∈ S₁, ξ k ⁻¹' sets k := by
      ext E; simp only [Set.mem_iInter, Set.mem_preimage, S₁, Finset.mem_filter]
      refine ⟨fun h k hk ↦ h k hk.1, fun h k hk ↦ ?_⟩
      by_cases hlt : k < n
      · exact h k ⟨hk, hlt⟩
      · simp only [ξ, dite_eq_right hlt]; exact hzero k hk (not_lt.mp hlt)
    have hprod_eq : ∏ k ∈ S, P (ξ k ⁻¹' sets k) = ∏ k ∈ S₁, P (ξ k ⁻¹' sets k) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· < n)]
      have h1 : ∏ k ∈ S.filter (fun k ↦ ¬k < n), P (ξ k ⁻¹' sets k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          have hkS := (Finset.mem_filter.mp hk).1; have hnot := (Finset.mem_filter.mp hk).2
          have hpre : ξ k ⁻¹' sets k = Set.univ := by
            ext E; simp [ξ, dite_eq_right hnot, hzero k hkS (not_lt.mp hnot)]
          rw [hpre, measure_univ]
      rw [h1, mul_one]
    let e : ℕ → Fin (n + 1) := fun k ↦ if hk : k < n then ⟨n - 1 - k, by omega⟩ else Fin.last n
    have he_inj : Set.InjOn e ↑S₁ := fun a ha b hb hab ↦ by
      have ha_lt := (Finset.mem_filter.mp ha).2; have hb_lt := (Finset.mem_filter.mp hb).2
      simp only [e, dite_eq_left ha_lt, dite_eq_left hb_lt, Fin.ext_iff] at hab; omega
    let T : Finset (Fin (n + 1)) := S₁.image e
    let tsets : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun m ↦
      if hm : (m : ℕ) < n ∧ n - 1 - (m : ℕ) ∈ S₁ then sets (n - 1 - (m : ℕ)) else Set.univ
    have hsets_T : ∀ m ∈ T, MeasurableSet (tsets m) := fun m _ ↦ by
      dsimp only [tsets]; split_ifs with hcond
      · exact hsets _ (Finset.mem_filter.mp hcond.2).1
      · exact MeasurableSet.univ
    have hmatch : ∀ k ∈ S₁, ξ k ⁻¹' sets k =
        (fun E : Fin (n + 1) → ℝ ↦ coord (e k) (E (e k))) ⁻¹' tsets (e k) := fun k hk ↦ by
      have hk_lt : k < n := (Finset.mem_filter.mp hk).2
      have he_eq : e k = ⟨n - 1 - k, by omega⟩ := by dsimp only [e]; rw [dite_eq_left hk_lt]
      have he_val : (e k : ℕ) = n - 1 - k := congrArg Fin.val he_eq
      have hsub : n - 1 - (e k : ℕ) = k := by rw [he_val]; omega
      have hm_lt : (e k : ℕ) < n := by rw [he_val]; omega
      have ht : tsets (e k) = sets k := by
        dsimp only [tsets]; rw [dite_eq_left ⟨hm_lt, by rwa [hsub]⟩, hsub]
      rw [ht]; ext E; simp only [Set.mem_preimage]
      have hξ : ξ k E = toEuc1 (c ⟨n - 1 - k, by omega⟩ * (E ⟨n - 1 - k, by omega⟩ - 1)) := by
        dsimp only [ξ]; rw [dite_eq_left hk_lt]
      have hcd1 : (⟨(e k : ℕ), hm_lt⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ := Fin.ext he_val
      have hcd : coord (e k) (E (e k)) =
          toEuc1 (c ⟨n - 1 - k, by omega⟩ * (E ⟨n - 1 - k, by omega⟩ - 1)) := by
        dsimp only [coord]; rw [dite_eq_left hm_lt, hcd1, congrArg E he_eq]
      rw [hξ, hcd]
    have hbi : (⋂ k ∈ S₁, (fun E : Fin (n + 1) → ℝ ↦ coord (e k) (E (e k))) ⁻¹' tsets (e k)) =
        ⋂ m ∈ T, (fun E : Fin (n + 1) → ℝ ↦ coord m (E m)) ⁻¹' tsets m := by ext E; simp [T]
    have hpr := (Finset.prod_image (f := fun m ↦
        P ((fun E : Fin (n + 1) → ℝ ↦ coord m (E m)) ⁻¹' tsets m))
      (fun a ha b hb hab ↦ he_inj ha hb hab)).symm
    rw [hinter_eq, hprod_eq, Set.iInter_congr fun k ↦ Set.iInter_congr fun hk ↦ hmatch k hk,
      Finset.prod_congr rfl fun k hk ↦ congrArg P (hmatch k hk), hbi, hpr]
    exact hind_coord.measure_inter_preimage_eq_mul T hsets_T

private lemma tendsto_prob_unnorm_sup_abs_sub_limitOrderCurve {q : ℝ≥0∞} (hq : 1 < q)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).real
        {E | b n * approxErrorScale q n ≤
          ⨆ i : Fin n,
            |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
              (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc -
            limitOrderCurve q ((i : ℝ) / n)|})
      atTop (𝓝 0) := by
  obtain ⟨C_det, hC_det, hdet⟩ := exists_det_approx_bound hq
  obtain ⟨C_var, hC_var, hvar⟩ := exists_var_sum_bound hq
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 4 * C_var / b n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hb)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_rhs
  have hev_b : ∀ᶠ n in atTop, 2 * C_det ≤ b n ∧ 0 < b n :=
    (hb.eventually_ge_atTop (max (2 * C_det) 1)).mono fun n hn ↦
      ⟨(le_max_left _ _).trans hn, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)⟩
  filter_upwards [eventually_ge_atTop 8, hev_b] with n hn ⟨hb_det, hb_pos⟩
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega : 1 ≤ n)
  have hδ_pos : 0 < approxErrorScale q n := approxErrorScale_pos (by omega)
  let c : Fin n → ℝ := fun j ↦ (n : ℝ)⁻¹ * (normScale q n / kappa q ((j : ℕ) + 1))
  let ξ : ℕ → (Fin (n + 1) → ℝ) → ℝ := fun k E ↦
    if hk : k < n then c ⟨n - 1 - k, by omega⟩ * (E ⟨n - 1 - k, by omega⟩ - 1) else 0
  let X : ℕ → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) := fun k E ↦ toEuc1 (ξ k E)
  have hX_eq : X = fun k E ↦ if hk : k < n then
      toEuc1 (c ⟨n - 1 - k, by omega⟩ * (E ⟨n - 1 - k, by omega⟩ - 1)) else 0 := by
    ext k E i; dsimp only [X, ξ]; split_ifs <;> simp
  have hind : iIndepFun X P := hX_eq ▸ iIndepFun_reversed_pi c
  have hξ_Lp : ∀ k, MemLp (ξ k) 2 P := fun k ↦ by
    dsimp only [ξ]; split_ifs with hk
    · let m : Fin (n + 1) := ⟨n - 1 - k, by omega⟩
      exact (((TauCeti.Probability.memLp_id_expMeasure one_pos).sub (memLp_const 1)).const_mul
        _).comp_measurePreserving (measurePreserving_eval _ m)
    · exact MemLp.zero
  have hξ_mean : ∀ k, ∫ E, ξ k E ∂P = 0 := fun k ↦ by
    dsimp only [ξ]; split_ifs with hk
    · let m : Fin (n + 1) := ⟨n - 1 - k, by omega⟩
      have heval := measurePreserving_eval (fun _ : Fin (n + 1) ↦ expMeasure 1) m
      have hmap : Measure.map (Function.eval m) P = expMeasure 1 := heval.map_eq
      have hint_eval : ∫ E, (fun x : ℝ ↦ x - 1) (Function.eval m E) ∂P =
          ∫ x, (x - 1) ∂expMeasure 1 := by
        have h := integral_map (μ := P) (φ := Function.eval m) (f := fun x : ℝ ↦ x - 1)
          heval.measurable.aemeasurable (measurable_sub_const 1).aestronglyMeasurable
        rw [hmap] at h; exact h.symm
      have hsub1 : ∫ x : ℝ, (x - 1) ∂expMeasure 1 =
          (∫ x : ℝ, x ∂expMeasure 1) - ∫ _ : ℝ, (1 : ℝ) ∂expMeasure 1 :=
        integral_sub ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two)
          (integrable_const 1)
      rw [integral_const_mul, show (fun E : Fin (n + 1) → ℝ ↦ E m - 1) =
          fun E ↦ (fun x : ℝ ↦ x - 1) (Function.eval m E) from rfl, hint_eval, hsub1,
        TauCeti.Probability.integral_id_expMeasure one_pos, integral_const, probReal_univ]; norm_num
    · simp
  have hξ_sq : ∀ k < n, ∫ E, (ξ k E) ^ 2 ∂P = (c ⟨n - 1 - k, by omega⟩) ^ 2 := fun k hk ↦ by
    simp_rw [ξ, dite_eq_left hk]
    let m : Fin (n + 1) := ⟨n - 1 - k, by omega⟩
    have heval := measurePreserving_eval (fun _ : Fin (n + 1) ↦ expMeasure 1) m
    have hmap : Measure.map (Function.eval m) P = expMeasure 1 := heval.map_eq
    have hint_eval : ∫ E, (fun x : ℝ ↦ (x - 1) ^ 2) (Function.eval m E) ∂P =
        ∫ x, (x - 1) ^ 2 ∂expMeasure 1 := by
      have h := integral_map (μ := P) (φ := Function.eval m) (f := fun x : ℝ ↦ (x - 1) ^ 2)
        heval.measurable.aemeasurable ((measurable_sub_const 1).pow_const 2).aestronglyMeasurable
      rw [hmap] at h; exact h.symm
    have hlin : (fun E : Fin (n + 1) → ℝ ↦ (c ⟨n - 1 - k, by omega⟩ * (E m - 1)) ^ 2) =
        fun E ↦ (c ⟨n - 1 - k, by omega⟩) ^ 2 * ((fun x : ℝ ↦ (x - 1) ^ 2) (Function.eval m E)) :=
      funext fun E ↦ by simp only [Function.eval]; ring
    have hexp : (fun x : ℝ ↦ (x - 1) ^ 2) = fun x ↦ (x ^ 2 - 2 * x) + 1 := by ext x; ring
    have hint2 := TauCeti.Probability.integrable_pow_expMeasure one_pos 2
    have hint1 : Integrable (fun x : ℝ ↦ 2 * x) (expMeasure 1) :=
      (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).const_mul 2 |>.congr
        (ae_of_all _ fun x ↦ by simp)
    have h_sub : ∫ x : ℝ, (x ^ 2 - 2 * x) ∂expMeasure 1 =
        (∫ x : ℝ, x ^ 2 ∂expMeasure 1) - ∫ x : ℝ, 2 * x ∂expMeasure 1 := integral_sub hint2 hint1
    have h_add : ∫ x : ℝ, ((x ^ 2 - 2 * x) + 1) ∂expMeasure 1 =
        (∫ x : ℝ, (x ^ 2 - 2 * x) ∂expMeasure 1) + ∫ _ : ℝ, (1 : ℝ) ∂expMeasure 1 :=
      integral_add (hint2.sub hint1) (integrable_const 1)
    rw [hlin, integral_const_mul, hint_eval, hexp, h_add, h_sub,
      TauCeti.Probability.integral_sq_expMeasure one_pos, integral_const_mul,
      TauCeti.Probability.integral_id_expMeasure one_pos, integral_const, probReal_univ]; norm_num
  have hX_Lp : ∀ k, MemLp (X k) 2 P := fun k ↦ toEuc1.toContinuousLinearMap.comp_memLp' (hξ_Lp k)
  have hX_mean : ∀ k, ∫ E, X k E ∂P = 0 := fun k ↦ by
    change ∫ E, toEuc1.toContinuousLinearMap (ξ k E) ∂P = 0
    rw [toEuc1.toContinuousLinearMap.integral_comp_comm ((hξ_Lp k).integrable one_le_two),
      hξ_mean k, map_zero]
  have hrand_eq : ∀ E (i : Fin n),
      (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
          (normScale q n / kappa q ((j : ℕ) + 1)) * (E j.castSucc - 1) =
        ∑ k ∈ Finset.range (n - (i : ℕ)), ξ k E := fun E i ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (j : Fin n) _ ↦ n - 1 - (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (by
        have := Fin.le_def.mp (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
      (fun j₁ _ j₂ _ h ↦ by have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨n - 1 - k, by have := Finset.mem_range.mp hk; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by
          have := Finset.mem_range.mp hk; dsimp; omega)⟩,
        by have := Finset.mem_range.mp hk; dsimp; omega⟩)
      (fun j hj ↦ by
        have hij := Fin.le_def.mp (Finset.mem_filter.mp hj).2; have hjlt := j.isLt
        dsimp only [ξ]; rw [dite_eq_left (by omega : n - 1 - (j : ℕ) < n)]
        have hj_idx : (⟨n - 1 - (n - 1 - (j : ℕ)), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        have hcast : (⟨n - 1 - (n - 1 - (j : ℕ)), by omega⟩ : Fin (n + 1)) = j.castSucc :=
          Fin.ext (by dsimp; omega)
        rw [hj_idx, hcast]; dsimp only [c]; ring)
  let ε : ℝ := (b n / 2) * approxErrorScale q n
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hsub : {E : Fin (n + 1) → ℝ | b n * approxErrorScale q n ≤
        ⨆ i : Fin n, |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
            (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc -
          limitOrderCurve q ((i : ℝ) / n)|} ⊆
      {E | ∃ k ≤ n, ε ≤ ‖∑ r ∈ Finset.range k, X r E‖} := fun E hE ↦ by
    have hsup_le : ∀ i : Fin n, |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
            (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc -
          limitOrderCurve q ((i : ℝ) / n)| ≤
        |∑ k ∈ Finset.range (n - (i : ℕ)), ξ k E| + C_det * approxErrorScale q n := fun i ↦ by
      have hsplit : (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
            (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc -
          limitOrderCurve q ((i : ℝ) / n) = ∑ k ∈ Finset.range (n - (i : ℕ)), ξ k E +
          ((n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, normScale q n / kappa q ((j : ℕ) + 1) -
            limitOrderCurve q ((i : ℝ) / n)) := by
        rw [← hrand_eq E i]
        have hsub_sum : ∑ j : Fin n with i ≤ j,
              (normScale q n / kappa q ((j : ℕ) + 1)) * (E j.castSucc - 1) =
            (∑ j : Fin n with i ≤ j, (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc) -
            ∑ j : Fin n with i ≤ j, normScale q n / kappa q ((j : ℕ) + 1) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsub_sum]; ring
      rw [hsplit]; exact (abs_add_le _ _).trans (by gcongr; exact hdet n hn i)
    have hbdd : (⨆ i : Fin n, |(n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j,
          (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc -
        limitOrderCurve q ((i : ℝ) / n)|) ≤
        (⨆ i : Fin n, |∑ k ∈ Finset.range (n - (i : ℕ)), ξ k E|) +
          C_det * approxErrorScale q n :=
      ciSup_le fun i ↦ (hsup_le i).trans (add_le_add_left (le_ciSup
        (f := fun i : Fin n ↦ |∑ k ∈ Finset.range (n - (i : ℕ)), ξ k E|)
        (Set.Finite.bddAbove (Set.finite_range _)) i) _)
    have hsup_rand : ε ≤ ⨆ i : Fin n, |∑ k ∈ Finset.range (n - (i : ℕ)), ξ k E| := by
      dsimp only [ε]
      have h1 : C_det * approxErrorScale q n ≤ (b n / 2) * approxErrorScale q n :=
        mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      linarith [hE.out]
    rw [← Finset.sup'_univ_eq_ciSup] at hsup_rand
    obtain ⟨i₀, _, hi₀⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp hsup_rand
    refine ⟨n - (i₀ : ℕ), Nat.sub_le _ _, ?_⟩
    change ε ≤ ‖∑ r ∈ Finset.range (n - (i₀ : ℕ)), toEuc1 (ξ r E)‖
    rw [← map_sum toEuc1, toEuc1.norm_map, Real.norm_eq_abs]; exact hi₀
  have hkol := measureReal_exists_le_norm_sum_range_le hind hX_Lp hX_mean n hε_pos
  have hsum_X : ∑ k ∈ Finset.range n, ∫ E, ‖X k E‖ ^ 2 ∂P ≤ C_var * approxErrorScale q n ^ 2 := by
    have h1 : ∀ k ∈ Finset.range n, ∫ E, ‖X k E‖ ^ 2 ∂P = (c ⟨n - 1 - k, by omega⟩) ^ 2 :=
      fun k hk ↦ by
        simp_rw [X, toEuc1.norm_map, Real.norm_eq_abs, sq_abs]
        exact hξ_sq k (Finset.mem_range.mp hk)
    have h2 : ∑ k ∈ Finset.range n, (c ⟨n - 1 - k, by omega⟩) ^ 2 =
        ∑ j ∈ Finset.Icc 1 n, (n : ℝ)⁻¹ ^ 2 * (normScale q n / kappa q j) ^ 2 :=
      Finset.sum_bij (fun k _ ↦ n - k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, Nat.sub_le _ _⟩)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
        (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun k hk ↦ by
          have hklt := Finset.mem_range.mp hk
          dsimp only [c]; rw [mul_pow, show (n - 1 - k : ℕ) + 1 = n - k by omega])
    rw [Finset.sum_congr rfl h1, h2, ← Finset.mul_sum]; exact hvar n hn
  calc P.real {E | b n * approxErrorScale q n ≤ _}
      ≤ P.real {E | ∃ k ≤ n, ε ≤ ‖∑ r ∈ Finset.range k, X r E‖} := measureReal_mono hsub
    _ ≤ ε⁻¹ ^ 2 * ∑ k ∈ Finset.range n, ∫ E, ‖X k E‖ ^ 2 ∂P := hkol
    _ ≤ ε⁻¹ ^ 2 * (C_var * approxErrorScale q n ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_X (by positivity)
    _ = 4 * C_var / b n ^ 2 := by dsimp only [ε]; field_simp [hb_pos.ne', hδ_pos.ne']; ring

private lemma tendsto_prob_inv_sum_exp_sub_one {q : ℝ≥0∞} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).real
      {E | approxErrorScale q n / 2 ≤ |((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)⁻¹ - 1|})
      atTop (𝓝 0) := by
  let η : ℕ → ℝ := fun n ↦ min (1 / 2) (approxErrorScale q n / 4)
  have hη_pos : ∀ᶠ n in atTop, 0 < η n := (eventually_ge_atTop 2).mono fun n hn ↦
    lt_min (by norm_num) (by positivity [approxErrorScale_pos (q := q) hn])
  have hmul : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) * (η n / 4) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 4 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (approxErrorScale q n / 4) ^ 2) atTop atTop :=
      ((tendsto_natCast_mul_approxErrorScale_sq_atTop hq).atTop_mul_const
        (by norm_num : (0 : ℝ) < 1 / 16)).congr fun n ↦ by ring
    have hmin_lim : Tendsto (fun n : ℕ ↦ min ((n : ℝ) * (1 / 4 : ℝ))
        ((n : ℝ) * (approxErrorScale q n / 4) ^ 2)) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ ((h1.eventually_ge_atTop b).and (h2.eventually_ge_atTop b)).mono
        fun n ⟨ha, hb⟩ ↦ le_min ha hb
    have h16 : Tendsto (fun n : ℕ ↦ 16 * ((n + 1 : ℝ) * (η n / 4) ^ 2)) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ hmin_lim
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hδ_nn : 0 ≤ approxErrorScale q n := (approxErrorScale_pos (q := q) hn).le
      have hsq : min (1 / 4 : ℝ) ((approxErrorScale q n / 4) ^ 2) = η n ^ 2 := by
        dsimp only [η]; by_cases hle : approxErrorScale q n / 4 ≤ 1 / 2
        · rw [min_eq_right hle, min_eq_right (by nlinarith)]
        · rw [min_eq_left (lt_of_not_ge hle).le, min_eq_left (by nlinarith)]; norm_num
      rw [← mul_min_of_nonneg _ _ (Nat.cast_nonneg n), hsq]; linarith [sq_nonneg (η n)]
    exact (h16.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 16)).congr fun n ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_inv_atTop_zero.comp hmul)
  have hev_n_inv : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ ≤ η n / 2 := by
    have h_nδ : Tendsto (fun n : ℕ ↦ (n : ℝ) * approxErrorScale q n) atTop atTop := by
      have h1 := (tendsto_approxErrorScale_zero hq).eventually (Iic_mem_nhds zero_lt_one)
      refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_mul_approxErrorScale_sq_atTop hq)
      filter_upwards [eventually_ge_atTop 2, h1] with n hn hle
      have hδ_pos := approxErrorScale_pos (q := q) hn
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg n)
    have h_inv1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [eventually_ge_atTop 2, h_inv1, h_nδ.eventually_ge_atTop 8] with n hn h1 h2
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp only [Function.comp_apply] at h1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine le_min (by linarith) ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_assoc, inv_mul_le_iff₀ hn_pos]; linarith
  filter_upwards [eventually_ge_atTop 1, hη_pos, hev_n_inv] with n hn hη hinv_le
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin (n + 1))
    (TauCeti.Probability.memLp_id_expMeasure one_pos) (by linarith : 0 < η n / 4)
  simp only [id_eq, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcheb
  rw [TauCeti.Probability.variance_id_expMeasure one_pos,
    TauCeti.Probability.integral_id_expMeasure one_pos] at hcheb
  simp only [one_pow, inv_one, one_div] at hcheb
  have hsub : {E : Fin (n + 1) → ℝ | approxErrorScale q n / 2 ≤
        |((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)⁻¹ - 1|} ⊆
      {E : Fin (n + 1) → ℝ | η n / 4 ≤ |(∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1|} :=
    fun E hE ↦ by
      have hZ_ge : η n ≤ |(n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k - 1| := by
        by_contra hlt; push Not at hlt
        have hη_le_half : η n ≤ 1 / 2 := min_le_left _ _
        have hZ_pos : 1 / 2 < (n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k := by linarith [(abs_lt.mp hlt).1]
        have hZ_ne : (n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k ≠ 0 := by linarith
        have hinv_sub : ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)⁻¹ - 1 =
            (1 - (n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k) / ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k) := by
          rw [div_eq_mul_inv, sub_mul, one_mul, mul_inv_cancel₀ hZ_ne]
        have hinv_lt : |((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)⁻¹ - 1| < 2 * η n := by
          rw [hinv_sub, abs_div, abs_sub_comm 1,
            abs_of_pos (by linarith : 0 < (n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)]
          calc |(n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k - 1| / ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)
              < η n / ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k) := by gcongr
            _ < η n / (1 / 2) := div_lt_div_of_pos_left hη (by norm_num) hZ_pos
            _ = 2 * η n := by ring
        have h2η_le : 2 * η n ≤ approxErrorScale q n / 2 :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two |>.trans_eq (by ring)
        linarith [hE.out]
      have hZ_id : (n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k - 1 =
          ((n + 1 : ℝ) / n) * ((∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1) + (n : ℝ)⁻¹ := by
        field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      have hdiv_le : ((n : ℝ) + 1) / n ≤ 2 := by
        rw [div_le_iff₀ hn_pos]; have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have htri : η n ≤ 2 * |(∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1| + (n : ℝ)⁻¹ :=
        calc η n ≤ |(n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k - 1| := hZ_ge
          _ ≤ |((n + 1 : ℝ) / n) * ((∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1)| + |(n : ℝ)⁻¹| := by
              rw [hZ_id]; exact abs_add_le _ _
          _ = ((n + 1 : ℝ) / n) * |(∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1| + (n : ℝ)⁻¹ := by
              rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) hn_pos.le),
                abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          _ ≤ 2 * |(∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1| + (n : ℝ)⁻¹ := by gcongr
      change η n / 4 ≤ |(∑ k : Fin (n + 1), E k) / (n + 1 : ℝ) - 1|; linarith
  exact (measureReal_mono hsub).trans (by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal
      (inv_nonneg.mpr (mul_nonneg (by positivity) (sq_nonneg _))) hcheb)

/-! ### 4. Main Uniform Approximation Theorem and Corollaries -/

/-- **Uniform approximation of rearranged coordinates**: for $1 < q \le \infty$ and any
sequence $a_n \to \infty$, the probability under `normalizedLorentzUniformMeasure q 1 n` that
$\sup_{i < n} |(\widetilde{X}^{(n)})^*_i - G_q(i/n)| \ge a_n \delta_n$ tends to $0$ as
$n \to \infty$. -/
theorem tendsto_prob_sup_abs_rearr_sub_limitOrderCurve {q : ℝ≥0∞} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦ (normalizedLorentzUniformMeasure q 1 n).real
      {x | a n * approxErrorScale q n ≤
        ⨆ i : Fin n, |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)|})
      atTop (𝓝 0) := by
  let G₀ : ℝ := limitOrderCurve q 0
  have hG₀_nn : 0 ≤ G₀ := by
    dsimp only [G₀]; rw [limitOrderCurve_zero hq]; split_ifs with hqt
    · exact zero_le_one
    · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
      exact (inv_pos.mpr (sub_pos.mpr hq1)).le
  have h_b1 : Tendsto (fun n : ℕ ↦ (approxErrorScale q n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_approxErrorScale_zero hq)
      ((eventually_ge_atTop 2).mono fun n hn ↦ approxErrorScale_pos hn))
  have ha_half : Tendsto (fun n : ℕ ↦ a n / 2) atTop atTop :=
    tendsto_atTop.mpr fun C ↦ (ha.eventually_ge_atTop (2 * C)).mono fun n hn ↦ by linarith
  have hsum_lim := ((tendsto_prob_unnorm_sup_abs_sub_limitOrderCurve hq h_b1).add
    (tendsto_prob_inv_sum_exp_sub_one hq)).add
    (tendsto_prob_unnorm_sup_abs_sub_limitOrderCurve hq ha_half)
  rw [add_zero, add_zero] at hsum_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_lim
  have hev_a : ∀ᶠ n in atTop, 2 * (G₀ + 1) ≤ a n ∧ 0 < a n :=
    (ha.eventually_ge_atTop (max (2 * (G₀ + 1)) 1)).mono fun n hn ↦
      ⟨(le_max_left _ _).trans hn, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hn)⟩
  filter_upwards [eventually_ge_atTop 2, hev_a] with n hn ⟨ha_ge, ha_pos⟩
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hn1 : 1 ≤ n := by omega
  have _ : NeZero n := ⟨by omega⟩
  have hδ_pos : 0 < approxErrorScale q n := approxErrorScale_pos hn
  let μ := normalizedLorentzUniformMeasure q 1 n
  let P : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1
  let rearr : EuclideanSpace ℝ (Fin n) → Fin n → ℝ := fun x i ↦ nonIncreasingAbsRearr x i
  let Y : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun E i ↦
    (n : ℝ)⁻¹ * ∑ j : Fin n with i ≤ j, (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc
  let Z : (Fin (n + 1) → ℝ) → ℝ := fun E ↦ (n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k
  let ratio : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun E i ↦ Y E i / Z E
  have hlaw := hasLaw_nonIncreasingAbsRearr_normalizedLorentzBall q hn1
  have hrearr_meas : Measurable rearr :=
    measurable_pi_iff.mpr fun i ↦ (continuous_nonIncreasingAbsRearr i).measurable
  let S : Set (Fin n → ℝ) := {u | a n * approxErrorScale q n ≤
    ⨆ i : Fin n, |u i - limitOrderCurve q ((i : ℝ) / n)|}
  have hS_meas : MeasurableSet S := by
    have hsup_eq : S = ⋃ i : Fin n, {u : Fin n → ℝ |
        a n * approxErrorScale q n ≤ |u i - limitOrderCurve q ((i : ℝ) / n)|} := by
      ext u; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, ← Finset.sup'_univ_eq_ciSup,
        Finset.le_sup'_iff Finset.univ_nonempty]
      exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ _, hi⟩⟩
    rw [hsup_eq]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const
      ((continuous_abs.comp ((continuous_apply i).sub continuous_const)).measurable)
  have htrans : μ.real (rearr ⁻¹' S) = P.real (ratio ⁻¹' S) := by
    rw [Measure.real, Measure.real, ← Measure.map_apply hrearr_meas hS_meas, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS_meas]
  have hpos_ae : ∀ᵐ E ∂P, ∀ k : Fin (n + 1), 0 < E k := ae_all_iff.mpr fun k ↦
    (measurePreserving_eval (fun _ : Fin (n + 1) ↦ expMeasure 1) k).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  let Nnull : Set (Fin (n + 1) → ℝ) := {E | ¬∀ k : Fin (n + 1), 0 < E k}
  have hNnull : P.real Nnull = 0 := by rw [Measure.real, ae_iff.mp hpos_ae, ENNReal.toReal_zero]
  let B₁ : Set (Fin (n + 1) → ℝ) := {E | (approxErrorScale q n)⁻¹ * approxErrorScale q n ≤
    ⨆ i : Fin n, |Y E i - limitOrderCurve q ((i : ℝ) / n)|}
  let B₂ : Set (Fin (n + 1) → ℝ) := {E | approxErrorScale q n / 2 ≤ |(Z E)⁻¹ - 1|}
  let B₃ : Set (Fin (n + 1) → ℝ) := {E | (a n / 2) * approxErrorScale q n ≤
    ⨆ i : Fin n, |Y E i - limitOrderCurve q ((i : ℝ) / n)|}
  have hsub : ratio ⁻¹' S ⊆ B₁ ∪ B₂ ∪ B₃ ∪ Nnull := by
    intro E hE; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨hB1, hB2⟩, hB3⟩, hposE⟩ := hnot
    have hE_pos : ∀ k : Fin (n + 1), 0 < E k := by
      simpa only [Nnull, Set.mem_ofPred_eq, not_not] using hposE
    have hY0_lt : |Y E 0 - G₀| < 1 := by
      have h1 : |Y E 0 - G₀| ≤ ⨆ i : Fin n, |Y E i - limitOrderCurve q ((i : ℝ) / n)| := by
        rw [show |Y E 0 - G₀| = |Y E 0 - limitOrderCurve q (((0 : Fin n) : ℝ) / n)| by simp [G₀]]
        exact le_ciSup (f := fun i : Fin n ↦ |Y E i - limitOrderCurve q ((i : ℝ) / n)|)
          (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin n)
      have hB1' : (⨆ i : Fin n, |Y E i - limitOrderCurve q ((i : ℝ) / n)|) < 1 := by
        have hlt := lt_of_not_ge
          (show ¬((approxErrorScale q n)⁻¹ * approxErrorScale q n ≤ _) from hB1)
        rwa [inv_mul_cancel₀ hδ_pos.ne'] at hlt
      exact h1.trans_lt hB1'
    have hY0_le : Y E 0 ≤ G₀ + 1 := by linarith [(abs_lt.mp hY0_lt).2]
    have hZ_lt : |(Z E)⁻¹ - 1| ≤ approxErrorScale q n / 2 :=
      (lt_of_not_ge (show ¬(approxErrorScale q n / 2 ≤ |(Z E)⁻¹ - 1|) from hB2)).le
    have hB3_le : ∀ i : Fin n, |Y E i - limitOrderCurve q ((i : ℝ) / n)| ≤
        (a n / 2) * approxErrorScale q n := fun i ↦ by
      have hlt : (⨆ j : Fin n, |Y E j - limitOrderCurve q ((j : ℝ) / n)|) <
          (a n / 2) * approxErrorScale q n :=
        lt_of_not_ge (show ¬((a n / 2) * approxErrorScale q n ≤ _) from hB3)
      exact (le_ciSup (f := fun j : Fin n ↦ |Y E j - limitOrderCurve q ((j : ℝ) / n)|)
        (Set.Finite.bddAbove (Set.finite_range _)) i).trans hlt.le
    have hYi_nn : ∀ i : Fin n, 0 ≤ Y E i := fun i ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg (normScale_pos hn1).le
        (kappa_pos q (Nat.succ_pos _)).le) (hE_pos j.castSucc).le)
    have hYi_le : ∀ i : Fin n, Y E i ≤ Y E 0 := fun i ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.zero_le j⟩) fun j _ _ ↦ mul_nonneg (div_nonneg
        (normScale_pos hn1).le (kappa_pos q (Nat.succ_pos _)).le) (hE_pos j.castSucc).le)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hcoord_le : ∀ i : Fin n, |ratio E i - limitOrderCurve q ((i : ℝ) / n)| ≤
        (3 / 4 : ℝ) * (a n * approxErrorScale q n) := fun i ↦ by
      have h1 : |ratio E i - Y E i| = Y E i * |(Z E)⁻¹ - 1| := by
        dsimp only [ratio]
        rw [div_eq_mul_inv, show Y E i * (Z E)⁻¹ - Y E i = Y E i * ((Z E)⁻¹ - 1) by ring,
          abs_mul, abs_of_nonneg (hYi_nn i)]
      have h2 : Y E i * |(Z E)⁻¹ - 1| ≤ (G₀ + 1) * (approxErrorScale q n / 2) :=
        mul_le_mul ((hYi_le i).trans hY0_le) hZ_lt (abs_nonneg _) (by positivity)
      have h3 : (G₀ + 1) * (approxErrorScale q n / 2) ≤ (a n / 4) * approxErrorScale q n :=
        (show (G₀ + 1) * (approxErrorScale q n / 2) = ((G₀ + 1) / 2) * approxErrorScale q n by
          ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le)
      calc |ratio E i - limitOrderCurve q ((i : ℝ) / n)|
          ≤ |ratio E i - Y E i| + |Y E i - limitOrderCurve q ((i : ℝ) / n)| := abs_sub_le _ _ _
        _ ≤ (a n / 4) * approxErrorScale q n + (a n / 2) * approxErrorScale q n :=
            add_le_add (h1.symm ▸ (h2.trans h3)) (hB3_le i)
        _ = (3 / 4 : ℝ) * (a n * approxErrorScale q n) := by ring
    have hsup_lt : (⨆ i : Fin n, |ratio E i - limitOrderCurve q ((i : ℝ) / n)|) <
        a n * approxErrorScale q n := by
      have hle := ciSup_le hcoord_le; have hpos_prod : 0 < a n * approxErrorScale q n :=
        mul_pos ha_pos hδ_pos; linarith
    have hE_ge : a n * approxErrorScale q n ≤
        ⨆ i : Fin n, |ratio E i - limitOrderCurve q ((i : ℝ) / n)| := hE
    linarith
  have hmeas_le : P.real (ratio ⁻¹' S) ≤ P.real B₁ + P.real B₂ + P.real B₃ := by
    have h0 := measureReal_mono (μ := P) hsub
    have h1 := measureReal_union_le (μ := P) (B₁ ∪ B₂ ∪ B₃) Nnull
    have h2 := measureReal_union_le (μ := P) (B₁ ∪ B₂) B₃
    have h3' := measureReal_union_le (μ := P) B₁ B₂; linarith [hNnull]
  have hgoal : μ.real (rearr ⁻¹' S) ≤ P.real B₁ + P.real B₂ + P.real B₃ := htrans ▸ hmeas_le
  simpa only [S, Set.preimage_ofPred_eq, rearr, Y, Z, B₁, B₂, B₃] using hgoal

/-- `Measure` (`ℝ≥0∞`-valued) form of `tendsto_prob_sup_abs_rearr_sub_limitOrderCurve`. -/
theorem tendsto_measure_sup_abs_rearr_sub_limitOrderCurve {q : ℝ≥0∞} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (normalizedLorentzUniformMeasure q 1 n)
        {x | a n * approxErrorScale q n ≤
          ⨆ i : Fin n, |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)|})
      atTop (𝓝 0) := by
  have hofReal : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((normalizedLorentzUniformMeasure q 1 n).real
        {x | a n * approxErrorScale q n ≤
          ⨆ i : Fin n, |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)|}))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_prob_sup_abs_rearr_sub_limitOrderCurve hq ha)
  refine hofReal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- `Finset.sup'` form of `tendsto_prob_sup_abs_rearr_sub_limitOrderCurve` on `Fin (n + 1)`. -/
theorem tendsto_prob_sup_abs_rearr_sub_limitOrderCurve_of_finset_sup' {q : ℝ≥0∞} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (normalizedLorentzUniformMeasure q 1 (n + 1)).real
        {x | a (n + 1) * approxErrorScale q (n + 1) ≤
          Finset.univ.sup' Finset.univ_nonempty fun i : Fin (n + 1) ↦
            |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / (n + 1))|})
      atTop (𝓝 0) := by
  refine ((tendsto_prob_sup_abs_rearr_sub_limitOrderCurve hq ha).comp
    (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  simp_rw [Function.comp_apply, Finset.sup'_univ_eq_ciSup, Nat.cast_add, Nat.cast_one]

/-- Uniform-approximation bound specialized to the $\ell_\infty$ norm
$\|\widetilde{X}^{(n)}\|_\infty$ against $G_q(0)$ at scale $a_n \delta_n$. -/
theorem tendsto_prob_lInfNorm_sub_limitOrderCurve_zero {q : ℝ≥0∞} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (normalizedLorentzUniformMeasure q 1 n).real
        {x | a n * approxErrorScale q n ≤ |lInfNorm x - limitOrderCurve q 0|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_sup_abs_rearr_sub_limitOrderCurve hq ha)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 (m + 1)) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  refine measureReal_mono fun x hx ↦ ?_
  change a (m + 1) * approxErrorScale q (m + 1) ≤ ⨆ i : Fin (m + 1),
    |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / ((m + 1 : ℕ) : ℝ))|
  calc a (m + 1) * approxErrorScale q (m + 1)
      ≤ |lInfNorm x - limitOrderCurve q 0| := hx
    _ = |nonIncreasingAbsRearr x 0 -
          limitOrderCurve q (((0 : Fin (m + 1)) : ℝ) / ((m + 1 : ℕ) : ℝ))| := by
        simp [lInfNorm_eq_nonIncreasingAbsRearr_zero]
    _ ≤ ⨆ i : Fin (m + 1),
          |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / ((m + 1 : ℕ) : ℝ))| :=
        le_ciSup (f := fun i : Fin (m + 1) ↦
          |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / ((m + 1 : ℕ) : ℝ))|)
          (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin (m + 1))

/-- Weak law of large numbers for the $\ell_\infty$ norm under
`normalizedLorentzUniformMeasure q 1 n`: for every $\varepsilon > 0$,
$\mathbb{P}[|\|\widetilde{X}^{(n)}\|_\infty - G_q(0)| \ge \varepsilon] \to 0$. -/
theorem tendsto_prob_const_le_abs_lInfNorm_sub_limitOrderCurve_zero {q : ℝ≥0∞} (hq : 1 < q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (normalizedLorentzUniformMeasure q 1 n).real
        {x | ε ≤ |lInfNorm x - limitOrderCurve q 0|})
      atTop (𝓝 0) := by
  obtain ⟨a, _, ha_top, ha_zero, _⟩ := exists_seq_tendsto_atTop_mul_approxErrorScale_tendsto_zero hq
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_lInfNorm_sub_limitOrderCurve_zero hq ha_top)
  filter_upwards [eventually_ge_atTop 1, ha_zero.eventually (Iic_mem_nhds hε)] with n hn hle
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  exact measureReal_mono fun x hx ↦ hle.trans hx

end Papers.arxiv_2303_04728
