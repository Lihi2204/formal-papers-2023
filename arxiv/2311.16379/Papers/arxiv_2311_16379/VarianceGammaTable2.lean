module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16379.VarianceGammaDensity

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Variance-Gamma Table 2 `f(μ̂)` Bounds and VG Erratum (`L584–603`)

Rigorous interval bounds for `vgDensityAtMu table2VG` and `vgDensityAtMu table2VGStar`
(`Enhanced_FRFT.tex`, Section 4.1, lines 584–603):
1. `table2_vg_density_at_mu_lt`, `table2_vg_density_at_mu_gt`, `table2_vg_density_at_mu_ne_paper`:
   proves `0.8540 < vgDensityAtMu table2VG < 0.8545`, refuting the paper's `0.8552` by `> 0.0007`.
2. `table2_vgStar_density_at_mu_approx`: proves `|vgDensityAtMu table2VGStar - 2.5949| < 0.0005`.

## Main declarations

* `Papers.arxiv_2311_16379.table2_vg_density_at_mu_lt`,
  `Papers.arxiv_2311_16379.table2_vg_density_at_mu_gt`,
  `Papers.arxiv_2311_16379.table2_vg_density_at_mu_ne_paper`,
  `Papers.arxiv_2311_16379.table2_vgStar_density_at_mu_approx`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2311_16379

private def negBinomCoeff (a : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (a + i)) / (k.factorial : ℝ)

private lemma negBinomCoeff_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 ≤ negBinomCoeff a k :=
  div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)

private lemma negBinomCoeff_antitone {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (N m : ℕ) :
    negBinomCoeff a (N + m) ≤ negBinomCoeff a N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : negBinomCoeff a (N + m + 1) =
        negBinomCoeff a (N + m) * ((a + (N + m)) / (N + m + 1)) := by
      dsimp only [negBinomCoeff]
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
      have hfac : ((N + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden : ((N + m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hfac, hden]; push_cast; ring
    rw [← add_assoc, hs]
    exact (mul_le_of_le_one_right (negBinomCoeff_nonneg ha0 _)
      ((div_le_one (by positivity)).mpr (by linarith))).trans ih

private lemma rpow_neg_bounds_of_mem_Icc {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (N : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (∑ k ∈ Finset.range N, negBinomCoeff a k * t ^ k) ≤ (1 - t) ^ (-a) ∧
      (1 - t) ^ (-a) ≤ (∑ k ∈ Finset.range N, negBinomCoeff a k * t ^ k) +
        2 * negBinomCoeff a N * t ^ N := by
  have hs := Real.hasSum_negBinom ha0 ht0 (by linarith)
  have hcf : ∀ m : ℕ,
      negBinomCoeff a m = Real.Gamma (a + m) / (Real.Gamma a * (m.factorial : ℝ)) :=
    fun m ↦ by rw [negBinomCoeff, ← Real.Gamma_add_nat_div ha0 m, div_div]
  have hsum : (1 - t) ^ (-a) = ∑' m : ℕ, negBinomCoeff a m * t ^ m := by
    rw [← hs.tsum_eq]; exact tsum_congr fun m ↦ by rw [hcf m]
  have hsumm : Summable (fun m ↦ negBinomCoeff a m * t ^ m) :=
    hs.summable.congr fun m ↦ by rw [hcf m]
  have hsplit := hsumm.sum_add_tsum_nat_add N
  have hadd : (∑' i : ℕ, negBinomCoeff a (i + N) * t ^ (i + N)) =
      ∑' m : ℕ, negBinomCoeff a (N + m) * t ^ (N + m) :=
    tsum_congr fun m ↦ by rw [add_comm]
  rw [← hsum, hadd] at hsplit
  have hgeom : HasSum (fun m ↦ negBinomCoeff a N * t ^ N * t ^ m)
      (negBinomCoeff a N * t ^ N * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0 (by linarith)).mul_left _
  have htail_nn : 0 ≤ ∑' m : ℕ, negBinomCoeff a (N + m) * t ^ (N + m) :=
    tsum_nonneg fun m ↦ mul_nonneg (negBinomCoeff_nonneg ha0 _) (pow_nonneg ht0 _)
  have hle : ∑' m : ℕ, negBinomCoeff a (N + m) * t ^ (N + m) ≤
      negBinomCoeff a N * t ^ N * (1 - t)⁻¹ := by
    rw [← hgeom.tsum_eq]
    refine (hsumm.comp_injective (add_right_injective N)).tsum_le_tsum (fun m ↦ ?_) hgeom.summable
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (negBinomCoeff_antitone ha0 ha1 N m) (pow_nonneg ht0 _))
      (pow_nonneg ht0 _)
  have h1t_inv : (1 - t)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) zero_lt_two).mpr (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1t_inv
    (mul_nonneg (negBinomCoeff_nonneg ha0 N) (pow_nonneg ht0 N))
  exact ⟨by linarith, by linarith⟩

private def halfBetaSum (a q : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, negBinomCoeff a k * ((1 / 2 : ℝ) ^ k / (q + k))

private lemma integral_rpow_mul_pow {q : ℝ} (hq : 0 < q) (k : ℕ) :
    ∫ t in (0 : ℝ)..(1 / 2), t ^ (q - 1) * t ^ k =
      (1 / 2 : ℝ) ^ q * ((1 / 2 : ℝ) ^ k / (q + k)) := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ (q - 1) * t ^ k) (fun t : ℝ ↦ t ^ (q + k - 1))
      (Set.uIoo 0 (1 / 2)) := fun t ht ↦ by
    rw [uIoo_of_le (by norm_num)] at ht
    dsimp only; rw [← Real.rpow_natCast t k, ← Real.rpow_add ht.1]; congr 1; ring
  rw [intervalIntegral.integral_congr_uIoo hcongr,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < q + k - 1)),
    show q + (k : ℝ) - 1 + 1 = q + k by ring,
    Real.zero_rpow (by positivity), sub_zero, Real.rpow_add (by norm_num), Real.rpow_natCast]
  ring

private lemma integral_rpow_mul_one_sub_neg_bounds {a q : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hq : 0 < q) (N : ℕ) :
    (1 / 2 : ℝ) ^ q * halfBetaSum a q N ≤
        ∫ t in (0 : ℝ)..(1 / 2), t ^ (q - 1) * (1 - t) ^ (-a) ∧
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (q - 1) * (1 - t) ^ (-a) ≤
        (1 / 2 : ℝ) ^ q * (halfBetaSum a q N +
          2 * negBinomCoeff a N * ((1 / 2 : ℝ) ^ N / (q + N))) := by
  have hI : IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1) * (1 - t) ^ (-a)) volume 0 (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.uIcc 0 (1 / 2))).rpow_const
        fun t ht ↦ Or.inl (by rw [uIcc_of_le (by norm_num)] at ht; linarith [ht.2]))
  have hterm : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ negBinomCoeff a k * (t ^ (q - 1) * t ^ k))
      volume 0 (1 / 2) := fun k ↦
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      (continuous_pow k).continuousOn).const_mul _
  have hsum_int : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k ∈ Finset.range N, negBinomCoeff a k * (t ^ (q - 1) * t ^ k))
      volume 0 (1 / 2) := by
    have heq : (fun t : ℝ ↦ ∑ k ∈ Finset.range N, negBinomCoeff a k * (t ^ (q - 1) * t ^ k)) =
        ∑ k ∈ Finset.range N, fun t : ℝ ↦ negBinomCoeff a k * (t ^ (q - 1) * t ^ k) :=
      funext fun t ↦ (Finset.sum_apply t (Finset.range N)
        (fun k t ↦ negBinomCoeff a k * (t ^ (q - 1) * t ^ k))).symm
    rw [heq]; exact IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hterm k
  have hsum_eq : ∫ t in (0 : ℝ)..(1 / 2),
      ∑ k ∈ Finset.range N, negBinomCoeff a k * (t ^ (q - 1) * t ^ k) =
      (1 / 2 : ℝ) ^ q * halfBetaSum a q N := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hterm k, halfBetaSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow_mul_pow hq k]; ring
  have hlo : (1 / 2 : ℝ) ^ q * halfBetaSum a q N ≤
      ∫ t in (0 : ℝ)..(1 / 2), t ^ (q - 1) * (1 - t) ^ (-a) := by
    rw [← hsum_eq]
    refine intervalIntegral.integral_mono_on (by norm_num) hsum_int hI fun t ht ↦ ?_
    rw [show ∑ k ∈ Finset.range N, negBinomCoeff a k * (t ^ (q - 1) * t ^ k) =
      t ^ (q - 1) * ∑ k ∈ Finset.range N, negBinomCoeff a k * t ^ k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
    exact mul_le_mul_of_nonneg_left (rpow_neg_bounds_of_mem_Icc ha0 ha1 N ht.1 ht.2).1
      (Real.rpow_nonneg ht.1 _)
  have hhi : ∫ t in (0 : ℝ)..(1 / 2), t ^ (q - 1) * (1 - t) ^ (-a) ≤
      (1 / 2 : ℝ) ^ q * (halfBetaSum a q N +
        2 * negBinomCoeff a N * ((1 / 2 : ℝ) ^ N / (q + N))) := by
    have hrem : IntervalIntegrable
        (fun t : ℝ ↦ (2 * negBinomCoeff a N) * (t ^ (q - 1) * t ^ N)) volume 0 (1 / 2) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
        (continuous_pow N).continuousOn).const_mul _
    have heq : ∫ t in (0 : ℝ)..(1 / 2),
        ((∑ k ∈ Finset.range N, negBinomCoeff a k * (t ^ (q - 1) * t ^ k)) +
          (2 * negBinomCoeff a N) * (t ^ (q - 1) * t ^ N)) =
        (1 / 2 : ℝ) ^ q * (halfBetaSum a q N +
          2 * negBinomCoeff a N * ((1 / 2 : ℝ) ^ N / (q + N))) := by
      rw [intervalIntegral.integral_add hsum_int hrem, hsum_eq,
        intervalIntegral.integral_const_mul, integral_rpow_mul_pow hq N]; ring
    rw [← heq]
    refine intervalIntegral.integral_mono_on (by norm_num) hI (hsum_int.add hrem) fun t ht ↦ ?_
    refine (mul_le_mul_of_nonneg_left (rpow_neg_bounds_of_mem_Icc ha0 ha1 N ht.1 ht.2).2
      (Real.rpow_nonneg ht.1 _)).trans_eq ?_
    rw [mul_add, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · ring
  exact ⟨hlo, hhi⟩

private lemma betaIntegral_half_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    (1 / 2 : ℝ) ^ p * halfBetaSum (1 / 2) p N +
        (Real.sqrt 2 / 2) * halfBetaSum (1 - p) (1 / 2) N ≤
      Real.Gamma p * Real.sqrt Real.pi / Real.Gamma (p + 1 / 2) ∧
    Real.Gamma p * Real.sqrt Real.pi / Real.Gamma (p + 1 / 2) ≤
      (1 / 2 : ℝ) ^ p * (halfBetaSum (1 / 2) p N +
          2 * negBinomCoeff (1 / 2) N * ((1 / 2 : ℝ) ^ N / (p + N))) +
        (Real.sqrt 2 / 2) * (halfBetaSum (1 - p) (1 / 2) N +
          2 * negBinomCoeff (1 - p) N * ((1 / 2 : ℝ) ^ N / (1 / 2 + N))) := by
  have hb := Real.betaIntegral_eq_gamma_div hp0 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.Gamma_one_half_eq] at hb
  have hint01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (1 / 2 - 1 : ℝ))
      volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hp0 (by norm_num) ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hsplit : Real.Gamma p * Real.sqrt Real.pi / Real.Gamma (p + 1 / 2) =
      (∫ t in (0 : ℝ)..(1 / 2), t ^ (p - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) +
        (∫ u in (0 : ℝ)..(1 / 2), u ^ (1 / 2 - 1 : ℝ) * (1 - u) ^ (-(1 - p))) := by
    have hL : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right (by norm_num)
    have hR : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left (by norm_num)
    rw [← hb, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hint01.mono_set hL) (hint01.mono_set hR)]
    congr 1
    · exact intervalIntegral.integral_congr fun t _ ↦ by norm_num
    · have href := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (1 / 2 - 1 : ℝ)) 1 (a := (0 : ℝ)) (b := 1 / 2)
      rw [show (1 : ℝ) - 0 = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at href
      have hsub : ∫ u in (0 : ℝ)..(1 / 2), u ^ (1 / 2 - 1 : ℝ) * (1 - u) ^ (-(1 - p)) =
          ∫ u in (0 : ℝ)..(1 / 2), (1 - u) ^ (p - 1) * (1 - (1 - u)) ^ (1 / 2 - 1 : ℝ) :=
        intervalIntegral.integral_congr fun u _ ↦ by
          rw [sub_sub_cancel, show p - 1 = -(1 - p) by ring, mul_comm]
      rw [hsub, href]
  have hs2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; linarith
  have b1 := integral_rpow_mul_one_sub_neg_bounds (a := 1 / 2) (q := p)
    (by norm_num) (by norm_num) hp0 N
  have b2 := integral_rpow_mul_one_sub_neg_bounds (a := 1 - p) (q := 1 / 2)
    (sub_pos.mpr hp1) (by linarith) (by norm_num) N
  rw [hs2] at b2; rw [hsplit]
  exact ⟨add_le_add b1.1 b2.1, add_le_add b1.2 b2.2⟩

private lemma rpow_one_add_bounds {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + c) / (1 + (1 - r) * c) ≤ (1 + c) ^ r ∧ (1 + c) ^ r ≤ 1 + r * c := by
  have hle : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → (1 + c) ^ s ≤ 1 + s * c := fun {s} hs0 hs1 ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + t) ^ s)
      (fun t : ℝ ↦ s * (1 + t) ^ (s - 1)) hc_pos
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.1]))
      fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).comp t
        ((hasDerivAt_id' t).const_add 1)).congr_deriv (by ring)
    simp only [add_zero, Real.one_rpow, sub_zero] at hslope
    have hle1 : (1 + ξ) ^ (s - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hξ.1]) (by linarith)
    have hmul : ((1 + c) ^ s - 1) / c ≤ s := by
      rw [← hslope]; exact mul_le_of_le_one_right hs0 hle1
    linarith [(div_le_iff₀ hc_pos).mp hmul]
  refine ⟨?_, hle hr0 hr1⟩
  have hprod : (1 + c) ^ r * (1 + c) ^ (1 - r) = 1 + c := by
    rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
  rw [div_le_iff₀ (by positivity)]
  calc 1 + c = (1 + c) ^ r * (1 + c) ^ (1 - r) := hprod.symm
    _ ≤ (1 + c) ^ r * (1 + (1 - r) * c) :=
      mul_le_mul_of_nonneg_left (hle (sub_nonneg.mpr hr1) (by linarith))
        (Real.rpow_nonneg (by linarith) _)

private lemma half_rpow_bounds {p : ℝ} {n₁ d₁ n₂ d₂ : ℕ} {lo hi : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hhi : 0 ≤ hi)
    (hp₁ : (n₁ : ℝ) / d₁ ≤ p) (hp₂ : p ≤ (n₂ : ℝ) / d₂)
    (h1 : lo ^ d₂ * (2 : ℝ) ^ n₂ ≤ 1) (h2 : 1 ≤ hi ^ d₁ * (2 : ℝ) ^ n₁) :
    lo ≤ (1 / 2 : ℝ) ^ p ∧ (1 / 2 : ℝ) ^ p ≤ hi := by
  have hpow : ∀ n d : ℕ, d ≠ 0 → ((2 : ℝ) ^ ((n : ℝ) / d)) ^ d = (2 : ℝ) ^ n := fun n d hd ↦ by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul zero_le_two,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Real.rpow_natCast]
  have hlo' : lo ≤ (1 / 2 : ℝ) ^ ((n₂ : ℝ) / d₂) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← one_div, le_div_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ hd₂ (by positivity) ?_
    rw [mul_pow, hpow n₂ d₂ hd₂, one_pow]; exact h1
  have hhi' : (1 / 2 : ℝ) ^ ((n₁ : ℝ) / d₁) ≤ hi := by
    rw [one_div, Real.inv_rpow zero_le_two, ← one_div, div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ hd₁ (by positivity) ?_
    rw [one_pow, mul_pow, hpow n₁ d₁ hd₁]; exact h2
  exact ⟨hlo'.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp₂),
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp₁).trans hhi'⟩

private lemma sqrt2_bounds : (1.414213 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.414214 :=
  ⟨(Real.le_sqrt' (by norm_num)).mpr (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma table2_vg_bounds :
    0.8540 < vgDensityAtMu table2VG ∧ vgDensityAtMu table2VG < 0.8545 := by
  have hp_eq : table2VG.α - 1 / 2 = 38450029 / 100000000 := by norm_num [table2VG_def]
  have hp0 : (0 : ℝ) < 38450029 / 100000000 := by norm_num
  have hp1 : (38450029 / 100000000 : ℝ) < 1 := by norm_num
  have hb := betaIntegral_half_bounds hp0 hp1 10
  have h2p := half_rpow_bounds (p := 38450029 / 100000000) (n₁ := 88) (d₁ := 229)
    (n₂ := 5) (d₂ := 13) (lo := 0.76598) (hi := 0.76617)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs1 : (2.83843 : ℝ) ≤ halfBetaSum (1 / 2) (38450029 / 100000000) 10 ∧
      halfBetaSum (1 / 2) (38450029 / 100000000) 10 ≤ 2.83844 := by
    dsimp only [halfBetaSum, negBinomCoeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero]
    constructor <;> norm_num [Nat.factorial]
  have hr1 : 2 * negBinomCoeff (1 / 2) 10 *
      ((1 / 2 : ℝ) ^ 10 / (38450029 / 100000000 + 10)) ≤ 0.00004 := by
    dsimp only [negBinomCoeff]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [Nat.factorial]
  have hs2 : (2.27920 : ℝ) ≤ halfBetaSum (1 - 38450029 / 100000000) (1 / 2) 10 ∧
      halfBetaSum (1 - 38450029 / 100000000) (1 / 2) 10 ≤ 2.27921 := by
    dsimp only [halfBetaSum, negBinomCoeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero]
    constructor <;> norm_num [Nat.factorial]
  have hr2 : 2 * negBinomCoeff (1 - 38450029 / 100000000) 10 *
      ((1 / 2 : ℝ) ^ 10 / (1 / 2 + 10)) ≤ 0.00006 := by
    dsimp only [negBinomCoeff]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [Nat.factorial]
  set B := Real.Gamma (38450029 / 100000000) * Real.sqrt Real.pi /
    Real.Gamma (38450029 / 100000000 + 1 / 2)
  have hB_lo : (3.7858 : ℝ) ≤ B := by
    calc (3.7858 : ℝ) ≤ 0.76598 * 2.83843 + (1.414213 / 2) * 2.27920 := by norm_num
      _ ≤ _ := by
          have := h2p.1; have := hs1.1; have := hs2.1; have := sqrt2_bounds.1; gcongr
      _ ≤ B := hb.1
  have hB_hi : B ≤ 3.7865 := by
    have hr1' : 2 * negBinomCoeff (1 / 2) 10 *
        ((1 / 2 : ℝ) ^ 10 / (38450029 / 100000000 + (10 : ℕ))) ≤ 0.00004 := by simpa using hr1
    have hr2' : 2 * negBinomCoeff (1 - 38450029 / 100000000) 10 *
        ((1 / 2 : ℝ) ^ 10 / (1 / 2 + (10 : ℕ))) ≤ 0.00006 := by simpa using hr2
    have h1_nn : 0 ≤ halfBetaSum (1 / 2) (38450029 / 100000000) 10 +
        2 * negBinomCoeff (1 / 2) 10 *
          ((1 / 2 : ℝ) ^ 10 / (38450029 / 100000000 + (10 : ℕ))) := by
      have hs1_nn : 0 ≤ halfBetaSum (1 / 2) (38450029 / 100000000) 10 := by linarith [hs1.1]
      have ht1_nn : 0 ≤ 2 * negBinomCoeff (1 / 2) 10 *
          ((1 / 2 : ℝ) ^ 10 / (38450029 / 100000000 + (10 : ℕ))) :=
        mul_nonneg (mul_nonneg zero_le_two (negBinomCoeff_nonneg (by norm_num) _)) (by positivity)
      linarith
    have h2_nn : 0 ≤ halfBetaSum (1 - 38450029 / 100000000) (1 / 2) 10 +
        2 * negBinomCoeff (1 - 38450029 / 100000000) 10 *
          ((1 / 2 : ℝ) ^ 10 / (1 / 2 + (10 : ℕ))) := by
      have hs2_nn : 0 ≤ halfBetaSum (1 - 38450029 / 100000000) (1 / 2) 10 := by linarith [hs2.1]
      have ht2_nn : 0 ≤ 2 * negBinomCoeff (1 - 38450029 / 100000000) 10 *
          ((1 / 2 : ℝ) ^ 10 / (1 / 2 + (10 : ℕ))) :=
        mul_nonneg (mul_nonneg zero_le_two (negBinomCoeff_nonneg (by norm_num) _)) (by positivity)
      linarith
    calc B ≤ _ := hb.2
      _ ≤ 0.76617 * (2.83844 + 0.00004) + (1.414214 / 2) * (2.27921 + 0.00006) := by
          have := h2p.2; have := hs1.2; have := hs2.2
          have := sqrt2_bounds.2; gcongr
      _ ≤ 3.7865 := by norm_num
  have hval := (VGParams.isValid_iff table2VG).mp table2VG_isValid
  have hf_eq : vgDensityAtMu table2VG = B /
      (Real.sqrt 2 * Real.pi * Real.sqrt table2VG.θ * table2VG.σ *
        (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
          (38450029 / 100000000 : ℝ)) := by
    have hspi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    rw [vgDensityAtMu_def, hp_eq,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    dsimp only [B]
    rw [show (38450029 / 100000000 : ℝ) + 1 / 2 = table2VG.α by norm_num [table2VG_def]]
    have hGα : Real.Gamma table2VG.α ≠ 0 := (Real.Gamma_pos_of_pos hval.2.1).ne'
    have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsθ : Real.sqrt table2VG.θ ≠ 0 := (Real.sqrt_pos.mpr hval.2.2).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpow_ne : (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
        (38450029 / 100000000 : ℝ) ≠ 0 := by
      have := hval.1; have := hval.2.2
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc Real.Gamma (38450029 / 100000000) /
          (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt table2VG.θ * table2VG.σ *
            Real.Gamma table2VG.α *
            (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
              (38450029 / 100000000 : ℝ))
        = (Real.Gamma (38450029 / 100000000) * Real.sqrt Real.pi / Real.Gamma table2VG.α) /
            (Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt table2VG.θ *
              table2VG.σ *
              (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
                (38450029 / 100000000 : ℝ)) := by
          field_simp [hGα, hsπ, hsθ, hs2, hval.1.ne', hpow_ne]
      _ = (Real.Gamma (38450029 / 100000000) * Real.sqrt Real.pi / Real.Gamma table2VG.α) /
            (Real.sqrt 2 * Real.pi * Real.sqrt table2VG.θ * table2VG.σ *
              (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
                (38450029 / 100000000 : ℝ)) := by rw [hspi]
  have hθ_lo : (0.96839 : ℝ) ≤ Real.sqrt table2VG.θ :=
    (Real.le_sqrt' (by norm_num)).mpr (by norm_num [table2VG_def])
  have hθ_hi : Real.sqrt table2VG.θ ≤ 0.96840 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [table2VG_def]⟩
  have hpow := rpow_one_add_bounds (c := table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2))
    (r := 38450029 / 100000000) (by norm_num [table2VG_def]) hp0.le hp1.le
  have hpow_lo : (1.00056 : ℝ) ≤ (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
      (38450029 / 100000000 : ℝ) := le_trans (by norm_num [table2VG_def]) hpow.1
  have hpow_hi : (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
      (38450029 / 100000000 : ℝ) ≤ 1.00057 := hpow.2.trans (by norm_num [table2VG_def])
  have hσ_nn : 0 ≤ table2VG.σ := hval.1.le
  have hpow_nn : 0 ≤ (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
      (38450029 / 100000000 : ℝ) := by linarith
  have hden_lo : (4.4317 : ℝ) ≤ Real.sqrt 2 * Real.pi * Real.sqrt table2VG.θ * table2VG.σ *
      (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
        (38450029 / 100000000 : ℝ) := by
    calc (4.4317 : ℝ) ≤ 1.414213 * 3.141592 * 0.96839 * table2VG.σ * 1.00056 := by
          norm_num [table2VG_def]
      _ ≤ _ := mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul sqrt2_bounds.1 Real.pi_gt_d6.le (by positivity) (by positivity))
              hθ_lo (by positivity) (by positivity))
            le_rfl (by positivity) (by positivity))
          hpow_lo (by positivity) (by positivity)
  have hden_hi : Real.sqrt 2 * Real.pi * Real.sqrt table2VG.θ * table2VG.σ *
      (1 + table2VG.θ * table2VG.δ ^ 2 / (2 * table2VG.σ ^ 2)) ^
        (38450029 / 100000000 : ℝ) ≤ 4.4325 := by
    calc _ ≤ 1.414214 * 3.1416 * 0.96840 * table2VG.σ * 1.00057 := mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul sqrt2_bounds.2 Real.pi_lt_d4.le (by positivity) (by positivity))
              hθ_hi (by positivity) (by positivity))
            le_rfl hσ_nn (by positivity))
          hpow_hi hpow_nn (by positivity)
      _ ≤ 4.4325 := by norm_num [table2VG_def]
  rw [hf_eq]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

/-- **Table 2 `VG` upper bound**: `vgDensityAtMu table2VG < 0.8545`. -/
theorem table2_vg_density_at_mu_lt : vgDensityAtMu table2VG < 0.8545 := table2_vg_bounds.2

/-- **Table 2 `VG` lower bound**: `0.8540 < vgDensityAtMu table2VG`. -/
theorem table2_vg_density_at_mu_gt : 0.8540 < vgDensityAtMu table2VG := table2_vg_bounds.1

/-- **Table 2 `VG` erratum disproof (`Enhanced_FRFT.tex:602`)**: `0.8552` differs from
`vgDensityAtMu table2VG` by more than `0.0007`. -/
theorem table2_vg_density_at_mu_ne_paper : 0.0007 < |vgDensityAtMu table2VG - 0.8552| := by
  have hlt := table2_vg_density_at_mu_lt; rw [abs_of_neg (by linarith)]; linarith

/-- **Table 2 `VG*` verification (`Enhanced_FRFT.tex:602`)**:
`|vgDensityAtMu table2VGStar - 2.5949| < 0.0005`. -/
theorem table2_vgStar_density_at_mu_approx : |vgDensityAtMu table2VGStar - 2.5949| < 0.0005 := by
  have hp_eq : table2VGStar.α - 2 = 54736083 / 100000000 := by norm_num [table2VGStar_def]
  have hp0 : (0 : ℝ) < 54736083 / 100000000 := by norm_num
  have hp1 : (54736083 / 100000000 : ℝ) < 1 := by norm_num
  have hb := betaIntegral_half_bounds hp0 hp1 11
  have h2p := half_rpow_bounds (p := 54736083 / 100000000) (n₁ := 29) (d₁ := 53)
    (n₂ := 52) (d₂ := 95) (lo := 0.68426) (hi := 0.68440)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hs1 : (2.04236 : ℝ) ≤ halfBetaSum (1 / 2) (54736083 / 100000000) 11 ∧
      halfBetaSum (1 / 2) (54736083 / 100000000) 11 ≤ 2.042373 := by
    dsimp only [halfBetaSum, negBinomCoeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero]; constructor <;> norm_num [Nat.factorial]
  have hr1 : 2 * negBinomCoeff (1 / 2) 11 *
      ((1 / 2 : ℝ) ^ 11 / (54736083 / 100000000 + 11)) ≤ 0.000015 := by
    dsimp only [negBinomCoeff]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [Nat.factorial]
  have hs2 : (2.19849 : ℝ) ≤ halfBetaSum (1 - 54736083 / 100000000) (1 / 2) 11 ∧
      halfBetaSum (1 - 54736083 / 100000000) (1 / 2) 11 ≤ 2.198502 := by
    dsimp only [halfBetaSum, negBinomCoeff]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero]; constructor <;> norm_num [Nat.factorial]
  have hr2 : 2 * negBinomCoeff (1 - 54736083 / 100000000) 11 *
      ((1 / 2 : ℝ) ^ 11 / (1 / 2 + 11)) ≤ 0.000012 := by
    dsimp only [negBinomCoeff]; simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [Nat.factorial]
  set B := Real.Gamma (54736083 / 100000000) * Real.sqrt Real.pi /
    Real.Gamma (54736083 / 100000000 + 1 / 2)
  have hB_lo : (2.95205 : ℝ) ≤ B := by
    calc (2.95205 : ℝ) ≤ 0.68426 * 2.04236 + (1.414213 / 2) * 2.19849 := by norm_num
      _ ≤ _ := by
          have := h2p.1; have := hs1.1; have := hs2.1; have := sqrt2_bounds.1; gcongr
      _ ≤ B := hb.1
  have hB_hi : B ≤ 2.95240 := by
    have hr1' : 2 * negBinomCoeff (1 / 2) 11 *
        ((1 / 2 : ℝ) ^ 11 / (54736083 / 100000000 + (11 : ℕ))) ≤ 0.000015 := by simpa using hr1
    have hr2' : 2 * negBinomCoeff (1 - 54736083 / 100000000) 11 *
        ((1 / 2 : ℝ) ^ 11 / (1 / 2 + (11 : ℕ))) ≤ 0.000012 := by simpa using hr2
    have h1_nn : 0 ≤ halfBetaSum (1 / 2) (54736083 / 100000000) 11 +
        2 * negBinomCoeff (1 / 2) 11 *
          ((1 / 2 : ℝ) ^ 11 / (54736083 / 100000000 + (11 : ℕ))) := by
      have hs1_nn : 0 ≤ halfBetaSum (1 / 2) (54736083 / 100000000) 11 := by linarith [hs1.1]
      have ht1_nn : 0 ≤ 2 * negBinomCoeff (1 / 2) 11 *
          ((1 / 2 : ℝ) ^ 11 / (54736083 / 100000000 + (11 : ℕ))) :=
        mul_nonneg (mul_nonneg zero_le_two (negBinomCoeff_nonneg (by norm_num) _)) (by positivity)
      linarith
    have h2_nn : 0 ≤ halfBetaSum (1 - 54736083 / 100000000) (1 / 2) 11 +
        2 * negBinomCoeff (1 - 54736083 / 100000000) 11 *
          ((1 / 2 : ℝ) ^ 11 / (1 / 2 + (11 : ℕ))) := by
      have hs2_nn : 0 ≤ halfBetaSum (1 - 54736083 / 100000000) (1 / 2) 11 := by linarith [hs2.1]
      have ht2_nn : 0 ≤ 2 * negBinomCoeff (1 - 54736083 / 100000000) 11 *
          ((1 / 2 : ℝ) ^ 11 / (1 / 2 + (11 : ℕ))) :=
        mul_nonneg (mul_nonneg zero_le_two (negBinomCoeff_nonneg (by norm_num) _)) (by positivity)
      linarith
    calc B ≤ _ := hb.2
      _ ≤ 0.68440 * (2.042373 + 0.000015) + (1.414214 / 2) * (2.198502 + 0.000012) := by
          have := h2p.2; have := hs1.2; have := hs2.2
          have := sqrt2_bounds.2; gcongr
      _ ≤ 2.95240 := by norm_num
  have hG_num : Real.Gamma (table2VGStar.α - 1 / 2) =
      (table2VGStar.α - 3 / 2) * Real.Gamma (54736083 / 100000000 + 1 / 2) := by
    have h := Real.Gamma_add_one (by norm_num [table2VGStar_def] : table2VGStar.α - 3 / 2 ≠ 0)
    rw [show table2VGStar.α - 3 / 2 + 1 = table2VGStar.α - 1 / 2 by ring] at h
    rw [h, show table2VGStar.α - 3 / 2 = 54736083 / 100000000 + 1 / 2 by
      norm_num [table2VGStar_def]]
  have hG_den : Real.Gamma table2VGStar.α =
      (table2VGStar.α - 1) * (table2VGStar.α - 2) * Real.Gamma (54736083 / 100000000) := by
    have h1 := Real.Gamma_add_one (by norm_num [table2VGStar_def] : table2VGStar.α - 1 ≠ 0)
    have h2 := Real.Gamma_add_one (by norm_num [table2VGStar_def] : table2VGStar.α - 2 ≠ 0)
    rw [show table2VGStar.α - 1 + 1 = table2VGStar.α by ring] at h1
    rw [show table2VGStar.α - 2 + 1 = table2VGStar.α - 1 by ring] at h2
    rw [h1, h2, hp_eq]; ring
  set c : ℝ := table2VGStar.θ * table2VGStar.δ ^ 2 / (2 * table2VGStar.σ ^ 2)
  have hval := (VGParams.isValid_iff table2VGStar).mp table2VGStar_isValid
  have hf_eq : vgDensityAtMu table2VGStar = (table2VGStar.α - 3 / 2) /
      ((table2VGStar.α - 1) * (table2VGStar.α - 2) * Real.sqrt (2 * table2VGStar.θ) *
        table2VGStar.σ * (1 + c) ^ (table2VGStar.α - 1 / 2) * B) := by
    rw [vgDensityAtMu_def, hG_num, hG_den,
      show Real.sqrt (2 * Real.pi * table2VGStar.θ) =
        Real.sqrt Real.pi * Real.sqrt (2 * table2VGStar.θ) by
        rw [show 2 * Real.pi * table2VGStar.θ = Real.pi * (2 * table2VGStar.θ) by ring,
          Real.sqrt_mul Real.pi_pos.le]]
    dsimp only [B, c]
    field_simp [(Real.Gamma_pos_of_pos hp0).ne',
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 54736083 / 100000000 + 1 / 2)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr (by positivity [hval.2.2])).ne',
      (by norm_num [table2VGStar_def] : table2VGStar.α - 1 ≠ 0),
      (by norm_num [table2VGStar_def] : table2VGStar.α - 2 ≠ 0),
      hval.1.ne',
      (Real.rpow_pos_of_pos (by positivity [hval.2.2] :
        0 < 1 + table2VGStar.θ * table2VGStar.δ ^ 2 / (2 * table2VGStar.σ ^ 2)) _).ne']
  have hs2θ_lo : (1.40556 : ℝ) ≤ Real.sqrt (2 * table2VGStar.θ) :=
    (Real.le_sqrt' (by norm_num)).mpr (by norm_num [table2VGStar_def])
  have hs2θ_hi : Real.sqrt (2 * table2VGStar.θ) ≤ 1.40557 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [table2VGStar_def]⟩
  have hpow_split : (1 + c) ^ (table2VGStar.α - 1 / 2) =
      (1 + c) ^ 2 * (1 + c) ^ (table2VGStar.α - 5 / 2) := by
    rw [show table2VGStar.α - 1 / 2 = (2 : ℕ) + (table2VGStar.α - 5 / 2) by push_cast; ring,
      Real.rpow_add (by norm_num [c, table2VGStar_def]), Real.rpow_natCast]
  have hpow_r := rpow_one_add_bounds (c := c) (r := table2VGStar.α - 5 / 2)
    (by norm_num [c, table2VGStar_def]) (by norm_num [table2VGStar_def])
    (by norm_num [table2VGStar_def])
  have hpow_lo : (1.11551 : ℝ) ≤ (1 + c) ^ (table2VGStar.α - 1 / 2) := by
    rw [hpow_split]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow_r.1 (by positivity))
    norm_num [c, table2VGStar_def]
  have hpow_hi : (1 + c) ^ (table2VGStar.α - 1 / 2) ≤ 1.11567 := by
    rw [hpow_split]; refine (mul_le_mul_of_nonneg_left hpow_r.2 (by positivity)).trans ?_
    norm_num [c, table2VGStar_def]
  set den := (table2VGStar.α - 1) * (table2VGStar.α - 2) * Real.sqrt (2 * table2VGStar.θ) *
    table2VGStar.σ * (1 + c) ^ (table2VGStar.α - 1 / 2) * B
  have ha_nn : 0 ≤ (table2VGStar.α - 1) * (table2VGStar.α - 2) := by norm_num [table2VGStar_def]
  have hσ_nn : 0 ≤ table2VGStar.σ := hval.1.le
  have hpow_nn : 0 ≤ (1 + c) ^ (table2VGStar.α - 1 / 2) := by linarith
  have hden_lo : (0.40358 : ℝ) ≤ den := by
    calc (0.40358 : ℝ) ≤ (table2VGStar.α - 1) * (table2VGStar.α - 2) * 1.40556 *
          table2VGStar.σ * 1.11551 * 2.95205 := by norm_num [table2VGStar_def]
      _ ≤ den := by dsimp only [den]; gcongr
  have hden_hi : den ≤ 0.40369 := by
    calc den ≤ (table2VGStar.α - 1) * (table2VGStar.α - 2) * 1.40557 *
          table2VGStar.σ * 1.11567 * 2.95240 := by dsimp only [den]; gcongr
      _ ≤ 0.40369 := by norm_num [table2VGStar_def]
  have hnum : table2VGStar.α - 3 / 2 = 1.04736083 := by norm_num [table2VGStar_def]
  rw [hf_eq, abs_lt]
  exact ⟨by have : (2.59446 : ℝ) < (table2VGStar.α - 3 / 2) / den :=
      (lt_div_iff₀ (by linarith)).mpr (by nlinarith); linarith,
    by have : (table2VGStar.α - 3 / 2) / den < 2.59520 :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith); linarith⟩

end Papers.arxiv_2311_16379
