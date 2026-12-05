module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie De Koninck, William Verreault,
   "On the tower factorization of integers", arXiv:2308.09149, https://arxiv.org/abs/2308.09149v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09149.Basic
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Wintner's Mean-Value Theorem and Square-Free Natural Density `6 / π^2`

This module formalizes two foundational analytic ingredients from Sections 2–3 of De Koninck and
Verreault, *"On the tower factorization of integers"* (`arXiv:2308.09149`):

1. **Wintner's mean-value theorem** (`wintner_mean_value`,
   `wintner_mean_value_of_LSeries`): if $f = 1 \star g$ (equivalently,
   $\sum_{n \ge 1} f(n) n^{-s} = \zeta(s) \sum_{n \ge 1} g(n) n^{-s}$ for $s > 1$) and
   $\sum_{d \ge 1} |g(d)| / d < \infty$, then
   $\lim_{N \to \infty} N^{-1} \sum_{n \le N} f(n) = \sum_{d \ge 1} g(d) / d$.
2. **Density of square-free integers** (`hasNatDensity_squarefree`,
   `hasNatDensity_towerHeightSetLe_one`, `hasNatDensity_towerHeightSetEq_one`):
   $c_1 = d_1 = 6 / \pi^2$.
-/

@[expose] public section

open Filter Topology BigOperators
open scoped LSeries.notation

namespace Papers.arxiv_2308_09149

/-! ### Wintner's mean-value theorem -/

private theorem card_Icc_filter_dvd (d N : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = N / d := by
  have hcard : ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = (Finset.Icc 1 (N / d)).card := by
    refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) (by omega),
        Nat.div_le_div_right hm.1.2⟩
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_filter] at hm₁ hm₂
      rw [← Nat.div_mul_cancel hm₁.2, h, Nat.div_mul_cancel hm₂.2]
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨d * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hn.1,
        le_trans (Nat.mul_le_mul_left d hn.2) (Nat.mul_div_le N d)⟩, dvd_mul_right d n⟩,
        Nat.mul_div_cancel_left n (by omega)⟩
  rw [hcard, Nat.card_Icc]
  simp

private theorem sum_Icc_convolution_eq {f g : ℕ → ℝ}
    (hconv : ∀ n : ℕ, 1 ≤ n → f n = ∑ d ∈ n.divisors, g d) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n =
      ∑ d ∈ Finset.Icc 1 N, g d * ((N / d : ℕ) : ℝ) := by
  calc
    ∑ n ∈ Finset.Icc 1 N, f n
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d :=
        Finset.sum_congr rfl fun n hn ↦ hconv n (Finset.mem_Icc.mp hn).1
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ d ∣ n), g d := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        congr 1
        ext d
        rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hnN := (Finset.mem_Icc.mp hn).2
        refine ⟨fun ⟨hd, hne⟩ ↦ ⟨⟨Nat.pos_of_ne_zero (fun h0 ↦ hne (zero_dvd_iff.mp (h0 ▸ hd))),
          le_trans (Nat.le_of_dvd (by omega) hd) hnN⟩, hd⟩,
          fun ⟨⟨_, _⟩, hd⟩ ↦ ⟨hd, by omega⟩⟩
    _ = ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ ↦ p.2 ∣ p.1), g p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ∣ n), g d := by
        rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 N, g d * ((N / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_Icc_filter_dvd d N (Finset.mem_Icc.mp hd).1]

private theorem tendsto_nat_div_mul_inv {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦ ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 ((d : ℝ)⁻¹)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ ↦ (d : ℝ)⁻¹ - (d : ℝ) / (N : ℝ))
    (h := fun _ : ℕ ↦ (d : ℝ)⁻¹) ?_ tendsto_const_nhds ?_ ?_
  · have hzero : Tendsto (fun N : ℕ ↦ (d : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hzero
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt_nat : N < (N / d + 1) * d := by
      have := Nat.lt_div_mul_add hd (a := N)
      linarith
    have hlt : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      exact_mod_cast hlt_nat
    rw [sub_le_iff_le_add]
    have hmul : (1 : ℝ) ≤ (((N / d : ℕ) : ℝ) / (N : ℝ) + (d : ℝ) / (N : ℝ)) * (d : ℝ) := by
      have h1 : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + (d : ℝ)) * (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      calc (1 : ℝ) = (N : ℝ) / (N : ℝ) := (div_self hN_pos.ne').symm
        _ ≤ ((((N / d : ℕ) : ℝ) + (d : ℝ)) * (d : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right h1 hN_pos.le
        _ = (((N / d : ℕ) : ℝ) / (N : ℝ) + (d : ℝ) / (N : ℝ)) * (d : ℝ) := by ring
    exact (inv_le_iff_one_le_mul₀ hd_pos).mpr hmul
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hle : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N d
    rw [div_le_iff₀ hN_pos, inv_mul_eq_div]
    exact (le_div_iff₀ hd_pos).mpr hle

/-- **Wintner's mean-value theorem** (convolution form, cf. De Koninck–Luca Theorem 6.13):
if `f(n) = ∑_{d ∣ n} g(d)` for `n ≥ 1` and `∑_{d ≥ 1} ‖g(d)‖ / d` converges, then
`lim_{N → ∞} (1 / N) ∑_{1 ≤ n ≤ N} f(n) = ∑_{d ≥ 1} g(d) / d`. -/
theorem wintner_mean_value {f g : ℕ → ℝ}
    (hconv : ∀ n : ℕ, 1 ≤ n → f n = ∑ d ∈ n.divisors, g d)
    (hg_sum : Summable (fun d : ℕ ↦ ‖g d‖ / (d : ℝ))) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
      atTop (𝓝 (∑' d : ℕ, if d = 0 then 0 else g d / (d : ℝ))) := by
  let a : ℕ → ℕ → ℝ := fun N d ↦
    if d ∈ Finset.Icc 1 N then g d * (((N / d : ℕ) : ℝ) / (N : ℝ)) else 0
  let b : ℕ → ℝ := fun d ↦ if d = 0 then 0 else g d / (d : ℝ)
  have hlim : Tendsto (fun N : ℕ ↦ ∑' d : ℕ, a N d) atTop (𝓝 (∑' d : ℕ, b d)) := by
    refine tendsto_tsum_of_dominated_convergence hg_sum ?_ ?_
    · intro d
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [a, b]
      · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
        have hev : (fun N : ℕ ↦ a N d) =ᶠ[atTop]
            fun N : ℕ ↦ g d * (((N / d : ℕ) : ℝ) / (N : ℝ)) := by
          filter_upwards [eventually_ge_atTop d] with N hN
          have hmem : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hd1, hN⟩
          simp only [a, hmem, ↓reduceIte]
        refine Tendsto.congr' hev.symm ?_
        simp only [b, hd0, ↓reduceIte, div_eq_mul_inv]
        exact (tendsto_nat_div_mul_inv hd1).const_mul (g d)
    · filter_upwards [eventually_ge_atTop 1] with N hN d
      by_cases hmem : d ∈ Finset.Icc 1 N
      · simp only [a, hmem, ↓reduceIte, norm_mul, Real.norm_eq_abs]
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hmem).1
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
        have hratio_nonneg : 0 ≤ ((N / d : ℕ) : ℝ) / (N : ℝ) := by positivity
        have hratio_le : ((N / d : ℕ) : ℝ) / (N : ℝ) ≤ (d : ℝ)⁻¹ := by
          rw [div_le_iff₀ hN_pos, inv_mul_eq_div, le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self N d
        rw [abs_of_nonneg hratio_nonneg, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _)
      · simp only [a, hmem, ↓reduceIte, norm_zero]
        positivity
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [sum_Icc_convolution_eq hconv N, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [a, hd, ↓reduceIte, mul_div_assoc]
  · intro d hd
    simp only [a, hd, ↓reduceIte]

/-- **Wintner's mean-value theorem** (Dirichlet-series form, Section 3 of `arXiv:2308.09149`):
if `∑_{n ≥ 1} f(n) / n^s = ζ(s) ∑_{n ≥ 1} g(n) / n^s` for all real `s > 1`, both series have finite
abscissa of absolute convergence, and `∑_{d ≥ 1} ‖g(d)‖ / d` converges, then
`lim_{N → ∞} (1 / N) ∑_{1 ≤ n ≤ N} f(n) = ∑_{d ≥ 1} g(d) / d`. -/
theorem wintner_mean_value_of_LSeries {f g : ℕ → ℝ}
    (hf_abs : LSeries.abscissaOfAbsConv (fun n ↦ (f n : ℂ)) < ⊤)
    (hg_abs : LSeries.abscissaOfAbsConv (fun n ↦ (g n : ℂ)) < ⊤)
    (hL : ∀ s : ℝ, 1 < s →
      LSeries (fun n ↦ (f n : ℂ)) s = riemannZeta s * LSeries (fun n ↦ (g n : ℂ)) s)
    (hg_sum : Summable (fun d : ℕ ↦ ‖g d‖ / (d : ℝ))) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ))
      atTop (𝓝 (∑' d : ℕ, if d = 0 then 0 else g d / (d : ℝ))) := by
  have hconv : ∀ n : ℕ, 1 ≤ n → f n = ∑ d ∈ n.divisors, g d := by
    intro n hn
    have h1_abs : LSeries.abscissaOfAbsConv (fun _ : ℕ ↦ (1 : ℂ)) < ⊤ := by
      rw [LSeries.abscissaOfAbsConv]
      refine lt_of_le_of_lt (sInf_le ⟨2, ?_, rfl⟩) (EReal.coe_lt_top (2 : ℝ))
      change Summable (LSeries.term (fun _ : ℕ ↦ (1 : ℂ)) (2 : ℝ))
      rw [summable_norm_iff.symm]
      refine hasSum_zeta_two.summable.congr fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp [LSeries.term_of_ne_zero hm0, one_div]
    have hconv_abs : LSeries.abscissaOfAbsConv ((fun _ : ℕ ↦ (1 : ℂ)) ⍟ fun m ↦ (g m : ℂ)) < ⊤ :=
      lt_of_le_of_lt (LSeries.abscissaOfAbsConv_convolution_le _ _) (max_lt h1_abs hg_abs)
    obtain ⟨yg, hyg₁, hyg₂⟩ := exists_between hg_abs
    lift yg to ℝ using ⟨hyg₂.ne, ((OrderBot.bot_le _).trans_lt hyg₁).ne'⟩
    have hev : (fun s : ℝ ↦ LSeries (fun m ↦ (f m : ℂ)) s) =ᶠ[atTop]
        fun s : ℝ ↦ LSeries ((fun _ : ℕ ↦ (1 : ℂ)) ⍟ fun m ↦ (g m : ℂ)) s := by
      filter_upwards [eventually_gt_atTop (max (1 : ℝ) yg)] with s hs
      have hs1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hs
      have hs_yg : yg < s := lt_of_le_of_lt (le_max_right _ _) hs
      have hs_re : (1 : ℝ) < (s : ℂ).re := by simpa using hs1
      have h1s : LSeriesSummable (fun _ : ℕ ↦ (1 : ℂ)) s := by
        unfold LSeriesSummable
        rw [summable_norm_iff.symm]
        refine (Real.summable_one_div_nat_rpow.mpr hs1).congr fun m ↦ ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · simp [Real.zero_rpow (by linarith : s ≠ 0)]
        · simp [LSeries.term_of_ne_zero hm0]
      have hgs : LSeriesSummable (fun m ↦ (g m : ℂ)) s :=
        LSeriesSummable_of_abscissaOfAbsConv_lt_re
          (lt_trans hyg₁ (by simpa using EReal.coe_lt_coe_iff.mpr hs_yg))
      rw [hL s hs1, LSeries_convolution' h1s hgs]
      congr 1
      rw [zeta_eq_tsum_one_div_nat_cpow hs_re, LSeries]
      congr 1 with m
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs_re)]
      · simp [LSeries.term_of_ne_zero hm0]
    have heq := LSeries.eq_of_LSeries_eventually_eq hf_abs hconv_abs hev (by omega : n ≠ 0)
    rw [LSeries.convolution_def] at heq
    simp only [one_mul, Nat.sum_divisorsAntidiagonal' (fun _ d ↦ (g d : ℂ))] at heq
    exact Complex.ofReal_injective (by simpa using heq)
  exact wintner_mean_value hconv hg_sum

/-! ### Square-free density `6 / π^2` (Section 2) -/

/-- The Dirichlet inverse of `ζ` relative to `μ^2`: `g(k) = μ(√k)` if `k` is a square and `0`
otherwise, so that `μ^2 = 1 ⋆ g`. -/
def sqFreeInvCoeff : ArithmeticFunction ℝ where
  toFun k := if IsSquare k then (ArithmeticFunction.moebius (Nat.sqrt k) : ℝ) else 0
  map_zero' := by
    have hsq : IsSquare (0 : ℕ) := ⟨0, rfl⟩
    simp [hsq]

private theorem isSquare_left_of_mul_coprime {m n : ℕ} (hcop : m.Coprime n)
    (hsq : IsSquare (m * n)) : IsSquare m := by
  rcases hsq with ⟨k, hk⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, rfl⟩
  let a := Nat.gcd m k
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hm0)
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left m k
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right m k
  change m = a * u at hu
  change k = a * v at hv
  have huv : u.Coprime v := by
    have hcop_uv := Nat.coprime_div_gcd_div_gcd (m := m) (n := k) ha_pos
    change (m / a).Coprime (k / a) at hcop_uv
    rw [hu, hv, Nat.mul_div_cancel_left _ ha_pos, Nat.mul_div_cancel_left _ ha_pos] at hcop_uv
    exact hcop_uv
  have hun : u * n = a * (v * v) := by
    apply Nat.mul_left_cancel ha_pos
    calc a * (u * n) = (a * u) * n := by ring
      _ = m * n := by rw [← hu]
      _ = k * k := hk
      _ = (a * v) * (a * v) := by rw [hv]
      _ = a * (a * (v * v)) := by ring
  have hu_dvd_a : u ∣ a := (huv.pow_right 2).dvd_of_dvd_mul_right (by
    rw [sq]; exact ⟨n, hun.symm⟩)
  obtain ⟨w, hw⟩ := hu_dvd_a
  have hw_dvd_m : w ∣ m := ⟨u * u, by rw [hu, hw]; ring⟩
  have hw_dvd_n : w ∣ n := by
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [hu, mul_zero] at hm0
      exact (hm0 rfl).elim
    · refine ⟨v * v, ?_⟩
      apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hu0)
      calc u * n = a * (v * v) := hun
        _ = u * (w * (v * v)) := by rw [hw]; ring
  have hw1 : w = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hw_dvd_m hw_dvd_n)
  refine ⟨u, ?_⟩
  rw [hu, hw, hw1, mul_one]

private theorem isSquare_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n :=
  ⟨fun h ↦ ⟨isSquare_left_of_mul_coprime hcop h,
      isSquare_left_of_mul_coprime hcop.symm (mul_comm m n ▸ h)⟩,
   fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a * b, by rw [ha, hb]; ring⟩⟩

private theorem sqFreeInvCoeff_isMultiplicative : sqFreeInvCoeff.IsMultiplicative := by
  refine ⟨by simp [sqFreeInvCoeff], fun {m n} hcop ↦ ?_⟩
  simp only [sqFreeInvCoeff, ArithmeticFunction.coe_mk]
  by_cases hm : IsSquare m <;> by_cases hn : IsSquare n
  · have hmn : IsSquare (m * n) := (isSquare_mul_of_coprime hcop).mpr ⟨hm, hn⟩
    simp only [hm, hn, hmn, ↓reduceIte]
    rcases hm with ⟨a, rfl⟩
    rcases hn with ⟨b, rfl⟩
    have hsqrt_a : Nat.sqrt (a * a) = a := Nat.sqrt_eq a
    have hsqrt_b : Nat.sqrt (b * b) = b := Nat.sqrt_eq b
    have hsqrt_ab : Nat.sqrt (a * a * (b * b)) = a * b := by
      rw [show a * a * (b * b) = (a * b) * (a * b) by ring]
      exact Nat.sqrt_eq (a * b)
    have hcop_ab : a.Coprime b := hcop.of_dvd_left ⟨a, rfl⟩ |>.of_dvd_right ⟨b, rfl⟩
    rw [hsqrt_a, hsqrt_b, hsqrt_ab,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab, Int.cast_mul]
  · have hmn : ¬IsSquare (m * n) := fun h ↦ hn ((isSquare_mul_of_coprime hcop).mp h).2
    simp [hm, hn, hmn]
  · have hmn : ¬IsSquare (m * n) := fun h ↦ hm ((isSquare_mul_of_coprime hcop).mp h).1
    simp [hm, hn, hmn]
  · have hmn : ¬IsSquare (m * n) := fun h ↦ hm ((isSquare_mul_of_coprime hcop).mp h).1
    simp [hm, hn, hmn]

private theorem sqFreeInvCoeff_prime_pow {p k : ℕ} (hp : p.Prime) :
    sqFreeInvCoeff (p ^ k) =
      if k = 0 then 1 else if k = 2 then -1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [sqFreeInvCoeff]
  rcases eq_or_ne k 2 with rfl | hk2
  · have hsq : IsSquare (p ^ 2) := ⟨p, sq p⟩
    have hsqrt : Nat.sqrt (p ^ 2) = p := by rw [sq]; exact Nat.sqrt_eq p
    simp [sqFreeInvCoeff, hsq, hsqrt, ArithmeticFunction.moebius_apply_prime hp]
  · simp only [hk0, hk2, ↓reduceIte, sqFreeInvCoeff, ArithmeticFunction.coe_mk]
    split_ifs with hsq
    · rcases hsq with ⟨a, ha⟩
      have hdvd_a : a ∣ p ^ k := ⟨a, ha⟩
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd_a
      have hk_eq : k = 2 * j := by
        have hpow : p ^ k = p ^ (2 * j) := by
          calc p ^ k = p ^ j * p ^ j := ha
            _ = p ^ (j + j) := (pow_add p j j).symm
            _ = p ^ (2 * j) := by ring_nf
        exact Nat.pow_right_injective hp.two_le hpow
      have hj_ge2 : 2 ≤ j := by omega
      have hsqrt : Nat.sqrt ((p ^ j) ^ 2) = p ^ j := by rw [sq]; exact Nat.sqrt_eq (p ^ j)
      have ha2 : p ^ k = (p ^ j) ^ 2 := by rw [ha, sq]
      rw [ha2, hsqrt, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      have hj1 : j ≠ 1 := by omega
      simp [hj1]
    · rfl

private theorem zeta_mul_apply (g : ArithmeticFunction ℝ) (n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * g) n = ∑ d ∈ n.divisors, g d := by
  simp only [ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal' (fun d q ↦
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) d * g q)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hne := (Nat.mem_divisors.mp hd).2
  have hd0 := ne_zero_of_dvd_ne_zero hne hdvd
  have hnd0 : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) (Nat.pos_of_ne_zero hd0)).ne'
  simp [hnd0]

private theorem sum_divisors_sqFreeInvCoeff_eq_moebius_sq (n : ℕ) :
    ∑ d ∈ n.divisors, sqFreeInvCoeff d = ((ArithmeticFunction.moebius n : ℝ)) ^ 2 := by
  let lhs : ArithmeticFunction ℝ :=
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * sqFreeInvCoeff
  let rhs : ArithmeticFunction ℝ := {
    toFun := fun m ↦ ((ArithmeticFunction.moebius m : ℝ)) ^ 2
    map_zero' := by simp
  }
  have hzeta_mult : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ⟨by simp, fun _ ↦ by simp; split_ifs <;> simp_all⟩
  have hlhs_mult : lhs.IsMultiplicative := hzeta_mult.mul sqFreeInvCoeff_isMultiplicative
  have hrhs_mult : rhs.IsMultiplicative := by
    refine ⟨by simp [rhs], fun {a b} hcop ↦ ?_⟩
    simp only [rhs, ArithmeticFunction.coe_mk,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
    ring
  have hmain : ∀ m : ℕ, lhs m = rhs m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [lhs, rhs]
      rcases eq_or_ne m 1 with rfl | hm1
      · exact hlhs_mult.1.trans hrhs_mult.1.symm
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let k := m.factorization p
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization m ▸ Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, hm0⟩))
      let r := m / p ^ k
      have hm_eq : m = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
      have hcop : (p ^ k).Coprime r :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm0)).pow_left k
      have hpp : lhs (p ^ k) = rhs (p ^ k) := by
        rw [show lhs (p ^ k) = ∑ d ∈ (p ^ k).divisors, sqFreeInvCoeff d from
          zeta_mul_apply sqFreeInvCoeff (p ^ k), Nat.divisors_prime_pow hp]
        simp only [rhs, ArithmeticFunction.coe_mk, Finset.sum_map, Function.Embedding.coeFn_mk]
        rcases eq_or_lt_of_le hk_pos with hk1 | hk2
        · rw [← hk1]
          simp [Finset.sum_range_succ, sqFreeInvCoeff_prime_pow hp,
            ArithmeticFunction.moebius_apply_prime hp]
        · obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [hj, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
          have htail : ∑ i ∈ Finset.range j, sqFreeInvCoeff (p ^ (i + 3)) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [sqFreeInvCoeff_prime_pow hp]
            simp
          rw [htail]
          have hp1 : sqFreeInvCoeff p = 0 := by
            simpa using sqFreeInvCoeff_prime_pow hp (k := 1)
          simp [sqFreeInvCoeff_prime_pow hp, hp1, sqFreeInvCoeff_isMultiplicative.1,
            ArithmeticFunction.moebius_apply_prime_pow hp]
      rcases eq_or_ne r 1 with hr1 | hr_gt1
      · have hm_pk : m = p ^ k := by rw [hm_eq, hr1, mul_one]
        rw [hm_pk, hpp]
      · have hr_pos : 0 < r := Nat.div_pos
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p)) (pow_pos hp.pos k)
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hr_lt : r < m := by
          calc r = 1 * r := (one_mul r).symm
            _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 hr_pos
            _ = m := hm_eq.symm
        rw [hm_eq, hlhs_mult.map_mul_of_coprime hcop, hrhs_mult.map_mul_of_coprime hcop,
          hpp, ih r hr_lt]
  exact (zeta_mul_apply sqFreeInvCoeff n).symm.trans (hmain n)

private theorem summable_moebius_div_sq :
    Summable (fun d : ℕ ↦ ‖(ArithmeticFunction.moebius d : ℝ)‖ / (d : ℝ) ^ 2) := by
  refine hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun d ↦ ?_
  have hle : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  exact div_le_div_of_nonneg_right hle (sq_nonneg _)

private theorem sum_moebius_divisors_eq_zero {n : ℕ} (hn1 : n ≠ 1) :
    ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
  have happ := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hn1, ↓reduceIte] at happ
  rw [Nat.sum_divisorsAntidiagonal (fun x y ↦
    ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at happ
  have hclean : ∑ d ∈ n.divisors,
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdiv0 : n / d ≠ 0 := by
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hne := (Nat.mem_divisors.mp hd).2
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
      have hd0 := ne_zero_of_dvd_ne_zero hne hdvd
      exact (Nat.div_pos hle (Nat.pos_of_ne_zero hd0)).ne'
    simp [hdiv0]
  exact hclean.symm.trans happ

private theorem tsum_moebius_div_sq :
    (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hsum1_n : Summable (fun d : ℕ ↦ ‖(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2‖) := by
    simpa [norm_div] using summable_moebius_div_sq
  have hsum2 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hsum2_n : Summable (fun m : ℕ ↦ ‖(1 : ℝ) / (m : ℝ) ^ 2‖) := by
    simp
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦
      ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) :=
    summable_mul_of_summable_norm hsum1_n hsum2_n
  have hfib : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
      (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) = 1 := by
    rw [tsum_mul_tsum_of_summable_norm hsum1_n hsum2_n,
      ← (hprod_sum.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 * p.2)).tsum_eq]
    rw [tsum_eq_single 1]
    · have hpre : ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {1}) = {(1, 1)} := by
        ext ⟨a, b⟩
        simp [mul_eq_one]
      rw [tsum_subtype ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {1})
        (fun p ↦ ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
          ((1 : ℝ) / (p.2 : ℝ) ^ 2)), hpre]
      simp
    · intro n hn1
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [tsum_subtype ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0})
          (fun p ↦ ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
            ((1 : ℝ) / (p.2 : ℝ) ^ 2))]
        have hzero : ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0}).indicator
            (fun p : ℕ × ℕ ↦ ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
              ((1 : ℝ) / (p.2 : ℝ) ^ 2)) = fun _ ↦ 0 := by
          ext p
          by_cases hp0 : p.1 * p.2 = 0
          · simp only [Set.mem_preimage, Set.mem_singleton_iff, hp0, Set.indicator_of_mem]
            rcases mul_eq_zero.mp hp0 with h1 | h2
            · simp [h1]
            · simp [h2]
          · simp [Set.indicator, hp0]
        rw [hzero, tsum_zero]
      · have hpre : ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n}) =
            (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
          ext p
          simp [Nat.mem_divisorsAntidiagonal, hn0]
        have hsub_eq :
            (∑' x : ℕ × ℕ, (n.divisorsAntidiagonal : Set (ℕ × ℕ)).indicator
              (fun p ↦ ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
                ((1 : ℝ) / (p.2 : ℝ) ^ 2)) x) =
            ∑ p ∈ n.divisorsAntidiagonal,
              ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
                ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
          rw [← tsum_subtype]
          exact Finset.tsum_subtype' n.divisorsAntidiagonal
            (fun p ↦ ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
              ((1 : ℝ) / (p.2 : ℝ) ^ 2))
        rw [tsum_subtype ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n})
          (fun p ↦ ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) *
            ((1 : ℝ) / (p.2 : ℝ) ^ 2)), hpre, hsub_eq]
        have hterm : ∑ p ∈ n.divisorsAntidiagonal,
            ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
            (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) / (n : ℝ) ^ 2 := by
          rw [Nat.sum_divisorsAntidiagonal (fun d q ↦
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2)),
            Finset.sum_div]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
          rw [← hmul]
          ring
        have hcast : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
          exact_mod_cast sum_moebius_divisors_eq_zero hn1
        rw [hterm, hcast, zero_div]
  rw [hasSum_zeta_two.tsum_eq] at hfib
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  field_simp [hpi] at hfib ⊢
  linarith

private theorem summable_sqFreeInvCoeff_div_nat :
    Summable (fun k : ℕ ↦ ‖sqFreeInvCoeff k‖ / (k : ℝ)) := by
  have hinj : Function.Injective (fun d : ℕ ↦ d * d) := fun a b h ↦ by nlinarith
  rw [← hinj.summable_iff]
  · refine summable_moebius_div_sq.congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hsq : IsSquare (d * d) := ⟨d, rfl⟩
      have hsqrt : Nat.sqrt (d * d) = d := Nat.sqrt_eq d
      simp [sqFreeInvCoeff, hsq, hsqrt, sq]
  · intro k hk
    have hnot : ¬IsSquare k := by
      rintro ⟨d, hd⟩
      exact hk ⟨d, hd.symm⟩
    simp only [sqFreeInvCoeff, ArithmeticFunction.coe_mk, hnot, ↓reduceIte, norm_zero, zero_div]

private theorem tsum_sqFreeInvCoeff_div_nat :
    (∑' k : ℕ, if k = 0 then 0 else sqFreeInvCoeff k / (k : ℝ)) = 6 / Real.pi ^ 2 := by
  have hinj : Function.Injective (fun d : ℕ ↦ d * d) := fun a b h ↦ by nlinarith
  rw [← hinj.tsum_eq]
  · refine (tsum_congr fun d ↦ ?_).trans tsum_moebius_div_sq
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hdd : d * d ≠ 0 := Nat.mul_ne_zero hd0 hd0
      have hsq : IsSquare (d * d) := ⟨d, rfl⟩
      have hsqrt : Nat.sqrt (d * d) = d := Nat.sqrt_eq d
      simp [sqFreeInvCoeff, hdd, hsq, hsqrt, sq]
  · intro k hk
    by_contra hsq
    have hnot : ¬IsSquare k := fun ⟨d, hd⟩ ↦ hsq ⟨d, hd.symm⟩
    exact hk (by simp [sqFreeInvCoeff, hnot])

/-- **Density of square-free integers** (Section 2, Niven–Zuckerman–Montgomery Theorem 8.25):
the natural density of `{n : ℕ | Squarefree n}` is `6 / π^2`. -/
theorem hasNatDensity_squarefree :
    HasNatDensity {n : ℕ | Squarefree n} (6 / Real.pi ^ 2) := by
  have hw := wintner_mean_value (f := fun n ↦ ((ArithmeticFunction.moebius n : ℝ)) ^ 2)
    (g := sqFreeInvCoeff) (fun n _ ↦ (sum_divisors_sqFreeInvCoeff_eq_moebius_sq n).symm)
    summable_sqFreeInvCoeff_div_nat
  rw [tsum_sqFreeInvCoeff_div_nat] at hw
  rw [hasNatDensity_iff]
  refine hw.congr fun N ↦ ?_
  congr 1
  have hcard : ({n : ℕ | Squarefree n} ∩ Set.Icc 1 N).ncard =
      ((Finset.Icc 1 N).filter (fun n ↦ Squarefree n)).card := by
    rw [Set.ncard_eq_toFinset_card _ ((Set.finite_Icc 1 N).inter_of_right _)]
    congr 1
    ext x
    simp [and_comm]
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hsq : Squarefree n
  · simp only [hsq, ↓reduceIte]
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
  · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree]

/-- `C_1 = {n ≥ 1 : h(n) ≤ 1}` has natural density `c_1 = 6 / π^2` (Section 2). -/
theorem hasNatDensity_towerHeightSetLe_one :
    HasNatDensity (towerHeightSetLe 1) (6 / Real.pi ^ 2) := by
  have heq : towerHeightSetLe 1 = {n : ℕ | Squarefree n} := by
    ext n
    simp only [mem_towerHeightSetLe, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hn, hle⟩ ↦ (towerHeight_le_one_iff hn).mp hle, fun hsq ↦ ?_⟩
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
    exact ⟨hn, (towerHeight_le_one_iff hn).mpr hsq⟩
  rw [heq]
  exact hasNatDensity_squarefree

/-- `D_1 = {n ≥ 1 : h(n) = 1}` has natural density `d_1 = 6 / π^2` (Section 2). -/
theorem hasNatDensity_towerHeightSetEq_one :
    HasNatDensity (towerHeightSetEq 1) (6 / Real.pi ^ 2) := by
  have hsub : towerHeightSetEq 0 ∩ Set.Icc 1 1 ⊆ towerHeightSetLe 1 ∩ Set.Icc 1 1 := by
    rintro n ⟨⟨hn, h0⟩, hIcc⟩
    exact ⟨⟨hn, by omega⟩, hIcc⟩
  have hle1 := hasNatDensity_towerHeightSetLe_one
  have h0 := hasNatDensity_towerHeightSetEq_zero
  rw [hasNatDensity_iff] at hle1 h0 ⊢
  have hdiff := hle1.sub h0
  rw [sub_zero] at hdiff
  refine hdiff.congr fun N ↦ ?_
  rw [← sub_div]
  congr 1
  have hsubN : towerHeightSetEq 0 ∩ Set.Icc 1 N ⊆ towerHeightSetLe 1 ∩ Set.Icc 1 N := by
    rintro n ⟨⟨hn, h0'⟩, hIcc⟩
    exact ⟨⟨hn, by omega⟩, hIcc⟩
  have hsdiff : (towerHeightSetLe 1 ∩ Set.Icc 1 N) \ (towerHeightSetEq 0 ∩ Set.Icc 1 N) =
      towerHeightSetEq 1 ∩ Set.Icc 1 N := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_towerHeightSetLe, mem_towerHeightSetEq]
    constructor
    · rintro ⟨⟨⟨hn, hle⟩, hIcc⟩, hnot⟩
      refine ⟨⟨hn, ?_⟩, hIcc⟩
      by_contra hne
      exact hnot ⟨⟨hn, by omega⟩, hIcc⟩
    · rintro ⟨⟨hn, heq⟩, hIcc⟩
      exact ⟨⟨⟨hn, by omega⟩, hIcc⟩, fun ⟨⟨_, h0'⟩, _⟩ ↦ by omega⟩
  rw [← hsdiff, Set.ncard_sdiff hsubN ((Set.finite_Icc 1 N).inter_of_right _),
    Nat.cast_sub (Set.ncard_le_ncard hsubN ((Set.finite_Icc 1 N).inter_of_right _))]

end Papers.arxiv_2308_09149
