module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.PerronShift

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.HardyLittlewoodZeta
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Sharp and Smoothed Perron Formulas, Kernel Bounds, and Convexity Strip (`\label{lem:1}`)

Establishes the sharp Perron formula (`lemma_1_perron_formula`, `\label{lem:1}`, `\eqref{eq:3.2}`),
its Mellin-smoothed counterpart (`sum_Ioc_cpow_neg_eq_log_perron`,
`perronWeightedSum_half_int_eq_log_perron`), uniform bounds on `logPerronKernel`, and the
Phragmén--Lindelöf convexity strip bound for `riemannZeta` in Section 3 of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`):

- `lemma_1_perron_formula` (`\label{lem:1}`, `\eqref{eq:3.2}`): for all real `1 ≤ N₁ ≤ N₂` and
  `c > max 0 (1 - s.re)`, the symmetric principal-value Perron integral of
  `ζ(s + w) * ((N₂^w - N₁^w) / w)` on `Re w = c` converges to `perronWeightedSum N₁ N₂ s` (giving
  weight `1 / 2` to integer endpoints `n = N₁` or `n = N₂` when `N₁ < N₂`).
- `sum_Ioc_cpow_neg_eq_log_perron` and `perronWeightedSum_half_int_eq_log_perron`: exact
  Mellin-Perron representation of `∑_{M₁ < n ≤ M₂} n^{-s}` on `Re w = c > max 0 (1 - Re s)`.
- `norm_logPerronKernel_le` and `norm_logPerronKernel_tail_le`: uniform bounds on
  `logPerronKernel M₁ M₂ w`.
- `exists_norm_riemannZeta_convexity_strip`: vertical-strip convexity bound
  `‖riemannZeta s‖ ≤ C_conv * |s.im| ^ (max 0 ((1 - s.re) / 2) + 1 / 4)` for `0 ≤ s.re ≤ 2`.
-/

open scoped Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Lemma 1 — Sharp and Smoothed Perron Formulas (`\label{lem:1}`) -/

/-- **Lemma 1** (`\label{lem:1}`, `\eqref{eq:3.2}`): for all real `1 ≤ N₁ ≤ N₂`, `s : ℂ`, and
`c > max 0 (1 - s.re)`, the symmetric truncated Perron integral
`(2π)⁻¹ ∫_{-R}^R ζ(s + c + it) * ((N₂^{c + it} - N₁^{c + it}) / (c + it)) dt`
converges as `R → ∞` to Pintz's dashed sum `perronWeightedSum N₁ N₂ s` (where integer endpoints
`n = N₁` or `n = N₂` receive weight `1 / 2` when `N₁ < N₂`). -/
public theorem lemma_1_perron_formula {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₁N₂ : N₁ ≤ N₂)
    (s : ℂ) {c : ℝ} (hc : max 0 (1 - s.re) < c) :
    Tendsto (fun R : ℝ ↦ ((2 * Real.pi : ℂ))⁻¹ *
        ∫ t in (-R)..R, riemannZeta (s + ((c : ℂ) + (t : ℂ) * I)) *
          (((N₂ : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) - (N₁ : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) /
            ((c : ℂ) + (t : ℂ) * I)))
      atTop (𝓝 (perronWeightedSum N₁ N₂ s)) := by
  have hc0 : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc
  have hcs : 1 < s.re + c := by
    have := lt_of_le_of_lt (le_max_right _ _) hc
    linarith
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  let f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (n : ℂ) ^ (-s)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ), LSeries.term f w n = LSeries.term 1 (s + w) n := by
    intro w n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      simp only [f, hn, ↓reduceIte, Pi.one_apply, Complex.cpow_neg,
        Complex.cpow_add _ _ hn_ne, div_eq_mul_inv, mul_inv, one_mul]
  have hf_sum : LSeriesSummable f (c : ℂ) := by
    have h1 : LSeriesSummable 1 (s + (c : ℂ)) :=
      LSeriesSummable_one_iff.mpr (by simp [hcs])
    simpa only [LSeriesSummable, funext (hterm_eq (c : ℂ))] using h1
  have hL_eq : ∀ t : ℝ,
      LSeries f ((c : ℂ) + (t : ℂ) * I) = riemannZeta (s + ((c : ℂ) + (t : ℂ) * I)) := by
    intro t
    have hre : 1 < (s + ((c : ℂ) + (t : ℂ) * I)).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      exact hcs
    rw [← LSeries_one_eq_riemannZeta hre]
    exact tsum_congr (hterm_eq ((c : ℂ) + (t : ℂ) * I))
  have hlim₂ := TauCeti.tendsto_truncatedPerron_LSeries hN₂_pos hc0 hf_sum
  have hlim₁ := TauCeti.tendsto_truncatedPerron_LSeries hN₁_pos hc0 hf_sum
  have htsum_fin : ∀ {x : ℝ}, 0 < x → x ≤ N₂ →
      (∑' n : ℕ, f n * TauCeti.perronStep (x / (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 ⌊N₂⌋₊, f n * TauCeti.perronStep (x / (n : ℝ)) := by
    intro x hx hxN₂
    refine tsum_eq_sum fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f]
    · have hn_gt : ⌊N₂⌋₊ < n := by
        rw [Finset.mem_Icc] at hn
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hx_lt : x < (n : ℝ) := hxN₂.trans_lt (Nat.lt_of_floor_lt hn_gt)
      rw [TauCeti.perronStep_of_lt_one ((div_lt_one hn_pos).mpr hx_lt), mul_zero]
  have hval_eq :
      (∑' n : ℕ, f n * TauCeti.perronStep (N₂ / (n : ℝ))) -
        (∑' n : ℕ, f n * TauCeti.perronStep (N₁ / (n : ℝ))) =
      perronWeightedSum N₁ N₂ s := by
    rw [htsum_fin hN₂_pos le_rfl, htsum_fin hN₁_pos hN₁N₂, ← Finset.sum_sub_distrib,
      perronWeightedSum_def]
    have hsub : Finset.Icc ⌈N₁⌉₊ ⌊N₂⌋₊ ⊆ Finset.Icc 1 ⌊N₂⌋₊ := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn ⊢
      have h1 : 1 ≤ ⌈N₁⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hN₁_pos).ne'
      exact ⟨h1.trans hn.1, hn.2⟩
    refine (Finset.sum_subset hsub ?_).symm.trans (Finset.sum_congr rfl fun n hn ↦ ?_)
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn
      have hn_lt_ceil : n < ⌈N₁⌉₊ := by
        rw [Finset.mem_Icc] at hnot
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
      have hn_lt_N₁ : (n : ℝ) < N₁ := Nat.lt_ceil.mp hn_lt_ceil
      have hn_lt_N₂ : (n : ℝ) < N₂ := hn_lt_N₁.trans_le hN₁N₂
      rw [TauCeti.perronStep_of_one_lt ((one_lt_div hn_pos).mpr hn_lt_N₂),
        TauCeti.perronStep_of_one_lt ((one_lt_div hn_pos).mpr hn_lt_N₁), sub_self]
    · rw [Finset.mem_Icc] at hn
      have h1 : 1 ≤ ⌈N₁⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hN₁_pos).ne'
      have hn1 : 1 ≤ n := h1.trans hn.1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hN₁_le : N₁ ≤ (n : ℝ) := Nat.ceil_le.mp hn.1
      have hn_le_N₂ : (n : ℝ) ≤ N₂ := (Nat.le_floor_iff hN₂_pos.le).mp hn.2
      have hs2 : TauCeti.perronStep (N₂ / (n : ℝ)) =
          if (n : ℝ) = N₂ then (1 / 2 : ℂ) else 1 := by
        split_ifs with heq
        · rw [← heq, div_self hn_pos.ne', TauCeti.perronStep_one]
        · exact TauCeti.perronStep_of_one_lt
            ((one_lt_div hn_pos).mpr (lt_of_le_of_ne hn_le_N₂ heq))
      have hs1 : TauCeti.perronStep (N₁ / (n : ℝ)) =
          if (n : ℝ) = N₁ then (1 / 2 : ℂ) else 0 := by
        split_ifs with heq
        · rw [← heq, div_self hn_pos.ne', TauCeti.perronStep_one]
        · exact TauCeti.perronStep_of_lt_one
            ((div_lt_one hn_pos).mpr (lt_of_le_of_ne hN₁_le (Ne.symm heq)))
      have hfn : f n = (n : ℂ) ^ (-s) := by simp [f, show n ≠ 0 by omega]
      rw [hs2, hs1, hfn]
      ring
  have hcont_zeta : Continuous (fun t : ℝ ↦ riemannZeta (s + ((c : ℂ) + (t : ℂ) * I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne1 : s + ((c : ℂ) + (t : ℂ) * I) ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, one_re] at hre
      linarith
    exact (differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun t : ℝ ↦ s + ((c : ℂ) + (t : ℂ) * I)) (by fun_prop)
  rw [← hval_eq]
  refine (hlim₂.sub hlim₁).congr fun R ↦ ?_
  have hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ LSeries f ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand N₂ c t)
      volume (-R) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hcont := hcont_zeta.mul (TauCeti.continuous_perronIntegrand hN₂_pos.ne' hc0.ne')
    exact hcont.congr fun t ↦ by dsimp only [Pi.mul_apply]; rw [hL_eq t]
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ LSeries f ((c : ℂ) + (t : ℂ) * I) * TauCeti.perronIntegrand N₁ c t)
      volume (-R) R := by
    refine Continuous.intervalIntegrable ?_ _ _
    have hcont := hcont_zeta.mul (TauCeti.continuous_perronIntegrand hN₁_pos.ne' hc0.ne')
    exact hcont.congr fun t ↦ by dsimp only [Pi.mul_apply]; rw [hL_eq t]
  have hpi : (((2 * Real.pi : ℝ) : ℂ)) = (2 * Real.pi : ℂ) := by push_cast; rfl
  rw [hpi, ← mul_sub, ← intervalIntegral.integral_sub hint₂ hint₁]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [hL_eq t, TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def, ← mul_sub, sub_div]

/-- Smoothed Perron representation (`\label{lem:1}`, `\eqref{eq:3.2}`): for `1 ≤ M₁ ≤ M₂`,
`s : ℂ`, and `c > max 0 (1 - s.re)`,
`∑ n ∈ Finset.Ioc M₁ M₂, n ^ (-s) = (2π)⁻¹ ∫ y : ℝ, ζ(s + c + iy) * logPerronKernel M₁ M₂ (c + iy)`.
-/
public theorem sum_Ioc_cpow_neg_eq_log_perron {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₁M₂ : M₁ ≤ M₂)
    (s : ℂ) {c : ℝ} (hc0 : 0 < c) (hcs : 1 < s.re + c) :
    ∑ n ∈ Finset.Ioc M₁ M₂, (n : ℂ) ^ (-s) =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, riemannZeta (s + ((c : ℂ) + (y : ℂ) * I)) *
          logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) := by
  let K₀ : ℝ :=
    ((((M₂ : ℝ) + 1) ^ c + (M₂ : ℝ) ^ c) / Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) +
     (((M₁ : ℝ) + 1) ^ c + (M₁ : ℝ) ^ c) / Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ))) /
    min (c ^ 2) 1
  have hlog2_pos : 0 < Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) :=
    log_succ_div_pos (by omega)
  have hlog1_pos : 0 < Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) := log_succ_div_pos hM₁
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp only [K₀]
    have hmin : 0 < min (c ^ 2) 1 := lt_min (sq_pos_of_pos hc0) zero_lt_one
    positivity
  have hkern_bd : ∀ y : ℝ,
      ‖logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I)‖ ≤ K₀ / (1 + y ^ 2) := by
    intro y
    set w : ℂ := (c : ℂ) + (y : ℂ) * I
    have hw_re : w.re = c := by simp [w]
    have hw_norm_sq : ‖w‖ ^ 2 = c ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
    have hterm_bd : ∀ M : ℕ, 1 ≤ M →
        ‖((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) /
          (w ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))‖ ≤
        (((M : ℝ) + 1) ^ c + (M : ℝ) ^ c) / Real.log (((M : ℝ) + 1) / (M : ℝ)) /
          (min (c ^ 2) 1 * (1 + y ^ 2)) := by
      intro M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
      have hl_pos := log_succ_div_pos hM
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl_pos.le]
      have hnum : ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ ≤
          ((M : ℝ) + 1) ^ c + (M : ℝ) ^ c := by
        refine (norm_sub_le _ _).trans ?_
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM1_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hM_pos, hw_re]
      have hmin : 0 < min (c ^ 2) 1 := lt_min (sq_pos_of_pos hc0) zero_lt_one
      have hden : Real.log (((M : ℝ) + 1) / (M : ℝ)) * (min (c ^ 2) 1 * (1 + y ^ 2)) ≤
          ‖w‖ ^ 2 * Real.log (((M : ℝ) + 1) / (M : ℝ)) := by
        rw [hw_norm_sq]
        have hmin_le : min (c ^ 2) 1 * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
          nlinarith [min_le_left (c ^ 2) 1, min_le_right (c ^ 2) 1, sq_nonneg y]
        calc Real.log (((M : ℝ) + 1) / (M : ℝ)) * (min (c ^ 2) 1 * (1 + y ^ 2))
            ≤ Real.log (((M : ℝ) + 1) / (M : ℝ)) * (c ^ 2 + y ^ 2) :=
              mul_le_mul_of_nonneg_left hmin_le hl_pos.le
          _ = (c ^ 2 + y ^ 2) * Real.log (((M : ℝ) + 1) / (M : ℝ)) := by ring
      rw [div_div]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    rw [logPerronKernel_def]
    have h1 := hterm_bd M₂ (by omega)
    have h2 := hterm_bd M₁ hM₁
    rw [div_div] at h1 h2
    calc ‖((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₂ : ℂ) ^ w) /
            (w ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ)) -
          ((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₁ : ℂ) ^ w) /
            (w ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ))‖
        ≤ ‖((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₂ : ℂ) ^ w) /
            (w ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ))‖ +
          ‖((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₁ : ℂ) ^ w) /
            (w ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ))‖ := norm_sub_le _ _
      _ ≤ (((M₂ : ℝ) + 1) ^ c + (M₂ : ℝ) ^ c) /
            (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) * (min (c ^ 2) 1 * (1 + y ^ 2))) +
          (((M₁ : ℝ) + 1) ^ c + (M₁ : ℝ) ^ c) /
            (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) * (min (c ^ 2) 1 * (1 + y ^ 2))) :=
          add_le_add h1 h2
      _ = ((((M₂ : ℝ) + 1) ^ c + (M₂ : ℝ) ^ c) / Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) +
            (((M₁ : ℝ) + 1) ^ c + (M₁ : ℝ) ^ c) / Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ))) /
          min (c ^ 2) 1 / (1 + y ^ 2) := by field_simp
      _ = K₀ / (1 + y ^ 2) := rfl
  let f : ℕ → ℝ → ℂ := fun n y ↦
    ((n + 1 : ℕ) : ℂ) ^ (-s) *
      (logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) *
        ((n + 1 : ℕ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I)))
  have hterm_norm : ∀ (n : ℕ) (y : ℝ),
      ‖f n y‖ ≤ ((n : ℝ) + 1) ^ (-(s.re + c)) * (K₀ / (1 + y ^ 2)) := by
    intro n y
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    dsimp only [f]
    rw [norm_mul, norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re, neg_re, add_re, ofReal_re, mul_re,
      I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    have hrpow : ((n : ℝ) + 1) ^ (-s.re) * ((n : ℝ) + 1) ^ (-c) =
        ((n : ℝ) + 1) ^ (-(s.re + c)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc ((n : ℝ) + 1) ^ (-s.re) *
          (‖logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I)‖ * ((n : ℝ) + 1) ^ (-c))
        = (((n : ℝ) + 1) ^ (-s.re) * ((n : ℝ) + 1) ^ (-c)) *
            ‖logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I)‖ := by ring
      _ = ((n : ℝ) + 1) ^ (-(s.re + c)) *
            ‖logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I)‖ := by rw [hrpow]
      _ ≤ ((n : ℝ) + 1) ^ (-(s.re + c)) * (K₀ / (1 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left (hkern_bd y) (Real.rpow_nonneg hn_pos.le _)
  have ha_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(s.re + c))) := by
    have h := (Real.summable_nat_rpow_inv (p := s.re + c)).mpr hcs
    have hshift := (summable_nat_add_iff 1).mpr h
    refine hshift.congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hn_pos.le, inv_eq_one_div, one_div]
  have hg_int : Integrable (fun y : ℝ ↦ K₀ / (1 + y ^ 2)) := by
    convert integrable_inv_one_add_sq.const_mul K₀ using 1; ext y; ring
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := by
    intro n
    have hker_cont : Continuous (fun y : ℝ ↦ logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I)) := by
      simp_rw [logPerronKernel_def]
      refine Continuous.sub (Continuous.div ?_ ?_ fun y ↦ ?_) (Continuous.div ?_ ?_ fun y ↦ ?_)
      · exact (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))).sub
          (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
      · fun_prop
      · intro h0
        rcases mul_eq_zero.mp h0 with h0' | h0'
        · have := congrArg Complex.re (sq_eq_zero_iff.mp h0'); simp at this; linarith
        · exact Complex.ofReal_ne_zero.mpr hlog2_pos.ne' h0'
      · exact (Continuous.const_cpow (by fun_prop)
          (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))).sub
          (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
      · fun_prop
      · intro h0
        rcases mul_eq_zero.mp h0 with h0' | h0'
        · have := congrArg Complex.re (sq_eq_zero_iff.mp h0'); simp at this; linarith
        · exact Complex.ofReal_ne_zero.mpr hlog1_pos.ne' h0'
    refine Continuous.aestronglyMeasurable (continuous_const.mul (hker_cont.mul ?_))
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
  have hf_sum_ne_top : (∑' n : ℕ, ∫⁻ y : ℝ, ‖f n y‖ₑ ∂volume) ≠ ⊤ := by
    have hle_each : ∀ n : ℕ,
        ∫⁻ y : ℝ, ‖f n y‖ₑ ∂volume ≤
          ENNReal.ofReal (((n : ℝ) + 1) ^ (-(s.re + c))) *
            ∫⁻ y : ℝ, ENNReal.ofReal (K₀ / (1 + y ^ 2)) ∂volume := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hterm_norm n y)
    have hsum_le : (∑' n : ℕ, ∫⁻ y : ℝ, ‖f n y‖ₑ ∂volume) ≤
        (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-(s.re + c)))) *
          ∫⁻ y : ℝ, ENNReal.ofReal (K₀ / (1 + y ^ 2)) ∂volume := by
      rw [← ENNReal.tsum_mul_right]
      exact Summable.tsum_le_tsum hle_each CompleteLattice.summable CompleteLattice.summable
    have h1 : (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ (-(s.re + c)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ Real.rpow_nonneg (by positivity) _) ha_sum]
      exact ENNReal.ofReal_ne_top
    have h2 : (∫⁻ y : ℝ, ENNReal.ofReal (K₀ / (1 + y ^ 2)) ∂volume) ≠ ⊤ := by
      have hfin := hg_int.hasFiniteIntegral
      have hcongr : (fun y : ℝ ↦ ENNReal.ofReal (K₀ / (1 + y ^ 2))) =
          fun y : ℝ ↦ ‖K₀ / (1 + y ^ 2)‖ₑ := by
        ext y
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (show 0 ≤ K₀ / (1 + y ^ 2) by positivity)]
      rw [hcongr]
      exact hfin.ne
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h1 h2) hsum_le
  have hpointwise : ∀ y : ℝ,
      riemannZeta (s + ((c : ℂ) + (y : ℂ) * I)) *
        logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) = ∑' n : ℕ, f n y := by
    intro y
    have hre : 1 < (s + ((c : ℂ) + (y : ℂ) * I)).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
      linarith
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    have hcast : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    have hnne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [f]
    rw [hcast, one_div, ← Complex.cpow_neg, neg_add, Complex.cpow_add _ _ hnne]
    ring
  simp_rw [hpointwise]
  rw [MeasureTheory.integral_tsum hf_meas hf_sum_ne_top, ← tsum_mul_left]
  have heval_term : ∀ n : ℕ,
      ((2 * Real.pi : ℂ))⁻¹ * ∫ y : ℝ, f n y =
        if n + 1 ∈ Finset.Ioc M₁ M₂ then ((n + 1 : ℕ) : ℂ) ^ (-s) else 0 := by
    intro n
    dsimp only [f]
    rw [integral_const_mul,
      show ((2 * Real.pi : ℂ))⁻¹ * (((n + 1 : ℕ) : ℂ) ^ (-s) *
          ∫ y : ℝ, logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) *
            ((n + 1 : ℕ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))) =
        ((n + 1 : ℕ) : ℂ) ^ (-s) *
          (((2 * Real.pi : ℂ))⁻¹ *
            ∫ y : ℝ, logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) *
              ((n + 1 : ℕ) : ℂ) ^ (-((c : ℂ) + (y : ℂ) * I))) by ring,
      mellin_logPerronKernel_cpow_neg hM₁ hM₁M₂ (by omega : 1 ≤ n + 1) hc0]
    simp [Finset.mem_Ioc]
  simp_rw [heval_term]
  have hsum_fin : (∑' n : ℕ, if n + 1 ∈ Finset.Ioc M₁ M₂ then ((n + 1 : ℕ) : ℂ) ^ (-s) else 0) =
      ∑ m ∈ Finset.Ioc M₁ M₂, (m : ℂ) ^ (-s) := by
    rw [tsum_eq_sum (s := Finset.Ico M₁ M₂)]
    · symm
      refine Finset.sum_nbij (fun m ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_Ico]; omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂
        dsimp only at h
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        simp only [Finset.mem_coe, Set.mem_image, Finset.mem_Ioc]
        exact ⟨k + 1, ⟨by omega, by omega⟩, by simp⟩
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        have hm1 : m - 1 + 1 = m := by omega
        simp [hm1, Finset.mem_Ioc.mpr hm]
    · intro n hn
      rw [Finset.mem_Ico] at hn
      have hnot : n + 1 ∉ Finset.Ioc M₁ M₂ := by simp only [Finset.mem_Ioc]; omega
      simp [hnot]
  exact hsum_fin.symm

/-- Lemma 1 (`\label{lem:1}`, `\eqref{eq:3.2}`): at half-integer endpoints `N₁ = M₁ + 1/2`,
`N₂ = M₂ + 1/2`, `perronWeightedSum N₁ N₂ s` equals the smoothed Perron integral on `Re w = c`. -/
public theorem perronWeightedSum_half_int_eq_log_perron {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁)
    (hM₁M₂ : M₁ ≤ M₂) (s : ℂ) {c : ℝ} (hc0 : 0 < c) (hcs : 1 < s.re + c) :
    perronWeightedSum ((M₁ : ℝ) + 1 / 2) ((M₂ : ℝ) + 1 / 2) s =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, riemannZeta (s + ((c : ℂ) + (y : ℂ) * I)) *
          logPerronKernel M₁ M₂ ((c : ℂ) + (y : ℂ) * I) := by
  rw [perronWeightedSum_half_int hM₁, sum_Ioc_cpow_neg_eq_log_perron hM₁ hM₁M₂ s hc0 hcs]

/-! ### Section 2: Uniform Bounds on `logPerronKernel` -/

/-- Fundamental theorem of calculus bound on `((M + 1)^w - M^w)`: for `1 ≤ M` and `w.re ≤ 2`,
`‖((M + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ ≤ ‖w‖ * (3 * (M : ℝ) ^ (w.re - 1))`. -/
private lemma norm_succ_cpow_sub_cpow_le {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : w.re ≤ 2) :
    ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ ≤ ‖w‖ * (3 * (M : ℝ) ^ (w.re - 1)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hftc : (((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w =
      ∫ x : ℝ in (M : ℝ)..((M : ℝ) + 1), w * ((x : ℝ) : ℂ) ^ (w - 1) := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ ((x : ℝ) : ℂ) ^ w) (fun x hx ↦ ?_) ?_
    · rw [uIcc_of_le (by linarith)] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx.1
      have hlog : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
        (Real.hasDerivAt_log hx_pos.ne').ofReal_comp
      have hexp := (hlog.mul_const w).cexp
      have hfun_eq : (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ w) =ᶠ[𝓝 x]
          (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * w)) := by
        filter_upwards [eventually_gt_nhds hx_pos] with t ht
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
          Complex.ofReal_log ht.le]
      have hd := hexp.congr_of_eventuallyEq hfun_eq
      convert hd using 1
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), Complex.cpow_one,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        Complex.ofReal_log hx_pos.le, Complex.ofReal_inv]
      ring
    · refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      rw [uIcc_of_le (by linarith)] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hM_pos hx.1
      have hcont_at : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (w - 1)) x := by
        have h1 : ContinuousAt (fun t : ℝ ↦ Complex.exp ((Real.log t : ℂ) * (w - 1))) x :=
          Complex.continuous_exp.continuousAt.comp
            ((Complex.continuous_ofReal.continuousAt.comp
              (Real.continuousAt_log hx_pos.ne')).mul continuousAt_const)
        refine h1.congr ?_
        filter_upwards [eventually_gt_nhds hx_pos] with t ht
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
          Complex.ofReal_log ht.le]
      exact (continuousAt_const.mul hcont_at).continuousWithinAt
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (M : ℝ)) (b := (M : ℝ) + 1)
    (C := ‖w‖ * (3 * (M : ℝ) ^ (w.re - 1))) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hx_pos : 0 < x := lt_trans hM_pos hx.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    by_cases hw1 : w.re ≤ 1
    · calc x ^ (w.re - 1) ≤ (M : ℝ) ^ (w.re - 1) :=
            Real.rpow_le_rpow_of_nonpos hM_pos hx.1.le (by linarith)
        _ ≤ 3 * (M : ℝ) ^ (w.re - 1) := by
            have : 0 ≤ (M : ℝ) ^ (w.re - 1) := Real.rpow_nonneg hM_pos.le _
            linarith
    · push Not at hw1
      have hx_le : x ≤ 2 * (M : ℝ) := by linarith [hx.2]
      calc x ^ (w.re - 1) ≤ (2 * (M : ℝ)) ^ (w.re - 1) :=
            Real.rpow_le_rpow hx_pos.le hx_le (by linarith)
        _ = (2 : ℝ) ^ (w.re - 1) * (M : ℝ) ^ (w.re - 1) := Real.mul_rpow zero_le_two hM_pos.le
        _ ≤ 3 * (M : ℝ) ^ (w.re - 1) := by
            have h2 : (2 : ℝ) ^ (w.re - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            rw [Real.rpow_one] at h2
            have : 0 ≤ (M : ℝ) ^ (w.re - 1) := Real.rpow_nonneg hM_pos.le _
            nlinarith
  · simp [abs_of_nonneg zero_le_one]

/-- Uniform bound `‖logPerronKernel M₁ M₂ w‖ ≤ 48 * N ^ w.re / ‖w‖` for
`1 ≤ N ≤ M₁ ≤ M₂ ≤ 2 * N`, `w ≠ 0`, and `w.re ≤ 2`. -/
public theorem norm_logPerronKernel_le {N M₁ M₂ : ℕ} (hN : 1 ≤ N)
    (hNM₁ : N ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * N)
    {w : ℂ} (hw0 : w ≠ 0) (hw_re : w.re ≤ 2) :
    ‖logPerronKernel M₁ M₂ w‖ ≤ 48 * (N : ℝ) ^ w.re / ‖w‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hterm : ∀ M : ℕ, N ≤ M → M ≤ 2 * N →
      ‖((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) /
        (w ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))‖ ≤
      24 * (N : ℝ) ^ w.re / ‖w‖ := by
    intro M hNM hMN
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hl_pos := log_succ_div_pos hM1
    have hinv_le := inv_log_succ_div_le hM1
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl_pos.le]
    have hnum := norm_succ_cpow_sub_cpow_le hM1 hw_re
    have hM_pow : (M : ℝ) ^ w.re ≤ 4 * (N : ℝ) ^ w.re := by
      by_cases hw_nn : 0 ≤ w.re
      · have hle : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hMN
        calc (M : ℝ) ^ w.re ≤ (2 * (N : ℝ)) ^ w.re := Real.rpow_le_rpow hM_pos.le hle hw_nn
          _ = (2 : ℝ) ^ w.re * (N : ℝ) ^ w.re := Real.mul_rpow zero_le_two hN_pos.le
          _ ≤ 4 * (N : ℝ) ^ w.re := by
              have h2 : (2 : ℝ) ^ w.re ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hw_re
              norm_num at h2
              exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
      · push Not at hw_nn
        have hle : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
        calc (M : ℝ) ^ w.re ≤ (N : ℝ) ^ w.re :=
              Real.rpow_le_rpow_of_nonpos hN_pos hle hw_nn.le
          _ ≤ 4 * (N : ℝ) ^ w.re := by
              have : 0 ≤ (N : ℝ) ^ w.re := Real.rpow_nonneg hN_pos.le _
              linarith
    have hM_add : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
      linarith
    have hM_split : (M : ℝ) * (M : ℝ) ^ (w.re - 1) = (M : ℝ) ^ w.re := by
      have h1 : (M : ℝ) * (M : ℝ) ^ (w.re - 1) = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (w.re - 1) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hM_pos]
      congr 1; ring
    have hinv_le' : 1 / Real.log (((M : ℝ) + 1) / (M : ℝ)) ≤ (M : ℝ) + 1 := by
      rwa [one_div]
    calc ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ /
          (‖w‖ ^ 2 * Real.log (((M : ℝ) + 1) / (M : ℝ)))
        = (‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ / ‖w‖ ^ 2) *
            (1 / Real.log (((M : ℝ) + 1) / (M : ℝ))) := by ring
      _ ≤ ((‖w‖ * (3 * (M : ℝ) ^ (w.re - 1))) / ‖w‖ ^ 2) * ((M : ℝ) + 1) := by
            gcongr
      _ ≤ ((3 * (M : ℝ) ^ (w.re - 1)) / ‖w‖) * (2 * (M : ℝ)) := by
            have hcancel : (‖w‖ * (3 * (M : ℝ) ^ (w.re - 1))) / ‖w‖ ^ 2 =
                (3 * (M : ℝ) ^ (w.re - 1)) / ‖w‖ := by
              rw [sq]; field_simp [hw_pos.ne']
            rw [hcancel]
            gcongr
      _ = 6 * ((M : ℝ) * (M : ℝ) ^ (w.re - 1)) / ‖w‖ := by ring
      _ = 6 * (M : ℝ) ^ w.re / ‖w‖ := by rw [hM_split]
      _ ≤ 6 * (4 * (N : ℝ) ^ w.re) / ‖w‖ := by gcongr
      _ = 24 * (N : ℝ) ^ w.re / ‖w‖ := by ring
  rw [logPerronKernel_def]
  have h1 := hterm M₂ (by omega) hM₂
  have h2 := hterm M₁ hNM₁ (by omega)
  have hsub := norm_sub_le
    (((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₂ : ℂ) ^ w) /
      (w ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ)))
    (((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₁ : ℂ) ^ w) /
      (w ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ)))
  have hsum : 24 * (N : ℝ) ^ w.re / ‖w‖ + 24 * (N : ℝ) ^ w.re / ‖w‖ =
      48 * (N : ℝ) ^ w.re / ‖w‖ := by ring
  linarith

/-- Quadratic vertical decay `‖logPerronKernel M₁ M₂ w‖ ≤ 108 * N ^ (w.re + 1) / w.im ^ 2`
for `1 ≤ N ≤ M₁ ≤ M₂ ≤ 2 * N`, `0 ≤ w.re ≤ 2`, and `w.im ≠ 0`. -/
public theorem norm_logPerronKernel_tail_le {N M₁ M₂ : ℕ} (hN : 1 ≤ N)
    (hNM₁ : N ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * N)
    {w : ℂ} (hw0 : 0 ≤ w.re) (hw2 : w.re ≤ 2) (him : w.im ≠ 0) :
    ‖logPerronKernel M₁ M₂ w‖ ≤ 108 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have him_sq : 0 < w.im ^ 2 := sq_pos_of_ne_zero him
  have hw_sq_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
  have hterm : ∀ M : ℕ, N ≤ M → M ≤ 2 * N →
      ‖((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) /
        (w ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))‖ ≤
      54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by
    intro M hNM hMN
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hl_pos := log_succ_div_pos hM1
    have hinv_le := inv_log_succ_div_le hM1
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl_pos.le]
    have hM1_le : (M : ℝ) + 1 ≤ 3 * (N : ℝ) := by
      have : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hMN
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      linarith
    have hpow_le : ((M : ℝ) + 1) ^ w.re ≤ 9 * (N : ℝ) ^ w.re := by
      calc ((M : ℝ) + 1) ^ w.re ≤ (3 * (N : ℝ)) ^ w.re :=
            Real.rpow_le_rpow hM1_pos.le hM1_le hw0
        _ = (3 : ℝ) ^ w.re * (N : ℝ) ^ w.re := Real.mul_rpow (by norm_num) hN_pos.le
        _ ≤ 9 * (N : ℝ) ^ w.re := by
            have h3 : (3 : ℝ) ^ w.re ≤ (3 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hw2
            norm_num at h3
            exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hN_pos.le _)
    have hnum : ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ ≤ 18 * (N : ℝ) ^ w.re := by
      refine (norm_sub_le _ _).trans ?_
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM1_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      have hle : (M : ℝ) ^ w.re ≤ ((M : ℝ) + 1) ^ w.re :=
        Real.rpow_le_rpow hM_pos.le (by linarith) hw0
      linarith
    have hsplit : (N : ℝ) ^ w.re * (N : ℝ) = (N : ℝ) ^ (w.re + 1) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    have hinv_le' : 1 / Real.log (((M : ℝ) + 1) / (M : ℝ)) ≤ (M : ℝ) + 1 := by
      rwa [one_div]
    calc ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ /
          (‖w‖ ^ 2 * Real.log (((M : ℝ) + 1) / (M : ℝ)))
        = (‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ / ‖w‖ ^ 2) *
            (1 / Real.log (((M : ℝ) + 1) / (M : ℝ))) := by ring
      _ ≤ (18 * (N : ℝ) ^ w.re / w.im ^ 2) * ((M : ℝ) + 1) := by gcongr
      _ ≤ (18 * (N : ℝ) ^ w.re / w.im ^ 2) * (3 * (N : ℝ)) := by gcongr
      _ = 54 * ((N : ℝ) ^ w.re * (N : ℝ)) / w.im ^ 2 := by ring
      _ = 54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by rw [hsplit]
  rw [logPerronKernel_def]
  have h1 := hterm M₂ (by omega) hM₂
  have h2 := hterm M₁ hNM₁ (by omega)
  have hsub := norm_sub_le
    (((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₂ : ℂ) ^ w) /
      (w ^ 2 * (Real.log (((M₂ : ℝ) + 1) / (M₂ : ℝ)) : ℂ)))
    (((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ w - (M₁ : ℂ) ^ w) /
      (w ^ 2 * (Real.log (((M₁ : ℝ) + 1) / (M₁ : ℝ)) : ℂ)))
  have hsum : 54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 + 54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 =
      108 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by ring
  linarith

/-! ### Section 3: Vertical-Strip Convexity Bound for `riemannZeta` -/

/-- Phragmén--Lindelöf convexity bound on the strip `0 ≤ Re s ≤ 2`, `1 ≤ |Im s|`:
`‖riemannZeta s‖ ≤ C_conv * |s.im| ^ (max 0 ((1 - s.re) / 2) + 1 / 4)`. -/
public theorem exists_norm_riemannZeta_convexity_strip :
    ∃ C_conv : ℝ, 0 < C_conv ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C_conv * |s.im| ^ (max 0 ((1 - s.re) / 2) + 1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀, hhl0⟩ := RiemannZeta.exists_norm_riemannZeta_weyl_hardy_littlewood 0
  obtain ⟨C₁, hC₁, hhl1⟩ := RiemannZeta.exists_norm_riemannZeta_weyl_hardy_littlewood 1
  obtain ⟨Cl₁, hCl₁, hlog₁⟩ := exists_log_add_two_pow_le_rpow (k := 1) (ε := 1 / 4) (by norm_num)
  obtain ⟨Cl₂, hCl₂, hlog₂⟩ := exists_log_add_two_pow_le_rpow (k := 2) (ε := 1 / 12) (by norm_num)
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 1
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  set M₁ : ℝ := max 1 M₀
  set B_edge : ℝ := max (C₀ * Cl₁) (C₁ * Cl₂)
  set C_pl : ℝ := 16 * Real.exp 4 * max M₁ B_edge
  refine ⟨max C_pl (C₁ * Cl₂), by positivity, fun s hs0 hs2 him1 ↦ ?_⟩
  have him_pos : 0 < |s.im| := by linarith
  by_cases hs1 : 1 ≤ s.re
  · have hre1 : 1 - (2 : ℝ) ^ (-(1 : ℤ)) ≤ s.re := by norm_num; linarith
    have hz1 := hhl1 s hre1 him1
    have hlog := hlog₂ |s.im| him1
    norm_num at hz1
    have hmax0 : max 0 ((1 - s.re) / 2) = 0 := max_eq_left (by linarith)
    rw [hmax0, zero_add]
    calc ‖riemannZeta s‖ ≤ C₁ * |s.im| ^ (1 / 6 : ℝ) * (Real.log (|s.im| + 2)) ^ 2 := hz1
      _ ≤ C₁ * |s.im| ^ (1 / 6 : ℝ) * (Cl₂ * |s.im| ^ (1 / 12 : ℝ)) := by gcongr
      _ = (C₁ * Cl₂) * (|s.im| ^ (1 / 6 : ℝ) * |s.im| ^ (1 / 12 : ℝ)) := by ring
      _ = (C₁ * Cl₂) * |s.im| ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add him_pos]; congr 1; norm_num
      _ ≤ max C_pl (C₁ * Cl₂) * |s.im| ^ (1 / 4 : ℝ) := by
          gcongr; exact le_max_right _ _
  · push Not at hs1
    set t : ℝ := s.im
    have ht : 1 ≤ |t| := him1
    have ht_pos : 0 < |t| := him_pos
    set h : ℂ → ℂ := fun w ↦
      Complex.exp ((w - s) ^ 2) * ((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2) *
        riemannZeta₁ w / (w + 2)
    have h_diff_strip : DifferentiableOn ℂ h (Complex.re ⁻¹' Set.Icc 0 1) := by
      intro w hw
      have hw2 : w + 2 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [add_re, re_ofNat, zero_re] at this
        have : 0 ≤ w.re := hw.1
        linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (((((differentiableAt_id.sub_const _).pow 2).cexp).mul
        (((differentiableAt_id.sub_const _).div_const 2).const_cpow (Or.inl (by
          exact Complex.ofReal_ne_zero.mpr (by positivity))))).mul
        (differentiable_riemannZeta₁ w)).div (differentiableAt_id.add_const 2) hw2
    have h_diffCont : DiffContOnCl ℂ h (Complex.re ⁻¹' Set.Ioo 0 1) := by
      have hcl : closure (Complex.re ⁻¹' Set.Ioo 0 1) ⊆ Complex.re ⁻¹' Set.Icc 0 1 :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      exact ⟨h_diff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
        (h_diff_strip.continuousOn).mono hcl⟩
    have hrat_le : ∀ w : ℂ, 0 ≤ w.re → ‖(w - 1) / (w + 2)‖ ≤ 1 := by
      intro w hw
      rw [norm_div, div_le_one (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      nlinarith
    have hpow_t_bd : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
        ‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ = (1 + |t|) ^ ((w.re - 1) / 2) := by
      intro w _ _
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [sub_div]
    have h_growth : ∃ A B : ℝ,
        h =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo 0 1)]
          (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
      refine ⟨1, As, Asymptotics.IsBigO.of_bound (Real.exp 4 * (M₁ + Cs * 2 ^ As)) ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)]
        with w hw_norm hw_mem
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤ Real.exp 4 := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - s.im) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [hsq]
        have hre_diff : (w.re - s.re) ^ 2 ≤ 1 := by nlinarith [hw_mem.1, hw_mem.2]
        nlinarith [sq_nonneg (w.im - s.im)]
      have ht_factor : ‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ ≤ 1 := by
        rw [hpow_t_bd w hw_mem.1.le hw_mem.2.le]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hw_mem.2])
      have hzeta_bd : ‖riemannZeta₁ w / (w + 2)‖ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
        by_cases him_w : |w.im| ≤ 1
        · have hmem : w ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2 :=
            ⟨⟨hw_mem.1.le, hw_mem.2.le⟩, by have := abs_le.mp him_w; constructor <;> linarith⟩
          have hw2 : (1 : ℝ) ≤ ‖w + 2‖ := by
            calc (1 : ℝ) ≤ w.re + 2 := by linarith [hw_mem.1]
              _ ≤ |w.re + 2| := le_abs_self _
              _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
          rw [norm_div]
          have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ w hmem)
          calc ‖riemannZeta₁ w‖ / ‖w + 2‖ ≤ M₀ / 1 :=
                  div_le_div₀ hM0_nn (hM₀ w hmem) zero_lt_one hw2
            _ = M₀ := div_one _
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by
                  have : 0 ≤ Cs * (1 + |w.im|) ^ As := by positivity
                  linarith [le_max_right 1 M₀]
        · push Not at him_w
          have hw1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him_w; linarith
          have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
            rw [riemannZeta_eq_inv_sub_mul hw1]; field_simp [sub_ne_zero.mpr hw1]
          rw [hz1, mul_div_right_comm, norm_mul]
          calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
              ≤ 1 * (Cs * (1 + |w.im|) ^ As) :=
                mul_le_mul (hrat_le w hw_mem.1.le) (hstrip w hw_mem.1.le hw_mem.2.le him_w.le)
                  (norm_nonneg _) zero_le_one
            _ ≤ M₁ + Cs * (1 + |w.im|) ^ As := by linarith [le_max_left 1 M₀]
      have hpow_le_exp : (1 + |w.im|) ^ As ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by
        have h1 : 1 + |w.im| ≤ 2 * ‖w‖ := by linarith [Complex.abs_im_le_norm w]
        have h2 : ‖w‖ ^ As ≤ Real.exp (As * ‖w‖) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log ‖w‖ ≤ ‖w‖ :=
            (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hlog hAs
        calc (1 + |w.im|) ^ As ≤ (2 * ‖w‖) ^ As := Real.rpow_le_rpow (by positivity) h1 hAs
          _ = 2 ^ As * ‖w‖ ^ As := Real.mul_rpow zero_le_two (by linarith)
          _ ≤ 2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
      have hexp_ge1 : 1 ≤ Real.exp (As * ‖w‖ ^ (1 : ℝ)) :=
        Real.one_le_exp (by positivity)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [h]
      rw [mul_div_assoc, norm_mul, norm_mul]
      calc ‖Complex.exp ((w - s) ^ 2)‖ * ‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ *
            ‖riemannZeta₁ w / (w + 2)‖
          ≤ Real.exp 4 * 1 * (M₁ + Cs * (1 + |w.im|) ^ As) := by gcongr
        _ ≤ Real.exp 4 * 1 * (M₁ * Real.exp (As * ‖w‖ ^ (1 : ℝ)) +
            Cs * (2 ^ As * Real.exp (As * ‖w‖ ^ (1 : ℝ)))) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hexp_ge1
        _ = Real.exp 4 * (M₁ + Cs * 2 ^ As) * Real.exp (As * ‖w‖ ^ (1 : ℝ)) := by ring
    have hedge_gen : ∀ w : ℂ, (w.re = 0 ∨ w.re = 1) →
        ‖riemannZeta₁ w / (w + 2)‖ ≤
          max M₁ (B_edge * (1 + |w.im|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ)) := by
      intro w hw_side
      have hw0 : 0 ≤ w.re := by rcases hw_side with h0 | h1 <;> linarith
      have hw1 : w.re ≤ 1 := by rcases hw_side with h0 | h1 <;> linarith
      by_cases him_w : |w.im| ≤ 1
      · have hmem : w ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2 :=
          ⟨⟨hw0, hw1⟩, by have := abs_le.mp him_w; constructor <;> linarith⟩
        have hw2 : (1 : ℝ) ≤ ‖w + 2‖ := by
          calc (1 : ℝ) ≤ w.re + 2 := by linarith
            _ ≤ |w.re + 2| := le_abs_self _
            _ ≤ ‖w + 2‖ := by simpa using Complex.abs_re_le_norm (w + 2)
        rw [norm_div]
        have hM0_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ w hmem)
        calc ‖riemannZeta₁ w‖ / ‖w + 2‖ ≤ M₀ / 1 :=
                div_le_div₀ hM0_nn (hM₀ w hmem) zero_lt_one hw2
          _ = M₀ := div_one _
          _ ≤ M₁ := le_max_right 1 M₀
          _ ≤ _ := le_max_left _ _
      · push Not at him_w
        have hw_ne1 : w ≠ 1 := fun h0 ↦ by rw [h0, one_im, abs_zero] at him_w; linarith
        have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
          rw [riemannZeta_eq_inv_sub_mul hw_ne1]; field_simp [sub_ne_zero.mpr hw_ne1]
        rw [hz1, mul_div_right_comm, norm_mul]
        have hζ_bd : ‖riemannZeta w‖ ≤
            B_edge * (1 + |w.im|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ) := by
          have hw_im_pos : 0 < |w.im| := by linarith
          have h1_le : |w.im| ≤ 1 + |w.im| := by linarith
          rcases hw_side with hw_eq0 | hw_eq1
          · have hz0 := hhl0 w (by norm_num; linarith) him_w.le
            have hlog := hlog₁ |w.im| him_w.le
            norm_num at hz0
            rw [pow_one] at hlog
            have hexp_eq : (1 - w.re) / 2 + 1 / 4 = 3 / 4 := by rw [hw_eq0]; norm_num
            rw [hexp_eq]
            calc ‖riemannZeta w‖ ≤ C₀ * |w.im| ^ (1 / 2 : ℝ) * Real.log (|w.im| + 2) := hz0
              _ ≤ C₀ * |w.im| ^ (1 / 2 : ℝ) * (Cl₁ * |w.im| ^ (1 / 4 : ℝ)) := by gcongr
              _ = (C₀ * Cl₁) * (|w.im| ^ (1 / 2 : ℝ) * |w.im| ^ (1 / 4 : ℝ)) := by ring
              _ = (C₀ * Cl₁) * |w.im| ^ (3 / 4 : ℝ) := by
                  rw [← Real.rpow_add hw_im_pos]; congr 1; norm_num
              _ ≤ B_edge * (1 + |w.im|) ^ (3 / 4 : ℝ) := by
                  have hB : C₀ * Cl₁ ≤ B_edge := le_max_left _ _
                  have hp : |w.im| ^ (3 / 4 : ℝ) ≤ (1 + |w.im|) ^ (3 / 4 : ℝ) :=
                    Real.rpow_le_rpow hw_im_pos.le h1_le (by norm_num)
                  exact mul_le_mul hB hp (Real.rpow_nonneg hw_im_pos.le _) (by positivity)
          · have hz1' := hhl1 w (by norm_num; linarith) him_w.le
            have hlog := hlog₂ |w.im| him_w.le
            norm_num at hz1'
            have hexp_eq : (1 - w.re) / 2 + 1 / 4 = 1 / 4 := by rw [hw_eq1]; norm_num
            rw [hexp_eq]
            calc ‖riemannZeta w‖ ≤ C₁ * |w.im| ^ (1 / 6 : ℝ) * (Real.log (|w.im| + 2)) ^ 2 := hz1'
              _ ≤ C₁ * |w.im| ^ (1 / 6 : ℝ) * (Cl₂ * |w.im| ^ (1 / 12 : ℝ)) := by gcongr
              _ = (C₁ * Cl₂) * (|w.im| ^ (1 / 6 : ℝ) * |w.im| ^ (1 / 12 : ℝ)) := by ring
              _ = (C₁ * Cl₂) * |w.im| ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_add hw_im_pos]; congr 1; norm_num
              _ ≤ B_edge * (1 + |w.im|) ^ (1 / 4 : ℝ) := by
                  have hB : C₁ * Cl₂ ≤ B_edge := le_max_right _ _
                  have hp : |w.im| ^ (1 / 4 : ℝ) ≤ (1 + |w.im|) ^ (1 / 4 : ℝ) :=
                    Real.rpow_le_rpow hw_im_pos.le h1_le (by norm_num)
                  exact mul_le_mul hB hp (Real.rpow_nonneg hw_im_pos.le _) (by positivity)
        calc ‖(w - 1) / (w + 2)‖ * ‖riemannZeta w‖
            ≤ 1 * (B_edge * (1 + |w.im|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ)) :=
              mul_le_mul (hrat_le w hw0) hζ_bd (norm_nonneg _) zero_le_one
          _ = B_edge * (1 + |w.im|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ) := one_mul _
          _ ≤ _ := le_max_right _ _
    set C_edge : ℝ := Real.exp 4 * max M₁ B_edge * (1 + |t|) ^ (1 / 4 : ℝ) * 2
    have h_sides : ∀ w : ℂ, (w.re = 0 ∨ w.re = 1) → ‖h w‖ ≤ C_edge := by
      intro w hw_side
      have hw0 : 0 ≤ w.re := by rcases hw_side with h0 | h1 <;> linarith
      have hw1 : w.re ≤ 1 := by rcases hw_side with h0 | h1 <;> linarith
      have hexp_bd : ‖Complex.exp ((w - s) ^ 2)‖ ≤
          Real.exp 4 * Real.exp (-((w.im - t) ^ 2)) := by
        rw [Complex.norm_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : ((w - s) ^ 2).re = (w.re - s.re) ^ 2 - (w.im - t) ^ 2 := by
          simp [sq, Complex.mul_re, t]
        rw [hsq]
        nlinarith
      have htri_im : |w.im| ≤ |t| + |w.im - t| := by
        calc |w.im| = |t + (w.im - t)| := by ring_nf
          _ ≤ |t| + |w.im - t| := abs_add_le _ _
      have him_split : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
          (1 + |w.im|) ^ p ≤ (1 + |t|) ^ p * (1 + |w.im - t|) := by
        intro p hp0 hp1
        have h1 : 1 + |w.im| ≤ (1 + |t|) * (1 + |w.im - t|) := by
          nlinarith [abs_nonneg t, abs_nonneg (w.im - t)]
        calc (1 + |w.im|) ^ p
            ≤ ((1 + |t|) * (1 + |w.im - t|)) ^ p := Real.rpow_le_rpow (by positivity) h1 hp0
          _ = (1 + |t|) ^ p * (1 + |w.im - t|) ^ p := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (1 + |t|) ^ p * (1 + |w.im - t|) := by
              gcongr
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (w.im - t)])
                hp1).trans_eq (Real.rpow_one _)
      have hgauss_w : Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|) ≤ 2 := by
        set u : ℝ := |w.im - t|
        have hu : 0 ≤ u := abs_nonneg _
        have h1 : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
        have h2 : 1 + u ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
        rw [show (w.im - t) ^ 2 = u ^ 2 by simp [u, sq_abs], Real.exp_neg,
          inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      have hprod_le : ‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ *
          (B_edge * (1 + |w.im|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ)) ≤
          B_edge * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |w.im - t|) := by
        rw [hpow_t_bd w hw0 hw1]
        have hs1 := him_split ((1 - w.re) / 2 + 1 / 4) (by linarith) (by linarith)
        have hcancel : (1 + |t|) ^ ((w.re - 1) / 2) *
            (1 + |t|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ) = (1 + |t|) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        calc (1 + |t|) ^ ((w.re - 1) / 2) *
              (B_edge * (1 + |w.im|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ))
            ≤ (1 + |t|) ^ ((w.re - 1) / 2) *
                (B_edge * ((1 + |t|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ) * (1 + |w.im - t|))) := by
              gcongr
          _ = B_edge * ((1 + |t|) ^ ((w.re - 1) / 2) *
                (1 + |t|) ^ ((1 - w.re) / 2 + 1 / 4 : ℝ)) * (1 + |w.im - t|) := by ring
          _ = B_edge * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |w.im - t|) := by rw [hcancel]
      have hM1_le : ‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ * M₁ ≤
          M₁ * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |w.im - t|) := by
        rw [hpow_t_bd w hw0 hw1]
        have ht_le1 : (1 + |t|) ^ ((w.re - 1) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have ht_ge1 : 1 ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
          Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
        have hw_ge1 : 1 ≤ 1 + |w.im - t| := by linarith [abs_nonneg (w.im - t)]
        calc (1 + |t|) ^ ((w.re - 1) / 2) * M₁ ≤ 1 * M₁ :=
              mul_le_mul_of_nonneg_right ht_le1 (by positivity)
          _ = M₁ * 1 * 1 := by ring
          _ ≤ M₁ * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |w.im - t|) := by gcongr
      have hmax_bd : ‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ *
          ‖riemannZeta₁ w / (w + 2)‖ ≤
          max M₁ B_edge * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |w.im - t|) := by
        have h1 := mul_le_mul_of_nonneg_left (hedge_gen w hw_side)
          (norm_nonneg (((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)))
        rw [mul_max_of_nonneg _ _ (norm_nonneg _)] at h1
        refine h1.trans (max_le ?_ ?_)
        · refine hM1_le.trans ?_; gcongr; exact le_max_left _ _
        · refine hprod_le.trans ?_; gcongr; exact le_max_right _ _
      dsimp only [h]
      rw [mul_div_assoc, norm_mul, norm_mul, mul_assoc ‖Complex.exp ((w - s) ^ 2)‖]
      calc ‖Complex.exp ((w - s) ^ 2)‖ *
            (‖((1 + |t| : ℝ) : ℂ) ^ ((w - 1) / 2)‖ * ‖riemannZeta₁ w / (w + 2)‖)
          ≤ (Real.exp 4 * Real.exp (-((w.im - t) ^ 2))) *
              (max M₁ B_edge * (1 + |t|) ^ (1 / 4 : ℝ) * (1 + |w.im - t|)) := by gcongr
        _ = Real.exp 4 * max M₁ B_edge * (1 + |t|) ^ (1 / 4 : ℝ) *
              (Real.exp (-((w.im - t) ^ 2)) * (1 + |w.im - t|)) := by ring
        _ ≤ C_edge := by dsimp only [C_edge]; gcongr
    have h_mid := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
      (by norm_num : (0 : ℝ) < 1) h_diffCont h_growth
      (fun w hw ↦ h_sides w (Or.inl hw)) (fun w hw ↦ h_sides w (Or.inr hw))
      (z := s) ⟨hs0, hs1.le⟩
    have hs_ne1 : s ≠ 1 := fun h0 ↦ by
      have : t = 0 := by simp [t, h0]
      rw [this, abs_zero] at ht; linarith
    have hz1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs_ne1]; field_simp [sub_ne_zero.mpr hs_ne1]
    have hrat_ge : (1 / 4 : ℝ) ≤ ‖(s - 1) / (s + 2)‖ := by
      rw [norm_div, div_le_div_iff₀ (by norm_num) (by
        rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this; linarith)]
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, re_ofNat, add_im, im_ofNat,
        add_zero]
      have ht_sq : 1 ≤ s.im ^ 2 := by
        have h2 : 1 ≤ |s.im| ^ 2 := one_le_pow₀ him1
        rwa [sq_abs] at h2
      nlinarith
    have heq_hs : h s = ((1 + |t| : ℝ) : ℂ) ^ ((s - 1) / 2) *
        ((s - 1) / (s + 2)) * riemannZeta s := by
      dsimp only [h]; rw [sub_self, sq, mul_zero, Complex.exp_zero, one_mul, hz1]; ring
    rw [heq_hs, norm_mul, norm_mul, hpow_t_bd s hs0 hs1.le, mul_assoc] at h_mid
    have hζs_le : ‖riemannZeta s‖ ≤
        4 * C_edge * (1 + |t|) ^ ((1 - s.re) / 2 : ℝ) := by
      have h1 := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hrat_ge (norm_nonneg _))
        (Real.rpow_nonneg (by positivity) _)).trans h_mid
      have hcancel : (1 + |t|) ^ ((1 - s.re) / 2 : ℝ) * (1 + |t|) ^ ((s.re - 1) / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (by positivity),
          show (1 - s.re) / 2 + (s.re - 1) / 2 = 0 by ring, Real.rpow_zero]
      have h2 : (1 + |t|) ^ ((1 - s.re) / 2 : ℝ) *
          ((1 + |t|) ^ ((s.re - 1) / 2 : ℝ) * (1 / 4 * ‖riemannZeta s‖)) ≤
          (1 + |t|) ^ ((1 - s.re) / 2 : ℝ) * C_edge :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
      have h3 : (1 + |t|) ^ ((1 - s.re) / 2 : ℝ) *
          ((1 + |t|) ^ ((s.re - 1) / 2 : ℝ) * (1 / 4 * ‖riemannZeta s‖)) =
          1 / 4 * ‖riemannZeta s‖ := by
        calc _ = ((1 + |t|) ^ ((1 - s.re) / 2 : ℝ) * (1 + |t|) ^ ((s.re - 1) / 2 : ℝ)) *
                (1 / 4 * ‖riemannZeta s‖) := by ring
          _ = 1 / 4 * ‖riemannZeta s‖ := by rw [hcancel, one_mul]
      linarith
    have hmax_eq : max 0 ((1 - s.re) / 2) = (1 - s.re) / 2 := max_eq_right (by linarith)
    rw [hmax_eq]
    have h1t_le : 1 + |t| ≤ 2 * |t| := by linarith
    have hp_nn : 0 ≤ (1 - s.re) / 2 + 1 / 4 := by linarith
    have hp_le : (1 - s.re) / 2 + 1 / 4 ≤ 1 := by linarith
    have h2_pow : (2 : ℝ) ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hp_le
    calc ‖riemannZeta s‖ ≤ 4 * C_edge * (1 + |t|) ^ ((1 - s.re) / 2 : ℝ) := hζs_le
      _ = 4 * (Real.exp 4 * max M₁ B_edge * 2) *
            ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ ((1 - s.re) / 2 : ℝ)) := by
          dsimp only [C_edge]; ring
      _ = 4 * (Real.exp 4 * max M₁ B_edge * 2) *
            (1 + |t|) ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
      _ ≤ 4 * (Real.exp 4 * max M₁ B_edge * 2) *
            (2 * |t|) ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) := by gcongr
      _ = 4 * (Real.exp 4 * max M₁ B_edge * 2) *
            (2 : ℝ) ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) * |t| ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) := by
          rw [Real.mul_rpow zero_le_two ht_pos.le]; ring
      _ ≤ 4 * (Real.exp 4 * max M₁ B_edge * 2) * (2 : ℝ) ^ (1 : ℝ) *
            |t| ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) := by gcongr
      _ = C_pl * |t| ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) := by
          dsimp only [C_pl]; rw [Real.rpow_one]; ring
      _ ≤ max C_pl (C₁ * Cl₂) * |t| ^ ((1 - s.re) / 2 + 1 / 4 : ℝ) := by
          gcongr; exact le_max_left _ _

end Papers.arxiv_2310_04544
