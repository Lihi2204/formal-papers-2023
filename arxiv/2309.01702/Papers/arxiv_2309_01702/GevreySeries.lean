module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments
public import Papers.arxiv_2309_01702.SpacetimeDeriv

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Gevrey Formal Power Series and Stability under Moment Differentiation

This module formalizes Section 3 (Definition 3.1, analyticity at order `σ = 0`, Gevrey
filtration, Proposition 3.4, Proposition 3.5, and Corollary 3.6) of Remy–Suwińska
(`arXiv:2309.01702`).

## Main declarations

* `IsGevreyOrder`, `isGevreyOrder_def`, `isGevreyOrder_nonneg`,
  `isGevreyOrder_iff_momentTimeCoeff`: formal power series of Gevrey order `σ ≥ 0` on a
  polydisc (`Definition 3.1`).
* `isGevreyOrder_zero_of_analytic`, `exists_analytic_of_isGevreyOrder_zero`: identification of
  `0`-Gevrey formal power series with convergent analytic functions near the origin (`L329`).
* `IsGevreyOrder.mono`: filtration of Gevrey spaces with respect to `σ ≤ σ'` (`L332–336`).
* `gevreySubalgebra`, `mem_gevreySubalgebra_iff`, `IsGevreyOrder.derivative`,
  `IsGevreyOrder.powerSeriesPartialDeriv`: `ℂ`-differential subalgebra structure under `∂_t` and
  `∂_{x_d}` (`Proposition 3.4`).
* `IsGevreyOrder.iterate_momentDerivT`, `IsGevreyOrder.exists_shrunk_mvMomentDerivMulti`:
  stability of Gevrey order under general time and shrunk-radius spatial moment derivatives
  (`Proposition 3.5`).
* `IsGevreyOrder.powerSeriesMomentDerivMulti`,
  `IsGevreyOrder.iterate_momentDerivT_powerSeriesMomentDerivMulti`: radius-preserving stability
  under regular moment derivatives (`Corollary 3.6`).

## Source correspondence

In `nonlinear_moment_PDE_V11.tex`:
* Section 3, Definition 3.1 (lines 314–327): `IsGevreyOrder`,
  `isGevreyOrder_def`, `isGevreyOrder_nonneg`.
* Section 3, analyticity and filtration (lines 329–336): `isGevreyOrder_zero_of_analytic`,
  `exists_analytic_of_isGevreyOrder_zero`, `IsGevreyOrder.mono`.
* Section 3, Proposition 3.4 (lines 340–342):
  `gevreySubalgebra`, `IsGevreyOrder.derivative`, `IsGevreyOrder.powerSeriesPartialDeriv`.
* Section 3, Proposition 3.5 (lines 346–356):
  `IsGevreyOrder.iterate_momentDerivT`, `IsGevreyOrder.exists_shrunk_mvMomentDerivMulti`.
* Section 3, Corollary 3.6 (lines 360–362):
  `IsGevreyOrder.powerSeriesMomentDerivMulti`,
  `IsGevreyOrder.iterate_momentDerivT_powerSeriesMomentDerivMulti`.
* Section 6.1 (lines 1011–1012): `isGevreyOrder_iff_momentTimeCoeff`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

/-! ### Auxiliary Gamma, Growth, and Polydisc Series Estimates -/

section Helpers

private lemma gamma_le_exp_two_mul_gamma_of_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.Gamma x ≤ Real.exp 2 * Real.Gamma y := by
  have hy : 1 ≤ y := hx.trans hxy
  have hy_pos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
  by_cases hx2 : 2 ≤ x
  · exact (Real.Gamma_strictMonoOn_Ici.monotoneOn hx2 (hx2.trans hxy) hxy).trans
      (le_mul_of_one_le_left hy_pos.le (Real.one_le_exp (by norm_num)))
  · push Not at hx2
    have hx_le1 : Real.Gamma x ≤ 1 := by
      have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr zero_lt_two)
        (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1) (by ring : (2 - x) + (x - 1) = 1)
      have hx_comb : (2 - x) • (1 : ℝ) + (x - 1) • (2 : ℝ) = x := by simp [smul_eq_mul]; ring
      rw [hx_comb, Real.Gamma_one, Real.Gamma_two] at hconv
      simp only [smul_eq_mul, mul_one] at hconv; linarith
    by_cases hy2 : 2 ≤ y
    · have hgy : 1 ≤ Real.Gamma y :=
        Real.Gamma_two ▸ Real.Gamma_strictMonoOn_Ici.monotoneOn (le_refl 2) hy2 hy2
      exact (hx_le1.trans hgy).trans
        (le_mul_of_one_le_left hy_pos.le (Real.one_le_exp (by norm_num)))
    · push Not at hy2
      have hpi : 1 ≤ Real.sqrt (2 * Real.pi) :=
        Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
      have hlo : Real.exp (-2) ≤ Real.Gamma y :=
        calc Real.exp (-2) = 1 * 1 * Real.exp (-2) := by ring
          _ ≤ Real.sqrt (2 * Real.pi) * y ^ (y - 1 / 2) * Real.exp (-y) :=
              mul_le_mul (mul_le_mul hpi (Real.one_le_rpow hy (by linarith)) zero_le_one
                (by positivity)) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (by positivity)
          _ ≤ Real.Gamma y := Real.stirling_le_Gamma_of_one_le hy
      calc Real.Gamma x ≤ 1 := hx_le1
        _ = Real.exp 2 * Real.exp (-2) := by
            rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos 2).ne']
        _ ≤ Real.exp 2 * Real.Gamma y := mul_le_mul_of_nonneg_left hlo (Real.exp_pos 2).le

private lemma gamma_one_add_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.Gamma (1 + x) * Real.Gamma (1 + y) ≤ Real.Gamma (1 + x + y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos; · simp
  rcases eq_or_lt_of_le hy with rfl | hy_pos; · simp
  have hxy_pos : 0 < x + y := add_pos hx_pos hy_pos
  let a : ℝ := x / (x + y)
  let b : ℝ := y / (x + y)
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, div_self hxy_pos.ne']
  have hconv1 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith : 0 < 1 + x + y)) (div_nonneg hy_pos.le hxy_pos.le)
    (div_nonneg hx_pos.le hxy_pos.le) (by linarith : b + a = 1)
  have hconv2 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith : 0 < 1 + x + y)) (div_nonneg hx_pos.le hxy_pos.le)
    (div_nonneg hy_pos.le hxy_pos.le) hab
  simp only [Function.comp_apply, Real.Gamma_one, Real.log_one, smul_eq_mul, mul_zero,
    zero_add] at hconv1 hconv2
  rw [show b * 1 + a * (1 + x + y) = 1 + x by dsimp only [a, b]; field_simp [hxy_pos.ne']; ring]
    at hconv1
  rw [show a * 1 + b * (1 + x + y) = 1 + y by dsimp only [a, b]; field_simp [hxy_pos.ne']; ring]
    at hconv2
  have hxG : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hyG : 0 < Real.Gamma (1 + y) := Real.Gamma_pos_of_pos (by linarith)
  have hsum : Real.log (Real.Gamma (1 + x) * Real.Gamma (1 + y)) ≤
      Real.log (Real.Gamma (1 + x + y)) := by
    rw [Real.log_mul hxG.ne' hyG.ne']
    calc Real.log (Real.Gamma (1 + x)) + Real.log (Real.Gamma (1 + y))
        ≤ (a + b) * Real.log (Real.Gamma (1 + x + y)) := by linarith
      _ = Real.log (Real.Gamma (1 + x + y)) := by rw [hab, one_mul]
  exact (Real.log_le_log_iff (mul_pos hxG hyG) (Real.Gamma_pos_of_pos (by linarith))).mp hsum

private lemma add_one_le_two_pow (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
  have h := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) j
  norm_num at h; linarith

private lemma gamma_shift_ratio_le {σ : ℝ} (hσ : 0 ≤ σ) (i₀ : ℕ) :
    ∃ L ≥ 1, ∀ j : ℕ,
      Real.Gamma (1 + σ * ((j + i₀ : ℕ) : ℝ)) / Real.Gamma (1 + σ * (j : ℝ)) ≤ L ^ (j + i₀) := by
  rcases eq_or_ne i₀ 0 with rfl | hi₀
  · exact ⟨1, le_rfl, fun j ↦ by
      simp [div_self (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + σ * (j : ℝ))).ne']⟩
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · exact ⟨1, le_rfl, fun j ↦ by simp⟩
  obtain ⟨G, hG_pos, hG⟩ := Real.exists_shiftedGammaRatio_le_mul_rpow
    (a := 1 + σ * (i₀ : ℝ)) (b := 1) zero_lt_one
    (by linarith [mul_pos hσ_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi₀))])
  let M : ℕ := ⌊σ⌋₊ + 1
  let L : ℝ := max 1 G * (1 + σ) ^ (M * i₀)
  have hG1 : 1 ≤ max 1 G := le_max_left 1 G
  refine ⟨L, one_le_mul_of_one_le_of_one_le hG1 (one_le_pow₀ (by linarith)), fun j ↦ ?_⟩
  have hratio : Real.Gamma (1 + σ * ((j + i₀ : ℕ) : ℝ)) / Real.Gamma (1 + σ * (j : ℝ)) =
      Real.shiftedGammaRatio (1 + σ * (i₀ : ℝ)) 1 (σ * (j : ℝ)) := by
    rw [Real.shiftedGammaRatio_def]; congr 2; push_cast; ring
  have hbd : Real.shiftedGammaRatio (1 + σ * (i₀ : ℝ)) 1 (σ * (j : ℝ)) ≤
      G * (σ * (j : ℝ) + 1) ^ (σ * (i₀ : ℝ)) := by
    have h := hG (σ * (j : ℝ)) (by positivity); rwa [add_sub_cancel_left] at h
  have hσM : σ ≤ (M : ℝ) := by dsimp only [M]; push_cast; exact (Nat.lt_floor_add_one σ).le
  have hbase1 : 1 ≤ σ * (j : ℝ) + 1 := by
    linarith [mul_nonneg hσ_pos.le (Nat.cast_nonneg (α := ℝ) j)]
  have hpoly : (σ * (j : ℝ) + 1) ^ (σ * (i₀ : ℝ)) ≤ ((1 + σ) ^ (M * i₀)) ^ (j + i₀) := by
    have h1 : (σ * (j : ℝ) + 1) ^ (σ * (i₀ : ℝ)) ≤ (σ * (j : ℝ) + 1) ^ (M * i₀) := by
      rw [← Real.rpow_natCast (σ * (j : ℝ) + 1) (M * i₀)]
      exact Real.rpow_le_rpow_of_exponent_le hbase1
        (by push_cast; exact mul_le_mul_of_nonneg_right hσM (Nat.cast_nonneg i₀))
    have h2 : σ * (j : ℝ) + 1 ≤ (1 + σ) ^ j := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ σ) j; linarith
    calc (σ * (j : ℝ) + 1) ^ (σ * (i₀ : ℝ))
        ≤ ((1 + σ) ^ j) ^ (M * i₀) := h1.trans (pow_le_pow_left₀ (by positivity) h2 _)
      _ = ((1 + σ) ^ (M * i₀)) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((1 + σ) ^ (M * i₀)) ^ (j + i₀) :=
          pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (Nat.le_add_right j i₀)
  rw [hratio]
  calc Real.shiftedGammaRatio (1 + σ * (i₀ : ℝ)) 1 (σ * (j : ℝ))
      ≤ G * (σ * (j : ℝ) + 1) ^ (σ * (i₀ : ℝ)) := hbd
    _ ≤ (max 1 G) ^ (j + i₀) * ((1 + σ) ^ (M * i₀)) ^ (j + i₀) :=
        mul_le_mul ((le_max_right 1 G).trans (le_self_pow₀ hG1 (by omega))) hpoly
          (by positivity) (by positivity)
    _ = L ^ (j + i₀) := by dsimp only [L]; rw [mul_pow]

private lemma exists_geom_bound_momentSeq_ratio {s : ℝ} {m : ℂ → ℂ}
    (hm : IsMomentFunction s m) (q : ℕ) :
    ∃ L ≥ 1, ∀ j : ℕ, momentSeq m (j + q) / momentSeq m j ≤ L ^ (j + q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨1, le_rfl, fun j ↦ by simp [div_self (hm.momentSeq_ne_zero j)]⟩
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have hs_pos : 0 < s := hm.s_pos
  obtain ⟨c₀, hc₀, C₀, hC₀, a₀, ha₀, A₀, hA₀, hG⟩ := hm.exists_gamma_bounds
  obtain ⟨L_G, hL_G1, hL_G⟩ := gamma_shift_ratio_le hs_pos.le q
  let C_pre : ℝ := max 1 (C₀ / c₀)
  let L : ℝ := C_pre * max 1 A₀ * max 1 a₀⁻¹ * L_G
  have hC_pre1 : 1 ≤ C_pre := le_max_left 1 _
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC_pre1 (le_max_left 1 _)) (le_max_left 1 _)) hL_G1
  refine ⟨L, hL1, fun j ↦ ?_⟩
  have hG_j_pos : 0 < Real.Gamma (1 + s * (j : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hdiv : momentSeq m (j + q) / momentSeq m j ≤ (C₀ / c₀) * A₀ ^ (j + q) * (a₀ ^ j)⁻¹ *
      (Real.Gamma (1 + s * ((j + q : ℕ) : ℝ)) / Real.Gamma (1 + s * (j : ℝ))) := by
    have h1 := div_le_div₀ (by positivity) (hG (j + q)).2
      (by positivity : 0 < c₀ * a₀ ^ j * Real.Gamma (1 + s * (j : ℝ))) (hG j).1
    have hrearr : (C₀ * A₀ ^ (j + q) * Real.Gamma (1 + s * ((j + q : ℕ) : ℝ))) /
        (c₀ * a₀ ^ j * Real.Gamma (1 + s * (j : ℝ))) = (C₀ / c₀) * A₀ ^ (j + q) * (a₀ ^ j)⁻¹ *
        (Real.Gamma (1 + s * ((j + q : ℕ) : ℝ)) / Real.Gamma (1 + s * (j : ℝ))) := by
      field_simp [hc₀.ne', pow_ne_zero j ha₀.ne', hG_j_pos.ne']
    exact hrearr ▸ h1
  have hC_pow : C₀ / c₀ ≤ C_pre ^ (j + q) :=
    (le_max_right 1 _).trans (le_self_pow₀ hC_pre1 (by omega))
  have hA_pow : A₀ ^ (j + q) ≤ (max 1 A₀) ^ (j + q) :=
    pow_le_pow_left₀ hA₀.le (le_max_right 1 A₀) (j + q)
  have ha_pow : (a₀ ^ j)⁻¹ ≤ (max 1 a₀⁻¹) ^ (j + q) := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr ha₀.le) (le_max_right 1 a₀⁻¹) j).trans
      (pow_le_pow_right₀ (le_max_left 1 a₀⁻¹) (Nat.le_add_right j q))
  calc momentSeq m (j + q) / momentSeq m j
      ≤ (C₀ / c₀) * A₀ ^ (j + q) * (a₀ ^ j)⁻¹ *
          (Real.Gamma (1 + s * ((j + q : ℕ) : ℝ)) / Real.Gamma (1 + s * (j : ℝ))) := hdiv
    _ ≤ C_pre ^ (j + q) * (max 1 A₀) ^ (j + q) * (max 1 a₀⁻¹) ^ (j + q) * L_G ^ (j + q) := by
        gcongr; exact hL_G j
    _ = L ^ (j + q) := by dsimp only [L]; simp only [mul_pow]

private lemma exists_poly_geom_bound {D : ℕ} (q : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ B > 0, ∀ j : ℕ, ((j : ℝ) + (q : ℝ) + 1) ^ D * θ ^ j ≤ B := by
  rcases eq_or_ne θ 0 with rfl | hθ_ne
  · refine ⟨((q : ℝ) + 1) ^ D, by positivity, fun j ↦ ?_⟩
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [zero_pow hj, mul_zero]; positivity
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ_ne)
    obtain ⟨B₀, hB₀⟩ := ((tendsto_pow_const_mul_const_pow_of_lt_one D hθ0 hθ1).comp
      (tendsto_add_atTop_nat 1)).bddAbove_range
    let C : ℝ := ((q : ℝ) + 1) ^ D * θ⁻¹
    refine ⟨max 1 (C * max 0 B₀), by positivity, fun j ↦ ?_⟩
    have hj_step : ((j : ℝ) + (q : ℝ) + 1) ^ D ≤ ((q : ℝ) + 1) ^ D * ((j : ℝ) + 1) ^ D := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) q]) D
    have hpow_j : ((j : ℝ) + 1) ^ D * θ ^ j =
        (((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1)) * θ⁻¹ := by
      push_cast; rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hθ_pos.ne']
    calc ((j : ℝ) + (q : ℝ) + 1) ^ D * θ ^ j
        ≤ C * (((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1)) := by
          calc ((j : ℝ) + (q : ℝ) + 1) ^ D * θ ^ j
              ≤ (((q : ℝ) + 1) ^ D * ((j : ℝ) + 1) ^ D) * θ ^ j :=
                mul_le_mul_of_nonneg_right hj_step (pow_nonneg hθ0 j)
            _ = C * (((j + 1 : ℕ) : ℝ) ^ D * θ ^ (j + 1)) := by
                dsimp only [C]; rw [mul_assoc, hpow_j]; ring
      _ ≤ max 1 (C * max 0 B₀) := (mul_le_mul_of_nonneg_left
          ((hB₀ ⟨j, rfl⟩).trans (le_max_right 0 B₀)) (by positivity)).trans (le_max_right 1 _)

private lemma momentSeq_add_div_poly_le {s : ℝ} {m : ℂ → ℂ} (hm : IsRegularMomentFunction s m)
    {C_d : ℝ} (hC_pos : 0 < C_d)
    (hC_le : ∀ j, momentSeq m (j + 1) / momentSeq m j ≤ C_d * ((j : ℝ) + 1) ^ s) (q k : ℕ) :
    momentSeq m (k + q) / momentSeq m k ≤
      C_d ^ q * ((k : ℝ) + (q : ℝ) + 1) ^ ((⌊s⌋₊ + 1) * q) := by
  refine (momentSeq_add_div_le hm.isMoment hC_le k q).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hC_pos.le _))
  have hprod_le : (∏ i ∈ Finset.range q, ((k : ℝ) + (i : ℝ) + 1) ^ s) ≤
      ∏ _i ∈ Finset.range q, ((k : ℝ) + (q : ℝ) + 1) ^ (⌊s⌋₊ + 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hi_le : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hbase1 : 1 ≤ (k : ℝ) + (i : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) i]
    have hs_le : s ≤ ((⌊s⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one s).le
    exact ((Real.rpow_le_rpow_of_exponent_le hbase1 hs_le).trans_eq
      (Real.rpow_natCast _ _)).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  rw [Finset.prod_const, Finset.card_range] at hprod_le
  simpa only [pow_mul] using hprod_le

private lemma norm_taylorCoeff_le_of_uniform {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    {r₀ R M : ℝ} (hR : 0 < R) (hRr₀ : R < r₀) (hRρ : R < minRadius ρ)
    (f : HolomorphicPolydisc ρ)
    (hf : ∀ x ∈ uniformPolydisc N r₀, ‖HolomorphicOn.extend f x‖ ≤ M) (α : Fin N → ℕ) :
    ‖taylorCoeff f α‖ ≤ M * ∏ _d : Fin N, R⁻¹ ^ α _d :=
  norm_taylorCoeff_le (fun _ ↦ hR) (fun d ↦ hRρ.trans_le (minRadius_le ρ d)) f
    (fun ζ hζ ↦ hf ζ (mem_uniformPolydisc_iff.mpr fun d ↦ by
      rw [mem_sphere_zero_iff_norm.mp (hζ d trivial)]; exact hRr₀)) α

private lemma norm_smul_le_of_bound {M : ℕ} {R : Fin M → ℝ} (hR : ∀ d, 0 < R d)
    {v : (Fin M → ℕ) → ℂ} {B : ℝ} (hv : ∀ α : Fin M → ℕ, ‖v α‖ ≤ B * ∏ d, (R d)⁻¹ ^ α d)
    (α : Fin M → ℕ) :
    ‖(∏ d, (R d : ℂ) ^ α d) • v α‖ ≤ B := by
  have hnorm (d : Fin M) : ‖(R d : ℂ)‖ = R d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hR d).le]
  rw [norm_smul, norm_prod]; simp_rw [norm_pow, hnorm]
  calc (∏ d, R d ^ α d) * ‖v α‖
      ≤ (∏ d, R d ^ α d) * (B * ∏ d, (R d)⁻¹ ^ α d) :=
        mul_le_mul_of_nonneg_left (hv α) (Finset.prod_nonneg fun d _ ↦ pow_nonneg (hR d).le _)
    _ = B * ∏ d, (R d * (R d)⁻¹) ^ α d := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun d _ ↦ (mul_pow _ _ _).symm
    _ = B := by simp [fun d ↦ mul_inv_cancel₀ (hR d).ne']

private lemma holomorphicPolydiscOfBound_diff {M : ℕ} {R : Fin M → ℝ}
    (hR : ∀ d, 0 < R d) (v : (Fin M → ℕ) → ℂ) {B : ℝ}
    (hv : ∀ α : Fin M → ℕ, ‖v α‖ ≤ B * ∏ d, (R d)⁻¹ ^ α d) :
    DifferentiableOn ℂ (fun z : Fin M → ℂ ↦ ∑' α : Fin M → ℕ, (∏ d, z d ^ α d) * v α)
      (polydisc R) := by
  have hd := Complex.differentiableOn_monomial_tsum_of_norm_smul_le
    (norm_smul_le_of_bound hR hv)
  have hcongr : (fun y : Fin M → ℂ ↦ ∑' α : Fin M → ℕ, (∏ d, y d ^ α d) • v α) =
      fun y : Fin M → ℂ ↦ ∑' α : Fin M → ℕ, (∏ d, y d ^ α d) * v α := by
    ext y; simp [smul_eq_mul]
  have hball : (Set.univ.pi fun d ↦ ball (0 : ℂ) ‖(R d : ℂ)‖) = (polydisc R : Set _) := by
    rw [coe_polydisc]; congr 1; ext d
    rw [Complex.norm_real, Real.norm_of_nonneg (hR d).le]
  rwa [hcongr, hball] at hd

private noncomputable def holomorphicPolydiscOfBound {M : ℕ} {R : Fin M → ℝ}
    (hR : ∀ d, 0 < R d) (v : (Fin M → ℕ) → ℂ) {B : ℝ}
    (hv : ∀ α : Fin M → ℕ, ‖v α‖ ≤ B * ∏ d, (R d)⁻¹ ^ α d) :
    HolomorphicPolydisc R :=
  HolomorphicOn.of (polydisc R) _ (holomorphicPolydiscOfBound_diff hR v hv)

private lemma taylorCoeff_holomorphicPolydiscOfBound {M : ℕ} {R : Fin M → ℝ}
    (hR : ∀ d, 0 < R d) (v : (Fin M → ℕ) → ℂ) {B : ℝ}
    (hv : ∀ α : Fin M → ℕ, ‖v α‖ ≤ B * ∏ d, (R d)⁻¹ ^ α d) (α : Fin M → ℕ) :
    taylorCoeff (holomorphicPolydiscOfBound hR v hv) α = v α := by
  have hEq : v = taylorCoeff (holomorphicPolydiscOfBound hR v hv) := by
    refine eq_taylorCoeff_of_hasSum hR _ fun z hz ↦ ?_
    have hz_w : ∀ d, ‖z d‖ < ‖(R d : ℂ)‖ := fun d ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hR d).le]; exact mem_polydisc_iff.mp hz d
    have hsum := (Complex.summable_norm_monomial_of_norm_smul_le
      (norm_smul_le_of_bound hR hv) hz_w).of_norm.hasSum
    rw [holomorphicPolydiscOfBound, HolomorphicOn.extend_of_mem _ _ hz]
    simpa only [smul_eq_mul] using hsum
  exact (congrFun hEq α).symm

private lemma norm_extend_le_of_taylorCoeff_le {N : ℕ} {ρ : Fin N → ℝ}
    (f : HolomorphicPolydisc ρ) {B : ℝ} {q : Fin N → ℝ} (hq : ∀ d, 0 ≤ q d)
    {r' : ℝ} (hr' : 0 ≤ r') (hqr' : ∀ d, r' * q d < 1)
    (htc : ∀ α : Fin N → ℕ, ‖taylorCoeff f α‖ ≤ B * ∏ d, q d ^ α d)
    {x : Fin N → ℂ} (hx_poly : x ∈ polydisc ρ) (hx_norm : ∀ d, ‖x d‖ < r') :
    ‖HolomorphicOn.extend f x‖ ≤ B * ∏ d : Fin N, (1 - r' * q d)⁻¹ := by
  have hnorm_sum := summable_norm_taylorCoeff f hx_poly
  have hdom := (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun d ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg hr' (hq d))]; exact hqr' d).mul_left B
  have hterm_bd (α : Fin N → ℕ) :
      ‖(∏ d, x d ^ α d) * taylorCoeff f α‖ ≤ B * ∏ d, (r' * q d) ^ α d := by
    rw [norm_mul, norm_prod]; simp_rw [norm_pow]
    have hxp : (∏ d, ‖x d‖ ^ α d) ≤ ∏ d, r' ^ α d := Finset.prod_le_prod₀ (fun _ _ ↦ by
      positivity) fun d _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_norm d).le _
    calc (∏ d, ‖x d‖ ^ α d) * ‖taylorCoeff f α‖
        ≤ (∏ d, r' ^ α d) * (B * ∏ d, q d ^ α d) :=
          mul_le_mul hxp (htc α) (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr' _)
      _ = B * ∏ d, (r' * q d) ^ α d := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 1; exact Finset.prod_congr rfl fun d _ ↦ (mul_pow _ _ _).symm
  calc ‖HolomorphicOn.extend f x‖
      = ‖∑' α : Fin N → ℕ, (∏ d, x d ^ α d) * taylorCoeff f α‖ := by
        rw [(hasSum_taylorCoeff f hx_poly).tsum_eq]
    _ ≤ ∑' α : Fin N → ℕ, ‖(∏ d, x d ^ α d) * taylorCoeff f α‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ B * ∏ d : Fin N, (1 - r' * q d)⁻¹ := by
        rw [← hdom.tsum_eq]; exact hnorm_sum.tsum_le_tsum hterm_bd hdom.summable

end Helpers

/-! ### Definition 3.1: Gevrey Formal Power Series -/

section GevreyDefinition

/-- **Definition 3.1**: A formal power series
`u ∈ 𝒪(D_{ρ₁,…,ρ_N})[[t]]` is *Gevrey of order `σ ≥ 0`* (`σ`-Gevrey) if there exist a radius
`0 < r < min_d ρ_d` and constants `C, K > 0` such that
`‖u_{j,*}(x)‖ ≤ C K^j Γ(1 + σ j)` for all `j : ℕ` and `x ∈ D_{r,…,r}`. -/
def IsGevreyOrder {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} (σ : ℝ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) : Prop :=
  0 ≤ σ ∧ ∃ r : ℝ, 0 < r ∧ r < minRadius ρ ∧ ∃ C > 0, ∃ K > 0,
    ∀ (j : ℕ), ∀ x ∈ uniformPolydisc N r,
      ‖HolomorphicOn.extend (PowerSeries.coeff j u) x‖ ≤
        C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))

/-- Definitional unfolding of `IsGevreyOrder`. -/
theorem isGevreyOrder_def {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} (σ : ℝ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    IsGevreyOrder σ u ↔
      0 ≤ σ ∧ ∃ r : ℝ, 0 < r ∧ r < minRadius ρ ∧ ∃ C > 0, ∃ K > 0,
        ∀ (j : ℕ), ∀ x ∈ uniformPolydisc N r,
          ‖HolomorphicOn.extend (PowerSeries.coeff j u) x‖ ≤
            C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
  rw [IsGevreyOrder]

/-- Any `σ`-Gevrey series has `0 ≤ σ`. -/
theorem isGevreyOrder_nonneg {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) : 0 ≤ σ :=
  hu.1

/-- Equivalence between `IsGevreyOrder σ u` and the `m₀`-moment coefficient bound
`‖extend (momentTimeCoeff m₀ u j) x‖ ≤ C * K^j * m₀(j) * Γ(1 + σ j)` (`L1011–1012`). -/
theorem isGevreyOrder_iff_momentTimeCoeff {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (σ : ℝ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    IsGevreyOrder σ u ↔
      0 ≤ σ ∧ ∃ r : ℝ, 0 < r ∧ r < minRadius ρ ∧ ∃ C > 0, ∃ K > 0,
        ∀ (j : ℕ), ∀ x ∈ uniformPolydisc N r,
          ‖HolomorphicOn.extend (momentTimeCoeff m₀ u j) x‖ ≤
            C * K ^ j * momentSeq m₀ j * Real.Gamma (1 + σ * (j : ℝ)) := by
  rw [isGevreyOrder_def]
  refine and_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
    and_congr_right fun hr ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
      exists_congr fun K ↦ and_congr_right fun _ ↦
        forall₂_congr fun j x ↦ forall_congr' fun hx ↦ ?_
  have hmj_pos : 0 < momentSeq m₀ j := hm₀.momentSeq_pos j
  rw [momentTimeCoeff_def, HolomorphicOn.extend_smul _ _ (uniformPolydisc_le_polydisc hr.le hx),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hmj_pos.le,
    show C * K ^ j * momentSeq m₀ j * Real.Gamma (1 + σ * (j : ℝ)) =
      momentSeq m₀ j * (C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) by ring]
  exact (mul_le_mul_iff_right₀ hmj_pos).symm

end GevreyDefinition

/-! ### Order `σ = 0` Analyticity and Filtration (`L329–336`) -/

section AnalyticityAndFiltration

/-- Every spacetime analytic function `a ∈ 𝒪(D_{ρ₀,ρ₁,…,ρ_N})` embeds as a `0`-Gevrey formal
power series (`L329`). -/
theorem isGevreyOrder_zero_of_analytic {N : ℕ} [NeZero N] {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d)
    (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) :
    IsGevreyOrder 0 (ofAnalyticSpacetime hρ₀ hρ a) := by
  let r : ℝ := minRadius ρ / 2
  have hr_pos : 0 < r := half_pos (minRadius_pos hρ)
  have hr_min : r < minRadius ρ := half_lt_self (minRadius_pos hρ)
  obtain ⟨C, hC, hbd⟩ := timeTaylorCoeff_cauchy_bound hρ₀ (half_pos hρ₀) (half_lt_self hρ₀)
    (fun _ ↦ hr_pos.le) (fun d ↦ by linarith [hr_min.trans_le (minRadius_le ρ d)])
    (fun d ↦ by linarith [hr_min.trans_le (minRadius_le ρ d)]) (r := fun d ↦ (r + ρ d) / 2) a
  refine ⟨le_rfl, r, hr_pos, hr_min, C, hC, (ρ₀ / 2)⁻¹, inv_pos.mpr (half_pos hρ₀),
    fun j x hx ↦ ?_⟩
  rw [coeff_ofAnalyticSpacetime]
  have hx' : x ∈ polydisc (fun _ ↦ r) := by rwa [← uniformPolydisc_def]
  simpa only [zero_mul, add_zero, Real.Gamma_one, mul_one] using hbd j x hx'

/-- **Analyticity at `σ = 0` (`L329`)**: Any `0`-Gevrey formal power series converges on a
spacetime polydisc `D_{ρ₀, r, …, r}` around the origin. -/
theorem exists_analytic_of_isGevreyOrder_zero {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder 0 u) :
    ∃ (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (r : ℝ), 0 < r ∧
      ∃ (hr : r < minRadius ρ) (F : HolomorphicPolydisc (Fin.cons ρ₀ (fun _ ↦ r))),
        ∀ j : ℕ, timeTaylorCoeff hρ₀ F j =
          HolomorphicOn.restrict (polydisc_mono (le_minRadius_iff.mp hr.le))
            (PowerSeries.coeff j u) := by
  obtain ⟨_, r₁, hr₁_pos, hr₁_min, C, hC, K, hK, hbd⟩ := hu
  let r : ℝ := r₁ / 2
  have hr_pos : 0 < r := half_pos hr₁_pos
  have hr : r < minRadius ρ := (half_lt_self hr₁_pos).trans hr₁_min
  let ρ₀ : ℝ := K⁻¹
  have hρ₀ : 0 < ρ₀ := inv_pos.mpr hK
  let R : Fin (N + 1) → ℝ := Fin.cons ρ₀ (fun _ ↦ r)
  have hR_pos : ∀ i, 0 < R i := fun i ↦ Fin.cases hρ₀ (fun _ ↦ hr_pos) i
  let v : (Fin (N + 1) → ℕ) → ℂ := fun β ↦
    taylorCoeff (PowerSeries.coeff (β 0) u) (Fin.tail β)
  have hv_bd (β : Fin (N + 1) → ℕ) : ‖v β‖ ≤ C * ∏ i, (R i)⁻¹ ^ β i := by
    have htc := norm_taylorCoeff_le_of_uniform hr_pos (half_lt_self hr₁_pos) hr
      (PowerSeries.coeff (β 0) u) (fun x hx ↦ by
        simpa only [zero_mul, add_zero, Real.Gamma_one, mul_one] using hbd (β 0) x hx)
      (Fin.tail β)
    calc ‖v β‖ ≤ (C * K ^ β 0) * ∏ _d : Fin N, r⁻¹ ^ Fin.tail β _d := htc
      _ = C * ∏ i : Fin (N + 1), (R i)⁻¹ ^ β i := by
          rw [Fin.prod_univ_succ]; simp [R, ρ₀, Fin.tail, inv_inv, mul_assoc]
  refine ⟨ρ₀, hρ₀, r, hr_pos, hr, holomorphicPolydiscOfBound hR_pos v hv_bd,
    fun j ↦ eq_of_taylorCoeff_eq fun α ↦ ?_⟩
  rw [taylorCoeff_timeTaylorCoeff hρ₀ (fun _ ↦ hr_pos), taylorCoeff_holomorphicPolydiscOfBound]
  exact (taylorCoeff_restrict (fun _ ↦ hr_pos) (le_minRadius_iff.mp hr.le)
    (PowerSeries.coeff j u) α).symm

/-- **Filtration of Gevrey spaces (`L332–336`)**: If `σ ≤ σ'` and `u` is `σ`-Gevrey, then `u` is
`σ'`-Gevrey. -/
theorem IsGevreyOrder.mono {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ σ' : ℝ}
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hσσ' : σ ≤ σ') (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ' u := by
  obtain ⟨hσ, r, hr_pos, hr_min, C, hC, K, hK, hbd⟩ := hu
  refine ⟨hσ.trans hσσ', r, hr_pos, hr_min, C * Real.exp 2,
    mul_pos hC (Real.exp_pos 2), K, hK, fun j x hx ↦ ?_⟩
  have hGamma : Real.Gamma (1 + σ * (j : ℝ)) ≤ Real.exp 2 * Real.Gamma (1 + σ' * (j : ℝ)) :=
    gamma_le_exp_two_mul_gamma_of_le (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  calc ‖HolomorphicOn.extend (PowerSeries.coeff j u) x‖
      ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := hbd j x hx
    _ ≤ C * K ^ j * (Real.exp 2 * Real.Gamma (1 + σ' * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hGamma (by positivity)
    _ = (C * Real.exp 2) * K ^ j * Real.Gamma (1 + σ' * (j : ℝ)) := by ring

end AnalyticityAndFiltration

/-! ### Proposition 3.4: Algebraic and Differential Structure of `𝒪(D_ρ)[[t]]_σ` -/

section AlgebraicAndDifferentialStructure

/-- Constant power series `algebraMap ℂ (PowerSeries (HolomorphicPolydisc ρ)) c` is `σ`-Gevrey
for every `σ ≥ 0`. -/
theorem isGevreyOrder_algebraMap {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ) (c : ℂ) :
    IsGevreyOrder σ (algebraMap ℂ (PowerSeries (HolomorphicPolydisc ρ)) c) := by
  let r : ℝ := minRadius ρ / 2
  have hr_min : r < minRadius ρ := half_lt_self (minRadius_pos hρ)
  refine ⟨hσ, r, half_pos (minRadius_pos hρ), hr_min, ‖c‖ + 1, by positivity, 1,
    zero_lt_one, fun j x hx ↦ ?_⟩
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with hj
  · subst hj; rw [HolomorphicOn.extend_algebraMap c (uniformPolydisc_le_polydisc hr_min.le hx)]
    simp only [Nat.cast_zero, mul_zero, add_zero, Real.Gamma_one, pow_zero, mul_one]; linarith
  · rw [HolomorphicOn.extend_zero, norm_zero]; positivity

/-- The zero power series is `σ`-Gevrey for every `σ ≥ 0`. -/
theorem isGevreyOrder_zero {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsGevreyOrder σ (0 : PowerSeries (HolomorphicPolydisc ρ)) := by
  simpa using isGevreyOrder_algebraMap hρ hσ (0 : ℂ)

/-- The unit power series `1` is `σ`-Gevrey for every `σ ≥ 0`. -/
theorem isGevreyOrder_one {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsGevreyOrder σ (1 : PowerSeries (HolomorphicPolydisc ρ)) := by
  simpa using isGevreyOrder_algebraMap hρ hσ (1 : ℂ)

/-- Closure of `σ`-Gevrey power series under addition. -/
theorem IsGevreyOrder.add {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    {u v : PowerSeries (HolomorphicPolydisc ρ)}
    (hu : IsGevreyOrder σ u) (hv : IsGevreyOrder σ v) :
    IsGevreyOrder σ (u + v) := by
  obtain ⟨hσ, r₁, hr₁_pos, hr₁_min, C₁, hC₁, K₁, hK₁, hbd₁⟩ := hu
  obtain ⟨_, r₂, hr₂_pos, _, C₂, hC₂, K₂, _, hbd₂⟩ := hv
  let r : ℝ := min r₁ r₂
  have hr_min : r < minRadius ρ := lt_of_le_of_lt (min_le_left _ _) hr₁_min
  refine ⟨hσ, r, lt_min hr₁_pos hr₂_pos, hr_min, C₁ + C₂, add_pos hC₁ hC₂, max K₁ K₂,
    lt_of_lt_of_le hK₁ (le_max_left _ _), fun j x hx ↦ ?_⟩
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  rw [map_add, HolomorphicOn.extend_add _ _ (uniformPolydisc_le_polydisc hr_min.le hx)]
  have h1 : C₁ * K₁ ^ j * Real.Gamma (1 + σ * (j : ℝ)) ≤
      C₁ * (max K₁ K₂) ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by gcongr; exact le_max_left K₁ K₂
  have h2 : C₂ * K₂ ^ j * Real.Gamma (1 + σ * (j : ℝ)) ≤
      C₂ * (max K₁ K₂) ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by gcongr; exact le_max_right K₁ K₂
  linarith [(norm_add_le _ _).trans (add_le_add
    (hbd₁ j x (uniformPolydisc_mono (min_le_left _ _) hx))
    (hbd₂ j x (uniformPolydisc_mono (min_le_right _ _) hx)))]

/-- Closure of `σ`-Gevrey power series under `ℂ`-scalar multiplication. -/
theorem IsGevreyOrder.smul {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ} (c : ℂ)
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (c • u) := by
  obtain ⟨hσ, r, hr_pos, hr_min, C, hC, K, hK, hbd⟩ := hu
  refine ⟨hσ, r, hr_pos, hr_min, (‖c‖ + 1) * C, by positivity, K, hK, fun j x hx ↦ ?_⟩
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  rw [PowerSeries.coeff_smul,
    HolomorphicOn.extend_smul c _ (uniformPolydisc_le_polydisc hr_min.le hx), norm_mul]
  calc ‖c‖ * ‖HolomorphicOn.extend (PowerSeries.coeff j u) x‖
      ≤ (‖c‖ + 1) * (C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) :=
        mul_le_mul (by linarith) (hbd j x hx) (norm_nonneg _) (by positivity)
    _ = ((‖c‖ + 1) * C) * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by ring

/-- Closure of `σ`-Gevrey power series under negation. -/
theorem IsGevreyOrder.neg {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℂ)

/-- Closure of `σ`-Gevrey power series under subtraction. -/
theorem IsGevreyOrder.sub {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    {u v : PowerSeries (HolomorphicPolydisc ρ)}
    (hu : IsGevreyOrder σ u) (hv : IsGevreyOrder σ v) :
    IsGevreyOrder σ (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

private lemma extend_sum_of_mem {N : ℕ} {ρ : Fin N → ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → HolomorphicPolydisc ρ) {x : Fin N → ℂ} (hx : x ∈ polydisc ρ) :
    HolomorphicOn.extend (∑ p ∈ s, f p) x = ∑ p ∈ s, HolomorphicOn.extend (f p) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HolomorphicOn.extend_add _ _ hx, ih]

/-- Closure of `σ`-Gevrey power series under Cauchy multiplication. -/
theorem IsGevreyOrder.mul {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    {u v : PowerSeries (HolomorphicPolydisc ρ)}
    (hu : IsGevreyOrder σ u) (hv : IsGevreyOrder σ v) :
    IsGevreyOrder σ (u * v) := by
  obtain ⟨hσ, r₁, hr₁_pos, hr₁_min, C₁, hC₁, K₁, hK₁, hbd₁⟩ := hu
  obtain ⟨_, r₂, hr₂_pos, _, C₂, hC₂, K₂, _, hbd₂⟩ := hv
  let r : ℝ := min r₁ r₂
  have hr_min : r < minRadius ρ := lt_of_le_of_lt (min_le_left _ _) hr₁_min
  let K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le hK₁ (le_max_left _ _)
  refine ⟨hσ, r, lt_min hr₁_pos hr₂_pos, hr_min, C₁ * C₂, mul_pos hC₁ hC₂, 2 * K,
    by positivity, fun j x hx ↦ ?_⟩
  have hx_poly : x ∈ polydisc ρ := uniformPolydisc_le_polydisc hr_min.le hx
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  rw [PowerSeries.coeff_mul, extend_sum_of_mem _ _ hx_poly]
  have hterm : ∀ p ∈ Finset.antidiagonal j,
      ‖HolomorphicOn.extend (PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v) x‖ ≤
        C₁ * C₂ * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
    intro p hp
    have hp_eq : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [HolomorphicOn.extend_mul _ _ hx_poly, norm_mul]
    have hG_mul : Real.Gamma (1 + σ * (p.1 : ℝ)) * Real.Gamma (1 + σ * (p.2 : ℝ)) ≤
        Real.Gamma (1 + σ * (j : ℝ)) := by
      have hj_eq : 1 + σ * (j : ℝ) = 1 + σ * (p.1 : ℝ) + σ * (p.2 : ℝ) := by
        have : (j : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast hp_eq.symm
        rw [this]; ring
      rw [hj_eq]
      exact gamma_one_add_mul_le (mul_nonneg hσ (Nat.cast_nonneg p.1))
        (mul_nonneg hσ (Nat.cast_nonneg p.2))
    have hK_pow : K ^ p.1 * K ^ p.2 = K ^ j := by rw [← pow_add, hp_eq]
    calc ‖HolomorphicOn.extend (PowerSeries.coeff p.1 u) x‖ *
            ‖HolomorphicOn.extend (PowerSeries.coeff p.2 v) x‖
        ≤ (C₁ * K₁ ^ p.1 * Real.Gamma (1 + σ * (p.1 : ℝ))) *
            (C₂ * K₂ ^ p.2 * Real.Gamma (1 + σ * (p.2 : ℝ))) :=
          mul_le_mul (hbd₁ p.1 x (uniformPolydisc_mono (min_le_left _ _) hx))
            (hbd₂ p.2 x (uniformPolydisc_mono (min_le_right _ _) hx))
            (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * K ^ p.1 * Real.Gamma (1 + σ * (p.1 : ℝ))) *
            (C₂ * K ^ p.2 * Real.Gamma (1 + σ * (p.2 : ℝ))) := by
          gcongr
          · exact le_max_left K₁ K₂
          · exact le_max_right K₁ K₂
      _ = C₁ * C₂ * (K ^ p.1 * K ^ p.2) *
            (Real.Gamma (1 + σ * (p.1 : ℝ)) * Real.Gamma (1 + σ * (p.2 : ℝ))) := by ring
      _ ≤ C₁ * C₂ * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
          rw [hK_pow]; exact mul_le_mul_of_nonneg_left hG_mul (by positivity)
  calc ‖∑ p ∈ Finset.antidiagonal j,
          HolomorphicOn.extend (PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 v) x‖
      ≤ ∑ _p ∈ Finset.antidiagonal j, C₁ * C₂ * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ((j : ℝ) + 1) * (C₁ * C₂ * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ j * (C₁ * C₂ * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) :=
        mul_le_mul_of_nonneg_right (add_one_le_two_pow j) (by positivity)
    _ = C₁ * C₂ * (2 * K) ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by rw [mul_pow]; ring

/-- **Proposition 3.4**: The `ℂ`-subalgebra `𝒪(D_{ρ₁,…,ρ_N})[[t]]_σ`
of `σ`-Gevrey formal power series in `PowerSeries (HolomorphicPolydisc ρ)`. -/
noncomputable def gevreySubalgebra {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) (σ : ℝ) (hσ : 0 ≤ σ) :
    Subalgebra ℂ (PowerSeries (HolomorphicPolydisc ρ)) where
  carrier := {u | IsGevreyOrder σ u}
  zero_mem' := isGevreyOrder_zero hρ hσ
  one_mem' := isGevreyOrder_one hρ hσ
  add_mem' hu hv := hu.add hv
  mul_mem' hu hv := hu.mul hv
  algebraMap_mem' c := isGevreyOrder_algebraMap hρ hσ c

/-- Membership characterization for `gevreySubalgebra hρ σ hσ`. -/
@[simp]
theorem mem_gevreySubalgebra_iff {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) (σ : ℝ) (hσ : 0 ≤ σ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    u ∈ gevreySubalgebra hρ σ hσ ↔ IsGevreyOrder σ u :=
  Iff.rfl

/-- **Proposition 3.4**: Stability of `σ`-Gevrey formal power series under time differentiation
`∂_t = PowerSeries.derivative`. -/
theorem IsGevreyOrder.derivative {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (PowerSeries.derivative u) := by
  obtain ⟨hσ, r, hr_pos, hr_min, C, hC, K, hK, hbd⟩ := hu
  obtain ⟨L, hL1, hL⟩ := gamma_shift_ratio_le hσ 1
  let K' : ℝ := 2 * L * K
  refine ⟨hσ, r, hr_pos, hr_min, C * (L * K), by positivity, K', by positivity,
    fun j x hx ↦ ?_⟩
  have hcoeff : PowerSeries.coeff j (PowerSeries.derivative u) =
      (((j + 1 : ℕ) : ℝ) : ℂ) • PowerSeries.coeff (j + 1) u := by
    rw [PowerSeries.coeff_derivative]
    have hnat : ((j : HolomorphicPolydisc ρ) + 1) =
        ((j + 1 : ℕ) : HolomorphicPolydisc ρ) := by push_cast; rfl
    rw [hnat, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ]; simp
  rw [hcoeff, HolomorphicOn.extend_smul _ _ (uniformPolydisc_le_polydisc hr_min.le hx), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg (j + 1))]
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  have hG_ratio : Real.Gamma (1 + σ * ((j + 1 : ℕ) : ℝ)) ≤
      L ^ (j + 1) * Real.Gamma (1 + σ * (j : ℝ)) := (div_le_iff₀ hG_pos).mp (hL j)
  calc ((j + 1 : ℕ) : ℝ) * ‖HolomorphicOn.extend (PowerSeries.coeff (j + 1) u) x‖
      ≤ ((j + 1 : ℕ) : ℝ) * (C * K ^ (j + 1) * Real.Gamma (1 + σ * ((j + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbd (j + 1) x hx) (Nat.cast_nonneg _)
    _ ≤ (2 : ℝ) ^ j * (C * K ^ (j + 1) * (L ^ (j + 1) * Real.Gamma (1 + σ * (j : ℝ)))) :=
        mul_le_mul (by push_cast; exact add_one_le_two_pow j)
          (mul_le_mul_of_nonneg_left hG_ratio (by positivity)) (by positivity) (by positivity)
    _ = (C * (L * K)) * K' ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
        dsimp only [K']; rw [pow_succ, pow_succ, mul_pow, mul_pow]; ring

/-- Stability of `gevreySubalgebra` under `PowerSeries.derivative`. -/
theorem derivative_mem_gevreySubalgebra {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : u ∈ gevreySubalgebra hρ σ hσ) :
    PowerSeries.derivative u ∈ gevreySubalgebra hρ σ hσ :=
  ((mem_gevreySubalgebra_iff hρ σ hσ u).mp hu).derivative

/-- **Proposition 3.4**: Stability of `σ`-Gevrey formal power series under coordinate spatial
differentiation `∂_{x_d} = powerSeriesPartialDeriv d`. -/
theorem IsGevreyOrder.powerSeriesPartialDeriv {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {σ : ℝ}
    (d : Fin N) {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (powerSeriesPartialDeriv d u) := by
  obtain ⟨hσ, r, hr_pos, hr_min, C, hC, K, hK, hbd⟩ := hu
  let r' : ℝ := r / 2
  have hr'_min : r' < minRadius ρ := (half_lt_self hr_pos).trans hr_min
  let R : ℝ := r / 4
  have hR_pos : 0 < R := by positivity
  refine ⟨hσ, r', half_pos hr_pos, hr'_min, C / R, div_pos hC hR_pos, K, hK, fun j x hx ↦ ?_⟩
  have hx_poly : x ∈ polydisc ρ := uniformPolydisc_le_polydisc hr'_min.le hx
  have hx_norm : ∀ i, ‖x i‖ < r' := mem_uniformPolydisc_iff.mp hx
  rw [coeff_powerSeriesPartialDeriv, extend_partialDerivPolydisc d _ hx_poly]
  have hf_at : DifferentiableAt ℂ (HolomorphicOn.extend (PowerSeries.coeff j u)) x :=
    (HolomorphicOn.differentiableOn_extend (PowerSeries.coeff j u)).differentiableAt
      ((polydisc ρ).isOpen.mem_nhds hx_poly)
  rw [TauCeti.partialDeriv_eq_deriv_update hf_at d]
  let g : ℂ → ℂ := fun s ↦ HolomorphicOn.extend (PowerSeries.coeff j u) (Function.update x d s)
  have hupd_mem : ∀ s ∈ closedBall (x d) R, Function.update x d s ∈ uniformPolydisc N r := by
    intro s hs; refine mem_uniformPolydisc_iff.mpr fun i ↦ ?_
    by_cases hi : i = d
    · subst hi; rw [Function.update_self]
      calc ‖s‖ = ‖(s - x i) + x i‖ := by ring_nf
        _ ≤ ‖s - x i‖ + ‖x i‖ := norm_add_le _ _
        _ < R + r' := add_lt_add_of_le_of_lt (mem_closedBall_iff_norm.mp hs) (hx_norm i)
        _ < r := by dsimp only [R, r']; linarith
    · rw [Function.update_of_ne hi]; exact (hx_norm i).trans (half_lt_self hr_pos)
  have hg_diff : DifferentiableOn ℂ g (closedBall (x d) R) := fun s hs ↦ by
    have hf_s : DifferentiableAt ℂ (HolomorphicOn.extend (PowerSeries.coeff j u))
        (Function.update x d s) :=
      (HolomorphicOn.differentiableOn_extend (PowerSeries.coeff j u)).differentiableAt
        ((polydisc ρ).isOpen.mem_nhds (uniformPolydisc_le_polydisc hr_min.le (hupd_mem s hs)))
    have hupd_at : DifferentiableAt ℂ (Function.update x d) s :=
      differentiableAt_pi.mpr fun i ↦ by by_cases hi : i = d <;> simp [hi, differentiableAt_const]
    exact (hf_s.comp s hupd_at).differentiableWithinAt
  have hderiv_le := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos
    (hg_diff.mono closure_ball_subset_closedBall).diffContOnCl
    fun s hs ↦ hbd j (Function.update x d s) (hupd_mem s (sphere_subset_closedBall hs))
  calc ‖deriv g (x d)‖ ≤ C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) / R := hderiv_le
    _ = (C / R) * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by ring

/-- Stability of `gevreySubalgebra` under `powerSeriesPartialDeriv d`. -/
theorem powerSeriesPartialDeriv_mem_gevreySubalgebra {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ) (d : Fin N)
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : u ∈ gevreySubalgebra hρ σ hσ) :
    powerSeriesPartialDeriv d u ∈ gevreySubalgebra hρ σ hσ :=
  ((mem_gevreySubalgebra_iff hρ σ hσ u).mp hu).powerSeriesPartialDeriv d

end AlgebraicAndDifferentialStructure

/-! ### Proposition 3.5 & Corollary 3.6: Stability under Moment Derivatives -/

section MomentDerivativeStability

private lemma coeff_iterate_momentDerivT {N : ℕ} {ρ : Fin N → ℝ}
    {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (i₀ : ℕ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    PowerSeries.coeff j (((momentDerivT m₀) ^ i₀) u) =
      ((momentSeq m₀ (j + i₀) / momentSeq m₀ j : ℝ) : ℂ) •
        PowerSeries.coeff (j + i₀) u := by
  have hmt := momentTimeCoeff_iterate_momentDerivT hm₀ i₀ u j
  rw [momentTimeCoeff_def, momentTimeCoeff_def] at hmt
  have h1 := congrArg (fun f ↦ (((momentSeq m₀ j)⁻¹ : ℝ) : ℂ) • f) hmt
  simpa only [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hm₀.momentSeq_ne_zero j),
    Complex.ofReal_one, one_smul, inv_mul_eq_div] using h1

/-- **Proposition 3.5(1)**: For any moment function `m₀` (not
necessarily regular), `IsGevreyOrder σ` is preserved by iterated time moment differentiation
`∂_{m₀;t}^{i₀}`. -/
theorem IsGevreyOrder.iterate_momentDerivT {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (i₀ : ℕ)
    {σ : ℝ} {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (((momentDerivT m₀) ^ i₀) u) := by
  obtain ⟨hσ, r, hr_pos, hr_min, C, hC, K, hK, hbd⟩ := hu
  obtain ⟨L₀, hL₀, hL₀_bd⟩ := exists_geom_bound_momentSeq_ratio hm₀ i₀
  obtain ⟨L_σ, hL_σ, hL_σ_bd⟩ := gamma_shift_ratio_le hσ i₀
  let K' : ℝ := L₀ * K * L_σ
  refine ⟨hσ, r, hr_pos, hr_min, C * K' ^ i₀, by positivity, K', by positivity,
    fun j x hx ↦ ?_⟩
  have hm_nonneg : 0 ≤ momentSeq m₀ (j + i₀) / momentSeq m₀ j :=
    div_nonneg (hm₀.momentSeq_pos _).le (hm₀.momentSeq_pos _).le
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  have hG_ratio : Real.Gamma (1 + σ * ((j + i₀ : ℕ) : ℝ)) ≤
      L_σ ^ (j + i₀) * Real.Gamma (1 + σ * (j : ℝ)) := (div_le_iff₀ hG_pos).mp (hL_σ_bd j)
  rw [coeff_iterate_momentDerivT hm₀,
    HolomorphicOn.extend_smul _ _ (uniformPolydisc_le_polydisc hr_min.le hx),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hm_nonneg]
  calc (momentSeq m₀ (j + i₀) / momentSeq m₀ j) *
          ‖HolomorphicOn.extend (PowerSeries.coeff (j + i₀) u) x‖
      ≤ L₀ ^ (j + i₀) * (C * K ^ (j + i₀) * Real.Gamma (1 + σ * ((j + i₀ : ℕ) : ℝ))) :=
        mul_le_mul (hL₀_bd j) (hbd (j + i₀) x hx) (norm_nonneg _) (by positivity)
    _ ≤ L₀ ^ (j + i₀) *
          (C * K ^ (j + i₀) * (L_σ ^ (j + i₀) * Real.Gamma (1 + σ * (j : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hG_ratio (by positivity)) (by positivity)
    _ = (C * K' ^ i₀) * K' ^ j * Real.Gamma (1 + σ * (j : ℝ)) := by
        dsimp only [K']; rw [pow_add, mul_pow, mul_pow]; ring

/-- **Proposition 3.5(1)** (single application): `∂_{m₀;t}` preserves `IsGevreyOrder σ` for any
moment function `m₀`. -/
theorem IsGevreyOrder.momentDerivT {N : ℕ} [NeZero N] {ρ : Fin N → ℝ}
    {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀)
    {σ : ℝ} {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (momentDerivT m₀ u) := by
  simpa using hu.iterate_momentDerivT hm₀ 1

/-- **Proposition 3.5(2)**: For arbitrary moment functions
`m₁, …, m_N` (not necessarily regular) and any `σ`-Gevrey formal series `u ∈ 𝒪(D_ρ)[[t]]_σ`, the
spatial moment derivative `∂_{m;x}^q u` defines a `σ`-Gevrey series on some shrunk polydisc
`D_{ρ'}` with `0 < ρ' d ≤ ρ d`. -/
theorem IsGevreyOrder.exists_shrunk_mvMomentDerivMulti {N : ℕ} [NeZero N]
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ)
    {σ : ℝ} {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    ∃ (ρ' : Fin N → ℝ) (hρ' : ∀ d, 0 < ρ' d) (v : PowerSeries (HolomorphicPolydisc ρ')),
      (∀ d, ρ' d ≤ ρ d) ∧
        (∀ j, toMvPowerSeries hρ' (PowerSeries.coeff j v) =
          mvMomentDerivMulti m q (toMvPowerSeries hρ (PowerSeries.coeff j u))) ∧
        IsGevreyOrder σ v := by
  classical
  obtain ⟨hσ, r₀, hr₀_pos, hr₀_min, C, hC, K, hK, hbd⟩ := hu
  let R : ℝ := r₀ / 2
  have hR_pos : 0 < R := half_pos hr₀_pos
  have hR_min : R < minRadius ρ := (half_lt_self hr₀_pos).trans hr₀_min
  choose L hL1 hL_bd using fun d ↦ exists_geom_bound_momentSeq_ratio (hm d) (q d)
  let ρ' : Fin N → ℝ := fun d ↦ R / L d
  have hL_pos : ∀ d, 0 < L d := fun d ↦ lt_of_lt_of_le zero_lt_one (hL1 d)
  have hρ' : ∀ d, 0 < ρ' d := fun d ↦ div_pos hR_pos (hL_pos d)
  have hρ'_le : ∀ d, ρ' d ≤ ρ d := fun d ↦
    (div_le_self hR_pos.le (hL1 d)).trans (hR_min.le.trans (minRadius_le ρ d))
  let c : ℕ → (Fin N → ℕ) → ℂ := fun j α ↦
    (∏ d, ((momentSeq (m d) (α d + q d) / momentSeq (m d) (α d) : ℝ) : ℂ)) *
      taylorCoeff (PowerSeries.coeff j u) (α + q)
  let M_q : ℝ := ∏ d, (L d / R) ^ q d
  have hM_q_pos : 0 < M_q := Finset.prod_pos fun d _ ↦ pow_pos (div_pos (hL_pos d) hR_pos) _
  have hc_bd (j : ℕ) (α : Fin N → ℕ) :
      ‖c j α‖ ≤ (C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) * M_q) * ∏ d, (ρ' d)⁻¹ ^ α d := by
    have htc := norm_taylorCoeff_le_of_uniform hR_pos (half_lt_self hr₀_pos) hR_min
      (PowerSeries.coeff j u) (hbd j) (α + q)
    have hnorm_c : ‖c j α‖ = (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) *
        ‖taylorCoeff (PowerSeries.coeff j u) (α + q)‖ := by
      dsimp only [c]; rw [norm_mul, norm_prod]; congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg ((hm d).momentSeq_pos _).le ((hm d).momentSeq_pos _).le)]
    have hprod_ratio : (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) ≤
        ∏ d, L d ^ (α d + q d) := Finset.prod_le_prod₀ (fun d _ ↦
      div_nonneg ((hm d).momentSeq_pos _).le ((hm d).momentSeq_pos _).le) fun d _ ↦ hL_bd d (α d)
    have hinv_eq (d : Fin N) : L d * R⁻¹ = (ρ' d)⁻¹ := by
      dsimp only [ρ']; rw [inv_div R, div_eq_mul_inv]
    rw [hnorm_c]
    calc (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) *
            ‖taylorCoeff (PowerSeries.coeff j u) (α + q)‖
        ≤ (∏ d, L d ^ (α d + q d)) *
            ((C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) * ∏ _d, R⁻¹ ^ ((α + q) _d)) :=
          mul_le_mul hprod_ratio htc (norm_nonneg _)
            (Finset.prod_nonneg fun d _ ↦ pow_nonneg (hL_pos d).le _)
      _ = (C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) * M_q) * ∏ d, (ρ' d)⁻¹ ^ α d := by
          rw [mul_left_comm (∏ d, L d ^ _), ← Finset.prod_mul_distrib]
          dsimp only [M_q]; rw [mul_assoc (C * K ^ j * _), ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
          rw [← hinv_eq d, Pi.add_apply, pow_add, pow_add, div_eq_mul_inv]; ring
  let v_coeff (j : ℕ) : HolomorphicPolydisc ρ' := holomorphicPolydiscOfBound hρ' (c j) (hc_bd j)
  refine ⟨ρ', hρ', PowerSeries.mk v_coeff, hρ'_le, fun j ↦ ?_, ?_⟩
  · ext α
    rw [PowerSeries.coeff_mk, coeff_toMvPowerSeries, coeff_mvMomentDerivMulti,
      coeff_toMvPowerSeries, taylorCoeff_holomorphicPolydiscOfBound]
    have hidx : (α + Finsupp.equivFunOnFinite.symm q : Fin N →₀ ℕ) = (⇑α + q : Fin N → ℕ) := by
      ext d; simp
    dsimp only [c]; rw [hidx]
  · let r' : ℝ := minRadius ρ' / 2
    have hr'_pos : 0 < r' := half_pos (minRadius_pos hρ')
    have hr'_min : r' < minRadius ρ' := half_lt_self (minRadius_pos hρ')
    let P : ℝ := ∏ d : Fin N, (1 - r' * (ρ' d)⁻¹)⁻¹
    have hθ_lt (d : Fin N) : r' * (ρ' d)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (hρ' d)]; exact hr'_min.trans_le (minRadius_le ρ' d)
    have hP_pos : 0 < P := Finset.prod_pos fun d _ ↦ inv_pos.mpr (sub_pos.mpr (hθ_lt d))
    refine ⟨hσ, r', hr'_pos, hr'_min, C * M_q * P, by positivity, K, hK, fun j x hx ↦ ?_⟩
    have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
      Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
    rw [PowerSeries.coeff_mk]
    have hbd_v := norm_extend_le_of_taylorCoeff_le (v_coeff j) (fun d ↦ inv_nonneg.mpr (hρ' d).le)
      hr'_pos.le hθ_lt (fun α ↦ by rw [taylorCoeff_holomorphicPolydiscOfBound]; exact hc_bd j α)
      (uniformPolydisc_le_polydisc hr'_min.le hx) (mem_uniformPolydisc_iff.mp hx)
    simpa only [P, show C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) * M_q * P =
      (C * M_q * P) * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) by ring] using hbd_v

/-- **Corollary 3.6**: When all spatial moment
functions `m₁, …, m_N` are regular, `IsGevreyOrder σ` is preserved by
`powerSeriesMomentDerivMulti hm hρ q` without shrinking the polydisc radii `ρ`. -/
theorem IsGevreyOrder.powerSeriesMomentDerivMulti {N : ℕ} [NeZero N]
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ)
    {σ : ℝ} {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (powerSeriesMomentDerivMulti hm hρ q u) := by
  obtain ⟨hσ, r₀, hr₀_pos, hr₀_min, C, hC, K, hK, hbd⟩ := hu
  let r' : ℝ := r₀ / 2
  let r_mid : ℝ := (5 / 8 : ℝ) * r₀
  let R : ℝ := (3 / 4 : ℝ) * r₀
  have hr'_pos : 0 < r' := half_pos hr₀_pos
  have hr'_min : r' < minRadius ρ := (half_lt_self hr₀_pos).trans hr₀_min
  have hr_mid_pos : 0 < r_mid := by positivity
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < r₀ := by dsimp only [R]; linarith
  choose C_d hC_d_pos hC_d_le using fun d ↦ (hm d).exists_upper_ratio
  let D : Fin N → ℕ := fun d ↦ (⌊s d⌋₊ + 1) * q d
  let θ_mid : ℝ := r_mid / R
  have hθ_mid_nonneg : 0 ≤ θ_mid := by positivity
  choose B_d hB_d_pos hB_d_le using fun d ↦ exists_poly_geom_bound (D := D d) (q d)
    hθ_mid_nonneg ((div_lt_one hR_pos).mpr (by dsimp only [r_mid, R]; linarith))
  have hθ'_lt : r' * r_mid⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hr_mid_pos]; dsimp only [r', r_mid]; linarith
  let M_q : ℝ := ∏ d, (C_d d ^ q d * B_d d * R⁻¹ ^ q d)
  have hM_q_pos : 0 < M_q := Finset.prod_pos fun d _ ↦
    mul_pos (mul_pos (pow_pos (hC_d_pos d) _) (hB_d_pos d)) (pow_pos (inv_pos.mpr hR_pos) _)
  let P : ℝ := ∏ _d : Fin N, (1 - r' * r_mid⁻¹)⁻¹
  have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ inv_pos.mpr (sub_pos.mpr hθ'_lt)
  refine ⟨hσ, r', hr'_pos, hr'_min, C * M_q * P, by positivity, K, hK, fun j x hx ↦ ?_⟩
  have hG_pos : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  rw [coeff_powerSeriesMomentDerivMulti]
  let w_j := momentDerivMultiPolydisc hm hρ q (PowerSeries.coeff j u)
  let B_j : ℝ := C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) * M_q
  have htc_w (α : Fin N → ℕ) : ‖taylorCoeff w_j α‖ ≤ B_j * ∏ _d : Fin N, r_mid⁻¹ ^ α _d := by
    have htc_u := norm_taylorCoeff_le_of_uniform hR_pos hR_lt (hR_lt.trans hr₀_min)
      (PowerSeries.coeff j u) (hbd j) (α + q)
    have hnorm_w : ‖taylorCoeff w_j α‖ =
        (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) *
          ‖taylorCoeff (PowerSeries.coeff j u) (α + q)‖ := by
      dsimp only [w_j]; rw [taylorCoeff_momentDerivMultiPolydisc, norm_mul, norm_prod]
      congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg ((hm d).isMoment.momentSeq_pos _).le ((hm d).isMoment.momentSeq_pos _).le)]
    have hprod_ratio : (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) ≤
        ∏ d, (C_d d ^ q d * ((α d : ℝ) + (q d : ℝ) + 1) ^ D d) :=
      Finset.prod_le_prod₀ (fun d _ ↦ div_nonneg ((hm d).isMoment.momentSeq_pos _).le
        ((hm d).isMoment.momentSeq_pos _).le) fun d _ ↦
          momentSeq_add_div_poly_le (hm d) (hC_d_pos d) (hC_d_le d) (q d) (α d)
    have hprod_nn : 0 ≤ ∏ d : Fin N, C_d d ^ q d * ((α d : ℝ) + (q d : ℝ) + 1) ^ D d :=
      Finset.prod_nonneg fun d _ ↦ mul_nonneg (pow_nonneg (hC_d_pos d).le _) (by positivity)
    rw [hnorm_w]
    calc (∏ d, momentSeq (m d) (α d + q d) / momentSeq (m d) (α d)) *
            ‖taylorCoeff (PowerSeries.coeff j u) (α + q)‖
        ≤ (∏ d, (C_d d ^ q d * ((α d : ℝ) + (q d : ℝ) + 1) ^ D d)) *
            ((C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) * ∏ _d, R⁻¹ ^ ((α + q) _d)) :=
          mul_le_mul hprod_ratio htc_u (norm_nonneg _) hprod_nn
      _ = (C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) * ∏ d, (C_d d ^ q d * R⁻¹ ^ q d *
            (((α d : ℝ) + (q d : ℝ) + 1) ^ D d * θ_mid ^ α d) * r_mid⁻¹ ^ α d) := by
          rw [mul_left_comm (∏ d, _ * _), ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun d _ ↦ ?_
          dsimp only [θ_mid]; rw [Pi.add_apply, pow_add, div_eq_mul_inv, mul_pow]
          simp_rw [inv_pow]
          field_simp [pow_ne_zero (α d) hr_mid_pos.ne', pow_ne_zero (α d) hR_pos.ne']
      _ ≤ (C * K ^ j * Real.Gamma (1 + σ * (j : ℝ))) *
            ∏ d, ((C_d d ^ q d * B_d d * R⁻¹ ^ q d) * r_mid⁻¹ ^ α d) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun d _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hC_d_pos d).le _)
              (pow_nonneg (inv_nonneg.mpr hR_pos.le) _))
              (mul_nonneg (by positivity) (pow_nonneg hθ_mid_nonneg _)))
              (pow_nonneg (inv_nonneg.mpr hr_mid_pos.le) _)) fun d _ ↦ ?_) (by positivity)
          have h1 : 0 ≤ C_d d ^ q d * R⁻¹ ^ q d :=
            mul_nonneg (pow_nonneg (hC_d_pos d).le _) (pow_nonneg (inv_nonneg.mpr hR_pos.le) _)
          calc C_d d ^ q d * R⁻¹ ^ q d *
                (((α d : ℝ) + (q d : ℝ) + 1) ^ D d * θ_mid ^ α d) * r_mid⁻¹ ^ α d
              ≤ C_d d ^ q d * R⁻¹ ^ q d * B_d d * r_mid⁻¹ ^ α d :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB_d_le d (α d)) h1)
                  (pow_nonneg (inv_nonneg.mpr hr_mid_pos.le) _)
            _ = (C_d d ^ q d * B_d d * R⁻¹ ^ q d) * r_mid⁻¹ ^ α d := by ring
      _ = B_j * ∏ _d : Fin N, r_mid⁻¹ ^ α _d := by
          dsimp only [B_j, M_q]; rw [Finset.prod_mul_distrib]; ring
  have hbd_w := norm_extend_le_of_taylorCoeff_le w_j (fun _ ↦ inv_nonneg.mpr hr_mid_pos.le)
    hr'_pos.le (fun _ ↦ hθ'_lt) htc_w (uniformPolydisc_le_polydisc hr'_min.le hx)
    (mem_uniformPolydisc_iff.mp hx)
  simpa only [P, B_j, show C * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) * M_q * P =
    (C * M_q * P) * K ^ j * Real.Gamma (1 + σ * (j : ℝ)) by ring] using hbd_w

/-- **Corollary 3.6**: Simultaneous stability of `IsGevreyOrder σ` under `∂_{m₀;t}^{i₀}` and
`∂_{m;x}^q` without shrinking `ρ`. -/
theorem IsGevreyOrder.iterate_momentDerivT_powerSeriesMomentDerivMulti
    {N : ℕ} [NeZero N] {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀)
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (i₀ : ℕ) (q : Fin N → ℕ)
    {σ : ℝ} {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ
      (((_root_.Papers.arxiv_2309_01702.momentDerivT m₀) ^ i₀)
        (_root_.Papers.arxiv_2309_01702.powerSeriesMomentDerivMulti hm hρ q u)) :=
  (hu.powerSeriesMomentDerivMulti hm hρ q).iterate_momentDerivT hm₀ i₀

/-- Stability of `gevreySubalgebra` under `momentDerivT m₀`. -/
theorem momentDerivT_mem_gevreySubalgebra {N : ℕ} [NeZero N]
    {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀)
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : u ∈ gevreySubalgebra hρ σ hσ) :
    momentDerivT m₀ u ∈ gevreySubalgebra hρ σ hσ :=
  ((mem_gevreySubalgebra_iff hρ σ hσ u).mp hu).momentDerivT hm₀

/-- Stability of `gevreySubalgebra` under iterated `momentDerivT m₀`. -/
theorem iterate_momentDerivT_mem_gevreySubalgebra {N : ℕ} [NeZero N]
    {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (i₀ : ℕ)
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : u ∈ gevreySubalgebra hρ σ hσ) :
    ((momentDerivT m₀) ^ i₀) u ∈ gevreySubalgebra hρ σ hσ :=
  ((mem_gevreySubalgebra_iff hρ σ hσ u).mp hu).iterate_momentDerivT hm₀ i₀

/-- Stability of `gevreySubalgebra` under `powerSeriesMomentDerivMulti hm hρ q`. -/
theorem powerSeriesMomentDerivMulti_mem_gevreySubalgebra {N : ℕ} [NeZero N]
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    {u : PowerSeries (HolomorphicPolydisc ρ)} (hu : u ∈ gevreySubalgebra hρ σ hσ) :
    powerSeriesMomentDerivMulti hm hρ q u ∈ gevreySubalgebra hρ σ hσ :=
  ((mem_gevreySubalgebra_iff hρ σ hσ u).mp hu).powerSeriesMomentDerivMulti hm hρ q

/-- Stability of `gevreySubalgebra` under simultaneous `∂_{m₀;t}^{i₀}` and `∂_{m;x}^q`
(`Corollary 3.6`). -/
theorem iterate_momentDerivT_powerSeriesMomentDerivMulti_mem_gevreySubalgebra
    {N : ℕ} [NeZero N] {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀)
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d) (i₀ : ℕ) (q : Fin N → ℕ)
    {σ : ℝ} (hσ : 0 ≤ σ) {u : PowerSeries (HolomorphicPolydisc ρ)}
    (hu : u ∈ gevreySubalgebra hρ σ hσ) :
    ((momentDerivT m₀) ^ i₀) (powerSeriesMomentDerivMulti hm hρ q u) ∈
      gevreySubalgebra hρ σ hσ :=
  ((mem_gevreySubalgebra_iff hρ σ hσ u).mp hu).iterate_momentDerivT_powerSeriesMomentDerivMulti
    hm₀ hm hρ i₀ q

end MomentDerivativeStability

end Papers.arxiv_2309_01702
