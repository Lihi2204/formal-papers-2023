module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_00426.Defs
public import Papers.arxiv_2312_00426.IntegralRepresentations

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Papers.arxiv_2312_00426.HypergeometricIdentities
import Papers.arxiv_2312_00426.MonotonicityReverse
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Sharp Monotonicity Region, Endpoint Behavior, and Shifted Kernel Positivity (`arXiv:2312.00426`)

Exact sharp characterization of monotonicity of `lommelKernel μ ν` on `(0, 1)`, endpoint
monotonicity and boundary limits (`Prop 2`), refutation of the literal open-interval omissions
in `Prop 1` and its shifted analogue (`Lommel.tex:372-379`, `456-463`), and positivity/monotonicity
helpers for `c - f_{μ,ν}`, `-f_{μ+1,ν} / a_{μ+1,ν}`, and `c + (1 - f_{μ+1,ν}) / a_{μ+1,ν}`
used for `\ref{cor1}`, `\ref{cor2}`, `\ref{corv1}`, `\ref{cor4}`, and `\ref{corv2}`.

## Main declarations

* `Papers.arxiv_2312_00426.strictAntiOn_lommelKernel_of_gt_half`,
  `Papers.arxiv_2312_00426.lommelKernel_pos_of_gt_half`,
  `Papers.arxiv_2312_00426.strictMonoOn_lommelKernel_of_lt_half`,
  `Papers.arxiv_2312_00426.tendsto_lommelKernel_one_left_atTop`,
  `Papers.arxiv_2312_00426.strictAntiOn_lommelKernel_of_lt_half_band`,
  `Papers.arxiv_2312_00426.tendsto_lommelKernel_one_left_atBot`:
  sharp monotonicity and endpoint asymptotics (`Lommel.tex:388-397`).
* `Papers.arxiv_2312_00426.lommelKernel_half_eq_one`,
  `Papers.arxiv_2312_00426.strictAntiOn_lommelKernel_half_lt`,
  `Papers.arxiv_2312_00426.strictMonoOn_lommelKernel_half_Ioo`,
  `Papers.arxiv_2312_00426.strictAntiOn_lommelKernel_half_gt`:
  complete analysis of the omitted boundary `μ = 1 / 2`.
* `Papers.arxiv_2312_00426.lommelKernel_monotonic_iff`,
  `Papers.arxiv_2312_00426.lommelKernel_strictMonotonic_iff`,
  `Papers.arxiv_2312_00426.prop1_literal_disproof`,
  `Papers.arxiv_2312_00426.lommelKernel_add_one_monotonic_iff`,
  `Papers.arxiv_2312_00426.shifted_prop_literal_disproof`:
  sharp classification and explicit boundary/omitted-line counterexamples.
* `Papers.arxiv_2312_00426.pos_sub_lommelKernel_of_ge_one`,
  `Papers.arxiv_2312_00426.lommelAConst_add_one_neg`,
  `Papers.arxiv_2312_00426.lommelAConst_add_one_pos_of_band`,
  `Papers.arxiv_2312_00426.lommelAConst_add_one_pos_of_gt`:
  positivity, steady growth, and integrability helpers for `\ref{corv1}`, `\ref{cor4}`, and
  `\ref{corv2}`.

## Source correspondence

* `Lommel.tex:372-379`: `lommelKernel_monotonic_iff`, `prop1_literal_disproof`.
* `Lommel.tex:388-397`: monotonicity and limit theorems for `lommelKernel`.
* `Lommel.tex:413-420`: `pos_sub_lommelKernel_of_ge_one` and growth/integrability.
* `Lommel.tex:456-490`: `lommelKernel_add_one_monotonic_iff`,
  `shifted_prop_literal_disproof`, and `lommelAConst (μ + 1) ν` sign/kernel lemmas.

## Formalization Notes

* `Lommel.tex:372-379`: literal `\ref{prop1}` omits `μ = 1 / 2` (`|ν| ≤ 5 / 2`) and closed
  endpoints `ν = 0`, `|ν| = μ`, `|ν| = |μ|`, `|ν| = μ + 2` (`prop1_literal_disproof`).
* `Lommel.tex:456-463`: shifted proposition omits `μ = -1 / 2` (`|ν| ≤ 5 / 2`) and closed
  endpoints such as `(μ, ν) = (0, 0)` (`shifted_prop_literal_disproof`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Hypergeometric Series Lower Bounds on `[0, 1)` -/

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_succ_left_real (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℝ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

private lemma one_le_ordinaryHypergeometric_of_tail_nonneg {a b c u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) (hcoeff : ∀ m : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c (m + 1)) :
    1 ≤ ordinaryHypergeometric a b c u := by
  have hu_norm : ‖u‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hu0]; exact hu1
  have hsum := (hasSum_nat_add_iff' 1).mpr (hasSum_ordinaryHypergeometric a b c hu_norm)
  simp only [Finset.range_one, Finset.sum_singleton, ordinaryHypergeometricCoefficient,
    Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one,
    mul_one, pow_zero] at hsum
  have hnn : 0 ≤ ordinaryHypergeometric a b c u - 1 :=
    hsum.nonneg fun m ↦ mul_nonneg (hcoeff m) (pow_nonneg hu0 _)
  linarith

private lemma one_le_ordinaryHypergeometric_of_nonneg {a b c u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hu0 : 0 ≤ u) (hu1 : u < 1) : 1 ≤ ordinaryHypergeometric a b c u := by
  refine one_le_ordinaryHypergeometric_of_tail_nonneg hu0 hu1 fun m ↦ ?_
  rw [ordinaryHypergeometricCoefficient]
  exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
    (ascPochhammer_eval_nonneg ha _)) (ascPochhammer_eval_nonneg hb _))
    (inv_nonneg.mpr (ascPochhammer_eval_pos hc _).le)

private lemma one_le_ordinaryHypergeometric_of_nonpos_neg {a b c u : ℝ} (ha : 0 ≤ a)
    (hb_lo : -1 ≤ b) (hb_hi : b ≤ 0) (hc_lo : -1 < c) (hc_hi : c < 0)
    (hu0 : 0 ≤ u) (hu1 : u < 1) : 1 ≤ ordinaryHypergeometric a b c u := by
  refine one_le_ordinaryHypergeometric_of_tail_nonneg hu0 hu1 fun m ↦ ?_
  rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_succ_left_real b m,
    ascPochhammer_eval_succ_left_real c m]
  have ha_nn : 0 ≤ (ascPochhammer ℝ (m + 1)).eval a := ascPochhammer_eval_nonneg ha _
  have hb_np : b * (ascPochhammer ℝ m).eval (b + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hb_hi (ascPochhammer_eval_nonneg (by linarith) m)
  have hc_neg : c * (ascPochhammer ℝ m).eval (c + 1) < 0 :=
    mul_neg_of_neg_of_pos hc_hi (ascPochhammer_eval_pos (by linarith) m)
  have hbc : 0 ≤ (b * (ascPochhammer ℝ m).eval (b + 1)) *
      (c * (ascPochhammer ℝ m).eval (c + 1))⁻¹ :=
    mul_nonneg_of_nonpos_of_nonpos hb_np (inv_nonpos.mpr hc_neg.le)
  have hre : (((m + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval a *
      (b * (ascPochhammer ℝ m).eval (b + 1)) * (c * (ascPochhammer ℝ m).eval (c + 1))⁻¹) =
      ((m + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval a *
      ((b * (ascPochhammer ℝ m).eval (b + 1)) * (c * (ascPochhammer ℝ m).eval (c + 1))⁻¹) := by
    ring
  rw [hre]
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) ha_nn) hbc

private lemma ordinaryHypergeometric_zero_right (a c x : ℝ) :
    ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [ascPochhammer_eval_succ_left_real]

/-! ### 2. Boundary Limits and Strict Monotonicity on Sharp Regimes (`Prop 2`) -/

private lemma goursat_base_factor_pos {μ t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < t * ((1 + t) / 2) ^ (μ - 3 / 2) / (1 - t) ^ (3 / 2 - μ) :=
  div_pos (mul_pos ht.1 (Real.rpow_pos_of_pos (by linarith [ht.1]) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

private lemma one_sub_sq_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 - t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1]⟩

private lemma tendsto_one_sub_rpow_inv_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ (-p)) (𝓝[<] 1) atTop := by
  have hp_zero : Tendsto (fun t : ℝ ↦ (1 - t) ^ p) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - 1 : ℝ)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h1
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp h1
  have hp_gt : Tendsto (fun t : ℝ ↦ (1 - t) ^ p) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hp_zero, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact Real.rpow_pos_of_pos (sub_pos.mpr ht.2) p
  refine (tendsto_inv_nhdsGT_zero.comp hp_gt).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact (Real.rpow_neg (sub_pos.mpr ht.2).le p).symm

private lemma tendsto_lommelKernel_one_left_rpow_div {μ ν : ℝ} :
    Tendsto (fun t : ℝ ↦ ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
      ((1 - t) / 2) / ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2))
      (𝓝[<] 1) (𝓝 (1 / ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
        ((1 : ℝ) / 2))) := by
  have hcont : ContinuousAt (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) :
      ℝ → ℝ) 0 :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
  have h1t : Tendsto (fun t : ℝ ↦ (1 - t) / 2) (𝓝[<] 1) (𝓝 ((1 - 1 : ℝ) / 2)) :=
    ((tendsto_const_nhds.sub tendsto_id).div_const 2).mono_left nhdsWithin_le_nhds
  rw [sub_self, zero_div] at h1t
  have hnum : Tendsto (fun t : ℝ ↦ ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
      ((1 - t) / 2)) (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def, ordinaryHypergeometric_zero] using hcont.tendsto.comp h1t
  simpa using hnum.div_const _

/-- For `1 / 2 < μ` and `|ν| ≤ μ`, `lommelKernel μ ν` is strictly antitone on `[0, 1)`
(`Lommel.tex:391`). -/
theorem strictAntiOn_lommelKernel_of_gt_half {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ) :
    StrictAntiOn (lommelKernel μ ν) (Set.Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (continuousOn_lommelKernel μ ν) fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [deriv_lommelKernel_eq_goursat (by linarith) hμ.ne' ν ht]
  have hD : 0 < ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) :=
    ordinaryHypergeometric_half_pos (by linarith) (by linarith)
  have hC : (1 - 2 * μ) / (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
      ((1 : ℝ) / 2)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos hD)
  have hu := one_sub_sq_mem_Ioo ht
  have hF : 1 ≤ ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) (1 - t ^ 2) :=
    one_le_ordinaryHypergeometric_of_nonneg (by linarith [abs_nonneg ν])
      (by linarith) (by linarith) hu.1.le hu.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC (goursat_base_factor_pos ht)) (by linarith)

/-- For `1 / 2 < μ` and `|ν| ≤ μ`, `lommelKernel μ ν` is strictly positive on `[0, 1)`. -/
theorem lommelKernel_pos_of_gt_half {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 < lommelKernel μ ν t := by
  let t' := (t + 1) / 2
  have ht' : t' ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by dsimp [t']; linarith [ht.1], by dsimp [t']; linarith [ht.2]⟩
  have hlt : lommelKernel μ ν t' < lommelKernel μ ν t :=
    strictAntiOn_lommelKernel_of_gt_half hμ hν ht ht' (by dsimp [t']; linarith [ht.2])
  have hle : (0 : ℝ) ≤ lommelKernel μ ν t' := by
    refine le_of_tendsto (tendsto_lommelKernel_one_left_zero hμ ν) ?_
    filter_upwards [Ioo_mem_nhdsLT ht'.2] with s hs
    exact (strictAntiOn_lommelKernel_of_gt_half hμ hν ht' ⟨ht'.1.trans hs.1.le, hs.2⟩
      hs.1).le
  linarith

/-- For `1 / 2 < μ` and `|ν| ≤ μ`, `lommelKernel μ ν t < 1` on `(0, 1)`. -/
theorem lommelKernel_lt_one_of_gt_half {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : lommelKernel μ ν t < 1 := by
  have hD : ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 :=
    (ordinaryHypergeometric_half_pos (by linarith) (by linarith)).ne'
  simpa [lommelKernel_zero hD] using
    strictAntiOn_lommelKernel_of_gt_half hμ hν ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1

/-- Steady growth of `lommelKernel μ ν` when `1 / 2 < μ` and `|ν| ≤ μ`. -/
theorem steadyGrowth_lommelKernel_of_gt_half {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ) :
    SteadyGrowth (lommelKernel μ ν) :=
  steadyGrowth_of_strictAntiOn
    ((strictAntiOn_lommelKernel_of_gt_half hμ hν).mono Set.Ioo_subset_Ico_self)

/-- For `-1 / 2 < μ < 1 / 2` and `|μ| ≤ |ν| < μ + 1`, `lommelKernel μ ν` is strictly monotone on
`[0, 1)` (`Lommel.tex:392`). -/
theorem strictMonoOn_lommelKernel_of_lt_half {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) :
    StrictMonoOn (lommelKernel μ ν) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (continuousOn_lommelKernel μ ν) fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [deriv_lommelKernel_eq_goursat hμ_lo hμ_hi.ne ν ht]
  have hD : 0 < ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) :=
    ordinaryHypergeometric_half_pos hμ_lo hν_hi
  have hC : 0 < (1 - 2 * μ) / (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
      ((1 : ℝ) / 2)) :=
    div_pos (by linarith) (mul_pos two_pos hD)
  have hu := one_sub_sq_mem_Ioo ht
  have ha_nn : 0 ≤ (μ + |ν|) / 2 := by
    have : -μ ≤ |μ| := neg_le_abs μ; linarith
  have hb_lo : -1 ≤ (μ - |ν|) / 2 := by linarith
  have hb_hi : (μ - |ν|) / 2 ≤ 0 := by
    have : μ ≤ |μ| := le_abs_self μ; linarith
  have hF : 1 ≤ ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) (1 - t ^ 2) :=
    one_le_ordinaryHypergeometric_of_nonpos_neg ha_nn hb_lo hb_hi
      (by linarith) (by linarith) hu.1.le hu.2
  exact mul_pos (mul_pos hC (goursat_base_factor_pos ht)) (by linarith)

/-- For `-1 / 2 < μ < 1 / 2` and `|ν| < μ + 1`, `lommelKernel μ ν t → +∞` as `t → 1⁻`
(`Lommel.tex:392`). -/
theorem tendsto_lommelKernel_one_left_atTop {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν : |ν| < μ + 1) : Tendsto (lommelKernel μ ν) (𝓝[<] 1) atTop := by
  have hD : 0 < ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) :=
    ordinaryHypergeometric_half_pos hμ_lo hν
  have hp := tendsto_one_sub_rpow_inv_atTop (p := 1 / 2 - μ) (by linarith)
  have hq := tendsto_lommelKernel_one_left_rpow_div (μ := μ) (ν := ν)
  have hmul := hp.atTop_mul_pos (div_pos one_pos hD) hq
  refine hmul.congr fun t ↦ ?_
  rw [lommelKernel_def, neg_sub, mul_div_assoc]

/-- For `-1 / 2 < μ < 1 / 2` and `|μ| ≤ |ν| < μ + 1`, `1 < lommelKernel μ ν t` on `(0, 1)`. -/
theorem one_lt_lommelKernel_of_lt_half {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 < lommelKernel μ ν t := by
  have hD := (ordinaryHypergeometric_half_pos hμ_lo hν_hi).ne'
  simpa [lommelKernel_zero hD] using
    strictMonoOn_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi ⟨le_rfl, zero_lt_one⟩
      ⟨ht.1.le, ht.2⟩ ht.1

/-- Steady growth of `lommelKernel μ ν` when `-1 / 2 < μ < 1 / 2` and `|μ| ≤ |ν| < μ + 1`. -/
theorem steadyGrowth_lommelKernel_of_lt_half {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) : SteadyGrowth (lommelKernel μ ν) :=
  steadyGrowth_of_strictMonoOn
    ((strictMonoOn_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi).mono Set.Ioo_subset_Ico_self)

/-- For `-1 / 2 < μ < 1 / 2` and `μ + 1 < |ν| ≤ μ + 2`, `lommelKernel μ ν` is strictly antitone
on `[0, 1)` (`Lommel.tex:393`). -/
theorem strictAntiOn_lommelKernel_of_lt_half_band {μ ν : ℝ} (hμ_lo : -1 / 2 < μ)
    (hμ_hi : μ < 1 / 2) (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) :
    StrictAntiOn (lommelKernel μ ν) (Set.Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (continuousOn_lommelKernel μ ν) fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [deriv_lommelKernel_eq_goursat hμ_lo hμ_hi.ne ν ht]
  have hD_neg :
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) < 0 := by
    have hs := ordinaryHypergeometric_half_sign_of_lt hμ_lo (k := 0) (by simpa using hν_lo)
      (by push_cast; linarith)
    simp only [zero_add, pow_one, neg_one_mul, Left.neg_pos_iff] at hs
    exact hs
  have hC : (1 - 2 * μ) / (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
      ((1 : ℝ) / 2)) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg two_pos hD_neg)
  have hu := one_sub_sq_mem_Ioo ht
  have hF : 1 ≤ ordinaryHypergeometric ((μ + |ν|) / 2) ((μ - |ν|) / 2) (μ - 1 / 2) (1 - t ^ 2) :=
    one_le_ordinaryHypergeometric_of_nonpos_neg (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hu.1.le hu.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC (goursat_base_factor_pos ht)) (by linarith)

/-- For `-1 / 2 < μ < 1 / 2` and `μ + 1 < |ν| < μ + 3`, `lommelKernel μ ν t → -∞` as `t → 1⁻`
(`Lommel.tex:393`). -/
theorem tendsto_lommelKernel_one_left_atBot {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| < μ + 3) :
    Tendsto (lommelKernel μ ν) (𝓝[<] 1) atBot := by
  have hD_neg :
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) < 0 := by
    have hs := ordinaryHypergeometric_half_sign_of_lt hμ_lo (k := 0) (by simpa using hν_lo)
      (by push_cast; linarith)
    simp only [zero_add, pow_one, neg_one_mul, Left.neg_pos_iff] at hs
    exact hs
  have hp := tendsto_one_sub_rpow_inv_atTop (p := 1 / 2 - μ) (by linarith)
  have hq := (tendsto_lommelKernel_one_left_rpow_div (μ := μ) (ν := ν)).neg
  have hpos_lim : 0 < -(1 / ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
      ((1 : ℝ) / 2)) := neg_pos.mpr (div_neg_of_pos_of_neg one_pos hD_neg)
  have hmul := tendsto_neg_atTop_atBot.comp (hp.atTop_mul_pos hpos_lim hq)
  refine hmul.congr fun t ↦ ?_
  rw [lommelKernel_def]; simp only [Function.comp_def]
  rw [show -(1 / 2 - μ) = μ - 1 / 2 by ring]; ring

/-- For `-1 / 2 < μ < 1 / 2` and `μ + 1 < |ν| ≤ μ + 2`, `lommelKernel μ ν t < 1` on `(0, 1)`. -/
theorem lommelKernel_lt_one_of_lt_half_band {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    lommelKernel μ ν t < 1 := by
  have hD_ne :
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 := by
    have hs := ordinaryHypergeometric_half_sign_of_lt hμ_lo (k := 0) (by simpa using hν_lo)
      (by push_cast; linarith)
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  simpa [lommelKernel_zero hD_ne] using
    strictAntiOn_lommelKernel_of_lt_half_band hμ_lo hμ_hi hν_lo hν_hi ⟨le_rfl, zero_lt_one⟩
      ⟨ht.1.le, ht.2⟩ ht.1

/-- Positivity of `c - lommelKernel μ ν t` on `(0, 1)` for `c ≥ 1`, `-1 / 2 < μ < 1 / 2`, and
`μ + 1 < |ν| ≤ μ + 2` (`Lommel.tex:413-420`). -/
theorem pos_sub_lommelKernel_of_ge_one {c μ ν : ℝ} (hc : 1 ≤ c) (hμ_lo : -1 / 2 < μ)
    (hμ_hi : μ < 1 / 2) (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < c - lommelKernel μ ν t := by
  linarith [lommelKernel_lt_one_of_lt_half_band hμ_lo hμ_hi hν_lo hν_hi ht]

/-- Strict monotonicity of `t ↦ c - lommelKernel μ ν t` on `(0, 1)` (`Lommel.tex:413`). -/
theorem strictMonoOn_sub_lommelKernel (c : ℝ) {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) :
    StrictMonoOn (fun t ↦ c - lommelKernel μ ν t) (Set.Ioo 0 1) := fun _ ht₁ _ ht₂ hlt ↦
  sub_lt_sub_left
    ((strictAntiOn_lommelKernel_of_lt_half_band hμ_lo hμ_hi hν_lo hν_hi).mono
      Set.Ioo_subset_Ico_self ht₁ ht₂ hlt) c

/-- Steady growth of `t ↦ c - lommelKernel μ ν t` (`Lommel.tex:413-420`). -/
theorem steadyGrowth_sub_lommelKernel (c : ℝ) {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) :
    SteadyGrowth (fun t ↦ c - lommelKernel μ ν t) :=
  steadyGrowth_of_strictMonoOn (strictMonoOn_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi)

/-- Interval integrability of `t ↦ c - lommelKernel μ ν t` on `[0, 1]`. -/
theorem intervalIntegrable_sub_lommelKernel (c : ℝ) {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    IntervalIntegrable (fun t ↦ c - lommelKernel μ ν t) volume 0 1 :=
  intervalIntegrable_const.sub (intervalIntegrable_lommelKernel hμ ν)

/-! ### 3. Omitted Boundary Line `μ = 1 / 2` -/

/-- On the boundary `μ = 1 / 2`, `|ν| = 1 / 2`, the Lommel kernel is identically `1`. -/
theorem lommelKernel_half_eq_one {ν : ℝ} (hν : |ν| = 1 / 2) (t : ℝ) :
    lommelKernel (1 / 2) ν t = 1 := by
  have hhalf : ∀ s : ℝ, lommelKernel (1 / 2) (1 / 2) s = 1 := fun s ↦ by
    rw [lommelKernel_def]
    simp [ordinaryHypergeometric_zero_right]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hν with rfl | rfl
  · exact hhalf t
  · rw [← lommelKernel_neg_nu, neg_neg]; exact hhalf t

/-- For `μ = 1 / 2` and `|ν| < 1 / 2`, `lommelKernel (1 / 2) ν` is strictly antitone on `[0, 1)`. -/
theorem strictAntiOn_lommelKernel_half_lt {ν : ℝ} (hν : |ν| < 1 / 2) :
    StrictAntiOn (lommelKernel (1 / 2) ν) (Set.Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (continuousOn_lommelKernel (1 / 2) ν)
    fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [deriv_lommelKernel_half_eq_goursat ν ht]
  have hD : 0 < ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2) := by
    have h := ordinaryHypergeometric_half_pos (μ := 1 / 2) (ν := ν) (by norm_num) (by linarith)
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  have hsq : ν ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hν (abs_nonneg ν) two_ne_zero
  have hC : (ν ^ 2 - 1 / 4) /
      (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos hD)
  have hu := one_sub_sq_mem_Ioo ht
  have hF : 1 ≤ ordinaryHypergeometric (5 / 4 + |ν| / 2) (5 / 4 - |ν| / 2) 2 (1 - t ^ 2) :=
    one_le_ordinaryHypergeometric_of_nonneg (by linarith [abs_nonneg ν])
      (by linarith) two_pos hu.1.le hu.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC ht.1) (by linarith)

/-- For `μ = 1 / 2` and `1 / 2 < |ν| < 3 / 2`, `lommelKernel (1 / 2) ν` is strictly monotone on
`[0, 1)`. -/
theorem strictMonoOn_lommelKernel_half_Ioo {ν : ℝ} (hν_lo : 1 / 2 < |ν|) (hν_hi : |ν| < 3 / 2) :
    StrictMonoOn (lommelKernel (1 / 2) ν) (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (continuousOn_lommelKernel (1 / 2) ν)
    fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [deriv_lommelKernel_half_eq_goursat ν ht]
  have hD : 0 < ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2) := by
    have h := ordinaryHypergeometric_half_pos (μ := 1 / 2) (ν := ν) (by norm_num) (by linarith)
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  have hsq : (1 / 2 : ℝ) ^ 2 < ν ^ 2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hν_lo (by norm_num) two_ne_zero
  have hC : 0 < (ν ^ 2 - 1 / 4) /
      (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2)) :=
    div_pos (by linarith) (mul_pos two_pos hD)
  have hu := one_sub_sq_mem_Ioo ht
  have hF : 1 ≤ ordinaryHypergeometric (5 / 4 + |ν| / 2) (5 / 4 - |ν| / 2) 2 (1 - t ^ 2) :=
    one_le_ordinaryHypergeometric_of_nonneg (by linarith [abs_nonneg ν])
      (by linarith) two_pos hu.1.le hu.2
  exact mul_pos (mul_pos hC ht.1) (by linarith)

/-- For `μ = 1 / 2` and `3 / 2 < |ν| ≤ 5 / 2`, `lommelKernel (1 / 2) ν` is strictly antitone on
`[0, 1)`. -/
theorem strictAntiOn_lommelKernel_half_gt {ν : ℝ} (hν_lo : 3 / 2 < |ν|) (hν_hi : |ν| ≤ 5 / 2) :
    StrictAntiOn (lommelKernel (1 / 2) ν) (Set.Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) (continuousOn_lommelKernel (1 / 2) ν)
    fun t ht ↦ ?_
  rw [interior_Ico] at ht
  rw [deriv_lommelKernel_half_eq_goursat ν ht]
  have hD_neg : ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2) < 0 := by
    have hs := ordinaryHypergeometric_half_sign_of_lt (μ := 1 / 2) (ν := ν) (by norm_num) (k := 0)
      (by push_cast; linarith) (by push_cast; linarith)
    simp only [zero_add, pow_one, neg_one_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Left.neg_pos_iff] at hs
    exact hs
  have hsq : (3 / 2 : ℝ) ^ 2 < ν ^ 2 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hν_lo (by norm_num) two_ne_zero
  have hC : (ν ^ 2 - 1 / 4) /
      (2 * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) 1 ((1 : ℝ) / 2)) < 0 :=
    div_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg two_pos hD_neg)
  have hu := one_sub_sq_mem_Ioo ht
  have hF : 1 ≤ ordinaryHypergeometric (5 / 4 + |ν| / 2) (5 / 4 - |ν| / 2) 2 (1 - t ^ 2) :=
    one_le_ordinaryHypergeometric_of_nonneg (by linarith [abs_nonneg ν])
      (by linarith) two_pos hu.1.le hu.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC ht.1) (by linarith)

/-! ### 4. Sharp `Prop 1` (`Lommel.tex:372-379`), Shifted Variant, and Literal Disproofs -/

private lemma not_lommelAdmissible_add_one {μ ν : ℝ} (h : |ν| = μ + 1) :
    ¬ LommelAdmissible μ ν := by
  intro hadm
  rw [lommelAdmissible_iff] at hadm
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν] at h; exact hadm.2 0 (by push_cast; linarith)
  · rw [abs_of_neg hν] at h; exact hadm.1 0 (by push_cast; linarith)

/-- **Sharp Proposition 1 (`Lommel.tex:372-379`)**: for `-1 / 2 < μ` and `LommelAdmissible μ ν`,
`lommelKernel μ ν` is monotonic (monotone or antitone) on `(0, 1)` if and only if `(μ, ν)` lies
in the sharp region `(1/2 < μ ∧ |ν| ≤ μ) ∨ (μ = 1/2 ∧ |ν| ≤ 5/2) ∨ (μ < 1/2 ∧ |μ| ≤ |ν| ≤ μ + 2)`.
-/
theorem lommelKernel_monotonic_iff {μ ν : ℝ} (hμ : -1 / 2 < μ) (hadm : LommelAdmissible μ ν) :
    (MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) ∨
        AntitoneOn (lommelKernel μ ν) (Set.Ioo 0 1)) ↔
      (1 / 2 < μ ∧ |ν| ≤ μ) ∨ (μ = 1 / 2 ∧ |ν| ≤ 5 / 2) ∨
        (μ < 1 / 2 ∧ |μ| ≤ |ν| ∧ |ν| ≤ μ + 2) := by
  constructor
  · intro hmon
    by_contra hout
    have hnot := not_monotonic_lommelKernel_of_outside_sharp_region hμ hadm hout
    rcases hmon with hm | ha
    · exact hnot.1 hm
    · exact hnot.2 ha
  · rintro (⟨hμ_gt, hν⟩ | ⟨rfl, hν⟩ | ⟨hμ_lt, hν_lo, hν_hi⟩)
    · exact Or.inr ((strictAntiOn_lommelKernel_of_gt_half hμ_gt hν).antitoneOn.mono
        Set.Ioo_subset_Ico_self)
    · rcases lt_trichotomy |ν| (1 / 2) with h1 | h1 | h1
      · exact Or.inr ((strictAntiOn_lommelKernel_half_lt h1).antitoneOn.mono
          Set.Ioo_subset_Ico_self)
      · refine Or.inl fun x _ y _ _ ↦ ?_
        rw [lommelKernel_half_eq_one h1 x, lommelKernel_half_eq_one h1 y]
      · rcases lt_trichotomy |ν| (3 / 2) with h2 | h2 | h2
        · exact Or.inl ((strictMonoOn_lommelKernel_half_Ioo h1 h2).monotoneOn.mono
            Set.Ioo_subset_Ico_self)
        · exact absurd hadm (not_lommelAdmissible_add_one (by linarith))
        · exact Or.inr ((strictAntiOn_lommelKernel_half_gt h2 hν).antitoneOn.mono
            Set.Ioo_subset_Ico_self)
    · rcases lt_trichotomy |ν| (μ + 1) with h1 | h1 | h1
      · exact Or.inl ((strictMonoOn_lommelKernel_of_lt_half hμ hμ_lt hν_lo h1).monotoneOn.mono
          Set.Ioo_subset_Ico_self)
      · exact absurd hadm (not_lommelAdmissible_add_one h1)
      · exact Or.inr ((strictAntiOn_lommelKernel_of_lt_half_band hμ hμ_lt h1 hν_hi).antitoneOn.mono
          Set.Ioo_subset_Ico_self)

/-- Strict monotonicity equivalence on `(0, 1)`: identical to `lommelKernel_monotonic_iff`
except at the constant line `μ = 1 / 2`, `|ν| = 1 / 2`. -/
theorem lommelKernel_strictMonotonic_iff {μ ν : ℝ} (hμ : -1 / 2 < μ)
    (hadm : LommelAdmissible μ ν) :
    (StrictMonoOn (lommelKernel μ ν) (Set.Ioo 0 1) ∨
        StrictAntiOn (lommelKernel μ ν) (Set.Ioo 0 1)) ↔
      (1 / 2 < μ ∧ |ν| ≤ μ) ∨ (μ = 1 / 2 ∧ |ν| ≤ 5 / 2 ∧ |ν| ≠ 1 / 2) ∨
        (μ < 1 / 2 ∧ |μ| ≤ |ν| ∧ |ν| ≤ μ + 2) := by
  constructor
  · intro hst
    have hmon : MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) ∨
        AntitoneOn (lommelKernel μ ν) (Set.Ioo 0 1) := by
      rcases hst with hm | ha
      · exact Or.inl hm.monotoneOn
      · exact Or.inr ha.antitoneOn
    rcases (lommelKernel_monotonic_iff hμ hadm).mp hmon with hA | ⟨rfl, hB⟩ | hC
    · exact Or.inl hA
    · refine Or.inr (Or.inl ⟨rfl, hB, fun heq ↦ ?_⟩)
      have h14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases hst with hm | ha
      · have := hm h14 h34 (by norm_num)
        rw [lommelKernel_half_eq_one heq, lommelKernel_half_eq_one heq] at this
        exact lt_irrefl 1 this
      · have := ha h14 h34 (by norm_num)
        rw [lommelKernel_half_eq_one heq, lommelKernel_half_eq_one heq] at this
        exact lt_irrefl 1 this
    · exact Or.inr (Or.inr hC)
  · rintro (⟨hμ_gt, hν⟩ | ⟨rfl, hν, hne⟩ | ⟨hμ_lt, hν_lo, hν_hi⟩)
    · exact Or.inr ((strictAntiOn_lommelKernel_of_gt_half hμ_gt hν).mono Set.Ioo_subset_Ico_self)
    · rcases lt_or_gt_of_ne hne with h1 | h1
      · exact Or.inr ((strictAntiOn_lommelKernel_half_lt h1).mono Set.Ioo_subset_Ico_self)
      · rcases lt_trichotomy |ν| (3 / 2) with h2 | h2 | h2
        · exact Or.inl ((strictMonoOn_lommelKernel_half_Ioo h1 h2).mono Set.Ioo_subset_Ico_self)
        · exact absurd hadm (not_lommelAdmissible_add_one (by linarith))
        · exact Or.inr ((strictAntiOn_lommelKernel_half_gt h2 hν).mono Set.Ioo_subset_Ico_self)
    · rcases lt_trichotomy |ν| (μ + 1) with h1 | h1 | h1
      · exact Or.inl ((strictMonoOn_lommelKernel_of_lt_half hμ hμ_lt hν_lo h1).mono
          Set.Ioo_subset_Ico_self)
      · exact absurd hadm (not_lommelAdmissible_add_one h1)
      · exact Or.inr ((strictAntiOn_lommelKernel_of_lt_half_band hμ hμ_lt h1 hν_hi).mono
          Set.Ioo_subset_Ico_self)

/-- **Disproof of literal Proposition 1 (`Lommel.tex:372-379`)**:
the open-interval parameter clauses `(1/2 < μ ∧ |ν| ∈ (0, μ)) ∨ (μ < 1/2 ∧ |ν| ∈ (|μ|, μ + 2))`
omit both the boundary `μ = 1/2` (e.g. `(1/2, 0)`) and the closed endpoints `(1, 0)`, `(1, 1)`,
`(0, 0)`, all of which satisfy `-1/2 < μ`, `LommelAdmissible μ ν`, and monotonicity on `(0, 1)`.
-/
theorem prop1_literal_disproof :
    (¬ ∀ μ ν : ℝ, -1 / 2 < μ → LommelAdmissible μ ν →
      ((MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) ∨
          AntitoneOn (lommelKernel μ ν) (Set.Ioo 0 1)) ↔
        (1 / 2 < μ ∧ |ν| ∈ Set.Ioo 0 μ) ∨
          (μ < 1 / 2 ∧ |ν| ∈ Set.Ioo |μ| (μ + 2)))) ∧
    ((-1 / 2 < (1 : ℝ) ∧ LommelAdmissible 1 0 ∧
        AntitoneOn (lommelKernel 1 0) (Set.Ioo 0 1) ∧
        ¬ ((1 / 2 < (1 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 1) ∨
          ((1 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(1 : ℝ)| (1 + 2)))) ∧
      (-1 / 2 < (1 / 2 : ℝ) ∧ LommelAdmissible (1 / 2) 0 ∧
        AntitoneOn (lommelKernel (1 / 2) 0) (Set.Ioo 0 1) ∧
        ¬ ((1 / 2 < (1 / 2 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 (1 / 2)) ∨
          ((1 / 2 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(1 / 2 : ℝ)| (1 / 2 + 2)))) ∧
      (-1 / 2 < (1 : ℝ) ∧ LommelAdmissible 1 1 ∧
        AntitoneOn (lommelKernel 1 1) (Set.Ioo 0 1) ∧
        ¬ ((1 / 2 < (1 : ℝ) ∧ |(1 : ℝ)| ∈ Set.Ioo 0 1) ∨
          ((1 : ℝ) < 1 / 2 ∧ |(1 : ℝ)| ∈ Set.Ioo |(1 : ℝ)| (1 + 2)))) ∧
      (-1 / 2 < (0 : ℝ) ∧ LommelAdmissible 0 0 ∧
        MonotoneOn (lommelKernel 0 0) (Set.Ioo 0 1) ∧
        ¬ ((1 / 2 < (0 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 0) ∨
          ((0 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(0 : ℝ)| (0 + 2))))) := by
  have h10_adm : LommelAdmissible 1 0 := lommelAdmissible_of_gt_neg_one (by norm_num) (by norm_num)
  have h10_anti : AntitoneOn (lommelKernel 1 0) (Set.Ioo 0 1) :=
    (strictAntiOn_lommelKernel_of_gt_half (μ := 1) (ν := 0) (by norm_num)
      (by norm_num)).antitoneOn.mono Set.Ioo_subset_Ico_self
  have h10_out : ¬ ((1 / 2 < (1 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 1) ∨
      ((1 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(1 : ℝ)| (1 + 2))) := by
    simp only [abs_zero, Set.mem_Ioo, lt_self_iff_false, false_and]; norm_num
  have hhalf_adm : LommelAdmissible (1 / 2) 0 :=
    lommelAdmissible_of_gt_neg_one (by norm_num) (by norm_num)
  have hhalf_anti : AntitoneOn (lommelKernel (1 / 2) 0) (Set.Ioo 0 1) :=
    (strictAntiOn_lommelKernel_half_lt (ν := 0) (by norm_num)).antitoneOn.mono
      Set.Ioo_subset_Ico_self
  have hhalf_out : ¬ ((1 / 2 < (1 / 2 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 (1 / 2)) ∨
      ((1 / 2 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(1 / 2 : ℝ)| (1 / 2 + 2))) := by
    norm_num
  have h11_adm : LommelAdmissible 1 1 := lommelAdmissible_of_gt_neg_one (by norm_num) (by norm_num)
  have h11_anti : AntitoneOn (lommelKernel 1 1) (Set.Ioo 0 1) :=
    (strictAntiOn_lommelKernel_of_gt_half (μ := 1) (ν := 1) (by norm_num)
      (by norm_num)).antitoneOn.mono Set.Ioo_subset_Ico_self
  have h11_out : ¬ ((1 / 2 < (1 : ℝ) ∧ |(1 : ℝ)| ∈ Set.Ioo 0 1) ∨
      ((1 : ℝ) < 1 / 2 ∧ |(1 : ℝ)| ∈ Set.Ioo |(1 : ℝ)| (1 + 2))) := by
    simp only [abs_one, Set.mem_Ioo]; norm_num
  have h00_adm : LommelAdmissible 0 0 := lommelAdmissible_of_gt_neg_one (by norm_num) (by norm_num)
  have h00_mono : MonotoneOn (lommelKernel 0 0) (Set.Ioo 0 1) :=
    (strictMonoOn_lommelKernel_of_lt_half (μ := 0) (ν := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).monotoneOn.mono Set.Ioo_subset_Ico_self
  have h00_out : ¬ ((1 / 2 < (0 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 0) ∨
      ((0 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(0 : ℝ)| (0 + 2))) := by
    simp only [abs_zero, Set.mem_Ioo, lt_self_iff_false, false_and, and_false, or_self,
      not_false_eq_true]
  refine ⟨fun hall ↦ h10_out ((hall 1 0 (by norm_num) h10_adm).mp (Or.inr h10_anti)),
    ⟨⟨by norm_num, h10_adm, h10_anti, h10_out⟩, ⟨by norm_num, hhalf_adm, hhalf_anti, hhalf_out⟩,
      ⟨by norm_num, h11_adm, h11_anti, h11_out⟩, ⟨by norm_num, h00_adm, h00_mono, h00_out⟩⟩⟩

/-- **Sharp shifted Proposition (`Lommel.tex:456-463`)**: monotonicity equivalence for
`lommelKernel (μ + 1) ν` on `(0, 1)` when `-3 / 2 < μ` and `LommelAdmissible (μ + 1) ν`. -/
theorem lommelKernel_add_one_monotonic_iff {μ ν : ℝ} (hμ : -3 / 2 < μ)
    (hadm : LommelAdmissible (μ + 1) ν) :
    (MonotoneOn (lommelKernel (μ + 1) ν) (Set.Ioo 0 1) ∨
        AntitoneOn (lommelKernel (μ + 1) ν) (Set.Ioo 0 1)) ↔
      (-1 / 2 < μ ∧ |ν| ≤ μ + 1) ∨ (μ = -1 / 2 ∧ |ν| ≤ 5 / 2) ∨
        (μ < -1 / 2 ∧ |μ + 1| ≤ |ν| ∧ |ν| ≤ μ + 3) := by
  simpa only [show (1 / 2 < μ + 1 ↔ -1 / 2 < μ) by constructor <;> intro h <;> linarith,
    show (μ + 1 = 1 / 2 ↔ μ = -1 / 2) by constructor <;> intro h <;> linarith,
    show (μ + 1 < 1 / 2 ↔ μ < -1 / 2) by constructor <;> intro h <;> linarith,
    show μ + 1 + 2 = μ + 3 by ring] using
    lommelKernel_monotonic_iff (μ := μ + 1) (ν := ν) (by linarith) hadm

/-- **Disproof of literal shifted Proposition (`Lommel.tex:456-463`)** at `(μ, ν) = (0, 0)`. -/
theorem shifted_prop_literal_disproof :
    (¬ ∀ μ ν : ℝ, -3 / 2 < μ → LommelAdmissible (μ + 1) ν →
      ((MonotoneOn (lommelKernel (μ + 1) ν) (Set.Ioo 0 1) ∨
          AntitoneOn (lommelKernel (μ + 1) ν) (Set.Ioo 0 1)) ↔
        (-1 / 2 < μ ∧ |ν| ∈ Set.Ioo 0 (μ + 1)) ∨
          (μ < -1 / 2 ∧ |ν| ∈ Set.Ioo |μ + 1| (μ + 3)))) ∧
    ((-3 / 2 : ℝ) < 0 ∧ LommelAdmissible (0 + 1) 0 ∧
      AntitoneOn (lommelKernel (0 + 1) 0) (Set.Ioo 0 1) ∧
      ¬ ((-1 / 2 < (0 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 (0 + 1)) ∨
        ((0 : ℝ) < -1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(0 : ℝ) + 1| (0 + 3)))) := by
  have hadm : LommelAdmissible (0 + 1) 0 :=
    lommelAdmissible_of_gt_neg_one (by norm_num) (by norm_num)
  have hanti : AntitoneOn (lommelKernel (0 + 1) 0) (Set.Ioo 0 1) :=
    (strictAntiOn_lommelKernel_of_gt_half (μ := 0 + 1) (ν := 0) (by norm_num)
      (by norm_num)).antitoneOn.mono Set.Ioo_subset_Ico_self
  have hout : ¬ ((-1 / 2 < (0 : ℝ) ∧ |(0 : ℝ)| ∈ Set.Ioo 0 (0 + 1)) ∨
      ((0 : ℝ) < -1 / 2 ∧ |(0 : ℝ)| ∈ Set.Ioo |(0 : ℝ) + 1| (0 + 3))) := by
    simp only [abs_zero, Set.mem_Ioo, lt_self_iff_false, false_and]; norm_num
  exact ⟨fun hall ↦ hout ((hall 0 0 (by norm_num) hadm).mp (Or.inr hanti)),
    ⟨by norm_num, hadm, hanti, hout⟩⟩

/-! ### 5. Sign of `lommelAConst (μ + 1) ν` and Shifted Kernel Helpers (`\ref{cor4}`, `\ref{corv2}`)
-/

private lemma gamma_neg_one_zero {x : ℝ} (hlo : -1 < x) (hhi : x < 0) : Real.Gamma x < 0 := by
  have hpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hrec : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hhi.ne
  have hmul : 0 < (-x) * (-Real.Gamma x) := by linarith
  linarith [pos_of_mul_pos_right hmul (by linarith)]

private lemma gamma_mul_symm_eq (a ν : ℝ) :
    Real.Gamma ((a + ν) / 2) * Real.Gamma ((a - ν) / 2) =
      Real.Gamma ((a + |ν|) / 2) * Real.Gamma ((a - |ν|) / 2) := by
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_neg hν]; ring_nf

/-- For `-3 / 2 < μ` and `|μ + 1| < |ν| < μ + 2` (in particular `-3 / 2 < μ < -1 / 2`),
`lommelAConst (μ + 1) ν < 0` (`Lommel.tex:468-471`). -/
theorem lommelAConst_add_one_neg {μ ν : ℝ} (hμ_lo : -3 / 2 < μ)
    (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) : lommelAConst (μ + 1) ν < 0 := by
  rw [lommelAConst_def, show μ + 1 + 1 + ν = μ + 2 + ν by ring,
    show μ + 1 + 1 - ν = μ + 2 - ν by ring, gamma_mul_symm_eq (μ + 2) ν,
    gamma_mul_symm_eq (μ + 1) ν]
  have hnum : 0 < 2 * (Real.Gamma ((μ + 2 + |ν|) / 2) * Real.Gamma ((μ + 2 - |ν|) / 2)) :=
    mul_pos two_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith [abs_nonneg ν]))
      (Real.Gamma_pos_of_pos (by linarith)))
  have hp1 : 0 < Real.Gamma ((μ + 1 + |ν|) / 2) :=
    Real.Gamma_pos_of_pos (by have := neg_le_abs (μ + 1); linarith)
  have hm1 : Real.Gamma ((μ + 1 - |ν|) / 2) < 0 :=
    gamma_neg_one_zero (by linarith) (by have := le_abs_self (μ + 1); linarith)
  exact div_neg_of_pos_of_neg hnum (mul_neg_of_pos_of_neg hp1 hm1)

/-- Positivity of `-(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t` on `(0, 1)`
for `-3 / 2 < μ < -1 / 2` and `|μ + 1| < |ν| < μ + 2` (`Lommel.tex:470-472`). -/
theorem neg_inv_lommelAConst_mul_kernel_pos {μ ν : ℝ} (hμ_lo : -3 / 2 < μ) (hμ_hi : μ < -1 / 2)
    (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t := by
  have ha := lommelAConst_add_one_neg hμ_lo hν_lo hν_hi
  have hk := one_lt_lommelKernel_of_lt_half (μ := μ + 1) (ν := ν) (by linarith) (by linarith)
    hν_lo.le (by linarith) ht
  exact mul_pos (neg_pos.mpr (inv_lt_zero.mpr ha)) (by linarith)

/-- Strict monotonicity of `t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t` on
`(0, 1)` (`Lommel.tex:470-472`). -/
theorem strictMonoOn_neg_inv_lommelAConst_mul_kernel {μ ν : ℝ} (hμ_lo : -3 / 2 < μ)
    (hμ_hi : μ < -1 / 2) (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) :
    StrictMonoOn (fun t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t)
      (Set.Ioo 0 1) := by
  have hpos : 0 < -(lommelAConst (μ + 1) ν)⁻¹ :=
    neg_pos.mpr (inv_lt_zero.mpr (lommelAConst_add_one_neg hμ_lo hν_lo hν_hi))
  have hm := (strictMonoOn_lommelKernel_of_lt_half (μ := μ + 1) (ν := ν) (by linarith)
    (by linarith) hν_lo.le (by linarith)).mono Set.Ioo_subset_Ico_self
  exact fun _ ht₁ _ ht₂ hlt ↦ mul_lt_mul_of_pos_left (hm ht₁ ht₂ hlt) hpos

/-- Steady growth of `t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t`. -/
theorem steadyGrowth_neg_inv_lommelAConst_mul_kernel {μ ν : ℝ} (hμ_lo : -3 / 2 < μ)
    (hμ_hi : μ < -1 / 2) (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) :
    SteadyGrowth (fun t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t) :=
  steadyGrowth_of_strictMonoOn
    (strictMonoOn_neg_inv_lommelAConst_mul_kernel hμ_lo hμ_hi hν_lo hν_hi)

/-- Interval integrability of `t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t`
on `[0, 1]`. -/
theorem intervalIntegrable_neg_inv_lommelAConst_mul_kernel {μ : ℝ} (hμ : -3 / 2 < μ) (ν : ℝ) :
    IntervalIntegrable (fun t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t)
      volume 0 1 :=
  (intervalIntegrable_lommelKernel (by linarith) ν).const_mul _

/-- For `-3 / 2 < μ` and `μ + 2 < |ν| < μ + 3` (in particular `-3 / 2 < μ < -1 / 2`),
`0 < lommelAConst (μ + 1) ν` (`Lommel.tex:469`). -/
theorem lommelAConst_add_one_pos_of_band {μ ν : ℝ} (hμ_lo : -3 / 2 < μ)
    (hν_lo : μ + 2 < |ν|) (hν_hi : |ν| < μ + 3) : 0 < lommelAConst (μ + 1) ν := by
  rw [lommelAConst_def, show μ + 1 + 1 + ν = μ + 2 + ν by ring,
    show μ + 1 + 1 - ν = μ + 2 - ν by ring, gamma_mul_symm_eq (μ + 2) ν,
    gamma_mul_symm_eq (μ + 1) ν]
  have hp2 : 0 < Real.Gamma ((μ + 2 + |ν|) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hm2 : Real.Gamma ((μ + 2 - |ν|) / 2) < 0 :=
    gamma_neg_one_zero (by linarith) (by linarith)
  have hp1 : 0 < Real.Gamma ((μ + 1 + |ν|) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hm1 : Real.Gamma ((μ + 1 - |ν|) / 2) < 0 :=
    gamma_neg_one_zero (by linarith) (by linarith)
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg two_pos (mul_neg_of_pos_of_neg hp2 hm2))
    (mul_neg_of_pos_of_neg hp1 hm1)

/-- For `|ν| < μ + 1` (in particular `-1 / 2 < μ` and `|ν| < μ + 1`),
`0 < lommelAConst (μ + 1) ν` (`Lommel.tex:468`). -/
theorem lommelAConst_add_one_pos_of_gt {μ ν : ℝ} (hν : |ν| < μ + 1) :
    0 < lommelAConst (μ + 1) ν := by
  rw [lommelAConst_def, show μ + 1 + 1 + ν = μ + 2 + ν by ring,
    show μ + 1 + 1 - ν = μ + 2 - ν by ring]
  have h1 : 0 < (μ + 2 + ν) / 2 := by linarith [abs_lt.mp hν]
  have h2 : 0 < (μ + 2 - ν) / 2 := by linarith [abs_lt.mp hν]
  have h3 : 0 < (μ + 1 + ν) / 2 := by linarith [abs_lt.mp hν]
  have h4 : 0 < (μ + 1 - ν) / 2 := by linarith [abs_lt.mp hν]
  exact div_pos (mul_pos two_pos (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2)))
    (mul_pos (Real.Gamma_pos_of_pos h3) (Real.Gamma_pos_of_pos h4))

private lemma lommelAConst_add_one_pos_and_strictAnti {μ ν : ℝ}
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    0 < lommelAConst (μ + 1) ν ∧
      StrictAntiOn (lommelKernel (μ + 1) ν) (Set.Ico 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, lommelKernel (μ + 1) ν t < 1 := by
  rcases hreg with ⟨hμ_lo, hμ_hi, hν_lo, hν_hi⟩ | ⟨hμ, hν⟩
  · refine ⟨lommelAConst_add_one_pos_of_band hμ_lo hν_lo hν_hi,
      strictAntiOn_lommelKernel_of_lt_half_band (μ := μ + 1) (ν := ν) (by linarith)
        (by linarith) (by linarith) (by linarith),
      fun t ht ↦ lommelKernel_lt_one_of_lt_half_band (μ := μ + 1) (ν := ν) (by linarith)
        (by linarith) (by linarith) (by linarith) ht⟩
  · refine ⟨lommelAConst_add_one_pos_of_gt hν,
      strictAntiOn_lommelKernel_of_gt_half (μ := μ + 1) (ν := ν) (by linarith) hν.le,
      fun t ht ↦ lommelKernel_lt_one_of_gt_half (μ := μ + 1) (ν := ν) (by linarith) hν.le ht⟩

/-- Positivity of `t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν` on `(0, 1)`
for `c ≥ 0` in the Corollary (`\ref{corv2}`) regimes (`Lommel.tex:484-490`). -/
theorem add_one_sub_div_lommelAConst_pos {c μ ν : ℝ} (hc : 0 ≤ c)
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν := by
  obtain ⟨ha, _, hlt⟩ := lommelAConst_add_one_pos_and_strictAnti hreg
  linarith [div_pos (sub_pos.mpr (hlt t ht)) ha]

/-- Strict monotonicity of `t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν` on
`(0, 1)` (`Lommel.tex:484-490`). -/
theorem strictMonoOn_add_one_sub_div_lommelAConst (c : ℝ) {μ ν : ℝ}
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    StrictMonoOn (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν)
      (Set.Ioo 0 1) := by
  obtain ⟨ha, hanti, _⟩ := lommelAConst_add_one_pos_and_strictAnti hreg
  intro _ ht₁ _ ht₂ hlt
  have h1 := sub_lt_sub_left (hanti.mono Set.Ioo_subset_Ico_self ht₁ ht₂ hlt) 1
  linarith [div_lt_div_of_pos_right h1 ha]

/-- Steady growth of `t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν`. -/
theorem steadyGrowth_add_one_sub_div_lommelAConst (c : ℝ) {μ ν : ℝ}
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    SteadyGrowth (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) :=
  steadyGrowth_of_strictMonoOn (strictMonoOn_add_one_sub_div_lommelAConst c hreg)

/-- Interval integrability of
`t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν` on `[0, 1]`. -/
theorem intervalIntegrable_add_one_sub_div_lommelAConst (c : ℝ) {μ : ℝ} (hμ : -3 / 2 < μ)
    (ν : ℝ) :
    IntervalIntegrable
      (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) volume 0 1 :=
  intervalIntegrable_const.add
    ((intervalIntegrable_const.sub (intervalIntegrable_lommelKernel (by linarith) ν)).div_const _)

end Papers.arxiv_2312_00426

end
