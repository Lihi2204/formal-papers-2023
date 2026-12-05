module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20257.Diophantine
public import Papers.arxiv_2310_20257.Resonance
public import Papers.arxiv_2310_20257.UpperLil

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Subsequence Assembly and Main Optimality Theorem for the Lacunary LIL

This module completes Section 4 (lines 456–469) and proves the main optimality theorem
(Theorem 1, `\label{th1}` and `\label{dio_LIL_2}`, lines 143–152) of Christoph Aistleitner,
Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions in the law of the iterated
logarithm for lacunary systems* (`arXiv:2310.20257`,
`LiL_Lacunary.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20257.tendsto_lilDenom_pow_div_blockEnd`,
  `Papers.arxiv_2310_20257.not_tendsto_lilDenom_pow_div_blockEnd_one`,
  `Papers.arxiv_2310_20257.exists_counterexample_line467_bound`,
  `Papers.arxiv_2310_20257.tendsto_lilDenom_blockEnd_pred_div_blockEnd`: exact asymptotic
  normalizer ratios `√((R - 1) / R)` and `1 / √R` along `N(i) = blockEnd R i`, together with
  compiling disproofs of the literal `→ 1` underbrace in line 465 and of the unadjusted `1 / 4`
  coefficient in line 467 when only `R > 8 / ε` is assumed.
* `Papers.arxiv_2310_20257.ae_frequently_abs_sum_blockEnd_ge`,
  `Papers.arxiv_2310_20257.ae_limsup_ereal_abs_sum_blockEnd_ge`,
  `Papers.arxiv_2310_20257.ae_limsup_real_abs_sum_blockEnd_ge`,
  `Papers.arxiv_2310_20257.ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_ge`,
  `Papers.arxiv_2310_20257.ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_ge`: general
  almost-everywhere iterated-logarithm lower bound
  `(d √ε / 2 - 2) √((R - 1) / R) - d / √(2 R)` along `blockEnd R i` and across `N → ∞`, in
  frequent-exceedance, `EReal`, and `IsBoundedUnder`-guarded `ℝ` forms.
* `Papers.arxiv_2310_20257.ae_limsup_real_abs_sum_ge_div_five_of_eight_div_lt`,
  `Papers.arxiv_2310_20257.ae_limsup_real_abs_sum_ge_div_four_of_sixteen_div_lt`: explicit
  quantitative lower bounds `d √ε / 5 - 2` under `8 / ε < R` (`\label{size_R}`) and
  `d √ε / 4 - 2` (line 467) under `17 ≤ R` and `16 / ε < R`.
* `Papers.arxiv_2310_20257.exists_trigPoly_lacunary_diophantine_lil`,
  `Papers.arxiv_2310_20257.exists_trigPoly_lacunary_diophantine_lil_ereal`,
  `Papers.arxiv_2310_20257.exists_trigPoly_lacunary_diophantine_lil_unitInterval`,
  `Papers.arxiv_2310_20257.exists_mainTheorem_witness_half`: Theorem 1 (`\label{th1}`) on
  `Set.Icc (0 : ℝ) 1` and `unitInterval` in `ℝ` and `EReal` forms, plus an active concrete
  witness at `ε = 1 / 2` and `K = 2`.

## Source correspondence

* `arXiv:2310.20257`, `LiL_Lacunary.tex`:
  - Section 4, lines 460–468 (subsequence assembly from `\label{to_show}` and
    `\label{erd-gal-2}`): `tendsto_lilDenom_pow_div_blockEnd`,
    `tendsto_lilDenom_blockEnd_pred_div_blockEnd`, `ae_limsup_real_abs_sum_blockEnd_ge`,
    `ae_limsup_real_abs_sum_ge_div_five_of_eight_div_lt`,
    `ae_limsup_real_abs_sum_ge_div_four_of_sixteen_div_lt`.
  - Section 1, Theorem 1 (`\label{th1}`, `\label{dio_LIL_2}`, lines 143–152):
    `exists_trigPoly_lacunary_diophantine_lil`,
    `exists_trigPoly_lacunary_diophantine_lil_ereal`,
    `exists_trigPoly_lacunary_diophantine_lil_unitInterval`,
    `exists_mainTheorem_witness_half`.

## Formalization notes

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 4, lines 465–467:
  For fixed `R ≥ 2` and `N(i) = (R^{i+1} - R) / (R - 1)`, `R^i / N(i) → (R - 1) / R < 1` as
  `i → ∞`, so the normalizer ratio in line 465 converges to `√((R - 1) / R)` rather than `1`
  (`not_tendsto_lilDenom_pow_div_blockEnd_one`). Under `\label{size_R}` (`R > 8 / ε`, `ε ∈ (0, 1)`)
  alone, `(d √ε / 2 - 2) √((R - 1) / R) - d / √(2 R)` can fall slightly below `d √ε / 4 - 2`
  (`exists_counterexample_line467_bound` at `ε = 8 / 9`, `R = 10`, `d = 20`), while always
  exceeding `d √ε / 5 - 2` (`ae_limsup_real_abs_sum_ge_div_five_of_eight_div_lt`) and exceeding
  `d √ε / 4 - 2` whenever `17 ≤ R` and `16 / ε < R`
  (`ae_limsup_real_abs_sum_ge_div_four_of_sixteen_div_lt`). Theorem 1 (`\label{th1}`) holds
  unchanged without additional hypotheses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2310_20257

/-! ### 1. Iterated-Logarithm Normalizer Asymptotics along `blockEnd R i` -/

private noncomputable def lilScale (x : ℝ) : ℝ :=
  Real.sqrt (2 * x * Real.log (Real.log x))

private lemma tendsto_atTop_of_tendsto_div_pos {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Tendsto v atTop atTop) (hdiv : Tendsto (fun i ↦ u i / v i) atTop (𝓝 c)) :
    Tendsto u atTop atTop := by
  have hev_div : ∀ᶠ i in atTop, c / 2 < u i / v i :=
    hdiv.eventually (lt_mem_nhds (half_lt_self hc))
  have hev_v : ∀ᶠ i in atTop, 0 < v i := hv.eventually_gt_atTop 0
  refine tendsto_atTop_mono' atTop ?_ (hv.const_mul_atTop (half_pos hc))
  filter_upwards [hev_div, hev_v] with i hdi hvi
  exact ((lt_div_iff₀ hvi).mp hdi).le

private lemma tendsto_log_div_one_of_tendsto_div_pos {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Tendsto v atTop atTop) (hdiv : Tendsto (fun i ↦ u i / v i) atTop (𝓝 c)) :
    Tendsto (fun i ↦ Real.log (u i) / Real.log (v i)) atTop (𝓝 1) := by
  have hu : Tendsto u atTop atTop := tendsto_atTop_of_tendsto_div_pos hc hv hdiv
  have hlogv : Tendsto (fun i ↦ Real.log (v i)) atTop atTop := Real.tendsto_log_atTop.comp hv
  have hlog_div : Tendsto (fun i ↦ Real.log (u i / v i)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hdiv
  have hzero : Tendsto (fun i ↦ Real.log (u i / v i) / Real.log (v i)) atTop (𝓝 0) :=
    hlog_div.div_atTop hlogv
  have hone : Tendsto (fun i ↦ Real.log (u i / v i) / Real.log (v i) + 1) atTop (𝓝 1) := by
    simpa using hzero.add_const 1
  refine hone.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 1] with i hui hvi
  have hv_pos : 0 < v i := zero_lt_one.trans hvi
  have hlogv_pos : 0 < Real.log (v i) := Real.log_pos hvi
  rw [Real.log_div hui.ne' hv_pos.ne', sub_div, div_self hlogv_pos.ne']
  ring

private lemma tendsto_lilScale_div_of_tendsto_div_pos {u v : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Tendsto v atTop atTop) (hdiv : Tendsto (fun i ↦ u i / v i) atTop (𝓝 c)) :
    Tendsto (fun i ↦ lilScale (u i) / lilScale (v i)) atTop (𝓝 (Real.sqrt c)) := by
  have hu : Tendsto u atTop atTop := tendsto_atTop_of_tendsto_div_pos hc hv hdiv
  have hlog_ratio := tendsto_log_div_one_of_tendsto_div_pos hc hv hdiv
  have hlogv : Tendsto (fun i ↦ Real.log (v i)) atTop atTop := Real.tendsto_log_atTop.comp hv
  have hll_ratio := tendsto_log_div_one_of_tendsto_div_pos zero_lt_one hlogv hlog_ratio
  have hprod : Tendsto
      (fun i ↦ (u i / v i) * (Real.log (Real.log (u i)) / Real.log (Real.log (v i))))
      atTop (𝓝 c) := by
    simpa using hdiv.mul hll_ratio
  have hsqrt := (Real.continuous_sqrt.tendsto c).comp hprod
  refine hsqrt.congr' ?_
  have hllu := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hu)).eventually_gt_atTop 0
  have hllv := (Real.tendsto_log_atTop.comp hlogv).eventually_gt_atTop 0
  filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 0, hllu, hllv]
    with i hui hvi hlui hlvi
  dsimp [lilScale, Function.comp_def]
  have hnum_nn : 0 ≤ 2 * u i * Real.log (Real.log (u i)) :=
    mul_nonneg (mul_nonneg zero_le_two hui.le) hlui.le
  rw [← Real.sqrt_div hnum_nn]
  congr 1
  field_simp [hvi.ne', hlvi.ne']

private lemma tendsto_pow_div_blockEnd {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun i : ℕ ↦ (R : ℝ) ^ i / (blockEnd R i : ℝ)) atTop
      (𝓝 (((R : ℝ) - 1) / (R : ℝ))) := by
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := zero_lt_one.trans hR_gt1
  have hinv_lt1 : ((R : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hR_gt1
  have hpow_zero : Tendsto (fun i : ℕ ↦ ((R : ℝ)⁻¹) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hR_pos.le) hinv_lt1
  have hden : Tendsto (fun i : ℕ ↦ (R : ℝ) - (R : ℝ) * ((R : ℝ)⁻¹) ^ i) atTop (𝓝 (R : ℝ)) := by
    simpa using tendsto_const_nhds.sub (hpow_zero.const_mul (R : ℝ))
  have hquot : Tendsto
      (fun i : ℕ ↦ ((R : ℝ) - 1) / ((R : ℝ) - (R : ℝ) * ((R : ℝ)⁻¹) ^ i)) atTop
      (𝓝 (((R : ℝ) - 1) / (R : ℝ))) :=
    tendsto_const_nhds.div hden hR_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [cast_blockEnd_eq hR i]
  have hR_sub_ne : (R : ℝ) - 1 ≠ 0 := by linarith
  have hRi_ne : (R : ℝ) ^ i ≠ 0 := pow_ne_zero i hR_pos.ne'
  have hinv_pow : ((R : ℝ)⁻¹) ^ i = ((R : ℝ) ^ i)⁻¹ := inv_pow (R : ℝ) i
  have hrew : (R : ℝ) ^ (i + 1) - (R : ℝ) =
      (R : ℝ) ^ i * ((R : ℝ) - (R : ℝ) * ((R : ℝ)⁻¹) ^ i) := by
    rw [hinv_pow, pow_succ]
    field_simp [hRi_ne]
  rw [hrew]
  field_simp [hR_sub_ne, hRi_ne]

/-- Exact asymptotic limit of the block-to-cumulative normalizer ratio in Section 4, line 465:
for every integer `R ≥ 2`, `√(2 R^i log log R^i) / √(2 N(i) log log N(i)) → √((R - 1) / R)` as
`i → ∞`, where `N(i) = blockEnd R i = (R^{i+1} - R) / (R - 1)`. -/
theorem tendsto_lilDenom_pow_div_blockEnd {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun i : ℕ ↦
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) /
          Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ))))
      atTop (𝓝 (Real.sqrt (((R : ℝ) - 1) / (R : ℝ)))) := by
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hR
  have hc_pos : 0 < ((R : ℝ) - 1) / (R : ℝ) := div_pos (by linarith) (by linarith)
  have hv_top : Tendsto (fun i : ℕ ↦ (blockEnd R i : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hR_gt1)
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact_mod_cast pow_le_blockEnd R hi
  exact tendsto_lilScale_div_of_tendsto_div_pos hc_pos hv_top (tendsto_pow_div_blockEnd hR)

/-- Disproof of the literal underbrace limit `→ 1` in Section 4, line 465: for every integer
`R ≥ 2`, `√(2 R^i log log R^i) / √(2 N(i) log log N(i))` does not converge to `1` as `i → ∞`. -/
theorem not_tendsto_lilDenom_pow_div_blockEnd_one {R : ℕ} (hR : 2 ≤ R) :
    ¬ Tendsto (fun i : ℕ ↦
        Real.sqrt (2 * (R : ℝ) ^ i * Real.log (Real.log ((R : ℝ) ^ i))) /
          Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ))))
      atTop (𝓝 1) := by
  intro h1
  have heq : Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) = 1 :=
    tendsto_nhds_unique (tendsto_lilDenom_pow_div_blockEnd hR) h1
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := Nat.ofNat_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hlt1 : ((R : ℝ) - 1) / (R : ℝ) < 1 := (div_lt_one hR_pos).mpr (by linarith)
  have hnn : 0 ≤ ((R : ℝ) - 1) / (R : ℝ) := div_nonneg (by linarith) hR_pos.le
  have hsq := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt hnn, one_pow] at hsq
  linarith

/-- Concrete counterexample showing that under `\label{size_d}` and `\label{size_R}` (`R > 8 / ε`)
alone, the exact asymptotic lower bound `(d √ε / 2 - 2) √((R - 1) / R) - (d / √2)(1 / √R)` in
Section 4, lines 464–466 can be strictly less than `d √ε / 4 - 2` (line 467): at `ε = 8 / 9`,
`K = 1 / 2`, `R = 10` (`10 > 8 / (8 / 9) = 9`), and `d = 20`, both `\label{size_d}` and
`\label{size_R}` hold while `(d √ε / 2 - 2) √((R - 1) / R) - (d / √2)(1 / √R) < d √ε / 4 - 2`. -/
theorem exists_counterexample_line467_bound :
    let ε : ℝ := 8 / 9
    let K : ℝ := 1 / 2
    let R : ℕ := 10
    let d : ℕ := 20
    0 < ε ∧ ε < 1 ∧ 0 < K ∧ 8 / ε < (R : ℝ) ∧
      K * Real.sqrt (d : ℝ) / Real.sqrt 2 < (d : ℝ) * Real.sqrt ε / 4 - 2 ∧
      ((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          ((d : ℝ) / Real.sqrt 2) * (1 / Real.sqrt (R : ℝ)) <
        (d : ℝ) * Real.sqrt ε / 4 - 2 := by
  intro ε K R d
  have hsq_eps : Real.sqrt ε = 2 * Real.sqrt 2 / 3 := by
    dsimp [ε]
    rw [Real.sqrt_div (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq_Rratio : Real.sqrt (((10 : ℝ) - 1) / 10) = 3 / Real.sqrt 10 := by
    rw [show (10 : ℝ) - 1 = 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num [ε], by norm_num [ε], by norm_num [K], by norm_num [ε, R], ?_, ?_⟩
  · dsimp [K, d]
    rw [hsq_eps]
    have hsq2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq20 : Real.sqrt 20 < 9 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hdiv : (1 / 2 : ℝ) * Real.sqrt 20 / Real.sqrt 2 < (9 / 4 : ℝ) / (7 / 5) := by
      calc
        (1 / 2 : ℝ) * Real.sqrt 20 / Real.sqrt 2 < (1 / 2 : ℝ) * (9 / 2) / Real.sqrt 2 := by
          gcongr
        _ = (9 / 4 : ℝ) / Real.sqrt 2 := by ring
        _ < (9 / 4 : ℝ) / (7 / 5) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq2
    linarith
  · rw [hsq_eps]
    dsimp [R, d]
    rw [hsq_Rratio]
    have hprod_sqrt : Real.sqrt 2 * Real.sqrt 10 = 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 10 = 2 ^ 2 * 5 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq10_ne : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hlhs :
        (20 * (2 * Real.sqrt 2 / 3) / 2 - 2) * (3 / Real.sqrt 10) -
          (20 / Real.sqrt 2) * (1 / Real.sqrt 10) =
        2 * Real.sqrt 5 - 6 / Real.sqrt 10 := by
      have h1 : (20 * (2 * Real.sqrt 2 / 3) / 2) * (3 / Real.sqrt 10) =
          20 * Real.sqrt 2 / Real.sqrt 10 := by field_simp [hsq10_ne]
      have h2 : 20 * Real.sqrt 2 / Real.sqrt 10 = 4 * Real.sqrt 5 := by
        rw [div_eq_iff hsq10_ne]
        calc
          20 * Real.sqrt 2 = 2 * (Real.sqrt 2 * (Real.sqrt 10 * Real.sqrt 10)) := by
            rw [Real.mul_self_sqrt (by norm_num)]; ring
          _ = 2 * ((Real.sqrt 2 * Real.sqrt 10) * Real.sqrt 10) := by ring
          _ = 4 * Real.sqrt 5 * Real.sqrt 10 := by rw [hprod_sqrt]; ring
      have h3 : (20 / Real.sqrt 2) * (1 / Real.sqrt 10) = 2 * Real.sqrt 5 := by
        rw [div_mul_div_comm, mul_one, hprod_sqrt]
        field_simp [hsq5_pos.ne']
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hsub : (20 * (2 * Real.sqrt 2 / 3) / 2 - 2) * (3 / Real.sqrt 10) =
          (20 * (2 * Real.sqrt 2 / 3) / 2) * (3 / Real.sqrt 10) - 6 / Real.sqrt 10 := by ring
      linarith
    rw [hlhs]
    have h5 : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h10 : Real.sqrt 10 < 16 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h6_gt : (15 / 8 : ℝ) < 6 / Real.sqrt 10 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 6)
        (Real.sqrt_pos.mpr (by norm_num)) h10
      linarith
    have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

private lemma tendsto_blockEnd_pred_div_blockEnd {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun i : ℕ ↦ (blockEnd R (i - 1) : ℝ) / (blockEnd R i : ℝ)) atTop
      (𝓝 (1 / (R : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hpow := tendsto_pow_div_blockEnd hR
  have hsub : Tendsto (fun i : ℕ ↦ 1 - (R : ℝ) ^ i / (blockEnd R i : ℝ)) atTop
      (𝓝 (1 - ((R : ℝ) - 1) / (R : ℝ))) := tendsto_const_nhds.sub hpow
  have hlim_eq : 1 - ((R : ℝ) - 1) / (R : ℝ) = 1 / (R : ℝ) := by field_simp [hR_pos.ne']; ring
  rw [← hlim_eq]
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_sub_cancel]
  have hpos : (0 : ℝ) < (blockEnd R (j + 1) : ℝ) :=
    Nat.cast_pos.mpr (blockEnd_pos (by omega) (by omega))
  rw [blockEnd_succ, Nat.cast_add, Nat.cast_pow]
  field_simp [hpos.ne']
  ring

/-- Exact asymptotic limit of the cumulative-predecessor normalizer ratio in Section 4, line 466:
for every integer `R ≥ 2`, `√(2 N(i - 1) log log N(i - 1)) / √(2 N(i) log log N(i)) → 1 / √R` as
`i → ∞`. -/
theorem tendsto_lilDenom_blockEnd_pred_div_blockEnd {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun i : ℕ ↦
        Real.sqrt (2 * (blockEnd R (i - 1) : ℝ) * Real.log (Real.log (blockEnd R (i - 1) : ℝ))) /
          Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ))))
      atTop (𝓝 (1 / Real.sqrt (R : ℝ))) := by
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := zero_lt_one.trans hR_gt1
  have hv_top : Tendsto (fun i : ℕ ↦ (blockEnd R i : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hR_gt1)
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact_mod_cast pow_le_blockEnd R hi
  have hlim := tendsto_lilScale_div_of_tendsto_div_pos (one_div_pos.mpr hR_pos) hv_top
    (tendsto_blockEnd_pred_div_blockEnd hR)
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hlim

/-! ### 2. Subsequence and Full-Sequence Iterated-Logarithm Lower Bounds -/

private lemma sum_Icc_blockEnd_eq_add_blockSumY (d R : ℕ) (ε : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 (blockEnd R i), dyadicCosinePoly d ((nSeq R ε k : ℝ) * x) =
      (∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)), dyadicCosinePoly d ((nSeq R ε k : ℝ) * x)) +
        blockSumY d R ε i x := by
  have hle : blockEnd R (i - 1) ≤ blockEnd R i := monotone_blockEnd R (Nat.sub_le i 1)
  have hunion : Finset.Icc 1 (blockEnd R i) =
      Finset.Icc 1 (blockEnd R (i - 1)) ∪ block R i := by
    rw [block_eq_Ioc hi]
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (blockEnd R (i - 1))) (block R i) := by
    rw [block_eq_Ioc hi, Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_Icc.mp hk1
    have h2 := Finset.mem_Ioc.mp hk2
    omega
  rw [hunion, Finset.sum_union hdisj, blockSumY_apply]

/-- Frequent-exceedance lower LIL along `blockEnd R i` (`unitInterval`): for `1 ≤ d`, `2 ≤ R`,
`0 < ε`, and `ε ≤ 1`, almost everywhere on `unitInterval`, for every `δ > 0`, infinitely many
block endpoints `N(i) = blockEnd R i` satisfy
`((d √ε / 2 - 2) √((R - 1) / R) - d / √(2 R)) - δ ≤
  |∑_{k=1}^{N(i)} f(n_k x)| / √(2 N(i) log log N(i))`. -/
theorem ae_frequently_abs_sum_blockEnd_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop,
      (((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          (d : ℝ) / Real.sqrt (2 * (R : ℝ))) - δ ≤
        |∑ k ∈ Finset.Icc 1 (blockEnd R i), dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ))) := by
  set A : ℝ := (d : ℝ) * Real.sqrt ε / 2 - 2
  set B : ℝ := (d : ℝ) / Real.sqrt 2
  set c₁ : ℝ := Real.sqrt (((R : ℝ) - 1) / (R : ℝ))
  set c₂ : ℝ := 1 / Real.sqrt (R : ℝ)
  have hR2 : (2 : ℝ) ≤ (R : ℝ) := Nat.ofNat_le_cast.mpr hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    exact Real.sqrt_pos.mpr (div_pos (by linarith) hR_pos)
  have hc₂_pos : 0 < c₂ := by
    dsimp [c₂]; exact one_div_pos.mpr (Real.sqrt_pos.mpr hR_pos)
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hlim1 := tendsto_lilDenom_pow_div_blockEnd hR
  have hlim2 := tendsto_lilDenom_blockEnd_pred_div_blockEnd hR
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by linarith
  have hpow_top := tendsto_pow_atTop_atTop_of_one_lt hR_gt1
  have hD_pow_pos : ∀ᶠ i : ℕ in atTop, 0 < lilScale ((R : ℝ) ^ i) := by
    have hll :=
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hpow_top)).eventually_gt_atTop 0
    filter_upwards [hpow_top.eventually_gt_atTop 0, hll] with i hpi hlli
    dsimp [lilScale]
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two hpi) hlli)
  have hpred_top : Tendsto (fun i : ℕ ↦ (blockEnd R (i - 1) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hpow_top.comp (tendsto_sub_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 2] with i hi
    change (R : ℝ) ^ (i - 1) ≤ (blockEnd R (i - 1) : ℝ)
    exact_mod_cast pow_le_blockEnd R (by omega : 1 ≤ i - 1)
  have hD_pred_pos : ∀ᶠ i : ℕ in atTop, 0 < lilScale (blockEnd R (i - 1) : ℝ) := by
    have hll :=
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hpred_top)).eventually_gt_atTop 0
    filter_upwards [hpred_top.eventually_gt_atTop 0, hll] with i hpi hlli
    dsimp [lilScale]
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two hpi) hlli)
  have hD_end_pos : ∀ᶠ i : ℕ in atTop, 0 < lilScale (blockEnd R i : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hpred_top.eventually_gt_atTop (Real.exp 1)] with i _ hgt
    have hle : (blockEnd R (i - 1) : ℝ) ≤ (blockEnd R i : ℝ) :=
      Nat.cast_le.mpr (monotone_blockEnd R (Nat.sub_le i 1))
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hbi_pos : 0 < (blockEnd R i : ℝ) := (he_pos.trans hgt).trans_le hle
    have hlog_gt1 : 1 < Real.log (blockEnd R i : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log he_pos (hgt.trans_le hle)
    dsimp [lilScale]
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two hbi_pos) (Real.log_pos hlog_gt1))
  filter_upwards [ae_frequently_abs_blockSumY_ge hd hR hε hε1,
    ae_eventually_abs_sum_blockEnd_pred_dyadicCosinePoly_le d hR hε.le] with x hY hPred δ hδ
  set M : ℝ := |A| + c₁ + B + c₂ + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set η : ℝ := min 1 (δ / (2 * M))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_mul : η * M ≤ δ / 2 := by
    have : η ≤ δ / (2 * M) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right this hM_pos.le).trans_eq
      (by field_simp [hM_pos.ne'])
  have hr1_ev : ∀ᶠ i : ℕ in atTop,
      c₁ - η ≤ lilScale ((R : ℝ) ^ i) / lilScale (blockEnd R i : ℝ) ∧
        lilScale ((R : ℝ) ^ i) / lilScale (blockEnd R i : ℝ) ≤ c₁ + η :=
    hlim1.eventually
      (Icc_mem_nhds (by linarith : c₁ - η < c₁) (by linarith : c₁ < c₁ + η))
  have hr2_ev : ∀ᶠ i : ℕ in atTop,
      lilScale (blockEnd R (i - 1) : ℝ) / lilScale (blockEnd R i : ℝ) ≤ c₂ + η :=
    hlim2.eventually (ge_mem_nhds (by linarith : c₂ < c₂ + η))
  have hall_ev := (eventually_ge_atTop 2).and <|
    hD_pow_pos.and <| hD_pred_pos.and <| hD_end_pos.and <|
    hr1_ev.and <| hr2_ev.and (hPred η hη_pos)
  refine ((hY η hη_pos).and_eventually hall_ev).mono ?_
  rintro i ⟨hYi, hi2, hDp, hDpr, hDe, ⟨hr1_lo, hr1_hi⟩, hr2_hi, hPri⟩
  have hi1 : 1 ≤ i := by omega
  set S_prev : ℝ := ∑ k ∈ Finset.Icc 1 (blockEnd R (i - 1)),
    dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))
  set Y_cur : ℝ := blockSumY d R ε i (x : ℝ)
  set r₁ : ℝ := lilScale ((R : ℝ) ^ i) / lilScale (blockEnd R i : ℝ)
  set r₂ : ℝ := lilScale (blockEnd R (i - 1) : ℝ) / lilScale (blockEnd R i : ℝ)
  have hr₁_nn : 0 ≤ r₁ := div_nonneg hDp.le hDe.le
  have hr₂_nn : 0 ≤ r₂ := div_nonneg hDpr.le hDe.le
  have hsum_eq := sum_Icc_blockEnd_eq_add_blockSumY d R ε hi1 (x : ℝ)
  have htri : |Y_cur| - |S_prev| ≤ |S_prev + Y_cur| := by
    have h := abs_sub_abs_le_abs_sub Y_cur (-S_prev)
    simpa [sub_neg_eq_add, add_comm] using h
  have hquot_split :
      (|Y_cur| / lilScale ((R : ℝ) ^ i)) * r₁ -
          (|S_prev| / lilScale (blockEnd R (i - 1) : ℝ)) * r₂ ≤
        |S_prev + Y_cur| / lilScale (blockEnd R i : ℝ) := by
    have h1 : (|Y_cur| / lilScale ((R : ℝ) ^ i)) * r₁ = |Y_cur| / lilScale (blockEnd R i : ℝ) := by
      dsimp [r₁]; field_simp [hDp.ne', hDe.ne']
    have h2 : (|S_prev| / lilScale (blockEnd R (i - 1) : ℝ)) * r₂ =
        |S_prev| / lilScale (blockEnd R i : ℝ) := by
      dsimp [r₂]; field_simp [hDpr.ne', hDe.ne']
    rw [h1, h2, ← sub_div]
    exact div_le_div_of_nonneg_right htri hDe.le
  have hterm1 : A * c₁ - η * (|A| + c₁ + 1) ≤ (|Y_cur| / lilScale ((R : ℝ) ^ i)) * r₁ := by
    have hmul : (A - η) * r₁ ≤ (|Y_cur| / lilScale ((R : ℝ) ^ i)) * r₁ :=
      mul_le_mul_of_nonneg_right hYi hr₁_nn
    have herrA : -(|A| * η) ≤ A * (r₁ - c₁) := by
      have habs : |A * (r₁ - c₁)| ≤ |A| * η := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg A)
      linarith [(abs_le.mp habs).1]
    have herr_eta : η * r₁ ≤ η * (c₁ + 1) :=
      mul_le_mul_of_nonneg_left (hr1_hi.trans (by linarith)) hη_pos.le
    have hexp : (A - η) * r₁ = A * c₁ + A * (r₁ - c₁) - η * r₁ := by ring
    linarith
  have hterm2 : (|S_prev| / lilScale (blockEnd R (i - 1) : ℝ)) * r₂ ≤
      B * c₂ + η * (B + c₂ + 1) := by
    have hmul : (|S_prev| / lilScale (blockEnd R (i - 1) : ℝ)) * r₂ ≤ (B + η) * (c₂ + η) :=
      mul_le_mul hPri hr2_hi hr₂_nn (by positivity)
    have hsq_eta : η * η ≤ η := by nlinarith
    linarith [show (B + η) * (c₂ + η) = B * c₂ + η * (B + c₂) + η * η by ring]
  have hBc₂ : B * c₂ = (d : ℝ) / Real.sqrt (2 * (R : ℝ)) := by
    dsimp [B, c₂]
    rw [Real.sqrt_mul zero_le_two, div_mul_div_comm, mul_one]
  have hslack : η * (|A| + c₁ + 1) + η * (B + c₂ + 1) ≤ δ := by
    have heq : η * (|A| + c₁ + 1) + η * (B + c₂ + 1) = η * M := by dsimp [M]; ring
    linarith
  rw [hsum_eq]
  change (A * c₁ - (d : ℝ) / Real.sqrt (2 * (R : ℝ))) - δ ≤
    |S_prev + Y_cur| / lilScale (blockEnd R i : ℝ)
  rw [← hBc₂]
  linarith

/-- Frequent-exceedance lower LIL across the full sequence `N → ∞` (`unitInterval`) for `1 ≤ d`,
`2 ≤ R`, `0 < ε`, and `ε ≤ 1`. -/
theorem ae_frequently_abs_sum_nSeq_dyadicCosinePoly_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume, ∀ δ : ℝ, 0 < δ → ∃ᶠ N : ℕ in atTop,
      (((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          (d : ℝ) / Real.sqrt (2 * (R : ℝ))) - δ ≤
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
  have htend : Tendsto (blockEnd R) atTop atTop :=
    (strictMono_blockEnd (le_trans (by decide : 1 ≤ 2) hR)).tendsto_atTop
  filter_upwards [ae_frequently_abs_sum_blockEnd_ge hd hR hε hε1] with x hx δ hδ
  intro hnot
  exact hx δ hδ (htend.eventually hnot)

private lemma coe_le_limsup_ereal_of_forall_pos_frequently {u : ℕ → ℝ} {c : ℝ}
    (hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, c - δ ≤ u n) :
    (c : EReal) ≤ Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop := by
  set L : EReal := Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ, hL_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ L < ((c - δ : ℝ) : EReal) := by
    cases hL : L with
    | top => rw [hL] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | coe a =>
      rw [hL, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(c - a) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  refine absurd (hfreq δ hδ) (Filter.not_frequently.mpr
    ((eventually_lt_of_limsup_lt hL_lt).mono fun n hn hge ↦ ?_))
  linarith [EReal.coe_lt_coe_iff.mp hn]

private lemma le_limsup_real_of_forall_pos_frequently {u : ℕ → ℝ} {c : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u)
    (hfreq : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, c - δ ≤ u n) :
    c ≤ Filter.limsup u atTop := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hle : c - δ ≤ Filter.limsup u atTop :=
    Filter.le_limsup_of_frequently_le (hfreq δ hδ) hbdd
  linarith

/-- Subsequence `EReal` `limsup` lower LIL along `blockEnd R i` (`unitInterval`) for `1 ≤ d`,
`2 ≤ R`, `0 < ε`, and `ε ≤ 1`. -/
theorem ae_limsup_ereal_abs_sum_blockEnd_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume,
      ((((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          (d : ℝ) / Real.sqrt (2 * (R : ℝ)) : ℝ) : EReal) ≤
        Filter.limsup (fun i : ℕ ↦
          ((|∑ k ∈ Finset.Icc 1 (blockEnd R i), dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (blockEnd R i : ℝ) *
              Real.log (Real.log (blockEnd R i : ℝ))) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_frequently_abs_sum_blockEnd_ge hd hR hε hε1] with _ hx
  exact coe_le_limsup_ereal_of_forall_pos_frequently hx

/-- Subsequence `ℝ` `Filter.limsup` lower LIL along `blockEnd R i` (`unitInterval`), paired with
explicit `IsBoundedUnder` non-junk certification, for `1 ≤ d`, `2 ≤ R`, `0 < ε`, and `ε ≤ 1`. -/
theorem ae_limsup_real_abs_sum_blockEnd_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hR : 2 ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume,
      IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦
        |∑ k ∈ Finset.Icc 1 (blockEnd R i), dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ)))) ∧
      ((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          (d : ℝ) / Real.sqrt (2 * (R : ℝ)) ≤
        Filter.limsup (fun i : ℕ ↦
          |∑ k ∈ Finset.Icc 1 (blockEnd R i), dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ)))) atTop := by
  have htend : Tendsto (blockEnd R) atTop atTop :=
    (strictMono_blockEnd (le_trans (by decide : 1 ≤ 2) hR)).tendsto_atTop
  filter_upwards [ae_eventually_abs_sum_nSeq_dyadicCosinePoly_le d hR hε.le,
    ae_frequently_abs_sum_blockEnd_ge hd hR hε hε1] with x hub hfreq
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦
      |∑ k ∈ Finset.Icc 1 (blockEnd R i), dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
        Real.sqrt (2 * (blockEnd R i : ℝ) * Real.log (Real.log (blockEnd R i : ℝ)))) :=
    ⟨(d : ℝ) / Real.sqrt 2 + 1, htend.eventually (hub 1 zero_lt_one)⟩
  exact ⟨hbdd, le_limsup_real_of_forall_pos_frequently hbdd hfreq⟩

/-- Full-sequence `EReal` `limsup` lower LIL (`unitInterval`) for `1 ≤ d`, `2 ≤ R`, `0 < ε`, and
`ε ≤ 1`. -/
theorem ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d)
    (hR : 2 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume,
      ((((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          (d : ℝ) / Real.sqrt (2 * (R : ℝ)) : ℝ) : EReal) ≤
        Filter.limsup (fun N : ℕ ↦
          ((|∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_frequently_abs_sum_nSeq_dyadicCosinePoly_ge hd hR hε hε1] with _ hx
  exact coe_le_limsup_ereal_of_forall_pos_frequently hx

/-- Full-sequence `ℝ` `Filter.limsup` lower LIL (`unitInterval`), paired with `IsBoundedUnder`, for
`1 ≤ d`, `2 ≤ R`, `0 < ε`, and `ε ≤ 1`. -/
theorem ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_ge {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d)
    (hR : 2 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ x : unitInterval ∂volume,
      IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      ((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
          (d : ℝ) / Real.sqrt (2 * (R : ℝ)) ≤
        Filter.limsup (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop := by
  filter_upwards [ae_isBoundedUnder_abs_sum_nSeq_dyadicCosinePoly d hR hε.le,
    ae_frequently_abs_sum_nSeq_dyadicCosinePoly_ge hd hR hε hε1] with _ hbdd hfreq
  exact ⟨hbdd, le_limsup_real_of_forall_pos_frequently hbdd hfreq⟩

/-! ### 3. Quantitative Algebraic Consequences (`R > 8 / ε` vs. `R ≥ 17 ∧ R > 16 / ε`) -/

private lemma ae_unitInterval_to_restrict_Icc {P : ℝ → Prop}
    (h : ∀ᵐ x : unitInterval ∂volume, P (x : ℝ)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), P x := by
  rw [ae_iff] at h ⊢
  have himg : Subtype.val '' {x : unitInterval | ¬ P (x : ℝ)} =
      {x : ℝ | ¬ P x} ∩ Set.Icc (0 : ℝ) 1 := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨x, hx, hrx⟩ ↦ ⟨hrx ▸ hx, hrx ▸ x.2⟩, fun ⟨hrP, hrI⟩ ↦ ⟨⟨r, hrI⟩, hrP, rfl⟩⟩
  rw [Measure.restrict_apply' measurableSet_Icc, ← himg, ← unitInterval.volume_apply]
  exact h

private lemma div_five_sub_two_le_limit_expr (d : ℕ) {R : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hR8 : 8 / ε < (R : ℝ)) :
    (d : ℝ) * Real.sqrt ε / 5 - 2 ≤
      ((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
        (d : ℝ) / Real.sqrt (2 * (R : ℝ)) := by
  have h8_gt : (8 : ℝ) < 8 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hR_gt8 : ((8 : ℕ) : ℝ) < (R : ℝ) := by exact_mod_cast h8_gt.trans hR8
  have hR8_nat : 8 < R := Nat.cast_lt.mp hR_gt8
  have hR9 : (9 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 9 ≤ R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hratio_ge : (8 / 9 : ℝ) ≤ ((R : ℝ) - 1) / (R : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hR_pos]; linarith
  have hsq_ratio_ge : 14 / 15 ≤ Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) := by
    have hsq : (14 / 15 : ℝ) ^ 2 ≤ 8 / 9 := by norm_num
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (hsq.trans hratio_ge)
  have hsq_ratio_le1 : Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one hR_pos).mpr (by linarith)
  have h2R_gt : 16 / ε < 2 * (R : ℝ) := by
    have h2 : 2 * (8 / ε) < 2 * (R : ℝ) := mul_lt_mul_of_pos_left hR8 two_pos
    linarith [show 2 * (8 / ε) = 16 / ε by ring]
  have hsq_2R_gt : 4 / Real.sqrt ε < Real.sqrt (2 * (R : ℝ)) := by
    have h16_eq : 4 / Real.sqrt ε = Real.sqrt (16 / ε) := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h16_eq]
    exact Real.sqrt_lt_sqrt (by positivity) h2R_gt
  have hsub_le : (d : ℝ) / Real.sqrt (2 * (R : ℝ)) ≤ (d : ℝ) * Real.sqrt ε / 4 := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hlt := div_lt_div_of_pos_left hd_pos (by positivity) hsq_2R_gt
      have heq : (d : ℝ) / (4 / Real.sqrt ε) = (d : ℝ) * Real.sqrt ε / 4 := by
        field_simp [(Real.sqrt_pos.mpr hε).ne']
      linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt ε := by positivity
  nlinarith

private lemma div_four_sub_two_le_limit_expr (d : ℕ) {R : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hR17 : 17 ≤ R) (hR16 : 16 / ε < (R : ℝ)) :
    (d : ℝ) * Real.sqrt ε / 4 - 2 ≤
      ((d : ℝ) * Real.sqrt ε / 2 - 2) * Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) -
        (d : ℝ) / Real.sqrt (2 * (R : ℝ)) := by
  have hR17R : (17 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR17
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hratio_ge : (16 / 17 : ℝ) ≤ ((R : ℝ) - 1) / (R : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hR_pos]; linarith
  have hsq_ratio_ge : 19 / 20 ≤ Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) := by
    have hsq : (19 / 20 : ℝ) ^ 2 ≤ 16 / 17 := by norm_num
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (hsq.trans hratio_ge)
  have hsq_ratio_le1 : Real.sqrt (((R : ℝ) - 1) / (R : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (div_le_one hR_pos).mpr (by linarith)
  have h2R_gt : 25 / ε < 2 * (R : ℝ) := by
    have h25 : 25 / ε < 32 / ε := div_lt_div_of_pos_right (by norm_num) hε
    have h32 : 2 * (16 / ε) < 2 * (R : ℝ) := mul_lt_mul_of_pos_left hR16 two_pos
    linarith [show 2 * (16 / ε) = 32 / ε by ring]
  have hsq_2R_gt : 5 / Real.sqrt ε < Real.sqrt (2 * (R : ℝ)) := by
    have h25_eq : 5 / Real.sqrt ε = Real.sqrt (25 / ε) := by
      rw [Real.sqrt_div (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h25_eq]
    exact Real.sqrt_lt_sqrt (by positivity) h2R_gt
  have hsub_le : (d : ℝ) / Real.sqrt (2 * (R : ℝ)) ≤ (d : ℝ) * Real.sqrt ε / 5 := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hlt := div_lt_div_of_pos_left hd_pos (by positivity) hsq_2R_gt
      have heq : (d : ℝ) / (5 / Real.sqrt ε) = (d : ℝ) * Real.sqrt ε / 5 := by
        field_simp [(Real.sqrt_pos.mpr hε).ne']
      linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt ε := by positivity
  nlinarith

/-- Quantitative `d √ε / 5 - 2` lower LIL under `\label{size_R}` (`8 / ε < R`, `0 < ε < 1`,
`1 ≤ d`): almost everywhere on `unitInterval`, the normalized upper limit is bounded above and at
least `d √ε / 5 - 2`. -/
theorem ae_limsup_real_abs_sum_ge_div_five_of_eight_div_lt {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d)
    (hε : 0 < ε) (hε1 : ε < 1) (hR8 : 8 / ε < (R : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      (d : ℝ) * Real.sqrt ε / 5 - 2 ≤
        Filter.limsup (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop := by
  have h8_gt : (8 : ℝ) < 8 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hR_gt8 : ((8 : ℕ) : ℝ) < (R : ℝ) := by exact_mod_cast h8_gt.trans hR8
  have hR2 : 2 ≤ R := le_trans (by decide : 2 ≤ 8) (Nat.cast_lt.mp hR_gt8).le
  have halg := div_five_sub_two_le_limit_expr d hε hε1 hR8
  filter_upwards [ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_ge hd hR2 hε hε1.le] with _ ⟨hb, hl⟩
  exact ⟨hb, halg.trans hl⟩

/-- Repaired line-467 quantitative `d √ε / 4 - 2` lower LIL under `17 ≤ R` and `16 / ε < R`
(`0 < ε ≤ 1`, `1 ≤ d`): almost everywhere on `unitInterval`, the normalized upper limit is bounded
above and at least `d √ε / 4 - 2`. -/
theorem ae_limsup_real_abs_sum_ge_div_four_of_sixteen_div_lt {d R : ℕ} {ε : ℝ} (hd : 1 ≤ d)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hR17 : 17 ≤ R) (hR16 : 16 / ε < (R : ℝ)) :
    ∀ᵐ x : unitInterval ∂volume,
      IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      (d : ℝ) * Real.sqrt ε / 4 - 2 ≤
        Filter.limsup (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, dyadicCosinePoly d ((nSeq R ε k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop := by
  have hR2 : 2 ≤ R := le_trans (by decide : 2 ≤ 17) hR17
  have halg := div_four_sub_two_le_limit_expr d hε hR17 hR16
  filter_upwards [ae_limsup_real_abs_sum_nSeq_dyadicCosinePoly_ge hd hR2 hε hε1] with _ ⟨hb, hl⟩
  exact ⟨hb, halg.trans hl⟩

/-- Standing-assumption counterexample to the literal factor-`1` display in `\label{many_terms_2}`
(Section 4, line 579): at `ε = 1 / 2`, `K = 1`, `d = chooseD (1 / 2) 1`, `R = chooseR (1 / 2)`,
`i = 1`, and `x = 1 / (4 * 2 ^ R) ∈ (0, 1)`, all standing parameter inequalities (`0 < ε < 1`,
`0 < K`, `8 / ε < R`, `K √d / √2 < d √ε / 4 - 2`) hold while omitting the prefactor `2` in
`\label{many_terms_2}` fails strictly. -/
theorem exists_counterexample_many_terms_2_standing :
    let ε : ℝ := 1 / 2
    let K : ℝ := 1
    let d : ℕ := chooseD ε K
    let R : ℕ := chooseR ε
    let x : ℝ := 1 / (4 * (2 : ℝ) ^ R)
    0 < ε ∧ ε < 1 ∧ 0 < K ∧ 8 / ε < (R : ℝ) ∧
      K * Real.sqrt (d : ℝ) / Real.sqrt 2 < (d : ℝ) * Real.sqrt ε / 4 - 2 ∧
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε 1), ∑ k ∈ subBlock R ε 1 m,
          dyadicCosinePoly d (((2 ^ k + m : ℕ) : ℝ) * x) ≠
        (d : ℝ) * (∑ k ∈ block R 1, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
          (∑ m ∈ Finset.Icc 1 (subBlockCount ε 1),
            slowCosWeight d m x *
              ∑ k ∈ subBlock R ε 1 m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x)) -
          (∑ m ∈ Finset.Icc 1 (subBlockCount ε 1),
            slowSinWeight d m x *
              ∑ k ∈ subBlock R ε 1 m, Real.sin (2 * Real.pi * (2 ^ k : ℝ) * x)) +
          ∑ m ∈ Finset.Icc 1 (subBlockCount ε 1), subBlockShiftError d R ε 1 m x := by
  intro ε K d R x
  have hε0 : 0 < ε := by norm_num [ε]
  have hd : 1 ≤ d := one_le_chooseD ε K
  have hR2 : 2 ≤ R := two_le_chooseR ε
  have h2R_gt1 : (1 : ℝ) < (2 : ℝ) ^ R := one_lt_pow₀ one_lt_two (by omega)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt1 : x < 1 := by
    dsimp [x]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨hε0, by norm_num [ε], by norm_num [K], eight_div_lt_chooseR ε,
    mul_sqrt_chooseD_div_sqrt_two_lt hε0 K, ⟨hx_pos, hx_lt1⟩, fun hbad ↦ ?_⟩
  have hexact := sum_block_dyadicCosinePoly_nu_decomp d R ε 1 x
  have hzero :
      ∑ m ∈ Finset.Icc 1 (subBlockCount ε 1),
        slowCosWeight d m x *
          ∑ k ∈ subBlock R ε 1 m, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) = 0 := by linarith
  rw [subBlockCount_one, Finset.Icc_self, Finset.sum_singleton] at hzero
  have hsub_eq : subBlock R ε 1 1 = Finset.Icc 1 R := by
    have hu := biUnion_Icc_subBlock R ε (le_refl 1)
    rw [subBlockCount_one, Finset.Icc_self, Finset.singleton_biUnion] at hu
    rw [hu, block_eq_Ioc (le_refl 1), blockEnd_zero, blockEnd_one]
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hsub_eq] at hzero
  have hslow_pos : 0 < slowCosWeight d 1 x := by
    rw [slowCosWeight_def]
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_range.mpr hd, ?_⟩
    have hlt_pi : Real.pi * (2 ^ (0 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * x < Real.pi := by
      dsimp [x]; push_cast
      have hden : (1 : ℝ) < 4 * (2 : ℝ) ^ R := by linarith
      calc
        Real.pi * 1 * 1 * (1 / (4 * (2 : ℝ) ^ R)) = Real.pi / (4 * (2 : ℝ) ^ R) := by ring
        _ < Real.pi / 1 := div_lt_div_of_pos_left Real.pi_pos zero_lt_one hden
        _ = Real.pi := div_one _
    exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi) 2
  have hcos_pos : 0 < ∑ k ∈ Finset.Icc 1 R, Real.cos (2 * Real.pi * (2 ^ k : ℝ) * x) := by
    refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    · have hkR : k ≤ R := (Finset.mem_Icc.mp hk).2
      have hpow_le : (2 ^ k : ℝ) ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ one_le_two hkR
      have harg_pos : 0 < 2 * Real.pi * (2 ^ k : ℝ) * x := by positivity
      have harg_le : 2 * Real.pi * (2 ^ k : ℝ) * x ≤ Real.pi / 2 := by
        dsimp [x]
        calc
          2 * Real.pi * (2 ^ k : ℝ) * (1 / (4 * (2 : ℝ) ^ R))
              ≤ 2 * Real.pi * (2 : ℝ) ^ R * (1 / (4 * (2 : ℝ) ^ R)) := by gcongr
          _ = Real.pi / 2 := by field_simp; ring
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩
    · have hpow_lt : ((2 : ℝ) ^ (1 : ℕ)) < (2 : ℝ) ^ R :=
        pow_lt_pow_right₀ one_lt_two (by omega : 1 < R)
      have harg_pos : 0 < 2 * Real.pi * (2 ^ (1 : ℕ) : ℝ) * x := by positivity
      have harg_lt : 2 * Real.pi * (2 ^ (1 : ℕ) : ℝ) * x < Real.pi / 2 := by
        dsimp [x]
        calc
          2 * Real.pi * (2 ^ (1 : ℕ) : ℝ) * (1 / (4 * (2 : ℝ) ^ R))
              < 2 * Real.pi * (2 : ℝ) ^ R * (1 / (4 * (2 : ℝ) ^ R)) := by gcongr
          _ = Real.pi / 2 := by field_simp; ring
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], harg_lt⟩
  exact (mul_pos hslow_pos hcos_pos).ne' hzero

/-! ### 4. Main Optimality Theorem (Theorem 1, `\label{th1}`) and Active Witness -/

private noncomputable def chooseRStrong (ε : ℝ) : ℕ :=
  max 17 (Nat.floor (16 / ε) + 1)

private lemma chooseRStrong_spec (ε : ℝ) :
    2 ≤ chooseRStrong ε ∧ 17 ≤ chooseRStrong ε ∧ 16 / ε < (chooseRStrong ε : ℝ) := by
  have hR17 : 17 ≤ chooseRStrong ε := le_max_left 17 _
  refine ⟨le_trans (by decide : 2 ≤ 17) hR17, hR17, ?_⟩
  have h1 : 16 / ε < ((Nat.floor (16 / ε) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (16 / ε)
  exact h1.trans_le (Nat.cast_le.mpr (le_max_right 17 _))

private lemma main_witness_props {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {K : ℝ} (hK : 0 < K) :
    let f : ℝ → ℝ := dyadicCosinePoly (chooseD ε K)
    let n : ℕ → ℕ := nSeq (chooseRStrong ε) ε
    IsRealTrigPoly f ∧
      ∫ x in Set.Icc (0 : ℝ) 1, f x = 0 ∧
      0 < K * (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ∧
      (∀ k ≥ 1, 0 < n k) ∧
      (∃ q > (1 : ℝ), ∀ k ≥ 1, q * (n k : ℝ) ≤ (n (k + 1) : ℝ)) ∧
      (∀ ⦃a b : ℕ⦄, 1 ≤ a → 1 ≤ b → a ≠ b →
        ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ c : ℤ, 0 ≤ c →
          (diophantineCount n N a b c : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
  intro f n
  have hd : 1 ≤ chooseD ε K := one_le_chooseD ε K
  obtain ⟨hR2, _, _⟩ := chooseRStrong_spec ε
  refine ⟨isRealTrigPoly_dyadicCosinePoly _, integral_Icc_dyadicCosinePoly _,
    mul_pos hK (eLpNorm_two_dyadicCosinePoly_toReal_pos hd),
    fun _ hk ↦ nSeq_pos _ ε hk,
    ⟨3 / 2, by norm_num, fun _ hk ↦ three_halves_mul_nSeq_le_succ hR2 hε0.le hk⟩,
    fun a b ha hb hab ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_diophantineCount_nSeq_le hR2 hε0.le hε1.le ha hb hab
  exact ⟨C, hC_pos, fun N hN c _ ↦ hC N hN c⟩

/-- **Theorem 1 (`\label{th1}` and `\label{dio_LIL_2}`, real `Filter.limsup` on `[0, 1]`)**:
for every `ε ∈ (0, 1)` and every `K ∈ (0, ∞)`, there exist a nonzero mean-zero real trigonometric
polynomial `f : ℝ → ℝ` and a Hadamard lacunary positive integer sequence `n : ℕ → ℕ` such that for
all positive integers `a ≠ b`, `L(N, a, b, c) = O(N / (log N)^{1 - ε})` uniformly across all
`c ∈ ℤ_{≥ 0}`, and for Lebesgue-almost every `x ∈ [0, 1]`, the normalized iterated-logarithm
quotient is eventually bounded above and satisfies
`limsup_{N → ∞} |∑_{k=1}^N f(n_k x)| / √(2 N log log N) ≥ K ‖f‖₂ > 0`. -/
theorem exists_trigPoly_lacunary_diophantine_lil {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K : ℝ} (hK : 0 < K) :
    ∃ (f : ℝ → ℝ) (n : ℕ → ℕ),
      IsRealTrigPoly f ∧
      ∫ x in Set.Icc (0 : ℝ) 1, f x = 0 ∧
      0 < K * (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ∧
      (∀ k ≥ 1, 0 < n k) ∧
      (∃ q > (1 : ℝ), ∀ k ≥ 1, q * (n k : ℝ) ≤ (n (k + 1) : ℝ)) ∧
      (∀ ⦃a b : ℕ⦄, 1 ≤ a → 1 ≤ b → a ≠ b →
        ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ c : ℤ, 0 ≤ c →
          (diophantineCount n N a b c : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) ∧
      (∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * x)| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
        K * (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ≤
          Filter.limsup (fun N : ℕ ↦
            |∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * x)| /
              Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop) := by
  obtain ⟨hf, hmean, hpos_norm, hn_pos, hgap, hdio⟩ := main_witness_props hε0 hε1 hK
  obtain ⟨_, hR17, hR16⟩ := chooseRStrong_spec ε
  refine ⟨dyadicCosinePoly (chooseD ε K), nSeq (chooseRStrong ε) ε,
    hf, hmean, hpos_norm, hn_pos, hgap, hdio, ?_⟩
  have hK_lt :
      K * (eLpNorm (dyadicCosinePoly (chooseD ε K)) 2
        (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal <
        (chooseD ε K : ℝ) * Real.sqrt ε / 4 - 2 := by
    rw [eLpNorm_two_dyadicCosinePoly_toReal, ← mul_div_assoc]
    exact mul_sqrt_chooseD_div_sqrt_two_lt hε0 K
  have hae_I := ae_limsup_real_abs_sum_ge_div_four_of_sixteen_div_lt
    (d := chooseD ε K) (R := chooseRStrong ε) (one_le_chooseD ε K) hε0 hε1.le hR17 hR16
  exact ae_unitInterval_to_restrict_Icc (hae_I.mono fun _ ⟨hbdd, hge⟩ ↦ ⟨hbdd, hK_lt.le.trans hge⟩)

/-- **Theorem 1 (`\label{th1}` and `\label{dio_LIL_2}`, `EReal` `Filter.limsup` on `[0, 1]`)**. -/
theorem exists_trigPoly_lacunary_diophantine_lil_ereal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K : ℝ} (hK : 0 < K) :
    ∃ (f : ℝ → ℝ) (n : ℕ → ℕ),
      IsRealTrigPoly f ∧
      ∫ x in Set.Icc (0 : ℝ) 1, f x = 0 ∧
      0 < K * (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ∧
      (∀ k ≥ 1, 0 < n k) ∧
      (∃ q > (1 : ℝ), ∀ k ≥ 1, q * (n k : ℝ) ≤ (n (k + 1) : ℝ)) ∧
      (∀ ⦃a b : ℕ⦄, 1 ≤ a → 1 ≤ b → a ≠ b →
        ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ c : ℤ, 0 ≤ c →
          (diophantineCount n N a b c : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) ∧
      (∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
        ((K * (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal : ℝ) : EReal) ≤
          Filter.limsup (fun N : ℕ ↦
            ((|∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * x)| /
              Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ))) : ℝ) : EReal)) atTop) := by
  obtain ⟨hf, hmean, hpos_norm, hn_pos, hgap, hdio⟩ := main_witness_props hε0 hε1 hK
  obtain ⟨hR2, hR17, hR16⟩ := chooseRStrong_spec ε
  refine ⟨dyadicCosinePoly (chooseD ε K), nSeq (chooseRStrong ε) ε,
    hf, hmean, hpos_norm, hn_pos, hgap, hdio, ?_⟩
  have hK_le :
      K * (eLpNorm (dyadicCosinePoly (chooseD ε K)) 2
        (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ≤
        ((chooseD ε K : ℝ) * Real.sqrt ε / 2 - 2) *
          Real.sqrt (((chooseRStrong ε : ℝ) - 1) / (chooseRStrong ε : ℝ)) -
          (chooseD ε K : ℝ) / Real.sqrt (2 * (chooseRStrong ε : ℝ)) := by
    rw [eLpNorm_two_dyadicCosinePoly_toReal, ← mul_div_assoc]
    exact (mul_sqrt_chooseD_div_sqrt_two_lt hε0 K).le.trans
      (div_four_sub_two_le_limit_expr (chooseD ε K) hε0 hR17 hR16)
  have hae_I := ae_limsup_ereal_abs_sum_nSeq_dyadicCosinePoly_ge
    (d := chooseD ε K) (R := chooseRStrong ε) (one_le_chooseD ε K) hR2 hε0 hε1.le
  refine ae_unitInterval_to_restrict_Icc (hae_I.mono fun _ hge ↦ ?_)
  exact (EReal.coe_le_coe_iff.mpr hK_le).trans hge

/-- **Theorem 1 (`\label{th1}` and `\label{dio_LIL_2}`, on `(unitInterval, volume)`)**. -/
theorem exists_trigPoly_lacunary_diophantine_lil_unitInterval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K : ℝ} (hK : 0 < K) :
    ∃ (f : ℝ → ℝ) (n : ℕ → ℕ),
      IsRealTrigPoly f ∧
      (∫ x : unitInterval, f (x : ℝ)) = 0 ∧
      0 < K * (eLpNorm (fun x : unitInterval ↦ f (x : ℝ)) 2 volume).toReal ∧
      (∀ k ≥ 1, 0 < n k) ∧
      Real.IsLacunarySeq (fun k : ℕ ↦ (n (k + 1) : ℝ)) ∧
      (∀ ⦃a b : ℕ⦄, 1 ≤ a → 1 ≤ b → a ≠ b →
        ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ c : ℤ, 0 ≤ c →
          (diophantineCount n N a b c : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) ∧
      (∀ᵐ x : unitInterval ∂volume,
        IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * (x : ℝ))| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
        K * (eLpNorm (fun x : unitInterval ↦ f (x : ℝ)) 2 volume).toReal ≤
          Filter.limsup (fun N : ℕ ↦
            |∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * (x : ℝ))| /
              Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop) := by
  let d : ℕ := chooseD ε K
  let R : ℕ := chooseRStrong ε
  have hd : 1 ≤ d := one_le_chooseD ε K
  obtain ⟨hR2, hR17, hR16⟩ := chooseRStrong_spec ε
  refine ⟨dyadicCosinePoly d, nSeq R ε,
    isRealTrigPoly_dyadicCosinePoly d,
    integral_unitInterval_dyadicCosinePoly d,
    mul_pos hK (eLpNorm_two_unitInterval_dyadicCosinePoly_toReal_pos hd),
    fun _ hk ↦ nSeq_pos R ε hk,
    isLacunarySeq_nSeq_succ hR2 hε0.le,
    fun a b ha hb hab ↦ ?_,
    ?_⟩
  · obtain ⟨C, hC_pos, hC⟩ := exists_diophantineCount_nSeq_le hR2 hε0.le hε1.le ha hb hab
    exact ⟨C, hC_pos, fun N hN c _ ↦ hC N hN c⟩
  · have hK_lt :
        K * (eLpNorm (fun x : unitInterval ↦ dyadicCosinePoly d (x : ℝ)) 2 volume).toReal <
          (d : ℝ) * Real.sqrt ε / 4 - 2 := by
      rw [eLpNorm_two_unitInterval_dyadicCosinePoly_toReal, ← mul_div_assoc]
      exact mul_sqrt_chooseD_div_sqrt_two_lt hε0 K
    refine (ae_limsup_real_abs_sum_ge_div_four_of_sixteen_div_lt
      (d := d) (R := R) hd hε0 hε1.le hR17 hR16).mono fun _ ⟨hbdd, hge⟩ ↦ ⟨hbdd, ?_⟩
    exact hK_lt.le.trans hge

/-- Active concrete witness for Theorem 1 at `ε = 1 / 2 ∈ (0, 1)` and `K = 2 > 1` (strictly
exceeding the classical independent Hartman–Wintner constant `1`), simultaneously exhibiting a
mean-zero trigonometric polynomial `f`, a Hadamard lacunary sequence `n`, the `O(N / (log N)^{1/2})`
Diophantine bound at `(a, b) = (2, 1)`, and a point `x ∈ [0, 1]` where the normalized `limsup` is
finite and at least `2 ‖f‖₂ > 0`. -/
theorem exists_mainTheorem_witness_half :
    ∃ (f : ℝ → ℝ) (n : ℕ → ℕ) (x : ℝ),
      x ∈ Set.Icc (0 : ℝ) 1 ∧
      IsRealTrigPoly f ∧
      ∫ t in Set.Icc (0 : ℝ) 1, f t = 0 ∧
      0 < (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ∧
      (∀ k ≥ 1, 0 < n k) ∧
      (∃ q > (1 : ℝ), ∀ k ≥ 1, q * (n k : ℝ) ≤ (n (k + 1) : ℝ)) ∧
      (∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ c : ℤ, 0 ≤ c →
        (diophantineCount n N 2 1 c : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦
        |∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * x)| /
          Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      2 * (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal ≤
        Filter.limsup (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, f ((n k : ℝ) * x)| /
            Real.sqrt (2 * (N : ℝ) * Real.log (Real.log (N : ℝ)))) atTop := by
  obtain ⟨f, n, hf, hmean, h2norm_pos, hpos, hgap, hdio, hae⟩ :=
    exists_trigPoly_lacunary_diophantine_lil (ε := 1 / 2) (by norm_num) (by norm_num)
      (K := 2) (by norm_num)
  obtain ⟨C, hC_pos, hC⟩ := hdio (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 2 ≠ 1)
  have hvol_ne : (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have : Filter.NeBot (ae (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    ae_neBot.mpr (fun h0 ↦ hvol_ne (by simp [h0]))
  obtain ⟨x, hx_mem, hbdd, hlim⟩ := (ae_restrict_mem measurableSet_Icc |>.and hae).exists
  have hnorm_pos : 0 < (eLpNorm f 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).toReal := by
    linarith
  refine ⟨f, n, x, hx_mem, hf, hmean, hnorm_pos, hpos, hgap,
    ⟨C, hC_pos, fun N hN c hc ↦ ?_⟩, hbdd, hlim⟩
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [h12] using hC N hN c hc

end Papers.arxiv_2310_20257
