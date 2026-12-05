module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Arag\~ao, Maur\'icio Collares,
   Gabriel Dahia, Jo\~ao Pedro Marciano, "The diameter of randomly twisted hypercubes",
   arXiv:2306.01728 (v2), https://arxiv.org/abs/2306.01728v2 (DOI:
   https://doi.org/10.1016/j.ejc.2024.104078). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2306_01728.Defs

import Papers.arxiv_2306_01728.BallBounds
import Papers.arxiv_2306_01728.Deterministic
import Papers.arxiv_2306_01728.Probability
import Papers.arxiv_2306_01728.Quasirandomness

/-!
# The Diameter of Randomly Twisted Hypercubes

Asymptotic diameter theorems for random twisted hypercubes $\mathbf{G}_n$, proving
$\mathrm{diam}(\mathbf{G}_n) = (1 + o(1)) n / \log_2 n$ with high probability, the sharpened
$O(n \log_2 \log_2 n / (\log_2 n)^2)$ deviation remark, the deterministic lower bound lifted to
probability $1$, and the specializations to the random duplicube and independent twisted hypercube
(`arXiv:2306.01728v2`, `main.tex`).

## Main declarations

* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_sub_one_div_logb_le_diam`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.tendsto_eventProb_sub_one_div_logb_le_diam`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_remark_uniform`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_remark`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_tendsto`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_tendsto_lt`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_tendsto_two_sided`
* `Papers.arxiv_2306_01728.duplicubeSeq_diameter_tendsto`
* `Papers.arxiv_2306_01728.indepTwistedHypercubeSeq_diameter_tendsto`

## Source correspondence

* `main.tex`:
  * Deterministic lower bound $(n - 1) / \log_2 n \le \mathrm{diam}(\mathbf{G}_n)$ (Section 1,
    lines 63 and 93; Section 2, line 245):
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_sub_one_div_logb_le_diam`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.tendsto_eventProb_sub_one_div_logb_le_diam`.
  * Sharpened deviation bound $\mathrm{diam}(\mathbf{G}_n) = n / \log_2 n +
    O(n \log_2 \log_2 n / (\log_2 n)^2)$ w.h.p. (Section 2, `Remark`, lines 272–276):
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_remark_uniform`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_remark`.
  * Main theorem `\label{thm:diam}`: $\mathrm{diam}(\mathbf{G}_n) = (1 + o(1)) n / \log_2 n$ w.h.p.
    for any joint distribution (Abstract, lines 64–66; Section 1, lines 99–103; Section 2,
    lines 244–270):
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_tendsto`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_tendsto_lt`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.diameter_tendsto_two_sided`.
  * Specializations to the random duplicube and independent twisted hypercube (Section 1,
    lines 80–82 and 95):
    `Papers.arxiv_2306_01728.duplicubeSeq_diameter_tendsto`,
    `Papers.arxiv_2306_01728.indepTwistedHypercubeSeq_diameter_tendsto`.
-/

public section

namespace Papers.arxiv_2306_01728

open scoped Topology
open SimpleGraph

/-! ### Threshold sequences and asymptotic estimates -/

private noncomputable def diamN0 (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) / (Real.logb 2 n) ^ 2)

private noncomputable def diamT (n : ℕ) : ℕ :=
  Nat.floor (Real.logb 2 (diamN0 n) / (4 * Real.logb 2 (Real.logb 2 (diamN0 n))))

private lemma isLittleO_logb_rpow (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun n : ℕ ↦ (Real.logb 2 n) ^ r) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ s) := by
  have hbase :
      (fun x : ℝ ↦ ((Real.log 2)⁻¹) ^ r * (Real.log x) ^ r) =o[Filter.atTop]
        (fun x : ℝ ↦ x ^ s) :=
    (isLittleO_log_rpow_rpow_atTop r hs).const_mul_left (((Real.log 2)⁻¹) ^ r)
  have hreal : (fun x : ℝ ↦ (Real.logb 2 x) ^ r) =o[Filter.atTop] (fun x : ℝ ↦ x ^ s) := by
    refine hbase.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog2 : 0 ≤ (Real.log 2)⁻¹ := (inv_pos.mpr (Real.log_pos one_lt_two)).le
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    rw [← Real.log_div_log, div_eq_inv_mul, Real.mul_rpow hlog2 hlogx]
  exact hreal.comp_tendsto tendsto_natCast_atTop_atTop

private lemma tendsto_diamN0_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (diamN0 n : ℝ)) Filter.atTop Filter.atTop := by
  have hbound := (isLittleO_logb_rpow 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 / 2 : ℝ) ≤ (diamN0 n : ℝ) := by
    filter_upwards [hbound, Filter.eventually_ge_atTop 2] with n hn_o hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.logb 2 n :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hpow2 : (Real.logb 2 n) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ‖(Real.logb 2 n) ^ (2 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ := hn_o
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h1
      simpa [Real.rpow_natCast] using h1
    have hrpow_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hdiv : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (Real.logb 2 n) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlog_pos 2)]
      calc (n : ℝ) ^ (1 / 2 : ℝ) * (Real.logb 2 n) ^ 2
          ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) := hrpow_sq
    exact hdiv.trans (Nat.le_ceil _)
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  exact Filter.tendsto_atTop_mono' Filter.atTop hev hsqrt

private lemma tendsto_logb_logb_div_logb :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 n) / Real.logb 2 n)
      Filter.atTop (𝓝 0) :=
  (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)

private lemma tendsto_div_four_mul_logb_atTop :
    Filter.Tendsto (fun x : ℝ ↦ x / (4 * Real.logb 2 x)) Filter.atTop Filter.atTop := by
  have hzero : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_pos (Real.logb_pos (by norm_num) (by linarith)) (by linarith)
  have hinv : Filter.Tendsto (fun x : ℝ ↦ x / Real.logb 2 x) Filter.atTop Filter.atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hzero).congr fun x ↦ ?_
    simp [inv_div]
  have hmul :
      Filter.Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) * (x / Real.logb 2 x))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hinv
  refine hmul.congr fun x ↦ ?_
  ring

private lemma four_le_logb_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 4 ≤ Real.logb 2 x := by
  calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        norm_num
    _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num; exact hx)

private lemma two_le_logb_of_four_le {x : ℝ} (hx : 4 ≤ x) : 2 ≤ Real.logb 2 x := by
  calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        norm_num
    _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num; exact hx)

private lemma diamT_pow_le_of_le {m : ℕ} (hm : 16 ≤ m)
    (ht : 1 ≤ Nat.floor (Real.logb 2 m / (4 * Real.logb 2 (Real.logb 2 m)))) :
    4 * (Nat.floor (Real.logb 2 m / (4 * Real.logb 2 (Real.logb 2 m)))) ^
      (2 * Nat.floor (Real.logb 2 m / (4 * Real.logb 2 (Real.logb 2 m)))) ≤ m := by
  let t : ℕ := Nat.floor (Real.logb 2 m / (4 * Real.logb 2 (Real.logb 2 m)))
  let Lm : ℝ := Real.logb 2 m
  let L2m : ℝ := Real.logb 2 Lm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h16m : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hLm4 : 4 ≤ Lm := four_le_logb_of_sixteen_le h16m
  have hL2m2 : 2 ≤ L2m := two_le_logb_of_four_le hLm4
  have hLm_pos : 0 < Lm := by linarith
  have hL2m_pos : 0 < L2m := by linarith
  have hratio_nonneg : 0 ≤ Lm / (4 * L2m) := by positivity
  have ht_le_ratio : (t : ℝ) ≤ Lm / (4 * L2m) := Nat.floor_le hratio_nonneg
  have ht_le_Lm : (t : ℝ) ≤ Lm := by
    have hden : 1 ≤ 4 * L2m := by linarith
    calc (t : ℝ) ≤ Lm / (4 * L2m) := ht_le_ratio
      _ ≤ Lm / 1 := div_le_div_of_nonneg_left hLm_pos.le zero_lt_one hden
      _ = Lm := div_one Lm
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlogt_nonneg : 0 ≤ Real.logb 2 t := Real.logb_nonneg one_lt_two (by exact_mod_cast ht)
  have hlogt_le : Real.logb 2 t ≤ L2m :=
    Real.logb_le_logb_of_le one_lt_two ht_pos ht_le_Lm
  have hprod_le : ((2 * t : ℕ) : ℝ) * Real.logb 2 t ≤ (1 / 2 : ℝ) * Lm := by
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := ht_pos.le
    calc ((2 * t : ℕ) : ℝ) * Real.logb 2 t
        = 2 * (t : ℝ) * Real.logb 2 t := by push_cast; ring
      _ ≤ 2 * (Lm / (4 * L2m)) * L2m := by
          gcongr
      _ = (1 / 2 : ℝ) * Lm := by
          field_simp
          ring
  have hpow_pos : 0 < (t : ℝ) ^ (2 * t) := pow_pos ht_pos _
  have hpow_le_sqrt : (t : ℝ) ^ (2 * t) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (t : ℝ) ^ (2 * t) = (2 : ℝ) ^ Real.logb 2 ((t : ℝ) ^ (2 * t)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hpow_pos).symm
    have h2 : Real.logb 2 ((t : ℝ) ^ (2 * t)) ≤ (1 / 2 : ℝ) * Lm := by
      rw [Real.logb_pow]
      exact hprod_le
    have h3 : (2 : ℝ) ^ Real.logb 2 ((t : ℝ) ^ (2 * t)) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * Lm) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    have h4 : (2 : ℝ) ^ ((1 / 2 : ℝ) * Lm) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm_pos]
    exact h1.trans_le (h3.trans_eq h4)
  have h4_le_sqrt : (4 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h4eq : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h16, ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4eq]
    exact Real.rpow_le_rpow (by norm_num) h16m (by norm_num)
  have hreal : 4 * (t : ℝ) ^ (2 * t) ≤ (m : ℝ) := by
    calc 4 * (t : ℝ) ^ (2 * t)
        ≤ 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (m : ℝ) := by
          rw [← Real.rpow_add hm_pos]
          norm_num
  exact_mod_cast hreal

private lemma eventually_diam_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      16 ≤ n ∧
      16 ≤ diamN0 n ∧
      diamN0 n ≤ n ∧
      1 ≤ (n : ℝ) / (Real.logb 2 n) ^ 2 ∧
      (n : ℝ) ≤ (diamN0 n : ℝ) ^ (3 / 2 : ℝ) ∧
      6 ≤ Real.logb 2 (diamN0 n) / (4 * Real.logb 2 (Real.logb 2 (diamN0 n))) ∧
      4 * (diamT n) ^ (2 * diamT n) ≤ diamN0 n ∧
      2 * Real.logb 2 (Real.logb 2 n) ≤ (1 / 2) * Real.logb 2 n := by
  have hev_n16 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ n := Filter.eventually_ge_atTop 16
  have hev_n016 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ diamN0 n := by
    filter_upwards [tendsto_diamN0_atTop.eventually (Filter.eventually_ge_atTop (16 : ℝ))]
      with n hn
    exact_mod_cast hn
  have hev_pow2 := (isLittleO_logb_rpow 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
  have hev_pow3 := (isLittleO_logb_rpow 3 (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one
  have hev_t :
      ∀ᶠ n : ℕ in Filter.atTop,
        6 ≤ Real.logb 2 (diamN0 n) / (4 * Real.logb 2 (Real.logb 2 (diamN0 n))) :=
    (tendsto_div_four_mul_logb_atTop.comp
      ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_diamN0_atTop)).eventually
      (Filter.eventually_ge_atTop (6 : ℝ))
  have hev_l2 :
      ∀ᶠ n : ℕ in Filter.atTop,
        Real.logb 2 (Real.logb 2 n) / Real.logb 2 n ≤ (1 / 4 : ℝ) :=
    (tendsto_logb_logb_div_logb.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono
      fun _ h ↦ h.le
  filter_upwards [hev_n16, hev_n016, hev_pow2, hev_pow3, hev_t, hev_l2] with
    n hn16 hn016 hp2 hp3 ht6 hl2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge4 : 4 ≤ Real.logb 2 n := four_le_logb_of_sixteen_le (by exact_mod_cast hn16)
  have hL_pos : 0 < Real.logb 2 n := by linarith
  have hn0_le_n : diamN0 n ≤ n := by
    have hL1 : (1 : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
    have hdiv : (n : ℝ) / (Real.logb 2 n) ^ 2 ≤ (n : ℝ) :=
      div_le_self hn_pos.le hL1
    exact Nat.ceil_le.mpr hdiv
  have hlog2_le_sqrt : (Real.logb 2 n) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ‖(Real.logb 2 n) ^ (2 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ := hp2
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h1
    simpa [Real.rpow_natCast] using h1
  have hsqrt_le_n : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have h1_le_div : 1 ≤ (n : ℝ) / (Real.logb 2 n) ^ 2 := by
    rw [one_le_div (pow_pos hL_pos 2)]
    exact hlog2_le_sqrt.trans hsqrt_le_n
  have hlog3_le_sqrt : (Real.logb 2 n) ^ 3 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ‖(Real.logb 2 n) ^ (3 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ := hp3
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h1
    simpa [Real.rpow_natCast] using h1
  have hn_le_rpow32 : (n : ℝ) ≤ (diamN0 n : ℝ) ^ (3 / 2 : ℝ) := by
    have hmul : (n : ℝ) * (Real.logb 2 n) ^ 3 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      calc (n : ℝ) * (Real.logb 2 n) ^ 3
          ≤ (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog3_le_sqrt hn_pos.le
        _ = (n : ℝ) ^ (1 + (1 / 2 : ℝ)) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
        _ = (n : ℝ) ^ (3 / 2 : ℝ) := by norm_num
    have hden_eq : ((Real.logb 2 n) ^ 2) ^ (3 / 2 : ℝ) = (Real.logb 2 n) ^ 3 := by
      rw [← Real.rpow_natCast (Real.logb 2 n) 2, ← Real.rpow_mul hL_pos.le]
      have h23 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) := by norm_num
      rw [h23, Real.rpow_natCast]
    have hdiv_le : (n : ℝ) ≤ ((n : ℝ) / (Real.logb 2 n) ^ 2) ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow hn_pos.le (pow_nonneg hL_pos.le 2), hden_eq,
        le_div_iff₀ (pow_pos hL_pos 3)]
      exact hmul
    have hceil : (n : ℝ) / (Real.logb 2 n) ^ 2 ≤ (diamN0 n : ℝ) := Nat.le_ceil _
    exact hdiv_le.trans (Real.rpow_le_rpow (by positivity) hceil (by norm_num))
  have ht1 : 1 ≤ diamT n := Nat.le_floor (by linarith)
  have h4t : 4 * (diamT n) ^ (2 * diamT n) ≤ diamN0 n := diamT_pow_le_of_le hn016 ht1
  have h2l2 : 2 * Real.logb 2 (Real.logb 2 n) ≤ (1 / 2) * Real.logb 2 n := by
    have hdiv := (div_le_iff₀ hL_pos).mp hl2
    linarith
  exact ⟨hn16, hn016, hn0_le_n, h1_le_div, hn_le_rpow32, ht6, h4t, h2l2⟩

private lemma tendsto_add_one_mul_exp_neg :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-(n : ℝ))) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 : ℝ) zero_lt_one
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x _
    simp [Real.rpow_one]
  have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hsum : Filter.Tendsto (fun x : ℝ ↦ (x + 1) * Real.exp (-x)) Filter.atTop (𝓝 0) := by
    simpa [add_mul, one_mul, add_zero] using h1.add h0
  exact hsum.comp tendsto_natCast_atTop_atTop

/-! ### Deterministic lower bound lifted to probability 1 -/

/-- For every `n ≥ 2`, a random twisted hypercube `μ n` satisfies the deterministic lower bound
`((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ)` with probability `1`. -/
theorem IsTwistedHypercubeSeq.eventProb_sub_one_div_logb_le_diam
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {n : ℕ} (hn : 2 ≤ n) :
    eventProb (μ n) {G | ((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ)} = 1 := by
  let s : Set (SimpleGraph (Fin n → Bool)) :=
    {G | ((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ)}
  have hsub : Set.univ ∩ (μ n).support ⊆ s := fun G hG ↦
    IsTwistedHypercube.sub_one_div_logb_le_diam hn (hμ.isTwistedHypercube_of_mem_support n G hG.2)
  have hge : 1 ≤ eventProb (μ n) s := by
    simpa [eventProb_univ] using eventProb_mono_of_support (μ n) hsub
  exact le_antisymm (eventProb_le_one (μ n) s) hge

/-- Asymptotically as `n → ∞`, `((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ)` holds with
probability tending to `1`. -/
theorem IsTwistedHypercubeSeq.tendsto_eventProb_sub_one_div_logb_le_diam
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ) :
    Filter.Tendsto
      (fun n : ℕ ↦ eventProb (μ n) {G | ((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ)})
      Filter.atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (hμ.eventProb_sub_one_div_logb_le_diam hn).symm

/-! ### Deterministic remark bound on the quasirandom event -/

private lemma abs_diam_sub_div_logb_le_of_good {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G)
    (hn16 : 16 ≤ n) (hn016 : 16 ≤ diamN0 n) (hn0_le : diamN0 n ≤ n)
    (h1_le : 1 ≤ (n : ℝ) / (Real.logb 2 n) ^ 2)
    (ht6 : 6 ≤ Real.logb 2 (diamN0 n) / (4 * Real.logb 2 (Real.logb 2 (diamN0 n))))
    (h2l2 : 2 * Real.logb 2 (Real.logb 2 n) ≤ (1 / 2) * Real.logb 2 n)
    (hE : ∀ k ∈ Finset.Icc (diamN0 n) n, G ∈ quasirandomEvent n k (diamT n)) :
    |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤
      128 * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2) := by
  let L : ℝ := Real.logb 2 n
  let L2 : ℝ := Real.logb 2 L
  let L₀ : ℝ := Real.logb 2 (diamN0 n)
  let L₀2 : ℝ := Real.logb 2 L₀
  let t : ℕ := diamT n
  let E : ℝ := (n : ℝ) * L2 / L ^ 2
  have hn2 : 2 ≤ n := by omega
  have hn0_pos : (0 : ℝ) < (diamN0 n : ℝ) := by exact_mod_cast (by omega : 0 < diamN0 n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge4 : 4 ≤ L := four_le_logb_of_sixteen_le (by exact_mod_cast hn16)
  have hL2_ge2 : 2 ≤ L2 := two_le_logb_of_four_le hL_ge4
  have hL₀_ge4 : 4 ≤ L₀ := four_le_logb_of_sixteen_le (by exact_mod_cast hn016)
  have hL₀2_ge2 : 2 ≤ L₀2 := two_le_logb_of_four_le hL₀_ge4
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L2 := by linarith
  have hL₀_pos : 0 < L₀ := by linarith
  have hL₀2_pos : 0 < L₀2 := by linarith
  have hL₀_le_L : L₀ ≤ L :=
    Real.logb_le_logb_of_le (by norm_num) hn0_pos (by exact_mod_cast hn0_le)
  have hL₀2_le_L2 : L₀2 ≤ L2 := Real.logb_le_logb_of_le (by norm_num) hL₀_pos hL₀_le_L
  have hL_sub_le_L₀ : L - 2 * L2 ≤ L₀ := by
    have hdiv_pos : 0 < (n : ℝ) / L ^ 2 := div_pos hn_pos (pow_pos hL_pos 2)
    have hlog_div : Real.logb 2 ((n : ℝ) / L ^ 2) ≤ L₀ :=
      Real.logb_le_logb_of_le (by norm_num) hdiv_pos (Nat.le_ceil _)
    have hlog_eq : Real.logb 2 ((n : ℝ) / L ^ 2) = L - 2 * L2 := by
      rw [Real.logb_div hn_pos.ne' (pow_ne_zero 2 hL_pos.ne'), Real.logb_pow]
      push_cast
      rfl
    linarith
  have hhalf_L_le_L₀ : (1 / 2 : ℝ) * L ≤ L₀ := by linarith
  have hL_le_n : L ≤ (n : ℝ) := by
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hlog := Real.logb_le_logb_of_le one_lt_two hn_pos hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  have hE_pos : 0 < E := by positivity
  have hlower : (n : ℝ) / L - (G.diam : ℝ) ≤ 128 * E := by
    have hdiam_lo : ((n : ℝ) - 1) / L ≤ (G.diam : ℝ) :=
      IsTwistedHypercube.sub_one_div_logb_le_diam hn2 hG
    have h1_div_L : 1 / L ≤ E := by
      have hmul : L ≤ (n : ℝ) * L2 := by
        calc L = L * 1 := (mul_one L).symm
          _ ≤ (n : ℝ) * L2 := mul_le_mul hL_le_n (by linarith) zero_le_one hn_pos.le
      rw [show (1 / L : ℝ) = L / L ^ 2 by field_simp]
      exact div_le_div_of_nonneg_right hmul (sq_nonneg L)
    have hgap : (n : ℝ) / L - ((n : ℝ) - 1) / L = 1 / L := by ring
    linarith
  have ht6' : 6 ≤ t := Nat.le_floor (by exact_mod_cast ht6)
  have ht3 : 3 ≤ t := by omega
  have hdiam_hi :
      (G.diam : ℝ) ≤
        (diamN0 n : ℝ) + ((t : ℝ) + 1) / ((t : ℝ) - 2) * ((n : ℝ) / L₀) :=
    IsTwistedHypercube.diam_le_of_forall_mem_quasirandomEvent
      (by omega : 2 ≤ diamN0 n) hn0_le ht3 hG hE
  have hn0_bound : (diamN0 n : ℝ) ≤ 2 * E := by
    have hceil_lt : (diamN0 n : ℝ) < (n : ℝ) / L ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn0_le2 : (diamN0 n : ℝ) ≤ 2 * ((n : ℝ) / L ^ 2) := by linarith
    have h2div : 2 * ((n : ℝ) / L ^ 2) ≤ 2 * E := by
      have hmul : (n : ℝ) / L ^ 2 ≤ E := by
        have h1L2 : (1 : ℝ) ≤ L2 := by linarith
        have hnum : (n : ℝ) ≤ (n : ℝ) * L2 := le_mul_of_one_le_right hn_pos.le h1L2
        exact div_le_div_of_nonneg_right hnum (sq_nonneg L)
      linarith
    exact hn0_le2.trans h2div
  have hL₀_diff_bound : (n : ℝ) / L₀ - (n : ℝ) / L ≤ 4 * E := by
    have hdiff_eq : (n : ℝ) / L₀ - (n : ℝ) / L = (n : ℝ) * (L - L₀) / (L₀ * L) := by
      field_simp
    rw [hdiff_eq]
    have hnum_le : (n : ℝ) * (L - L₀) ≤ (n : ℝ) * (2 * L2) :=
      mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
    have hden_ge : (1 / 2 : ℝ) * L ^ 2 ≤ L₀ * L := by
      calc (1 / 2 : ℝ) * L ^ 2 = ((1 / 2 : ℝ) * L) * L := by ring
        _ ≤ L₀ * L := mul_le_mul_of_nonneg_right hhalf_L_le_L₀ hL_pos.le
    have hfrac : (n : ℝ) * (L - L₀) / (L₀ * L) ≤ (n : ℝ) * (2 * L2) / ((1 / 2 : ℝ) * L ^ 2) :=
      div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    refine hfrac.trans_eq ?_
    dsimp only [E]
    ring
  have ht2_gt : L / (16 * L2) ≤ (t : ℝ) - 2 := by
    let r : ℝ := L₀ / (4 * L₀2)
    have hr_lt : r < (t : ℝ) + 1 := Nat.lt_floor_add_one r
    have hr_ge : 6 ≤ r := ht6
    have hr_half : r / 2 ≤ (t : ℝ) - 2 := by linarith
    have hL_div_le : L / (16 * L2) ≤ r / 2 := by
      have hr2 : r / 2 = L₀ / (8 * L₀2) := by dsimp only [r]; ring
      rw [hr2]
      calc L / (16 * L2) = ((1 / 2 : ℝ) * L) / (8 * L2) := by ring
        _ ≤ L₀ / (8 * L2) := div_le_div_of_nonneg_right hhalf_L_le_L₀ (by positivity)
        _ ≤ L₀ / (8 * L₀2) :=
            div_le_div_of_nonneg_left hL₀_pos.le (by positivity) (by linarith)
    exact hL_div_le.trans hr_half
  have hrem_bound : 3 / ((t : ℝ) - 2) * ((n : ℝ) / L₀) ≤ 96 * E := by
    have h3_le : 3 / ((t : ℝ) - 2) ≤ 48 * L2 / L := by
      have hpos_frac : 0 < L / (16 * L2) := by positivity
      calc 3 / ((t : ℝ) - 2) ≤ 3 / (L / (16 * L2)) :=
            div_le_div_of_nonneg_left (by norm_num) hpos_frac ht2_gt
        _ = 48 * L2 / L := by field_simp; ring
    have hnL₀_le : (n : ℝ) / L₀ ≤ 2 * (n : ℝ) / L := by
      calc (n : ℝ) / L₀ ≤ (n : ℝ) / ((1 / 2 : ℝ) * L) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hhalf_L_le_L₀
        _ = 2 * (n : ℝ) / L := by ring
    have ht2_pos : 0 < (t : ℝ) - 2 := by
      have ht6_r : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6'
      linarith
    calc 3 / ((t : ℝ) - 2) * ((n : ℝ) / L₀)
        ≤ (48 * L2 / L) * (2 * (n : ℝ) / L) :=
          mul_le_mul h3_le hnL₀_le (by positivity) (by positivity)
      _ = 96 * E := by dsimp only [E]; ring
  have hsplit : ((t : ℝ) + 1) / ((t : ℝ) - 2) = 1 + 3 / ((t : ℝ) - 2) := by
    have ht2_ne : (t : ℝ) - 2 ≠ 0 := by
      have ht6_r : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6'
      linarith
    field_simp
    ring
  have hupper : (G.diam : ℝ) - (n : ℝ) / L ≤ 128 * E := by
    rw [hsplit] at hdiam_hi
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Sharpened deviation remark and main diameter theorem -/

/-- Uniform `Remark` (`main.tex` lines 272–276): there exists a universal constant `C > 0`
(namely `C = 128`) such that for every sequence of random twisted hypercubes `μ`,
`|(G.diam : ℝ) - n / logb 2 n| ≤ C * (n * logb 2 (logb 2 n) / (logb 2 n) ^ 2)` holds with
probability tending to `1`. -/
theorem IsTwistedHypercubeSeq.diameter_remark_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))},
      IsTwistedHypercubeSeq μ →
        Filter.Tendsto
          (fun n : ℕ ↦ eventProb (μ n)
            {G | |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤
              C * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2)})
          Filter.atTop (𝓝 1) := by
  refine ⟨128, by norm_num, fun {μ} hμ ↦ ?_⟩
  let remarkEvent (n : ℕ) : Set (SimpleGraph (Fin n → Bool)) :=
    {G | |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤
      128 * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2)}
  have hcompl_le :
      ∀ᶠ n : ℕ in Filter.atTop,
        eventProb (μ n) (remarkEvent n)ᶜ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) := by
    filter_upwards [eventually_diam_bounds, hμ.eventProb_compl_quasirandomEvent_eventually] with
      n ⟨hn16, hn016, hn0_le, h1_le, hn_rpow, ht6, h4t, h2l2⟩ hwhp
    let badUnion : Set (SimpleGraph (Fin n → Bool)) :=
      ⋃ k ∈ Finset.Icc (diamN0 n) n, (quasirandomEvent n k (diamT n))ᶜ
    have hsub_compl : (remarkEvent n)ᶜ ∩ (μ n).support ⊆ badUnion := by
      rintro G ⟨hnot_rem, hsupp⟩
      by_contra hnot_bad
      have hE : ∀ k ∈ Finset.Icc (diamN0 n) n, G ∈ quasirandomEvent n k (diamT n) := by
        intro k hk
        by_contra hk_bad
        exact hnot_bad (Set.mem_biUnion hk hk_bad)
      have hG : IsTwistedHypercube G := hμ.isTwistedHypercube_of_mem_support n G hsupp
      exact hnot_rem (abs_diam_sub_div_logb_le_of_good hG hn16 hn016 hn0_le h1_le ht6 h2l2 hE)
    have hmono : eventProb (μ n) (remarkEvent n)ᶜ ≤ eventProb (μ n) badUnion :=
      eventProb_mono_of_support (μ n) hsub_compl
    have hunion :
        eventProb (μ n) badUnion ≤
          ∑ k ∈ Finset.Icc (diamN0 n) n, eventProb (μ n) (quasirandomEvent n k (diamT n))ᶜ :=
      eventProb_biUnion_finset_le (μ n) (Finset.Icc (diamN0 n) n) _
    have ht3 : 3 ≤ diamT n := by
      have ht6' : 6 ≤ diamT n := Nat.le_floor (by exact_mod_cast ht6)
      omega
    have hterm :
        ∀ k ∈ Finset.Icc (diamN0 n) n,
          eventProb (μ n) (quasirandomEvent n k (diamT n))ᶜ ≤ Real.exp (-(n : ℝ)) := by
      intro k hk
      obtain ⟨hn0k, hkn⟩ := Finset.mem_Icc.mp hk
      have hk4t : 4 * (diamT n) ^ (2 * diamT n) ≤ k := h4t.trans hn0k
      have hk_div : (n : ℝ) / (Real.logb 2 n) ^ 2 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn0k)
      have hwhp_k := hwhp ht3 hk4t hkn hk_div
      have hn_le_k32 : (n : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
        have hn0_le_k : (diamN0 n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn0k
        exact hn_rpow.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hn0_le_k (by norm_num))
      exact hwhp_k.trans (Real.exp_le_exp.mpr (by linarith))
    have hsum_le :
        ∑ k ∈ Finset.Icc (diamN0 n) n, eventProb (μ n) (quasirandomEvent n k (diamT n))ᶜ ≤
          ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) := by
      calc ∑ k ∈ Finset.Icc (diamN0 n) n, eventProb (μ n) (quasirandomEvent n k (diamT n))ᶜ
          ≤ ∑ _k ∈ Finset.Icc (diamN0 n) n, Real.exp (-(n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Icc (diamN0 n) n).card : ℝ) * Real.exp (-(n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) := by
            have hcard_le : (Finset.Icc (diamN0 n) n).card ≤ n + 1 := by
              rw [Nat.card_Icc]
              omega
            have hcard_r : ((Finset.Icc (diamN0 n) n).card : ℝ) ≤ (n : ℝ) + 1 := by
              exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hcard_r (Real.exp_pos _).le
    exact hmono.trans (hunion.trans hsum_le)
  have hge :
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) ≤ eventProb (μ n) (remarkEvent n) := by
    filter_upwards [hcompl_le] with n hn
    have hcomp := eventProb_compl (μ n) (remarkEvent n)
    linarith
  have hle : ∀ᶠ n : ℕ in Filter.atTop, eventProb (μ n) (remarkEvent n) ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ eventProb_le_one (μ n) (remarkEvent n)
  have htend_lo :
      Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1) * Real.exp (-(n : ℝ))) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_add_one_mul_exp_neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds hge hle

/-- Dot-notable `Remark` (`main.tex` lines 272–276): for any sequence of random twisted hypercubes
`μ`, there exists `C > 0` such that
`|(G.diam : ℝ) - n / logb 2 n| ≤ C * (n * logb 2 (logb 2 n) / (logb 2 n) ^ 2)` holds with
probability tending to `1`. -/
theorem IsTwistedHypercubeSeq.diameter_remark
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ) :
    ∃ C : ℝ, 0 < C ∧ Filter.Tendsto
      (fun n : ℕ ↦ eventProb (μ n)
        {G | |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤
          C * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2)})
      Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, hunif⟩ := IsTwistedHypercubeSeq.diameter_remark_uniform
  exact ⟨C, hC, hunif hμ⟩

/-- Main theorem (`\label{thm:diam}`, `main.tex` lines 64–66 and 99–103): for any sequence of
random twisted hypercubes `μ` and any `ε > 0`, `|(G.diam : ℝ) / (n / logb 2 n) - 1| ≤ ε` holds
with probability tending to `1`. -/
theorem IsTwistedHypercubeSeq.diameter_tendsto
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ eventProb (μ n)
        {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε})
      Filter.atTop (𝓝 1) := by
  obtain ⟨C, hC, hrem⟩ := hμ.diameter_remark
  have hC_zero :
      Filter.Tendsto (fun n : ℕ ↦ C * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n))
        Filter.atTop (𝓝 0) := by
    simpa using tendsto_logb_logb_div_logb.const_mul C
  have hC_le :
      ∀ᶠ n : ℕ in Filter.atTop,
        C * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n) ≤ ε :=
    (hC_zero.eventually (Iio_mem_nhds hε)).mono fun _ h ↦ h.le
  have hge :
      ∀ᶠ n : ℕ in Filter.atTop,
        eventProb (μ n)
            {G | |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤
              C * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2)} ≤
          eventProb (μ n) {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε} := by
    filter_upwards [Filter.eventually_ge_atTop 2, hC_le] with n hn2 hCn
    refine eventProb_mono (μ n) fun G hG ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hL_pos : 0 < Real.logb 2 n :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hM_pos : 0 < (n : ℝ) / Real.logb 2 n := div_pos hn_pos hL_pos
    have hG' :
        |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤
          C * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2) := hG
    have hmul :
        C * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2) =
          (C * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n)) * ((n : ℝ) / Real.logb 2 n) := by
      ring
    have hbound :
        |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| ≤ ε * ((n : ℝ) / Real.logb 2 n) := by
      calc |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n|
          ≤ C * ((n : ℝ) * Real.logb 2 (Real.logb 2 n) / (Real.logb 2 n) ^ 2) := hG'
        _ = (C * (Real.logb 2 (Real.logb 2 n) / Real.logb 2 n)) *
              ((n : ℝ) / Real.logb 2 n) := hmul
        _ ≤ ε * ((n : ℝ) / Real.logb 2 n) := mul_le_mul_of_nonneg_right hCn hM_pos.le
    have hdiv_eq :
        |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| =
          |(G.diam : ℝ) - (n : ℝ) / Real.logb 2 n| / ((n : ℝ) / Real.logb 2 n) := by
      have hM_ne : (n : ℝ) / Real.logb 2 n ≠ 0 := hM_pos.ne'
      have hsub :
          (G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1 =
            ((G.diam : ℝ) - (n : ℝ) / Real.logb 2 n) / ((n : ℝ) / Real.logb 2 n) := by
        field_simp
      rw [hsub, abs_div, abs_of_pos hM_pos]
    change |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε
    rw [hdiv_eq, div_le_iff₀ hM_pos]
    exact hbound
  have hle :
      ∀ᶠ n : ℕ in Filter.atTop,
        eventProb (μ n) {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε} ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ eventProb_le_one (μ n) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hrem tendsto_const_nhds hge hle

/-- Strict-inequality form of `IsTwistedHypercubeSeq.diameter_tendsto`: for any sequence of
random twisted hypercubes `μ` and any `ε > 0`,
`|(G.diam : ℝ) / (n / logb 2 n) - 1| < ε` holds with probability tending to `1`. -/
theorem IsTwistedHypercubeSeq.diameter_tendsto_lt
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ eventProb (μ n)
        {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| < ε})
      Filter.atTop (𝓝 1) := by
  have hge :
      ∀ᶠ n : ℕ in Filter.atTop,
        eventProb (μ n)
            {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε / 2} ≤
          eventProb (μ n) {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| < ε} :=
    Filter.Eventually.of_forall fun n ↦
      eventProb_mono (μ n) fun _ hG ↦ lt_of_le_of_lt hG (half_lt_self hε)
  have hle :
      ∀ᶠ n : ℕ in Filter.atTop,
        eventProb (μ n) {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| < ε} ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ eventProb_le_one (μ n) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hμ.diameter_tendsto (half_pos hε)) tendsto_const_nhds hge hle

/-- Two-sided equivalent form of `IsTwistedHypercubeSeq.diameter_tendsto`: for any `ε > 0`,
`(1 - ε) * (n / logb 2 n) ≤ G.diam ≤ (1 + ε) * (n / logb 2 n)` holds with probability tending
to `1`. -/
theorem IsTwistedHypercubeSeq.diameter_tendsto_two_sided
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ eventProb (μ n)
        {G | (1 - ε) * ((n : ℝ) / Real.logb 2 n) ≤ (G.diam : ℝ) ∧
          (G.diam : ℝ) ≤ (1 + ε) * ((n : ℝ) / Real.logb 2 n)})
      Filter.atTop (𝓝 1) := by
  refine (hμ.diameter_tendsto hε).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hM_pos : 0 < (n : ℝ) / Real.logb 2 n := div_pos hn_pos hL_pos
  congr 1
  ext G
  simp only [Set.mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hle : 1 - ε ≤ (G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) := by linarith
      exact (le_div_iff₀ hM_pos).mp hle
    · have hle : (G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) ≤ 1 + ε := by linarith
      exact (div_le_iff₀ hM_pos).mp hle
  · rintro ⟨h1, h2⟩
    have hle1 : 1 - ε ≤ (G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) := (le_div_iff₀ hM_pos).mpr h1
    have hle2 : (G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) ≤ 1 + ε := (div_le_iff₀ hM_pos).mpr h2
    exact ⟨by linarith, by linarith⟩

/-- Specialization of `IsTwistedHypercubeSeq.diameter_tendsto` to the random duplicube
`Papers.arxiv_2306_01728.duplicubeSeq`. -/
theorem duplicubeSeq_diameter_tendsto {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ eventProb (duplicubeSeq n)
        {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε})
      Filter.atTop (𝓝 1) :=
  isTwistedHypercubeSeq_duplicubeSeq.diameter_tendsto hε

/-- Specialization of `IsTwistedHypercubeSeq.diameter_tendsto` to the independent twisted
hypercube `Papers.arxiv_2306_01728.indepTwistedHypercubeSeq`. -/
theorem indepTwistedHypercubeSeq_diameter_tendsto {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ eventProb (indepTwistedHypercubeSeq n)
        {G | |(G.diam : ℝ) / ((n : ℝ) / Real.logb 2 n) - 1| ≤ ε})
      Filter.atTop (𝓝 1) :=
  isTwistedHypercubeSeq_indepTwistedHypercubeSeq.diameter_tendsto hε

end Papers.arxiv_2306_01728
