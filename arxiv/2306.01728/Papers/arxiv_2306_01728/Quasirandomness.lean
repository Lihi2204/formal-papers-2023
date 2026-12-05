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

public import Papers.arxiv_2306_01728.Subcubes

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2306_01728.BallBounds
import Papers.arxiv_2306_01728.Deterministic
import Papers.arxiv_2306_01728.Probability

/-!
# Randomly Twisted Hypercubes: High-Probability Quasirandomness

High-probability quasirandomness bounds for Aragão, Collares, Dahia, and Marciano,
*The diameter of randomly twisted hypercubes* (`arXiv:2306.01728v2`,
`main.tex`, Section 2, lines 179–184 and 213–237).

## Main declarations

* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.
    eventProb_compl_quasirandomEvent_le_two_pow_mul_exp`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le`
* `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_eventually`

## Source correspondence

* `main.tex` (Section 2, lines 179–184 and 213–237):
  * Per-scale union bound $\mathbb{P}(E_{k,t}^c) \le 2^{2n} \exp(-2k^{3/2})$ (lines 220–235):
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.
      eventProb_compl_quasirandomEvent_le_two_pow_mul_exp`.
  * High-probability quasirandomness lemma `\label{lem:whp}` (lines 179–184, 234–236):
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le`,
    `Papers.arxiv_2306_01728.IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_eventually`.
-/

public section

namespace Papers.arxiv_2306_01728

open SimpleGraph

private lemma pow_div_le_choose {t k : ℕ} (ht0 : 0 < t) (htk : t ≤ k) :
    ((k : ℝ) / (t : ℝ)) ^ t ≤ (Nat.choose k t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have hfact_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  refine le_of_mul_le_mul_right ?_ hfact_pos
  have hfact_prod : (t.factorial : ℝ) = ∏ i ∈ Finset.range t, ((t - i : ℕ) : ℝ) := by
    have hdesc : t.factorial = ∏ i ∈ Finset.range t, (t - i) := by
      rw [← Nat.descFactorial_self t, Nat.descFactorial_eq_prod_range]
    exact_mod_cast hdesc
  have hchoose_prod :
      (Nat.choose k t : ℝ) * (t.factorial : ℝ) = ∏ i ∈ Finset.range t, ((k - i : ℕ) : ℝ) := by
    have hdesc : k.choose t * t.factorial = ∏ i ∈ Finset.range t, (k - i) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact_mod_cast hdesc
  have hpow_prod : ((k : ℝ) / (t : ℝ)) ^ t = ∏ _i ∈ Finset.range t, ((k : ℝ) / (t : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  have hlhs_prod :
      ((k : ℝ) / (t : ℝ)) ^ t * (t.factorial : ℝ) =
        ∏ i ∈ Finset.range t, ((k : ℝ) / (t : ℝ) * ((t - i : ℕ) : ℝ)) := by
    rw [hpow_prod, hfact_prod, ← Finset.prod_mul_distrib]
  rw [hlhs_prod, hchoose_prod]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _
    positivity
  · intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    have hik : i ≤ k := hit.le.trans htk
    rw [Nat.cast_sub hit.le, Nat.cast_sub hik]
    have hle_mul : (k : ℝ) * ((t : ℝ) - (i : ℝ)) ≤ ((k : ℝ) - (i : ℝ)) * (t : ℝ) := by
      have htk_r : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
      have hi_r : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
    have hdiv : (k : ℝ) / (t : ℝ) * ((t : ℝ) - (i : ℝ)) =
        ((k : ℝ) * ((t : ℝ) - (i : ℝ))) / (t : ℝ) := by
      ring
    rw [hdiv, div_le_iff₀ ht_pos]
    exact hle_mul

private lemma subcube_filter_card_ge {k t : ℕ} (ht : 3 ≤ t) (hk : 4 * t ^ (2 * t) ≤ k) :
    ∀ y : Fin (k - 1) → Bool,
      (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ (-((t : ℝ) - 2)) ≤
        ((Finset.univ.filter fun z : Fin (k - 1) → Bool ↦
          (maxDiffCoord z y : ℝ) ≤ (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k).card : ℝ) := by
  intro y
  have ht1 : 1 ≤ t := by omega
  have h2t : 6 ≤ 2 * t := by omega
  have h3_pow : 3 ^ 6 ≤ t ^ (2 * t) :=
    (Nat.pow_le_pow_left ht 6).trans (Nat.pow_le_pow_right ht1 h2t)
  have hk_ge : 2916 ≤ k := by
    calc 2916 = 4 * 3 ^ 6 := by norm_num
      _ ≤ 4 * t ^ (2 * t) := Nat.mul_le_mul_left 4 h3_pow
      _ ≤ k := hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let u : ℝ := (k : ℝ) ^ (1 / 6 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hk_pos _
  have hu6 : u ^ 6 = (k : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hk_pos.le]
    norm_num
  have ht_le_u : (t : ℝ) ≤ u := by
    have ht6_nat : t ^ 6 ≤ k :=
      (Nat.pow_le_pow_right ht1 h2t).trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans hk)
    have ht6_real : (t : ℝ) ^ 6 ≤ u ^ 6 := by
      rw [hu6]
      exact_mod_cast ht6_nat
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le ht6_real
  have hu_ge_one : 1 ≤ u := by
    have h1 : (1 : ℝ) ^ 6 ≤ u ^ 6 := by
      rw [hu6, one_pow]
      exact_mod_cast hk1
    exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le h1
  have hu2_ge_one : 1 ≤ u ^ 2 := by nlinarith
  have h13_le_u4 : (13 : ℝ) ≤ u ^ 4 := by
    have hk_r : (2916 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have h13_pow : (13 : ℝ) ^ 3 ≤ (u ^ 4) ^ 3 := by
      have hu12 : (u ^ 4) ^ 3 = (k : ℝ) ^ 2 := by rw [← hu6]; ring
      rw [hu12]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h13_pow
  have hlogb_le : Real.logb 2 k ≤ 12 * u := by
    rw [← Real.log_div_log]
    have hlog_k_eq : Real.log (k : ℝ) = 6 * Real.log u := by
      rw [← hu6, Real.log_pow]
      norm_num
    have hlog_u_le : Real.log u ≤ u :=
      (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hlog_k_le : Real.log (k : ℝ) ≤ 6 * u := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [div_le_iff₀ hlog2_pos]
    have hmul : 6 * u ≤ (12 * u) * Real.log 2 := by nlinarith
    exact hlog_k_le.trans hmul
  let r : ℝ := (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k
  have ht2_pos : 0 < (t : ℝ) - 2 := by
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hlogb_pos : 0 < Real.logb 2 k :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  have hprod_le : ((t : ℝ) - 2) * Real.logb 2 k ≤ 12 * u ^ 2 := by
    have ht2_le_u : (t : ℝ) - 2 ≤ u := by linarith
    calc ((t : ℝ) - 2) * Real.logb 2 k
        ≤ u * (12 * u) := mul_le_mul ht2_le_u hlogb_le hlogb_pos.le hu_pos.le
      _ = 12 * u ^ 2 := by ring
  have h12u2_le : 12 * u ^ 2 ≤ (k : ℝ) - 1 := by
    have hk_eq : (k : ℝ) = u ^ 4 * u ^ 2 := by rw [← hu6]; ring
    nlinarith
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    linarith
  have hr0 : 0 ≤ r := by linarith
  have hr_lt_k : r < (k : ℝ) := by
    have hpos : 0 < ((t : ℝ) - 2) * Real.logb 2 k := mul_pos ht2_pos hlogb_pos
    dsimp only [r]
    linarith
  have hrn : Nat.floor r ≤ k - 1 := by
    have hfloor_lt : (Nat.floor r : ℝ) < (k : ℝ) := (Nat.floor_le hr0).trans_lt hr_lt_k
    have hnat_lt : Nat.floor r < k := Nat.cast_lt.mp hfloor_lt
    omega
  have hb_eq : (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ (-((t : ℝ) - 2)) = (2 : ℝ) ^ (r - 1) := by
    have hk_rpow : (k : ℝ) = (2 : ℝ) ^ Real.logb 2 k :=
      (Real.rpow_logb (by norm_num) (by norm_num) hk_pos).symm
    have h2_pow : (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k - 1), Nat.cast_sub hk1, Nat.cast_one]
    rw [h2_pow]
    conv_lhs => rhs; rw [hk_rpow]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    dsimp only [r]
    ring
  have hle_floor : (2 : ℝ) ^ (r - 1) ≤ ((2 ^ Nat.floor r : ℕ) : ℝ) := by
    have hexp : r - 1 ≤ (Nat.floor r : ℝ) := by linarith [Nat.lt_floor_add_one r]
    calc (2 : ℝ) ^ (r - 1)
        ≤ (2 : ℝ) ^ (Nat.floor r : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 ^ Nat.floor r : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
  have hcard := card_filter_maxDiffCoord_le_real (k - 1) r hr0 hrn y
  have hcard_r : ((2 ^ Nat.floor r : ℕ) : ℝ) =
      ((Finset.univ.filter fun z : Fin (k - 1) → Bool ↦
        (maxDiffCoord z y : ℝ) ≤ (k : ℝ) - ((t : ℝ) - 2) * Real.logb 2 k).card : ℝ) := by
    rw [← hcard]
  exact hb_eq.le.trans (hle_floor.trans_eq hcard_r)

/-- For `3 ≤ t` and `4 * t ^ (2 * t) ≤ k ≤ n`, the failure probability of
`quasirandomEvent n k t` in a random twisted hypercube `μ n` is at most
`2 ^ (2 * n) * Real.exp (-2 * k ^ (3 / 2))`. -/
theorem IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le_two_pow_mul_exp
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ)
    {n k t : ℕ} (ht : 3 ≤ t) (hk : 4 * t ^ (2 * t) ≤ k) (hkn : k ≤ n) :
    eventProb (μ n) (quasirandomEvent n k t)ᶜ ≤
      (2 : ℝ) ^ (2 * n) * Real.exp (-2 * (k : ℝ) ^ (3 / 2 : ℝ)) := by
  have ht0 : 0 < t := by omega
  have htk : t ≤ k := by
    have ht1 : t ≤ t ^ (2 * t) :=
      (pow_one t).symm.trans_le (Nat.pow_le_pow_right ht0 (by omega))
    exact ht1.trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans hk)
  have hk0 : 0 < k := lt_of_lt_of_le ht0 htk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  let a : ℝ := ((k : ℝ) / (t : ℝ)) ^ t
  let b : ℝ := (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ (-((t : ℝ) - 2))
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha : ∀ (G' : SimpleGraph (Fin (k - 1) → Bool)) (x : Fin (k - 1) → Bool),
      IsTwistedHypercube G' → a ≤ ((G'.metricBall x t).ncard : ℝ) := by
    intro G' x hG'
    have hball : Nat.choose k t ≤ (G'.metricBall x t).ncard := by
      have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel hk0
      simpa [hsucc] using IsTwistedHypercube.ncard_metricBall_ge_choose hG' x (t := t)
    have hball_r : (Nat.choose k t : ℝ) ≤ ((G'.metricBall x t).ncard : ℝ) := by
      exact_mod_cast hball
    exact (pow_div_le_choose ht0 htk).trans hball_r
  have hb := subcube_filter_card_ge ht hk
  have hbound := hμ.eventProb_compl_quasirandomEvent_le_of_bounds hk0 hkn ha0 hb0 ha hb
  have hab_eq : a * b / (2 : ℝ) ^ (k - 1) = (k : ℝ) ^ 2 / (t : ℝ) ^ t := by
    have hpow2_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hmul_div : a * b / (2 : ℝ) ^ (k - 1) = a * (k : ℝ) ^ (-((t : ℝ) - 2)) := by
      dsimp only [b]
      rw [← mul_assoc, mul_comm a ((2 : ℝ) ^ (k - 1)), mul_assoc, mul_div_cancel_left₀ _ hpow2_ne]
    rw [hmul_div]
    dsimp only [a]
    rw [div_pow, div_mul_eq_mul_div, ← Real.rpow_natCast (k : ℝ) t, ← Real.rpow_add hk_pos]
    have hexp : (t : ℝ) + -((t : ℝ) - 2) = (2 : ℝ) := by ring
    rw [hexp, Real.rpow_two]
  have h32_le : 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤ a * b / (2 : ℝ) ^ (k - 1) := by
    rw [hab_eq]
    have hsq_lhs : (2 * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hk_pos.le]
      norm_num
    have hsq_rhs : ((k : ℝ) ^ 2 / (t : ℝ) ^ t) ^ 2 = (k : ℝ) ^ 4 / (t : ℝ) ^ (2 * t) := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm t 2]
    have ht2t_pos : (0 : ℝ) < (t : ℝ) ^ (2 * t) := by positivity
    have hsq_le : (2 * (k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((k : ℝ) ^ 2 / (t : ℝ) ^ t) ^ 2 := by
      rw [hsq_lhs, hsq_rhs, le_div_iff₀ ht2t_pos]
      have hk_r : 4 * (t : ℝ) ^ (2 * t) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [pow_nonneg hk_pos.le 3]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le
  have hexp_le : Real.exp (-(a * b / (2 : ℝ) ^ (k - 1))) ≤
      Real.exp (-2 * (k : ℝ) ^ (3 / 2 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

private lemma eventually_two_mul_log_two_le_rpow :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2 ≤ n ∧ (2 : ℝ) * (n : ℝ) * Real.log 2 ≤ ((n : ℝ) / (Real.logb 2 n) ^ 2) ^ (3 / 2 : ℝ) := by
  have hc_pos : 0 < (Real.log 2) ^ 2 / 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) one_half_pos).bound hc_pos
  have hev_real : ∀ᶠ x : ℝ in Filter.atTop,
      2 ≤ x ∧ (Real.log x) ^ 3 ≤ ((Real.log 2) ^ 2 / 2) * x ^ (1 / 2 : ℝ) := by
    filter_upwards [hlittle, Filter.eventually_ge_atTop (2 : ℝ)] with x hx hx2
    refine ⟨hx2, ?_⟩
    have hx0 : 0 ≤ x := by linarith
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hpow3 : Real.log x ^ (3 : ℝ) = (Real.log x) ^ 3 := by
      rw [← Real.rpow_natCast (Real.log x) 3]; norm_num
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogx0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), hpow3] at hx
    exact hx
  have hev_nat : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧ (Real.log (n : ℝ)) ^ 3 ≤ ((Real.log 2) ^ 2 / 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hev_real] with n ⟨hn2, hlog⟩
    exact ⟨by exact_mod_cast hn2, hlog⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_nat
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hlog3⟩ := hN₀ n hn
  refine ⟨hn2, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_pos : 0 < Real.logb 2 n := by
    rw [← Real.log_div_log]
    exact div_pos hlogn_pos hlog2_pos
  have hrpow_eq : ((n : ℝ) / (Real.logb 2 n) ^ 2) ^ (3 / 2 : ℝ) =
      (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log 2) ^ 3 / (Real.log n) ^ 3 := by
    rw [Real.div_rpow hn_pos.le (by positivity)]
    have hnum : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h32 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
      rw [h32, Real.rpow_add hn_pos, Real.rpow_one]
    have hden : ((Real.logb 2 n) ^ 2) ^ (3 / 2 : ℝ) = (Real.log n) ^ 3 / (Real.log 2) ^ 3 := by
      rw [← Real.rpow_natCast (Real.logb 2 n) 2, ← Real.rpow_mul hlogb_pos.le]
      have h23 : (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) := by norm_num
      rw [h23, Real.rpow_natCast, ← Real.log_div_log, div_pow]
    rw [hnum, hden]
    field_simp
  rw [hrpow_eq, le_div_iff₀ (pow_pos hlogn_pos 3)]
  have hmul : 2 * (n : ℝ) * Real.log 2 * (Real.log n) ^ 3 ≤
      2 * (n : ℝ) * Real.log 2 * (((Real.log 2) ^ 2 / 2) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog3 (by positivity)
  refine hmul.trans_eq ?_
  ring

/-- High-probability quasirandomness: uniformly for all sufficiently large `n`
and all `t ≥ 3`, `k` satisfying `4 * t ^ (2 * t) ≤ k ≤ n` and `n / (logb 2 n) ^ 2 ≤ k`, the
failure probability of `quasirandomEvent n k t` is at most `exp (-k ^ (3 / 2))`. -/
theorem IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ) :
    ∃ N₀ : ℕ, ∀ ⦃n k t : ℕ⦄, N₀ ≤ n → 3 ≤ t → 4 * t ^ (2 * t) ≤ k → k ≤ n →
      (n : ℝ) / (Real.logb 2 n) ^ 2 ≤ (k : ℝ) →
      eventProb (μ n) (quasirandomEvent n k t)ᶜ ≤ Real.exp (-((k : ℝ) ^ (3 / 2 : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := eventually_two_mul_log_two_le_rpow
  refine ⟨N₀, fun n k t hn ht hk hkn hkn_log ↦ ?_⟩
  obtain ⟨_, hlog_n⟩ := hN₀ n hn
  have hbase := hμ.eventProb_compl_quasirandomEvent_le_two_pow_mul_exp ht hk hkn
  have hk_rpow : (2 : ℝ) * (n : ℝ) * Real.log 2 ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
    have hle : ((n : ℝ) / (Real.logb 2 n) ^ 2) ^ (3 / 2 : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hkn_log (by norm_num)
    exact hlog_n.trans hle
  have hpow2 : (2 : ℝ) ^ (2 * n) ≤ Real.exp ((k : ℝ) ^ (3 / 2 : ℝ)) := by
    have h2n_eq : (2 : ℝ) ^ (2 * n) = Real.exp (2 * (n : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * n), Real.rpow_def_of_pos (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h2n_eq]
    exact Real.exp_le_exp.mpr hk_rpow
  have hprod : (2 : ℝ) ^ (2 * n) * Real.exp (-2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
      Real.exp ((k : ℝ) ^ (3 / 2 : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le
  have hexp_eq : Real.exp ((k : ℝ) ^ (3 / 2 : ℝ)) * Real.exp (-2 * (k : ℝ) ^ (3 / 2 : ℝ)) =
      Real.exp (-((k : ℝ) ^ (3 / 2 : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact hbase.trans (hprod.trans_eq hexp_eq)

/-- Eventual filter formulation of `IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_le`. -/
theorem IsTwistedHypercubeSeq.eventProb_compl_quasirandomEvent_eventually
    {μ : ∀ n, PMF (SimpleGraph (Fin n → Bool))} (hμ : IsTwistedHypercubeSeq μ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ⦃k t : ℕ⦄, 3 ≤ t → 4 * t ^ (2 * t) ≤ k → k ≤ n →
      (n : ℝ) / (Real.logb 2 n) ^ 2 ≤ (k : ℝ) →
      eventProb (μ n) (quasirandomEvent n k t)ᶜ ≤ Real.exp (-((k : ℝ) ^ (3 / 2 : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := hμ.eventProb_compl_quasirandomEvent_le
  exact Filter.eventually_atTop.mpr ⟨N₀, fun _ hn _ _ ht hk hkn hkn_log ↦
    hN₀ hn ht hk hkn hkn_log⟩

end Papers.arxiv_2306_01728
