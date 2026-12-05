module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Block Design Risk and Optimal Uniformity Thresholds

This module formalizes the worst-case block design $\ell_2^2$ risk formula `blockDesignRisk`,
the extended-real optimality threshold intervals `optThresh` ($E(k_1, k_2; v)$ on `EReal`),
the optimal uniformity-parameter finset `optKSets` ($K_{\mathrm{opt}}(v, \varepsilon)$), the
minimum-communication optimal parameter `kStar` ($k^*$), the exact equivalence between
minimizing `blockDesignRisk` and threshold membership, floor/ceiling localization, pair-or-singleton
structure, even-$v$ high-privacy evaluation, and concrete binary randomized-response threshold
witnesses on `Fin 2`.

## Main declarations

- `Papers.arxiv_2307_03962.blockDesignRisk`: block design worst-case $\ell_2^2$ risk formula
  $\frac{(v-1)^2 (k e^\varepsilon + v - k)^2}{n v k (v - k) (e^\varepsilon - 1)^2}$, with
  `blockDesignRisk_def`, `blockDesignRisk_pos`, `blockDesignRisk_eq_div_n`, and
  `mul_blockDesignRisk_eq_one`.
- `Papers.arxiv_2307_03962.optThresh`, `Papers.arxiv_2307_03962.optKSets`,
  `Papers.arxiv_2307_03962.kStar`: extended-real optimality thresholds $E(k_1, k_2; v)$, optimal
  uniformity-parameter finset $K_{\mathrm{opt}}(v, \varepsilon)$, and minimum-communication
  parameter $k^*$.
- `Papers.arxiv_2307_03962.blockDesignRisk_le_iff`,
  `Papers.arxiv_2307_03962.blockDesignRisk_lt_iff`,
  `Papers.arxiv_2307_03962.blockDesignRisk_eq_iff`,
  `Papers.arxiv_2307_03962.mem_optKSets_iff_forall_blockDesignRisk_le`,
  `Papers.arxiv_2307_03962.optKSets_nonempty`,
  `Papers.arxiv_2307_03962.mem_optKSets_eq_floor_or_ceil`,
  `Papers.arxiv_2307_03962.optKSets_eq_pair_or_singleton`,
  `Papers.arxiv_2307_03962.kStar_mem_optKSets`, `Papers.arxiv_2307_03962.kStar_pos`,
  `Papers.arxiv_2307_03962.kStar_lt`, `Papers.arxiv_2307_03962.div_gcd_kStar_le`,
  `Papers.arxiv_2307_03962.blockDesignRisk_kStar_le`,
  `Papers.arxiv_2307_03962.kStar_eq_floor_or_ceil`, `Papers.arxiv_2307_03962.optKSets_two`,
  `Papers.arxiv_2307_03962.kStar_two`,
  `Papers.arxiv_2307_03962.mem_optKSets_div_two_iff_of_even`,
  `Papers.arxiv_2307_03962.kStar_div_two_of_even`: complete characterization of optimal uniformity
  parameters.
- `Papers.arxiv_2307_03962.binaryRR_optKSets`, `Papers.arxiv_2307_03962.binaryRR_kStar`:
  concrete threshold evaluation witness for $v = 2$.

## Source correspondence

From `block.tex` and `Dec_SS.tex`:

- Equation `\label{eq:BDWorstCaseRisk}`: `Papers.arxiv_2307_03962.blockDesignRisk`.
- Proposition `\label{prop:optimal_eqcond}` and surrounding remark (`block.tex:108-129`):
  `Papers.arxiv_2307_03962.optThresh`, `Papers.arxiv_2307_03962.optKSets`,
  `Papers.arxiv_2307_03962.kStar`,
  `Papers.arxiv_2307_03962.mem_optKSets_iff_forall_blockDesignRisk_le`,
  `Papers.arxiv_2307_03962.mem_optKSets_eq_floor_or_ceil`,
  `Papers.arxiv_2307_03962.optKSets_eq_pair_or_singleton`.
- Remark `\label{rmk:min_cost}` (`Dec_SS.tex:14-19`):
  `Papers.arxiv_2307_03962.mem_optKSets_div_two_iff_of_even`,
  `Papers.arxiv_2307_03962.kStar_div_two_of_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03962

section BlockDesignRiskAndThresholds

/-- Worst-case $\ell_2^2$ estimation risk of a $(v, b, r, k, \lambda, \varepsilon)$-block design
scheme over $n$ clients:
$\frac{(v - 1)^2 (k e^\varepsilon + v - k)^2}{n v k (v - k) (e^\varepsilon - 1)^2}$. -/
noncomputable def blockDesignRisk (n v k : ℕ) (ε : ℝ) : ℝ :=
  ((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) ^ 2 /
    ((n : ℝ) * (v : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2)

/-- Unfolding formula for `Papers.arxiv_2307_03962.blockDesignRisk`. -/
lemma blockDesignRisk_def (n v k : ℕ) (ε : ℝ) :
    blockDesignRisk n v k ε =
      ((v : ℝ) - 1) ^ 2 * ((k : ℝ) * Real.exp ε + (v : ℝ) - (k : ℝ)) ^ 2 /
        ((n : ℝ) * (v : ℝ) * (k : ℝ) * ((v : ℝ) - (k : ℝ)) * (Real.exp ε - 1) ^ 2) := by rfl

/-- When $0 < n$, $0 < k < v$, and $0 < \varepsilon$, `blockDesignRisk n v k ε` is strictly
positive. -/
lemma blockDesignRisk_pos {n v k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε) : 0 < blockDesignRisk n v k ε := by
  have hv : (0 : ℝ) < v := Nat.cast_pos.mpr (lt_trans hk hkv)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hvk : (0 : ℝ) < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by
    have : 2 ≤ v := by omega
    have : (2 : ℝ) ≤ v := by exact_mod_cast this
    linarith
  have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hnum_factor : 0 < (k : ℝ) * Real.exp ε + (v : ℝ) - k := by nlinarith
  rw [blockDesignRisk_def]
  positivity

/-- Scaling law expressing `blockDesignRisk n v k ε` as `blockDesignRisk 1 v k ε / n`. -/
lemma blockDesignRisk_eq_div_n (n v k : ℕ) (ε : ℝ) :
    blockDesignRisk n v k ε = blockDesignRisk 1 v k ε / (n : ℝ) := by
  rw [blockDesignRisk_def, blockDesignRisk_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [Nat.cast_one, one_mul]
    rw [div_div]
    congr 1
    ring

/-- Multiplying `blockDesignRisk n v k ε` by a positive integer sample size $n > 0$ recovers
`blockDesignRisk 1 v k ε`. -/
lemma mul_blockDesignRisk_eq_one {n : ℕ} (hn : 0 < n) (v k : ℕ) (ε : ℝ) :
    (n : ℝ) * blockDesignRisk n v k ε = blockDesignRisk 1 v k ε := by
  rw [blockDesignRisk_eq_div_n, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Optimality threshold $E(k_1, k_2; v)$ on `EReal`, sending $(0, 1)$ to $\top$ and
$(v - 1, v)$ to $\bot$, and otherwise taking
$\frac{1}{2} \ln \frac{(v - k_1)(v - k_2)}{k_1 k_2}$. -/
noncomputable def optThresh (v : ℕ) (k₁ k₂ : ℤ) : EReal :=
  if k₁ = 0 ∧ k₂ = 1 then ⊤
  else if k₁ = (v : ℤ) - 1 ∧ k₂ = (v : ℤ) then ⊥
  else (((1 : ℝ) / 2 *
    Real.log (((v : ℝ) - (k₁ : ℝ)) * ((v : ℝ) - (k₂ : ℝ)) / ((k₁ : ℝ) * (k₂ : ℝ)))) : EReal)

/-- Unfolding formula for `Papers.arxiv_2307_03962.optThresh`. -/
lemma optThresh_def (v : ℕ) (k₁ k₂ : ℤ) :
    optThresh v k₁ k₂ =
      if k₁ = 0 ∧ k₂ = 1 then ⊤
      else if k₁ = (v : ℤ) - 1 ∧ k₂ = (v : ℤ) then ⊥
      else (((1 : ℝ) / 2 *
        Real.log (((v : ℝ) - (k₁ : ℝ)) * ((v : ℝ) - (k₂ : ℝ)) / ((k₁ : ℝ) * (k₂ : ℝ)))) : EReal) :=
  by rfl

@[simp]
lemma optThresh_zero_one (v : ℕ) : optThresh v 0 1 = ⊤ := by
  simp [optThresh_def]

@[simp]
lemma optThresh_sub_one_self {v : ℕ} (hv : 2 ≤ v) :
    optThresh v ((v : ℤ) - 1) (v : ℤ) = ⊥ := by
  have hne : (v : ℤ) - 1 ≠ 0 := by omega
  simp [optThresh_def, hne]

lemma optThresh_eq_coe {v : ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : k₂ = k₁ + 1)
    (hk₂v : k₂ < v) :
    optThresh v k₁ k₂ = (((1 : ℝ) / 2 *
      Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂))) : EReal) := by
  have h1 : ¬ ((k₁ : ℤ) = 0 ∧ (k₂ : ℤ) = 1) := by omega
  have h2 : ¬ ((k₁ : ℤ) = (v : ℤ) - 1 ∧ (k₂ : ℤ) = (v : ℤ)) := by omega
  rw [optThresh_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2]
  simp only [Int.cast_natCast]

private lemma threshArg_pos {v k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₁v : k₁ < v) (hk₂v : k₂ < v) :
    0 < ((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂) := by
  have h1 : (0 : ℝ) < (v : ℝ) - k₁ := sub_pos.mpr (Nat.cast_lt.mpr hk₁v)
  have h2 : (0 : ℝ) < (v : ℝ) - k₂ := sub_pos.mpr (Nat.cast_lt.mpr hk₂v)
  have h3 : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  have h4 : (0 : ℝ) < k₂ := Nat.cast_pos.mpr hk₂
  positivity

private lemma thresh_strictAnti_real {v k : ℕ} (hk : 1 ≤ k) (hkv : k + 2 < v) :
    (1 : ℝ) / 2 * Real.log (((v : ℝ) - (k + 1 : ℕ)) * ((v : ℝ) - (k + 2 : ℕ)) /
      (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) <
    (1 : ℝ) / 2 * Real.log (((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) /
      ((k : ℝ) * (k + 1 : ℕ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hvk : (0 : ℝ) < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hvk1 : (0 : ℝ) < (v : ℝ) - (k + 1 : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hvk2 : (0 : ℝ) < (v : ℝ) - (k + 2 : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hpos1 : 0 < ((v : ℝ) - (k + 1 : ℕ)) * ((v : ℝ) - (k + 2 : ℕ)) /
      (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) := by positivity
  refine mul_lt_mul_of_pos_left (Real.log_lt_log hpos1 ?_) (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hlt1 : (v : ℝ) - (k + 2 : ℕ) < (v : ℝ) - k := by push_cast; linarith
  have hlt2 : (k : ℝ) < (k + 2 : ℕ) := by push_cast; linarith
  have hprod1 : ((v : ℝ) - (k + 1 : ℕ)) * ((v : ℝ) - (k + 2 : ℕ)) <
      ((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) := by nlinarith
  have hprod2 : (k : ℝ) * (k + 1 : ℕ) < ((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ) := by nlinarith
  exact mul_lt_mul' hprod1.le hprod2 (by positivity) (by positivity)

lemma optThresh_strictAnti_step {v k : ℕ} (hv : 2 ≤ v) (hk : k + 1 ≤ v - 1) :
    optThresh v ((k : ℤ) + 1) ((k : ℤ) + 2) < optThresh v (k : ℤ) ((k : ℤ) + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.cast_zero, zero_add, show (0 : ℤ) + 2 = 2 by norm_num, optThresh_zero_one]
    by_cases hv2 : v = 2
    · subst hv2
      have : optThresh 2 1 2 = ⊥ := optThresh_sub_one_self (v := 2) le_rfl
      rw [this]
      exact bot_lt_top
    · have hk2v : 2 < v := by omega
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
        optThresh_eq_coe (k₁ := 1) (k₂ := 2) le_rfl rfl hk2v]
      exact EReal.coe_lt_top _
  · by_cases htop : k + 1 = v - 1
    · have hkv1 : (k : ℤ) + 1 = (v : ℤ) - 1 := by omega
      have hkv2 : (k : ℤ) + 2 = (v : ℤ) := by omega
      rw [hkv1, hkv2, optThresh_sub_one_self hv]
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1v : k + 1 < v := by omega
      rw [show (v : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega,
        optThresh_eq_coe hk_pos rfl hk1v]
      exact EReal.bot_lt_coe _
    · have hk2v : k + 2 < v := by omega
      have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk1v : k + 1 < v := by omega
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
        show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; rfl,
        optThresh_eq_coe hk_pos rfl hk1v,
        optThresh_eq_coe (Nat.succ_le_succ (Nat.zero_le k)) rfl hk2v]
      exact EReal.coe_lt_coe_iff.mpr (thresh_strictAnti_real hk_pos hk2v)

/-- Optimal uniformity-parameter set $K_{\mathrm{opt}}(v, \varepsilon)$ consisting of all
$k \in \{1, \dots, v - 1\}$ satisfying
$E(k, k + 1; v) \le \varepsilon \le E(k - 1, k; v)$. -/
noncomputable def optKSets (v : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 v).filter fun k ↦
    optThresh v (k : ℤ) ((k : ℤ) + 1) ≤ (ε : EReal) ∧
      (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ)

/-- Unfolding formula for `Papers.arxiv_2307_03962.optKSets`. -/
lemma optKSets_def (v : ℕ) (ε : ℝ) :
    optKSets v ε = by
      classical
      exact (Finset.Ico 1 v).filter fun k ↦
        optThresh v (k : ℤ) ((k : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ) := by rfl

/-- Membership characterization for `Papers.arxiv_2307_03962.optKSets`. -/
@[simp, grind =]
lemma mem_optKSets_iff {v : ℕ} {ε : ℝ} {k : ℕ} :
    k ∈ optKSets v ε ↔
      (1 ≤ k ∧ k < v) ∧
        optThresh v (k : ℤ) ((k : ℤ) + 1) ≤ (ε : EReal) ∧
          (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ) := by
  classical
  simp [optKSets_def, Finset.mem_Ico]

private lemma ratio_identity {v k : ℝ} (hk : k ≠ 0) (hvk : v - k ≠ 0) (e : ℝ) :
    (k * e + v - k) ^ 2 / (k * (v - k)) =
      e ^ 2 * (k / (v - k)) + 2 * e + (v - k) / k := by
  field_simp [hk, hvk]
  ring

private lemma ratio_diff_factor {v k₁ k₂ : ℝ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hvk₁ : v - k₁ ≠ 0) (hvk₂ : v - k₂ ≠ 0) (e : ℝ) :
    (k₂ * e + v - k₂) ^ 2 / (k₂ * (v - k₂)) - (k₁ * e + v - k₁) ^ 2 / (k₁ * (v - k₁)) =
      (k₂ / (v - k₂) - k₁ / (v - k₁)) *
        (e ^ 2 - ((v - k₁) * (v - k₂)) / (k₁ * k₂)) := by
  rw [ratio_identity hk₁ hvk₁ e, ratio_identity hk₂ hvk₂ e]
  field_simp [hk₁, hk₂, hvk₁, hvk₂]
  ring

private lemma ratio_sub_pos {v k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂v : k₂ < v) :
    0 < (k₂ : ℝ) / ((v : ℝ) - k₂) - (k₁ : ℝ) / ((v : ℝ) - k₁) := by
  have hv₁ : (0 : ℝ) < (v : ℝ) - k₁ := sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hk₁₂ hk₂v))
  have hv₂ : (0 : ℝ) < (v : ℝ) - k₂ := sub_pos.mpr (Nat.cast_lt.mpr hk₂v)
  have hnum : (0 : ℝ) < (v : ℝ) * ((k₂ : ℝ) - k₁) := by
    have hklt : (k₁ : ℝ) < k₂ := Nat.cast_lt.mpr hk₁₂
    have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (lt_trans hk₁ (lt_trans hk₁₂ hk₂v))
    nlinarith
  have heq : (k₂ : ℝ) / ((v : ℝ) - k₂) - (k₁ : ℝ) / ((v : ℝ) - k₁) =
      (v : ℝ) * ((k₂ : ℝ) - k₁) / (((v : ℝ) - k₂) * ((v : ℝ) - k₁)) := by
    field_simp [hv₁.ne', hv₂.ne']; ring
  rw [heq]
  positivity

private lemma exp_two_mul_sub_iff {v k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hk₂v : k₂ < v) (ε : ℝ) :
    0 ≤ (Real.exp ε) ^ 2 - ((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂) ↔
      (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) ≤ ε := by
  have hpos : 0 < ((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂) :=
    threshArg_pos hk₁ (lt_trans hk₁ hk₁₂) (lt_trans hk₁₂ hk₂v) hk₂v
  have hexp2 : (Real.exp ε) ^ 2 = Real.exp (2 * ε) := by
    rw [← Real.exp_nat_mul]; simp
  rw [sub_nonneg, hexp2, ← Real.log_le_iff_le_exp hpos]
  constructor <;> intro h <;> linarith

private lemma exp_two_mul_sub_pos_iff {v k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hk₂v : k₂ < v) (ε : ℝ) :
    0 < (Real.exp ε) ^ 2 - ((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂) ↔
      (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) < ε := by
  have hpos : 0 < ((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂) :=
    threshArg_pos hk₁ (lt_trans hk₁ hk₁₂) (lt_trans hk₁₂ hk₂v) hk₂v
  have hexp2 : (Real.exp ε) ^ 2 = Real.exp (2 * ε) := by
    rw [← Real.exp_nat_mul]; simp
  rw [sub_pos, hexp2, ← Real.log_lt_iff_lt_exp hpos]
  constructor <;> intro h <;> linarith

private lemma coreTerm_le_iff {v k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂v : k₂ < v)
    (ε : ℝ) :
    ((k₁ : ℝ) * Real.exp ε + (v : ℝ) - k₁) ^ 2 / ((k₁ : ℝ) * ((v : ℝ) - k₁)) ≤
        ((k₂ : ℝ) * Real.exp ε + (v : ℝ) - k₂) ^ 2 / ((k₂ : ℝ) * ((v : ℝ) - k₂)) ↔
      (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) ≤ ε := by
  have hk₁' : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
  have hk₂' : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk₁ hk₁₂).ne'
  have hvk₁' : (v : ℝ) - k₁ ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hk₁₂ hk₂v))).ne'
  have hvk₂' : (v : ℝ) - k₂ ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hk₂v)).ne'
  rw [← sub_nonneg, ratio_diff_factor hk₁' hk₂' hvk₁' hvk₂',
    mul_nonneg_iff_of_pos_left (ratio_sub_pos hk₁ hk₁₂ hk₂v),
    exp_two_mul_sub_iff hk₁ hk₁₂ hk₂v]

private lemma coreTerm_lt_iff {v k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂v : k₂ < v)
    (ε : ℝ) :
    ((k₁ : ℝ) * Real.exp ε + (v : ℝ) - k₁) ^ 2 / ((k₁ : ℝ) * ((v : ℝ) - k₁)) <
        ((k₂ : ℝ) * Real.exp ε + (v : ℝ) - k₂) ^ 2 / ((k₂ : ℝ) * ((v : ℝ) - k₂)) ↔
      (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) < ε := by
  have hk₁' : (k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁.ne'
  have hk₂' : (k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk₁ hk₁₂).ne'
  have hvk₁' : (v : ℝ) - k₁ ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hk₁₂ hk₂v))).ne'
  have hvk₂' : (v : ℝ) - k₂ ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hk₂v)).ne'
  rw [← sub_pos, ratio_diff_factor hk₁' hk₂' hvk₁' hvk₂',
    mul_pos_iff_of_pos_left (ratio_sub_pos hk₁ hk₁₂ hk₂v),
    exp_two_mul_sub_pos_iff hk₁ hk₁₂ hk₂v]

private lemma blockDesignRisk_eq_scale_mul_core (n v k : ℕ) (ε : ℝ) :
    blockDesignRisk n v k ε =
      (((v : ℝ) - 1) ^ 2 / ((n : ℝ) * (v : ℝ) * (Real.exp ε - 1) ^ 2)) *
        (((k : ℝ) * Real.exp ε + (v : ℝ) - k) ^ 2 / ((k : ℝ) * ((v : ℝ) - k))) := by
  rw [blockDesignRisk_def]
  have h1 : (n : ℝ) * (v : ℝ) * (k : ℝ) * ((v : ℝ) - k) * (Real.exp ε - 1) ^ 2 =
      ((n : ℝ) * (v : ℝ) * (Real.exp ε - 1) ^ 2) * ((k : ℝ) * ((v : ℝ) - k)) := by ring
  rw [h1, ← div_mul_div_comm]

private lemma riskScale_pos {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    0 < ((v : ℝ) - 1) ^ 2 / ((n : ℝ) * (v : ℝ) * (Real.exp ε - 1) ^ 2) := by
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hv0 : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  positivity

/-- Exact comparison criterion for `blockDesignRisk` when $1 \le k_1 < k_2 < v$:
`blockDesignRisk n v k₁ ε ≤ blockDesignRisk n v k₂ ε` holds if and only if
$\frac{1}{2} \ln \frac{(v - k_1)(v - k_2)}{k_1 k_2} \le \varepsilon$. -/
theorem blockDesignRisk_le_iff {n v k₁ k₂ : ℕ} (hn : 0 < n) (hv : 2 ≤ v) (hk₁ : 0 < k₁)
    (hk₁₂ : k₁ < k₂) (hk₂v : k₂ < v) {ε : ℝ} (hε : 0 < ε) :
    blockDesignRisk n v k₁ ε ≤ blockDesignRisk n v k₂ ε ↔
      (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) ≤ ε := by
  rw [blockDesignRisk_eq_scale_mul_core, blockDesignRisk_eq_scale_mul_core,
    mul_le_mul_iff_right₀ (riskScale_pos hn hv hε), coreTerm_le_iff hk₁ hk₁₂ hk₂v]

/-- Strict comparison criterion for `blockDesignRisk` when $1 \le k_1 < k_2 < v$:
`blockDesignRisk n v k₁ ε < blockDesignRisk n v k₂ ε` holds if and only if
$\frac{1}{2} \ln \frac{(v - k_1)(v - k_2)}{k_1 k_2} < \varepsilon$. -/
theorem blockDesignRisk_lt_iff {n v k₁ k₂ : ℕ} (hn : 0 < n) (hv : 2 ≤ v) (hk₁ : 0 < k₁)
    (hk₁₂ : k₁ < k₂) (hk₂v : k₂ < v) {ε : ℝ} (hε : 0 < ε) :
    blockDesignRisk n v k₁ ε < blockDesignRisk n v k₂ ε ↔
      (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) < ε := by
  rw [blockDesignRisk_eq_scale_mul_core, blockDesignRisk_eq_scale_mul_core,
    mul_lt_mul_iff_right₀ (riskScale_pos hn hv hε), coreTerm_lt_iff hk₁ hk₁₂ hk₂v]

/-- Exact equality criterion for `blockDesignRisk` when $1 \le k_1 < k_2 < v$:
`blockDesignRisk n v k₁ ε = blockDesignRisk n v k₂ ε` holds if and only if
$\varepsilon = \frac{1}{2} \ln \frac{(v - k_1)(v - k_2)}{k_1 k_2}$. -/
theorem blockDesignRisk_eq_iff {n v k₁ k₂ : ℕ} (hn : 0 < n) (hv : 2 ≤ v) (hk₁ : 0 < k₁)
    (hk₁₂ : k₁ < k₂) (hk₂v : k₂ < v) {ε : ℝ} (hε : 0 < ε) :
    blockDesignRisk n v k₁ ε = blockDesignRisk n v k₂ ε ↔
      ε = (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) := by
  rw [le_antisymm_iff]
  have h1 := blockDesignRisk_le_iff hn hv hk₁ hk₁₂ hk₂v hε
  have h2 : blockDesignRisk n v k₂ ε ≤ blockDesignRisk n v k₁ ε ↔
      ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) - k₁) * ((v : ℝ) - k₂) / ((k₁ : ℝ) * k₂)) := by
    rw [← not_lt, blockDesignRisk_lt_iff hn hv hk₁ hk₁₂ hk₂v hε, not_lt]
  rw [h1, h2]
  exact ⟨fun ⟨a, b⟩ ↦ le_antisymm b a, fun h ↦ ⟨h.ge, h.le⟩⟩

private lemma optThresh_le_coe_step_iff {v k : ℕ} (hk : 1 ≤ k) (hkv : k < v) (ε : ℝ) :
    optThresh v (k : ℤ) ((k : ℤ) + 1) ≤ (ε : EReal) ↔
      (k + 1 = v ∨
        (k + 1 < v ∧
          (1 : ℝ) / 2 * Real.log (((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) /
            ((k : ℝ) * (k + 1 : ℕ))) ≤ ε)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkv) with htop | hlt
  · have hkv1 : (k : ℤ) = (v : ℤ) - 1 := by omega
    have hv : 2 ≤ v := by omega
    rw [show (k : ℤ) + 1 = (v : ℤ) by omega, hkv1, optThresh_sub_one_self hv]
    simp only [bot_le, true_iff]
    exact Or.inl htop
  · rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      optThresh_eq_coe hk rfl hlt]
    change ((((1 : ℝ) / 2 * Real.log (((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) /
      ((k : ℝ) * (k + 1 : ℕ)))) : ℝ) : EReal) ≤ (ε : EReal) ↔ _
    rw [EReal.coe_le_coe_iff]
    constructor
    · intro hle; exact Or.inr ⟨hlt, hle⟩
    · rintro (heq | ⟨_, hle⟩)
      · omega
      · exact hle

private lemma coe_le_optThresh_pred_iff {v k : ℕ} (hk : 1 ≤ k) (hkv : k < v) (ε : ℝ) :
    (ε : EReal) ≤ optThresh v ((k : ℤ) - 1) (k : ℤ) ↔
      (k = 1 ∨
        (1 < k ∧
          ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) - ((k - 1 : ℕ))) * ((v : ℝ) - k) /
            ((((k - 1 : ℕ) : ℝ) * k))))) := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp
  · have hk1 : 1 ≤ k - 1 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    have hsub : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hsub, optThresh_eq_coe hk1 hk_eq hkv]
    change (ε : EReal) ≤ ((((1 : ℝ) / 2 * Real.log (((v : ℝ) - (k - 1 : ℕ)) * ((v : ℝ) - k) /
      (((k - 1 : ℕ) : ℝ) * k))) : ℝ) : EReal) ↔ _
    rw [EReal.coe_le_coe_iff]
    constructor
    · intro hle; exact Or.inr ⟨hgt, hle⟩
    · rintro (rfl | ⟨_, hle⟩)
      · omega
      · exact hle

private lemma thresh_anti_chain {v k₁ k₂ : ℕ} (hv : 2 ≤ v) (hk₁₂ : k₁ + 1 ≤ k₂)
    (hk₂v : k₂ + 1 ≤ v) :
    optThresh v (k₂ : ℤ) ((k₂ : ℤ) + 1) ≤ optThresh v (k₁ : ℤ) ((k₁ : ℤ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  clear hk₁₂
  induction m with
  | zero =>
    rw [add_zero]
    exact (optThresh_strictAnti_step hv (by omega)).le
  | succ m ih =>
    have hstep := optThresh_strictAnti_step (k := k₁ + 1 + m) hv (by omega)
    have him := ih (by omega)
    have h1 : ((k₁ + 1 + (m + 1) : ℕ) : ℤ) = ((k₁ + 1 + m : ℕ) : ℤ) + 1 := by omega
    rw [h1, show ((k₁ + 1 + m : ℕ) : ℤ) + 1 + 1 = ((k₁ + 1 + m : ℕ) : ℤ) + 2 by ring]
    exact hstep.le.trans him

/-- For $0 < n$, $v \ge 2$, $\varepsilon > 0$, and $k \in [1, v)$, $k$ belongs to
`optKSets v ε` if and only if $k$ minimizes `blockDesignRisk n v k ε` over `Finset.Ico 1 v`. -/
theorem mem_optKSets_iff_forall_blockDesignRisk_le {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : k ∈ Finset.Ico 1 v) :
    k ∈ optKSets v ε ↔
      ∀ k' ∈ Finset.Ico 1 v, blockDesignRisk n v k ε ≤ blockDesignRisk n v k' ε := by
  rw [Finset.mem_Ico] at hk
  rcases hk with ⟨hk1, hkv⟩
  constructor
  · intro hmem k' hk'
    rw [Finset.mem_Ico] at hk'
    rcases hk' with ⟨hk'1, hk'v⟩
    rw [mem_optKSets_iff] at hmem
    rcases hmem with ⟨_, hlo, hhi⟩
    rcases lt_trichotomy k' k with hlt | rfl | hgt
    · have hrisk : ∀ j, 1 ≤ j → j < k →
          blockDesignRisk n v (j + 1) ε ≤ blockDesignRisk n v j ε := by
        intro j hj1 hjk
        have hj_chain : (ε : EReal) ≤ optThresh v (j : ℤ) ((j : ℤ) + 1) := by
          have hj_le : optThresh v ((k : ℤ) - 1) (k : ℤ) ≤
              optThresh v (j : ℤ) ((j : ℤ) + 1) := by
            rcases eq_or_lt_of_le (show j ≤ k - 1 by omega) with rfl | hjlt
            · rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
                show (k : ℤ) - 1 + 1 = (k : ℤ) by omega]
            · have haux := thresh_anti_chain (k₁ := j) (k₂ := k - 1) hv (by omega) (by omega)
              rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega,
                show (k : ℤ) - 1 + 1 = (k : ℤ) by omega] at haux
              exact haux
          exact hhi.trans hj_le
        rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
          optThresh_eq_coe hj1 rfl (by omega)] at hj_chain
        have hj_real : ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) - j) * ((v : ℝ) - (j + 1 : ℕ)) /
            ((j : ℝ) * (j + 1 : ℕ))) := by
          exact EReal.coe_le_coe_iff.mp hj_chain
        exact not_lt.mp fun hcontr ↦
          not_le_of_gt
            ((blockDesignRisk_lt_iff hn hv hj1 (Nat.lt_succ_self j) (by omega) hε).mp hcontr)
            hj_real
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlt
      have hm' : k = k' + 1 + m := by omega
      clear hm hlo hhi hkv hk'v hlt
      subst hm'
      induction m with
      | zero => exact hrisk k' hk'1 (by omega)
      | succ m ih =>
        have hstep := hrisk (k' + 1 + m) (by omega) (by omega)
        have him := ih (by omega) (by omega) (fun j hj1 hjk ↦ hrisk j hj1 (by omega))
        exact hstep.trans him
    · exact le_rfl
    · have hrisk : ∀ j, k ≤ j → j + 1 < v →
          blockDesignRisk n v j ε ≤ blockDesignRisk n v (j + 1) ε := by
        intro j hkj hjv
        have hj_chain : optThresh v (j : ℤ) ((j : ℤ) + 1) ≤ (ε : EReal) := by
          have hj_le : optThresh v (j : ℤ) ((j : ℤ) + 1) ≤
              optThresh v (k : ℤ) ((k : ℤ) + 1) := by
            rcases eq_or_lt_of_le hkj with rfl | hklt
            · exact le_rfl
            · exact thresh_anti_chain (k₁ := k) (k₂ := j) hv (by omega) (by omega)
          exact hj_le.trans hlo
        rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
          optThresh_eq_coe (le_trans hk1 hkj) rfl hjv] at hj_chain
        have hj_real : (1 : ℝ) / 2 * Real.log (((v : ℝ) - j) * ((v : ℝ) - (j + 1 : ℕ)) /
            ((j : ℝ) * (j + 1 : ℕ))) ≤ ε := by
          exact EReal.coe_le_coe_iff.mp hj_chain
        exact (blockDesignRisk_le_iff hn hv (le_trans hk1 hkj) (Nat.lt_succ_self j) hjv hε).mpr
          hj_real
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hgt
      have hm' : k' = k + 1 + m := by omega
      clear hm hlo hhi hk'1 hgt hkv
      subst hm'
      induction m with
      | zero => exact hrisk k le_rfl (by omega)
      | succ m ih =>
        have hstep := hrisk (k + 1 + m) (by omega) (by omega)
        have him := ih (by omega)
        exact him.trans hstep
  · intro hmin
    rw [mem_optKSets_iff]
    refine ⟨⟨hk1, hkv⟩, ?_, ?_⟩
    · rw [optThresh_le_coe_step_iff hk1 hkv]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkv) with htop | hlt
      · exact Or.inl htop
      · refine Or.inr ⟨hlt, (blockDesignRisk_le_iff hn hv hk1 (Nat.lt_succ_self k) hlt hε).mp ?_⟩
        exact hmin (k + 1) (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
    · rw [coe_le_optThresh_pred_iff hk1 hkv]
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · exact Or.inl rfl
      · refine Or.inr ⟨hgt, ?_⟩
        have hle := hmin (k - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        by_contra! hcontr
        have hlt_risk := (blockDesignRisk_lt_iff hn hv (show 0 < k - 1 by omega)
          (by omega : k - 1 < k) hkv hε).mpr
        exact not_lt_of_ge hle (hlt_risk hcontr)

/-- Nonemptiness of `optKSets v ε` for all $v \ge 2$ and $\varepsilon > 0$. -/
theorem optKSets_nonempty {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    (optKSets v ε).Nonempty := by
  have hIco : (Finset.Ico 1 v).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k, hk, hmin⟩ := (Finset.Ico 1 v).exists_min_image (fun k ↦ blockDesignRisk 1 v k ε) hIco
  exact ⟨k, (mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε hk).mpr hmin⟩

private lemma real_div_exp_add_one_lt_add_one {v k : ℕ} (hk : 1 ≤ k) (hkv : k + 1 < v)
    {ε : ℝ} (hε : 0 < ε) (hlo : (1 : ℝ) / 2 * Real.log (((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) /
      ((k : ℝ) * (k + 1 : ℕ))) ≤ ε) :
    (v : ℝ) / (Real.exp ε + 1) < (k : ℝ) + 1 := by
  have hpos : 0 < ((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) / ((k : ℝ) * (k + 1 : ℕ)) :=
    threshArg_pos hk (by omega) (by omega) hkv
  have h2ε : Real.log (((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) / ((k : ℝ) * (k + 1 : ℕ))) ≤
      2 * ε := by linarith
  have hexp2 : ((v : ℝ) - k) * ((v : ℝ) - (k + 1 : ℕ)) / ((k : ℝ) * (k + 1 : ℕ)) ≤
      (Real.exp ε) ^ 2 := by
    rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
    exact (Real.log_le_iff_le_exp hpos).mp h2ε
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < k + 1 := by positivity
  have hmul : ((v : ℝ) - k) * ((v : ℝ) - (k + 1)) ≤ (k : ℝ) * (k + 1) * (Real.exp ε) ^ 2 := by
    have h := (div_le_iff₀ (by positivity : 0 < (k : ℝ) * (k + 1 : ℕ))).mp (by simpa using hexp2)
    push_cast at h
    linarith
  have hden : 0 < Real.exp ε + 1 := by positivity
  rw [div_lt_iff₀ hden]
  by_contra! hle
  have h1 : ((k : ℝ) + 1) * Real.exp ε ≤ (v : ℝ) - k := by linarith
  have h1lt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have h2 : (k : ℝ) * Real.exp ε < (v : ℝ) - (k + 1) := by nlinarith
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hmul_strict :
      (k : ℝ) * (k + 1) * (Real.exp ε) ^ 2 < ((v : ℝ) - k) * ((v : ℝ) - (k + 1)) := by
    calc (k : ℝ) * (k + 1) * (Real.exp ε) ^ 2
        = (((k : ℝ) + 1) * Real.exp ε) * ((k : ℝ) * Real.exp ε) := by ring
      _ < ((v : ℝ) - k) * ((v : ℝ) - (k + 1)) := by
          exact mul_lt_mul' h1 h2 (mul_nonneg hk_pos.le hexp_pos.le)
            (lt_of_lt_of_le (by positivity) h1)
  linarith

private lemma sub_one_lt_real_div_exp_add_one {v k : ℕ} (hk : 1 < k) (hkv : k < v)
    {ε : ℝ} (hε : 0 < ε)
    (hhi : ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) - (k - 1 : ℕ)) * ((v : ℝ) - k) /
      (((k - 1 : ℕ) : ℝ) * k))) :
    (k : ℝ) - 1 < (v : ℝ) / (Real.exp ε + 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hpos : 0 < ((v : ℝ) - (k - 1 : ℕ)) * ((v : ℝ) - k) / (((k - 1 : ℕ) : ℝ) * k) :=
    threshArg_pos hk1 (by omega) (by omega) hkv
  have hexp2 : (Real.exp ε) ^ 2 ≤
      ((v : ℝ) - (k - 1 : ℕ)) * ((v : ℝ) - k) / (((k - 1 : ℕ) : ℝ) * k) := by
    rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
    exact (Real.le_log_iff_exp_le hpos).mp (by linarith)
  have hk1_real : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : 1 ≤ k := by omega
    exact_mod_cast (by omega : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by rw [← hk1_real]; exact Nat.cast_pos.mpr hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmul : ((k : ℝ) - 1) * (k : ℝ) * (Real.exp ε) ^ 2 ≤
      ((v : ℝ) - (k - 1)) * ((v : ℝ) - k) := by
    rw [hk1_real] at hexp2
    have h := (le_div_iff₀ (by positivity : 0 < ((k : ℝ) - 1) * k)).mp hexp2
    linarith
  have hvk_pos : 0 < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv)
  have hden : 0 < Real.exp ε + 1 := by positivity
  rw [lt_div_iff₀ hden]
  by_contra! hle
  have h1 : (v : ℝ) - (k - 1) ≤ ((k : ℝ) - 1) * Real.exp ε := by linarith
  have h1lt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have h2 : (v : ℝ) - k < (k : ℝ) * Real.exp ε := by nlinarith
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  nlinarith

/-- Floor/ceiling localization: every $k \in K_{\mathrm{opt}}(v, \varepsilon)$ equals
$\lfloor v / (e^\varepsilon + 1) \rfloor$ or $\lceil v / (e^\varepsilon + 1) \rceil$. -/
theorem mem_optKSets_eq_floor_or_ceil {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : k ∈ optKSets v ε) :
    k = Nat.floor ((v : ℝ) / (Real.exp ε + 1)) ∨
      k = Nat.ceil ((v : ℝ) / (Real.exp ε + 1)) := by
  rw [mem_optKSets_iff] at hk
  rcases hk with ⟨⟨hk1, hkv⟩, hlo, hhi⟩
  let x : ℝ := (v : ℝ) / (Real.exp ε + 1)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt_add : x < (k : ℝ) + 1 := by
    rw [optThresh_le_coe_step_iff hk1 hkv] at hlo
    rcases hlo with htop | ⟨hlt, hreal⟩
    · have hexp : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
      have h2 : 2 < Real.exp ε + 1 := by linarith
      have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
      have hx_lt : x < (v : ℝ) / 2 := div_lt_div_of_pos_left hv_pos (by norm_num) h2
      have hv_eq : (v : ℝ) = (k : ℝ) + 1 := by exact_mod_cast htop.symm
      have hv_ge : (2 : ℝ) ≤ v := by exact_mod_cast hv
      linarith
    · exact real_div_exp_add_one_lt_add_one hk1 hlt hε hreal
  have hsub_lt_x : (k : ℝ) - 1 < x := by
    rw [coe_le_optThresh_pred_iff hk1 hkv] at hhi
    rcases hhi with rfl | ⟨hgt, hreal⟩
    · simp only [Nat.cast_one, sub_self]
      have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
      positivity
    · exact sub_one_lt_real_div_exp_add_one hgt hkv hε hreal
  rcases le_total (k : ℝ) x with hle | hge
  · left
    symm
    exact (Nat.floor_eq_iff hx_nonneg).mpr ⟨hle, hx_lt_add⟩
  · right
    symm
    have hkn : k ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hkn]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      exact_mod_cast (by omega : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1)
    rw [hcast]
    exact ⟨hsub_lt_x, hge⟩

/-- Structure of $K_{\mathrm{opt}}(v, \varepsilon)$: if there exists $t \in \mathbb{N}$ with
$1 \le t$ and $t + 1 < v$ such that $\varepsilon = E(t, t+1; v)$, then
`optKSets v ε = {t, t + 1}`; otherwise `optKSets v ε` is a singleton `{k}`. -/
theorem optKSets_eq_pair_or_singleton {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    (∃ t : ℕ, 1 ≤ t ∧ t + 1 < v ∧ (ε : EReal) = optThresh v (t : ℤ) ((t : ℤ) + 1) ∧
        optKSets v ε = {t, t + 1}) ∨
      ((∃ k : ℕ, optKSets v ε = {k}) ∧
        ∀ t : ℕ, 1 ≤ t → t + 1 < v → (ε : EReal) ≠ optThresh v (t : ℤ) ((t : ℤ) + 1)) := by
  by_cases htie : ∃ t : ℕ, 1 ≤ t ∧ t + 1 < v ∧
      (ε : EReal) = optThresh v (t : ℤ) ((t : ℤ) + 1)
  · rcases htie with ⟨t, ht1, htv, heq⟩
    left
    refine ⟨t, ht1, htv, heq, ?_⟩
    have hreal_eq : ε = (1 : ℝ) / 2 * Real.log (((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) /
        ((t : ℝ) * (t + 1 : ℕ))) := by
      have h1 : optThresh v (t : ℤ) ((t : ℤ) + 1) =
          (((1 : ℝ) / 2 * Real.log (((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) /
            ((t : ℝ) * (t + 1 : ℕ)))) : EReal) := by
        rw [show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; rfl]
        exact optThresh_eq_coe ht1 rfl htv
      rw [h1] at heq
      exact EReal.coe_eq_coe_iff.mp heq
    have ht_mem : t ∈ optKSets v ε := by
      rw [mem_optKSets_iff]
      refine ⟨⟨ht1, by omega⟩, heq.symm.le, ?_⟩
      have hstep := optThresh_strictAnti_step (k := t - 1) hv (by omega)
      have hcast1 : ((t - 1 : ℕ) : ℤ) + 1 = (t : ℤ) := by omega
      have hcast2 : ((t - 1 : ℕ) : ℤ) + 2 = (t : ℤ) + 1 := by omega
      rw [hcast1, hcast2] at hstep
      have hcast3 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [hcast3] at hstep
      exact heq.le.trans hstep.le
    have ht1_mem : t + 1 ∈ optKSets v ε := by
      rw [mem_optKSets_iff]
      refine ⟨⟨by omega, htv⟩, ?_, ?_⟩
      · have hstep := optThresh_strictAnti_step (k := t) hv (by omega)
        have h1 : (t : ℤ) + 2 = ((t + 1 : ℕ) : ℤ) + 1 := by omega
        have h2 : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by omega
        rw [h1, h2] at hstep
        exact hstep.le.trans heq.symm.le
      · rw [show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by omega,
          show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by omega]
        exact heq.le
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      have hk' := hk
      rw [mem_optKSets_iff] at hk'
      rcases hk' with ⟨⟨hk1, hkv⟩, hlo, hhi⟩
      rcases lt_trichotomy k t with hlt | rfl | hgt
      · exfalso
        have hrisk := (mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε
          (Finset.mem_Ico.mpr ⟨hk1, hkv⟩)).mp hk t (Finset.mem_Ico.mpr ⟨ht1, by omega⟩)
        have hlt_arg : ((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) / ((t : ℝ) * (t + 1 : ℕ)) <
            ((v : ℝ) - k) * ((v : ℝ) - t) / ((k : ℝ) * t) := by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
          have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := by positivity
          have hvk : 0 < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv)
          have hvt : 0 < (v : ℝ) - t := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
          have hvt1 : 0 < (v : ℝ) - (t + 1 : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr htv)
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have h1 : (v : ℝ) - (t + 1 : ℕ) < (v : ℝ) - k := by
            have : (k : ℝ) < (t + 1 : ℕ) := by exact_mod_cast (by omega : k < t + 1)
            linarith
          have h2 : (k : ℝ) < (t + 1 : ℕ) := by exact_mod_cast (by omega : k < t + 1)
          have hp1 : ((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) <
              ((v : ℝ) - k) * ((v : ℝ) - t) := by nlinarith
          have hp2 : (k : ℝ) * t < (t : ℝ) * (t + 1 : ℕ) := by nlinarith
          exact mul_lt_mul' hp1.le hp2 (by positivity) (by positivity)
        have hlog_lt : (1 : ℝ) / 2 * Real.log (((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) /
            ((t : ℝ) * (t + 1 : ℕ))) <
            (1 : ℝ) / 2 * Real.log (((v : ℝ) - k) * ((v : ℝ) - t) / ((k : ℝ) * t)) :=
          mul_lt_mul_of_pos_left (Real.log_lt_log (threshArg_pos ht1 (by omega) (by omega) htv)
            hlt_arg) (by norm_num)
        have hcmp := (blockDesignRisk_le_iff one_pos hv hk1 hlt (by omega) hε).mp hrisk
        linarith
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hkgt
        · exact Or.inr rfl
        · exfalso
          have hrisk := (mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε
            (Finset.mem_Ico.mpr ⟨hk1, hkv⟩)).mp hk (t + 1) (Finset.mem_Ico.mpr ⟨by omega, htv⟩)
          have hlt_arg : ((v : ℝ) - (t + 1 : ℕ)) * ((v : ℝ) - k) / (((t + 1 : ℕ) : ℝ) * k) <
              ((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) / ((t : ℝ) * (t + 1 : ℕ)) := by
            have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
            have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := by positivity
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hvk : 0 < (v : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkv)
            have hvt : 0 < (v : ℝ) - t := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
            have hvt1 : 0 < (v : ℝ) - (t + 1 : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr htv)
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have h1 : (v : ℝ) - k < (v : ℝ) - t := by
              have : (t : ℝ) < k := Nat.cast_lt.mpr hgt
              linarith
            have h2 : (t : ℝ) < k := Nat.cast_lt.mpr hgt
            have hp1 : ((v : ℝ) - (t + 1 : ℕ)) * ((v : ℝ) - k) <
                ((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) := by nlinarith
            have hp2 : (t : ℝ) * (t + 1 : ℕ) < ((t + 1 : ℕ) : ℝ) * k := by nlinarith
            exact mul_lt_mul' hp1.le hp2 (by positivity) (by positivity)
          have hlog_lt : (1 : ℝ) / 2 * Real.log (((v : ℝ) - (t + 1 : ℕ)) * ((v : ℝ) - k) /
              (((t + 1 : ℕ) : ℝ) * k)) <
              (1 : ℝ) / 2 * Real.log (((v : ℝ) - t) * ((v : ℝ) - (t + 1 : ℕ)) /
                ((t : ℝ) * (t + 1 : ℕ))) :=
            mul_lt_mul_of_pos_left (Real.log_lt_log (threshArg_pos (by omega) hk1 htv hkv)
              hlt_arg) (by norm_num)
          have hlt_risk := (blockDesignRisk_lt_iff one_pos hv (by omega) hkgt hkv hε).mpr
            (hlog_lt.trans_eq hreal_eq.symm)
          exact not_lt_of_ge hrisk hlt_risk
    · rintro (rfl | rfl)
      · exact ht_mem
      · exact ht1_mem
  · push Not at htie
    right
    refine ⟨?_, htie⟩
    obtain ⟨k, hk⟩ := optKSets_nonempty hv hε
    refine ⟨k, ?_⟩
    ext k'
    rw [Finset.mem_singleton]
    constructor
    · intro hk'
      by_contra hne
      have h_pair : ∀ (a b : ℕ), a ∈ optKSets v ε → b ∈ optKSets v ε → a < b → False := by
        intro a b ha hb hlt
        have ha_mem := ha
        have hb_mem := hb
        rw [mem_optKSets_iff] at ha_mem hb_mem
        rcases ha_mem with ⟨⟨ha1, hav⟩, _, _⟩
        rcases hb_mem with ⟨⟨hb1, hbv⟩, _, _⟩
        have heq_risk : blockDesignRisk 1 v a ε = blockDesignRisk 1 v b ε :=
          le_antisymm
            ((mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε
              (Finset.mem_Ico.mpr ⟨ha1, hav⟩)).mp ha b (Finset.mem_Ico.mpr ⟨hb1, hbv⟩))
            ((mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε
              (Finset.mem_Ico.mpr ⟨hb1, hbv⟩)).mp hb a (Finset.mem_Ico.mpr ⟨ha1, hav⟩))
        have hreal_eq : ε = (1 : ℝ) / 2 * Real.log (((v : ℝ) - a) * ((v : ℝ) - b) /
            ((a : ℝ) * b)) :=
          (blockDesignRisk_eq_iff one_pos hv ha1 hlt hbv hε).mp heq_risk
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hgap
        · refine htie a ha1 hbv ?_
          rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
            optThresh_eq_coe ha1 rfl hbv]
          exact congrArg Real.toEReal hreal_eq
        · have hmin_mid := (mem_optKSets_iff_forall_blockDesignRisk_le one_pos hv hε
            (Finset.mem_Ico.mpr ⟨ha1, hav⟩)).mp ha (a + 1)
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have hle_mid := (blockDesignRisk_le_iff one_pos hv ha1 (Nat.lt_succ_self a)
            (by omega) hε).mp hmin_mid
          have hlt_arg : ((v : ℝ) - a) * ((v : ℝ) - b) / ((a : ℝ) * b) <
              ((v : ℝ) - a) * ((v : ℝ) - (a + 1 : ℕ)) / ((a : ℝ) * (a + 1 : ℕ)) := by
            have hapos : (0 : ℝ) < a := Nat.cast_pos.mpr ha1
            have ha1pos : (0 : ℝ) < (a + 1 : ℕ) := by positivity
            have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
            have hva : 0 < (v : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr hav)
            have hvb : 0 < (v : ℝ) - b := sub_pos.mpr (Nat.cast_lt.mpr hbv)
            have hva1 : 0 < (v : ℝ) - (a + 1 : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have h1 : (v : ℝ) - b < (v : ℝ) - (a + 1 : ℕ) := by
              have : ((a + 1 : ℕ) : ℝ) < b := Nat.cast_lt.mpr hgap
              linarith
            have h2 : ((a + 1 : ℕ) : ℝ) < b := Nat.cast_lt.mpr hgap
            have hp1 : ((v : ℝ) - a) * ((v : ℝ) - b) <
                ((v : ℝ) - a) * ((v : ℝ) - (a + 1 : ℕ)) := by nlinarith
            have hp2 : (a : ℝ) * (a + 1 : ℕ) < (a : ℝ) * b := by nlinarith
            exact mul_lt_mul' hp1.le hp2 (by positivity) (by positivity)
          have hlog_lt : (1 : ℝ) / 2 * Real.log (((v : ℝ) - a) * ((v : ℝ) - b) /
              ((a : ℝ) * b)) <
              (1 : ℝ) / 2 * Real.log (((v : ℝ) - a) * ((v : ℝ) - (a + 1 : ℕ)) /
                ((a : ℝ) * (a + 1 : ℕ))) :=
            mul_lt_mul_of_pos_left (Real.log_lt_log (threshArg_pos ha1 (by omega) hav hbv) hlt_arg)
              (by norm_num)
          linarith
      rcases lt_trichotomy k' k with hlt | heq | hgt
      · exact h_pair k' k hk' hk hlt
      · exact hne heq
      · exact h_pair k k' hk hk' hgt
    · rintro rfl
      exact hk

/-- Optimal uniformity parameter $k^* := \arg\min_{k \in K_{\mathrm{opt}}(v, \varepsilon)}
v / \gcd(v, k)$ minimizing communication cost among PUT-optimal uniformity parameters
(defaulting to $0$ if $K_{\mathrm{opt}}(v, \varepsilon)$ is empty). -/
noncomputable def kStar (v : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact if h : (optKSets v ε).Nonempty then
    ((optKSets v ε).filter fun k ↦
      ∀ k' ∈ optKSets v ε, v / Nat.gcd v k ≤ v / Nat.gcd v k').min'
      (by
        obtain ⟨k₀, hk₀, hmin⟩ := (optKSets v ε).exists_min_image (fun k ↦ v / Nat.gcd v k) h
        exact ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hmin⟩⟩)
  else 0

/-- Unfolding formula for `Papers.arxiv_2307_03962.kStar` when `optKSets v ε` is nonempty. -/
lemma kStar_eq_min' {v : ℕ} {ε : ℝ} (h : (optKSets v ε).Nonempty) :
    kStar v ε = by
      classical
      exact ((optKSets v ε).filter fun k ↦
        ∀ k' ∈ optKSets v ε, v / Nat.gcd v k ≤ v / Nat.gcd v k').min'
        (by
          obtain ⟨k₀, hk₀, hmin⟩ := (optKSets v ε).exists_min_image (fun k ↦ v / Nat.gcd v k) h
          exact ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hmin⟩⟩) := by
  classical
  simp [kStar, h]

/-- For $v \ge 2$ and $\varepsilon > 0$, `kStar v ε` belongs to `optKSets v ε`. -/
lemma kStar_mem_optKSets {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    kStar v ε ∈ optKSets v ε := by
  classical
  have hne := optKSets_nonempty hv hε
  rw [kStar_eq_min' hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Strict positivity of `kStar v ε` for $v \ge 2$ and $\varepsilon > 0$. -/
lemma kStar_pos {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) : 0 < kStar v ε :=
  (mem_optKSets_iff.mp (kStar_mem_optKSets hv hε)).1.1

/-- Strict upper bound `kStar v ε < v` for $v \ge 2$ and $\varepsilon > 0$. -/
lemma kStar_lt {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) : kStar v ε < v :=
  (mem_optKSets_iff.mp (kStar_mem_optKSets hv hε)).1.2

/-- Communication-minimality of `kStar v ε`: for every $k \in K_{\mathrm{opt}}(v, \varepsilon)$,
$v / \gcd(v, k^*) \le v / \gcd(v, k)$. -/
lemma div_gcd_kStar_le {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : k ∈ optKSets v ε) :
    v / Nat.gcd v (kStar v ε) ≤ v / Nat.gcd v k := by
  classical
  have hne := optKSets_nonempty hv hε
  rw [kStar_eq_min' hne]
  have hmem := Finset.min'_mem ((optKSets v ε).filter fun k ↦
    ∀ k' ∈ optKSets v ε, v / Nat.gcd v k ≤ v / Nat.gcd v k')
    (by
      obtain ⟨k₀, hk₀, hmin⟩ := (optKSets v ε).exists_min_image (fun k ↦ v / Nat.gcd v k) hne
      exact ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, hmin⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 k hk

/-- Risk minimality of `kStar v ε` over all $k \in \{1, \dots, v - 1\}$. -/
lemma blockDesignRisk_kStar_le {n v : ℕ} (hn : 0 < n) (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 v) :
    blockDesignRisk n v (kStar v ε) ε ≤ blockDesignRisk n v k ε :=
  (mem_optKSets_iff_forall_blockDesignRisk_le hn hv hε
    (Finset.mem_Ico.mpr ⟨kStar_pos hv hε, kStar_lt hv hε⟩)).mp
    (kStar_mem_optKSets hv hε) k hk

/-- Floor/ceiling localization for `kStar v ε`. -/
lemma kStar_eq_floor_or_ceil {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    kStar v ε = Nat.floor ((v : ℝ) / (Real.exp ε + 1)) ∨
      kStar v ε = Nat.ceil ((v : ℝ) / (Real.exp ε + 1)) :=
  mem_optKSets_eq_floor_or_ceil hv hε (kStar_mem_optKSets hv hε)

@[simp]
lemma optKSets_two (ε : ℝ) : optKSets 2 ε = {1} := by
  ext k
  simp only [mem_optKSets_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, _⟩; omega
  · rintro rfl
    refine ⟨⟨le_rfl, by norm_num⟩, ?_, ?_⟩
    · rw [show ((1 : ℕ) : ℤ) = (2 : ℤ) - 1 by norm_num,
        show (2 : ℤ) - 1 + 1 = (2 : ℤ) by norm_num]
      rw [show optThresh 2 ((2 : ℤ) - 1) 2 = ⊥ from optThresh_sub_one_self (v := 2) le_rfl]
      exact bot_le
    · rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num,
        show ((1 : ℕ) : ℤ) = 1 by norm_num, optThresh_zero_one]
      exact le_top

@[simp]
lemma kStar_two {ε : ℝ} (hε : 0 < ε) : kStar 2 ε = 1 := by
  have hmem := kStar_mem_optKSets (v := 2) le_rfl hε
  rw [optKSets_two ε, Finset.mem_singleton] at hmem
  exact hmem

/-- For even $v \ge 4$ and $\varepsilon > 0$, $v / 2 \in K_{\mathrm{opt}}(v, \varepsilon)$ if and
only if $\varepsilon \le \frac{1}{2} \ln \frac{v + 2}{v - 2}$. -/
theorem mem_optKSets_div_two_iff_of_even {v : ℕ} (heven : Even v) (hv : 4 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    v / 2 ∈ optKSets v ε ↔
      ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) + 2) / ((v : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 2 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, mem_optKSets_iff]
  have hm1 : 1 ≤ m := by omega
  have hm2 : m < m + m := by omega
  have hm_succ : m + 1 < m + m := by omega
  rw [optThresh_le_coe_step_iff hm1 hm2, coe_le_optThresh_pred_iff hm1 hm2]
  have hlo : (1 : ℝ) / 2 * Real.log ((((m + m : ℕ) : ℝ) - m) *
      (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) / ((m : ℝ) * (m + 1 : ℕ))) ≤ ε := by
    have hnum_lt : (((m + m : ℕ) : ℝ) - m) * (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) ≤
        (m : ℝ) * (m + 1 : ℕ) := by
      push_cast
      have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hpos : 0 < (((m + m : ℕ) : ℝ) - m) * (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) /
        ((m : ℝ) * (m + 1 : ℕ)) :=
      threshArg_pos hm1 (by omega) hm2 hm_succ
    have hle1 : (((m + m : ℕ) : ℝ) - m) * (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) /
        ((m : ℝ) * (m + 1 : ℕ)) ≤ 1 := (div_le_one (by positivity)).mpr hnum_lt
    have hlog_nonpos : Real.log ((((m + m : ℕ) : ℝ) - m) * (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) /
        ((m : ℝ) * (m + 1 : ℕ))) ≤ 0 := Real.log_nonpos hpos.le hle1
    linarith
  have harg_eq : (((m + m : ℕ) : ℝ) - (m - 1 : ℕ)) * (((m + m : ℕ) : ℝ) - m) /
      (((m - 1 : ℕ) : ℝ) * m) = (((m + m : ℕ) : ℝ) + 2) / (((m + m : ℕ) : ℝ) - 2) := by
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      exact_mod_cast (by omega : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1)
    rw [hm1_cast]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hden_eq : (m : ℝ) + m - 2 = 2 * ((m : ℝ) - 1) := by ring
    rw [hden_eq]
    field_simp [hm_ne, hm1_ne]
    ring
  constructor
  · rintro ⟨_, _, hhi⟩
    rcases hhi with h1 | ⟨_, hreal⟩
    · omega
    · rwa [harg_eq] at hreal
  · intro hle
    refine ⟨⟨hm1, hm2⟩, Or.inr ⟨hm_succ, hlo⟩, Or.inr ⟨hm, ?_⟩⟩
    rwa [harg_eq]

/-- For even $v \ge 4$ in the high-privacy regime
$0 < \varepsilon \le \frac{1}{2} \ln \frac{v + 2}{v - 2}$, the optimal uniformity parameter
satisfies `kStar v ε = v / 2`. -/
theorem kStar_div_two_of_even {v : ℕ} (heven : Even v) (hv : 4 ≤ v) {ε : ℝ} (hε : 0 < ε)
    (hhi : ε ≤ (1 : ℝ) / 2 * Real.log (((v : ℝ) + 2) / ((v : ℝ) - 2))) :
    kStar v ε = v / 2 := by
  have hmem : v / 2 ∈ optKSets v ε := (mem_optKSets_div_two_iff_of_even heven hv hε).mpr hhi
  obtain ⟨m, rfl⟩ := heven
  have hm : 2 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv] at hmem ⊢
  have hgcd_m : (m + m) / Nat.gcd (m + m) m = 2 := by
    have hdvd : m ∣ 2 * m := ⟨2, by ring⟩
    rw [show m + m = 2 * m by omega, Nat.gcd_eq_right hdvd]
    exact Nat.mul_div_cancel 2 (by omega)
  have hle2 : (m + m) / Nat.gcd (m + m) (kStar (m + m) ε) ≤ 2 := by
    calc (m + m) / Nat.gcd (m + m) (kStar (m + m) ε)
        ≤ (m + m) / Nat.gcd (m + m) m := div_gcd_kStar_le (by omega) hε hmem
      _ = 2 := hgcd_m
  rcases optKSets_eq_pair_or_singleton (by omega : 2 ≤ m + m) hε with
    ⟨t, ht1, htv, heq, hset⟩ | ⟨⟨k₀, hset⟩, _⟩
  · have hmem_set := hmem
    have hk_set := kStar_mem_optKSets (by omega : 2 ≤ m + m) hε
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem_set hk_set
    rcases hmem_set with rfl | hmt
    · exfalso
      have hpos : (0 : EReal) < (ε : EReal) := EReal.coe_lt_coe_iff.mpr hε
      rw [heq, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
        optThresh_eq_coe (by omega) rfl htv] at hpos
      have hpos_real : 0 < (1 : ℝ) / 2 * Real.log ((((m + m : ℕ) : ℝ) - m) *
          (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) / ((m : ℝ) * (m + 1 : ℕ))) :=
        EReal.coe_lt_coe_iff.mp hpos
      have hnum_lt : (((m + m : ℕ) : ℝ) - m) * (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) ≤
          (m : ℝ) * (m + 1 : ℕ) := by
        push_cast; nlinarith
      have hlog_le : Real.log ((((m + m : ℕ) : ℝ) - m) * (((m + m : ℕ) : ℝ) - (m + 1 : ℕ)) /
          ((m : ℝ) * (m + 1 : ℕ))) ≤ 0 :=
        Real.log_nonpos (threshArg_pos (by omega) (by omega) (by omega) htv).le
          ((div_le_one (by positivity)).mpr hnum_lt)
      linarith
    · have ht_eq : t = m - 1 := by omega
      subst ht_eq
      rcases hk_set with hk_eq | hk_eq
      · exfalso
        have hgt2 : 2 < (m + m) / Nat.gcd (m + m) (m - 1) := by
          have hg_dvd1 : Nat.gcd (m + m) (m - 1) ∣ m + m := Nat.gcd_dvd_left _ _
          have hg_dvd2 : Nat.gcd (m + m) (m - 1) ∣ m - 1 := Nat.gcd_dvd_right _ _
          have hg_dvd_diff : Nat.gcd (m + m) (m - 1) ∣ 2 := by
            have hrel : 2 * (m - 1) + 2 = m + m := by omega
            have h1 : Nat.gcd (m + m) (m - 1) ∣ 2 * (m - 1) := dvd_mul_of_dvd_right hg_dvd2 2
            exact (Nat.dvd_add_right h1).mp (hrel ▸ hg_dvd1)
          have hg_le2 : Nat.gcd (m + m) (m - 1) ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd_diff
          have hg_pos : 0 < Nat.gcd (m + m) (m - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
          rcases eq_or_lt_of_le hm with rfl | hm3
          · norm_num at hle2 hk_eq ⊢
          · have hq : 2 < (m + m) / 2 := by omega
            have hdvd := Nat.div_le_div_left (a := m + m) hg_le2 hg_pos
            omega
        rw [hk_eq] at hle2
        omega
      · omega
  · have hmem_set := hmem
    have hk_set := kStar_mem_optKSets (by omega : 2 ≤ m + m) hε
    rw [hset, Finset.mem_singleton] at hmem_set hk_set
    omega

/-- Exact evaluation of `optKSets 2 ε` for binary randomized response: `optKSets 2 ε = {1}`. -/
lemma binaryRR_optKSets (ε : ℝ) : optKSets 2 ε = {1} :=
  optKSets_two ε

/-- Exact evaluation of `kStar 2 ε` for binary randomized response: `kStar 2 ε = 1`. -/
lemma binaryRR_kStar {ε : ℝ} (hε : 0 < ε) : kStar 2 ε = 1 :=
  kStar_two hε

end BlockDesignRiskAndThresholds

end Papers.arxiv_2307_03962
