module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_11506.Defs
public import Papers.arxiv_2306_11506.Expansions

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Ratio Asymptotics and Signed Stirling Matrix Representation

This module formalizes the higher-order rational elimination asymptotics for the maximum $M$ and
second gap $g_2$ and the signed Stirling matrix representation of $R_v^{(k)}(t)$ in terms of
$u$-derivatives from Section 3.3 (Theorem 3.11 and Remark 3.12, eqs. (15)–(16)) of
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
*Max-convolution through numerics and tropical geometry* (`arXiv:2306.11506`), under standard Lean
axioms.

## Main declarations

- **Higher-order ratio combinations (Theorem 3.11, eqs. (15)–(16))**:
  `isBigO_higherRatio_combined_max` and `isBigO_higherRatio_combined_secondGap`.
- **Signed Stirling matrix representation (Remark 3.12)**:
  `stirlingRatioMatrix`, `stirlingRatioMatrix_def`, `stirlingRatioMatrix_four_eq`,
  `higherRatio_eq_sum_stirlingRatioMatrix`, `higherRatio_one_eq_uDeriv`,
  `higherRatio_two_eq_uDeriv`, `higherRatio_three_eq_uDeriv`, and `higherRatio_four_eq_uDeriv`.

## Source correspondence

- Theorem 3.11 (`\label{thm:HigherRatioOtherInformation}`, eqs. (15)–(16)):
  `isBigO_higherRatio_combined_max`, `isBigO_higherRatio_combined_secondGap`.
- Remark 3.12: `stirlingRatioMatrix`, `stirlingRatioMatrix_def`,
  `stirlingRatioMatrix_four_eq`, `higherRatio_eq_sum_stirlingRatioMatrix`,
  `higherRatio_one_eq_uDeriv`, `higherRatio_two_eq_uDeriv`, `higherRatio_three_eq_uDeriv`,
  `higherRatio_four_eq_uDeriv`.

## Formalization Notes

- In Remark 3.12, both the explicit formulas for $R^{(2)}(t)$ and
  $R^{(4)}(t)$ and rows 2 and 4 of the matrix $A^{(4)}$ (`[-1, 1]` and `[-1, 11/6, -1, 1/6]`)
  have reversed signs relative to $R_v^{(k)}(t) = \frac{(-1)^{k-1}}{(k-1)!}\sum_{j=1}^k s(k, j)\,
  \mathcal{D}_v^{(j)}(t)$. Using the signed Stirling numbers `Nat.signedStirlingFirst` gives the
  consistent identities $R^{(2)}(t) = \mathcal{D}^{(1)}(t) - \mathcal{D}^{(2)}(t)$ and
  $R^{(4)}(t) = (6\mathcal{D}^{(1)}(t) - 11\mathcal{D}^{(2)}(t) + 6\mathcal{D}^{(3)}(t) -
  \mathcal{D}^{(4)}(t)) / 6$ (`higherRatio_two_eq_uDeriv`, `higherRatio_four_eq_uDeriv`, and
  `higherRatio_eq_sum_stirlingRatioMatrix`, with counterexample
  `higherRatio_two_sign_counterexample`).
-/

public section

open Asymptotics Filter Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2306_11506

/-! ### Theorem 3.11: Higher-order elimination asymptotics for $M$ and $g_2$ -/

section ThmHigherRatioOtherInformation

variable {n : ℕ} [NeZero n]

private lemma higherRatio_three_term_asymptotic (v : Fin n → ℤ)
    (h2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) {k : ℕ} (hk : 1 ≤ k) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    let G : ℕ := ⌊secondGap vr⌋₊
    let c₀ : ℝ := (G : ℝ) * seriesCoeff v G
    ∃ R > 1, ∃ B ≥ 0, ∀ t > R,
      ∃ E : ℝ, |E| ≤ B ∧
        higherRatio vr k t =
          vecMax vr - c₀ * ((G + k - 1).choose (k - 1) : ℝ) * t ^ (-secondGap vr) +
            E * t ^ (-secondGap vr - 1) := by
  intro vr G c₀
  obtain ⟨g₀, hg₀_pos, hg₀_eq⟩ := secondGap_intCast v h2
  have hG_eq : G = g₀ := by
    dsimp [G]
    rw [hg₀_eq, Nat.floor_natCast]
  have hG_pos : 1 ≤ G := by omega
  have hgap_cast : secondGap vr = (G : ℝ) := by rw [hg₀_eq, hG_eq]
  obtain ⟨R, hR1, hR⟩ := tsum_higherRatio v hk
  set R₁ : ℝ := R + 1
  have hR₁_gt_R : R < R₁ := by linarith
  have hR₁_pos : 0 < R₁ := by linarith
  obtain ⟨hsumm_R₁, _⟩ := hR R₁ hR₁_gt_R
  set term : ℕ → ℝ → ℝ := fun j t ↦
    (j : ℝ) * ((j + k - 1).choose (k - 1) : ℝ) * seriesCoeff v j * t ^ (-(j : ℝ))
  have hsumm_abs_R₁ : Summable (fun j : ℕ ↦ |term j R₁|) := hsumm_R₁.abs
  have hshift_abs : Summable (fun m : ℕ ↦ |term (m + (G + 1)) R₁|) :=
    (summable_nat_add_iff (G + 1)).mpr hsumm_abs_R₁
  set B : ℝ := (∑' m : ℕ, |term (m + (G + 1)) R₁|) * R₁ ^ (G + 1)
  have hB0 : 0 ≤ B := mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (pow_nonneg hR₁_pos.le _)
  refine ⟨R₁, by linarith, B, hB0, fun t ht ↦ ?_⟩
  have ht_gt_R : R < t := hR₁_gt_R.trans ht
  have ht0 : 0 < t := zero_lt_one.trans (hR1.trans ht_gt_R)
  obtain ⟨hsumm_t, heq_t⟩ := hR t ht_gt_R
  have hsplit := Summable.sum_add_tsum_nat_add (G + 1) hsumm_t
  have hfin_sum : ∑ j ∈ Finset.range (G + 1), term j t =
      c₀ * ((G + k - 1).choose (k - 1) : ℝ) * t ^ (-secondGap vr) := by
    rw [Finset.sum_eq_single G]
    · dsimp [term, c₀]
      rw [hgap_cast]
      ring
    · intro j hj hjG
      have hj_lt_G : j < G := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjG
      by_cases hj0 : j = 0
      · subst hj0
        simp [term]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hj_lt_gap : (j : ℝ) < secondGap vr := by
          rw [hgap_cast]
          exact_mod_cast hj_lt_G
        have hsc0 : seriesCoeff v j = 0 := seriesCoeff_eq_zero_of_lt_secondGap v hj1 hj_lt_gap
        simp [term, hsc0]
    · intro hG_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self G)) hG_not
  set E : ℝ := -(∑' m : ℕ,
    ((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
      seriesCoeff v (m + (G + 1)) * t ^ (-(m : ℝ)))
  have htail_eq : ∑' m : ℕ, term (m + (G + 1)) t = -E * t ^ (-secondGap vr - 1) := by
    dsimp [E, term]
    rw [neg_neg, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    have hexp : -(((m + (G + 1) : ℕ) : ℝ)) = -(m : ℝ) + (-secondGap vr - 1) := by
      rw [hgap_cast]
      push_cast
      ring
    rw [hexp, Real.rpow_add ht0]
    ring
  refine ⟨E, ?_, ?_⟩
  · -- bound `|E| ≤ B`
    have hE_abs : |E| = |∑' m : ℕ, term (m + (G + 1)) t * t ^ (G + 1)| := by
      dsimp [E, term]
      rw [abs_neg]
      congr 1
      refine tsum_congr fun m ↦ ?_
      have hpow : t ^ (-(((m + (G + 1) : ℕ) : ℝ))) * t ^ (G + 1) = t ^ (-(m : ℝ)) := by
        rw [← Real.rpow_natCast t (G + 1), ← Real.rpow_add ht0]
        congr 1
        push_cast
        ring
      calc ((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              seriesCoeff v (m + (G + 1)) * t ^ (-(m : ℝ))
          = ((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              seriesCoeff v (m + (G + 1)) *
              (t ^ (-(((m + (G + 1) : ℕ) : ℝ))) * t ^ (G + 1)) := by rw [hpow]
        _ = ((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              seriesCoeff v (m + (G + 1)) * t ^ (-(((m + (G + 1) : ℕ) : ℝ))) *
              t ^ (G + 1) := by ring
    have hsumm_m : Summable (fun m : ℕ ↦ |term (m + (G + 1)) R₁| * R₁ ^ (G + 1)) :=
      hshift_abs.mul_right _
    have hterm_le : ∀ m : ℕ,
        ‖term (m + (G + 1)) t * t ^ (G + 1)‖ ≤ |term (m + (G + 1)) R₁| * R₁ ^ (G + 1) := by
      intro m
      conv_lhs =>
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht0 _)]
        dsimp [term]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      conv_rhs =>
        dsimp [term]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hR₁_pos _)]
      have hpow_le : t ^ (-(((m + (G + 1) : ℕ) : ℝ))) * t ^ (G + 1) ≤
          R₁ ^ (-(((m + (G + 1) : ℕ) : ℝ))) * R₁ ^ (G + 1) := by
        have h1 : t ^ (-(((m + (G + 1) : ℕ) : ℝ))) * t ^ (G + 1) = t ^ (-(m : ℝ)) := by
          rw [← Real.rpow_natCast t (G + 1), ← Real.rpow_add ht0]
          congr 1; push_cast; ring
        have h2 : R₁ ^ (-(((m + (G + 1) : ℕ) : ℝ))) * R₁ ^ (G + 1) = R₁ ^ (-(m : ℝ)) := by
          rw [← Real.rpow_natCast R₁ (G + 1), ← Real.rpow_add hR₁_pos]
          congr 1; push_cast; ring
        rw [h1, h2]
        exact Real.rpow_le_rpow_of_nonpos hR₁_pos ht.le (neg_nonpos.mpr (Nat.cast_nonneg m))
      have hc_nonneg : 0 ≤ ((m + (G + 1) : ℕ) : ℝ) *
          (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) * |seriesCoeff v (m + (G + 1))| := by
        positivity
      calc ((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              |seriesCoeff v (m + (G + 1))| * t ^ (-(((m + (G + 1) : ℕ) : ℝ))) * t ^ (G + 1)
          = (((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              |seriesCoeff v (m + (G + 1))|) *
              (t ^ (-(((m + (G + 1) : ℕ) : ℝ))) * t ^ (G + 1)) := by ring
        _ ≤ (((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              |seriesCoeff v (m + (G + 1))|) *
              (R₁ ^ (-(((m + (G + 1) : ℕ) : ℝ))) * R₁ ^ (G + 1)) :=
            mul_le_mul_of_nonneg_left hpow_le hc_nonneg
        _ = ((m + (G + 1) : ℕ) : ℝ) * (((m + (G + 1)) + k - 1).choose (k - 1) : ℝ) *
              |seriesCoeff v (m + (G + 1))| * R₁ ^ (-(((m + (G + 1) : ℕ) : ℝ))) *
              R₁ ^ (G + 1) := by ring
    rw [hE_abs]
    calc |∑' m : ℕ, term (m + (G + 1)) t * t ^ (G + 1)|
        ≤ ∑' m : ℕ, |term (m + (G + 1)) R₁| * R₁ ^ (G + 1) :=
          (norm_tsum_le_tsum_norm (hsumm_m.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)).trans
            (Summable.tsum_le_tsum hterm_le
              (hsumm_m.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le) hsumm_m)
      _ = B := tsum_mul_right
  · rw [heq_t]
    change vecMax vr - ∑' j : ℕ, term j t =
      vecMax vr - c₀ * ((G + k - 1).choose (k - 1) : ℝ) * t ^ (-secondGap vr) +
        E * t ^ (-secondGap vr - 1)
    rw [← hsplit, hfin_sum, htail_eq]
    ring

/-- Higher-order combination of $R_v^{(1)}, R_v^{(2)}, R_v^{(3)}$ accelerating convergence to $M$
with error $O(t^{-g_2 - 1})$ (Theorem 3.11, eq. (15)). -/
theorem isBigO_higherRatio_combined_max (v : Fin n → ℤ)
    (h2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    (fun t : ℝ ↦
      (2 * higherRatio vr 1 t * higherRatio vr 3 t -
        higherRatio vr 2 t * (higherRatio vr 1 t + higherRatio vr 2 t)) /
      (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) -
      vecMax vr) =O[atTop] (fun t : ℝ ↦ t ^ (-secondGap vr - 1)) := by
  intro vr
  obtain ⟨g₀, hg₀_pos, hg₀_eq⟩ := secondGap_intCast v h2
  set G : ℕ := ⌊secondGap vr⌋₊
  have hG_eq : G = g₀ := by
    dsimp [G]
    rw [hg₀_eq, Nat.floor_natCast]
  have hgap_cast : secondGap vr = (G : ℝ) := by rw [hg₀_eq, hG_eq]
  have hgap_pos : 0 < secondGap vr := secondGap_pos vr h2
  set c₀ : ℝ := (G : ℝ) * seriesCoeff v G
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    rw [seriesCoeff_secondGap v h2]
    have hG_r : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (hG_eq ▸ hg₀_pos)
    have hm1 : (0 : ℝ) < (mult vr (secondMax vr) : ℝ) :=
      Nat.cast_pos.mpr (mult_secondMax_pos vr h2)
    have hm2 : (0 : ℝ) < (maxMult vr : ℝ) := Nat.cast_pos.mpr (maxMult_pos vr)
    positivity
  obtain ⟨R₁, hR₁, B₁, hB₁, h1⟩ := higherRatio_three_term_asymptotic v h2 (k := 1) le_rfl
  obtain ⟨R₂, hR₂, B₂, hB₂, h2'⟩ := higherRatio_three_term_asymptotic v h2 (k := 2) (by omega)
  obtain ⟨R₃, hR₃, B₃, hB₃, h3⟩ := higherRatio_three_term_asymptotic v h2 (k := 3) (by omega)
  have hch1 : ((G + 1 - 1).choose (1 - 1) : ℝ) = 1 := by simp
  have hch2 : ((G + 2 - 1).choose (2 - 1) : ℝ) = secondGap vr + 1 := by
    have h21 : G + 2 - 1 = G + 1 := by omega
    have h11 : 2 - 1 = 1 := rfl
    rw [h21, h11, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, hgap_cast]
  have hch3 : ((G + 3 - 1).choose (3 - 1) : ℝ) =
      (secondGap vr + 1) * (secondGap vr + 2) / 2 := by
    have h31 : G + 3 - 1 = G + 2 := by omega
    have h32 : 3 - 1 = 2 := rfl
    rw [h31, h32]
    have hnat : 2 * (G + 2).choose 2 = (G + 1) * (G + 2) := by
      have hsub : G + 2 - 1 = G + 1 := by omega
      rw [Nat.choose_two_right, hsub, mul_comm (G + 2) (G + 1)]
      set P := (G + 1) * (G + 2)
      have heven : Even P := Nat.even_mul_succ_self (G + 1)
      obtain ⟨q, hq⟩ := heven
      omega
    have hcast : 2 * ((G + 2).choose 2 : ℝ) = (secondGap vr + 1) * (secondGap vr + 2) := by
      rw [hgap_cast]
      exact_mod_cast hnat
    linarith
  set B_den : ℝ := B₁ + 3 * B₂ + 2 * B₃
  have hB_den : 0 ≤ B_den := by linarith
  set c_den : ℝ := c₀ * (secondGap vr) ^ 2 / 2
  have hc_den : 0 < c_den := by positivity
  set C_num : ℝ :=
    (2 * c₀ * B₃ + 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * B₁ +
      2 * B₁ * B₃ + (c₀ * (secondGap vr + 1)) * (B₁ + B₂) +
      B₂ * (c₀ + c₀ * (secondGap vr + 1) + B₁ + B₂))
  have hC_num : 0 ≤ C_num := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_num / c_den, ?_⟩
  set T₀ : ℝ := max (max (max R₁ R₂) R₃) ((B_den + 1) / c_den + 1)
  filter_upwards [eventually_gt_atTop T₀] with t ht
  have htR₁ : R₁ < t := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))) ht
  have htR₂ : R₂ < t := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))) ht
  have htR₃ : R₃ < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
  have htT : (B_den + 1) / c_den + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht1 : 1 < t := hR₁.trans htR₁
  have ht0 : 0 < t := zero_lt_one.trans ht1
  obtain ⟨E₁, hE₁, hHR₁⟩ := h1 t htR₁
  obtain ⟨E₂, hE₂, hHR₂⟩ := h2' t htR₂
  obtain ⟨E₃, hE₃, hHR₃⟩ := h3 t htR₃
  rw [hch1] at hHR₁
  rw [hch2] at hHR₂
  rw [hch3] at hHR₃
  set eps : ℝ := t ^ (-secondGap vr)
  set del : ℝ := t ^ (-1 : ℝ)
  have heps_pos : 0 < eps := Real.rpow_pos_of_pos ht0 _
  have hdel_pos : 0 < del := Real.rpow_pos_of_pos ht0 _
  have hdel_lt1 : del < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (by norm_num)
  have heps_del : t ^ (-secondGap vr - 1) = eps * del := by
    dsimp [eps, del]
    rw [← Real.rpow_add ht0]
    congr 1
  rw [heps_del] at hHR₁ hHR₂ hHR₃
  set S₁ : ℝ := -c₀ * eps + E₁ * (eps * del)
  set S₂ : ℝ := -(c₀ * (secondGap vr + 1)) * eps + E₂ * (eps * del)
  set S₃ : ℝ := -(c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * eps + E₃ * (eps * del)
  have hR1_eq : higherRatio vr 1 t = vecMax vr + S₁ := by dsimp [S₁]; linarith
  have hR2_eq : higherRatio vr 2 t = vecMax vr + S₂ := by dsimp [S₂]; linarith
  have hR3_eq : higherRatio vr 3 t = vecMax vr + S₃ := by dsimp [S₃]; linarith
  have hden_eq : higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t =
      eps * (-c₀ * (secondGap vr) ^ 2 + (E₁ - 3 * E₂ + 2 * E₃) * del) := by
    rw [hR1_eq, hR2_eq, hR3_eq]
    dsimp [S₁, S₂, S₃]
    ring
  have hrem_le : |(E₁ - 3 * E₂ + 2 * E₃) * del| ≤ c_den := by
    have hdel_inv : del = t⁻¹ := Real.rpow_neg_one t
    have h1 : |E₁ - 3 * E₂ + 2 * E₃| ≤ B_den := by
      calc |E₁ - 3 * E₂ + 2 * E₃|
          ≤ |E₁ - 3 * E₂| + |2 * E₃| := abs_add_le _ _
        _ ≤ |E₁| + |3 * E₂| + |2 * E₃| := by linarith [abs_sub E₁ (3 * E₂)]
        _ = |E₁| + 3 * |E₂| + 2 * |E₃| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ B₁ + 3 * B₂ + 2 * B₃ := by linarith
    have ht_gt : (B_den + 1) / c_den < t := by linarith
    calc |(E₁ - 3 * E₂ + 2 * E₃) * del|
        = |E₁ - 3 * E₂ + 2 * E₃| * t⁻¹ := by rw [abs_mul, hdel_inv, abs_of_pos (inv_pos.mpr ht0)]
      _ ≤ (B_den + 1) * t⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ht0.le)
      _ ≤ c_den := by
          rw [← div_eq_mul_inv, div_le_iff₀ ht0]
          have := (div_lt_iff₀ hc_den).mp ht_gt
          linarith
  have hden_abs_ge : c_den * eps ≤
      |higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t| := by
    rw [hden_eq, abs_mul, abs_of_pos heps_pos]
    have hlow : c_den ≤ |-c₀ * (secondGap vr) ^ 2 + (E₁ - 3 * E₂ + 2 * E₃) * del| := by
      have hneg : -c₀ * (secondGap vr) ^ 2 + (E₁ - 3 * E₂ + 2 * E₃) * del ≤ -c_den := by
        have hrem_upper : (E₁ - 3 * E₂ + 2 * E₃) * del ≤ c_den := (abs_le.mp hrem_le).2
        dsimp [c_den] at hrem_upper ⊢
        linarith
      calc c_den ≤ -(-c₀ * (secondGap vr) ^ 2 + (E₁ - 3 * E₂ + 2 * E₃) * del) := by linarith
        _ ≤ |-c₀ * (secondGap vr) ^ 2 + (E₁ - 3 * E₂ + 2 * E₃) * del| := neg_le_abs _
    rw [mul_comm c_den eps]
    exact mul_le_mul_of_nonneg_left hlow heps_pos.le
  have hden_ne : higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hden_abs_ge
    linarith [mul_pos hc_den heps_pos]
  have hnum_id :
      (2 * higherRatio vr 1 t * higherRatio vr 3 t -
        higherRatio vr 2 t * (higherRatio vr 1 t + higherRatio vr 2 t)) -
      vecMax vr * (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) =
      2 * S₁ * S₃ - S₂ * (S₁ + S₂) := by
    rw [hR1_eq, hR2_eq, hR3_eq]
    ring
  have hnum_poly : 2 * S₁ * S₃ - S₂ * (S₁ + S₂) =
      (eps ^ 2 * del) *
        (-2 * c₀ * E₃ - 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁ +
          2 * E₁ * E₃ * del + (c₀ * (secondGap vr + 1)) * (E₁ + E₂) +
          E₂ * (c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del)) := by
    dsimp [S₁, S₂, S₃]
    ring
  have hnum_abs_le :
      |(2 * higherRatio vr 1 t * higherRatio vr 3 t -
        higherRatio vr 2 t * (higherRatio vr 1 t + higherRatio vr 2 t)) -
        vecMax vr * (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t)| ≤
      C_num * (eps ^ 2 * del) := by
    rw [hnum_id, hnum_poly, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos heps_pos) hdel_pos),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos (sq_pos_of_pos heps_pos) hdel_pos).le
    have hc1 : 0 ≤ c₀ * (secondGap vr + 1) := by positivity
    have hc2 : 0 ≤ c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2) := by positivity
    have hb1 : |E₁| ≤ B₁ := hE₁
    have hb2 : |E₂| ≤ B₂ := hE₂
    have hb3 : |E₃| ≤ B₃ := hE₃
    have hdel_le1 : |del| ≤ 1 := by rw [abs_of_pos hdel_pos]; exact hdel_lt1.le
    calc |-2 * c₀ * E₃ - 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁ +
            2 * E₁ * E₃ * del + (c₀ * (secondGap vr + 1)) * (E₁ + E₂) +
            E₂ * (c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del)|
        ≤ |-2 * c₀ * E₃ - 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁ +
            2 * E₁ * E₃ * del + (c₀ * (secondGap vr + 1)) * (E₁ + E₂)| +
          |E₂ * (c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del)| := abs_add_le _ _
      _ ≤ |-2 * c₀ * E₃ - 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁ +
            2 * E₁ * E₃ * del| + |(c₀ * (secondGap vr + 1)) * (E₁ + E₂)| +
          |E₂| * |c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del| := by
            rw [abs_mul]
            linarith [abs_add_le
              (-2 * c₀ * E₃ - 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁ +
                2 * E₁ * E₃ * del)
              ((c₀ * (secondGap vr + 1)) * (E₁ + E₂))]
      _ ≤ |-2 * c₀ * E₃ - 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁| +
            |2 * E₁ * E₃ * del| + (c₀ * (secondGap vr + 1)) * (|E₁| + |E₂|) +
            |E₂| * (c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del|) := by
            have ha1 : |-2 * c₀ * E₃ -
                2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁ +
                2 * E₁ * E₃ * del| ≤
                |-2 * c₀ * E₃ -
                  2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁| +
                  |2 * E₁ * E₃ * del| := abs_add_le _ _
            have ha2 : |(c₀ * (secondGap vr + 1)) * (E₁ + E₂)| ≤
                (c₀ * (secondGap vr + 1)) * (|E₁| + |E₂|) := by
              rw [abs_mul, abs_of_nonneg hc1]
              exact mul_le_mul_of_nonneg_left (abs_add_le E₁ E₂) hc1
            have ha3 : |c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del| ≤
                c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del| := by
              calc |c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del|
                  ≤ |c₀ + c₀ * (secondGap vr + 1)| + |(E₁ + E₂) * del| := abs_sub _ _
                _ = c₀ + c₀ * (secondGap vr + 1) + |E₁ + E₂| * |del| := by
                    rw [abs_of_nonneg (by linarith), abs_mul]
                _ ≤ c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del| := by
                    gcongr
                    exact abs_add_le E₁ E₂
            have hm3 : |E₂| * |c₀ + c₀ * (secondGap vr + 1) - (E₁ + E₂) * del| ≤
                |E₂| * (c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del|) :=
              mul_le_mul_of_nonneg_left ha3 (abs_nonneg _)
            linarith
      _ ≤ (2 * c₀ * |E₃| + 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * |E₁|) +
            (2 * |E₁| * |E₃| * |del|) + (c₀ * (secondGap vr + 1)) * (|E₁| + |E₂|) +
            |E₂| * (c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del|) := by
            have hc₀_abs : |c₀| = c₀ := abs_of_pos hc₀_pos
            have hc2_abs : |2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2))| =
                2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) :=
              abs_of_nonneg (mul_nonneg (by norm_num) hc2)
            have hb_sub : |-2 * c₀ * E₃ -
                2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁| ≤
                2 * c₀ * |E₃| +
                  2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * |E₁| := by
              calc |-2 * c₀ * E₃ -
                    2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁|
                  ≤ |-2 * c₀ * E₃| +
                      |2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * E₁| :=
                    abs_sub _ _
                _ = 2 * c₀ * |E₃| +
                      2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * |E₁| := by
                    rw [abs_mul, abs_mul, abs_neg,
                      abs_of_pos (by norm_num : (0 : ℝ) < 2),
                      hc₀_abs, abs_mul, hc2_abs]
            have hb_prod : |2 * E₁ * E₃ * del| = 2 * |E₁| * |E₃| * |del| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
      _ ≤ C_num := by
            have h0' : 2 * c₀ * |E₃| +
                2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * |E₁| ≤
                2 * c₀ * B₃ + 2 * (c₀ * ((secondGap vr + 1) * (secondGap vr + 2) / 2)) * B₁ := by
              gcongr
            have h1' : 2 * |E₁| * |E₃| * |del| ≤ 2 * B₁ * B₃ := by
              calc 2 * |E₁| * |E₃| * |del| ≤ 2 * B₁ * B₃ * 1 := by gcongr
                _ = 2 * B₁ * B₃ := mul_one _
            have h1b : (c₀ * (secondGap vr + 1)) * (|E₁| + |E₂|) ≤
                (c₀ * (secondGap vr + 1)) * (B₁ + B₂) := by
              gcongr
            have h2'' : (|E₁| + |E₂|) * |del| ≤ B₁ + B₂ := by
              calc (|E₁| + |E₂|) * |del| ≤ (B₁ + B₂) * 1 := by gcongr
                _ = B₁ + B₂ := mul_one _
            have h3' : |E₂| * (c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del|) ≤
                B₂ * (c₀ + c₀ * (secondGap vr + 1) + B₁ + B₂) := by
              calc |E₂| * (c₀ + c₀ * (secondGap vr + 1) + (|E₁| + |E₂|) * |del|)
                  ≤ B₂ * (c₀ + c₀ * (secondGap vr + 1) + (B₁ + B₂)) := by gcongr
                _ = B₂ * (c₀ + c₀ * (secondGap vr + 1) + B₁ + B₂) := by ring
            dsimp [C_num]
            linarith [h0', h1', h1b, h3']
  have hquot :
      ‖(2 * higherRatio vr 1 t * higherRatio vr 3 t -
          higherRatio vr 2 t * (higherRatio vr 1 t + higherRatio vr 2 t)) /
        (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) -
        vecMax vr‖ ≤ (C_num / c_den) * ‖eps * del‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos heps_pos hdel_pos),
      div_sub' hden_ne, abs_div,
      mul_comm (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) (vecMax vr)]
    calc |(2 * higherRatio vr 1 t * higherRatio vr 3 t -
            higherRatio vr 2 t * (higherRatio vr 1 t + higherRatio vr 2 t)) -
            vecMax vr * (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t)| /
          |higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t|
        ≤ (C_num * (eps ^ 2 * del)) / (c_den * eps) :=
          div_le_div₀ (by positivity) hnum_abs_le (mul_pos hc_den heps_pos) hden_abs_ge
      _ = (C_num / c_den) * (eps * del) := by
          have heps_ne : eps ≠ 0 := heps_pos.ne'
          field_simp [hc_den.ne', heps_ne]
  simpa [heps_del] using hquot

/-- Higher-order combination of $R_v^{(1)}, R_v^{(2)}, R_v^{(3)}$ recovering the second gap
$g_2$ with error $O(t^{-1})$ (Theorem 3.11, eq. (16)). -/
theorem isBigO_higherRatio_combined_secondGap (v : Fin n → ℤ)
    (h2 : 2 ≤ numDistinct (fun i ↦ (v i : ℝ))) :
    let vr : Fin n → ℝ := fun i ↦ (v i : ℝ)
    (fun t : ℝ ↦
      (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) /
      (higherRatio vr 2 t - higherRatio vr 1 t) -
      secondGap vr) =O[atTop] (fun t : ℝ ↦ t ^ (-1 : ℝ)) := by
  intro vr
  obtain ⟨g₀, hg₀_pos, hg₀_eq⟩ := secondGap_intCast v h2
  set G : ℕ := ⌊secondGap vr⌋₊
  have hG_eq : G = g₀ := by
    dsimp [G]
    rw [hg₀_eq, Nat.floor_natCast]
  have hgap_cast : secondGap vr = (G : ℝ) := by rw [hg₀_eq, hG_eq]
  have hgap_pos : 0 < secondGap vr := secondGap_pos vr h2
  set c₀ : ℝ := (G : ℝ) * seriesCoeff v G
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    rw [seriesCoeff_secondGap v h2]
    have hG_r : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (hG_eq ▸ hg₀_pos)
    have hm1 : (0 : ℝ) < (mult vr (secondMax vr) : ℝ) :=
      Nat.cast_pos.mpr (mult_secondMax_pos vr h2)
    have hm2 : (0 : ℝ) < (maxMult vr : ℝ) := Nat.cast_pos.mpr (maxMult_pos vr)
    positivity
  obtain ⟨R₁, hR₁, B₁, hB₁, h1⟩ := higherRatio_three_term_asymptotic v h2 (k := 1) le_rfl
  obtain ⟨R₂, hR₂, B₂, hB₂, h2'⟩ := higherRatio_three_term_asymptotic v h2 (k := 2) (by omega)
  obtain ⟨R₃, hR₃, B₃, hB₃, h3⟩ := higherRatio_three_term_asymptotic v h2 (k := 3) (by omega)
  have hch1 : ((G + 1 - 1).choose (1 - 1) : ℝ) = 1 := by simp
  have hch2 : ((G + 2 - 1).choose (2 - 1) : ℝ) = secondGap vr + 1 := by
    have h21 : G + 2 - 1 = G + 1 := by omega
    have h11 : 2 - 1 = 1 := rfl
    rw [h21, h11, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, hgap_cast]
  have hch3 : ((G + 3 - 1).choose (3 - 1) : ℝ) =
      (secondGap vr + 1) * (secondGap vr + 2) / 2 := by
    have h31 : G + 3 - 1 = G + 2 := by omega
    have h32 : 3 - 1 = 2 := rfl
    rw [h31, h32]
    have hnat : 2 * (G + 2).choose 2 = (G + 1) * (G + 2) := by
      have hsub : G + 2 - 1 = G + 1 := by omega
      rw [Nat.choose_two_right, hsub, mul_comm (G + 2) (G + 1)]
      set P := (G + 1) * (G + 2)
      have heven : Even P := Nat.even_mul_succ_self (G + 1)
      obtain ⟨q, hq⟩ := heven
      omega
    have hcast : 2 * ((G + 2).choose 2 : ℝ) = (secondGap vr + 1) * (secondGap vr + 2) := by
      rw [hgap_cast]
      exact_mod_cast hnat
    linarith
  set B_den : ℝ := B₁ + B₂
  set c_den : ℝ := c₀ * secondGap vr / 2
  have hc_den : 0 < c_den := by positivity
  set C_num : ℝ := (B₁ + 3 * B₂ + 2 * B₃) + secondGap vr * (B₁ + B₂)
  have hC_num : 0 ≤ C_num := by positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_num / c_den, ?_⟩
  set T₀ : ℝ := max (max (max R₁ R₂) R₃) ((B_den + 1) / c_den + 1)
  filter_upwards [eventually_gt_atTop T₀] with t ht
  have htR₁ : R₁ < t := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))) ht
  have htR₂ : R₂ < t := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans
    (le_max_left _ _))) ht
  have htR₃ : R₃ < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) ht
  have htT : (B_den + 1) / c_den + 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
  have ht1 : 1 < t := hR₁.trans htR₁
  have ht0 : 0 < t := zero_lt_one.trans ht1
  obtain ⟨E₁, hE₁, hHR₁⟩ := h1 t htR₁
  obtain ⟨E₂, hE₂, hHR₂⟩ := h2' t htR₂
  obtain ⟨E₃, hE₃, hHR₃⟩ := h3 t htR₃
  rw [hch1] at hHR₁
  rw [hch2] at hHR₂
  rw [hch3] at hHR₃
  set eps : ℝ := t ^ (-secondGap vr)
  set del : ℝ := t ^ (-1 : ℝ)
  have heps_pos : 0 < eps := Real.rpow_pos_of_pos ht0 _
  have hdel_pos : 0 < del := Real.rpow_pos_of_pos ht0 _
  have heps_del : t ^ (-secondGap vr - 1) = eps * del := by
    dsimp [eps, del]
    rw [← Real.rpow_add ht0]
    congr 1
  rw [heps_del] at hHR₁ hHR₂ hHR₃
  have hden_eq : higherRatio vr 2 t - higherRatio vr 1 t =
      eps * (-c₀ * secondGap vr + (E₂ - E₁) * del) := by
    rw [hHR₁, hHR₂]
    ring
  have hrem_le : |(E₂ - E₁) * del| ≤ c_den := by
    have hdel_inv : del = t⁻¹ := Real.rpow_neg_one t
    have h1 : |E₂ - E₁| ≤ B_den := by
      calc |E₂ - E₁| ≤ |E₂| + |E₁| := abs_sub E₂ E₁
        _ ≤ B₁ + B₂ := by linarith
    have ht_gt : (B_den + 1) / c_den < t := by linarith
    calc |(E₂ - E₁) * del|
        = |E₂ - E₁| * t⁻¹ := by rw [abs_mul, hdel_inv, abs_of_pos (inv_pos.mpr ht0)]
      _ ≤ (B_den + 1) * t⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr ht0.le)
      _ ≤ c_den := by
          rw [← div_eq_mul_inv, div_le_iff₀ ht0]
          have := (div_lt_iff₀ hc_den).mp ht_gt
          linarith
  have hden_abs_ge : c_den * eps ≤ |higherRatio vr 2 t - higherRatio vr 1 t| := by
    rw [hden_eq, abs_mul, abs_of_pos heps_pos]
    have hlow : c_den ≤ |-c₀ * secondGap vr + (E₂ - E₁) * del| := by
      have hneg : -c₀ * secondGap vr + (E₂ - E₁) * del ≤ -c_den := by
        have hrem_upper : (E₂ - E₁) * del ≤ c_den := (abs_le.mp hrem_le).2
        dsimp [c_den] at hrem_upper ⊢
        linarith
      calc c_den ≤ -(-c₀ * secondGap vr + (E₂ - E₁) * del) := by linarith
        _ ≤ |-c₀ * secondGap vr + (E₂ - E₁) * del| := neg_le_abs _
    rw [mul_comm c_den eps]
    exact mul_le_mul_of_nonneg_left hlow heps_pos.le
  have hden_ne : higherRatio vr 2 t - higherRatio vr 1 t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hden_abs_ge
    linarith [mul_pos hc_den heps_pos]
  have hnum_id :
      (higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) -
        secondGap vr * (higherRatio vr 2 t - higherRatio vr 1 t) =
      (eps * del) * ((E₁ - 3 * E₂ + 2 * E₃) - secondGap vr * (E₂ - E₁)) := by
    rw [hHR₁, hHR₂, hHR₃]
    ring
  have hnum_abs_le :
      |(higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) -
        secondGap vr * (higherRatio vr 2 t - higherRatio vr 1 t)| ≤
      C_num * (eps * del) := by
    rw [hnum_id, abs_mul, abs_of_pos (mul_pos heps_pos hdel_pos), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos heps_pos hdel_pos).le
    have ha1 : |E₁ - 3 * E₂| ≤ |E₁| + 3 * |E₂| := by
      calc |E₁ - 3 * E₂| ≤ |E₁| + |3 * E₂| := abs_sub _ _
        _ = |E₁| + 3 * |E₂| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have ha2 : |2 * E₃| = 2 * |E₃| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha3 : |E₂ - E₁| ≤ |E₂| + |E₁| := abs_sub _ _
    have h4' : secondGap vr * (|E₂| + |E₁|) ≤ secondGap vr * (B₁ + B₂) := by
      nlinarith
    calc |(E₁ - 3 * E₂ + 2 * E₃) - secondGap vr * (E₂ - E₁)|
        ≤ |E₁ - 3 * E₂ + 2 * E₃| + |secondGap vr * (E₂ - E₁)| := abs_sub _ _
      _ ≤ |E₁ - 3 * E₂| + |2 * E₃| + secondGap vr * |E₂ - E₁| := by
          rw [abs_mul, abs_of_pos hgap_pos]
          linarith [abs_add_le (E₁ - 3 * E₂) (2 * E₃)]
      _ ≤ |E₁| + 3 * |E₂| + 2 * |E₃| + secondGap vr * (|E₂| + |E₁|) := by
          linarith [mul_le_mul_of_nonneg_left ha3 hgap_pos.le]
      _ ≤ C_num := by
          dsimp [C_num]
          linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdel_pos, div_sub' hden_ne, abs_div,
    mul_comm (higherRatio vr 2 t - higherRatio vr 1 t) (secondGap vr)]
  calc |(higherRatio vr 1 t - 3 * higherRatio vr 2 t + 2 * higherRatio vr 3 t) -
          secondGap vr * (higherRatio vr 2 t - higherRatio vr 1 t)| /
        |higherRatio vr 2 t - higherRatio vr 1 t|
      ≤ (C_num * (eps * del)) / (c_den * eps) :=
        div_le_div₀ (by positivity) hnum_abs_le (mul_pos hc_den heps_pos) hden_abs_ge
    _ = (C_num / c_den) * del := by
        have heps_ne : eps ≠ 0 := heps_pos.ne'
        field_simp [hc_den.ne', heps_ne]

end ThmHigherRatioOtherInformation

/-! ### Remark 3.12: Signed Stirling matrix representation in terms of $u$-derivatives -/

section RemarkStirling

variable {n : ℕ}

/-- The $r \times r$ lower-triangular transformation matrix $A^{(r)}$ expressing the higher-order
ratio approximations $R_v^{(1)}, \dots, R_v^{(r)}$ as linear combinations of the $u$-derivatives
$\mathcal{D}_v^{(1)}, \dots, \mathcal{D}_v^{(r)}$ (Remark 3.12). -/
@[expose] noncomputable def stirlingRatioMatrix (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if j ≤ i then
      ((-1 : ℝ) ^ (i.1 + 2) / (i.1.factorial : ℝ)) *
        (Nat.signedStirlingFirst (i.1 + 1) (j.1 + 1) : ℝ)
    else 0

/-- Definitional expansion of `stirlingRatioMatrix`. -/
lemma stirlingRatioMatrix_def (r : ℕ) (i j : Fin r) :
    stirlingRatioMatrix r i j =
      if j ≤ i then
        ((-1 : ℝ) ^ (i.1 + 2) / (i.1.factorial : ℝ)) *
          (Nat.signedStirlingFirst (i.1 + 1) (j.1 + 1) : ℝ)
      else 0 := rfl

/-- Explicit $4 \times 4$ matrix $A^{(4)}$ in Remark 3.12. -/
theorem stirlingRatioMatrix_four_eq :
    stirlingRatioMatrix 4 =
      !![1, 0, 0, 0;
         1, -1, 0, 0;
         1, -(3 / 2 : ℝ), 1 / 2, 0;
         1, -(11 / 6 : ℝ), 1, -(1 / 6 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stirlingRatioMatrix_def, Nat.signedStirlingFirst_def,
      Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero, Nat.stirlingFirst_zero_succ] <;>
    norm_num

private lemma t_pow_iteratedDeriv_eq_sum_signedStirlingFirst [NeZero n] (v : Fin n → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ (m + 1) * iteratedDeriv (m + 1) (logExpSum v) t =
      ∑ j : Fin (m + 1),
        (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) * uDeriv v (j.1 + 1) t := by
  induction m generalizing t with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Nat.zero_add, pow_one, Fin.val_zero, Nat.signedStirlingFirst_self, Int.cast_one,
      one_mul, uDeriv_one v ht, iteratedDeriv_one, deriv_logExpSum v ht, ratioApprox_def]
    field_simp [ht.ne', (expSum_pos v ht).ne']
  | succ m ih =>
    have hev : (fun x : ℝ ↦ x ^ (m + 1) * iteratedDeriv (m + 1) (logExpSum v) x) =ᶠ[𝓝 t]
        fun x : ℝ ↦ ∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
            iteratedDeriv (j.1 + 1) (fun u ↦ logExpSum v (Real.exp u)) (Real.log x) := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      rw [ih hx]
      simp only [uDeriv_def]
    have hdiff_lhs : HasDerivAt
        (fun x : ℝ ↦ x ^ (m + 1) * iteratedDeriv (m + 1) (logExpSum v) x)
        (((m + 1 : ℕ) : ℝ) * t ^ m * iteratedDeriv (m + 1) (logExpSum v) t +
          t ^ (m + 1) * iteratedDeriv (m + 2) (logExpSum v) t) t := by
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have hiter : HasDerivAt (iteratedDeriv (m + 1) (logExpSum v))
          (iteratedDeriv (m + 2) (logExpSum v) t) t := by
        rw [iteratedDeriv_succ (n := m + 1)]
        have hdiff_on :
            DifferentiableOn ℝ (iteratedDerivWithin (m + 1) (logExpSum v) (Set.Ioi 0))
              (Set.Ioi 0) :=
          (contDiffOn_logExpSum_Ioi v).differentiableOn_iteratedDerivWithin
            (WithTop.coe_lt_top _) (uniqueDiffOn_Ioi (0 : ℝ))
        have hev_within : iteratedDerivWithin (m + 1) (logExpSum v) (Set.Ioi 0) =ᶠ[𝓝 t]
            iteratedDeriv (m + 1) (logExpSum v) := by
          filter_upwards [Ioi_mem_nhds ht] with y hy
          exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi (0 : ℝ))
            (((contDiffOn_logExpSum_Ioi v).contDiffAt (Ioi_mem_nhds hy)).of_le le_top) hy
        have hdiff_at : DifferentiableAt ℝ (iteratedDeriv (m + 1) (logExpSum v)) t :=
          hev_within.differentiableAt_iff.mp ((hdiff_on t ht).differentiableAt (Ioi_mem_nhds ht))
        exact hdiff_at.hasDerivAt
      exact hpow.mul hiter
    have hdiff_rhs : HasDerivAt
        (fun x : ℝ ↦ ∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
            iteratedDeriv (j.1 + 1) (fun u ↦ logExpSum v (Real.exp u)) (Real.log x))
        (∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
            (iteratedDeriv (j.1 + 2) (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) * t⁻¹)) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hcomp : HasDerivAt
          (fun x : ℝ ↦ iteratedDeriv (j.1 + 1) (fun u ↦ logExpSum v (Real.exp u)) (Real.log x))
          (iteratedDeriv (j.1 + 2) (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) * t⁻¹) t := by
        rw [iteratedDeriv_succ (n := j.1 + 1)]
        exact (((contDiff_logExpSum_exp v).differentiable_iteratedDeriv
          (j.1 + 1) (WithTop.coe_lt_top _) (Real.log t)).hasDerivAt).comp t
          (Real.hasDerivAt_log ht.ne')
      exact hcomp.const_mul _
    have hderiv_eq :
        ((m + 1 : ℕ) : ℝ) * t ^ m * iteratedDeriv (m + 1) (logExpSum v) t +
          t ^ (m + 1) * iteratedDeriv (m + 2) (logExpSum v) t =
        ∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
            (iteratedDeriv (j.1 + 2) (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) * t⁻¹) := by
      rw [← hdiff_lhs.deriv, ← hdiff_rhs.deriv]
      exact hev.deriv_eq
    have hmul_t :
        ((m + 1 : ℕ) : ℝ) * (t ^ (m + 1) * iteratedDeriv (m + 1) (logExpSum v) t) +
          t ^ (m + 2) * iteratedDeriv (m + 2) (logExpSum v) t =
        ∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) * uDeriv v (j.1 + 2) t := by
      have h1 := congrArg (· * t) hderiv_eq
      rw [Finset.sum_mul] at h1
      have hlhs : (((m + 1 : ℕ) : ℝ) * t ^ m * iteratedDeriv (m + 1) (logExpSum v) t +
            t ^ (m + 1) * iteratedDeriv (m + 2) (logExpSum v) t) * t =
          ((m + 1 : ℕ) : ℝ) * (t ^ (m + 1) * iteratedDeriv (m + 1) (logExpSum v) t) +
            t ^ (m + 2) * iteratedDeriv (m + 2) (logExpSum v) t := by
        rw [pow_succ t m, pow_succ t (m + 1)]
        ring
      rw [hlhs] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [uDeriv_def]
      calc (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
              (iteratedDeriv (j.1 + 2) (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) * t⁻¹) * t
          = (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
              iteratedDeriv (j.1 + 2) (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) *
              (t⁻¹ * t) := by ring
        _ = (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) *
              iteratedDeriv (j.1 + 2) (fun u ↦ logExpSum v (Real.exp u)) (Real.log t) := by
            rw [inv_mul_cancel₀ ht.ne', mul_one]
    rw [ih ht] at hmul_t
    have hsolve : t ^ (m + 2) * iteratedDeriv (m + 2) (logExpSum v) t =
        (∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) * uDeriv v (j.1 + 2) t) -
        ((m + 1 : ℕ) : ℝ) * ∑ j : Fin (m + 1),
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) * uDeriv v (j.1 + 1) t := by
      linarith
    rw [hsolve]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hrec : ∀ j : Fin (m + 1),
        (Nat.signedStirlingFirst (m + 2) (j.1 + 2) : ℝ) =
          (Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) -
            ((m + 1 : ℕ) : ℝ) * (Nat.signedStirlingFirst (m + 1) (j.1 + 2) : ℝ) := by
      intro j
      have h := Nat.signedStirlingFirst_succ_succ (m + 1) (j.1 + 1)
      exact_mod_cast h
    have h0 : (Nat.signedStirlingFirst (m + 2) 1 : ℝ) =
        -((m + 1 : ℕ) : ℝ) * (Nat.signedStirlingFirst (m + 1) 1 : ℝ) := by
      have h := Nat.signedStirlingFirst_succ_succ (m + 1) 0
      rw [Nat.signedStirlingFirst_succ_zero] at h
      have h' : Nat.signedStirlingFirst (m + 2) 1 =
          -((m + 1 : ℕ) : ℤ) * Nat.signedStirlingFirst (m + 1) 1 := by
        linarith
      exact_mod_cast h'
    simp only [Fin.val_zero, Nat.zero_add, h0, Fin.val_succ, hrec, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have hlast : (Nat.signedStirlingFirst (m + 1) (m + 2) : ℝ) = 0 := by
      rw [Nat.signedStirlingFirst_eq_zero_of_lt (by omega)]
      simp
    have hsplit_last :
        (∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ) *
          (Nat.signedStirlingFirst (m + 1) (j.1 + 2) : ℝ) * uDeriv v (j.1 + 2) t) =
        ∑ j : Fin m, ((m + 1 : ℕ) : ℝ) *
          (Nat.signedStirlingFirst (m + 1) (j.1 + 2) : ℝ) * uDeriv v (j.1 + 2) t := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_last, hlast]
    have hsplit_first :
        (∑ j : Fin (m + 1), ((m + 1 : ℕ) : ℝ) *
          ((Nat.signedStirlingFirst (m + 1) (j.1 + 1) : ℝ) * uDeriv v (j.1 + 1) t)) =
        ((m + 1 : ℕ) : ℝ) * (Nat.signedStirlingFirst (m + 1) 1 : ℝ) * uDeriv v 1 t +
          ∑ j : Fin m, ((m + 1 : ℕ) : ℝ) *
            (Nat.signedStirlingFirst (m + 1) (j.1 + 2) : ℝ) * uDeriv v (j.1 + 2) t := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_add, Fin.val_succ, mul_assoc]
    rw [hsplit_last, hsplit_first]
    ring

/-- General matrix formula expressing $R_v^{(k + 1)}(t)$ as the $(k + 1)$-st row of
`stirlingRatioMatrix (k + 1)` times $(\mathcal{D}_v^{(1)}(t), \dots, \mathcal{D}_v^{(k + 1)}(t))$
for any $t > 0$ (Remark 3.12). -/
theorem higherRatio_eq_sum_stirlingRatioMatrix [NeZero n] (v : Fin n → ℝ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    higherRatio v (k + 1) t =
      ∑ j : Fin (k + 1),
        stirlingRatioMatrix (k + 1) ⟨k, Nat.lt_succ_self k⟩ j *
          uDeriv v (j.1 + 1) t := by
  rw [higherRatio_def, Nat.add_sub_cancel]
  have hsign : -((-t) ^ (k + 1) / (k.factorial : ℝ)) * iteratedDeriv (k + 1) (logExpSum v) t =
      ((-1 : ℝ) ^ (k + 2) / (k.factorial : ℝ)) *
        (t ^ (k + 1) * iteratedDeriv (k + 1) (logExpSum v) t) := by
    rw [neg_pow, pow_succ (-1 : ℝ) (k + 1)]
    ring
  rw [hsign, t_pow_iteratedDeriv_eq_sum_signedStirlingFirst v k ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_le : j ≤ ⟨k, Nat.lt_succ_self k⟩ := Nat.le_of_lt_succ j.2
  rw [stirlingRatioMatrix_def, ite_eq_left_iff.mpr (fun hne ↦ absurd hj_le hne)]
  ring

/-- Explicit expression of $R_v^{(1)}(t)$ in terms of $\mathcal{D}_v^{(1)}(t)$ (Remark 3.12). -/
theorem higherRatio_one_eq_uDeriv [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    higherRatio v 1 t = uDeriv v 1 t := by
  have h := higherRatio_eq_sum_stirlingRatioMatrix v 0 ht
  rw [Fin.sum_univ_one] at h
  simpa [stirlingRatioMatrix_def, Nat.signedStirlingFirst_self] using h

/-- Explicit expression of $R_v^{(2)}(t)$ in terms of $\mathcal{D}_v^{(1)}(t),
\mathcal{D}_v^{(2)}(t)$ (Remark 3.12). -/
theorem higherRatio_two_eq_uDeriv [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    higherRatio v 2 t = uDeriv v 1 t - uDeriv v 2 t := by
  have h := higherRatio_eq_sum_stirlingRatioMatrix v 1 ht
  rw [Fin.sum_univ_two] at h
  have hs0 : Nat.signedStirlingFirst 2 1 = -1 := by decide
  have hs1 : Nat.signedStirlingFirst 2 2 = 1 := by decide
  simp only [stirlingRatioMatrix_def, Fin.val_zero, Fin.val_one, Fin.le_iff_val_le_val,
    zero_le, le_refl, ↓reduceIte, hs0, hs1] at h
  norm_num at h
  linarith

/-- Explicit expression of $R_v^{(3)}(t)$ in terms of $\mathcal{D}_v^{(1)}(t),
\mathcal{D}_v^{(2)}(t), \mathcal{D}_v^{(3)}(t)$ (Remark 3.12). -/
theorem higherRatio_three_eq_uDeriv [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    higherRatio v 3 t =
      (2 * uDeriv v 1 t - 3 * uDeriv v 2 t + uDeriv v 3 t) / 2 := by
  have h := higherRatio_eq_sum_stirlingRatioMatrix v 2 ht
  rw [Fin.sum_univ_three] at h
  have hs0 : Nat.signedStirlingFirst 3 1 = 2 := by decide
  have hs1 : Nat.signedStirlingFirst 3 2 = -3 := by decide
  have hs2 : Nat.signedStirlingFirst 3 3 = 1 := by decide
  simp only [stirlingRatioMatrix_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.le_iff_val_le_val, zero_le, Nat.one_le_ofNat, le_refl, ↓reduceIte, hs0, hs1, hs2] at h
  norm_num at h
  linarith

/-- Explicit expression of $R_v^{(4)}(t)$ in terms of $\mathcal{D}_v^{(1)}(t), \dots,
\mathcal{D}_v^{(4)}(t)$ (Remark 3.12). -/
theorem higherRatio_four_eq_uDeriv [NeZero n] (v : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    higherRatio v 4 t =
      (6 * uDeriv v 1 t - 11 * uDeriv v 2 t + 6 * uDeriv v 3 t - uDeriv v 4 t) / 6 := by
  have h := higherRatio_eq_sum_stirlingRatioMatrix v 3 ht
  rw [Fin.sum_univ_four] at h
  have hs0 : Nat.signedStirlingFirst 4 1 = -6 := by decide
  have hs1 : Nat.signedStirlingFirst 4 2 = 11 := by decide
  have hs2 : Nat.signedStirlingFirst 4 3 = -6 := by decide
  have hs3 : Nat.signedStirlingFirst 4 4 = 1 := by decide
  simp only [stirlingRatioMatrix_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.le_iff_val_le_val, zero_le, Nat.one_le_ofNat, Nat.reduceLeDiff, ↓reduceIte,
    hs0, hs1, hs2] at h
  norm_num at h
  linarith

/-- Counterexample to the sign-reversed display formula for $R^{(2)}(t)$ in Remark 3.12: for $v
= (0, 1)$ and $t = 2$, $\mathcal{D}_v^{(1)}(2) = 2/3$ and
$\mathcal{D}_v^{(2)}(2) = 2/9$, so $R_v^{(2)}(2) = 4/9 \ne -4/9 = -\mathcal{D}_v^{(1)}(2) +
\mathcal{D}_v^{(2)}(2)$. -/
theorem higherRatio_two_sign_counterexample :
    let v : Fin 2 → ℝ := ![0, 1]
    higherRatio v 2 2 = 4 / 9 ∧
      -uDeriv v 1 2 + uDeriv v 2 2 = -(4 / 9) ∧
      higherRatio v 2 2 ≠ -uDeriv v 1 2 + uDeriv v 2 2 := by
  intro v
  have ht : (0 : ℝ) < 2 := by norm_num
  have hu1 : uDeriv v 1 2 = 2 / 3 := by
    rw [uDeriv_one v ht, ratioApprox_eq_sum_div v ht, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [v]
    norm_num
  have hu2 : uDeriv v 2 2 = 2 / 9 := by
    rw [uDeriv_def, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    have hderiv1 : deriv (fun u : ℝ ↦ logExpSum v (Real.exp u)) =
        fun u : ℝ ↦ ratioApprox v (Real.exp u) := by
      ext u
      exact (hasDerivAt_logExpSum_exp v u).deriv
    rw [hderiv1]
    have hrat : (fun u : ℝ ↦ ratioApprox v (Real.exp u)) =
        fun u : ℝ ↦ Real.exp u / (1 + Real.exp u) := by
      ext u
      rw [ratioApprox_eq_sum_div v (Real.exp_pos u), Fin.sum_univ_two, Fin.sum_univ_two]
      simp [v]
    rw [hrat]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp u) (Real.exp (Real.log 2)) (Real.log 2) :=
      Real.hasDerivAt_exp (Real.log 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp (Real.log 2)) (Real.log 2) :=
      h1.const_add 1
    have hden : 1 + Real.exp (Real.log 2) ≠ 0 := by
      rw [Real.exp_log ht]
      norm_num
    have hq := h1.fun_div h2 hden
    rw [hq.deriv, Real.exp_log ht]
    norm_num
  have hr2 : higherRatio v 2 2 = 4 / 9 := by
    rw [higherRatio_two_eq_uDeriv v ht, hu1, hu2]
    norm_num
  refine ⟨hr2, ?_, ?_⟩
  · linarith
  · linarith

end RemarkStirling

end Papers.arxiv_2306_11506
