module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.ProbConditions

/-!
# Canonical Process Allocation Vectors and Random Tie-Breaking Averaging

This module defines the rank-indexed probability allocation vectors for $\mathrm{OneChoice}$,
$\mathrm{TwoChoice}$, $d\text{-}\mathrm{Choice}$, the $(1+\beta)$-process, and
$\mathrm{Quantile}(\delta)$, establishes Propositions 2.3, 2.4, and 2.5 verifying Conditions
$\mathcal{C}_1$ and $\mathcal{C}_2$, and formalizes random tie-breaking averaging over equal-load
classes (`\label{eq:averaging_pi}` and `\label{rem:tie_breaking}`).

## Main declarations

* `Papers.arxiv_2308_11083.oneChoiceProbVec`, `Papers.arxiv_2308_11083.twoChoiceProbVec`,
  `Papers.arxiv_2308_11083.dChoiceProbVec`, `Papers.arxiv_2308_11083.onePlusBetaProbVec`,
  `Papers.arxiv_2308_11083.quantileProbVec`
* `Papers.arxiv_2308_11083.isCondC1_onePlusBetaProbVec`,
  `Papers.arxiv_2308_11083.isCondC2_onePlusBetaProbVec`
* `Papers.arxiv_2308_11083.isCondC1_dChoiceProbVec`,
  `Papers.arxiv_2308_11083.isCondC2_dChoiceProbVec`
* `Papers.arxiv_2308_11083.isCondC1_quantileProbVec`,
  `Papers.arxiv_2308_11083.isCondC2_quantileProbVec`,
  `Papers.arxiv_2308_11083.quantileProbVec_eq_gridQuantileOf`
* `Papers.arxiv_2308_11083.tieBreakAvgProbVec`,
  `Papers.arxiv_2308_11083.tieBreakAvgProbVec_binRank`,
  `Papers.arxiv_2308_11083.sum_tieBreakAvgProbVec_mul_comp`,
  `Papers.arxiv_2308_11083.isProbVec_tieBreakAvgProbVec`,
  `Papers.arxiv_2308_11083.isCondC2_tieBreakAvgProbVec`

## Source correspondence

* `arXiv:2308.11083`, `\label{pro:one_plus_beta}`: `isCondC1_onePlusBetaProbVec`,
  `isCondC2_onePlusBetaProbVec`.
* `arXiv:2308.11083`, `\label{pro:d_choice_satisfies_c0_and_c1}`: `isCondC1_dChoiceProbVec`,
  `isCondC2_dChoiceProbVec`.
* `arXiv:2308.11083`, `\label{pro:quantile_satisfies_c1_and_c2}`: `isCondC1_quantileProbVec`,
  `isCondC2_quantileProbVec`, `quantileProbVec_eq_gridQuantileOf`.
* `arXiv:2308.11083`, `\label{eq:averaging_pi}` and `\label{rem:tie_breaking}`:
  `tieBreakAvgProbVec`, `tieBreakAvgProbVec_binRank`, `sum_tieBreakAvgProbVec_mul_comp`,
  `isCondC2_tieBreakAvgProbVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti

/-! ### 1. Canonical Process Probability Vectors and Propositions 2.3–2.5 -/

section CanonicalVectors

/-- Probability allocation vector $p_i = 1 / n$ of $\mathrm{OneChoice}$. -/
noncomputable def oneChoiceProbVec (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / (n : ℝ)

/-- Probability allocation vector $p_i = (2 i + 1) / n^2$ (`0`-based) of $\mathrm{TwoChoice}$. -/
noncomputable def twoChoiceProbVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2)

/-- Probability allocation vector $p_i = ((i + 1)^d - i^d) / n^d$ (`0`-based) of
$d\text{-}\mathrm{Choice}$. -/
noncomputable def dChoiceProbVec (n d : ℕ) : Fin n → ℝ :=
  fun i ↦ (((i.1 + 1 : ℕ) : ℝ) ^ d - (i.1 : ℝ) ^ d) / ((n : ℝ) ^ d)

/-- Probability allocation vector $p_i = (1 - \beta)/n + \beta (2 i + 1) / n^2$ (`0`-based) of the
$(1+\beta)$-process (`arXiv:2308.11083`, Section 2.3). -/
noncomputable def onePlusBetaProbVec (n : ℕ) (β : ℝ) : Fin n → ℝ :=
  fun i ↦ (1 - β) / (n : ℝ) + β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2)

/-- Probability allocation vector of $\mathrm{Quantile}(\delta)$: resampling occurs with probability
$\delta_n = \lfloor n \delta \rfloor / n$, giving $\delta_n / n$ for $1$-based rank $\le n \delta$
and $(1 + \delta_n) / n$ otherwise (`arXiv:2308.11083`). -/
noncomputable def quantileProbVec (n : ℕ) (δ : ℝ) : Fin n → ℝ :=
  fun i ↦
    if (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ then gridQuantileOf n δ / (n : ℝ)
    else (1 + gridQuantileOf n δ) / (n : ℝ)

@[simp, grind =]
lemma oneChoiceProbVec_apply (n : ℕ) (i : Fin n) :
    oneChoiceProbVec n i = 1 / (n : ℝ) := by rfl

@[simp, grind =]
lemma twoChoiceProbVec_apply (n : ℕ) (i : Fin n) :
    twoChoiceProbVec n i = (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2) := by rfl

@[simp, grind =]
lemma dChoiceProbVec_apply (n d : ℕ) (i : Fin n) :
    dChoiceProbVec n d i = (((i.1 + 1 : ℕ) : ℝ) ^ d - (i.1 : ℝ) ^ d) / ((n : ℝ) ^ d) := by rfl

@[simp, grind =]
lemma onePlusBetaProbVec_apply (n : ℕ) (β : ℝ) (i : Fin n) :
    onePlusBetaProbVec n β i =
      (1 - β) / (n : ℝ) + β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2) := by rfl

@[simp, grind =]
lemma quantileProbVec_apply (n : ℕ) (δ : ℝ) (i : Fin n) :
    quantileProbVec n δ i =
      if (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ then gridQuantileOf n δ / (n : ℝ)
      else (1 + gridQuantileOf n δ) / (n : ℝ) := by rfl

theorem quantileProbVec_apply_of_gridQuantile {n : ℕ} {δ : ℝ}
    (hgrid : IsGridQuantile n δ) (i : Fin n) :
    quantileProbVec n δ i =
      if (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ then δ / (n : ℝ) else (1 + δ) / (n : ℝ) := by
  simp [quantileProbVec_apply, gridQuantileOf_eq_self hgrid]

theorem onePlusBetaProbVec_zero (n : ℕ) : onePlusBetaProbVec n 0 = oneChoiceProbVec n := by
  ext i
  simp [onePlusBetaProbVec_apply, oneChoiceProbVec_apply]

theorem onePlusBetaProbVec_one (n : ℕ) : onePlusBetaProbVec n 1 = twoChoiceProbVec n := by
  ext i
  simp [onePlusBetaProbVec_apply, twoChoiceProbVec_apply]

theorem dChoiceProbVec_one (n : ℕ) : dChoiceProbVec n 1 = oneChoiceProbVec n := by
  ext i
  simp [dChoiceProbVec_apply, oneChoiceProbVec_apply]

theorem dChoiceProbVec_two (n : ℕ) : dChoiceProbVec n 2 = twoChoiceProbVec n := by
  ext i
  rw [dChoiceProbVec_apply, twoChoiceProbVec_apply, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

theorem isProbVec_oneChoiceProbVec {n : ℕ} (hn : 0 < n) : IsProbVec (oneChoiceProbVec n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [isProbVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [oneChoiceProbVec_apply]
    exact ⟨div_nonneg zero_le_one hn_pos.le, (div_le_one hn_pos).mpr (Nat.one_le_cast.mpr hn)⟩
  · simp [oneChoiceProbVec_apply, hn_pos.ne']

/-- Telescoping prefix-sum formula $\sum_{i < k} p_i = (k / n)^d$ for $d\text{-}\mathrm{Choice}$
($d \ge 1$, $k \le n$). -/
theorem prefixSum_dChoiceProbVec {n d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ n) :
    prefixSum k (dChoiceProbVec n d) = ((k : ℝ) / (n : ℝ)) ^ d := by
  induction k with
  | zero => simp [prefixSum_zero, zero_pow (by omega : d ≠ 0)]
  | succ m ih =>
    rw [prefixSum_succ hk, ih (Nat.le_of_succ_le hk), dChoiceProbVec_apply, div_pow, div_pow]
    ring

theorem isProbVec_dChoiceProbVec {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) :
    IsProbVec (dChoiceProbVec n d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [isProbVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [dChoiceProbVec_apply, Set.mem_Icc]
    have hpow_le : (i.1 : ℝ) ^ d ≤ ((i.1 + 1 : ℕ) : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ _)) d
    have hpow_top : ((i.1 + 1 : ℕ) : ℝ) ^ d ≤ (n : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr i.2) d
    have hpow_nn : (0 : ℝ) ≤ (i.1 : ℝ) ^ d := pow_nonneg (Nat.cast_nonneg i.1) d
    exact ⟨div_nonneg (sub_nonneg.mpr hpow_le) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  · rw [← prefixSum_of_le (le_rfl : n ≤ n), prefixSum_dChoiceProbVec hd le_rfl,
      div_self hn_pos.ne', one_pow]

theorem prefixMajorizes_dChoiceProbVec {n d₁ d₂ : ℕ} (hn : 0 < n) (hd1 : 1 ≤ d₁)
    (hd12 : d₁ ≤ d₂) :
    PrefixMajorizes (dChoiceProbVec n d₁) (dChoiceProbVec n d₂) := by
  rw [prefixMajorizes_iff]
  intro k
  by_cases hkn : k ≤ n
  · rw [prefixSum_dChoiceProbVec hd1 hkn, prefixSum_dChoiceProbVec (hd1.trans hd12) hkn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact pow_le_pow_of_le_one (by positivity)
      ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)) hd12
  · have hnk : n ≤ k := by omega
    rw [prefixSum_of_le hnk, prefixSum_of_le hnk,
      (isProbVec_dChoiceProbVec hn hd1).sum_eq_one,
      (isProbVec_dChoiceProbVec hn (hd1.trans hd12)).sum_eq_one]

/-- Prefix-sum formula for `onePlusBetaProbVec`: for $k \le n$,
$\sum_{i < k} p_i = (1 - \beta) \frac{k}{n} + \beta \frac{k^2}{n^2}$. -/
theorem prefixSum_onePlusBetaProbVec {n k : ℕ} (β : ℝ) (hk : k ≤ n) :
    prefixSum k (onePlusBetaProbVec n β) =
      (1 - β) * (k : ℝ) / (n : ℝ) + β * ((k : ℝ) / (n : ℝ)) ^ 2 := by
  induction k with
  | zero => simp [prefixSum_zero]
  | succ m ih =>
    rw [prefixSum_succ hk, ih (Nat.le_of_succ_le hk), onePlusBetaProbVec_apply, Nat.cast_add,
      Nat.cast_one, div_pow, div_pow]
    ring

theorem isCondD0_onePlusBetaProbVec {n : ℕ} {β : ℝ} (hn : 0 < n) (hβ : β ∈ Set.Icc 0 1) :
    IsCondD0 (onePlusBetaProbVec n β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmono : Monotone (onePlusBetaProbVec n β) := by
    intro i j hij
    simp only [onePlusBetaProbVec_apply]
    have hij_r : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
    have : β * (2 * (i.1 : ℝ) + 1) ≤ β * (2 * (j.1 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.1
    linarith [div_le_div_of_nonneg_right this (sq_nonneg (n : ℝ))]
  rw [isCondD0_iff, isProbVec_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, hmono⟩
  · simp only [onePlusBetaProbVec_apply, Set.mem_Icc]
    have hnn : 0 ≤ (1 - β) / (n : ℝ) + β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2) :=
      add_nonneg (div_nonneg (sub_nonneg.mpr hβ.2) hn_pos.le)
        (div_nonneg (mul_nonneg hβ.1 (by positivity)) (sq_nonneg _))
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨hnn, ?_⟩
      simp only [Fin.val_eq_zero, Nat.cast_zero, Nat.cast_one]
      linarith
    · have hi_lt : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
      have h2i : β * (2 * (i.1 : ℝ) + 1) ≤ β * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ.1
      have hdiv : β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2) ≤ 2 * β / (n : ℝ) := by
        calc
          β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2)
            ≤ β * (2 * (n : ℝ)) / ((n : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right h2i (sq_nonneg _)
          _ = 2 * β / (n : ℝ) := by field_simp [hn_pos.ne']
      have htop : (1 - β) / (n : ℝ) + β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2) ≤
          (1 + β) / (n : ℝ) := by
        have hcomb : (1 - β) / (n : ℝ) + 2 * β / (n : ℝ) = (1 + β) / (n : ℝ) := by ring
        linarith
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      exact ⟨hnn, htop.trans ((div_le_one hn_pos).mpr (by linarith [hβ.2]))⟩
  · rw [← prefixSum_of_le (le_rfl : n ≤ n), prefixSum_onePlusBetaProbVec β le_rfl,
      div_self hn_pos.ne']
    field_simp [hn_pos.ne']
    ring

/-- Proposition 2.3 (`arXiv:2308.11083`): for any $\beta \in (0, 1]$
and $n \ge 1$, the $(1+\beta)$-process satisfies Condition $\mathcal{C}_1$ with $\delta = 1/4$ and
$\varepsilon = \beta / 2$. -/
theorem isCondC1_onePlusBetaProbVec {n : ℕ} {β : ℝ} (hn : 0 < n) (hβ : β ∈ Set.Ioc 0 1) :
    IsCondC1 (1 / 4) (β / 2) (onePlusBetaProbVec n β) := by
  have hp := (isCondD0_onePlusBetaProbVec hn ⟨hβ.1.le, hβ.2⟩).isProbVec
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [isCondC1_iff]
  refine ⟨by norm_num, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, ?_, ?_⟩
  · intro k hk1 hkle
    have hk_le_n : k ≤ n := by
      have : (k : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    rw [prefixSum_onePlusBetaProbVec β hk_le_n]
    have hkn : (k : ℝ) / (n : ℝ) ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hk_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
    have hfactor : (1 - β) * (k : ℝ) / (n : ℝ) + β * ((k : ℝ) / (n : ℝ)) ^ 2 =
        ((k : ℝ) / (n : ℝ)) * (1 - β + β * ((k : ℝ) / (n : ℝ))) := by ring
    rw [hfactor]
    have hinner : 1 - β + β * ((k : ℝ) / (n : ℝ)) ≤ 1 - β / 2 := by nlinarith [hβ.1]
    have hrhs : (1 - β / 2) * (k : ℝ) / (n : ℝ) = ((k : ℝ) / (n : ℝ)) * (1 - β / 2) := by ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hinner hk_nn
  · intro m hm_ge hm_lt
    rw [suffixSum_eq_one_sub_prefixSum hp, prefixSum_onePlusBetaProbVec β hm_lt.le,
      Nat.cast_sub hm_lt.le]
    have hmn : 1 / 4 ≤ (m : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hnm_nn : 0 ≤ ((n : ℝ) - (m : ℝ)) / (n : ℝ) :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm_lt.le)) hn_pos.le
    have hrhs_eq : 1 - ((1 - β) * (m : ℝ) / (n : ℝ) + β * ((m : ℝ) / (n : ℝ)) ^ 2) =
        (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * (1 + β * ((m : ℝ) / (n : ℝ))) := by
      field_simp [hn_ne]
      ring
    have hlhs_eq : (1 + β / 2 * (1 / 4) / (1 - 1 / 4)) * ((n : ℝ) - (m : ℝ)) / (n : ℝ) =
        (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * (1 + β / 6) := by ring
    rw [hrhs_eq, hlhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ hnm_nn
    nlinarith [hβ.1]

/-- Proposition 2.3 ($\mathcal{C}_2$ part): for any $\beta \in [0, 1]$,
`onePlusBetaProbVec n β` satisfies Condition $\mathcal{C}_2$ with $C = 2$. -/
theorem isCondC2_onePlusBetaProbVec {n : ℕ} {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    IsCondC2 2 (onePlusBetaProbVec n β) := by
  rw [isCondC2_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  have hn : 0 < n := Fin.pos i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [onePlusBetaProbVec_apply]
  have hi_le : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
  have h2i : β * (2 * (i.1 : ℝ) + 1) ≤ β * (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ.1
  have hdiv : β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2) ≤ 2 * β / (n : ℝ) := by
    calc
      β * (2 * (i.1 : ℝ) + 1) / ((n : ℝ) ^ 2)
        ≤ β * (2 * (n : ℝ)) / ((n : ℝ) ^ 2) := div_le_div_of_nonneg_right h2i (sq_nonneg _)
      _ = 2 * β / (n : ℝ) := by field_simp [hn_pos.ne']
  have htop : (1 - β) / (n : ℝ) + 2 * β / (n : ℝ) ≤ 2 / (n : ℝ) := by
    have : 1 + β ≤ 2 := by linarith [hβ.2]
    calc
      (1 - β) / (n : ℝ) + 2 * β / (n : ℝ) = (1 + β) / (n : ℝ) := by ring
      _ ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right this hn_pos.le
  linarith

/-- Proposition 2.4 (`arXiv:2308.11083`): for any
$d \ge 2$ and $n \ge 1$, $d\text{-}\mathrm{Choice}$ satisfies Condition $\mathcal{C}_1$ with
$\delta = 1/4$ and $\varepsilon = 1/2$. -/
theorem isCondC1_dChoiceProbVec {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) :
    IsCondC1 (1 / 4) (1 / 2) (dChoiceProbVec n d) := by
  have hc1_two : IsCondC1 (1 / 4) (1 / 2) (dChoiceProbVec n 2) := by
    rw [dChoiceProbVec_two, ← onePlusBetaProbVec_one]
    simpa using isCondC1_onePlusBetaProbVec hn ⟨zero_lt_one, le_rfl⟩
  exact hc1_two.of_prefixMajorizes (isProbVec_dChoiceProbVec hn (by omega))
    (isProbVec_dChoiceProbVec hn (by omega))
    (prefixMajorizes_dChoiceProbVec hn (by omega) hd)

/-- Proposition 2.4 ($\mathcal{C}_2$ part): for any
$d \ge 1$, $d\text{-}\mathrm{Choice}$ satisfies Condition $\mathcal{C}_2$ with $C = d$. -/
theorem isCondC2_dChoiceProbVec {n d : ℕ} (hd : 1 ≤ d) :
    IsCondC2 (d : ℝ) (dChoiceProbVec n d) := by
  rw [isCondC2_iff]
  refine ⟨Nat.one_le_cast.mpr hd, fun i ↦ ?_⟩
  have hn : 0 < n := Fin.pos i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [dChoiceProbVec_apply]
  have hdiff_le : ∀ (a b M : ℝ), 0 ≤ b → b ≤ a → a ≤ M →
      ∀ m : ℕ, a ^ m - b ^ m ≤ (m : ℝ) * (a - b) * M ^ (m - 1) := by
    intro a b M hb hba haM m
    induction m with
    | zero => simp
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hdecomp : a ^ (r + 1) - b ^ (r + 1) =
            a * (a ^ r - b ^ r) + (a - b) * b ^ r := by ring
        have h1 : a * (a ^ r - b ^ r) ≤ M * ((r : ℝ) * (a - b) * M ^ (r - 1)) := by
          have hsub_nn : 0 ≤ a ^ r - b ^ r := sub_nonneg.mpr (pow_le_pow_left₀ hb hba r)
          exact mul_le_mul haM ih hsub_nn (by linarith)
        have hMr : M * M ^ (r - 1) = M ^ r := by
          conv_rhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hr_pos), pow_succ']
        have h1' : M * ((r : ℝ) * (a - b) * M ^ (r - 1)) = (r : ℝ) * (a - b) * M ^ r := by
          calc
            M * ((r : ℝ) * (a - b) * M ^ (r - 1))
              = (r : ℝ) * (a - b) * (M * M ^ (r - 1)) := by ring
            _ = (r : ℝ) * (a - b) * M ^ r := by rw [hMr]
        have h2 : (a - b) * b ^ r ≤ (a - b) * M ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (hba.trans haM) r) (sub_nonneg.mpr hba)
        rw [hdecomp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        linarith
  have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr i.2
  have hb_le : (i.1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  have hnum := hdiff_le ((i.1 + 1 : ℕ) : ℝ) (i.1 : ℝ) (n : ℝ) (Nat.cast_nonneg _) hb_le hi_le d
  have hsub1 : ((i.1 + 1 : ℕ) : ℝ) - (i.1 : ℝ) = 1 := by push_cast; ring
  rw [hsub1, mul_one] at hnum
  calc
    (((i.1 + 1 : ℕ) : ℝ) ^ d - (i.1 : ℝ) ^ d) / ((n : ℝ) ^ d)
      ≤ ((d : ℝ) * (n : ℝ) ^ (d - 1)) / ((n : ℝ) ^ d) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (d : ℝ) / (n : ℝ) := by
        conv_lhs => rw [show (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * (n : ℝ) by
          rw [← pow_succ, Nat.sub_add_cancel hd]]
        have hp_ne : (n : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
        field_simp [hp_ne, hn_pos.ne']

/-- For any $\delta \in [0, 1]$ and $n \ge 1$, `quantileProbVec n δ` is a non-decreasing
probability vector ($\mathcal{D}_0$). -/
theorem isCondD0_quantileProbVec {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : δ ∈ Set.Icc 0 1) :
    IsCondD0 (quantileProbVec n δ) := by
  let k₀ := Nat.floor ((n : ℝ) * δ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hk_le_n : k₀ ≤ n := by
    have : (k₀ : ℝ) ≤ (n : ℝ) * δ := Nat.floor_le (mul_nonneg hn_pos.le hδ.1)
    have : (k₀ : ℝ) ≤ (n : ℝ) := this.trans (mul_le_of_le_one_right hn_pos.le hδ.2)
    exact_mod_cast this
  have hδn_nn : 0 ≤ gridQuantileOf n δ := by
    rw [gridQuantileOf_def]
    positivity
  have hδn_le1 : gridQuantileOf n δ ≤ 1 := by
    rw [gridQuantileOf_def, div_le_one hn_pos]
    exact Nat.cast_le.mpr hk_le_n
  have hcond_iff : ∀ i : Fin n, ((i.1 + 1 : ℝ) ≤ (n : ℝ) * δ ↔ i.1 < k₀) := by
    intro i
    constructor
    · intro hle
      have : i.1 + 1 ≤ k₀ := Nat.le_floor (by exact_mod_cast hle)
      omega
    · intro hlt
      have hk_le : (k₀ : ℝ) ≤ (n : ℝ) * δ := Nat.floor_le (mul_nonneg hn_pos.le hδ.1)
      have : (i.1 + 1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      linarith
  have hmono : Monotone (quantileProbVec n δ) := by
    intro i j hij
    simp only [quantileProbVec_apply]
    have hij_r : (i.1 + 1 : ℝ) ≤ (j.1 + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
    split_ifs with hi hj hj
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    · linarith
    · exact le_rfl
  rw [isCondD0_iff, isProbVec_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, hmono⟩
  · simp only [quantileProbVec_apply, Set.mem_Icc]
    split_ifs with hi
    · exact ⟨by positivity, (div_le_one hn_pos).mpr (hδn_le1.trans (Nat.one_le_cast.mpr hn))⟩
    · have hk_lt_n : k₀ < n := lt_of_le_of_lt (not_lt.mp (mt (hcond_iff i).mpr hi)) i.2
      have h1_add : 1 + gridQuantileOf n δ ≤ (n : ℝ) := by
        by_cases hn1 : n = 1
        · have hk0_zero : k₀ = 0 := by omega
          have h0 : gridQuantileOf n δ = 0 := by
            rw [show gridQuantileOf n δ = (k₀ : ℝ) / (n : ℝ) from gridQuantileOf_def n δ, hk0_zero]
            simp
          subst hn1
          simp [h0]
        · have hn2r : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
          linarith
      exact ⟨by positivity, (div_le_one hn_pos).mpr h1_add⟩
  · rw [← prefixSum_add_suffixSum k₀, prefixSum_def, suffixSum_def]
    have hsumA : ∑ i : Fin n with i.1 < k₀, quantileProbVec n δ i =
        (k₀ : ℝ) * (gridQuantileOf n δ / (n : ℝ)) := by
      calc
        ∑ i : Fin n with i.1 < k₀, quantileProbVec n δ i
          = ∑ _i : Fin n with _i.1 < k₀, gridQuantileOf n δ / (n : ℝ) := by
            refine sum_congr rfl fun i hi ↦ ?_
            rw [quantileProbVec_apply, ite_eq_left ((hcond_iff i).mpr (mem_filter.mp hi).2)]
        _ = (k₀ : ℝ) * (gridQuantileOf n δ / (n : ℝ)) := by simp [card_filter_val_lt hk_le_n]
    have hsumB : ∑ i : Fin n with k₀ ≤ i.1, quantileProbVec n δ i =
        ((n - k₀ : ℕ) : ℝ) * ((1 + gridQuantileOf n δ) / (n : ℝ)) := by
      calc
        ∑ i : Fin n with k₀ ≤ i.1, quantileProbVec n δ i
          = ∑ _i : Fin n with k₀ ≤ _i.1, (1 + gridQuantileOf n δ) / (n : ℝ) := by
            refine sum_congr rfl fun i hi ↦ ?_
            have hnot : ¬ (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ := by
              rw [hcond_iff]
              have := (mem_filter.mp hi).2
              omega
            rw [quantileProbVec_apply, ite_eq_right hnot]
        _ = ((n - k₀ : ℕ) : ℝ) * ((1 + gridQuantileOf n δ) / (n : ℝ)) := by
            simp [card_filter_val_ge n k₀]
    rw [hsumA, hsumB, gridQuantileOf_def, Nat.cast_sub hk_le_n]
    field_simp [hn_ne]
    ring

theorem isCondC2_quantileProbVec {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Icc 0 1) :
    IsCondC2 2 (quantileProbVec n δ) := by
  rw [isCondC2_iff]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  have hn : 0 < n := Fin.pos i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle1 : gridQuantileOf n δ ≤ 1 := by
    rw [gridQuantileOf_def, div_le_one hn_pos]
    have h1 : (Nat.floor ((n : ℝ) * δ) : ℝ) ≤ (n : ℝ) * δ :=
      Nat.floor_le (mul_nonneg hn_pos.le hδ.1)
    exact h1.trans (mul_le_of_le_one_right hn_pos.le hδ.2)
  rw [quantileProbVec_apply]
  split_ifs
  · exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  · exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- Proposition 2.5 (`arXiv:2308.11083`): on any grid
quantile $\delta \in \{1/n, \dots, (n-1)/n\}$, `quantileProbVec n δ` satisfies Condition
$\mathcal{C}_1$ with $\delta$ and $\varepsilon = 1 - \delta$ and Condition $\mathcal{C}_2$ with
$C = 2$. -/
theorem isCondC1_quantileProbVec {n : ℕ} {δ : ℝ} (hgrid : IsGridQuantile n δ) :
    IsCondC1 δ (1 - δ) (quantileProbVec n δ) := by
  have hd0 := isCondD0_quantileProbVec (by linarith [hgrid.two_le_n])
    ⟨hgrid.pos.le, hgrid.lt_one.le⟩
  refine isCondC1_of_isCondD0_of_isCondD1 hgrid hd0 (isCondD1_iff.mpr
    ⟨hgrid.mem_Ioo, hgrid.one_sub.mem_Ioo, ?_⟩)
  intro i hi
  rw [quantileProbVec_apply_of_gridQuantile hgrid, ite_eq_left hi]
  ring_nf
  exact le_rfl

/-- General real-quantile identity for `quantileProbVec`: for any $\delta \ge 0$ and $n \ge 1$,
`quantileProbVec n δ` coincides with `quantileProbVec n (gridQuantileOf n δ)`. -/
theorem quantileProbVec_eq_gridQuantileOf {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 ≤ δ) :
    quantileProbVec n δ = quantileProbVec n (gridQuantileOf n δ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let k₀ := Nat.floor ((n : ℝ) * δ)
  have hmul : (n : ℝ) * gridQuantileOf n δ = (k₀ : ℝ) := by
    rw [gridQuantileOf_def]
    exact mul_div_cancel₀ _ hn_ne
  have hgrid2 : gridQuantileOf n (gridQuantileOf n δ) = gridQuantileOf n δ := by
    rw [gridQuantileOf_def, hmul, Nat.floor_natCast, ← gridQuantileOf_def]
  ext i
  simp only [quantileProbVec_apply, hgrid2, hmul]
  have hiff : (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ ↔ (i.1 + 1 : ℝ) ≤ (k₀ : ℝ) := by
    constructor
    · intro hle
      have : i.1 + 1 ≤ k₀ := Nat.le_floor (by exact_mod_cast hle)
      exact_mod_cast this
    · intro hle
      have hk_le : (k₀ : ℝ) ≤ (n : ℝ) * δ := Nat.floor_le (mul_nonneg hn_pos.le hδ0)
      linarith
  by_cases h : (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

end CanonicalVectors

/-! ### 2. Random Tie-Breaking Averaging (`\label{eq:averaging_pi}` & `\label{rem:tie_breaking}`) -/

section TieBreaking

/-- Rank-indexed allocation vector obtained by averaging $p$ over equal-load classes of $x$
(`arXiv:2308.11083`, `\label{eq:averaging_pi}` and `\label{rem:tie_breaking}`). -/
noncomputable def tieBreakAvgProbVec {n : ℕ} (x p : Fin n → ℝ) (r : Fin n) : ℝ :=
  let S := univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r
  (∑ s ∈ S, p s) / (S.card : ℝ)

lemma tieBreakAvgProbVec_apply {n : ℕ} (x p : Fin n → ℝ) (r : Fin n) :
    tieBreakAvgProbVec x p r =
      (∑ s ∈ univ.filter (fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r), p s) /
        ((univ.filter (fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r)).card : ℝ) := by
  rfl

/-- Correspondence with unsorted tie-breaking: at bin `i`,
`tieBreakAvgProbVec x p (binRank x i)` averages `p (binRank x j)` over `{j : x j = x i}`. -/
theorem tieBreakAvgProbVec_binRank {n : ℕ} (x p : Fin n → ℝ) (i : Fin n) :
    tieBreakAvgProbVec x p (binRank x i) =
      (∑ j ∈ univ.filter (fun j : Fin n ↦ x j = x i), p (binRank x j)) /
        ((univ.filter (fun j : Fin n ↦ x j = x i)).card : ℝ) := by
  rw [tieBreakAvgProbVec_apply]
  let E : Fin n ≃ Fin n := binRank x
  have hmap : (univ.filter fun j : Fin n ↦ x j = x i).map E.toEmbedding =
      univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x (binRank x i) := by
    ext s
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, E]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [sortedNormLoad_binRank, sortedNormLoad_binRank, normLoad_apply, normLoad_apply, hj]
    · intro hs
      refine ⟨(binRank x).symm s, ?_, Equiv.apply_symm_apply _ _⟩
      have h1 : normLoad x ((binRank x).symm s) = normLoad x i := by
        rw [normLoad_binRank_symm, hs, sortedNormLoad_binRank]
      rw [normLoad_apply, normLoad_apply] at h1
      linarith
  rw [← hmap, card_map, sum_map]
  rfl

/-- Averaging over equal-load level sets preserves any inner product with a function of
`sortedNormLoad x` (`arXiv:2308.11083`, Remark 4.2(ii)). -/
theorem sum_tieBreakAvgProbVec_mul_comp {n : ℕ} (x p : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ r, tieBreakAvgProbVec x p r * g (sortedNormLoad x r) =
      ∑ r, p r * g (sortedNormLoad x r) := by
  classical
  let V := univ.image (sortedNormLoad x)
  have hmaps : ∀ r ∈ (univ : Finset (Fin n)), sortedNormLoad x r ∈ V :=
    fun r _ ↦ mem_image_of_mem _ (mem_univ r)
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun v _ ↦ ?_
  let S := univ.filter fun r : Fin n ↦ sortedNormLoad x r = v
  change ∑ r ∈ S, tieBreakAvgProbVec x p r * g (sortedNormLoad x r) =
    ∑ r ∈ S, p r * g (sortedNormLoad x r)
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    have hlhs : ∑ r ∈ S, tieBreakAvgProbVec x p r * g (sortedNormLoad x r) =
        ∑ _r ∈ S, ((∑ s ∈ S, p s) / (S.card : ℝ)) * g v := by
      refine sum_congr rfl fun r hr ↦ ?_
      have hrv : sortedNormLoad x r = v := (mem_filter.mp hr).2
      have hS_eq : (univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r) = S := by
        ext s
        simp [S, hrv]
      rw [tieBreakAvgProbVec_apply, hS_eq, hrv]
    have hrhs : ∑ r ∈ S, p r * g (sortedNormLoad x r) = (∑ r ∈ S, p r) * g v := by
      rw [sum_mul]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [(mem_filter.mp hr).2]
    rw [hlhs, hrhs, sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]

theorem isProbVec_tieBreakAvgProbVec {n : ℕ} (x : Fin n → ℝ) {p : Fin n → ℝ} (hp : IsProbVec p) :
    IsProbVec (tieBreakAvgProbVec x p) := by
  rw [isProbVec_iff]
  refine ⟨fun r ↦ ?_, ?_⟩
  · let S := univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r
    have hrS : r ∈ S := mem_filter.mpr ⟨mem_univ r, rfl⟩
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r, hrS⟩)
    rw [tieBreakAvgProbVec_apply]
    refine ⟨div_nonneg (sum_nonneg fun s _ ↦ hp.nonneg s) hcard_pos.le,
      (div_le_one hcard_pos).mpr ?_⟩
    calc
      ∑ s ∈ S, p s ≤ ∑ _s ∈ S, (1 : ℝ) := sum_le_sum fun s _ ↦ hp.le_one s
      _ = (S.card : ℝ) := by simp
  · have h := sum_tieBreakAvgProbVec_mul_comp x p (fun _ ↦ 1)
    simpa [hp.sum_eq_one] using h

/-- Remark 4.2(i) (`arXiv:2308.11083`): tie-break averaging preserves
Condition $\mathcal{C}_2$. -/
theorem isCondC2_tieBreakAvgProbVec {n : ℕ} (x : Fin n → ℝ) {C : ℝ} {p : Fin n → ℝ}
    (hc2 : IsCondC2 C p) : IsCondC2 C (tieBreakAvgProbVec x p) := by
  rw [isCondC2_iff]
  refine ⟨hc2.one_le, fun r ↦ ?_⟩
  let S := univ.filter fun s : Fin n ↦ sortedNormLoad x s = sortedNormLoad x r
  have hrS : r ∈ S := mem_filter.mpr ⟨mem_univ r, rfl⟩
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r, hrS⟩)
  rw [tieBreakAvgProbVec_apply, div_le_iff₀ hcard_pos]
  calc
    ∑ s ∈ S, p s ≤ ∑ _s ∈ S, C / (n : ℝ) := sum_le_sum fun s _ ↦ hc2.le s
    _ = C / (n : ℝ) * (S.card : ℝ) := by
        simp [mul_comm]

end TieBreaking

end Papers.arxiv_2308_11083
