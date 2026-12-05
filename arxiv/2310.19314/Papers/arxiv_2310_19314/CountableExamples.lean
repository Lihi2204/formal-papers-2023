module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19314.CountableMinimax

import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Rational Finite-Support Approximation and Counterexamples (Remarks 2.3–2.6)

This module formalizes Remarks 2.3–2.6 of Section 2 of Ron Holzman, *"The minimax property in
infinite two-person win-lose games"* (`arXiv:2310.19314v1`).

## Main declarations

- `WinLoseGame.Arxiv231019314.extendedLNG`,
  `WinLoseGame.Arxiv231019314.not_extendedLNG_ascendingUnionClosed`,
  `WinLoseGame.Arxiv231019314.extendedLNG_hasMinimaxProperty`: the larger number game extended by
  a dominating column $\infty$, showing ascending-union closure of $\mathcal{B}^1_{\mathrm{down}}$
  is not necessary for the minimax property.
- `WinLoseGame.Arxiv231019314.remark24Game`,
  `WinLoseGame.Arxiv231019314.remark24Game_rowWinFamily_ascendingUnionClosed`,
  `WinLoseGame.Arxiv231019314.not_remark24Game_hasMinimaxProperty`: game with $\mathcal{B}^1(G)$
  ascending-union closed that fails the minimax property.
- `WinLoseGame.Arxiv231019314.diagGame`, `WinLoseGame.Arxiv231019314.diagGame_hasMinimaxProperty`,
  `WinLoseGame.Arxiv231019314.not_exists_optimal_right_diagGame`: infinite diagonal matching
  pennies, showing $\inf_{\mathbf{q}}$ need not be attained by a minimum.
- `WinLoseGame.Arxiv231019314.exists_rat_finset_pmf_approx`: rational finite-support
  approximation of arbitrary mixed strategies.

## Source correspondence

- `\label{com:23}`: `WinLoseGame.Arxiv231019314.extendedLNG`,
  `WinLoseGame.Arxiv231019314.not_extendedLNG_ascendingUnionClosed`,
  `WinLoseGame.Arxiv231019314.extendedLNG_hasMinimaxProperty`.
- `\label{com:24}`: `WinLoseGame.Arxiv231019314.remark24Game`,
  `WinLoseGame.Arxiv231019314.remark24Game_rowWinFamily_ascendingUnionClosed`,
  `WinLoseGame.Arxiv231019314.not_remark24Game_hasMinimaxProperty`.
- `\label{com:25}`: `WinLoseGame.Arxiv231019314.diagGame`,
  `WinLoseGame.Arxiv231019314.diagGame_hasMinimaxProperty`,
  `WinLoseGame.Arxiv231019314.not_exists_optimal_right_diagGame`.
- `\label{com:26}`: `WinLoseGame.Arxiv231019314.exists_rat_finset_pmf_approx`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal Topology
open Filter Set

namespace WinLoseGame.Arxiv231019314

private lemma pmf_summable_toReal_ex {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal_ex {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Every mixed strategy $\mathbf{p} \in \Delta(S)$ can be approximated within any
$\varepsilon > 0$ (uniformly against all $\mathbf{q} \in \Delta(T)$) by a finitely-supported
mixed strategy $\mathbf{p}' \in \Delta(S)$ assigning rational probabilities. -/
theorem exists_rat_finset_pmf_approx {S T : Type*} (G : Game S T)
    (p : PMF S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p' : PMF S) (A : Finset S) (r : S → ℚ),
      (∀ s ∉ A, p' s = 0) ∧
      (∀ s ∉ A, r s = 0) ∧
      (∀ s : S, 0 ≤ r s) ∧
      (∑ s ∈ A, r s = 1) ∧
      (∀ s : S, p' s = ENNReal.ofReal ((r s : ℝ))) ∧
      (∀ q : PMF T, |G.mixedPayoff p q - G.mixedPayoff p' q| ≤ ε) := by
  classical
  have hsum : HasSum (fun s : S ↦ (p s).toReal) 1 := by
    rw [← pmf_tsum_toReal_ex p]
    exact (pmf_summable_toReal_ex p).hasSum
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hev : ∀ᶠ A : Finset S in atTop, ∑ s ∈ A, (p s).toReal ∈ Set.Ioo (1 - δ) 2 :=
    hsum.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨A, hA_mem⟩ := hev.exists
  let M : ℝ := ∑ s ∈ A, (p s).toReal
  have hM_gt : 1 - δ < M := hA_mem.1
  have hM_pos : 0 < M := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  have hM_le_one : M ≤ 1 := by
    rw [← pmf_tsum_toReal_ex p]
    exact (pmf_summable_toReal_ex p).sum_le_tsum A (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [M, hemp] at hM_pos
  obtain ⟨s₀, hs₀A⟩ := hA_ne
  let w : S → ℝ := fun s ↦ if s ∈ A then (p s).toReal / M else 0
  have hw_nonneg : ∀ s : S, 0 ≤ w s := fun s ↦ by
    simp only [w]
    split_ifs
    · exact div_nonneg ENNReal.toReal_nonneg hM_pos.le
    · exact le_rfl
  have hw_sum : ∑ s ∈ A, w s = 1 := by
    calc ∑ s ∈ A, w s
        = ∑ s ∈ A, (p s).toReal / M := Finset.sum_congr rfl fun s hs ↦ by
            rw [ite_eq_left_iff]
            exact fun hns ↦ False.elim (hns hs)
      _ = (∑ s ∈ A, (p s).toReal) / M := (Finset.sum_div _ _ _).symm
      _ = M / M := rfl
      _ = 1 := div_self hM_pos.ne'
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (8 * (A.card : ℝ) / ε + 1)
  have hN_pos : 0 < N := by
    have : 0 < (N : ℝ) := by
      have : 0 ≤ 8 * (A.card : ℝ) / ε := by positivity
      linarith
    exact Nat.cast_pos.mp this
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let k : S → ℕ := fun s ↦
    if s = s₀ then N - ∑ u ∈ A.erase s₀, ⌊(N : ℝ) * w u⌋₊ else ⌊(N : ℝ) * w s⌋₊
  have hk_sum_erase : ∑ u ∈ A.erase s₀, ⌊(N : ℝ) * w u⌋₊ ≤ N := by
    have hreal : (∑ u ∈ A.erase s₀, (⌊(N : ℝ) * w u⌋₊ : ℝ)) ≤ (N : ℝ) := by
      calc ∑ u ∈ A.erase s₀, (⌊(N : ℝ) * w u⌋₊ : ℝ)
          ≤ ∑ u ∈ A.erase s₀, (N : ℝ) * w u :=
            Finset.sum_le_sum fun u _ ↦ Nat.floor_le (mul_nonneg hN_real_pos.le (hw_nonneg u))
        _ ≤ ∑ u ∈ A, (N : ℝ) * w u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s₀ A)
              (fun u _ _ ↦ mul_nonneg hN_real_pos.le (hw_nonneg u))
        _ = (N : ℝ) * ∑ u ∈ A, w u := (Finset.mul_sum _ _ _).symm
        _ = (N : ℝ) := by rw [hw_sum, mul_one]
    exact_mod_cast hreal
  have hk_sum : ∑ s ∈ A, k s = N := by
    rw [← Finset.add_sum_erase A k hs₀A]
    simp only [k, ↓reduceIte]
    have herase : ∑ u ∈ A.erase s₀, (if u = s₀ then N - ∑ v ∈ A.erase s₀, ⌊(N : ℝ) * w v⌋₊
        else ⌊(N : ℝ) * w u⌋₊) = ∑ u ∈ A.erase s₀, ⌊(N : ℝ) * w u⌋₊ := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [ite_eq_right_iff]
      exact fun heq ↦ False.elim (Finset.ne_of_mem_erase hu heq)
    rw [herase]
    exact Nat.sub_add_cancel hk_sum_erase
  let r : S → ℚ := fun s ↦ if s ∈ A then (k s : ℚ) / (N : ℚ) else 0
  have hr_nonneg : ∀ s : S, 0 ≤ r s := fun s ↦ by
    simp only [r]
    split_ifs
    · positivity
    · exact le_rfl
  have hr_sum : ∑ s ∈ A, r s = 1 := by
    calc ∑ s ∈ A, r s
        = ∑ s ∈ A, (k s : ℚ) / (N : ℚ) := Finset.sum_congr rfl fun s hs ↦ by
            rw [ite_eq_left_iff]
            exact fun hns ↦ False.elim (hns hs)
      _ = (∑ s ∈ A, (k s : ℚ)) / (N : ℚ) := (Finset.sum_div _ _ _).symm
      _ = ((∑ s ∈ A, k s : ℕ) : ℚ) / (N : ℚ) := by norm_cast
      _ = (N : ℚ) / (N : ℚ) := by rw [hk_sum]
      _ = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  let p' : PMF S := PMF.ofFinset (fun s ↦ ENNReal.ofReal ((r s : ℝ))) A
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ Rat.cast_nonneg.mpr (hr_nonneg s))]
      have hcast : (∑ s ∈ A, (r s : ℝ)) = ((∑ s ∈ A, r s : ℚ) : ℝ) := by push_cast; rfl
      rw [hcast, hr_sum, Rat.cast_one, ENNReal.ofReal_one])
    (fun s hs ↦ by simp [r, hs])
  have hp'_apply : ∀ s : S, p' s = ENNReal.ofReal ((r s : ℝ)) := fun _ ↦ rfl
  have hp'_toReal : ∀ s : S, (p' s).toReal = (r s : ℝ) := fun s ↦
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hr_nonneg s))
  have herr_erase : ∀ s ∈ A.erase s₀, |w s - (r s : ℝ)| ≤ 1 / (N : ℝ) := by
    intro s hs
    have hsA : s ∈ A := Finset.mem_of_mem_erase hs
    have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs
    have hr_eq : (r s : ℝ) = (⌊(N : ℝ) * w s⌋₊ : ℝ) / (N : ℝ) := by
      simp [r, k, hsA, hs_ne]
    rw [hr_eq]
    have hfl1 : (⌊(N : ℝ) * w s⌋₊ : ℝ) ≤ (N : ℝ) * w s :=
      Nat.floor_le (mul_nonneg hN_real_pos.le (hw_nonneg s))
    have hfl2 : (N : ℝ) * w s - 1 < (⌊(N : ℝ) * w s⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hle1 : (⌊(N : ℝ) * w s⌋₊ : ℝ) / (N : ℝ) ≤ w s :=
      (div_le_iff₀ hN_real_pos).mpr (by linarith)
    have hle2 : w s ≤ (⌊(N : ℝ) * w s⌋₊ : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      rw [← add_div, le_div_iff₀ hN_real_pos]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herr_s₀ : |w s₀ - (r s₀ : ℝ)| ≤ (A.card : ℝ) / (N : ℝ) := by
    have hdiff : w s₀ - (r s₀ : ℝ) = ∑ u ∈ A.erase s₀, ((r u : ℝ) - w u) := by
      have h1 : w s₀ + ∑ u ∈ A.erase s₀, w u = 1 := by
        rw [Finset.add_sum_erase A w hs₀A, hw_sum]
      have h2 : (r s₀ : ℝ) + ∑ u ∈ A.erase s₀, (r u : ℝ) = 1 := by
        have h2q : r s₀ + ∑ u ∈ A.erase s₀, r u = 1 := by
          rw [Finset.add_sum_erase A r hs₀A, hr_sum]
        exact_mod_cast h2q
      linarith [Finset.sum_sub_distrib (s := A.erase s₀) (fun u ↦ (r u : ℝ)) w]
    rw [hdiff]
    calc |∑ u ∈ A.erase s₀, ((r u : ℝ) - w u)|
        ≤ ∑ u ∈ A.erase s₀, |(r u : ℝ) - w u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ A.erase s₀, |w u - (r u : ℝ)| :=
          Finset.sum_congr rfl fun u _ ↦ abs_sub_comm _ _
      _ ≤ ∑ _u ∈ A.erase s₀, (1 / (N : ℝ)) := Finset.sum_le_sum herr_erase
      _ = ((A.erase s₀).card : ℝ) * (1 / (N : ℝ)) := by simp
      _ ≤ (A.card : ℝ) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_erase_le)) (by positivity)
      _ = (A.card : ℝ) / (N : ℝ) := by ring
  have herr_w_r : ∑ s ∈ A, |w s - (r s : ℝ)| ≤ 2 * (A.card : ℝ) / (N : ℝ) := by
    rw [← Finset.add_sum_erase A (fun s ↦ |w s - (r s : ℝ)|) hs₀A]
    have her : ∑ u ∈ A.erase s₀, |w u - (r u : ℝ)| ≤ (A.card : ℝ) / (N : ℝ) := by
      calc ∑ u ∈ A.erase s₀, |w u - (r u : ℝ)|
          ≤ ∑ _u ∈ A.erase s₀, (1 / (N : ℝ)) := Finset.sum_le_sum herr_erase
        _ ≤ (A.card : ℝ) / (N : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            calc ((A.erase s₀).card : ℝ) * (1 / (N : ℝ))
                ≤ (A.card : ℝ) * (1 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le) (by positivity)
              _ = (A.card : ℝ) / (N : ℝ) := by ring
    have htwice : (A.card : ℝ) / (N : ℝ) + (A.card : ℝ) / (N : ℝ) = 2 * (A.card : ℝ) / (N : ℝ) := by
      ring
    linarith
  have herr_p_w : ∑ s ∈ A, |(p s).toReal - w s| ≤ 1 - M := by
    have hpt : ∀ s ∈ A, |(p s).toReal - w s| = (p s).toReal * ((1 - M) / M) := by
      intro s hs
      have hws : w s = (p s).toReal / M := by
        simp only [w]
        rw [ite_eq_left_iff]
        exact fun hns ↦ False.elim (hns hs)
      rw [hws]
      have hnonneg : 0 ≤ (p s).toReal / M - (p s).toReal := by
        have h1 : (p s).toReal ≤ (p s).toReal / M :=
          (le_div_iff₀ hM_pos).mpr (mul_le_of_le_one_right ENNReal.toReal_nonneg hM_le_one)
        linarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      field_simp [hM_pos.ne']
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
    change M * ((1 - M) / M) ≤ 1 - M
    rw [mul_div_cancel₀ _ hM_pos.ne']
  have hL1_A : ∑ s ∈ A, |(p s).toReal - (p' s).toReal| ≤ (1 - M) + 2 * (A.card : ℝ) / (N : ℝ) := by
    calc ∑ s ∈ A, |(p s).toReal - (p' s).toReal|
        = ∑ s ∈ A, |(p s).toReal - (r s : ℝ)| :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hp'_toReal s]
      _ ≤ ∑ s ∈ A, (|(p s).toReal - w s| + |w s - (r s : ℝ)|) :=
          Finset.sum_le_sum fun s _ ↦ abs_sub_le _ _ _
      _ = (∑ s ∈ A, |(p s).toReal - w s|) + (∑ s ∈ A, |w s - (r s : ℝ)|) :=
          Finset.sum_add_distrib
      _ ≤ (1 - M) + 2 * (A.card : ℝ) / (N : ℝ) := add_le_add herr_p_w herr_w_r
  have hsum_compl : (∑' s : S, if s ∈ A then 0 else (p s).toReal) = 1 - M := by
    have hsplit :
        (∑' s : S, if s ∈ A then (p s).toReal else 0) +
          (∑' s : S, if s ∈ A then 0 else (p s).toReal) = ∑' s : S, (p s).toReal := by
      rw [← Summable.tsum_add]
      · refine tsum_congr fun s ↦ ?_
        split_ifs <;> ring
      · exact (pmf_summable_toReal_ex p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
      · exact (pmf_summable_toReal_ex p).of_nonneg_of_le
          (fun s ↦ by split_ifs <;> positivity)
          (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
    have hfin_eq : (∑' s : S, if s ∈ A then (p s).toReal else 0) = M := by
      rw [tsum_eq_sum (s := A)]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [ite_eq_left_iff]
        exact fun hns ↦ False.elim (hns hs)
      · intro s hs
        rw [ite_eq_right_iff]
        exact fun hys ↦ False.elim (hs hys)
    rw [hfin_eq, pmf_tsum_toReal_ex] at hsplit
    linarith
  have hL1_total : ∑' s : S, |(p s).toReal - (p' s).toReal| ≤ ε := by
    have hsum_abs : Summable fun s : S ↦ |(p s).toReal - (p' s).toReal| := by
      refine ((pmf_summable_toReal_ex p).add (pmf_summable_toReal_ex p')).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg])
    have hsplit_abs :
        (∑' s : S, |(p s).toReal - (p' s).toReal|) =
          (∑ s ∈ A, |(p s).toReal - (p' s).toReal|) +
            (∑' s : S, if s ∈ A then 0 else (p s).toReal) := by
      have h1 : (∑' s : S, if s ∈ A then |(p s).toReal - (p' s).toReal| else 0) +
          (∑' s : S, if s ∈ A then 0 else |(p s).toReal - (p' s).toReal|) =
            ∑' s : S, |(p s).toReal - (p' s).toReal| := by
        rw [← Summable.tsum_add]
        · refine tsum_congr fun s ↦ ?_
          split_ifs <;> ring
        · exact hsum_abs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
        · exact hsum_abs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun s ↦ by by_cases hs : s ∈ A <;> simp [hs])
      have h2 : (∑' s : S, if s ∈ A then |(p s).toReal - (p' s).toReal| else 0) =
          ∑ s ∈ A, |(p s).toReal - (p' s).toReal| := by
        rw [tsum_eq_sum (s := A)]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [ite_eq_left_iff]
          exact fun hns ↦ False.elim (hns hs)
        · intro s hs
          rw [ite_eq_right_iff]
          exact fun hys ↦ False.elim (hs hys)
      have h3 : (∑' s : S, if s ∈ A then 0 else |(p s).toReal - (p' s).toReal|) =
          (∑' s : S, if s ∈ A then 0 else (p s).toReal) := by
        refine tsum_congr fun s ↦ ?_
        by_cases hs : s ∈ A
        · simp [hs]
        · have hp'0 : (p' s).toReal = 0 := by simp [hp'_toReal s, r, hs]
          simp [hs, hp'0, abs_of_nonneg ENNReal.toReal_nonneg]
      rw [← h1, h2, h3]
    rw [hsplit_abs, hsum_compl]
    have h1M : 1 - M < ε / 4 := by
      have : δ ≤ ε / 4 := min_le_left _ _
      linarith
    have h2N : 2 * (A.card : ℝ) / (N : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hN_real_pos]
      have hN1 : 8 * (A.card : ℝ) / ε < (N : ℝ) := by linarith
      have hmul : 8 * (A.card : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN1
      linarith
    linarith
  refine ⟨p', A, r, fun s hs ↦ by simp [p', PMF.ofFinset_apply_of_notMem _ _ hs],
    fun s hs ↦ by rw [ite_eq_right_iff]; exact fun hys ↦ False.elim (hs hys),
    hr_nonneg, hr_sum, hp'_apply, fun q ↦ ?_⟩
  rw [G.mixedPayoff_eq_tsum_left, G.mixedPayoff_eq_tsum_left]
  have hs1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q :=
    (pmf_summable_toReal_ex p).of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
  have hs2 : Summable fun s : S ↦ (p' s).toReal * G.mixedPayoff (pure s) q :=
    (pmf_summable_toReal_ex p').of_nonneg_of_le
      (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
      (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _))
  rw [← hs1.tsum_sub hs2]
  have hsum_abs : Summable fun s : S ↦ |(p s).toReal - (p' s).toReal| := by
    refine ((pmf_summable_toReal_ex p).add (pmf_summable_toReal_ex p')).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) (fun s ↦ ?_)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg])
  calc |∑' s : S, ((p s).toReal * G.mixedPayoff (pure s) q -
          (p' s).toReal * G.mixedPayoff (pure s) q)|
      ≤ ∑' s : S, |(p s).toReal * G.mixedPayoff (pure s) q -
          (p' s).toReal * G.mixedPayoff (pure s) q| :=
        norm_tsum_le_tsum_norm (hs1.sub hs2).norm
    _ ≤ ∑' s : S, |(p s).toReal - (p' s).toReal| := by
        refine (hs1.sub hs2).norm.tsum_le_tsum (fun s ↦ ?_) hsum_abs
        simp only [← sub_mul, abs_mul,
          abs_of_nonneg (G.mixedPayoff_nonneg (pure s) q)]
        exact mul_le_of_le_one_right (abs_nonneg _) (G.mixedPayoff_le_one (pure s) q)
    _ ≤ ε := hL1_total

/-- The extended larger number game obtained by adjoining a dominating column $\infty$
(`none : Option ℕ`) that beats all rows of player 1. -/
def extendedLNG : Game ℕ (Option ℕ) where
  payoff s o := match o with
    | none => 0
    | some t => if t ≤ s then 1 else 0

/-- Evaluation of `extendedLNG.payoff`. -/
@[simp]
lemma extendedLNG_payoff (s : ℕ) (o : Option ℕ) :
    extendedLNG.payoff s o = match o with | none => 0 | some t => if t ≤ s then 1 else 0 := rfl

/-- `extendedLNG` is a countable game. -/
theorem extendedLNG_isCountable : extendedLNG.IsCountable := by
  rw [extendedLNG.isCountable_iff_countable_and_infinite]
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

/-- In `extendedLNG`, $\mathcal{B}^1_{\mathrm{down}}$ is not ascending-union closed. -/
theorem not_extendedLNG_ascendingUnionClosed :
    ¬ IsAscendingUnionClosed extendedLNG.rowWinDownFamily := by
  intro hclosed
  let A : ℕ → Set (Option ℕ) := fun n ↦ {o : Option ℕ | ∃ k ≤ n, o = some k}
  have hmem : ∀ n : ℕ, A n ∈ extendedLNG.rowWinDownFamily := by
    intro n
    rw [extendedLNG.mem_rowWinDownFamily_iff]
    refine ⟨n, ?_⟩
    rintro o ⟨k, hk, rfl⟩
    rw [extendedLNG.mem_rowWinSet_iff, extendedLNG_payoff]
    simp [hk]
  have hstrict : ∀ n : ℕ, A n ⊂ A (n + 1) := by
    intro n
    refine ⟨fun o ⟨k, hk, ho⟩ ↦ ⟨k, hk.trans (Nat.le_succ n), ho⟩, fun hrev ↦ ?_⟩
    obtain ⟨k, hk, heq⟩ := hrev ⟨n + 1, le_rfl, rfl⟩
    injection heq with hkn
    omega
  have hunion : (⋃ n : ℕ, A n) ∈ extendedLNG.rowWinDownFamily := hclosed A hmem hstrict
  rw [extendedLNG.mem_rowWinDownFamily_iff] at hunion
  obtain ⟨s, hs⟩ := hunion
  have hmem_u : some (s + 1) ∈ ⋃ n : ℕ, A n :=
    Set.mem_iUnion.mpr ⟨s + 1, ⟨s + 1, le_rfl, rfl⟩⟩
  have hwin := hs hmem_u
  rw [extendedLNG.mem_rowWinSet_iff, extendedLNG_payoff] at hwin
  simp at hwin

/-- `extendedLNG` satisfies the minimax property with value $0$. -/
theorem extendedLNG_hasMinimaxProperty : extendedLNG.HasMinimaxProperty := by
  have hbdd_sup : ∀ q : PMF (Option ℕ),
      BddAbove (Set.range fun p : PMF ℕ ↦ extendedLNG.mixedPayoff p q) :=
    fun q ↦ ⟨1, by rintro _ ⟨p, rfl⟩; exact extendedLNG.mixedPayoff_le_one p q⟩
  have hbdd_inf : BddBelow (Set.range fun q : PMF (Option ℕ) ↦
      sSup (Set.range fun p : PMF ℕ ↦ extendedLNG.mixedPayoff p q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (extendedLNG.mixedPayoff_nonneg (pure 0) q).trans
      (le_csSup (hbdd_sup q) ⟨pure 0, rfl⟩)
  have hu0 : extendedLNG.upperValue ≤ 0 := by
    rw [Game.upperValue_def]
    refine (csInf_le hbdd_inf ⟨pure none, rfl⟩).trans ?_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [extendedLNG.mixedPayoff_pure_right]
    simp [extendedLNG_payoff]
  rw [Game.hasMinimaxProperty_def]
  exact le_antisymm extendedLNG.lowerValue_le_upperValue
    (hu0.trans extendedLNG.lowerValue_nonneg)

/-- Countable game on $(\mathbb{N} \oplus \mathbb{N}) \times (\mathbb{N} \oplus \mathbb{N})$
whose row-win sets form an antichain while the game fails the minimax property. -/
def remark24Game : Game (ℕ ⊕ ℕ) (ℕ ⊕ ℕ) where
  payoff s t := match s, t with
    | Sum.inl n, Sum.inl k => if k ≤ n then 1 else 0
    | Sum.inl n, Sum.inr k => if k = n then 1 else 0
    | Sum.inr n, Sum.inl k => if k = n then 1 else 0
    | Sum.inr n, Sum.inr k => if k ≤ n then 1 else 0

/-- Evaluation of `remark24Game.payoff`. -/
@[simp]
lemma remark24Game_payoff (s t : ℕ ⊕ ℕ) :
    remark24Game.payoff s t = match s, t with
      | Sum.inl n, Sum.inl k => if k ≤ n then 1 else 0
      | Sum.inl n, Sum.inr k => if k = n then 1 else 0
      | Sum.inr n, Sum.inl k => if k = n then 1 else 0
      | Sum.inr n, Sum.inr k => if k ≤ n then 1 else 0 := rfl

private lemma remark24Game_no_ssubset (s₁ s₂ : ℕ ⊕ ℕ) :
    ¬ (remark24Game.rowWinSet s₁ ⊂ remark24Game.rowWinSet s₂) := by
  rintro ⟨hsub, hnot⟩
  apply hnot
  cases s₁ with
  | inl n =>
    cases s₂ with
    | inl m =>
      have hm_in : Sum.inr n ∈ remark24Game.rowWinSet (Sum.inl n) := by
        simp [Game.mem_rowWinSet_iff]
      have hm_m := hsub hm_in
      simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hm_m
      have hnm : n = m := by
        split_ifs at hm_m with h
        · exact h
        · exact absurd hm_m (by decide)
      subst hnm
      exact Set.Subset.rfl
    | inr m =>
      have h0_in : Sum.inl 0 ∈ remark24Game.rowWinSet (Sum.inl n) := by
        simp [Game.mem_rowWinSet_iff]
      have h0_m := hsub h0_in
      simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at h0_m
      have hm0 : 0 = m := by
        split_ifs at h0_m with h
        · exact h
        · exact absurd h0_m (by decide)
      subst hm0
      have hn_in : Sum.inr n ∈ remark24Game.rowWinSet (Sum.inl n) := by
        simp [Game.mem_rowWinSet_iff]
      have hn_0 := hsub hn_in
      simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hn_0
      have hn0 : n = 0 := by
        split_ifs at hn_0 with h
        · omega
        · exact absurd hn_0 (by decide)
      subst hn0
      intro x hx
      cases x with
      | inl k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hx ⊢
        split_ifs at hx ⊢ <;> omega
      | inr k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hx ⊢
        split_ifs at hx ⊢ <;> omega
  | inr n =>
    cases s₂ with
    | inl m =>
      have h0_in : Sum.inr 0 ∈ remark24Game.rowWinSet (Sum.inr n) := by
        simp [Game.mem_rowWinSet_iff]
      have h0_m := hsub h0_in
      simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at h0_m
      have hm0 : 0 = m := by
        split_ifs at h0_m with h
        · exact h
        · exact absurd h0_m (by decide)
      subst hm0
      have hn_in : Sum.inl n ∈ remark24Game.rowWinSet (Sum.inr n) := by
        simp [Game.mem_rowWinSet_iff]
      have hn_0 := hsub hn_in
      simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hn_0
      have hn0 : n = 0 := by
        split_ifs at hn_0 with h
        · omega
        · exact absurd hn_0 (by decide)
      subst hn0
      intro x hx
      cases x with
      | inl k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hx ⊢
        split_ifs at hx ⊢ <;> omega
      | inr k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hx ⊢
        split_ifs at hx ⊢ <;> omega
    | inr m =>
      have hm_in : Sum.inl n ∈ remark24Game.rowWinSet (Sum.inr n) := by
        simp [Game.mem_rowWinSet_iff]
      have hm_m := hsub hm_in
      simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at hm_m
      have hnm : n = m := by
        split_ifs at hm_m with h
        · exact h
        · exact absurd hm_m (by decide)
      subst hnm
      exact Set.Subset.rfl

/-- In `remark24Game`, $\mathcal{B}^1(G)$ itself is (vacuously) ascending-union closed. -/
theorem remark24Game_rowWinFamily_ascendingUnionClosed :
    IsAscendingUnionClosed remark24Game.rowWinFamily := by
  intro A hmem hstrict
  exfalso
  obtain ⟨s₀, hs₀⟩ := (remark24Game.mem_rowWinFamily_iff _).mp (hmem 0)
  obtain ⟨s₁, hs₁⟩ := (remark24Game.mem_rowWinFamily_iff _).mp (hmem 1)
  have h01 := hstrict 0
  rw [← hs₀, ← hs₁] at h01
  exact remark24Game_no_ssubset s₀ s₁ h01

private lemma tsum_sum_real {α β : Type*} (f : α ⊕ β → ℝ) (hf : Summable f) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) :=
  Summable.tsum_sum (f := f) (hf.comp_injective Sum.inl_injective)
    (hf.comp_injective Sum.inr_injective)

/-- `remark24Game` fails the minimax property ($\underline{v} = 0 < 1/2 \le \overline{v}$). -/
theorem not_remark24Game_hasMinimaxProperty : ¬ remark24Game.HasMinimaxProperty := by
  have hfin : ∀ s : ℕ ⊕ ℕ, (remark24Game.rowWinSet s).Finite := by
    intro s
    cases s with
    | inl n =>
      refine (((Finset.range (n + 1)).image Sum.inl ∪ {Sum.inr n}).finite_toSet).subset ?_
      intro t ht
      cases t with
      | inl k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at ht
        have hk : k ≤ n := by
          split_ifs at ht with h
          · exact h
          · exact absurd ht (by decide)
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Finset.coe_singleton,
          Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
        exact Or.inl ⟨k, Nat.lt_succ_of_le hk, rfl⟩
      | inr k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at ht
        have hk : k = n := by
          split_ifs at ht with h
          · exact h
          · exact absurd ht (by decide)
        simp [hk]
    | inr n =>
      refine (((Finset.range (n + 1)).image Sum.inr ∪ {Sum.inl n}).finite_toSet).subset ?_
      intro t ht
      cases t with
      | inl k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at ht
        have hk : k = n := by
          split_ifs at ht with h
          · exact h
          · exact absurd ht (by decide)
        simp [hk]
      | inr k =>
        simp only [Game.mem_rowWinSet_iff, remark24Game_payoff] at ht
        have hk : k ≤ n := by
          split_ifs at ht with h
          · exact h
          · exact absurd ht (by decide)
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Finset.coe_singleton,
          Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
        exact Or.inl ⟨k, Nat.lt_succ_of_le hk, rfl⟩
  have hl0 : remark24Game.lowerValue = 0 :=
    lowerValue_eq_zero_of_finite_rowWinSet remark24Game hfin
  have hu_ge : (1 / 2 : ℝ) ≤ remark24Game.upperValue := by
    rw [Game.upperValue_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    have hsum_inl : Summable fun k : ℕ ↦ (q (Sum.inl k)).toReal :=
      (pmf_summable_toReal_ex q).comp_injective Sum.inl_injective
    have hsum_inr : Summable fun k : ℕ ↦ (q (Sum.inr k)).toReal :=
      (pmf_summable_toReal_ex q).comp_injective Sum.inr_injective
    have htot : (∑' k : ℕ, (q (Sum.inl k)).toReal) +
        (∑' k : ℕ, (q (Sum.inr k)).toReal) = 1 := by
      rw [← pmf_tsum_toReal_ex q, tsum_sum_real _ (pmf_summable_toReal_ex q)]
    have hle_sup_inl : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), (q (Sum.inl k)).toReal ≤
          sSup (Set.range fun p : PMF (ℕ ⊕ ℕ) ↦ remark24Game.mixedPayoff p q) := by
      intro n
      have hterm_sum : Summable fun x : ℕ ⊕ ℕ ↦
          (q x).toReal * ((remark24Game.payoff (Sum.inl n) x).val : ℝ) :=
        (pmf_summable_toReal_ex q).of_nonneg_of_le
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
          (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (by exact_mod_cast Nat.lt_succ_iff.mp (remark24Game.payoff _ x).2))
      have hle_cs : remark24Game.mixedPayoff (pure (Sum.inl n)) q ≤
          sSup (Set.range fun p : PMF (ℕ ⊕ ℕ) ↦ remark24Game.mixedPayoff p q) :=
        le_csSup ⟨1, by rintro _ ⟨p, rfl⟩; exact remark24Game.mixedPayoff_le_one p q⟩
          ⟨pure (Sum.inl n), rfl⟩
      refine le_trans ?_ hle_cs
      rw [remark24Game.mixedPayoff_pure_left, tsum_sum_real _ hterm_sum]
      have h1 : (∑' k : ℕ, (q (Sum.inl k)).toReal *
          ((remark24Game.payoff (Sum.inl n) (Sum.inl k)).val : ℝ)) =
            ∑ k ∈ Finset.range (n + 1), (q (Sum.inl k)).toReal := by
        rw [tsum_eq_sum (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [remark24Game_payoff, hkn]
        · intro k hk
          have hkn : ¬ (k ≤ n) := not_le.mpr (Nat.lt_succ_iff.mp (by simpa using hk))
          simp [remark24Game_payoff, hkn]
      have h2 : 0 ≤ ∑' k : ℕ, (q (Sum.inr k)).toReal *
          ((remark24Game.payoff (Sum.inl n) (Sum.inr k)).val : ℝ) :=
        tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      linarith
    have hle_sup_inr : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1), (q (Sum.inr k)).toReal ≤
          sSup (Set.range fun p : PMF (ℕ ⊕ ℕ) ↦ remark24Game.mixedPayoff p q) := by
      intro n
      have hterm_sum : Summable fun x : ℕ ⊕ ℕ ↦
          (q x).toReal * ((remark24Game.payoff (Sum.inr n) x).val : ℝ) :=
        (pmf_summable_toReal_ex q).of_nonneg_of_le
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
          (fun x ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
            (by exact_mod_cast Nat.lt_succ_iff.mp (remark24Game.payoff _ x).2))
      have hle_cs : remark24Game.mixedPayoff (pure (Sum.inr n)) q ≤
          sSup (Set.range fun p : PMF (ℕ ⊕ ℕ) ↦ remark24Game.mixedPayoff p q) :=
        le_csSup ⟨1, by rintro _ ⟨p, rfl⟩; exact remark24Game.mixedPayoff_le_one p q⟩
          ⟨pure (Sum.inr n), rfl⟩
      refine le_trans ?_ hle_cs
      rw [remark24Game.mixedPayoff_pure_left, tsum_sum_real _ hterm_sum]
      have h1 : (∑' k : ℕ, (q (Sum.inr k)).toReal *
          ((remark24Game.payoff (Sum.inr n) (Sum.inr k)).val : ℝ)) =
            ∑ k ∈ Finset.range (n + 1), (q (Sum.inr k)).toReal := by
        rw [tsum_eq_sum (s := Finset.range (n + 1))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [remark24Game_payoff, hkn]
        · intro k hk
          have hkn : ¬ (k ≤ n) := not_le.mpr (Nat.lt_succ_iff.mp (by simpa using hk))
          simp [remark24Game_payoff, hkn]
      have h2 : 0 ≤ ∑' k : ℕ, (q (Sum.inl k)).toReal *
          ((remark24Game.payoff (Sum.inr n) (Sum.inl k)).val : ℝ) :=
        tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      linarith
    rcases le_or_gt (1 / 2 : ℝ) (∑' k : ℕ, (q (Sum.inl k)).toReal) with hinl | hinr
    · have htend := hsum_inl.hasSum.tendsto_sum_nat
      have htend' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (q (Sum.inl k)).toReal)
          atTop (nhds (∑' k : ℕ, (q (Sum.inl k)).toReal)) :=
        htend.comp (tendsto_add_atTop_nat 1)
      exact hinl.trans (le_of_tendsto' htend' hle_sup_inl)
    · have hinr' : (1 / 2 : ℝ) ≤ ∑' k : ℕ, (q (Sum.inr k)).toReal := by linarith
      have htend := hsum_inr.hasSum.tendsto_sum_nat
      have htend' : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (q (Sum.inr k)).toReal)
          atTop (nhds (∑' k : ℕ, (q (Sum.inr k)).toReal)) :=
        htend.comp (tendsto_add_atTop_nat 1)
      exact hinr'.trans (le_of_tendsto' htend' hle_sup_inr)
  rw [Game.hasMinimaxProperty_def, hl0]
  linarith

/-- Infinite diagonal matching-pennies game on $\mathbb{N} \times \mathbb{N}$ with
$\pi(s, t) = 1 \iff s = t$. -/
def diagGame : Game ℕ ℕ where
  payoff s t := if s = t then 1 else 0

/-- Evaluation of `diagGame.payoff`. -/
@[simp]
lemma diagGame_payoff (s t : ℕ) :
    diagGame.payoff s t = if s = t then 1 else 0 := rfl

private lemma eq_of_mem_diagGame_rowWinSet {s t : ℕ} (h : t ∈ diagGame.rowWinSet s) :
    t = s := by
  rw [diagGame.mem_rowWinSet_iff, diagGame_payoff] at h
  by_cases hst : s = t
  · exact hst.symm
  · simp [hst] at h

/-- `diagGame` satisfies the minimax property with value $0$. -/
theorem diagGame_hasMinimaxProperty : diagGame.HasMinimaxProperty := by
  have hclosed : IsAscendingUnionClosed diagGame.rowWinDownFamily := by
    intro A hmem hstrict
    exfalso
    obtain ⟨s, hs⟩ := (diagGame.mem_rowWinDownFamily_iff _).mp (hmem 1)
    obtain ⟨x, hx1, hx0⟩ := Set.exists_of_ssubset (hstrict 0)
    have hxs : x = s := eq_of_mem_diagGame_rowWinSet (hs hx1)
    rcases (A 0).eq_empty_or_nonempty with hemp | ⟨y, hy0⟩
    · have h12 := hstrict 1
      obtain ⟨z, hz2, hz1⟩ := Set.exists_of_ssubset h12
      obtain ⟨s', hs'⟩ := (diagGame.mem_rowWinDownFamily_iff _).mp (hmem 2)
      have hxs' : x = s' := eq_of_mem_diagGame_rowWinSet (hs' ((hstrict 1).1 hx1))
      have hzs' : z = s' := eq_of_mem_diagGame_rowWinSet (hs' hz2)
      exact hz1 (hxs'.trans hzs'.symm ▸ hx1)
    · have hys : y = s := eq_of_mem_diagGame_rowWinSet (hs ((hstrict 0).1 hy0))
      exact hx0 (hxs.trans hys.symm ▸ hy0)
  exact minimax_of_ascendingUnionClosed_rowWinDown diagGame hclosed

/-- In `diagGame`, player 2 has no mixed strategy achieving expected payoff $0$ against all
pure strategies of player 1. -/
theorem not_exists_optimal_right_diagGame :
    ¬ ∃ q : PMF ℕ, ∀ s : ℕ, diagGame.mixedPayoff (pure s) q = 0 := by
  rintro ⟨q, hq⟩
  have h0 : ∀ s : ℕ, q s = 0 := by
    intro s
    have hs := hq s
    rw [diagGame.mixedPayoff_pure_left, tsum_eq_single s] at hs
    · simp only [diagGame_payoff, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one] at hs
      rcases eq_or_ne (q s) 0 with h | h
      · exact h
      · exfalso
        have hpos : 0 < (q s).toReal := ENNReal.toReal_pos h (q.apply_ne_top s)
        linarith
    · intro t ht
      simp [diagGame_payoff, ht.symm]
  have hsum := q.tsum_coe
  simp_rw [h0, tsum_zero] at hsum
  exact zero_ne_one hsum

end WinLoseGame.Arxiv231019314
