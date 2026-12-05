module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Freddie Illingworth, Lukas
   Michel, Michael Savery, Alex Scott, "Flashes and Rainbows in Tournaments", arXiv:2305.13422,
   https://arxiv.org/abs/2305.13422, DOI: https://doi.org/10.1007/s00493-024-00090-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13422.UpperBounds
public import Papers.arxiv_2305_13422.StronglyRobust

import Mathlib.Tactic.Positivity

/-!
# Polynomial-Threshold Equality for Transitive Walk-Ramsey Numbers

This module combines the Section 2 polynomial-in-`k` upper bounds (`UpperBounds`) with the
Section 3 strongly robust vertex machinery (`StronglyRobust`) and the Lefmann–Rödl–Thomas `l = 2`
evaluation (`Digraph.transitiveWalkRamseyNumber_two_left`) to prove the main theorem of Girão,
Illingworth, Michel, Savery, and Scott (`arxiv-2305.13422`):

1. **Reduction to the `l = 2` regime**:
   - `exists_const_tournamentWalkRamseyNumber_le_max`: for every `ε > 0`, there exists `C > 0`
     such that for all `1 ≤ l` and `2 ≤ k`,
     `t(l, k) ≤ max (C * k ^ 3 * (log k) ^ (1 + ε) * l ^ (k - 2)) (t(2, k) * (l / 2) ^ (k - 1))`.
   - `exists_const_transitiveWalkRamseyNumber_le_max`: the corresponding transitive bound
     `f(l, k) ≤ max (C * k ^ 3 * (log k) ^ (1 + ε) * l ^ (k - 2)) (f(2, k) * (l / 2) ^ (k - 1))`.
2. **Lefmann–Rödl–Thomas equality in the polynomial regime**:
   - `exists_const_transitiveWalkRamseyNumber_eq_pow`: for every `ε > 0`, there exists `C > 0`
     such that for all `1 ≤ l` and `1 ≤ k` with `C * k ^ 3 * (log k) ^ (1 + ε) ≤ l`,
     `f(l, k) = l ^ (k - 1)`.
3. **Conditional general-tournament equality (Section 3, line 465)**:
   - `exists_const_tournamentWalkRamseyNumber_eq_pow_of_two_left`: if
     `t(2, k) = 2 ^ (k - 1)` for all `1 ≤ k`, then the same polynomial threshold implies
     `t(l, k) = l ^ (k - 1)`.
4. **Concrete `[Nontrivial]` witnesses**:
   - `exists_transitiveEquality_witnesses`.

## Main declarations

- `exists_const_tournamentWalkRamseyNumber_le_max`
- `exists_const_transitiveWalkRamseyNumber_le_max`
- `exists_const_transitiveWalkRamseyNumber_eq_pow`
- `exists_const_tournamentWalkRamseyNumber_eq_pow_of_two_left`
- `exists_transitiveEquality_witnesses`

## Source correspondence

- `main.tex`:
  - `\label{cor:tboundwitht2}` (Section 3, lines 561–579):
    `exists_const_tournamentWalkRamseyNumber_le_max`,
    `exists_const_transitiveWalkRamseyNumber_le_max`.
  - `\label{thm:fequality}` (Section 1, lines 194–196; Section 3, lines 581–583):
    `exists_const_transitiveWalkRamseyNumber_eq_pow`.
  - Section 3 remark on general tournaments (line 465):
    `exists_const_tournamentWalkRamseyNumber_eq_pow_of_two_left`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti _root_.Digraph PaperLib.Digraph

namespace Papers.arxiv_2305_13422

/-! ### 1. Arithmetic Threshold Helpers -/

section Helpers

private lemma two_mul_const_rpow_log_two_ge_one {ε D : ℝ}
    (hD_t : ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1)) :
    1 ≤ 2 * D * (Real.log 2) ^ (1 + ε) := by
  have h1 := hD_t 1 2 le_rfl le_rfl
  rw [tournamentWalkRamseyNumber_one_left (by omega)] at h1
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one] at h1
  linarith only [h1]

private lemma one_le_twelve_mul_const_cube_rpow_log {ε D : ℝ} (hε : 0 < ε) (hD_pos : 0 < D)
    (hbase : 1 ≤ 2 * D * (Real.log 2) ^ (1 + ε)) {k : ℕ} (hk : 2 ≤ k) :
    (48 : ℝ) ≤ (12 * D) * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ε : 0 < 1 + ε := by linarith only [hε]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pow : (Real.log 2) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) :=
    Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) hk_real) h1ε.le
  have h2Dk : 1 ≤ 2 * D * (Real.log k) ^ (1 + ε) :=
    hbase.trans (mul_le_mul_of_nonneg_left hlog_pow (by positivity))
  have hk3 : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk_real 3
  have hlogk_nn : 0 ≤ (Real.log k) ^ (1 + ε) :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith only [hk_real])) _
  have hprod : (8 : ℝ) ≤ (k : ℝ) ^ 3 * (2 * D * (Real.log k) ^ (1 + ε)) := by
    nlinarith only [hk3, h2Dk]
  calc (48 : ℝ) = 6 * 8 := by norm_num
    _ ≤ 6 * ((k : ℝ) ^ 3 * (2 * D * (Real.log k) ^ (1 + ε))) := by linarith only [hprod]
    _ = (12 * D) * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) := by ring

private lemma card_stronglyRobust_threshold_le_twelve_mul {ε D : ℝ} (hε : 0 < ε) (hD_pos : 0 < D)
    (hD_tg : ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 1) ∧
      ∀ r < k,
        (inRobustThreshold l k r : ℝ) ≤
          4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ r)
    {l k : ℕ} (hl2 : 2 ≤ l) (hk : 2 ≤ k) :
    ((tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (k - 2) +
      2 * (k - 1) *
        (tournamentWalkRamseyNumber l (k - 1) +
          2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2)) + 2 : ℕ) : ℝ) ≤
      (12 * D) * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2) := by
  have hbase : 1 ≤ 2 * D * (Real.log 2) ^ (1 + ε) :=
    two_mul_const_rpow_log_two_ge_one fun l' k' hl' hk' ↦ (hD_tg l' k' hl' hk').1
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [tournamentWalkRamseyNumber_one_right (by omega : 1 ≤ l),
      inRobustThreshold_zero_right l 2, tournamentWalkRamseyNumber_zero_right l]
    simp only [Nat.reduceSubDiff, Nat.add_zero, mul_one, mul_zero, pow_zero]
    have h48 := one_le_twelve_mul_const_cube_rpow_log hε hD_pos hbase (k := 2) le_rfl
    norm_num at h48 ⊢
    linarith only [h48]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1ε : 0 < 1 + ε := by linarith only [hε]
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 1 ≤ l)
    have hl_pow_ge1 : (1 : ℝ) ≤ (l : ℝ) ^ (k - 2) := one_le_pow₀ hl_ge1
    have hlogk_nn : 0 ≤ (Real.log k) ^ (1 + ε) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith only [hk_real])) _
    let M : ℝ := D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2)
    have hM_nn : 0 ≤ M := by positivity
    have hg_bd : (inRobustThreshold l k (k - 2) : ℝ) ≤ 4 * (k : ℝ) ^ 2 * M := by
      have hg := (hD_tg l k (by omega) hk).2 (k - 2) (by omega)
      calc (inRobustThreshold l k (k - 2) : ℝ)
          ≤ 4 * D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2) := hg
        _ = 4 * (k : ℝ) ^ 2 * M := by dsimp only [M]; ring
    have ht1_bd : (tournamentWalkRamseyNumber l (k - 1) : ℝ) ≤ M := by
      have ht := (hD_tg l (k - 1) (by omega) (by omega)).1
      have hsub : (k - 1) - 1 = k - 2 := by omega
      rw [hsub] at ht
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hlog1_le : (Real.log ((k - 1 : ℕ) : ℝ)) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) := by
        have hk1_ge2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
        exact Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hk1_ge2]))
          (Real.log_le_log (by linarith only [hk1_ge2]) hk1_le) h1ε.le
      have hlog1_nn : 0 ≤ (Real.log ((k - 1 : ℕ) : ℝ)) ^ (1 + ε) :=
        Real.rpow_nonneg (Real.log_nonneg (by
          have : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
          linarith only [this])) _
      calc (tournamentWalkRamseyNumber l (k - 1) : ℝ)
          ≤ D * ((k - 1 : ℕ) : ℝ) * (Real.log ((k - 1 : ℕ) : ℝ)) ^ (1 + ε) *
              (l : ℝ) ^ (k - 2) := ht
        _ ≤ D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2) := by
            gcongr
        _ = M := rfl
    have ht2_bd : (l : ℝ) * (tournamentWalkRamseyNumber l (k - 2) : ℝ) ≤ M := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
      · rw [tournamentWalkRamseyNumber_one_right (by omega : 1 ≤ l)]
        simp only [Nat.cast_one, mul_one]
        have hlog3 : (Real.log 2) ^ (1 + ε) ≤ (Real.log (3 : ℕ)) ^ (1 + ε) :=
          Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) (by norm_num)) h1ε.le
        have h2D3 : 1 ≤ 2 * D * (Real.log (3 : ℕ)) ^ (1 + ε) :=
          hbase.trans (mul_le_mul_of_nonneg_left hlog3 (by positivity))
        have hD3_nn : 0 ≤ D * (Real.log (3 : ℕ)) ^ (1 + ε) := by positivity
        have h3D : 1 ≤ D * ((3 : ℕ) : ℝ) * (Real.log (3 : ℕ)) ^ (1 + ε) := by
          norm_num at h2D3 ⊢; linarith only [h2D3, hD3_nn]
        calc (l : ℝ) = 1 * (l : ℝ) := (one_mul _).symm
          _ ≤ (D * ((3 : ℕ) : ℝ) * (Real.log (3 : ℕ)) ^ (1 + ε)) * (l : ℝ) :=
              mul_le_mul_of_nonneg_right h3D (by positivity)
          _ = M := by
              have hexp : 3 - 2 = 1 := rfl
              dsimp only [M]
              rw [hexp, pow_one]
      · have ht := (hD_tg l (k - 2) (by omega) (by omega)).1
        have hsub : (k - 2) - 1 = k - 3 := by omega
        rw [hsub] at ht
        have hk2_le : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
        have hlog2_le : (Real.log ((k - 2 : ℕ) : ℝ)) ^ (1 + ε) ≤ (Real.log k) ^ (1 + ε) := by
          have hk2_ge2 : (2 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 2)
          exact Real.rpow_le_rpow (Real.log_nonneg (by linarith only [hk2_ge2]))
            (Real.log_le_log (by linarith only [hk2_ge2]) hk2_le) h1ε.le
        have hpow_l : (l : ℝ) * (l : ℝ) ^ (k - 3) = (l : ℝ) ^ (k - 2) := by
          have hexp : k - 2 = (k - 3) + 1 := by omega
          rw [hexp, pow_succ']
        calc (l : ℝ) * (tournamentWalkRamseyNumber l (k - 2) : ℝ)
            ≤ (l : ℝ) * (D * ((k - 2 : ℕ) : ℝ) * (Real.log ((k - 2 : ℕ) : ℝ)) ^ (1 + ε) *
                (l : ℝ) ^ (k - 3)) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ ≤ (l : ℝ) * (D * (k : ℝ) * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 3)) := by
              gcongr
          _ = D * (k : ℝ) * (Real.log k) ^ (1 + ε) * ((l : ℝ) * (l : ℝ) ^ (k - 3)) := by ring
          _ = M := by rw [hpow_l]
    have h2_bd : (2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 * M := by
      have h48 := one_le_twelve_mul_const_cube_rpow_log hε hD_pos hbase hk
      have h12 : (4 : ℝ) ≤ D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) := by linarith only [h48]
      have hmul : 4 * (1 : ℝ) ≤
          (D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε)) * (l : ℝ) ^ (k - 2) :=
        mul_le_mul h12 hl_pow_ge1 zero_le_one (by positivity)
      calc (2 : ℝ) ≤ 2 * (D * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2)) := by
            linarith only [hmul]
        _ = 2 * (k : ℝ) ^ 2 * M := by dsimp only [M]; ring
    have hk_sub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hcast :
        ((tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (k - 2) +
          2 * (k - 1) *
            (tournamentWalkRamseyNumber l (k - 1) +
              2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2)) + 2 : ℕ) : ℝ) =
        (tournamentWalkRamseyNumber l (k - 1) : ℝ) +
          (inRobustThreshold l k (k - 2) : ℝ) +
          2 * ((k : ℝ) - 1) *
            ((tournamentWalkRamseyNumber l (k - 1) : ℝ) +
              2 * ((k : ℝ) - 1) * ((l : ℝ) * (tournamentWalkRamseyNumber l (k - 2) : ℝ))) + 2 := by
      push_cast [hk_sub1]
      ring
    rw [hcast]
    have hk1_nn : 0 ≤ (k : ℝ) - 1 := by linarith only [hk_real]
    have hstep1 :
        (tournamentWalkRamseyNumber l (k - 1) : ℝ) +
          2 * ((k : ℝ) - 1) * ((l : ℝ) * (tournamentWalkRamseyNumber l (k - 2) : ℝ)) ≤
        M + 2 * ((k : ℝ) - 1) * M := by
      nlinarith only [ht1_bd, ht2_bd, hk1_nn]
    have hstep2 :
        (tournamentWalkRamseyNumber l (k - 1) : ℝ) +
          (inRobustThreshold l k (k - 2) : ℝ) +
          2 * ((k : ℝ) - 1) *
            ((tournamentWalkRamseyNumber l (k - 1) : ℝ) +
              2 * ((k : ℝ) - 1) * ((l : ℝ) * (tournamentWalkRamseyNumber l (k - 2) : ℝ))) + 2 ≤
        M + 4 * (k : ℝ) ^ 2 * M + 2 * ((k : ℝ) - 1) * (M + 2 * ((k : ℝ) - 1) * M) +
          2 * (k : ℝ) ^ 2 * M := by
      nlinarith only [ht1_bd, hg_bd, h2_bd, hstep1, hk1_nn]
    have hpoly :
        M + 4 * (k : ℝ) ^ 2 * M + 2 * ((k : ℝ) - 1) * (M + 2 * ((k : ℝ) - 1) * M) +
          2 * (k : ℝ) ^ 2 * M ≤
        12 * (k : ℝ) ^ 2 * M := by
      have hfactor :
          12 * (k : ℝ) ^ 2 * M -
            (M + 4 * (k : ℝ) ^ 2 * M + 2 * ((k : ℝ) - 1) * (M + 2 * ((k : ℝ) - 1) * M) +
              2 * (k : ℝ) ^ 2 * M) =
          (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) - 3) * M := by ring
      have hquad : 0 ≤ 2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) - 3 := by nlinarith only [hk_real]
      have hprod_nn : 0 ≤ (2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) - 3) * M := mul_nonneg hquad hM_nn
      linarith only [hfactor, hprod_nn]
    calc
      (tournamentWalkRamseyNumber l (k - 1) : ℝ) +
          (inRobustThreshold l k (k - 2) : ℝ) +
          2 * ((k : ℝ) - 1) *
            ((tournamentWalkRamseyNumber l (k - 1) : ℝ) +
              2 * ((k : ℝ) - 1) * ((l : ℝ) * (tournamentWalkRamseyNumber l (k - 2) : ℝ))) + 2
        ≤ 12 * (k : ℝ) ^ 2 * M := hstep2.trans hpoly
      _ = (12 * D) * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2) := by
          dsimp only [M]; ring

end Helpers

/-! ### 2. Reduction to `l = 2` and Transitive Polynomial-Threshold Equality -/

section MainTheorems

/-- **Reduction of `t(l, k)` to the `l = 2` regime**:
for every `ε > 0`, there exists `C > 0` such that for all `1 ≤ l` and `2 ≤ k`,
`t(l, k) ≤ max (C * k ^ 3 * (log k) ^ (1 + ε) * l ^ (k - 2)) (t(2, k) * (l / 2) ^ (k - 1))`. -/
theorem exists_const_tournamentWalkRamseyNumber_le_max {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (tournamentWalkRamseyNumber l k : ℝ) ≤
        max (C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2))
          ((tournamentWalkRamseyNumber 2 k : ℝ) * ((l : ℝ) / 2) ^ (k - 1)) := by
  obtain ⟨D, hD_pos, hD_tg⟩ :=
    exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le hε
  have hbase : 1 ≤ 2 * D * (Real.log 2) ^ (1 + ε) :=
    two_mul_const_rpow_log_two_ge_one fun l' k' hl' hk' ↦ (hD_tg l' k' hl' hk').1
  refine ⟨12 * D, by positivity, fun l k hl hk ↦ ?_⟩
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [tournamentWalkRamseyNumber_one_left (by omega : 1 ≤ k)]
    have h48 := one_le_twelve_mul_const_cube_rpow_log hε hD_pos hbase hk
    refine le_max_of_le_left ?_
    simp only [Nat.cast_one, one_pow, mul_one]
    linarith only [h48]
  · set n : ℕ := tournamentWalkRamseyNumber l k
    by_cases hsmall :
        (n : ℝ) ≤ (12 * D) * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2)
    · exact le_max_of_le_left hsmall
    · push Not at hsmall
      have hthresh := card_stronglyRobust_threshold_le_twelve_mul hε hD_pos hD_tg hl2 hk
      have hcard_le :
          tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (k - 2) +
            2 * (k - 1) *
              (tournamentWalkRamseyNumber l (k - 1) +
                2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2)) + 2 ≤ n := by
        exact_mod_cast le_trans hthresh hsmall.le
      have hnot : ¬ IsTournamentWalkRamsey n l k := le_tournamentWalkRamseyNumber_iff.mp le_rfl
      rw [isTournamentWalkRamsey_iff] at hnot
      push Not at hnot
      obtain ⟨T, hT, c, hnoF, hnoR⟩ := hnot
      have hstrong := exists_isStronglyRobust_of_card_ge hT (by omega : 1 ≤ l) hk hnoF hnoR
        (by simpa [Fintype.card_fin] using hcard_le)
      have hcol : ∀ v : Fin n, (flashColorSet T c 2 v).ncard ≤ k - 1 :=
        ncard_flashColorSet_two_le_of_exists_isStronglyRobust hT hk hnoR hstrong
      have hbd := card_le_tournamentWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le
        hT (by omega : 1 ≤ 2) hl2 hnoF hnoR hcol
      rw [Fintype.card_fin] at hbd
      exact le_max_of_le_right (by simpa using hbd)

/-- **Reduction of `f(l, k)` to the `l = 2` regime** (transitive counterpart of
`\label{cor:tboundwitht2}`, Section 3, line 579):
for every `ε > 0`, there exists `C > 0` such that for all `1 ≤ l` and `2 ≤ k`,
`f(l, k) ≤ max (C * k ^ 3 * (log k) ^ (1 + ε) * l ^ (k - 2)) (f(2, k) * (l / 2) ^ (k - 1))`. -/
theorem exists_const_transitiveWalkRamseyNumber_le_max {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
      (transitiveWalkRamseyNumber l k : ℝ) ≤
        max (C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2))
          ((transitiveWalkRamseyNumber 2 k : ℝ) * ((l : ℝ) / 2) ^ (k - 1)) := by
  obtain ⟨D, hD_pos, hD_tg⟩ :=
    exists_const_tournamentWalkRamseyNumber_and_inRobustThreshold_le hε
  have hbase : 1 ≤ 2 * D * (Real.log 2) ^ (1 + ε) :=
    two_mul_const_rpow_log_two_ge_one fun l' k' hl' hk' ↦ (hD_tg l' k' hl' hk').1
  refine ⟨12 * D, by positivity, fun l k hl hk ↦ ?_⟩
  rcases eq_or_lt_of_le hl with rfl | hl2
  · rw [transitiveWalkRamseyNumber_one_left (by omega : 1 ≤ k)]
    have h48 := one_le_twelve_mul_const_cube_rpow_log hε hD_pos hbase hk
    refine le_max_of_le_left ?_
    simp only [Nat.cast_one, one_pow, mul_one]
    linarith only [h48]
  · set n : ℕ := transitiveWalkRamseyNumber l k
    by_cases hsmall :
        (n : ℝ) ≤ (12 * D) * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2)
    · exact le_max_of_le_left hsmall
    · push Not at hsmall
      have hthresh := card_stronglyRobust_threshold_le_twelve_mul hε hD_pos hD_tg hl2 hk
      have hcard_le :
          tournamentWalkRamseyNumber l (k - 1) + inRobustThreshold l k (k - 2) +
            2 * (k - 1) *
              (tournamentWalkRamseyNumber l (k - 1) +
                2 * (k - 1) * l * tournamentWalkRamseyNumber l (k - 2)) + 2 ≤ n := by
        exact_mod_cast le_trans hthresh hsmall.le
      have hnot : ¬ IsTransitiveWalkRamsey n l k := le_transitiveWalkRamseyNumber_iff.mp le_rfl
      rw [isTransitiveWalkRamsey_iff] at hnot
      push Not at hnot
      obtain ⟨c, hnoF, hnoR⟩ := hnot
      let T := ofLinearOrder (inferInstance : LinearOrder (Fin n))
      have hT : T.IsTournament := isTournament_ofLinearOrder _
      have htrans : IsTrans (Fin n) T.Adj := isTrans_ofLinearOrder _
      have hstrong := exists_isStronglyRobust_of_card_ge hT (by omega : 1 ≤ l) hk hnoF hnoR
        (by simpa [Fintype.card_fin] using hcard_le)
      have hcol : ∀ v : Fin n, (flashColorSet T c 2 v).ncard ≤ k - 1 :=
        ncard_flashColorSet_two_le_of_exists_isStronglyRobust hT hk hnoR hstrong
      have hbd := card_le_transitiveWalkRamseyNumber_mul_div_pow_of_ncard_flashColorSet_le
        hT htrans (by omega : 1 ≤ 2) hl2 hnoF hnoR hcol
      rw [Fintype.card_fin] at hbd
      exact le_max_of_le_right (by simpa using hbd)

/-- **Lefmann–Rödl–Thomas equality in the polynomial regime**:
for every `ε > 0`, there exists `C > 0` such that for all positive integers `l, k ≥ 1` with
`l ≥ C * k ^ 3 * (log k) ^ (1 + ε)`, we have `f(l, k) = l ^ (k - 1)`. -/
theorem exists_const_transitiveWalkRamseyNumber_eq_pow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
      C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) ≤ (l : ℝ) →
      transitiveWalkRamseyNumber l k = l ^ (k - 1) := by
  obtain ⟨C, hC_pos, hmax⟩ := exists_const_transitiveWalkRamseyNumber_le_max hε
  refine ⟨C, hC_pos, fun l k hl hk hl_ge ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [transitiveWalkRamseyNumber_one_right hl, Nat.sub_self, pow_zero]
  · refine le_antisymm ?_ (pow_le_transitiveWalkRamseyNumber hl hk)
    have hupper := hmax l k hl hk2
    have hbranch1 :
        C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2) ≤ (l : ℝ) ^ (k - 1) := by
      have hexp : k - 1 = (k - 2) + 1 := by omega
      calc C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2)
          ≤ (l : ℝ) * (l : ℝ) ^ (k - 2) := mul_le_mul_of_nonneg_right hl_ge (by positivity)
        _ = (l : ℝ) ^ (k - 1) := by rw [hexp, pow_succ']
    have hbranch2 :
        (transitiveWalkRamseyNumber 2 k : ℝ) * ((l : ℝ) / 2) ^ (k - 1) = (l : ℝ) ^ (k - 1) := by
      rw [transitiveWalkRamseyNumber_two_left hk, Nat.cast_pow, Nat.cast_ofNat, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    have hreal : (transitiveWalkRamseyNumber l k : ℝ) ≤ ((l ^ (k - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact hupper.trans (max_le hbranch1 hbranch2.le)
    exact Nat.cast_le.mp hreal

/-- **Conditional polynomial-threshold equality for arbitrary tournaments** (Section 3, line 465):
if `t(2, k) = 2 ^ (k - 1)` holds for all `1 ≤ k`, then for every `ε > 0` there exists `C > 0`
such that `t(l, k) = l ^ (k - 1)` whenever `1 ≤ l`, `1 ≤ k`, and
`l ≥ C * k ^ 3 * (log k) ^ (1 + ε)`. -/
theorem exists_const_tournamentWalkRamseyNumber_eq_pow_of_two_left
    (ht2 : ∀ k : ℕ, 1 ≤ k → tournamentWalkRamseyNumber 2 k = 2 ^ (k - 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
      C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) ≤ (l : ℝ) →
      tournamentWalkRamseyNumber l k = l ^ (k - 1) := by
  obtain ⟨C, hC_pos, hmax⟩ := exists_const_tournamentWalkRamseyNumber_le_max hε
  refine ⟨C, hC_pos, fun l k hl hk hl_ge ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [tournamentWalkRamseyNumber_one_right hl, Nat.sub_self, pow_zero]
  · refine le_antisymm ?_ (pow_le_tournamentWalkRamseyNumber hl hk)
    have hupper := hmax l k hl hk2
    have hbranch1 :
        C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2) ≤ (l : ℝ) ^ (k - 1) := by
      have hexp : k - 1 = (k - 2) + 1 := by omega
      calc C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + ε) * (l : ℝ) ^ (k - 2)
          ≤ (l : ℝ) * (l : ℝ) ^ (k - 2) := mul_le_mul_of_nonneg_right hl_ge (by positivity)
        _ = (l : ℝ) ^ (k - 1) := by rw [hexp, pow_succ']
    have hbranch2 :
        (tournamentWalkRamseyNumber 2 k : ℝ) * ((l : ℝ) / 2) ^ (k - 1) = (l : ℝ) ^ (k - 1) := by
      rw [ht2 k hk, Nat.cast_pow, Nat.cast_ofNat, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
    have hreal : (tournamentWalkRamseyNumber l k : ℝ) ≤ ((l ^ (k - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact hupper.trans (max_le hbranch1 hbranch2.le)
    exact Nat.cast_le.mp hreal

end MainTheorems

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses for `exists_const_transitiveWalkRamseyNumber_eq_pow`,
`exists_const_tournamentWalkRamseyNumber_le_max`, and
`exists_const_transitiveWalkRamseyNumber_le_max`. -/
theorem exists_transitiveEquality_witnesses :
    Nontrivial (Fin 2) ∧
      transitiveWalkRamseyNumber 2 3 = 2 ^ (3 - 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 1 ≤ k →
        C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + (1 : ℝ)) ≤ (l : ℝ) →
        transitiveWalkRamseyNumber l k = l ^ (k - 1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ l k : ℕ, 1 ≤ l → 2 ≤ k →
        (tournamentWalkRamseyNumber l k : ℝ) ≤
          max (C * (k : ℝ) ^ 3 * (Real.log k) ^ (1 + (1 : ℝ)) * (l : ℝ) ^ (k - 2))
            ((tournamentWalkRamseyNumber 2 k : ℝ) * ((l : ℝ) / 2) ^ (k - 1))) :=
  ⟨inferInstance,
    transitiveWalkRamseyNumber_two_left (k := 3) (by omega),
    exists_const_transitiveWalkRamseyNumber_eq_pow zero_lt_one,
    exists_const_tournamentWalkRamseyNumber_le_max zero_lt_one⟩

end Witnesses

end Papers.arxiv_2305_13422
