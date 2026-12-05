module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.CopyOrder

import Mathlib.Tactic.Linarith

/-!
# Shared Blocking and 3/2-Analysis Lemmas (`arXiv:2304.02558`, §§3.2 & 4.3)

This module proves the two-sided blocking copy existence lemmas (for Claims 5 and 8) and the
unified 4-case 3/2-approximation blocking extraction lemma (for Claims 6 and 9) on the general
edge-duplication order defined in `CopyOrder.lean`.

## Main results

- `exists_genCopy_blocking_parallel`: handles parallel edges `f = g` in Claims 5 and 8.
- `exists_genCopy_blocking_pair`: handles distinct edges `f, g` in Claims 5 and 8.
- `gen_three_halves_blocking`: extracts exact criticality conservation and $\gamma/\delta$ blocking
  inequalities from `e' ≻_u bestExtEdgeU f` and `e' ≻_w bestExtEdgeW g` in Claims 6 and 9.
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-! ### 1. Parallel-Edge Blocking Lemma (`f = g` in Claims 5 and 8) -/

/-- Helper for `exists_genCopy_blocking_parallel` in the `(γU, δW)` branch. -/
private theorem exists_genCopy_blocking_parallel_aux {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f : E} (f' : ExtEdgeGen I s t)
    (hf'e : f'.edge = f)
    (hfl : I.graph.left f = I.graph.left e) (hgr : I.graph.right f = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f)
    (hUγ : I.gammaU e ≤ I.prefU e - I.prefU f)
    (hWδ : I.deltaW e ≤ I.prefW e - I.prefW f) :
    ∃ cand : ExtEdgeGen I s t, cand.edge = e ∧
      genBetterU I s t cand f' ∧ genBetterW I s t cand f' := by
  have hγUf := I.gammaU_pos f; have hδUf := I.deltaU_pos f
  have hγWf := I.gammaW_pos f; have hδWf := I.deltaW_pos f
  have hγUe := I.gammaU_pos e; have hδWe := I.deltaW_pos e
  have hval_e : f'.copy.valid I e :=
    GenCopy.valid_of_parallel_eq_crit f'.copy hfl hgr hcrit (hf'e ▸ f'.valid)
  cases hc : f'.copy with
  | a =>
    refine ⟨⟨e, .b0, trivial⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_score_ge_of_tieCopy_lt (by simp [hc])
        (by simp only [genKeyU_score, hc, hf'e, genScoreU_a, genScoreU_b0]; linarith)
        (by simp [hc])
    · exact LexKey.better_of_tier_lt (by simp [hc])
  | b0 =>
    refine ⟨⟨e, .b0, trivial⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyU_score, hc, hf'e, genScoreU_b0]; linarith)
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyW_score, hc, hf'e, GenCopy.swap_b0, genScoreU_b1,
              MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
  | b1 =>
    refine ⟨⟨e, .b0, trivial⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyU_score, hc, hf'e, genScoreU_b0, genScoreU_b1]; linarith)
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyW_score, hc, hf'e, GenCopy.swap_b0, GenCopy.swap_b1, genScoreU_b0,
              genScoreU_b1, MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_gammaU,
              MaxCGSMTIInstance.swap_deltaU]; linarith)
  | c =>
    refine ⟨⟨e, .b0, trivial⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_tier_lt (by simp [hc])
    · exact LexKey.better_of_score_ge_of_tieCopy_lt (by simp [hc])
        (by simp only [genKeyW_score, hc, hf'e, GenCopy.swap_b0, GenCopy.swap_c, genScoreU_a,
              genScoreU_b1, MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
        (by simp [hc])
  | y0 =>
    rw [hc] at hval_e
    refine ⟨⟨e, .y0, hval_e⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyU_score, hc, hf'e, genScoreU_y0]; linarith)
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyW_score, hc, hf'e, GenCopy.swap_y0, genScoreU_y1,
              MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
  | y1 =>
    rw [hc] at hval_e
    refine ⟨⟨e, .y0, hval_e⟩, rfl, ?_, ?_⟩
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyU_score, hc, hf'e, genScoreU_y0, genScoreU_y1]; linarith)
    · exact LexKey.better_of_score_gt (by simp [hc])
        (by simp only [genKeyW_score, hc, hf'e, GenCopy.swap_y0, GenCopy.swap_y1, genScoreU_y0,
              genScoreU_y1, MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_gammaU,
              MaxCGSMTIInstance.swap_deltaU]; linarith)
  | x i =>
    rw [hc] at hval_e; have hi := i.2
    have hsx := genScoreU_x_eq I s t f (i := i)
    have hszW := genScoreU_z_eq I.swap t s f (j := i)
    by_cases hi2 : i.1 ≤ 2
    · let c1 : Fin (t + 7) := ⟨1, by omega⟩
      have hc1 : c1.1 = 1 := rfl
      refine ⟨⟨e, .x c1, hval_e⟩, rfl, ?_, ?_⟩
      · have hse : genScoreU I s t e (.x c1) = I.prefU e - I.gammaU e :=
          (genScoreU_x_eq I s t e).2.1 hc1
        have ht_eq : genTierU s t (.x c1) = genTierU s t (.x i) := by
          rw [genTierU_x_le_two (by omega), genTierU_x_le_two hi2]
        by_cases hi0 : i.1 = 0
        · apply LexKey.better_of_score_ge_of_tieCopy_lt
            (by rw [genKeyU_tier, genKeyU_tier, hc]; exact ht_eq)
          · rw [genKeyU_score, genKeyU_score, hc, hf'e, hse, hsx.1 hi0]; linarith
          · rw [genKeyU_tieCopy, genKeyU_tieCopy, hc, (genTieCopyU_x_eq s t).2.1 hc1,
              (genTieCopyU_x_eq s t).1 hi0]; omega
        · apply LexKey.better_of_score_gt (by rw [genKeyU_tier, genKeyU_tier, hc]; exact ht_eq)
          rw [genKeyU_score, genKeyU_score, hc, hf'e, hse]
          have h12 : i.1 = 1 ∨ i.1 = 2 := by omega
          rcases h12 with h1 | h2
          · rw [hsx.2.1 h1]; linarith
          · rw [hsx.2.2.1 h2]; linarith
      · have hseW : genScoreU I.swap t s e (.z c1) = I.prefW e - I.deltaW e := by
          simpa using (genScoreU_z_eq I.swap t s e (j := c1)).2.1 hc1
        by_cases hi0 : i.1 = 0
        · apply LexKey.better_of_tier_lt
          rw [genKeyW_tier, genKeyW_tier, hc]
          simp only [GenCopy.swap_x]
          rw [genTierU_z_one_two (by omega) (by omega), genTierU_z_zero hi0]
          omega
        · apply LexKey.better_of_score_gt
          · rw [genKeyW_tier, genKeyW_tier, hc]
            simp only [GenCopy.swap_x]
            rw [genTierU_z_one_two (by omega) (by omega), genTierU_z_one_two (by omega) hi2]
          · rw [genKeyW_score, genKeyW_score, hc, hf'e]
            simp only [GenCopy.swap_x, hseW]
            have h12 : i.1 = 1 ∨ i.1 = 2 := by omega
            rcases h12 with h1 | h2
            · rw [hszW.2.1 h1]; simp only [MaxCGSMTIInstance.swap_prefU,
                MaxCGSMTIInstance.swap_deltaU]; linarith
            · rw [hszW.2.2.1 h2]; simp only [MaxCGSMTIInstance.swap_prefU,
                MaxCGSMTIInstance.swap_gammaU]; linarith
    · by_cases hi3 : i.1 ≤ t + 3
      · refine ⟨⟨e, .x i, hval_e⟩, rfl, ?_, ?_⟩
        · apply LexKey.better_of_score_gt (by simp [hc])
          rw [genKeyU_score, genKeyU_score, hc, hf'e,
            (genScoreU_x_eq I s t e).2.2.2.1 (by omega) hi3, hsx.2.2.2.1 (by omega) hi3]
          linarith
        · apply LexKey.better_of_score_gt (by simp [hc])
          rw [genKeyW_score, genKeyW_score, hc, hf'e]
          simp only [GenCopy.swap_x]
          rw [(genScoreU_z_eq I.swap t s e).2.2.2.1 (by omega) hi3, hszW.2.2.2.1 (by omega) hi3]
          simp only [MaxCGSMTIInstance.swap_prefU]; linarith
      · let c4 : Fin (t + 7) := ⟨t + 4, by omega⟩
        refine ⟨⟨e, .x c4, hval_e⟩, rfl, ?_, ?_⟩
        · have hse : genScoreU I s t e (.x c4) = I.prefU e - I.gammaU e :=
            (genScoreU_x_eq I s t e).2.2.2.2.1 rfl
          by_cases hi6 : i.1 = t + 6
          · apply LexKey.better_of_tier_lt
            rw [genKeyU_tier, genKeyU_tier, hc, genTierU_x_t4_t5 (by dsimp [c4]; omega)
              (by dsimp [c4]; omega), genTierU_x_t6 hi6]; omega
          · apply LexKey.better_of_score_gt
            · rw [genKeyU_tier, genKeyU_tier, hc, genTierU_x_t4_t5 (by dsimp [c4]; omega)
                (by dsimp [c4]; omega), genTierU_x_t4_t5 (by omega) (by omega)]
            · rw [genKeyU_score, genKeyU_score, hc, hf'e, hse]
              have h45 : i.1 = t + 4 ∨ i.1 = t + 5 := by omega
              rcases h45 with h4 | h5
              · rw [hsx.2.2.2.2.1 h4]; linarith
              · rw [hsx.2.2.2.2.2.1 h5]; linarith
        · have hseW : genScoreU I.swap t s e (.z c4) = I.prefW e - I.deltaW e := by
            simpa using (genScoreU_z_eq I.swap t s e (j := c4)).2.2.2.2.1 rfl
          have ht_eq : genTierU t s (.z c4) = genTierU t s (.z i) := by
            rw [genTierU_z_ge_s4 (by dsimp [c4]; omega), genTierU_z_ge_s4 (by omega)]
          by_cases hi6 : i.1 = t + 6
          · apply LexKey.better_of_score_ge_of_tieCopy_lt
            · rw [genKeyW_tier, genKeyW_tier, hc]; exact ht_eq
            · rw [genKeyW_score, genKeyW_score, hc, hf'e]
              simp only [GenCopy.swap_x, hseW, hszW.2.2.2.2.2.2 hi6, MaxCGSMTIInstance.swap_prefU]
              linarith
            · rw [genKeyW_tieCopy, genKeyW_tieCopy, hc]
              simp only [GenCopy.swap_x, (genTieCopyU_z_eq t s (j := c4)).2.2.1 rfl,
                (genTieCopyU_z_eq t s (j := i)).2.2.2.2 hi6]; omega
          · apply LexKey.better_of_score_gt
            · rw [genKeyW_tier, genKeyW_tier, hc]; exact ht_eq
            · rw [genKeyW_score, genKeyW_score, hc, hf'e]
              simp only [GenCopy.swap_x, hseW]
              have h45 : i.1 = t + 4 ∨ i.1 = t + 5 := by omega
              rcases h45 with h4 | h5
              · rw [hszW.2.2.2.2.1 h4]; simp only [MaxCGSMTIInstance.swap_prefU,
                  MaxCGSMTIInstance.swap_deltaU]; linarith
              · rw [hszW.2.2.2.2.2.1 h5]; simp only [MaxCGSMTIInstance.swap_prefU,
                  MaxCGSMTIInstance.swap_gammaU]; linarith
  | z j =>
    rw [hc] at hval_e; have hj := j.2
    have hsz := genScoreU_z_eq I s t f (j := j)
    have hsxW := genScoreU_x_eq I.swap t s f (i := j)
    by_cases hj2 : j.1 ≤ 2
    · let c2 : Fin (s + 7) := ⟨2, by omega⟩
      refine ⟨⟨e, .z c2, hval_e⟩, rfl, ?_, ?_⟩
      · have hse : genScoreU I s t e (.z c2) = I.prefU e - I.gammaU e :=
          (genScoreU_z_eq I s t e).2.2.1 rfl
        by_cases hj0 : j.1 = 0
        · apply LexKey.better_of_tier_lt
          rw [genKeyU_tier, genKeyU_tier, hc, genTierU_z_one_two (by dsimp [c2]; omega)
            (by dsimp [c2]; omega), genTierU_z_zero hj0]; omega
        · apply LexKey.better_of_score_gt
          · rw [genKeyU_tier, genKeyU_tier, hc, genTierU_z_one_two (by dsimp [c2]; omega)
              (by dsimp [c2]; omega), genTierU_z_one_two (by omega) hj2]
          · rw [genKeyU_score, genKeyU_score, hc, hf'e, hse]
            have h12 : j.1 = 1 ∨ j.1 = 2 := by omega
            rcases h12 with h1 | h2
            · rw [hsz.2.1 h1]; linarith
            · rw [hsz.2.2.1 h2]; linarith
      · have hseW : genScoreU I.swap t s e (.x c2) = I.prefW e - I.deltaW e := by
          simpa using (genScoreU_x_eq I.swap t s e (i := c2)).2.2.1 rfl
        have ht_eq : genTierU t s (.x c2) = genTierU t s (.x j) := by
          rw [genTierU_x_le_two (by dsimp [c2]; omega), genTierU_x_le_two hj2]
        by_cases hj0 : j.1 = 0
        · apply LexKey.better_of_score_ge_of_tieCopy_lt
          · rw [genKeyW_tier, genKeyW_tier, hc]; exact ht_eq
          · rw [genKeyW_score, genKeyW_score, hc, hf'e]
            simp only [GenCopy.swap_z, hseW, hsxW.1 hj0, MaxCGSMTIInstance.swap_prefU]; linarith
          · rw [genKeyW_tieCopy, genKeyW_tieCopy, hc]
            simp only [GenCopy.swap_z, (genTieCopyU_x_eq t s (i := c2)).2.2.1 rfl,
              (genTieCopyU_x_eq t s (i := j)).1 hj0]; omega
        · apply LexKey.better_of_score_gt
          · rw [genKeyW_tier, genKeyW_tier, hc]; exact ht_eq
          · rw [genKeyW_score, genKeyW_score, hc, hf'e]
            simp only [GenCopy.swap_z, hseW]
            have h12 : j.1 = 1 ∨ j.1 = 2 := by omega
            rcases h12 with h1 | h2
            · rw [hsxW.2.1 h1]; simp only [MaxCGSMTIInstance.swap_prefU,
                MaxCGSMTIInstance.swap_gammaU]; linarith
            · rw [hsxW.2.2.1 h2]; simp only [MaxCGSMTIInstance.swap_prefU,
                MaxCGSMTIInstance.swap_deltaU]; linarith
    · by_cases hj3 : j.1 ≤ s + 3
      · refine ⟨⟨e, .z j, hval_e⟩, rfl, ?_, ?_⟩
        · apply LexKey.better_of_score_gt (by simp [hc])
          rw [genKeyU_score, genKeyU_score, hc, hf'e,
            (genScoreU_z_eq I s t e).2.2.2.1 (by omega) hj3, hsz.2.2.2.1 (by omega) hj3]
          linarith
        · apply LexKey.better_of_score_gt (by simp [hc])
          rw [genKeyW_score, genKeyW_score, hc, hf'e]
          simp only [GenCopy.swap_z]
          rw [(genScoreU_x_eq I.swap t s e).2.2.2.1 (by omega) hj3, hsxW.2.2.2.1 (by omega) hj3]
          simp only [MaxCGSMTIInstance.swap_prefU]; linarith
      · let c5 : Fin (s + 7) := ⟨s + 5, by omega⟩
        refine ⟨⟨e, .z c5, hval_e⟩, rfl, ?_, ?_⟩
        · have hse : genScoreU I s t e (.z c5) = I.prefU e - I.gammaU e :=
            (genScoreU_z_eq I s t e).2.2.2.2.2.1 rfl
          have ht_eq : genTierU s t (.z c5) = genTierU s t (.z j) := by
            rw [genTierU_z_ge_s4 (by dsimp [c5]; omega), genTierU_z_ge_s4 (by omega)]
          by_cases hj6 : j.1 = s + 6
          · apply LexKey.better_of_score_ge_of_tieCopy_lt
            · rw [genKeyU_tier, genKeyU_tier, hc]; exact ht_eq
            · rw [genKeyU_score, genKeyU_score, hc, hf'e, hse, hsz.2.2.2.2.2.2 hj6]; linarith
            · rw [genKeyU_tieCopy, genKeyU_tieCopy, hc,
                (genTieCopyU_z_eq s t (j := c5)).2.2.2.1 rfl,
                (genTieCopyU_z_eq s t (j := j)).2.2.2.2 hj6]; omega
          · apply LexKey.better_of_score_gt
            · rw [genKeyU_tier, genKeyU_tier, hc]; exact ht_eq
            · rw [genKeyU_score, genKeyU_score, hc, hf'e, hse]
              have h45 : j.1 = s + 4 ∨ j.1 = s + 5 := by omega
              rcases h45 with h4 | h5
              · rw [hsz.2.2.2.2.1 h4]; linarith
              · rw [hsz.2.2.2.2.2.1 h5]; linarith
        · have hseW : genScoreU I.swap t s e (.x c5) = I.prefW e - I.deltaW e := by
            simpa using (genScoreU_x_eq I.swap t s e (i := c5)).2.2.2.2.2.1 rfl
          by_cases hj6 : j.1 = s + 6
          · apply LexKey.better_of_tier_lt
            rw [genKeyW_tier, genKeyW_tier, hc]
            simp only [GenCopy.swap_z, genTierU_x_t4_t5 (show s + 4 ≤ c5.1 by dsimp [c5]; omega)
              (by dsimp [c5]; omega), genTierU_x_t6 hj6]; omega
          · apply LexKey.better_of_score_gt
            · rw [genKeyW_tier, genKeyW_tier, hc]
              simp only [GenCopy.swap_z, genTierU_x_t4_t5 (show s + 4 ≤ c5.1 by dsimp [c5]; omega)
                (by dsimp [c5]; omega), genTierU_x_t4_t5 (show s + 4 ≤ j.1 by omega) (by omega)]
            · rw [genKeyW_score, genKeyW_score, hc, hf'e]
              simp only [GenCopy.swap_z, hseW]
              have h45 : j.1 = s + 4 ∨ j.1 = s + 5 := by omega
              rcases h45 with h4 | h5
              · rw [hsxW.2.2.2.2.1 h4]; simp only [MaxCGSMTIInstance.swap_prefU,
                  MaxCGSMTIInstance.swap_gammaU]; linarith
              · rw [hsxW.2.2.2.2.2.1 h5]; simp only [MaxCGSMTIInstance.swap_prefU,
                  MaxCGSMTIInstance.swap_deltaU]; linarith

/-- Parallel-edge blocking lemma (`f = g` in Claims 5 and 8): if `e` and `f` share both endpoints,
have equal `critWeight`, and satisfy the $\gamma/\delta$ blocking inequalities, then for ANY valid
copy `f'` of `f`, there exists a valid copy `cand` of `e` strictly beating `f'` on both sides. -/
theorem exists_genCopy_blocking_parallel {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f : E} (f' : ExtEdgeGen I s t)
    (hf'e : f'.edge = f)
    (hfl : I.graph.left f = I.graph.left e) (hgr : I.graph.right f = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f)
    (hineq : (I.gammaU e ≤ I.prefU e - I.prefU f ∧ I.deltaW e ≤ I.prefW e - I.prefW f) ∨
             (I.deltaU e ≤ I.prefU e - I.prefU f ∧ I.gammaW e ≤ I.prefW e - I.prefW f)) :
    ∃ cand : ExtEdgeGen I s t, cand.edge = e ∧
      genBetterU I s t cand f' ∧ genBetterW I s t cand f' := by
  rcases hineq with ⟨hUγ, hWδ⟩ | ⟨hUδ, hWγ⟩
  · exact exists_genCopy_blocking_parallel_aux I s t f' hf'e hfl hgr hcrit hUγ hWδ
  · rcases exists_genCopy_blocking_parallel_aux I.swap t s f'.swap hf'e hgr hfl
      (by simpa [MaxCGSMTIInstance.swap_critWeight] using hcrit) hWγ hUδ with
      ⟨cand, hce, hbU, hbW⟩
    let cand' : ExtEdgeGen I s t := cand.swap
    have hcs : cand'.swap = cand := ExtEdgeGen.swap_swap cand
    exact ⟨cand', hce,
      (genBetterU_iff_swap I s t cand' f').mpr (by rw [hcs]; exact hbW),
      (genBetterW_iff_swap I s t cand' f').mpr (by rw [hcs]; exact hbU)⟩

/-! ### 2. Distinct-Edge Blocking Lemma (`f ≠ g` in Claims 5 and 8) -/

/-- Helper: if `f` has no `x`/`y` copies, any Tier `t + 2` copy `cand` with `score ≥ prefU f` and
`tieCopy < 4` strictly beats every valid copy `f'` of `f` on $U$. -/
private theorem genBetterU_tier_t2_of_no_x {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {f : E} (cand f' : ExtEdgeGen I s t)
    (hf'e : f'.edge = f) (hnoX : ¬ (f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW))
    (htier : genTierU s t cand.copy = t + 2)
    (hscore : I.prefU f ≤ genScoreU I s t cand.edge cand.copy)
    (htie : genTieCopyU s t cand.copy < 4) :
    genBetterU I s t cand f' := by
  have hγf := I.gammaU_pos f; have hδf := I.deltaU_pos f
  have hval := f'.valid
  cases hc : f'.copy with
  | a | b0 | b1 | c =>
    apply LexKey.better_of_tier_lt
    rw [genKeyU_tier, genKeyU_tier, htier, hc]; simp; omega
  | x i => rw [hc, hf'e] at hval; exact absurd hval hnoX
  | y0 | y1 => rw [hc, hf'e] at hval; exact absurd ⟨hval.1, hval.2.2⟩ hnoX
  | z j =>
    have hj := j.2
    by_cases hj3 : j.1 ≤ s + 3
    · apply LexKey.better_of_tier_lt
      rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_z]; split_ifs <;> omega
    · by_cases hj6 : j.1 = s + 6
      · apply LexKey.better_of_score_ge_of_tieCopy_lt
        · rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_z_ge_s4 (by omega)]
        · rw [genKeyU_score, genKeyU_score, hc, hf'e, (genScoreU_z_eq I s t f).2.2.2.2.2.2 hj6]
          exact hscore
        · rw [genKeyU_tieCopy, genKeyU_tieCopy, hc, (genTieCopyU_z_eq s t).2.2.2.2 hj6]
          exact htie
      · apply LexKey.better_of_score_gt
        · rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_z_ge_s4 (by omega)]
        · rw [genKeyU_score, genKeyU_score, hc, hf'e]
          have h45 : j.1 = s + 4 ∨ j.1 = s + 5 := by omega
          rcases h45 with h4 | h5
          · rw [(genScoreU_z_eq I s t f).2.2.2.2.1 h4]; linarith
          · rw [(genScoreU_z_eq I s t f).2.2.2.2.2.1 h5]; linarith

/-- Helper: any Tier `0` copy `cand` with `score ≥ prefU f` and `tieCopy < 2` strictly beats every
valid copy `f'` of `f` on $U$. -/
private theorem genBetterU_tier_0 {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {f : E} (cand f' : ExtEdgeGen I s t)
    (hf'e : f'.edge = f)
    (htier : genTierU s t cand.copy = 0)
    (hscore : I.prefU f ≤ genScoreU I s t cand.edge cand.copy)
    (htie : genTieCopyU s t cand.copy < 2) :
    genBetterU I s t cand f' := by
  have hγf := I.gammaU_pos f; have hδf := I.deltaU_pos f
  cases hc : f'.copy with
  | a | b0 | b1 | c | y0 | y1 =>
    apply LexKey.better_of_tier_lt
    rw [genKeyU_tier, genKeyU_tier, htier, hc]; simp
  | z j =>
    apply LexKey.better_of_tier_lt
    rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_z]; split_ifs <;> omega
  | x i =>
    by_cases hi0 : i.1 = 0
    · apply LexKey.better_of_score_ge_of_tieCopy_lt
      · rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_x_le_two (by omega)]
      · rw [genKeyU_score, genKeyU_score, hc, hf'e, (genScoreU_x_eq I s t f).1 hi0]; exact hscore
      · rw [genKeyU_tieCopy, genKeyU_tieCopy, hc, (genTieCopyU_x_eq s t).1 hi0]; exact htie
    · by_cases hi2 : i.1 ≤ 2
      · apply LexKey.better_of_score_gt
        · rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_x_le_two hi2]
        · rw [genKeyU_score, genKeyU_score, hc, hf'e]
          have h12 : i.1 = 1 ∨ i.1 = 2 := by omega
          rcases h12 with h1 | h2
          · rw [(genScoreU_x_eq I s t f).2.1 h1]; linarith
          · rw [(genScoreU_x_eq I s t f).2.2.1 h2]; linarith
      · apply LexKey.better_of_tier_lt
        rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_x]; split_ifs <;> omega

/-- Helper: if `f` is not effectively critical, any Tier `t + s + 4` copy `cand` with
`score ≥ prefU f` and `tieCopy < 6` strictly beats every valid copy `f'` of `f` on $U$. -/
private theorem genBetterU_tier_ts4_of_nonCrit {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {f : E} (cand f' : ExtEdgeGen I s t)
    (hf'e : f'.edge = f) (hne : ¬ I.IsEffCritEdge f)
    (htier : genTierU s t cand.copy = t + s + 4)
    (hscore : I.prefU f ≤ genScoreU I s t cand.edge cand.copy)
    (htie : genTieCopyU s t cand.copy < 6) :
    genBetterU I s t cand f' := by
  have hγf := I.gammaU_pos f; have hδf := I.deltaU_pos f
  rcases GenCopy.not_effCrit_copy_cases (hf'e ▸ f'.valid) hne with hc | hc | hc | hc
  · apply LexKey.better_of_score_ge_of_tieCopy_lt
    · rw [genKeyU_tier, genKeyU_tier, htier, hc]; rfl
    · rw [genKeyU_score, genKeyU_score, hc, hf'e]; exact hscore
    · rw [genKeyU_tieCopy, genKeyU_tieCopy, hc]; exact htie
  · apply LexKey.better_of_score_gt
    · rw [genKeyU_tier, genKeyU_tier, htier, hc]; rfl
    · rw [genKeyU_score, genKeyU_score, hc, hf'e]
      change I.prefU f - I.gammaU f < genScoreU I s t cand.edge cand.copy
      linarith
  · apply LexKey.better_of_score_gt
    · rw [genKeyU_tier, genKeyU_tier, htier, hc]; rfl
    · rw [genKeyU_score, genKeyU_score, hc, hf'e]
      change I.prefU f - I.deltaU f < genScoreU I s t cand.edge cand.copy
      linarith
  · apply LexKey.better_of_tier_lt
    rw [genKeyU_tier, genKeyU_tier, htier, hc, genTierU_c]; omega

/-- Helper for `exists_genCopy_blocking_pair` in the `(γU, δW)` branch. -/
private theorem exists_genCopy_blocking_pair_aux {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f g : E}
    (f' g' : ExtEdgeGen I s t) (hf'e : f'.edge = f) (hg'e : g'.edge = g)
    (hfl : I.graph.left f = I.graph.left e) (hgr : I.graph.right g = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f + I.critWeight g)
    (hUγ : I.gammaU e ≤ I.prefU e - I.prefU f)
    (hWδ : I.deltaW e ≤ I.prefW e - I.prefW g) :
    ∃ cand : ExtEdgeGen I s t, cand.edge = e ∧
      genBetterU I s t cand f' ∧ genBetterW I s t cand g' := by
  classical
  by_cases hfc : I.IsEffCritEdge f <;> by_cases hgc : I.IsEffCritEdge g
  · -- Both `f` and `g` effectively critical ⇒ use `y0(e)`.
    have hwf_pos : 1 ≤ I.critWeight f := (MaxCGSMTIInstance.critWeight_pos_iff I f).mpr hfc
    have hwg_pos : 1 ≤ I.critWeight g := (MaxCGSMTIInstance.critWeight_pos_iff I g).mpr hgc
    have hwe_le : I.critWeight e ≤ 2 := MaxCGSMTIInstance.critWeight_le_two I e
    have hwf1 : I.critWeight f = 1 := by omega
    have hwg1 : I.critWeight g = 1 := by omega
    have hwe2 : I.critWeight e = 2 := by omega
    have he_all : e ∈ I.critEdge ∧ I.graph.left e ∈ I.critU ∧ I.graph.right e ∈ I.critW :=
      I.critWeight_eq_two_iff.mp hwe2
    have hnoXf : ¬ (f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW) := by
      rintro ⟨hfE, hfw⟩
      have : I.critWeight f = 2 :=
        I.critWeight_eq_two_iff.mpr ⟨hfE, hfl.symm ▸ he_all.2.1, hfw⟩
      omega
    have hnoZg : ¬ (g ∈ I.critEdge ∧ I.graph.left g ∈ I.critU) := by
      rintro ⟨hgE, hgu⟩
      have : I.critWeight g = 2 :=
        I.critWeight_eq_two_iff.mpr ⟨hgE, hgu, hgr.symm ▸ he_all.2.2⟩
      omega
    refine ⟨⟨e, .y0, he_all⟩, rfl, ?_, ?_⟩
    · exact genBetterU_tier_t2_of_no_x ⟨e, .y0, he_all⟩ f' hf'e hnoXf
        (by simp) (by simp only [genScoreU_y0]; linarith) (by simp)
    · rw [genBetterW_iff_swap]
      exact genBetterU_tier_t2_of_no_x (⟨e, .y0, he_all⟩ : ExtEdgeGen I s t).swap g'.swap hg'e
        (by simpa using hnoZg) (by simp)
        (by simp only [ExtEdgeGen.swap_copy, ExtEdgeGen.swap_edge, GenCopy.swap_y0, genScoreU_y1,
              MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
        (by simp)
  · -- `f` eff-crit, `g` not eff-crit.
    have hwg0 : I.critWeight g = 0 := (I.critWeight_eq_zero_iff g).mpr hgc
    have hwef : I.critWeight e = I.critWeight f := by omega
    have hec : I.IsEffCritEdge e :=
      (MaxCGSMTIInstance.critWeight_pos_iff I e).mp (by
        rw [hwef]; exact (MaxCGSMTIInstance.critWeight_pos_iff I f).mpr hfc)
    have hhe : e ∈ I.critEdge := (I.isEffCritEdge_iff.mp hec).1
    have hhf : f ∈ I.critEdge := (I.isEffCritEdge_iff.mp hfc).1
    have hng_swap : ¬ I.swap.IsEffCritEdge g := (I.swap_isEffCritEdge_iff g).not.mpr hgc
    by_cases hwe : I.graph.right e ∈ I.critW
    · let c1 : Fin (t + 7) := ⟨1, by omega⟩
      have hc1 : c1.1 = 1 := rfl
      refine ⟨⟨e, .x c1, ⟨hhe, hwe⟩⟩, rfl, ?_, ?_⟩
      · exact genBetterU_tier_0 ⟨e, .x c1, ⟨hhe, hwe⟩⟩ f' hf'e
          (genTierU_x_le_two (by omega))
          (by rw [(genScoreU_x_eq I s t e).2.1 hc1]; linarith)
          (by rw [(genTieCopyU_x_eq s t).2.1 hc1]; omega)
      · rw [genBetterW_iff_swap]
        exact genBetterU_tier_ts4_of_nonCrit
          (⟨e, .x c1, ⟨hhe, hwe⟩⟩ : ExtEdgeGen I s t).swap g'.swap hg'e hng_swap
          (by simpa using
            genTierU_z_one_two (s := t) (t := s) (j := c1) (by omega) (by omega))
          (by simp only [ExtEdgeGen.swap_copy, ExtEdgeGen.swap_edge, GenCopy.swap_x]
              rw [(genScoreU_z_eq I.swap t s e).2.1 hc1]
              simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
          (by simp only [ExtEdgeGen.swap_copy, GenCopy.swap_x]
              rw [(genTieCopyU_z_eq t s).1 hc1]; omega)
    · have hue : I.graph.left e ∈ I.critU := by
        rcases (I.isEffCritEdge_iff.mp hec).2 with h | h
        · exact h
        · exact absurd h hwe
      have hnoXf : ¬ (f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW) := by
        rintro ⟨_, hfw⟩
        simp only [MaxCGSMTIInstance.critWeight_eq_ite, hhe, hhf, hfl, hue, hwe, hfw,
          ↓reduceIte] at hwef
        omega
      let c5 : Fin (s + 7) := ⟨s + 5, by omega⟩
      have hc5 : c5.1 = s + 5 := rfl
      refine ⟨⟨e, .z c5, ⟨hhe, hue⟩⟩, rfl, ?_, ?_⟩
      · exact genBetterU_tier_t2_of_no_x ⟨e, .z c5, ⟨hhe, hue⟩⟩ f' hf'e hnoXf
          (genTierU_z_ge_s4 (by omega))
          (by rw [(genScoreU_z_eq I s t e).2.2.2.2.2.1 hc5]; linarith)
          (by rw [(genTieCopyU_z_eq s t).2.2.2.1 hc5]; omega)
      · rw [genBetterW_iff_swap]
        exact genBetterU_tier_ts4_of_nonCrit
          (⟨e, .z c5, ⟨hhe, hue⟩⟩ : ExtEdgeGen I s t).swap g'.swap hg'e hng_swap
          (by simpa using
            genTierU_x_t4_t5 (s := t) (t := s) (i := c5) (by omega) (by omega))
          (by simp only [ExtEdgeGen.swap_copy, ExtEdgeGen.swap_edge, GenCopy.swap_z]
              rw [(genScoreU_x_eq I.swap t s e).2.2.2.2.2.1 rfl]
              simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
          (by simp only [ExtEdgeGen.swap_copy, GenCopy.swap_z]
              rw [(genTieCopyU_x_eq t s).2.2.2.2 rfl]; omega)
  · -- `f` not eff-crit, `g` eff-crit.
    have hwf0 : I.critWeight f = 0 := (I.critWeight_eq_zero_iff f).mpr hfc
    have hweg : I.critWeight e = I.critWeight g := by omega
    have hec : I.IsEffCritEdge e :=
      (MaxCGSMTIInstance.critWeight_pos_iff I e).mp (by
        rw [hweg]; exact (MaxCGSMTIInstance.critWeight_pos_iff I g).mpr hgc)
    have hhe : e ∈ I.critEdge := (I.isEffCritEdge_iff.mp hec).1
    have hhg : g ∈ I.critEdge := (I.isEffCritEdge_iff.mp hgc).1
    by_cases hue : I.graph.left e ∈ I.critU
    · let c2 : Fin (s + 7) := ⟨2, by omega⟩
      have hc2 : c2.1 = 2 := rfl
      refine ⟨⟨e, .z c2, ⟨hhe, hue⟩⟩, rfl, ?_, ?_⟩
      · exact genBetterU_tier_ts4_of_nonCrit ⟨e, .z c2, ⟨hhe, hue⟩⟩ f' hf'e hfc
          (genTierU_z_one_two (by omega) (by omega))
          (by rw [(genScoreU_z_eq I s t e).2.2.1 hc2]; linarith)
          (by rw [(genTieCopyU_z_eq s t).2.1 hc2]; omega)
      · rw [genBetterW_iff_swap]
        exact genBetterU_tier_0
          (⟨e, .z c2, ⟨hhe, hue⟩⟩ : ExtEdgeGen I s t).swap g'.swap hg'e
          (by simpa using
            genTierU_x_le_two (s := t) (t := s) (i := c2) (by omega))
          (by simp only [ExtEdgeGen.swap_copy, ExtEdgeGen.swap_edge, GenCopy.swap_z]
              rw [(genScoreU_x_eq I.swap t s e).2.2.1 hc2]
              simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
          (by simp only [ExtEdgeGen.swap_copy, GenCopy.swap_z]
              rw [(genTieCopyU_x_eq t s).2.2.1 hc2]; omega)
    · have hwe : I.graph.right e ∈ I.critW := by
        rcases (I.isEffCritEdge_iff.mp hec).2 with h | h
        · exact absurd h hue
        · exact h
      have hnoZg : ¬ (g ∈ I.critEdge ∧ I.graph.left g ∈ I.critU) := by
        rintro ⟨_, hgu⟩
        simp only [MaxCGSMTIInstance.critWeight_eq_ite, hhe, hhg, hgr, hue, hwe, hgu,
          ↓reduceIte] at hweg
        omega
      let c4 : Fin (t + 7) := ⟨t + 4, by omega⟩
      refine ⟨⟨e, .x c4, ⟨hhe, hwe⟩⟩, rfl, ?_, ?_⟩
      · exact genBetterU_tier_ts4_of_nonCrit ⟨e, .x c4, ⟨hhe, hwe⟩⟩ f' hf'e hfc
          (genTierU_x_t4_t5 (by dsimp [c4]; omega) (by dsimp [c4]; omega))
          (by rw [(genScoreU_x_eq I s t e).2.2.2.2.1 rfl]; linarith)
          (by rw [(genTieCopyU_x_eq s t).2.2.2.1 rfl]; omega)
      · rw [genBetterW_iff_swap]
        exact genBetterU_tier_t2_of_no_x
          (⟨e, .x c4, ⟨hhe, hwe⟩⟩ : ExtEdgeGen I s t).swap g'.swap hg'e
          (by simpa using hnoZg)
          (by simpa using
            genTierU_z_ge_s4 (s := t) (t := s) (j := c4) (by dsimp [c4]; omega))
          (by simp only [ExtEdgeGen.swap_copy, ExtEdgeGen.swap_edge, GenCopy.swap_x]
              rw [(genScoreU_z_eq I.swap t s e).2.2.2.2.1 rfl]
              simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
          (by simp only [ExtEdgeGen.swap_copy, GenCopy.swap_x]
              rw [(genTieCopyU_z_eq t s).2.2.1 rfl]; omega)
  · -- Neither `f` nor `g` eff-crit ⇒ use `b0(e)`.
    have hng_swap : ¬ I.swap.IsEffCritEdge g := (I.swap_isEffCritEdge_iff g).not.mpr hgc
    refine ⟨⟨e, .b0, trivial⟩, rfl, ?_, ?_⟩
    · exact genBetterU_tier_ts4_of_nonCrit ⟨e, .b0, trivial⟩ f' hf'e hfc
        (by simp) (by simp only [genScoreU_b0]; linarith) (by simp)
    · rw [genBetterW_iff_swap]
      exact genBetterU_tier_ts4_of_nonCrit
        (⟨e, .b0, trivial⟩ : ExtEdgeGen I s t).swap g'.swap hg'e hng_swap
        (by simp)
        (by simp only [ExtEdgeGen.swap_copy, ExtEdgeGen.swap_edge, GenCopy.swap_b0, genScoreU_b1,
              MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU]; linarith)
        (by simp)

/-- Two-edge blocking lemma (`f ≠ g` in Claims 5 and 8): if `e = (u, w)`, `f = (u, w')`,
`g = (u', w)` satisfy `critWeight e = critWeight f + critWeight g` and the $\gamma/\delta$
blocking inequalities, then for ANY valid copies `f'` of `f` and `g'` of `g`, there exists a valid
copy `cand` of `e` strictly beating `f'` on $U$ and `g'` on $W$. -/
theorem exists_genCopy_blocking_pair {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f g : E}
    (f' g' : ExtEdgeGen I s t) (hf'e : f'.edge = f) (hg'e : g'.edge = g)
    (hfl : I.graph.left f = I.graph.left e) (hgr : I.graph.right g = I.graph.right e)
    (hcrit : I.critWeight e = I.critWeight f + I.critWeight g)
    (hineq : (I.gammaU e ≤ I.prefU e - I.prefU f ∧ I.deltaW e ≤ I.prefW e - I.prefW g) ∨
             (I.deltaU e ≤ I.prefU e - I.prefU f ∧ I.gammaW e ≤ I.prefW e - I.prefW g)) :
    ∃ cand : ExtEdgeGen I s t, cand.edge = e ∧
      genBetterU I s t cand f' ∧ genBetterW I s t cand g' := by
  rcases hineq with ⟨hUγ, hWδ⟩ | ⟨hUδ, hWγ⟩
  · exact exists_genCopy_blocking_pair_aux I s t f' g' hf'e hg'e hfl hgr hcrit hUγ hWδ
  · rcases exists_genCopy_blocking_pair_aux I.swap t s g'.swap f'.swap hg'e hf'e hgr hfl
      (by simpa [MaxCGSMTIInstance.swap_critWeight, add_comm] using hcrit) hWγ hUδ with
      ⟨cand, hce, hbU, hbW⟩
    let cand' : ExtEdgeGen I s t := cand.swap
    have hcs : cand'.swap = cand := ExtEdgeGen.swap_swap cand
    exact ⟨cand', hce,
      (genBetterU_iff_swap I s t cand' f').mpr (by rw [hcs]; exact hbW),
      (genBetterW_iff_swap I s t cand' g').mpr (by rw [hcs]; exact hbU)⟩

/-! ### 3. Unified 3/2-Approximation Blocking Lemma (Claims 6 and 9) -/

/-- If `e'` beats `bestExtEdgeU f` where `bestCopyU f = x 0`, then `e'.copy ∈ {x 0, x 1, x 2}`. -/
private theorem copy_of_genBetterU_x0 {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {e' : ExtEdgeGen I s t} {f : E}
    (hf : f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW)
    (hbet : genBetterU I s t e' (bestExtEdgeU I s t f)) :
    e'.copy = .x ⟨0, by omega⟩ ∨ e'.copy = .x ⟨1, by omega⟩ ∨ e'.copy = .x ⟨2, by omega⟩ := by
  have htier := LexKey.tier_le_of_better hbet
  rw [genKeyU_tier, genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_x0 hf,
    genTierU_x_le_two (by simp)] at htier
  cases hc : e'.copy with
  | a | b0 | b1 | c | y0 | y1 => simp [hc] at htier
  | z j => rw [hc, genTierU_z] at htier; split_ifs at htier <;> omega
  | x i =>
    rw [hc, genTierU_x] at htier
    have hi : i.1 ≤ 2 := by split_ifs at htier <;> omega
    match i with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- If `e'` beats `bestExtEdgeU f` where `bestCopyU f = z (s + 6)`, then `genTierU e' ≤ t + 2`. -/
private theorem tier_le_t2_of_genBetterU_zs6 {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {e' : ExtEdgeGen I s t} {f : E}
    (hf1 : ¬ (f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW))
    (hf2 : f ∈ I.critEdge ∧ I.graph.left f ∈ I.critU)
    (hbet : genBetterU I s t e' (bestExtEdgeU I s t f)) :
    genTierU s t e'.copy ≤ t + 2 := by
  have htier := LexKey.tier_le_of_better hbet
  rw [genKeyU_tier, genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_zs6 hf1 hf2,
    genTierU_z_ge_s4 (by dsimp; omega)] at htier
  exact htier

/-- If `e'` beats `bestExtEdgeU f` where `¬ IsEffCritEdge f`, then `genTierU e' ≤ t + s + 4`. -/
private theorem tier_le_ts4_of_genBetterU_a {U W E : Type*} [Fintype E]
    {I : MaxCGSMTIInstance U W E} {s t : ℕ} {e' : ExtEdgeGen I s t} {f : E}
    (hne : ¬ I.IsEffCritEdge f)
    (hbet : genBetterU I s t e' (bestExtEdgeU I s t f)) :
    genTierU s t e'.copy ≤ t + s + 4 := by
  have htier := LexKey.tier_le_of_better hbet
  rw [genKeyU_tier, genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_a hne] at htier
  exact htier

/-- Helper for `gen_three_halves_blocking` when `f` is effectively critical and `g` is not. -/
private theorem gen_three_halves_blocking_fg {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f g : E}
    (e' : ExtEdgeGen I s t) (he' : e'.edge = e)
    (hfl : I.graph.left f = I.graph.left e)
    (hcrit_le : I.critWeight e ≤ I.critWeight f + I.critWeight g)
    (hfc : I.IsEffCritEdge f) (hgc : ¬ I.IsEffCritEdge g)
    (hbetU : genBetterU I s t e' (bestExtEdgeU I s t f))
    (hbetW : genBetterW I s t e' (bestExtEdgeW I s t g)) :
    I.critWeight e = I.critWeight f + I.critWeight g ∧
      ((I.gammaU e ≤ I.prefU e - I.prefU f ∧ I.deltaW e ≤ I.prefW e - I.prefW g) ∨
       (I.deltaU e ≤ I.prefU e - I.prefU f ∧ I.gammaW e ≤ I.prefW e - I.prefW g)) := by
  classical
  have hwg0 : I.critWeight g = 0 := (I.critWeight_eq_zero_iff g).mpr hgc
  have hng_swap : ¬ I.swap.IsEffCritEdge g := (I.swap_isEffCritEdge_iff g).not.mpr hgc
  have htierW : genTierU t s e'.copy.swap ≤ t + s + 4 := by
    have h := tier_le_ts4_of_genBetterU_a hng_swap (by simpa [genBetterW_iff_swap] using hbetW)
    rw [ExtEdgeGen.swap_copy] at h; omega
  have hbg_tier : (genKeyW I s t (bestExtEdgeW I s t g)).tier = s + t + 4 := by
    rw [genKeyW_eq, bestExtEdgeW_swap, genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_a hng_swap]
    rfl
  have hbg_score : (genKeyW I s t (bestExtEdgeW I s t g)).score = I.prefW g :=
    genKeyW_bestExtEdgeW_score I s t g
  have hbf_score : (genKeyU I s t (bestExtEdgeU I s t f)).score = I.prefU f :=
    genKeyU_bestExtEdgeU_score I s t f
  by_cases hfx : f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW
  · have hbf_tier : (genKeyU I s t (bestExtEdgeU I s t f)).tier = 0 := by
      rw [genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_x0 hfx, genTierU_x_le_two (by simp)]
    rcases copy_of_genBetterU_x0 hfx hbetU with hc | hc | hc
    · rw [hc] at htierW; simp only [GenCopy.swap_x] at htierW
      rw [genTierU_z_zero rfl] at htierW; omega
    · have hval := e'.valid; rw [hc, he'] at hval
      have hwef : I.critWeight e = I.critWeight f + I.critWeight g := by
        rw [hwg0, add_zero]
        simp only [MaxCGSMTIInstance.critWeight_eq_ite, hval.1, hval.2, hfx.1, hfx.2, hfl,
          ↓reduceIte]
      refine ⟨hwef, Or.inl ⟨?_, ?_⟩⟩
      · have hs := LexKey.score_ge_of_better hbetU
          (by rw [hbf_tier, genKeyU_tier, hc, genTierU_x_le_two (by simp)])
        rw [hbf_score, genKeyU_score, hc, he', (genScoreU_x_eq I s t e).2.1 rfl] at hs; linarith
      · have hs := LexKey.score_ge_of_better hbetW (by
          rw [hbg_tier, genKeyW_tier, hc]; simp only [GenCopy.swap_x]
          exact genTierU_z_one_two (by simp) (by simp))
        rw [hbg_score, genKeyW_score, hc, he'] at hs
        simp only [GenCopy.swap_x] at hs
        rw [(genScoreU_z_eq I.swap t s e).2.1 rfl] at hs
        simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU] at hs; linarith
    · have hval := e'.valid; rw [hc, he'] at hval
      have hwef : I.critWeight e = I.critWeight f + I.critWeight g := by
        rw [hwg0, add_zero]
        simp only [MaxCGSMTIInstance.critWeight_eq_ite, hval.1, hval.2, hfx.1, hfx.2, hfl,
          ↓reduceIte]
      refine ⟨hwef, Or.inr ⟨?_, ?_⟩⟩
      · have hs := LexKey.score_ge_of_better hbetU
          (by rw [hbf_tier, genKeyU_tier, hc, genTierU_x_le_two (by simp)])
        rw [hbf_score, genKeyU_score, hc, he', (genScoreU_x_eq I s t e).2.2.1 rfl] at hs; linarith
      · have hs := LexKey.score_ge_of_better hbetW (by
          rw [hbg_tier, genKeyW_tier, hc]; simp only [GenCopy.swap_x]
          exact genTierU_z_one_two (by simp) (by simp))
        rw [hbg_score, genKeyW_score, hc, he'] at hs
        simp only [GenCopy.swap_x] at hs
        rw [(genScoreU_z_eq I.swap t s e).2.2.1 rfl] at hs
        simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_gammaU] at hs; linarith
  · have hfz : f ∈ I.critEdge ∧ I.graph.left f ∈ I.critU := by
      rcases I.isEffCritEdge_iff.mp hfc with ⟨hfE, hl | hr⟩
      · exact ⟨hfE, hl⟩
      · exact absurd ⟨hfE, hr⟩ hfx
    have hwf1 : I.critWeight f = 1 := by
      have hnr : I.graph.right f ∉ I.critW := fun hr ↦ hfx ⟨hfz.1, hr⟩
      simp [MaxCGSMTIInstance.critWeight_eq_ite, hfz.1, hfz.2, hnr]
    have htierU : genTierU s t e'.copy ≤ t + 2 := tier_le_t2_of_genBetterU_zs6 hfx hfz hbetU
    have he_crit : e ∈ I.critEdge := by
      have hval := e'.valid; rw [he'] at hval
      cases hc : e'.copy with
      | a | b0 | b1 | c => simp [hc] at htierU; omega
      | x i | z j => rw [hc] at hval; exact hval.1
      | y0 | y1 => rw [hc] at hval; exact hval.1
    have hue : I.graph.left e ∈ I.critU := hfl ▸ hfz.2
    have hwe_not : I.graph.right e ∉ I.critW := by
      intro hwe
      have : I.critWeight e = 2 := I.critWeight_eq_two_iff.mpr ⟨he_crit, hue, hwe⟩
      omega
    have hwe1 : I.critWeight e = I.critWeight f + I.critWeight g := by
      rw [hwf1, hwg0]
      simp [MaxCGSMTIInstance.critWeight_eq_ite, he_crit, hue, hwe_not]
    have hbf_tier : (genKeyU I s t (bestExtEdgeU I s t f)).tier = t + 2 := by
      rw [genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_zs6 hfx hfz,
        genTierU_z_ge_s4 (by dsimp; omega)]
    have hval := e'.valid; rw [he'] at hval
    cases hc : e'.copy with
    | a | b0 | b1 | c => simp [hc] at htierU; omega
    | x i => rw [hc] at hval; exact absurd hval.2 hwe_not
    | y0 | y1 => rw [hc] at hval; exact absurd hval.2.2 hwe_not
    | z j =>
      have hj := j.2
      rw [hc, genTierU_z] at htierU
      rw [hc, GenCopy.swap_z, genTierU_x] at htierW
      have hj_cases : j.1 = s + 4 ∨ j.1 = s + 5 := by split_ifs at htierU htierW <;> omega
      rcases hj_cases with hj4 | hj5
      · refine ⟨hwe1, Or.inr ⟨?_, ?_⟩⟩
        · have hs := LexKey.score_ge_of_better hbetU
            (by rw [hbf_tier, genKeyU_tier, hc, genTierU_z_ge_s4 (by omega)])
          rw [hbf_score, genKeyU_score, hc, he', (genScoreU_z_eq I s t e).2.2.2.2.1 hj4] at hs
          linarith
        · have hs := LexKey.score_ge_of_better hbetW (by
            rw [hbg_tier, genKeyW_tier, hc]; simp only [GenCopy.swap_z]
            exact genTierU_x_t4_t5 (by omega) (by omega))
          rw [hbg_score, genKeyW_score, hc, he'] at hs
          simp only [GenCopy.swap_z] at hs
          rw [(genScoreU_x_eq I.swap t s e).2.2.2.2.1 hj4] at hs
          simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_gammaU] at hs; linarith
      · refine ⟨hwe1, Or.inl ⟨?_, ?_⟩⟩
        · have hs := LexKey.score_ge_of_better hbetU
            (by rw [hbf_tier, genKeyU_tier, hc, genTierU_z_ge_s4 (by omega)])
          rw [hbf_score, genKeyU_score, hc, he', (genScoreU_z_eq I s t e).2.2.2.2.2.1 hj5] at hs
          linarith
        · have hs := LexKey.score_ge_of_better hbetW (by
            rw [hbg_tier, genKeyW_tier, hc]; simp only [GenCopy.swap_z]
            exact genTierU_x_t4_t5 (by omega) (by omega))
          rw [hbg_score, genKeyW_score, hc, he'] at hs
          simp only [GenCopy.swap_z] at hs
          rw [(genScoreU_x_eq I.swap t s e).2.2.2.2.2.1 hj5] at hs
          simp only [MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU] at hs; linarith

/-- Unified 3/2-approximation blocking extraction (`arXiv:2304.02558`, Claims 6 and 9):
given a copy `e'` of `e` beating `bestExtEdgeU f` on $U$ and `bestExtEdgeW g` on $W$, with
`left f = left e`, `right g = right e`, and `critWeight e ≤ critWeight f + critWeight g`, we obtain
exact criticality conservation `critWeight e = critWeight f + critWeight g` and the $\gamma/\delta$
blocking inequalities. -/
theorem gen_three_halves_blocking {U W E : Type*} [Fintype E]
    (I : MaxCGSMTIInstance U W E) (s t : ℕ) {e f g : E}
    (e' : ExtEdgeGen I s t) (he' : e'.edge = e)
    (hfl : I.graph.left f = I.graph.left e) (hgr : I.graph.right g = I.graph.right e)
    (hcrit_le : I.critWeight e ≤ I.critWeight f + I.critWeight g)
    (hbetU : genBetterU I s t e' (bestExtEdgeU I s t f))
    (hbetW : genBetterW I s t e' (bestExtEdgeW I s t g)) :
    I.critWeight e = I.critWeight f + I.critWeight g ∧
      ((I.gammaU e ≤ I.prefU e - I.prefU f ∧ I.deltaW e ≤ I.prefW e - I.prefW g) ∨
       (I.deltaU e ≤ I.prefU e - I.prefU f ∧ I.gammaW e ≤ I.prefW e - I.prefW g)) := by
  classical
  have hbf_score : (genKeyU I s t (bestExtEdgeU I s t f)).score = I.prefU f :=
    genKeyU_bestExtEdgeU_score I s t f
  have hbg_score : (genKeyW I s t (bestExtEdgeW I s t g)).score = I.prefW g :=
    genKeyW_bestExtEdgeW_score I s t g
  by_cases hfc : I.IsEffCritEdge f <;> by_cases hgc : I.IsEffCritEdge g
  · -- Case 1: Both `f` and `g` effectively critical ⇒ `e' ∈ {y0, y1}`.
    have hnoXf : ¬ (f ∈ I.critEdge ∧ I.graph.right f ∈ I.critW) := by
      intro hfx
      have htierW_le : genTierU t s e'.copy.swap ≤ s + 2 := by
        have htierW := LexKey.tier_le_of_better hbetW
        rw [genKeyW_tier] at htierW
        have hgb : (genKeyW I s t (bestExtEdgeW I s t g)).tier ≤ s + 2 := by
          rw [genKeyW_eq, bestExtEdgeW_swap, genKeyU_tier, bestExtEdgeU_copy]
          by_cases hgl : g ∈ I.critEdge ∧ I.graph.left g ∈ I.critU
          · rw [bestCopyU_eq_x0 (I := I.swap) (by simpa using hgl), genTierU_x_le_two (by simp)]
            omega
          · have hgr' : g ∈ I.critEdge ∧ I.graph.right g ∈ I.critW := by
              rcases I.isEffCritEdge_iff.mp hgc with ⟨hgE, hl | hr⟩
              · exact absurd ⟨hgE, hl⟩ hgl
              · exact ⟨hgE, hr⟩
            rw [bestCopyU_eq_zs6 (I := I.swap) (by simpa using hgl) (by simpa using hgr'),
              genTierU_z_ge_s4 (by dsimp; omega)]
        exact htierW.trans hgb
      rcases copy_of_genBetterU_x0 hfx hbetU with hc | hc | hc
      · rw [hc] at htierW_le; simp only [GenCopy.swap_x] at htierW_le
        rw [genTierU_z_zero rfl] at htierW_le; omega
      · rw [hc] at htierW_le; simp only [GenCopy.swap_x] at htierW_le
        rw [genTierU_z_one_two (by simp) (by simp)] at htierW_le; omega
      · rw [hc] at htierW_le; simp only [GenCopy.swap_x] at htierW_le
        rw [genTierU_z_one_two (by simp) (by simp)] at htierW_le; omega
    have hfz : f ∈ I.critEdge ∧ I.graph.left f ∈ I.critU := by
      rcases I.isEffCritEdge_iff.mp hfc with ⟨hfE, hl | hr⟩
      · exact ⟨hfE, hl⟩
      · exact absurd ⟨hfE, hr⟩ hnoXf
    have htierU : genTierU s t e'.copy ≤ t + 2 := tier_le_t2_of_genBetterU_zs6 hnoXf hfz hbetU
    have hnoZg : ¬ (g ∈ I.critEdge ∧ I.graph.left g ∈ I.critU) := by
      intro hgz
      have hbetW' : genBetterU I.swap t s e'.swap (bestExtEdgeU I.swap t s g) := by
        simpa [genBetterW_iff_swap] using hbetW
      rcases copy_of_genBetterU_x0 (I := I.swap) (by simpa using hgz) hbetW' with hc | hc | hc
      · have hce : e'.copy = .z ⟨0, by omega⟩ := by
          rw [← GenCopy.swap_swap e'.copy, ← ExtEdgeGen.swap_copy, hc]; rfl
        rw [hce, genTierU_z_zero rfl] at htierU; omega
      · have hce : e'.copy = .z ⟨1, by omega⟩ := by
          rw [← GenCopy.swap_swap e'.copy, ← ExtEdgeGen.swap_copy, hc]; rfl
        rw [hce, genTierU_z_one_two (by simp) (by simp)] at htierU; omega
      · have hce : e'.copy = .z ⟨2, by omega⟩ := by
          rw [← GenCopy.swap_swap e'.copy, ← ExtEdgeGen.swap_copy, hc]; rfl
        rw [hce, genTierU_z_one_two (by simp) (by simp)] at htierU; omega
    have hgx : g ∈ I.critEdge ∧ I.graph.right g ∈ I.critW := by
      rcases I.isEffCritEdge_iff.mp hgc with ⟨hgE, hl | hr⟩
      · exact absurd ⟨hgE, hl⟩ hnoZg
      · exact ⟨hgE, hr⟩
    have htierW : genTierU t s e'.copy.swap ≤ s + 2 := by
      have hbetW' : genBetterU I.swap t s e'.swap (bestExtEdgeU I.swap t s g) := by
        simpa [genBetterW_iff_swap] using hbetW
      have h := tier_le_t2_of_genBetterU_zs6 (I := I.swap) (by simpa using hnoZg)
        (by simpa using hgx) hbetW'
      rw [ExtEdgeGen.swap_copy] at h; exact h
    have hbf_tier : (genKeyU I s t (bestExtEdgeU I s t f)).tier = t + 2 := by
      rw [genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_zs6 hnoXf hfz,
        genTierU_z_ge_s4 (by dsimp; omega)]
    have hbg_tier : (genKeyW I s t (bestExtEdgeW I s t g)).tier = s + 2 := by
      rw [genKeyW_eq, bestExtEdgeW_swap, genKeyU_tier, bestExtEdgeU_copy,
        bestCopyU_eq_zs6 (I := I.swap) (by simpa using hnoZg) (by simpa using hgx),
        genTierU_z_ge_s4 (by dsimp; omega)]
    have hwf1 : I.critWeight f = 1 := by
      have hnr : I.graph.right f ∉ I.critW := fun hr ↦ hnoXf ⟨hfz.1, hr⟩
      simp [MaxCGSMTIInstance.critWeight_eq_ite, hfz.1, hfz.2, hnr]
    have hwg1 : I.critWeight g = 1 := by
      have hnl : I.graph.left g ∉ I.critU := fun hl ↦ hnoZg ⟨hgx.1, hl⟩
      simp [MaxCGSMTIInstance.critWeight_eq_ite, hgx.1, hgx.2, hnl]
    cases hc : e'.copy with
    | a | b0 | b1 | c => simp [hc] at htierU; omega
    | x i =>
      have hi := i.2
      rw [hc, genTierU_x] at htierU
      rw [hc, GenCopy.swap_x, genTierU_z] at htierW
      split_ifs at htierU htierW <;> omega
    | z j =>
      have hj := j.2
      rw [hc, genTierU_z] at htierU
      rw [hc, GenCopy.swap_z, genTierU_x] at htierW
      split_ifs at htierU htierW <;> omega
    | y0 =>
      have hval := e'.valid; rw [hc, he'] at hval
      refine ⟨by simp [I.critWeight_eq_two_iff.mpr hval, hwf1, hwg1], Or.inl ⟨?_, ?_⟩⟩
      · have hs := LexKey.score_ge_of_better hbetU (by rw [hbf_tier]; simp [hc])
        rw [hbf_score] at hs; simp only [genKeyU_score, hc, he', genScoreU_y0] at hs; linarith
      · have hs := LexKey.score_ge_of_better hbetW (by
          rw [hbg_tier]; simp [hc])
        rw [hbg_score] at hs
        simp only [genKeyW_score, hc, he', GenCopy.swap_y0, genScoreU_y1,
          MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU] at hs
        linarith
    | y1 =>
      have hval := e'.valid; rw [hc, he'] at hval
      refine ⟨by simp [I.critWeight_eq_two_iff.mpr hval, hwf1, hwg1], Or.inr ⟨?_, ?_⟩⟩
      · have hs := LexKey.score_ge_of_better hbetU (by rw [hbf_tier]; simp [hc])
        rw [hbf_score] at hs; simp only [genKeyU_score, hc, he', genScoreU_y1] at hs; linarith
      · have hs := LexKey.score_ge_of_better hbetW (by
          rw [hbg_tier]; simp [hc])
        rw [hbg_score] at hs
        simp only [genKeyW_score, hc, he', GenCopy.swap_y1, genScoreU_y0,
          MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_gammaU] at hs
        linarith
  · -- Case 2: `f` eff-crit, `g` not eff-crit.
    exact gen_three_halves_blocking_fg I s t e' he' hfl hcrit_le hfc hgc hbetU hbetW
  · -- Case 3: `f` not eff-crit, `g` eff-crit (exact `swap` dual of Case 2).
    have hbetW_dual : genBetterW I.swap t s e'.swap (bestExtEdgeW I.swap t s f) :=
      (genBetterU_iff_swap I s t e' (bestExtEdgeU I s t f)).mp hbetU |>
        fun h ↦ by simpa only [bestExtEdgeU_swap] using h
    have ⟨hwe, hineq⟩ := gen_three_halves_blocking_fg I.swap t s e'.swap he' hgr
      (by simpa [MaxCGSMTIInstance.swap_critWeight, add_comm] using hcrit_le)
      ((I.swap_isEffCritEdge_iff g).mpr hgc)
      ((I.swap_isEffCritEdge_iff f).not.mpr hfc)
      (by simpa [genBetterW_iff_swap] using hbetW)
      hbetW_dual
    refine ⟨by simpa [MaxCGSMTIInstance.swap_critWeight, add_comm] using hwe, ?_⟩
    rcases hineq with ⟨hWγ, hUδ⟩ | ⟨hWδ, hUγ⟩
    · exact Or.inr ⟨hUδ, hWγ⟩
    · exact Or.inl ⟨hUγ, hWδ⟩
  · -- Case 4: Neither `f` nor `g` eff-crit ⇒ `critWeight e = 0`, `e' ∈ {b0, b1}`.
    have hwf0 : I.critWeight f = 0 := (I.critWeight_eq_zero_iff f).mpr hfc
    have hwg0 : I.critWeight g = 0 := (I.critWeight_eq_zero_iff g).mpr hgc
    have hwe0 : I.critWeight e = 0 := by omega
    have hne : ¬ I.IsEffCritEdge e := (I.critWeight_eq_zero_iff e).mp hwe0
    have hng_swap : ¬ I.swap.IsEffCritEdge g := (I.swap_isEffCritEdge_iff g).not.mpr hgc
    have htierU : genTierU s t e'.copy ≤ t + s + 4 := tier_le_ts4_of_genBetterU_a hfc hbetU
    have htierW : genTierU t s e'.copy.swap ≤ s + t + 4 := by
      have h := tier_le_ts4_of_genBetterU_a hng_swap (by simpa [genBetterW_iff_swap] using hbetW)
      rw [ExtEdgeGen.swap_copy] at h; exact h
    have hbf_tier : (genKeyU I s t (bestExtEdgeU I s t f)).tier = t + s + 4 := by
      rw [genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_a hfc]; rfl
    have hbg_tier : (genKeyW I s t (bestExtEdgeW I s t g)).tier = s + t + 4 := by
      rw [genKeyW_eq, bestExtEdgeW_swap, genKeyU_tier, bestExtEdgeU_copy, bestCopyU_eq_a hng_swap]
      rfl
    rcases GenCopy.not_effCrit_copy_cases (he' ▸ e'.valid) hne with hc | hc | hc | hc
    · simp [hc] at htierW
    · refine ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
      · have hs := LexKey.score_ge_of_better hbetU (by rw [hbf_tier]; simp [hc])
        rw [hbf_score] at hs; simp only [genKeyU_score, hc, he', genScoreU_b0] at hs; linarith
      · have hs := LexKey.score_ge_of_better hbetW (by
          rw [hbg_tier]; simp [hc])
        rw [hbg_score] at hs
        simp only [genKeyW_score, hc, he', GenCopy.swap_b0, genScoreU_b1,
          MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_deltaU] at hs
        linarith
    · refine ⟨by omega, Or.inr ⟨?_, ?_⟩⟩
      · have hs := LexKey.score_ge_of_better hbetU (by rw [hbf_tier]; simp [hc])
        rw [hbf_score] at hs; simp only [genKeyU_score, hc, he', genScoreU_b1] at hs; linarith
      · have hs := LexKey.score_ge_of_better hbetW (by
          rw [hbg_tier]; simp [hc])
        rw [hbg_score] at hs
        simp only [genKeyW_score, hc, he', GenCopy.swap_b1, genScoreU_b0,
          MaxCGSMTIInstance.swap_prefU, MaxCGSMTIInstance.swap_gammaU] at hs
        linarith
    · simp [hc] at htierU

end Papers.arxiv_2304_02558
