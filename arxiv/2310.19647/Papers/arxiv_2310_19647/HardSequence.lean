module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2310_19647.HardSequenceDefs
public import Papers.arxiv_2310_19647.HardSequenceCase1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblivious Swap-Regret Core Lower Bound (`arXiv:2310.19647`, §5.2)

This module completes the proof of the repaired Lemma `lem:lower-goal` (`main.tex:981–988`) by
proving Cases 2 and 3, assembling the raw and `[0, 1]`-rescaled expected swap-regret bounds, and
exhibiting the Case-1 counterexample to the literal unconstantized inequality (`main.tex:986`).

## Main results

* `Papers.arxiv_2310_19647.hardSeq_case2_expect_ge`: Case 2 (`main.tex:1108–1175`), invoking
  Lemma `lem:tech` (`twoCoin_localRegret_expect_ge`).
* `Papers.arxiv_2310_19647.hardSeq_case3_pointwise_ge`: Case 3 (`main.tex:1177–1186`).
* `Papers.arxiv_2310_19647.hardSeq_expected_swapRegret_ge`,
  `Papers.arxiv_2310_19647.hardSeq01_expected_swapRegret_ge`: **Repaired Lemma `lem:lower-goal`**.
* `Papers.arxiv_2310_19647.lower_goal_literal_counterexample`: **Case-1 counterexample** to
  literal Eq. `eq:lower-goal` (`main.tex:986`) at `K = 2, L = 1, Δ = 1/20, H = 100`.
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.Probability.PMF
open scoped ENNReal

section LowerGoal

/-- Case 2 (`main.tex:1108–1175`): using Lemma `lem:tech` (`twoCoin_localRegret_expect_ge`),
`E[swapRegret] ≥ (Δ / (16 * (L + 1))) * ((1 / 2) * E[∑_i Y_i] - (3 / 20) * E[T_ALG])`. -/
theorem hardSeq_case2_expect_ge {K L : ℕ} (hK : 2 ≤ K)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) {H : ℕ} (hH : 0 < H)
    (hHle : (H : ℝ) ≤ 1 / (400 * Δ ^ 2))
    {alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ}
    (halg : IsCausalOnlineAlgSigned alg) :
    (Δ / (16 * ((L : ℝ) + 1))) *
      ((1 / 2 : ℝ) *
        (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
          (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
            ∑ i, massY hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i) -
        (3 / 20 : ℝ) *
          (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ))) ≤
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          @swapRegret _ _ ⟨⟨0, by positivity⟩⟩ (alg (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) := by
  have : Nonempty (Fin (2 * K ^ L)) := ⟨⟨0, by positivity⟩⟩
  let act0 (b : Fin (K ^ L)) : Fin (2 * K ^ L) := ⟨2 * b.1, by omega⟩
  let act1 (b : Fin (K ^ L)) : Fin (2 * K ^ L) := ⟨2 * b.1 + 1, by omega⟩
  let actPair (b : Fin (K ^ L)) (j : Fin 2) : Fin (2 * K ^ L) :=
    if j = 0 then act0 b else act1 b
  -- Step 1: pointwise Case-2 swap function `φ` maps `2b, 2b+1 ↦ 2b + i*(b)` (`eq:case2-1`).
  have hpoint : ∀ (skip : SkipConfig K L) (coins : LeafCoinConfig K L H),
      (1 / (16 * ((L : ℝ) + 1))) *
        ∑ b : Fin (K ^ L), (if leafVisited skip b.1 then
          ∑ h : Fin H,
            let t := H * visitedLeavesBefore skip b.1 + h.1
            let p := alg (hardSeqReward hK H skip coins) t
            let pair := (coins b).2 h
            let rStar := if (coins b).1 = 0 then boolReward pair.1 else boolReward pair.2
            (p (act0 b) + p (act1 b)) * rStar -
              (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2)
        else 0) ≤
        swapRegret (alg (hardSeqReward hK H skip coins))
          (hardSeqReward hK H skip coins) (hardSeqLen H skip) := by
    intro skip coins
    let r := hardSeqReward hK H skip coins
    let p := alg r
    let φ : Fin (2 * K ^ L) → Fin (2 * K ^ L) := fun i ↦
      actPair ⟨i.1 / 2, by omega⟩ (coins ⟨i.1 / 2, by omega⟩).1
    refine le_trans ?_ (swapRegretAt_le_swapRegret p r (hardSeqLen H skip) φ)
    rw [swapRegretAt_eq_sum_sub, sum_range_hardSeqLen hK H skip, mul_sum]
    refine le_of_eq (sum_congr rfl fun b _ ↦ ?_)
    by_cases hbv : leafVisited skip b.1
    · simp only [hbv, ↓reduceIte]
      rw [mul_sum]
      refine sum_congr rfl fun h _ ↦ ?_
      set t := H * visitedLeavesBefore skip b.1 + h.1
      have ht : t < hardSeqLen H skip := by
        have hspec := activeLeaf_eq_iff skip b hbv
        rw [visitedLeafList_length] at hspec
        have : H * (visitedLeavesBefore skip b.1 + 1) ≤ H * totalVisitedLeaves skip :=
          Nat.mul_le_mul_left H hspec.1
        rw [Nat.mul_succ] at this; rw [hardSeqLen_eq_mul]; omega
      have hact : activeLeaf hK H skip t = b := activeLeaf_at_leafStart hK hH skip hbv h
      -- For every action `i` with `i / 2 ≠ b`, `r t (φ i) = r t i` (since `φ i / 2 = i / 2`)!
      have hφ_div : ∀ i : Fin (2 * K ^ L), (φ i).1 / 2 = i.1 / 2 := fun i ↦ by
        simp only [φ, actPair, act0, act1]; split_ifs <;> dsimp only <;> omega
      have hsame_out : ∀ i : Fin (2 * K ^ L), i.1 / 2 ≠ b.1 → r t (φ i) = r t i := fun i hne ↦ by
        by_cases hlt : i.1 / 2 < b.1
        · have hlt1 : (φ i).1 / 2 < (activeLeaf hK H skip t).1 := by rw [hact, hφ_div]; exact hlt
          have hlt2 : i.1 / 2 < (activeLeaf hK H skip t).1 := by rw [hact]; exact hlt
          rw [show r t (φ i) = hardSeqReward hK H skip coins t (φ i) from rfl,
            show r t i = hardSeqReward hK H skip coins t i from rfl,
            hardSeqReward_of_lt_active hK H skip coins ht hlt1,
            hardSeqReward_of_lt_active hK H skip coins ht hlt2]
        · have hgt : b.1 < i.1 / 2 := by omega
          have hgt1 : (activeLeaf hK H skip t).1 < (φ i).1 / 2 := by rw [hact, hφ_div]; exact hgt
          have hgt2 : (activeLeaf hK H skip t).1 < i.1 / 2 := by rw [hact]; exact hgt
          rw [show r t (φ i) = hardSeqReward hK H skip coins t (φ i) from rfl,
            show r t i = hardSeqReward hK H skip coins t i from rfl,
            hardSeqReward_of_gt_active hK H skip coins ht hgt1,
            hardSeqReward_of_gt_active hK H skip coins ht hgt2, hact]
          obtain ⟨ℓ, hℓ, _⟩ := (leaf_lt_iff_exists_unique_olderSib hK b i).mp hgt
          have hℓ' : inOlderSibActions K ℓ.1 (b.1 / K ^ ℓ.1) (φ i) := by
            rw [inOlderSibActions_iff, hφ_div i]
            exact (inOlderSibActions_iff _ _ _).mp hℓ
          rw [splitLevel_eq_of_olderSib hK hℓ, splitLevel_eq_of_olderSib hK hℓ']
      have hsum_pair :
          ∑ i : Fin (2 * K ^ L), p t i * (r t (φ i) - r t i) =
            p t (act0 b) * (r t (φ (act0 b)) - r t (act0 b)) +
            p t (act1 b) * (r t (φ (act1 b)) - r t (act1 b)) := by
        have h01 : act0 b ≠ act1 b := fun heq ↦ by
          have h := congrArg Fin.val heq; simp only [act0, act1] at h; omega
        rw [← Finset.sum_subset (show ({act0 b, act1 b} : Finset _) ⊆ univ from subset_univ _)]
        · rw [sum_pair h01]
        · intro i _ hnot
          have hne : i.1 / 2 ≠ b.1 := fun hd ↦ hnot (by
            simp only [mem_insert, mem_singleton]
            rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
            · left; exact Fin.ext (by simp [act0]; omega)
            · right; exact Fin.ext (by simp [act1]; omega))
          rw [hsame_out i hne, sub_self, mul_zero]
      rw [hsum_pair]
      have hmod_h : t % H = h.1 := by
        simp only [t, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
      have hfin_h : (⟨t % H, Nat.mod_lt t hH⟩ : Fin H) = h := Fin.ext hmod_h
      have hr0 : r t (act0 b) =
        ((L : ℝ) + boolReward ((coins b).2 h).1) / (16 * ((L : ℝ) + 1)) := by
        have hd0 : (act0 b).1 / 2 = (activeLeaf hK H skip t).1 := by rw [hact]; simp [act0]
        rw [show r t (act0 b) = hardSeqReward hK H skip coins t (act0 b) from rfl,
          hardSeqReward_of_eq_active hK hH skip coins ht hd0]
        simp only [hact, hfin_h, act0, Nat.mul_mod_right, ↓reduceIte]
      have hr1 : r t (act1 b) =
        ((L : ℝ) + boolReward ((coins b).2 h).2) / (16 * ((L : ℝ) + 1)) := by
        have hd1 : (act1 b).1 / 2 = (activeLeaf hK H skip t).1 := by
          rw [hact]; simp only [act1]; omega
        rw [show r t (act1 b) = hardSeqReward hK H skip coins t (act1 b) from rfl,
          hardSeqReward_of_eq_active hK hH skip coins ht hd1]
        have hm1 : (act1 b).1 % 2 ≠ 0 := by simp only [act1]; omega
        simp only [hact, hfin_h, ite_eq_right hm1]
      have hφ0 : φ (act0 b) = actPair b (coins b).1 := by
        have hfin : (⟨(act0 b).1 / 2, by simp [act0]⟩ : Fin (K ^ L)) = b := Fin.ext (by simp [act0])
        simp only [φ, hfin]
      have hφ1 : φ (act1 b) = actPair b (coins b).1 := by
        have hfin : (⟨(act1 b).1 / 2, by simp [act1]; omega⟩ : Fin (K ^ L)) = b :=
          Fin.ext (by simp [act1]; omega)
        simp only [φ, hfin]
      rw [hφ0, hφ1]
      by_cases hstar : (coins b).1 = 0
      · simp only [actPair, hstar, ↓reduceIte, hr0, hr1, p, r]; ring
      · simp only [actPair, hstar, ↓reduceIte, hr0, hr1, p, r]; ring
    · simp only [hbv, ↓reduceIte, mul_zero]
  -- Step 2: for each fixed `(skip, b)` with `leafVisited skip b` and fixed `coins` outside `b`,
  -- apply `twoCoin_localRegret_expect_ge` (`lem:tech`)!
  have hleaf_bound : ∀ (skip : SkipConfig K L) (b : Fin (K ^ L)), leafVisited skip b.1 →
      Δ * ((1 / 2 : ℝ) *
          (∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
            ∑ h : Fin H,
              let t := H * visitedLeavesBefore skip b.1 + h.1
              alg (hardSeqReward hK H skip coins) t (act0 b) +
                alg (hardSeqReward hK H skip coins) t (act1 b)) -
          (3 / 20 : ℝ) * (H : ℝ)) ≤
        ∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
          ∑ h : Fin H,
            let t := H * visitedLeavesBefore skip b.1 + h.1
            let p := alg (hardSeqReward hK H skip coins) t
            let pair := (coins b).2 h
            let rStar := if (coins b).1 = 0 then boolReward pair.1 else boolReward pair.2
            (p (act0 b) + p (act1 b)) * rStar -
              (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2) := by
    intro skip b hbv
    -- Split `coins : LeafCoinConfig K L H` into `(coins b, rest)` via `Equiv.piSplitAt b`!
    let eB := Equiv.piSplitAt b (fun _ : Fin (K ^ L) ↦ Fin 2 × (Fin H → Bool × Bool))
    have hpmf_split : ∀ (c_b : Fin 2 × (Fin H → Bool × Bool))
        (rest : ∀ j : {j : Fin (K ^ L) // j ≠ b}, Fin 2 × (Fin H → Bool × Bool)),
        (leafCoinsPMF K L Δ hΔ0 hΔ1 H (eB.symm (c_b, rest))).toReal =
          (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
            ∏ j : {j : Fin (K ^ L) // j ≠ b}, (leafCoinPMF Δ hΔ0 hΔ1 H (rest j)).toReal := by
      intro c_b rest
      rw [leafCoinsPMF_toReal]
      rw [← mul_prod_erase univ _ (mem_univ b)]
      have hself : eB.symm (c_b, rest) b = c_b := by simp [eB]
      rw [hself]
      congr 1
      rw [← Finset.prod_coe_sort (univ.erase b)]
      refine Fintype.prod_equiv
        { toFun := fun x ↦ ⟨x.1, ne_of_mem_erase x.2⟩
          invFun := fun y ↦ ⟨y.1, mem_erase.mpr ⟨y.2, mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun x ↦ ?_
      have hne : x.1 ≠ b := ne_of_mem_erase x.2
      simp [eB, Equiv.piSplitAt_symm_apply, hne]
    -- For fixed `rest`, define the induced 3-action causal two-coin algorithm `tcAlg rest`.
    have hrest_bound : ∀ rest : ∀ j : {j : Fin (K ^ L) // j ≠ b},
        Fin 2 × (Fin H → Bool × Bool),
        Δ * ((1 / 2 : ℝ) *
            (∑ c_b : Fin 2 × (Fin H → Bool × Bool), (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
              ∑ h : Fin H,
                let t := H * visitedLeavesBefore skip b.1 + h.1
                alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t (act0 b) +
                  alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t (act1 b)) -
            (3 / 20 : ℝ) * (H : ℝ)) ≤
          ∑ c_b : Fin 2 × (Fin H → Bool × Bool), (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
            ∑ h : Fin H,
              let t := H * visitedLeavesBefore skip b.1 + h.1
              let p := alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t
              let pair := c_b.2 h
              let rStar := if c_b.1 = 0 then boolReward pair.1 else boolReward pair.2
              (p (act0 b) + p (act1 b)) * rStar -
                (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2) := by
      intro rest
      let tcAlg : (Fin H → Bool × Bool) → Fin H → Fin 3 → ℝ := fun rSeq h a ↦
        let t := H * visitedLeavesBefore skip b.1 + h.1
        let p := alg (hardSeqReward hK H skip (eB.symm ((0, rSeq), rest))) t
        match a with
        | ⟨0, _⟩ => p (act0 b)
        | ⟨1, _⟩ => p (act1 b)
        | ⟨_ + 2, _⟩ => 1 - p (act0 b) - p (act1 b)
      have hrew_iStar : ∀ (iStar : Fin 2) (rSeq : Fin H → Bool × Bool),
          hardSeqReward hK H skip (eB.symm ((iStar, rSeq), rest)) =
            hardSeqReward hK H skip (eB.symm ((0, rSeq), rest)) := fun iStar rSeq ↦ by
        funext s i
        by_cases ht : s < hardSeqLen H skip
        · rcases lt_trichotomy (i.1 / 2) (activeLeaf hK H skip s).1 with hlt | heq | hgt
          · rw [hardSeqReward_of_lt_active hK H skip _ ht hlt,
              hardSeqReward_of_lt_active hK H skip _ ht hlt]
          · rw [hardSeqReward_of_eq_active hK hH skip _ ht heq,
              hardSeqReward_of_eq_active hK hH skip _ ht heq]
            have hc : (eB.symm ((iStar, rSeq), rest) (activeLeaf hK H skip s)).2 =
                (eB.symm ((0, rSeq), rest) (activeLeaf hK H skip s)).2 := by
              by_cases hcb : activeLeaf hK H skip s = b
              · subst hcb; simp [eB]
              · simp [eB, Equiv.piSplitAt_symm_apply, hcb]
            simp only [hc]
          · rw [hardSeqReward_of_gt_active hK H skip _ ht hgt,
              hardSeqReward_of_gt_active hK H skip _ ht hgt]
        · rw [hardSeqReward_of_ge hK H skip _ ht, hardSeqReward_of_ge hK H skip _ ht]
      have htc_causal : IsTwoCoinAlg tcAlg := {
        nonneg := fun rSeq h a ↦ by
          have hr1 : ∀ s < H * visitedLeavesBefore skip b.1 + h.1, ∀ i,
              hardSeqReward hK H skip (eB.symm ((0, rSeq), rest)) s i ∈ Set.Icc (-1 : ℝ) 1 :=
            fun s _ i ↦ by
              have hm := hardSeqReward_mem_Icc hK H skip (eB.symm ((0, rSeq), rest)) s i
              exact ⟨hm.1, by linarith [hm.2]⟩
          have hp0 := IsCausalOnlineAlgSigned.nonneg halg hr1
          have hp1 := IsCausalOnlineAlgSigned.sum_eq_one halg hr1
          rcases a with ⟨_ | _ | a', ha⟩
          · exact hp0 (act0 b)
          · exact hp0 (act1 b)
          · have h01 : act0 b ≠ act1 b := fun heq ↦ by
              have := congrArg Fin.val heq; simp [act0, act1] at this
            have hle : alg (hardSeqReward hK H skip (eB.symm ((0, rSeq), rest)))
                (H * visitedLeavesBefore skip b.1 + h.1) (act0 b) +
              alg (hardSeqReward hK H skip (eB.symm ((0, rSeq), rest)))
                (H * visitedLeavesBefore skip b.1 + h.1) (act1 b) ≤ 1 := by
              rw [← sum_pair h01, ← hp1]
              exact sum_le_univ_sum_of_nonneg hp0
            change 0 ≤ 1 - _ - _; linarith
        sum_eq_one := fun rSeq h ↦ by
          simp only [Fin.sum_univ_three, tcAlg]; ring
        causal := fun r₁ r₂ h heq ↦ by
          have hrew_lt : ∀ s < H * visitedLeavesBefore skip b.1 + h.1,
              hardSeqReward hK H skip (eB.symm ((0, r₁), rest)) s =
                hardSeqReward hK H skip (eB.symm ((0, r₂), rest)) s := fun s hs ↦ by
            funext i
            by_cases ht : s < hardSeqLen H skip
            · rcases lt_trichotomy (i.1 / 2) (activeLeaf hK H skip s).1 with hlt | heq' | hgt
              · rw [hardSeqReward_of_lt_active hK H skip _ ht hlt,
                  hardSeqReward_of_lt_active hK H skip _ ht hlt]
              · rw [hardSeqReward_of_eq_active hK hH skip _ ht heq',
                  hardSeqReward_of_eq_active hK hH skip _ ht heq']
                by_cases hcb : activeLeaf hK H skip s = b
                · have hdiv : s / H = visitedLeavesBefore skip b.1 := by
                    have hspec := activeLeaf_eq_iff skip b hbv
                    have hs_lt : s / H < (visitedLeafList skip).length := by
                      rw [visitedLeafList_length]
                      exact Nat.div_lt_of_lt_mul (by simpa [hardSeqLen_eq_mul, mul_comm] using ht)
                    have hact_eq : (visitedLeafList skip)[s / H]'hs_lt = b := by
                      rwa [← activeLeaf_eq_getElem hK hH skip hs_lt]
                    have hnd : (visitedLeafList skip).Nodup := by
                      rw [visitedLeafList_eq_filter]; exact (List.nodup_finRange _).filter _
                    exact (List.Nodup.getElem_inj_iff hnd).mp (hact_eq.trans hspec.2.symm)
                  have hmod_lt : s % H < h.1 := by
                    have e := Nat.div_add_mod s H
                    rw [hdiv] at e; omega
                  have hr_eq := heq ⟨s % H, Nat.mod_lt s hH⟩ hmod_lt
                  simp only [hcb, eB, Equiv.piSplitAt_symm_apply, ↓reduceDIte, hr_eq]
                · simp only [eB, Equiv.piSplitAt_symm_apply, hcb, ↓reduceDIte]
              · rw [hardSeqReward_of_gt_active hK H skip _ ht hgt,
                  hardSeqReward_of_gt_active hK H skip _ ht hgt]
            · rw [hardSeqReward_of_ge hK H skip _ ht, hardSeqReward_of_ge hK H skip _ ht]
          have hp_eq := IsCausalOnlineAlgSigned.congr halg (fun s _ i ↦ by
              have hm := hardSeqReward_mem_Icc hK H skip (eB.symm ((0, r₁), rest)) s i
              exact ⟨hm.1, by linarith [hm.2]⟩) hrew_lt
          funext a
          rcases a with ⟨_ | _ | a', ha⟩ <;> simp [tcAlg, hp_eq] }
      have htech := twoCoin_localRegret_expect_ge hΔ0 hΔ1 hHle htc_causal
      -- Relate `leafCoinPMF` expectation to `twoCoinExpect`!
      have hpmf_cb : ∀ (f : Fin 2 → (Fin H → Bool × Bool) → ℝ),
          ∑ c_b : Fin 2 × (Fin H → Bool × Bool),
            (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal * f c_b.1 c_b.2 =
          twoCoinExpect Δ hΔ0 hΔ1 H f := fun f ↦ by
        rw [Fintype.sum_prod_type]
        simp_rw [leafCoinPMF_toReal, Fin.sum_univ_two, mul_assoc, ← mul_sum, twoCoinExpect_eq]
      have hmass_eq : (∑ c_b : Fin 2 × (Fin H → Bool × Bool),
            (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
              ∑ h : Fin H,
                let t := H * visitedLeavesBefore skip b.1 + h.1
                alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t (act0 b) +
                  alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t (act1 b)) =
          twoCoinExpect Δ hΔ0 hΔ1 H (fun _ rSeq ↦ twoCoinMass tcAlg rSeq) := by
        rw [← hpmf_cb]
        refine sum_congr rfl fun ⟨iStar, rSeq⟩ _ ↦ ?_
        congr 1; simp only [twoCoinMass_eq, tcAlg, hrew_iStar iStar rSeq]
      have hreg_eq : (∑ c_b : Fin 2 × (Fin H → Bool × Bool),
            (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
              ∑ h : Fin H,
                let t := H * visitedLeavesBefore skip b.1 + h.1
                let p := alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t
                let pair := c_b.2 h
                let rStar := if c_b.1 = 0 then boolReward pair.1 else boolReward pair.2
                (p (act0 b) + p (act1 b)) * rStar -
                  (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2)) =
          twoCoinExpect Δ hΔ0 hΔ1 H (fun iStar rSeq ↦
            twoCoinOptReward tcAlg iStar rSeq - twoCoinAlgReward tcAlg rSeq) := by
        rw [← hpmf_cb]
        refine sum_congr rfl fun ⟨iStar, rSeq⟩ _ ↦ ?_
        congr 1
        simp only [twoCoinOptReward_sub_algReward, tcAlg, hrew_iStar iStar rSeq]
        refine sum_congr rfl fun h _ ↦ ?_
        fin_cases iStar <;> simp
      rw [hmass_eq, hreg_eq]
      exact htech
    -- Average `hrest_bound` over `rest`!
    have hsum_rest : ∑ rest : (∀ j : {j : Fin (K ^ L) // j ≠ b},
        Fin 2 × (Fin H → Bool × Bool)),
        (∏ j : {j : Fin (K ^ L) // j ≠ b}, (leafCoinPMF Δ hΔ0 hΔ1 H (rest j)).toReal) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {j : Fin (K ^ L) // j ≠ b})
        (c : Fin 2 × (Fin H → Bool × Bool)) ↦ (leafCoinPMF Δ hΔ0 hΔ1 H c).toReal)]
      exact prod_eq_one fun _ _ ↦ sum_toReal (leafCoinPMF Δ hΔ0 hΔ1 H)
    have hlhs_eq : (∑ rest : (∀ j : {j : Fin (K ^ L) // j ≠ b},
          Fin 2 × (Fin H → Bool × Bool)),
          (∏ j, (leafCoinPMF Δ hΔ0 hΔ1 H (rest j)).toReal) *
            (Δ * ((1 / 2 : ℝ) *
              (∑ c_b, (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
                ∑ h : Fin H,
                  let t := H * visitedLeavesBefore skip b.1 + h.1
                  alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t (act0 b) +
                    alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t (act1 b)) -
              (3 / 20 : ℝ) * (H : ℝ)))) =
        Δ * ((1 / 2 : ℝ) *
          (∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
            ∑ h : Fin H,
              let t := H * visitedLeavesBefore skip b.1 + h.1
              alg (hardSeqReward hK H skip coins) t (act0 b) +
                alg (hardSeqReward hK H skip coins) t (act1 b)) -
          (3 / 20 : ℝ) * (H : ℝ)) := by
      simp_rw [mul_sub, sum_sub_distrib]
      have h2 : (∑ rest : (∀ j : {j : Fin (K ^ L) // j ≠ b},
            Fin 2 × (Fin H → Bool × Bool)),
            (∏ j, (leafCoinPMF Δ hΔ0 hΔ1 H (rest j)).toReal) * (Δ * ((3 / 20 : ℝ) * H))) =
          Δ * ((3 / 20 : ℝ) * H) := by rw [← sum_mul, hsum_rest, one_mul]
      rw [h2]
      congr 1
      conv_rhs =>
        rw [← Fintype.sum_equiv eB.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, sum_comm,
          ← mul_assoc, mul_sum]
      refine sum_congr rfl fun rest _ ↦ ?_
      conv_lhs => rw [← mul_assoc, ← mul_assoc, mul_sum]
      conv_rhs => rw [mul_sum]
      refine sum_congr rfl fun c_b _ ↦ ?_
      rw [hpmf_split c_b rest]; ring
    have hrhs_eq : (∑ rest : (∀ j : {j : Fin (K ^ L) // j ≠ b},
          Fin 2 × (Fin H → Bool × Bool)),
          (∏ j, (leafCoinPMF Δ hΔ0 hΔ1 H (rest j)).toReal) *
            ∑ c_b, (leafCoinPMF Δ hΔ0 hΔ1 H c_b).toReal *
              ∑ h : Fin H,
                let t := H * visitedLeavesBefore skip b.1 + h.1
                let p := alg (hardSeqReward hK H skip (eB.symm (c_b, rest))) t
                let pair := c_b.2 h
                let rStar := if c_b.1 = 0 then boolReward pair.1 else boolReward pair.2
                (p (act0 b) + p (act1 b)) * rStar -
                  (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2)) =
        ∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
          ∑ h : Fin H,
            let t := H * visitedLeavesBefore skip b.1 + h.1
            let p := alg (hardSeqReward hK H skip coins) t
            let pair := (coins b).2 h
            let rStar := if (coins b).1 = 0 then boolReward pair.1 else boolReward pair.2
            (p (act0 b) + p (act1 b)) * rStar -
              (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2) := by
      rw [← Fintype.sum_equiv eB.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun rest _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun c_b _ ↦ ?_
      rw [hpmf_split c_b rest]
      have hself : eB.symm (c_b, rest) b = c_b := by simp [eB]
      rw [hself]; ring
    rw [← hlhs_eq, ← hrhs_eq]
    exact sum_le_sum fun rest _ ↦
      mul_le_mul_of_nonneg_left (hrest_bound rest) (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  -- Step 3: sum `hleaf_bound` over `skip` and `b`, scale by `1 / (16 * (L + 1))`, and apply
  -- `hpoint`.
  have hY_eq : ∀ skip coins,
      ∑ i : Fin (2 * K ^ L), massY hK H skip (alg (hardSeqReward hK H skip coins)) i =
        ∑ b : Fin (K ^ L), if leafVisited skip b.1 then
          ∑ h : Fin H,
            let t := H * visitedLeavesBefore skip b.1 + h.1
            alg (hardSeqReward hK H skip coins) t (act0 b) +
              alg (hardSeqReward hK H skip coins) t (act1 b)
        else 0 := fun skip coins ↦ by
    simp only [massY_eq_sum]
    rw [sum_comm, sum_range_hardSeqLen hK H skip]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs with hbv
    · refine sum_congr rfl fun h _ ↦ ?_
      rw [activeLeaf_at_leafStart hK hH skip hbv h]
      have h01 : act0 b ≠ act1 b := fun heq ↦ by
        have := congrArg Fin.val heq; simp [act0, act1] at this
      rw [← Finset.sum_subset (show ({act0 b, act1 b} : Finset _) ⊆ univ from subset_univ _)]
      · rw [sum_pair h01]
        have h0 : (act0 b).1 / 2 = b.1 := by simp [act0]
        have h1 : (act1 b).1 / 2 = b.1 := by simp [act1]; omega
        simp [h0, h1]
      · intro i _ hnot
        have hne : b.1 ≠ i.1 / 2 := fun hd ↦ hnot (by
          simp only [mem_insert, mem_singleton]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
          · left; exact Fin.ext (by simp [act0]; omega)
          · right; exact Fin.ext (by simp [act1]; omega))
        exact ite_eq_right hne
    · rfl
  have hT_eq : ∀ skip : SkipConfig K L,
      (hardSeqLen H skip : ℝ) = ∑ b : Fin (K ^ L), if leafVisited skip b.1 then (H : ℝ) else 0 :=
    fun skip ↦ by
      rw [hardSeqLen_eq_mul, totalVisitedLeaves_eq_card, Nat.cast_mul, Finset.card_filter,
        Nat.cast_sum, mul_sum]
      refine sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  have hcoins_sum : ∑ coins : LeafCoinConfig K L H,
      (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal = 1 :=
    sum_toReal (leafCoinsPMF K L Δ hΔ0 hΔ1 H)
  calc (Δ / (16 * ((L : ℝ) + 1))) *
        ((1 / 2 : ℝ) *
          (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
              ∑ i, massY hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i) -
          (3 / 20 : ℝ) *
            (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
              (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ)))
      = (1 / (16 * ((L : ℝ) + 1))) *
          ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal *
            ∑ b : Fin (K ^ L), if leafVisited skip b.1 then
              Δ * ((1 / 2 : ℝ) *
                (∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
                  ∑ h : Fin H,
                    let t := H * visitedLeavesBefore skip b.1 + h.1
                    alg (hardSeqReward hK H skip coins) t (act0 b) +
                      alg (hardSeqReward hK H skip coins) t (act1 b)) -
                (3 / 20 : ℝ) * (H : ℝ))
            else 0 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [hardSeqPMF_toReal, hY_eq]
        have hpart1' : (∑ skip : SkipConfig K L, ∑ coins : LeafCoinConfig K L H,
            (skipPMF K L hK skip).toReal * (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
              ∑ b : Fin (K ^ L), if leafVisited skip b.1 then
                ∑ h : Fin H,
                  let t := H * visitedLeavesBefore skip b.1 + h.1
                  alg (hardSeqReward hK H skip coins) t (act0 b) +
                    alg (hardSeqReward hK H skip coins) t (act1 b) else 0) =
            ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal *
              ∑ b : Fin (K ^ L), if leafVisited skip b.1 then
                ∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
                  ∑ h : Fin H,
                    let t := H * visitedLeavesBefore skip b.1 + h.1
                    alg (hardSeqReward hK H skip coins) t (act0 b) +
                      alg (hardSeqReward hK H skip coins) t (act1 b) else 0 := by
          refine sum_congr rfl fun skip _ ↦ ?_
          conv_lhs => arg 2; ext coins; rw [mul_sum]
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun b _ ↦ ?_
          by_cases hbv : leafVisited skip b.1
          · simp only [hbv, ↓reduceIte]
            rw [mul_sum]
            refine sum_congr rfl fun coins _ ↦ by ring
          · simp [hbv]
        have hpart2 : (∑ skip : SkipConfig K L, ∑ coins : LeafCoinConfig K L H,
            (skipPMF K L hK skip).toReal * (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
              (hardSeqLen H skip : ℝ)) =
            ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal *
              ∑ b : Fin (K ^ L), if leafVisited skip b.1 then (H : ℝ) else 0 := by
          refine sum_congr rfl fun skip _ ↦ ?_
          rw [← hT_eq skip, ← sum_mul]
          have : ∑ coins : LeafCoinConfig K L H,
              (skipPMF K L hK skip).toReal * (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal =
              (skipPMF K L hK skip).toReal := by rw [← mul_sum, hcoins_sum, mul_one]
          rw [this]
        rw [hpart1', hpart2, show Δ / (16 * ((L : ℝ) + 1)) =
            (1 / (16 * ((L : ℝ) + 1))) * Δ by ring, mul_assoc]
        congr 1
        rw [mul_sub, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun skip _ ↦ ?_
        have hstep : Δ * (1 / 2 * ((skipPMF K L hK skip).toReal *
            ∑ b : Fin (K ^ L), if leafVisited skip b.1 then
              ∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
                ∑ h : Fin H,
                  let t := H * visitedLeavesBefore skip b.1 + h.1
                  alg (hardSeqReward hK H skip coins) t (act0 b) +
                    alg (hardSeqReward hK H skip coins) t (act1 b) else 0)) -
            Δ * (3 / 20 * ((skipPMF K L hK skip).toReal *
              ∑ b : Fin (K ^ L), if leafVisited skip b.1 then (H : ℝ) else 0)) =
            (skipPMF K L hK skip).toReal *
              ((Δ * (1 / 2)) * (∑ b : Fin (K ^ L), if leafVisited skip b.1 then
                ∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
                  ∑ h : Fin H,
                    let t := H * visitedLeavesBefore skip b.1 + h.1
                    alg (hardSeqReward hK H skip coins) t (act0 b) +
                      alg (hardSeqReward hK H skip coins) t (act1 b) else 0) -
              (Δ * (3 / 20)) * (∑ b : Fin (K ^ L), if leafVisited skip b.1 then (H : ℝ) else 0)) :=
          by ring
        rw [hstep]
        congr 1
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun b _ ↦ by
          by_cases hbv : leafVisited skip b.1 <;> simp [hbv]; ring
    _ ≤ (1 / (16 * ((L : ℝ) + 1))) *
          ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal *
            ∑ b : Fin (K ^ L), if leafVisited skip b.1 then
              ∑ coins : LeafCoinConfig K L H, (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal *
                ∑ h : Fin H,
                  let t := H * visitedLeavesBefore skip b.1 + h.1
                  let p := alg (hardSeqReward hK H skip coins) t
                  let pair := (coins b).2 h
                  let rStar := if (coins b).1 = 0 then boolReward pair.1 else boolReward pair.2
                  (p (act0 b) + p (act1 b)) * rStar -
                    (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2)
            else 0 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun skip _ ↦
          mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ ?_) ENNReal.toReal_nonneg) (by positivity)
        split_ifs with hbv
        · exact hleaf_bound skip b hbv
        · exact le_rfl
    _ = ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
          (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
            ((1 / (16 * ((L : ℝ) + 1))) *
              ∑ b : Fin (K ^ L), if leafVisited ω.1 b.1 then
                ∑ h : Fin H,
                  let t := H * visitedLeavesBefore ω.1 b.1 + h.1
                  let p := alg (hardSeqReward hK H ω.1 ω.2) t
                  let pair := (ω.2 b).2 h
                  let rStar := if (ω.2 b).1 = 0 then boolReward pair.1 else boolReward pair.2
                  (p (act0 b) + p (act1 b)) * rStar -
                    (p (act0 b) * boolReward pair.1 + p (act1 b) * boolReward pair.2)
              else 0) := by
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun skip _ ↦ ?_
        simp_rw [hardSeqPMF_toReal]
        conv_lhs => rw [← mul_assoc, mul_sum]
        conv_rhs =>
          arg 2; ext coins
          rw [← mul_assoc, mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hbv : leafVisited skip b.1
        · simp only [hbv, ↓reduceIte]
          rw [mul_sum]
          refine sum_congr rfl fun coins _ ↦ by ring
        · simp [hbv]
    _ ≤ _ := sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hpoint ω.1 ω.2) ENNReal.toReal_nonneg

/-- Case 3 (`main.tex:1177–1186`): switching all actions to the final action `2 K^L - 1` yields
pointwise `swapRegret ≥ (17 / 16) * ∑_i Z_i - (1 / 16) * T_ALG`. -/
theorem hardSeq_case3_pointwise_ge {K L : ℕ} (hK : 2 ≤ K) (H : ℕ)
    (skip : SkipConfig K L) (coins : LeafCoinConfig K L H)
    {alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ}
    (halg : IsCausalOnlineAlgSigned alg) :
    (17 / 16 : ℝ) * (∑ i, massZ hK H skip (alg (hardSeqReward hK H skip coins)) i) -
        (1 / 16 : ℝ) * (hardSeqLen H skip : ℝ) ≤
      @swapRegret _ _ ⟨⟨0, by positivity⟩⟩ (alg (hardSeqReward hK H skip coins))
        (hardSeqReward hK H skip coins) (hardSeqLen H skip) := by
  have hpos : 0 < 2 * K ^ L := by positivity
  have : Nonempty (Fin (2 * K ^ L)) := ⟨⟨0, hpos⟩⟩
  let r := hardSeqReward hK H skip coins
  let p := alg r
  have hp0 : ∀ t < hardSeqLen H skip, ∀ i, 0 ≤ p t i := fun t _ i ↦
    IsCausalOnlineAlgSigned.nonneg halg (fun s _ j ↦ by
      have h := hardSeqReward_mem_Icc hK H skip coins s j; exact ⟨h.1, by linarith [h.2]⟩) i
  have hp1 : ∀ t < hardSeqLen H skip, ∑ i, p t i = 1 := fun t _ ↦
    IsCausalOnlineAlgSigned.sum_eq_one halg (fun s _ j ↦ by
      have h := hardSeqReward_mem_Icc hK H skip coins s j; exact ⟨h.1, by linarith [h.2]⟩)
  let lastA : Fin (2 * K ^ L) := ⟨2 * K ^ L - 1, by omega⟩
  refine le_trans ?_ (swapRegretAt_le_swapRegret p r (hardSeqLen H skip) (fun _ ↦ lastA))
  rw [swapRegretAt_eq_sum_sub]
  have hlast_nonneg : ∀ t < hardSeqLen H skip, 0 ≤ r t lastA := fun t ht ↦ by
    have hH : 0 < H := by
      rw [hardSeqLen_eq_mul] at ht
      by_contra h0
      have hHz : H = 0 := Nat.eq_zero_of_not_pos h0
      simp [hHz] at ht
    have hdiv : lastA.1 / 2 = K ^ L - 1 := by simp only [lastA]; omega
    have hnot_lt : ¬ lastA.1 / 2 < (activeLeaf hK H skip t).1 := by
      have := (activeLeaf hK H skip t).2; omega
    by_cases heq : lastA.1 / 2 = (activeLeaf hK H skip t).1
    · rw [show r t lastA = hardSeqReward hK H skip coins t lastA from rfl,
        hardSeqReward_of_eq_active hK hH skip coins ht heq]
      exact div_nonneg (by
        linarith [Nat.cast_nonneg (α := ℝ) L, boolReward_nonneg (if lastA.1 % 2 = 0 then
          ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t hH⟩).1
          else ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t hH⟩).2)]) (by positivity)
    · have hgt : (activeLeaf hK H skip t).1 < lastA.1 / 2 := by omega
      rw [show r t lastA = hardSeqReward hK H skip coins t lastA from rfl,
        hardSeqReward_of_gt_active hK H skip coins ht hgt]
      have hsl : splitLevel (activeLeaf hK H skip t) lastA < L := splitLevel_lt hK hgt
      have hslR : (splitLevel (activeLeaf hK H skip t) lastA : ℝ) + 1 ≤ (L : ℝ) := by
        exact_mod_cast hsl
      exact div_nonneg (by linarith) (by positivity)
  have hterm : ∀ t < hardSeqLen H skip,
      (17 / 16 : ℝ) * (∑ i : Fin (2 * K ^ L),
          if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0) - 1 / 16 ≤
        ∑ i : Fin (2 * K ^ L), p t i * (r t lastA - r t i) := fun t ht ↦ by
    have h1 : 0 ≤ ∑ i : Fin (2 * K ^ L), p t i * r t lastA :=
      sum_nonneg fun i _ ↦ mul_nonneg (hp0 t ht i) (hlast_nonneg t ht)
    have h2 : ∑ i : Fin (2 * K ^ L), p t i * r t i ≤
        (1 / 16 : ℝ) - (17 / 16 : ℝ) * ∑ i : Fin (2 * K ^ L),
          if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0 := by
      have hper : ∀ i : Fin (2 * K ^ L), p t i * r t i ≤
          (1 / 16 : ℝ) * p t i -
            (17 / 16 : ℝ) * (if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0) :=
        fun i ↦ by
          by_cases hgt : i.1 / 2 < (activeLeaf hK H skip t).1
          · have hri : r t i = -1 := hardSeqReward_of_lt_active hK H skip coins ht hgt
            rw [hri, ite_eq_left hgt]; linarith
          · rw [ite_eq_right hgt, mul_zero, sub_zero]
            have hle := (hardSeqReward_mem_Icc hK H skip coins t i).2
            nlinarith [hp0 t ht i]
      calc ∑ i : Fin (2 * K ^ L), p t i * r t i
          ≤ ∑ i : Fin (2 * K ^ L), ((1 / 16 : ℝ) * p t i -
              (17 / 16 : ℝ) * (if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0)) :=
            sum_le_sum fun i _ ↦ hper i
        _ = (1 / 16 : ℝ) * (∑ i, p t i) -
              (17 / 16 : ℝ) * ∑ i, if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0 := by
            rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        _ = _ := by rw [hp1 t ht, mul_one]
    have hsub : ∑ i : Fin (2 * K ^ L), p t i * (r t lastA - r t i) =
        (∑ i, p t i * r t lastA) - ∑ i, p t i * r t i := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ by ring
    linarith
  have hsum := sum_le_sum fun t ht ↦ hterm t (mem_range.mp ht)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have hZ : ∑ t ∈ range (hardSeqLen H skip), ∑ i : Fin (2 * K ^ L),
      (if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0) = ∑ i, massZ hK H skip p i := by
    rw [sum_comm]; rfl
  rw [hZ] at hsum
  linarith

/-- **Repaired Lemma `lem:lower-goal`** (`arXiv:2310.19647`, Section 5.2, `main.tex:981–988`,
Case-1 repair restoring the leading constants from `main.tex:1103, 1172`):
for `K ≥ 2`, `L ≥ 1`, `Δ ∈ (0, 1/20]`, and `0 < H ≤ 1 / (400 Δ^2)`, any causal online algorithm
against Algorithm 3 (`algo:hard-sequence-oblivious`) suffers expected swap regret at least
`min (E[T_ALG] / (96 * K * (L + 1))) (E[T_ALG] * Δ / (960 * (L + 1)))`. -/
theorem hardSeq_expected_swapRegret_ge {K L : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) {H : ℕ} (hH : 0 < H)
    (hHle : (H : ℝ) ≤ 1 / (400 * Δ ^ 2))
    {alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ}
    (halg : IsCausalOnlineAlgSigned alg) :
    let ET := (H : ℝ) * (skipFactor K) ^ L
    min (ET / (96 * (K : ℝ) * ((L : ℝ) + 1))) (ET * Δ / (960 * ((L : ℝ) + 1))) ≤
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          @swapRegret _ _ ⟨⟨0, by positivity⟩⟩ (alg (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) := by
  intro ET
  have : Nonempty (Fin (2 * K ^ L)) := ⟨⟨0, by positivity⟩⟩
  set EX := ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
    (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
      ∑ i, massX hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i
  set EY := ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
    (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
      ∑ i, massY hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i
  set EZ := ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
    (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
      ∑ i, massZ hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i
  set ET' := ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
    (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ)
  set ER := ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
    (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
      swapRegret (alg (hardSeqReward hK H ω.1 ω.2))
        (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1)
  have hET_eq : ET' = ET := by
    simp only [ET', ET, Fintype.sum_prod_type]
    have hcoins_sum : ∑ coins : LeafCoinConfig K L H,
        (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal = 1 :=
      sum_toReal (leafCoinsPMF K L Δ hΔ0 hΔ1 H)
    rw [← expect_hardSeqLen_eq hK H]
    refine sum_congr rfl fun skip _ ↦ ?_
    simp_rw [hardSeqPMF_toReal]
    rw [← sum_mul, ← mul_sum, hcoins_sum, mul_one]
  have hXYZ : EX + EY + EZ = ET' := by
    simp only [EX, EY, EZ, ET', ← sum_add_distrib]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [← mul_add, ← mul_add]
    congr 1
    exact sum_massXYZ_eq_hardSeqLen hK H ω.1 fun t _ ↦
      IsCausalOnlineAlgSigned.sum_eq_one halg fun s _ j ↦ by
        have h := hardSeqReward_mem_Icc hK H ω.1 ω.2 s j; exact ⟨h.1, by linarith [h.2]⟩
  have hET_nonneg : 0 ≤ ET := by
    rw [← hET_eq]; exact sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  by_cases h1 : (1 / 3 : ℝ) * ET ≤ EX
  · have hc1 := hardSeq_case1_expect_ge hK hL hΔ0 hΔ1 hH halg
    have hle : ET / (96 * (K : ℝ) * ((L : ℝ) + 1)) ≤
        (1 / (32 * (K : ℝ) * ((L : ℝ) + 1))) * EX := by
      have hKpos : (0 : ℝ) < K := by positivity
      have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      calc ET / (96 * (K : ℝ) * ((L : ℝ) + 1))
          = (1 / (32 * (K : ℝ) * ((L : ℝ) + 1))) * ((1 / 3 : ℝ) * ET) := by field_simp; ring
        _ ≤ (1 / (32 * (K : ℝ) * ((L : ℝ) + 1))) * EX :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    exact (min_le_left _ _).trans (hle.trans hc1)
  · by_cases h2 : (1 / 3 : ℝ) * ET ≤ EY
    · have hc2 := hardSeq_case2_expect_ge hK hΔ0 hΔ1 hH hHle halg
      change (Δ / (16 * ((L : ℝ) + 1))) * ((1 / 2 : ℝ) * EY - (3 / 20 : ℝ) * ET') ≤ ER at hc2
      rw [hET_eq] at hc2
      have hle : ET * Δ / (960 * ((L : ℝ) + 1)) ≤
          (Δ / (16 * ((L : ℝ) + 1))) * ((1 / 2 : ℝ) * EY - (3 / 20 : ℝ) * ET) := by
        have hgap : (1 / 60 : ℝ) * ET ≤ (1 / 2 : ℝ) * EY - (3 / 20 : ℝ) * ET := by linarith
        have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        calc ET * Δ / (960 * ((L : ℝ) + 1))
            = (Δ / (16 * ((L : ℝ) + 1))) * ((1 / 60 : ℝ) * ET) := by field_simp; ring
          _ ≤ (Δ / (16 * ((L : ℝ) + 1))) * ((1 / 2 : ℝ) * EY - (3 / 20 : ℝ) * ET) :=
              mul_le_mul_of_nonneg_left hgap (by positivity)
      exact (min_le_right _ _).trans (hle.trans hc2)
    · have h3 : (1 / 3 : ℝ) * ET ≤ EZ := by linarith
      have hc3 : (17 / 16 : ℝ) * EZ - (1 / 16 : ℝ) * ET' ≤ ER := by
        have hsum : ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
              (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
                ((17 / 16 : ℝ) * ∑ i, massZ hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i -
                  (1 / 16 : ℝ) * (hardSeqLen H ω.1 : ℝ)) ≤ ER :=
          sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hardSeq_case3_pointwise_ge hK H ω.1 ω.2 halg)
              ENNReal.toReal_nonneg
        simp only [mul_sub, sum_sub_distrib, ← mul_assoc] at hsum
        have heq1 : (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (17 / 16 : ℝ) *
              ∑ i, massZ hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i) = (17 / 16 : ℝ) * EZ := by
          rw [mul_sum]; refine sum_congr rfl fun ω _ ↦ by ring
        have heq2 : (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (1 / 16 : ℝ) * (hardSeqLen H ω.1 : ℝ)) =
            (1 / 16 : ℝ) * ET' := by
          rw [mul_sum]; refine sum_congr rfl fun ω _ ↦ by ring
        linarith
      rw [hET_eq] at hc3
      have hKL : (1 : ℝ) ≤ 96 * (K : ℝ) * ((L : ℝ) + 1) := by
        have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
        nlinarith
      have hle : ET / (96 * (K : ℝ) * ((L : ℝ) + 1)) ≤ (17 / 16 : ℝ) * EZ - (1 / 16 : ℝ) * ET := by
        have h724 : (7 / 24 : ℝ) * ET ≤ (17 / 16 : ℝ) * EZ - (1 / 16 : ℝ) * ET := by linarith
        have h1 : ET / (96 * (K : ℝ) * ((L : ℝ) + 1)) ≤ (7 / 24 : ℝ) * ET := by
          rw [div_le_iff₀ (by positivity)]
          have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
          have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
          have hcoef : (1 : ℝ) ≤ (7 / 24 : ℝ) * (96 * (K : ℝ) * ((L : ℝ) + 1)) := by nlinarith
          nlinarith
        linarith
      exact (min_le_left _ _).trans (hle.trans hc3)

/-- `[0, 1]`-reward version of Repaired Lemma `lem:lower-goal`: for any causal online algorithm on
`[0, 1]` rewards (`IsCausalOnlineAlg 1` restricted to `[0, 1]`), the rescaled oblivious sequence
`hardSeqReward01` forces expected swap regret at least
`(1 / 2) * min (ET / (96 * K * (L + 1))) (ET * Δ / (960 * (L + 1)))`. -/
theorem hardSeq01_expected_swapRegret_ge {K L : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) {H : ℕ} (hH : 0 < H)
    (hHle : (H : ℝ) ≤ 1 / (400 * Δ ^ 2))
    {alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) :
    let ET := (H : ℝ) * (skipFactor K) ^ L
    (1 / 2 : ℝ) * min (ET / (96 * (K : ℝ) * ((L : ℝ) + 1))) (ET * Δ / (960 * ((L : ℝ) + 1))) ≤
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          @swapRegret _ _ ⟨⟨0, by positivity⟩⟩ (alg (hardSeqReward01 hK H ω.1 ω.2))
            (hardSeqReward01 hK H ω.1 ω.2) (hardSeqLen H ω.1) := by
  intro ET
  have : Nonempty (Fin (2 * K ^ L)) := ⟨⟨0, by positivity⟩⟩
  let algRaw : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ :=
    fun r t ↦ alg (fun s i ↦ (r s i + 1) / 2) t
  have halgRaw : IsCausalOnlineAlgSigned algRaw := by
    have heq : (fun r01 ↦ algRaw (fun s i ↦ 2 * r01 s i - 1)) = alg := by
      funext r01 t i; dsimp only [algRaw]; congr 1; funext s j; ring
    rw [isCausalOnlineAlgSigned_iff, heq]; exact halg
  have hscale : ∀ ω : SkipConfig K L × LeafCoinConfig K L H,
      swapRegret (alg (hardSeqReward01 hK H ω.1 ω.2))
        (hardSeqReward01 hK H ω.1 ω.2) (hardSeqLen H ω.1) =
      (1 / 2 : ℝ) * swapRegret (algRaw (hardSeqReward hK H ω.1 ω.2))
        (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) := fun ω ↦ by
    have hp_eq : alg (hardSeqReward01 hK H ω.1 ω.2) = algRaw (hardSeqReward hK H ω.1 ω.2) := rfl
    have hrew : hardSeqReward01 hK H ω.1 ω.2 =
        fun t i ↦ (1 / 2 : ℝ) * (hardSeqReward hK H ω.1 ω.2 t i + 1) := by
      funext t i; rw [hardSeqReward01_apply]; ring
    rw [hp_eq, hrew, swapRegret_mul_const _ _ (by norm_num), swapRegret_add_const]
  simp_rw [hscale, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← mul_sum]
  have hmain := hardSeq_expected_swapRegret_ge hK hL hΔ0 hΔ1 hH hHle halgRaw
  have hle : (1 / 2 : ℝ) * min (ET / (96 * (K : ℝ) * ((L : ℝ) + 1)))
        (ET * Δ / (960 * ((L : ℝ) + 1))) ≤
      (1 / 2 : ℝ) * ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          swapRegret (algRaw (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) :=
    mul_le_mul_of_nonneg_left hmain (by norm_num)
  simpa only [mul_assoc] using hle

end LowerGoal

/-! ### Case-1 Counterexample to Literal Eq. `eq:lower-goal` (`main.tex:986`) -/

section Counterexample

/-- **Case-1 Counterexample (`main.tex:986`, `lem:lower-goal`)**:
at `K = 2`, `L = 1`, `Δ = 1 / 20`, `H = 100 = 1 / (400 Δ^2)`, `E[T_ALG] = 175`, so the literal
unconstantized bound `min (E[T_ALG] / (K * L)) (E[T_ALG] * Δ / L)` evaluates to `175 / 20 = 8.75`.
However, the causal (in fact oblivious) algorithm playing `(1/2)(e_0 + e_1)` on days `0..99` and
`(1/2)(e_2 + e_3)` on days `100..199` incurs pointwise swap regret at most `(1 / 32) * T_ALG`,
hence expected swap regret at most `175 / 32 = 5.46875 < 175 / 20`. -/
theorem lower_goal_literal_counterexample :
    let K : ℕ := 2
    let L : ℕ := 1
    let Δ : ℝ := 1 / 20
    let H : ℕ := 100
    let hK : 2 ≤ K := by decide
    let hΔ0 : 0 < Δ := by norm_num
    let hΔ1 : Δ ≤ 1 / 20 := by norm_num
    ∃ (alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ),
      IsCausalOnlineAlgSigned alg ∧
      let ET := ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ)
      ET = 175 ∧
      min (ET / ((K : ℝ) * (L : ℝ))) (ET * Δ / (L : ℝ)) = 175 / 20 ∧
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          swapRegret (alg (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) <
        min (ET / ((K : ℝ) * (L : ℝ))) (ET * Δ / (L : ℝ)) := by
  intro K L Δ H hK hΔ0 hΔ1
  let alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ := fun _ t i ↦
    if t < 100 then (if i.1 < 2 then 1 / 2 else 0) else (if 2 ≤ i.1 then 1 / 2 else 0)
  have halg : IsCausalOnlineAlgSigned alg := {
    nonneg := fun _ i ↦ by dsimp only [alg]; split_ifs <;> norm_num
    sum_eq_one := fun _ ↦ by
      dsimp only [alg]
      split_ifs with ht
      · change (∑ i : Fin 4, if i.1 < 2 then (1 / 2 : ℝ) else 0) = 1
        simp [Fin.sum_univ_four]; norm_num
      · change (∑ i : Fin 4, if 2 ≤ i.1 then (1 / 2 : ℝ) else 0) = 1
        simp [Fin.sum_univ_four]; norm_num
    congr := fun _ _ ↦ rfl }
  refine ⟨alg, halg, ?_⟩
  dsimp only
  have hcoins_sum : ∑ coins : LeafCoinConfig K L H,
      (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal = 1 :=
    sum_toReal (leafCoinsPMF K L Δ hΔ0 hΔ1 H)
  have hET : (∑ ω : SkipConfig K L × LeafCoinConfig K L H,
      (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ)) = 175 := by
    rw [Fintype.sum_prod_type]
    have h1 : (∑ skip : SkipConfig K L, ∑ coins : LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H (skip, coins)).toReal * (hardSeqLen H skip : ℝ)) =
        ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal * (hardSeqLen H skip : ℝ) := by
      refine sum_congr rfl fun skip _ ↦ ?_
      simp_rw [hardSeqPMF_toReal]
      rw [← sum_mul, ← mul_sum, hcoins_sum, mul_one]
    rw [h1, expect_hardSeqLen_eq hK H, skipFactor_eq_sum]
    simp only [H, K, L, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    norm_num
  have hmin : min ((175 : ℝ) / ((K : ℝ) * (L : ℝ))) (175 * Δ / (L : ℝ)) = 175 / 20 := by
    norm_num [K, L, Δ]
  have hpoint : ∀ (skip : SkipConfig K L) (coins : LeafCoinConfig K L H),
      swapRegret (alg (hardSeqReward hK H skip coins))
        (hardSeqReward hK H skip coins) (hardSeqLen H skip) ≤
        (1 / 32 : ℝ) * (hardSeqLen H skip : ℝ) := by
    intro skip coins
    rw [swapRegret_le_iff]
    intro φ
    rw [swapRegretAt_eq_sum_sub]
    have hday : ∀ t < hardSeqLen H skip,
        ∑ i : Fin (2 * K ^ L),
          alg (hardSeqReward hK H skip coins) t i *
            (hardSeqReward hK H skip coins t (φ i) - hardSeqReward hK H skip coins t i) ≤
          1 / 32 := fun t ht ↦ by
      have hlen_le : hardSeqLen H skip ≤ 200 := by
        simpa [H, K, L] using hardSeqLen_le H skip
      have hmax : ∀ j : Fin (2 * K ^ L), hardSeqReward hK H skip coins t j ≤ 2 / 32 := fun j ↦ by
        have h := (hardSeqReward_mem_Icc hK H skip coins t j).2; linarith
      by_cases ht100 : t < 100
      · have hact0 : activeLeaf hK H skip t = ⟨0, by decide⟩ := by
          have hv0 : leafVisited skip 0 := by intro ℓ' _ k hk _; simp at hk
          have h := activeLeaf_at_leafStart hK (by decide : 0 < H) skip (c := ⟨0, by decide⟩) hv0
            ⟨t, ht100⟩
          simpa [visitedLeavesBefore_zero] using h
        have hlo : ∀ i : Fin (2 * K ^ L), i.1 < 2 →
            1 / 32 ≤ hardSeqReward hK H skip coins t i := fun i hi ↦ by
          have hd0 : i.1 / 2 = (activeLeaf hK H skip t).1 := by rw [hact0]; dsimp only; omega
          rw [hardSeqReward_of_eq_active hK (by decide : 0 < H) skip coins ht hd0]
          have hbr0 := boolReward_nonneg (if i.1 % 2 =
            0 then ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t (by decide)⟩).1
            else ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t (by decide)⟩).2)
          simp only [L]; linarith
        have hterm : ∀ i : Fin (2 * K ^ L),
            alg (hardSeqReward hK H skip coins) t i *
              (hardSeqReward hK H skip coins t (φ i) - hardSeqReward hK H skip coins t i) ≤
            alg (hardSeqReward hK H skip coins) t i * (1 / 32) := fun i ↦ by
          by_cases hi : i.1 < 2
          · refine mul_le_mul_of_nonneg_left ?_
              (by dsimp only [alg]; rw [ite_eq_left ht100, ite_eq_left hi]; norm_num)
            linarith [hmax (φ i), hlo i hi]
          · dsimp only [alg]; rw [ite_eq_left ht100, ite_eq_right hi]; simp
        calc _ ≤ ∑ i : Fin (2 * K ^ L), alg (hardSeqReward hK H skip coins) t i * (1 / 32) :=
              sum_le_sum fun i _ ↦ hterm i
          _ = 1 / 32 := by
              rw [← sum_mul, IsCausalOnlineAlgSigned.sum_eq_one halg
                (r := hardSeqReward hK H skip coins) fun s _ j ↦ by
                  have h := hardSeqReward_mem_Icc hK H skip coins s j
                  exact ⟨h.1, by linarith [h.2]⟩, one_mul]
      · have hact1 : activeLeaf hK H skip t = ⟨1, by decide⟩ := by
          have hlt2 : 1 < (visitedLeafList skip).length := by
            rw [visitedLeafList_length]; rw [hardSeqLen_eq_mul] at ht; simp only [H] at ht; omega
          have hv0 : leafVisited skip 0 := by intro ℓ' _ k hk _; simp at hk
          have hv1 : leafVisited skip 1 := by
            by_contra hnot1
            have hle1 : totalVisitedLeaves skip ≤ 1 := by
              rw [totalVisitedLeaves_eq_card]
              have hsub : univ.filter (fun c : Fin (K ^ L) ↦ leafVisited skip c.1) ⊆
                  {(⟨0, by decide⟩ : Fin (K ^ L))} := by
                intro c hc
                have hc' := (mem_filter.mp hc).2
                fin_cases c
                · simp
                · exact False.elim (hnot1 hc')
              exact (card_le_card hsub).trans (by simp)
            rw [visitedLeafList_length] at hlt2; omega
          have hvb1 : visitedLeavesBefore skip 1 = 1 := by
            rw [visitedLeavesBefore_eq_card]
            have heq : univ.filter (fun c : Fin (K ^ L) ↦ c.1 < 1 ∧ leafVisited skip c.1) =
                {(⟨0, by decide⟩ : Fin (K ^ L))} := by
              ext c; fin_cases c <;> simp [hv0]
            rw [heq, card_singleton]
          have h := activeLeaf_at_leafStart hK (by decide : 0 < H) skip (c := ⟨1, by decide⟩) hv1
            ⟨t - 100, by omega⟩
          have ht_eq : H * visitedLeavesBefore skip 1 + (t - 100) = t := by
            simp only [H, hvb1]; omega
          rwa [ht_eq] at h
        have hlo : ∀ i : Fin (2 * K ^ L), 2 ≤ i.1 →
            1 / 32 ≤ hardSeqReward hK H skip coins t i := fun i hi ↦ by
          have hi4 : i.1 < 4 := by simpa [K, L] using i.2
          have hd1 : i.1 / 2 = (activeLeaf hK H skip t).1 := by rw [hact1]; dsimp only; omega
          rw [hardSeqReward_of_eq_active hK (by decide : 0 < H) skip coins ht hd1]
          have hbr1 := boolReward_nonneg (if i.1 % 2 =
            0 then ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t (by decide)⟩).1
            else ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t (by decide)⟩).2)
          simp only [L]; linarith
        have hterm : ∀ i : Fin (2 * K ^ L),
            alg (hardSeqReward hK H skip coins) t i *
              (hardSeqReward hK H skip coins t (φ i) - hardSeqReward hK H skip coins t i) ≤
            alg (hardSeqReward hK H skip coins) t i * (1 / 32) := fun i ↦ by
          by_cases hi : 2 ≤ i.1
          · refine mul_le_mul_of_nonneg_left ?_
              (by dsimp only [alg]; rw [ite_eq_right ht100, ite_eq_left hi]; norm_num)
            linarith [hmax (φ i), hlo i hi]
          · dsimp only [alg]; rw [ite_eq_right ht100, ite_eq_right hi]; simp
        calc _ ≤ ∑ i : Fin (2 * K ^ L), alg (hardSeqReward hK H skip coins) t i * (1 / 32) :=
              sum_le_sum fun i _ ↦ hterm i
          _ = 1 / 32 := by
              rw [← sum_mul, IsCausalOnlineAlgSigned.sum_eq_one halg
                (r := hardSeqReward hK H skip coins) fun s _ j ↦ by
                  have h := hardSeqReward_mem_Icc hK H skip coins s j
                  exact ⟨h.1, by linarith [h.2]⟩, one_mul]
    calc _ ≤ ∑ _t ∈ range (hardSeqLen H skip), (1 / 32 : ℝ) :=
          sum_le_sum fun t ht ↦ hday t (mem_range.mp ht)
      _ = (1 / 32 : ℝ) * (hardSeqLen H skip : ℝ) := by simp [mul_comm]
  refine ⟨hET, by rw [hET]; exact hmin, ?_⟩
  rw [hET, hmin]
  have hle : ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          swapRegret (alg (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) ≤
      (1 / 32 : ℝ) * 175 := by
    calc _ ≤ ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
              (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
                ((1 / 32 : ℝ) * (hardSeqLen H ω.1 : ℝ)) :=
            sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpoint ω.1 ω.2) ENNReal.toReal_nonneg
      _ = (1 / 32 : ℝ) * ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal * (hardSeqLen H ω.1 : ℝ) := by
            rw [mul_sum]; refine sum_congr rfl fun ω _ ↦ by ring
      _ = (1 / 32 : ℝ) * 175 := by rw [hET]
  linarith

end Counterexample

end

end Papers.arxiv_2310_19647
