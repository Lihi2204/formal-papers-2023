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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblivious Hard Sequence: Case-1 Swap-Regret Bound (`arXiv:2310.19647`, §5.2)

This module proves Case 1 of Lemma `lem:lower-goal` (`main.tex:1032–1105`): any causal online
algorithm on `[-1, 1]` rewards incurs expected swap regret at least
`(1 / (32 K (L + 1))) * E[∑_i X_i]` against Algorithm 3 (`algo:hard-sequence-oblivious`).
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.Probability.PMF
open scoped ENNReal

section HardSeqCase1

/-- Case-1 causal independence: if `skip` and `skip'` differ only at `(ℓ₀, a₀)`, then for every
day `t < hardSeqLen H skip` with `(activeLeaf hK H skip t).1 / K^ℓ₀.1 ≤ a₀.1`, the day `t`
satisfies `t < hardSeqLen H skip'` and has the exact same `activeLeaf` and `hardSeqReward`. -/
private theorem hardSeqReward_update_skip_eq {K L : ℕ} (hK : 2 ≤ K) {H : ℕ} (hH : 0 < H)
    (skip : SkipConfig K L) (coins : LeafCoinConfig K L H)
    (ℓ₀ : Fin L) (a₀ : Fin (K ^ (L - ℓ₀.1))) (v : Bool) :
    let skip' := update skip ℓ₀ (update (skip ℓ₀) a₀ v)
    ∀ s : ℕ, s < H * visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1) →
      s < hardSeqLen H skip ∧ s < hardSeqLen H skip' ∧
        activeLeaf hK H skip s = activeLeaf hK H skip' s ∧
        hardSeqReward hK H skip coins s = hardSeqReward hK H skip' coins s := by
  intro skip' s hs
  have hsame_v : ∀ c : Fin (K ^ L), c.1 < (a₀.1 + 1) * K ^ ℓ₀.1 →
      (leafVisited skip' c.1 ↔ leafVisited skip c.1) := fun c hc ↦ by
    have hdiv : c.1 / K ^ ℓ₀.1 ≤ a₀.1 := by
      have hlt : c.1 / K ^ ℓ₀.1 < a₀.1 + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    exact leafVisited_update_skip_eq skip ℓ₀ a₀ v hdiv
  have hvb_eq : visitedLeavesBefore skip' ((a₀.1 + 1) * K ^ ℓ₀.1) =
      visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1) := by
    rw [visitedLeavesBefore_eq_card, visitedLeavesBefore_eq_card]
    congr 1; ext c; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun hc ↦ hsame_v c hc
  have hs_len : s < hardSeqLen H skip := by
    refine lt_of_lt_of_le hs (Nat.mul_le_mul_left H ?_)
    exact Finset.card_le_card fun c hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩
  have hs_len' : s < hardSeqLen H skip' := by
    rw [← hvb_eq] at hs
    refine lt_of_lt_of_le hs (Nat.mul_le_mul_left H ?_)
    exact Finset.card_le_card fun c hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩
  have hprefix_eq :
      (visitedLeafList skip').take (visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1)) =
      (visitedLeafList skip).take (visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1)) := by
    have hfilt : ∀ sk : SkipConfig K L,
        (visitedLeafList sk).take (visitedLeavesBefore sk ((a₀.1 + 1) * K ^ ℓ₀.1)) =
        (List.finRange (K ^ L)).filter (fun c ↦
          decide (c.1 < (a₀.1 + 1) * K ^ ℓ₀.1 ∧ leafVisited sk c.1)) := fun sk ↦ by
      let B := (a₀.1 + 1) * K ^ ℓ₀.1
      have hsplit : visitedLeafList sk =
          (visitedLeafList sk).filter (fun c ↦ decide (c.1 < B)) ++
          (visitedLeafList sk).filter (fun c ↦ !decide (c.1 < B)) := by
        have hord : ∀ l : List (Fin (K ^ L)), l.Pairwise (fun x y ↦ x.1 < y.1) →
            l = l.filter (fun c ↦ decide (c.1 < B)) ++ l.filter (fun c ↦ !decide (c.1 < B)) := by
          intro l
          induction l with
          | nil => simp
          | cons x tl ih =>
              intro hpw
              rw [List.pairwise_cons] at hpw
              by_cases hx : x.1 < B
              · simp only [List.filter_cons, hx, decide_true, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, List.cons_append]
                exact congrArg (x :: ·) (ih hpw.2)
              · have hall : ∀ y ∈ tl, ¬ y.1 < B := fun y hy ↦ by
                  have := hpw.1 y hy; omega
                have hf1 : tl.filter (fun c ↦ decide (c.1 < B)) = [] :=
                  List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hall y hy]
                have hf2 : tl.filter (fun c ↦ !decide (c.1 < B)) = tl :=
                  List.filter_eq_self.mpr fun y hy ↦ by simp [hall y hy]
                simp [hx, hf1, hf2]
        exact hord (visitedLeafList sk) (visitedLeafList_pairwise_lt sk)
      have hlen_left : ((visitedLeafList sk).filter (fun c ↦ decide (c.1 < B))).length =
          visitedLeavesBefore sk B := by
        have hnd : ((visitedLeafList sk).filter (fun c ↦ decide (c.1 < B))).Nodup := by
          rw [visitedLeafList_eq_filter]
          exact ((List.nodup_finRange _).filter _).filter _
        rw [← List.toFinset_card_of_nodup hnd, visitedLeavesBefore_eq_card]
        congr 1; ext c
        simp [visitedLeafList_eq_filter]
      conv_lhs => rw [hsplit, ← hlen_left, List.take_left]
      simp only [visitedLeafList_eq_filter, List.filter_filter]
      congr 1
    rw [← hvb_eq, hfilt skip', hvb_eq, hfilt skip]
    congr 1; funext c
    by_cases hc : c.1 < (a₀.1 + 1) * K ^ ℓ₀.1
    · simp [hc, hsame_v c hc]
    · simp [hc]
  have hdiv_lt : s / H < visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1) :=
    Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hs)
  have hdiv_lt1 : s / H < (visitedLeafList skip).length := by
    rw [visitedLeafList_length]
    exact Nat.div_lt_of_lt_mul (by simpa [hardSeqLen_eq_mul, mul_comm] using hs_len)
  have hdiv_lt2 : s / H < (visitedLeafList skip').length := by
    rw [visitedLeafList_length]
    exact Nat.div_lt_of_lt_mul (by simpa [hardSeqLen_eq_mul, mul_comm] using hs_len')
  have hleaf_eq : activeLeaf hK H skip s = activeLeaf hK H skip' s := by
    rw [activeLeaf_eq_getElem hK hH skip hdiv_lt1, activeLeaf_eq_getElem hK hH skip' hdiv_lt2]
    have h1 : ((visitedLeafList skip').take
        (visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1)))[s / H]'(by
          rw [List.length_take]; exact lt_min hdiv_lt hdiv_lt2) =
      ((visitedLeafList skip).take
        (visitedLeavesBefore skip ((a₀.1 + 1) * K ^ ℓ₀.1)))[s / H]'(by
          rw [List.length_take]; exact lt_min hdiv_lt hdiv_lt1) := by
      simp [hprefix_eq]
    simpa only [List.getElem_take] using h1.symm
  refine ⟨hs_len, hs_len', hleaf_eq, ?_⟩
  funext i
  rcases lt_trichotomy (i.1 / 2) (activeLeaf hK H skip s).1 with hlt | heq | hgt
  · rw [hardSeqReward_of_lt_active hK H skip coins hs_len hlt,
      hardSeqReward_of_lt_active hK H skip' coins hs_len' (hleaf_eq ▸ hlt)]
  · rw [hardSeqReward_of_eq_active hK hH skip coins hs_len heq,
      hardSeqReward_of_eq_active hK hH skip' coins hs_len' (hleaf_eq ▸ heq), hleaf_eq]
  · rw [hardSeqReward_of_gt_active hK H skip coins hs_len hgt,
      hardSeqReward_of_gt_active hK H skip' coins hs_len' (hleaf_eq ▸ hgt), hleaf_eq]

/-- Case 1 (`main.tex:1032–1105`): for any causal online algorithm on `[-1, 1]` rewards,
`E[swapRegret] ≥ (1 / (32 K (L + 1))) * E[∑_i X_i]`. -/
theorem hardSeq_case1_expect_ge {K L : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) {H : ℕ} (hH : 0 < H)
    {alg : (ℕ → Fin (2 * K ^ L) → ℝ) → ℕ → Fin (2 * K ^ L) → ℝ}
    (halg : IsCausalOnlineAlgSigned alg) :
    (1 / (32 * (K : ℝ) * ((L : ℝ) + 1))) *
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          ∑ i, massX hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i ≤
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          @swapRegret _ _ ⟨⟨0, by positivity⟩⟩ (alg (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) := by
  have : Nonempty (Fin (2 * K ^ L)) := ⟨⟨0, by positivity⟩⟩
  -- Step 1: pointwise swap-regret lower bound using the Case-1 swap function `φ` (`eq:case1-swap`)
  have hpoint : ∀ (skip : SkipConfig K L) (coins : LeafCoinConfig K L H),
      (1 / (16 * ((L : ℝ) + 1))) *
        ∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
          (if nodeVisited skip ℓ.1 a.1 ∧ skip ℓ a = true then
            massM hK H skip (alg (hardSeqReward hK H skip coins)) ℓ a
          else 0) ≤
        swapRegret (alg (hardSeqReward hK H skip coins))
          (hardSeqReward hK H skip coins) (hardSeqLen H skip) := by
    intro skip coins
    let r := hardSeqReward hK H skip coins
    let p := alg r
    have hp0 : ∀ t < hardSeqLen H skip, ∀ i, 0 ≤ p t i := fun t _ i ↦
      IsCausalOnlineAlgSigned.nonneg halg (fun s _ j ↦ by
        have h := hardSeqReward_mem_Icc hK H skip coins s j
        exact ⟨h.1, by linarith [h.2]⟩) i
    -- A node `(ℓ, a)` is a "skip boundary" for action `i` if `nodeVisited skip ℓ a`,
    -- `skip ℓ a = true`, and `inOlderSibActions K ℓ a i`.
    let IsBdry (i : Fin (2 * K ^ L)) (ℓ : Fin L) (a : Fin (K ^ (L - ℓ.1))) : Prop :=
      nodeVisited skip ℓ.1 a.1 ∧ skip ℓ a = true ∧ inOlderSibActions K ℓ.1 a.1 i
    have huniq_bdry : ∀ i ℓ₁ a₁ ℓ₂ a₂, IsBdry i ℓ₁ a₁ → IsBdry i ℓ₂ a₂ →
        ℓ₁ = ℓ₂ ∧ HEq a₁ a₂ := by
      intro i ℓ₁ a₁ ℓ₂ a₂ ⟨hv₁, hs₁, ho₁⟩ ⟨hv₂, hs₂, ho₂⟩
      -- If `ℓ₁ = ℓ₂`, both `a₁, a₂` share the same parent `(i/2)/K^(ℓ+1)` and are visited with
      -- `skip = true`, so neither can be strictly smaller than the other!
      have hsame_lvl : ∀ (ℓ : Fin L) (x y : Fin (K ^ (L - ℓ.1))),
          nodeVisited skip ℓ.1 x.1 → skip ℓ x = true → inOlderSibActions K ℓ.1 x.1 i →
          nodeVisited skip ℓ.1 y.1 → skip ℓ y = true → inOlderSibActions K ℓ.1 y.1 i → x = y := by
        intro ℓ x y hvx hsx hox hvy hsy hoy
        have hpar : x.1 / K = y.1 / K := hox.1.symm.trans hoy.1
        by_contra hne
        have hmod_ne : x.1 % K ≠ y.1 % K := fun hm ↦ hne (Fin.ext (by
          have e1 := Nat.div_add_mod x.1 K; have e2 := Nat.div_add_mod y.1 K
          rw [hpar] at e1; omega))
        rcases lt_or_gt_of_ne hmod_ne with hlt | hgt
        · have hx_eq : ((y.1 / K ^ (ℓ.1 - ℓ.1)) / K) * K + x.1 % K = x.1 := by
            simp only [Nat.sub_self, pow_zero, Nat.div_one, ← hpar]
            rw [mul_comm]; exact Nat.div_add_mod x.1 K
          have hfalse := hvy ℓ le_rfl ⟨x.1 % K, Nat.mod_lt _ (by omega)⟩
            (by simpa only [Nat.sub_self, pow_zero, Nat.div_one] using hlt)
            (by simpa only [hx_eq] using x.2)
          have hfin : (⟨((y.1 / K ^ (ℓ.1 - ℓ.1)) / K) * K + x.1 % K,
              by simpa only [hx_eq] using x.2⟩ : Fin (K ^ (L - ℓ.1))) = x := Fin.ext hx_eq
          rw [hfin, hsx] at hfalse; exact Bool.noConfusion hfalse
        · have hy_eq : ((x.1 / K ^ (ℓ.1 - ℓ.1)) / K) * K + y.1 % K = y.1 := by
            simp only [Nat.sub_self, pow_zero, Nat.div_one, hpar]
            rw [mul_comm]; exact Nat.div_add_mod y.1 K
          have hfalse := hvx ℓ le_rfl ⟨y.1 % K, Nat.mod_lt _ (by omega)⟩
            (by simpa only [Nat.sub_self, pow_zero, Nat.div_one] using hgt)
            (by simpa only [hy_eq] using y.2)
          have hfin : (⟨((x.1 / K ^ (ℓ.1 - ℓ.1)) / K) * K + y.1 % K,
              by simpa only [hy_eq] using y.2⟩ : Fin (K ^ (L - ℓ.1))) = y := Fin.ext hy_eq
          rw [hfin, hsy] at hfalse; exact Bool.noConfusion hfalse
      have hℓ_eq : ℓ₁ = ℓ₂ := by
        by_contra hne
        -- WLOG `ℓ₁ < ℓ₂`: then `a₂`'s sibling `((i/2)/K^ℓ₂)` is an ancestor of `a₁` that was
        -- skipped by `a₂`, contradicting `hv₁`!
        have hcontra : ∀ (ℓa ℓb : Fin L) (xa : Fin (K ^ (L - ℓa.1))) (xb : Fin (K ^ (L - ℓb.1))),
            ℓa.1 < ℓb.1 → nodeVisited skip ℓa.1 xa.1 → inOlderSibActions K ℓa.1 xa.1 i →
            skip ℓb xb = true → inOlderSibActions K ℓb.1 xb.1 i → False := by
          intro ℓa ℓb xa xb hlt hva hoa hsb hob
          have hsub : ℓb.1 = (ℓa.1 + 1) + (ℓb.1 - (ℓa.1 + 1)) := by omega
          have hanc : xa.1 / K ^ (ℓb.1 - ℓa.1) = (i.1 / 2) / K ^ ℓb.1 := by
            have h1 : xa.1 / K = (i.1 / 2) / K ^ (ℓa.1 + 1) := hoa.1.symm
            have h2 : ℓb.1 - ℓa.1 = 1 + (ℓb.1 - (ℓa.1 + 1)) := by omega
            rw [h2, pow_add, pow_one, ← Nat.div_div_eq_div_mul, h1, Nat.div_div_eq_div_mul,
              ← pow_add, ← hsub]
          have hxb_eq : ((xa.1 / K ^ (ℓb.1 - ℓa.1)) / K) * K + xb.1 % K = xb.1 := by
            rw [hanc, Nat.div_div_eq_div_mul, ← pow_succ, hob.1, mul_comm]
            exact Nat.div_add_mod xb.1 K
          have hfalse := hva ℓb hlt.le ⟨xb.1 % K, Nat.mod_lt _ (by omega)⟩
            (by rw [hanc]; exact hob.2) (by simpa only [hxb_eq] using xb.2)
          have hfin : (⟨((xa.1 / K ^ (ℓb.1 - ℓa.1)) / K) * K + xb.1 % K,
              by simpa only [hxb_eq] using xb.2⟩ : Fin (K ^ (L - ℓb.1))) = xb := Fin.ext hxb_eq
          rw [hfin, hsb] at hfalse; exact Bool.noConfusion hfalse
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hcontra ℓ₁ ℓ₂ a₁ a₂ hlt hv₁ ho₁ hs₂ ho₂
        · exact hcontra ℓ₂ ℓ₁ a₂ a₁ hgt hv₂ ho₂ hs₁ ho₁
      subst hℓ_eq
      exact ⟨rfl, heq_of_eq (hsame_lvl ℓ₁ a₁ a₂ hv₁ hs₁ ho₁ hv₂ hs₂ ho₂)⟩
    -- Define the last action of node `(ℓ, a)`: `2 * ((a + 1) * K^ℓ - 1) + 1`.
    let lastAct (ℓ : Fin L) (a : Fin (K ^ (L - ℓ.1))) : Fin (2 * K ^ L) :=
      ⟨2 * ((a.1 + 1) * K ^ ℓ.1 - 1) + 1, by
        have h1 : (a.1 + 1) * K ^ ℓ.1 ≤ K ^ L := by
          calc (a.1 + 1) * K ^ ℓ.1 ≤ K ^ (L - ℓ.1) * K ^ ℓ.1 :=
                Nat.mul_le_mul_right _ a.2
            _ = K ^ L := by rw [← pow_add, Nat.sub_add_cancel ℓ.2.le]
        have hpos : 1 ≤ (a.1 + 1) * K ^ ℓ.1 := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)
        omega⟩
    -- Case-1 swap function `φ`: maps `i` to `lastAct ℓ a` if `∃ ℓ a, IsBdry i ℓ a`, else `i`.
    classical
    let φ : Fin (2 * K ^ L) → Fin (2 * K ^ L) := fun i ↦
      if hex : ∃ p : Σ ℓ : Fin L, Fin (K ^ (L - ℓ.1)), IsBdry i p.1 p.2 then
        lastAct (Classical.choose hex).1 (Classical.choose hex).2
      else i
    have hφ_bdry : ∀ i ℓ a, IsBdry i ℓ a → φ i = lastAct ℓ a := fun i ℓ a hb ↦ by
      have hex : ∃ p : Σ ℓ : Fin L, Fin (K ^ (L - ℓ.1)), IsBdry i p.1 p.2 := ⟨⟨ℓ, a⟩, hb⟩
      simp only [φ, dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      obtain ⟨hℓ, ha⟩ := huniq_bdry i _ _ ℓ a hspec hb
      have hp : Classical.choose hex = ⟨ℓ, a⟩ := Sigma.ext hℓ ha
      rw [hp]
    -- Reward comparison for `i` with `IsBdry i ℓ a` at any day `t < hardSeqLen H skip`:
    -- (a) Outside `a`'s subtree: `r t (lastAct ℓ a) = r t i`.
    -- (b) Inside `a`'s subtree: `r t (lastAct ℓ a) - r t i ≥ 1 / (16 * (L + 1))`.
    have hrew_diff : ∀ i ℓ a, IsBdry i ℓ a → ∀ t < hardSeqLen H skip,
        (if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then
          (1 : ℝ) / (16 * ((L : ℝ) + 1)) else 0) ≤ r t (lastAct ℓ a) - r t i := by
      intro i ℓ a ⟨hv, hs, ho⟩ t ht
      set c := activeLeaf hK H skip t
      have hcv : leafVisited skip c.1 := activeLeaf_mem_visited hK hH skip ht
      have hlast_leaf : (lastAct ℓ a).1 / 2 = (a.1 + 1) * K ^ ℓ.1 - 1 := by
        simp only [lastAct]; omega
      have hlast_div : (lastAct ℓ a).1 / 2 / K ^ ℓ.1 = a.1 := by
        rw [hlast_leaf]
        have hpos : 1 ≤ K ^ ℓ.1 := Nat.one_le_pow _ _ (by omega)
        have hrew : (a.1 + 1) * K ^ ℓ.1 - 1 = a.1 * K ^ ℓ.1 + (K ^ ℓ.1 - 1) := by
          rw [Nat.succ_mul]; omega
        rw [hrew, mul_comm a.1 _, Nat.mul_add_div (pow_pos (by omega) ℓ.1),
          Nat.div_eq_of_lt (show K ^ ℓ.1 - 1 < K ^ ℓ.1 by omega), add_zero]
      have hlast_parent : (lastAct ℓ a).1 / 2 / K ^ (ℓ.1 + 1) = a.1 / K := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hlast_div]
      -- Because `skip ℓ a = true` and `c` is visited, `c` CANNOT lie in `N^+(a)`!
      have hc_not_older : ¬ (c.1 / K ^ (ℓ.1 + 1) = a.1 / K ∧ a.1 % K < (c.1 / K ^ ℓ.1) % K) := by
        rintro ⟨hcpar, hcmod⟩
        have ha_eq : ((c.1 / K ^ (ℓ.1 - 0)) / K) * K + a.1 % K = a.1 := by
          simp only [Nat.sub_zero]
          rw [Nat.div_div_eq_div_mul, ← pow_succ, hcpar, mul_comm]; exact Nat.div_add_mod a.1 K
        have hfalse := hcv ℓ (Nat.zero_le _) ⟨a.1 % K, Nat.mod_lt _ (by omega)⟩
          (by simpa only [Nat.sub_zero] using hcmod) (by simpa only [ha_eq] using a.2)
        have hfin : (⟨((c.1 / K ^ (ℓ.1 - 0)) / K) * K + a.1 % K,
            by simpa only [ha_eq] using a.2⟩ : Fin (K ^ (L - ℓ.1))) = a := Fin.ext ha_eq
        rw [hfin, hs] at hfalse; exact Bool.noConfusion hfalse
      -- Now split into 3 cases on `c / K^ℓ` vs `a`: `<`, `=`, `>`.
      by_cases hca : c.1 / K ^ ℓ.1 = a.1
      · rw [ite_eq_left hca]
        have ho_c : inOlderSibActions K ℓ.1 (c.1 / K ^ ℓ.1) i := by rwa [hca]
        have hci : c.1 < i.1 / 2 := by
          refine (leaf_lt_iff_exists_unique_olderSib hK c i).mpr ⟨ℓ, ho_c, fun ℓ' hℓ' ↦ ?_⟩
          have e1 := splitLevel_eq_of_olderSib hK ho_c
          have e2 := splitLevel_eq_of_olderSib hK hℓ'
          exact Fin.ext (e2.symm.trans e1)
        have hsl_i : splitLevel c i = ℓ.1 := splitLevel_eq_of_olderSib hK ho_c
        have hri : r t i = ((L : ℝ) - ((ℓ.1 : ℝ) + 1)) / (16 * ((L : ℝ) + 1)) := by
          rw [show r t i = hardSeqReward hK H skip coins t i from rfl,
            hardSeqReward_of_gt_active hK H skip coins ht hci, hsl_i]
        have hc_le_last : c.1 ≤ (lastAct ℓ a).1 / 2 := by
          rw [hlast_leaf]
          have : c.1 < (a.1 + 1) * K ^ ℓ.1 := by
            have := Nat.lt_mul_div_succ c.1 (pow_pos (by omega : 0 < K) ℓ.1)
            rw [hca] at this; rwa [mul_comm]
          omega
        have hrlast_ge : ((L : ℝ) - (ℓ.1 : ℝ)) / (16 * ((L : ℝ) + 1)) ≤ r t (lastAct ℓ a) := by
          by_cases hceq : (lastAct ℓ a).1 / 2 = c.1
          · rw [show r t (lastAct ℓ a) = hardSeqReward hK H skip coins t (lastAct ℓ a) from rfl,
              hardSeqReward_of_eq_active hK hH skip coins ht hceq]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            linarith [Nat.cast_nonneg (α := ℝ) ℓ.1, boolReward_nonneg (if (lastAct ℓ a).1 % 2 = 0
              then ((coins c).2 ⟨t % H, Nat.mod_lt t hH⟩).1
              else ((coins c).2 ⟨t % H, Nat.mod_lt t hH⟩).2)]
          · have hclt : c.1 < (lastAct ℓ a).1 / 2 := by omega
            rw [show r t (lastAct ℓ a) = hardSeqReward hK H skip coins t (lastAct ℓ a) from rfl,
              hardSeqReward_of_gt_active hK H skip coins ht hclt]
            obtain ⟨ℓ', hℓ', _⟩ := (leaf_lt_iff_exists_unique_olderSib hK c (lastAct ℓ a)).mp hclt
            have hsl_l : splitLevel c (lastAct ℓ a) = ℓ'.1 := splitLevel_eq_of_olderSib hK hℓ'
            have hℓ'_lt : ℓ'.1 < ℓ.1 := by
              by_contra hge; push Not at hge
              have hsame : (lastAct ℓ a).1 / 2 / K ^ ℓ'.1 = c.1 / K ^ ℓ'.1 := by
                have hsub : ℓ'.1 = ℓ.1 + (ℓ'.1 - ℓ.1) := by omega
                rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hlast_div,
                  hca]
              have := hℓ'.2; rw [hsame] at this; exact lt_irrefl _ this
            have hℓ'_le : (ℓ'.1 : ℝ) + 1 ≤ (ℓ.1 : ℝ) := by exact_mod_cast hℓ'_lt
            rw [hsl_l]
            refine div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [hri]
        have hdiff : ((L : ℝ) - (ℓ.1 : ℝ)) / (16 * ((L : ℝ) + 1)) -
            ((L : ℝ) - ((ℓ.1 : ℝ) + 1)) / (16 * ((L : ℝ) + 1)) =
            1 / (16 * ((L : ℝ) + 1)) := by ring
        linarith
      · rw [ite_eq_right hca]
        -- Outside `a`'s subtree: show `r t (lastAct ℓ a) = r t i`!
        have heq_r : r t (lastAct ℓ a) = r t i := by
          rcases lt_or_gt_of_ne hca with hlt | hgt
          · -- `c / K^ℓ < a`: both `lastAct ℓ a` and `i` are strictly `> c` and share the SAME
            -- splitting level `ℓ' ≥ ℓ` with `c`!
            have hc_lt_l : c.1 < (lastAct ℓ a).1 / 2 := by
              by_contra hge; push Not at hge
              have := Nat.div_le_div_right (c := K ^ ℓ.1) hge; rw [hlast_div] at this; omega
            have hc_lt_i : c.1 < i.1 / 2 := by
              have ha_lt_i : a.1 < (i.1 / 2) / K ^ ℓ.1 := by
                have e1 := Nat.div_add_mod a.1 K
                have e2 := Nat.div_add_mod ((i.1 / 2) / K ^ ℓ.1) K
                have h1 := ho.1; rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
                rw [h1] at e2
                have h2 := ho.2; omega
              by_contra hge; push Not at hge
              have := Nat.div_le_div_right (c := K ^ ℓ.1) hge; omega
            have hsl_eq : splitLevel c (lastAct ℓ a) = splitLevel c i := by
              obtain ⟨ℓ', hℓ', _⟩ :=
                (leaf_lt_iff_exists_unique_olderSib hK c (lastAct ℓ a)).mp hc_lt_l
              rw [splitLevel_eq_of_olderSib hK hℓ']
              have hℓ'_ge : ℓ.1 ≤ ℓ'.1 := by
                by_contra hlt'; push Not at hlt'
                have hsub : ℓ.1 = (ℓ'.1 + 1) + (ℓ.1 - (ℓ'.1 + 1)) := by omega
                have hsame : (lastAct ℓ a).1 / 2 / K ^ ℓ.1 = c.1 / K ^ ℓ.1 := by
                  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
                  have h1 : (lastAct ℓ a).1 / 2 / K ^ (ℓ'.1 + 1) = c.1 / K ^ (ℓ'.1 + 1) := by
                    simpa [pow_succ, ← Nat.div_div_eq_div_mul] using hℓ'.1
                  rw [h1]
                rw [hlast_div] at hsame; omega
              have hsame_par : (i.1 / 2) / K ^ (ℓ'.1 + 1) =
                (lastAct ℓ a).1 / 2 / K ^ (ℓ'.1 + 1) := by
                have hsub : ℓ'.1 + 1 = (ℓ.1 + 1) + (ℓ'.1 - ℓ.1) := by omega
                rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                  hlast_parent, ho.1]
              have hsame_mod : (c.1 / K ^ ℓ'.1) % K < ((i.1 / 2) / K ^ ℓ'.1) % K := by
                rcases eq_or_lt_of_le hℓ'_ge with h1 | h2
                · have : ℓ' = ℓ := Fin.ext h1.symm; subst this
                  have hm := hℓ'.2; rw [hlast_div] at hm
                  exact lt_trans hm ho.2
                · have hsub : ℓ'.1 = (ℓ.1 + 1) + (ℓ'.1 - (ℓ.1 + 1)) := by omega
                  have hdiv_eq : (i.1 / 2) / K ^ ℓ'.1 = (lastAct ℓ a).1 / 2 / K ^ ℓ'.1 := by
                    rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                      hlast_parent, ho.1]
                  rw [hdiv_eq]; exact hℓ'.2
              have hℓ'_i : inOlderSibActions K ℓ'.1 (c.1 / K ^ ℓ'.1) i :=
                ⟨hsame_par.trans hℓ'.1, hsame_mod⟩
              exact (splitLevel_eq_of_olderSib hK hℓ'_i).symm
            rw [show r t (lastAct ℓ a) = hardSeqReward hK H skip coins t (lastAct ℓ a) from rfl,
              show r t i = hardSeqReward hK H skip coins t i from rfl,
              hardSeqReward_of_gt_active hK H skip coins ht hc_lt_l,
              hardSeqReward_of_gt_active hK H skip coins ht hc_lt_i, hsl_eq]
          · -- `a < c / K^ℓ`: since `c` is NOT in `N^+(a)` (`hc_not_older`), `c / K^(ℓ+1) > a / K`,
            -- so BOTH `lastAct ℓ a` and `i` are strictly `< c` and both have reward `-1`!
            have hc_par_gt : a.1 / K < c.1 / K ^ (ℓ.1 + 1) := by
              have hle : a.1 / K ≤ c.1 / K ^ (ℓ.1 + 1) := by
                rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hgt.le
              rcases eq_or_lt_of_le hle with heq | hlt'
              · exfalso
                have hmod : a.1 % K < (c.1 / K ^ ℓ.1) % K := by
                  have e1 := Nat.div_add_mod a.1 K
                  have e2 := Nat.div_add_mod (c.1 / K ^ ℓ.1) K
                  rw [pow_succ, ← Nat.div_div_eq_div_mul] at heq
                  rw [heq] at e1; omega
                exact hc_not_older ⟨heq.symm, hmod⟩
              · exact hlt'
            have hl_lt_c : (lastAct ℓ a).1 / 2 < c.1 := by
              by_contra hge; push Not at hge
              have := Nat.div_le_div_right (c := K ^ (ℓ.1 + 1)) hge
              rw [hlast_parent] at this; omega
            have hi_lt_c : i.1 / 2 < c.1 := by
              by_contra hge; push Not at hge
              have := Nat.div_le_div_right (c := K ^ (ℓ.1 + 1)) hge
              rw [ho.1] at this; omega
            rw [show r t (lastAct ℓ a) = hardSeqReward hK H skip coins t (lastAct ℓ a) from rfl,
              show r t i = hardSeqReward hK H skip coins t i from rfl,
              hardSeqReward_of_lt_active hK H skip coins ht hl_lt_c,
              hardSeqReward_of_lt_active hK H skip coins ht hi_lt_c]
        linarith
    -- Now assemble `swapRegret ≥ swapRegretAt p r T_ALG φ`
    refine le_trans ?_ (swapRegretAt_le_swapRegret p r (hardSeqLen H skip) φ)
    rw [swapRegretAt_eq_sum_sub, sum_comm]
    -- Partition actions by their unique boundary `(ℓ, a)` (actions without a boundary have `φ i =
    -- i`)
    have hsplit_i : ∀ i : Fin (2 * K ^ L),
        ∑ t ∈ range (hardSeqLen H skip), p t i * (r t (φ i) - r t i) ≥
          ∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
            if IsBdry i ℓ a then
              (1 / (16 * ((L : ℝ) + 1))) *
                ∑ t ∈ range (hardSeqLen H skip),
                  if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then p t i else 0
            else 0 := fun i ↦ by
      by_cases hex : ∃ p : Σ ℓ : Fin L, Fin (K ^ (L - ℓ.1)), IsBdry i p.1 p.2
      · obtain ⟨⟨ℓ₀, a₀⟩, hb₀⟩ := hex
        have hsum_single : (∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
            if IsBdry i ℓ a then
              (1 / (16 * ((L : ℝ) + 1))) *
                ∑ t ∈ range (hardSeqLen H skip),
                  if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then p t i else 0
            else 0) =
            (1 / (16 * ((L : ℝ) + 1))) *
              ∑ t ∈ range (hardSeqLen H skip),
                if (activeLeaf hK H skip t).1 / K ^ ℓ₀.1 = a₀.1 then p t i else 0 := by
          rw [Finset.sum_eq_single ℓ₀]
          · rw [Finset.sum_eq_single a₀]
            · exact ite_eq_left hb₀
            · intro a _ hne
              exact ite_eq_right fun hb ↦ hne (eq_of_heq (huniq_bdry i ℓ₀ a ℓ₀ a₀ hb hb₀).2)
            · intro hnot; exact False.elim (hnot (mem_univ a₀))
          · intro ℓ _ hne
            refine sum_eq_zero fun a _ ↦ ite_eq_right fun hb ↦
              hne (huniq_bdry i ℓ a ℓ₀ a₀ hb hb₀).1
          · intro hnot; exact False.elim (hnot (mem_univ ℓ₀))
        rw [hsum_single, mul_sum, hφ_bdry i ℓ₀ a₀ hb₀]
        refine sum_le_sum fun t ht ↦ ?_
        have hdt := hrew_diff i ℓ₀ a₀ hb₀ t (mem_range.mp ht)
        have hp_nn := hp0 t (mem_range.mp ht) i
        have hmul := mul_le_mul_of_nonneg_left hdt hp_nn
        split_ifs at hmul ⊢ <;> linarith
      · have hφ_id : φ i = i := by
          dsimp only [φ]
          exact dite_eq_right hex
        have hzero : (∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
            if IsBdry i ℓ a then
              (1 / (16 * ((L : ℝ) + 1))) *
                ∑ t ∈ range (hardSeqLen H skip),
                  if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then p t i else 0
            else 0) = 0 :=
          sum_eq_zero fun ℓ _ ↦ sum_eq_zero fun a _ ↦ ite_eq_right fun hb ↦ hex ⟨⟨ℓ, a⟩, hb⟩
        rw [hzero, hφ_id]
        simp
    refine le_trans ?_ (sum_le_sum fun i _ ↦ hsplit_i i)
    rw [mul_sum]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun ℓ _ ↦ ?_)
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hvs : nodeVisited skip ℓ.1 a.1 ∧ skip ℓ a = true
    · rw [ite_eq_left hvs]
      simp only [IsBdry, hvs.1, hvs.2, true_and, massM_eq_sum,
        show alg (hardSeqReward hK H skip coins) = p from rfl]
      rw [mul_sum]
      have hpull : ∀ t : ℕ,
          (1 / (16 * ((L : ℝ) + 1))) *
            (if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then
              ∑ i : Fin (2 * K ^ L), if inOlderSibActions K ℓ.1 a.1 i then p t i else 0 else 0) =
          ∑ i : Fin (2 * K ^ L),
            if inOlderSibActions K ℓ.1 a.1 i then
              (1 / (16 * ((L : ℝ) + 1))) *
                if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then p t i else 0
            else 0 := fun t ↦ by
        by_cases hta : (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1
        · rw [ite_eq_left hta, mul_sum]
          refine sum_congr rfl fun i _ ↦ by
            by_cases ho : inOlderSibActions K ℓ.1 a.1 i <;> simp [ho, hta]
        · rw [ite_eq_right hta, mul_zero]
          symm; refine sum_eq_zero fun i _ ↦ by simp [hta]
      simp_rw [hpull]
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases ho : inOlderSibActions K ℓ.1 a.1 i
      · simp only [ho, ↓reduceIte]
      · simp only [ho, ↓reduceIte, sum_const_zero]
    · rw [ite_eq_right hvs, mul_zero]
      symm
      refine sum_eq_zero fun i _ ↦ ite_eq_right fun ⟨hv, hs, _⟩ ↦ hvs ⟨hv, hs⟩
  -- Step 2: take expectation over `hardSeqPMF` and use independence of `skip ℓ a`
  -- (`eq:case1-swap2`)
  have hpoint_exp :
      (1 / (16 * ((L : ℝ) + 1))) *
        ∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
          ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
              (if nodeVisited ω.1 ℓ.1 a.1 ∧ ω.1 ℓ a = true then
                massM hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) ℓ a else 0) ≤
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          swapRegret (alg (hardSeqReward hK H ω.1 ω.2))
            (hardSeqReward hK H ω.1 ω.2) (hardSeqLen H ω.1) := by
    calc _ = ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
              (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
                ((1 / (16 * ((L : ℝ) + 1))) *
                  ∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
                    if nodeVisited ω.1 ℓ.1 a.1 ∧ ω.1 ℓ a = true then
                      massM hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) ℓ a else 0) := by
            rw [mul_sum]; simp_rw [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun ℓ _ ↦ ?_
            rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
            refine sum_congr rfl fun ω _ ↦ by ring
      _ ≤ _ := sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hpoint ω.1 ω.2) ENNReal.toReal_nonneg
  -- For each `(ℓ, a)` and fixed `coins`, show `E_skip[1{visited ∧ skip ℓ a} * M_a] = (1/(2K))
  -- E_skip[M_a]`.
  have hindep : ∀ (ℓ : Fin L) (a : Fin (K ^ (L - ℓ.1))) (coins : LeafCoinConfig K L H),
      ∑ skip : SkipConfig K L,
        (skipPMF K L hK skip).toReal *
          (if nodeVisited skip ℓ.1 a.1 ∧ skip ℓ a = true then
            massM hK H skip (alg (hardSeqReward hK H skip coins)) ℓ a else 0) =
      (1 / (2 * (K : ℝ))) *
        ∑ skip : SkipConfig K L,
          (skipPMF K L hK skip).toReal *
            massM hK H skip (alg (hardSeqReward hK H skip coins)) ℓ a := by
    intro ℓ a coins
    have hq0 : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) := by positivity
    have hq1 : 1 / (2 * (K : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * K by omega)
    -- `M_a = 0` whenever `¬ nodeVisited skip ℓ a`, and `M_a` is invariant under flipping `skip ℓ
    -- a`.
    have hM_eq : ∀ skip : SkipConfig K L,
        massM hK H (update skip ℓ (update (skip ℓ) a true))
          (alg (hardSeqReward hK H (update skip ℓ (update (skip ℓ) a true)) coins)) ℓ a =
        massM hK H skip (alg (hardSeqReward hK H skip coins)) ℓ a := by
      intro skip
      let skip' := update skip ℓ (update (skip ℓ) a true)
      have hsame_v : ∀ c : Fin (K ^ L), c.1 / K ^ ℓ.1 = a.1 →
          (leafVisited skip' c.1 ↔ leafVisited skip c.1) := fun c hc ↦
        leafVisited_update_skip_eq skip ℓ a true (by omega)
      have hvb_eq : ∀ c : Fin (K ^ L), c.1 / K ^ ℓ.1 = a.1 →
          visitedLeavesBefore skip' c.1 = visitedLeavesBefore skip c.1 := fun c hc ↦ by
        rw [visitedLeavesBefore_eq_card, visitedLeavesBefore_eq_card]; congr 1; ext x
        simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun hx ↦ leafVisited_update_skip_eq skip ℓ a true ?_
        have := Nat.div_le_div_right (c := K ^ ℓ.1) hx.le; omega
      rw [massM_eq_sum, massM_eq_sum, sum_range_hardSeqLen hK H skip',
        sum_range_hardSeqLen hK H skip]
      refine sum_congr rfl fun c _ ↦ ?_
      by_cases hca : c.1 / K ^ ℓ.1 = a.1
      · by_cases hcv : leafVisited skip c.1
        · have hcv' : leafVisited skip' c.1 := (hsame_v c hca).mpr hcv
          rw [ite_eq_left hcv', ite_eq_left hcv]
          refine sum_congr rfl fun h _ ↦ ?_
          rw [activeLeaf_at_leafStart hK hH skip' hcv' h, hvb_eq c hca,
            activeLeaf_at_leafStart hK hH skip hcv h, ite_eq_left hca, ite_eq_left hca]
          have hlt_bd : H * visitedLeavesBefore skip c.1 + h.1 <
              H * visitedLeavesBefore skip ((a.1 + 1) * K ^ ℓ.1) := by
            have hc_lt : c.1 < (a.1 + 1) * K ^ ℓ.1 := by
              have := Nat.lt_mul_div_succ c.1 (pow_pos (by omega : 0 < K) ℓ.1)
              rw [hca] at this; rwa [mul_comm]
            have hvb_lt : visitedLeavesBefore skip c.1 <
                visitedLeavesBefore skip ((a.1 + 1) * K ^ ℓ.1) := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
              · intro x hx
                have hx' := mem_filter.mp hx
                exact mem_filter.mpr ⟨mem_univ _, lt_trans hx'.2.1 hc_lt, hx'.2.2⟩
              · intro heq
                have : c ∈ univ.filter (fun x : Fin (K ^ L) ↦ x.1 < c.1 ∧
                  leafVisited skip x.1) := by
                  rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hc_lt, hcv⟩
                simp at this
            have : H * (visitedLeavesBefore skip c.1 + 1) ≤
                H * visitedLeavesBefore skip ((a.1 + 1) * K ^ ℓ.1) :=
              Nat.mul_le_mul_left H hvb_lt
            rw [Nat.mul_succ] at this; omega
          have halg_eq : alg (hardSeqReward hK H skip' coins) (H * visitedLeavesBefore skip c.1 +
            h.1) =
              alg (hardSeqReward hK H skip coins) (H * visitedLeavesBefore skip c.1 + h.1) :=
            IsCausalOnlineAlgSigned.congr halg (fun s _ j ↦ by
              have h := hardSeqReward_mem_Icc hK H skip' coins s j
              exact ⟨h.1, by linarith [h.2]⟩)
              fun s hs ↦ ((hardSeqReward_update_skip_eq hK hH skip coins ℓ a true s
                (lt_trans hs hlt_bd)).2.2.2).symm
          rw [halg_eq]
        · have hcv' : ¬ leafVisited skip' c.1 := fun h ↦ hcv ((hsame_v c hca).mp h)
          rw [ite_eq_right hcv', ite_eq_right hcv]
      · by_cases hv1 : leafVisited skip' c.1 <;> by_cases hv2 : leafVisited skip c.1
        · rw [ite_eq_left hv1, ite_eq_left hv2]
          refine (sum_eq_zero fun h _ ↦ ?_).trans (sum_eq_zero fun h _ ↦ ?_).symm
          · rw [activeLeaf_at_leafStart hK hH skip' hv1 h, ite_eq_right hca]
          · rw [activeLeaf_at_leafStart hK hH skip hv2 h, ite_eq_right hca]
        · rw [ite_eq_left hv1, ite_eq_right hv2]
          refine sum_eq_zero fun h _ ↦ ?_
          rw [activeLeaf_at_leafStart hK hH skip' hv1 h, ite_eq_right hca]
        · rw [ite_eq_right hv1, ite_eq_left hv2]
          refine (sum_eq_zero fun h _ ↦ ?_).symm
          rw [activeLeaf_at_leafStart hK hH skip hv2 h, ite_eq_right hca]
        · rw [ite_eq_right hv1, ite_eq_right hv2]
    have hM_zero_of_not_vis : ∀ skip : SkipConfig K L, ¬ nodeVisited skip ℓ.1 a.1 →
        massM hK H skip (alg (hardSeqReward hK H skip coins)) ℓ a = 0 := fun skip hnot ↦ by
      rw [massM_eq_sum]
      refine sum_eq_zero fun t ht ↦ ?_
      split_ifs with hca
      · exfalso
        have hcv := activeLeaf_mem_visited hK hH skip (mem_range.mp ht)
        have hnv := nodeVisited_of_div (Nat.zero_le ℓ.1) hcv
        simp only [Nat.sub_zero, hca] at hnv
        exact hnot hnv
      · rfl
    have hvis_eq : ∀ skip : SkipConfig K L,
        nodeVisited (update skip ℓ (update (skip ℓ) a true)) ℓ.1 a.1 ↔
          nodeVisited skip ℓ.1 a.1 := fun skip ↦ by
      have h1 := leafVisited_update_skip_eq skip ℓ a true (c := a.1 * K ^ ℓ.1)
        (by rw [Nat.mul_div_cancel _ (pow_pos (by omega) ℓ.1)])
      constructor
      · intro hv
        have hlf := firstLeaf_visited_of_nodeVisited hK hv
        have hlf' := h1.mp hlf
        have h2 := nodeVisited_of_div (Nat.zero_le ℓ.1) hlf'
        rw [Nat.sub_zero, Nat.mul_div_cancel _ (pow_pos (by omega) ℓ.1)] at h2
        exact h2
      · intro hv
        have hlf := firstLeaf_visited_of_nodeVisited hK hv
        have hlf' := h1.mpr hlf
        have h2 := nodeVisited_of_div (Nat.zero_le ℓ.1) hlf'
        rw [Nat.sub_zero, Nat.mul_div_cancel _ (pow_pos (by omega) ℓ.1)] at h2
        exact h2
    -- Rewrite `skipPMF` by factoring out the single coordinate `(ℓ, a)` via `Equiv.piSplitAt`!
    let cPMF := coinPMF (1 / (2 * (K : ℝ))) hq0 hq1
    have hfactor : ∀ (f : SkipConfig K L → ℝ),
        (∀ skip, f (update skip ℓ (update (skip ℓ) a true)) = f skip) →
        ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal *
            (if skip ℓ a = true then f skip else 0) =
          (1 / (2 * (K : ℝ))) *
            ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal * f skip := by
      intro f hf
      have hflip : ∀ skip : SkipConfig K L,
          f (update skip ℓ (update (skip ℓ) a false)) = f skip := fun skip ↦ by
        have h1 := hf (update skip ℓ (update (skip ℓ) a false))
        have h2 : update (update skip ℓ (update (skip ℓ) a false)) ℓ
            (update (update skip ℓ (update (skip ℓ) a false) ℓ) a true) =
            update skip ℓ (update (skip ℓ) a true) := by
          funext ℓ' a'
          by_cases hℓ' : ℓ' = ℓ
          · subst hℓ'; simp only [update_self]
            by_cases ha' : a' = a
            · subst ha'; simp
            · simp [ha']
          · simp [hℓ']
        rw [h2, hf skip] at h1
        exact h1.symm
      -- Split `∑ skip` into `skip ℓ a = true` and `skip ℓ a = false` using the involution flipping
      -- `(ℓ, a)`
      let swapBit : SkipConfig K L → SkipConfig K L := fun skip ↦
        update skip ℓ (update (skip ℓ) a (!skip ℓ a))
      have hswap_inv : Function.Involutive swapBit := fun skip ↦ by
        funext ℓ' a'
        by_cases hℓ' : ℓ' = ℓ
        · subst hℓ'; simp only [swapBit, update_self]
          by_cases ha' : a' = a
          · subst ha'; simp
          · simp [ha']
        · simp [swapBit, hℓ']
      have hpmf_ratio : ∀ skip : SkipConfig K L, skip ℓ a = true →
          (skipPMF K L hK (swapBit skip)).toReal * (1 / (2 * (K : ℝ))) =
            (skipPMF K L hK skip).toReal * (1 - 1 / (2 * (K : ℝ))) := by
        intro skip ht
        rw [skipPMF_toReal, skipPMF_toReal]
        rw [← mul_prod_erase univ _ (mem_univ ℓ), ← mul_prod_erase univ _ (mem_univ ℓ)]
        have hrest_ℓ : ∏ ℓ' ∈ univ.erase ℓ, ∏ a' : Fin (K ^ (L - ℓ'.1)),
              (cPMF (swapBit skip ℓ' a')).toReal =
            ∏ ℓ' ∈ univ.erase ℓ, ∏ a' : Fin (K ^ (L - ℓ'.1)), (cPMF (skip ℓ' a')).toReal :=
          prod_congr rfl fun ℓ' hℓ' ↦ prod_congr rfl fun a' _ ↦ by
            simp [swapBit, ne_of_mem_erase hℓ']
        rw [hrest_ℓ, ← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ _ (mem_univ a)]
        have hrest_a : ∏ a' ∈ univ.erase a, (cPMF (swapBit skip ℓ a')).toReal =
            ∏ a' ∈ univ.erase a, (cPMF (skip ℓ a')).toReal :=
          prod_congr rfl fun a' ha' ↦ by
            simp [swapBit, ne_of_mem_erase ha']
        rw [hrest_a]
        have hst : swapBit skip ℓ a = false := by simp [swapBit, ht]
        rw [hst, ht]
        simp only [cPMF, coinPMF_false_toReal, coinPMF_true_toReal]
        ring
      have hfalse_sum :
          (1 / (2 * (K : ℝ))) *
            ∑ skip : SkipConfig K L,
              (skipPMF K L hK skip).toReal * (if skip ℓ a = false then f skip else 0) =
          (1 - 1 / (2 * (K : ℝ))) *
            ∑ skip : SkipConfig K L,
              (skipPMF K L hK skip).toReal * (if skip ℓ a = true then f skip else 0) := by
        rw [mul_sum, mul_sum]
        refine Fintype.sum_equiv hswap_inv.toPerm _ _ fun skip ↦ ?_
        simp only [Function.Involutive.coe_toPerm]
        by_cases ht : skip ℓ a = true
        · have hst : swapBit skip ℓ a = false := by simp [swapBit, ht]
          simp [ht, hst]
        · have hf0 : skip ℓ a = false := Bool.eq_false_iff.mpr ht
          have hst : swapBit skip ℓ a = true := by simp [swapBit, hf0]
          have hfeq : f (swapBit skip) = f skip := by
            have : swapBit skip = update skip ℓ (update (skip ℓ) a true) := by
              simp only [swapBit, hf0, Bool.not_false]
            rw [this, hf skip]
          have hr := hpmf_ratio (swapBit skip) hst
          rw [hswap_inv skip] at hr
          simp only [hf0, hst, ↓reduceIte, hfeq]
          calc (1 / (2 * (K : ℝ))) * ((skipPMF K L hK skip).toReal * f skip)
              = ((skipPMF K L hK skip).toReal * (1 / (2 * (K : ℝ)))) * f skip := by ring
            _ = ((skipPMF K L hK (swapBit skip)).toReal * (1 - 1 / (2 * (K : ℝ)))) * f skip := by
                rw [hr]
            _ = (1 - 1 / (2 * (K : ℝ))) * ((skipPMF K L hK (swapBit skip)).toReal * f skip) := by
                ring
      have htotal : (∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal * f skip) =
          (∑ skip : SkipConfig K L,
            (skipPMF K L hK skip).toReal * (if skip ℓ a = true then f skip else 0)) +
          (∑ skip : SkipConfig K L,
            (skipPMF K L hK skip).toReal * (if skip ℓ a = false then f skip else 0)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun skip _ ↦ ?_
        cases skip ℓ a <;> simp
      rw [htotal, mul_add]
      linarith
    have hres := hfactor
      (fun skip ↦ massM hK H skip (alg (hardSeqReward hK H skip coins)) ℓ a) hM_eq
    rw [← hres]
    refine sum_congr rfl fun skip _ ↦ ?_
    by_cases hvs : nodeVisited skip ℓ.1 a.1
    · by_cases hs : skip ℓ a = true <;> simp [hvs, hs]
    · by_cases hs : skip ℓ a = true <;> simp [hvs, hs, hM_zero_of_not_vis skip hvs]
  -- Finish Case 1 by combining `hpoint_exp`, `hindep`, and `sum_massX_eq_sum_massM`.
  have hsum_eq :
      ∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)),
        ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
          (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
            (if nodeVisited ω.1 ℓ.1 a.1 ∧ ω.1 ℓ a = true then
              massM hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) ℓ a else 0) =
      (1 / (2 * (K : ℝ))) *
        ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
          (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
            ∑ i, massX hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i := by
    have hinner : ∀ (ℓ : Fin L) (a : Fin (K ^ (L - ℓ.1))),
        ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
          (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
            (if nodeVisited ω.1 ℓ.1 a.1 ∧ ω.1 ℓ a = true then
              massM hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) ℓ a else 0) =
        (1 / (2 * (K : ℝ))) *
          ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
            (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
              massM hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) ℓ a := fun ℓ a ↦ by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
      conv_rhs => rw [sum_comm, mul_sum]
      refine sum_congr rfl fun coins _ ↦ ?_
      simp_rw [hardSeqPMF_toReal, mul_assoc, mul_comm ((leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal),
        ← mul_assoc]
      rw [← sum_mul, ← sum_mul, hindep ℓ a coins]
      ring
    simp_rw [hinner, ← mul_sum]
    congr 1
    simp_rw [sum_massX_eq_sum_massM hK H, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ℓ _ ↦ sum_comm
  rw [hsum_eq] at hpoint_exp
  have hconst : (1 / (16 * ((L : ℝ) + 1))) * (1 / (2 * (K : ℝ))) =
      1 / (32 * (K : ℝ) * ((L : ℝ) + 1)) := by
    have hKpos : (0 : ℝ) < K := by positivity
    have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    field_simp; ring
  linarith [show (1 / (16 * ((L : ℝ) + 1))) * ((1 / (2 * (K : ℝ))) *
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          ∑ i, massX hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i) =
      (1 / (32 * (K : ℝ) * ((L : ℝ) + 1))) *
      ∑ ω : SkipConfig K L × LeafCoinConfig K L H,
        (hardSeqPMF K L hK Δ hΔ0 hΔ1 H ω).toReal *
          ∑ i, massX hK H ω.1 (alg (hardSeqReward hK H ω.1 ω.2)) i by rw [← mul_assoc, hconst]]


end HardSeqCase1

end

end Papers.arxiv_2310_19647
