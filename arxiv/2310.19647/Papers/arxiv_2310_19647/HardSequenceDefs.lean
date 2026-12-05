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

public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2310_19647.Defs
public import Papers.arxiv_2310_19647.TwoCoinLowerBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblivious Swap-Regret Hard Sequence Definitions (`arXiv:2310.19647`, §5.1–§5.2)

This module formalizes the `K`-ary tree indexing, Algorithm 3 (`algo:hard-sequence-oblivious`),
Lemma `lem:alternative`, and Lemma `lem:basic-expecation` from Binghui Peng and Aviad Rubinstein,
*Fast swap regret minimization and applications to approximate correlated equilibria*
(`arXiv:2310.19647`).

## Main definitions

* `Papers.arxiv_2310_19647.inOlderSibActions`: the older-sibling action set `N^+(a)` of a node
  `a` at level `ℓ < L` in the `K`-ary tree of height `L` over `n = 2 K^L` actions.
* `Papers.arxiv_2310_19647.SkipConfig`, `Papers.arxiv_2310_19647.LeafCoinConfig`,
  `Papers.arxiv_2310_19647.hardSeqPMF`: product `PMF` encoding all random skip decisions
  (`q = 1 / (2K)`) and per-leaf two-coin realizations of Algorithm 3
  (`algo:hard-sequence-oblivious`).
* `Papers.arxiv_2310_19647.nodeVisited`, `Papers.arxiv_2310_19647.hardSeqLen`,
  `Papers.arxiv_2310_19647.activeLeaf`, `Papers.arxiv_2310_19647.hardSeqReward`,
  `Papers.arxiv_2310_19647.hardSeqReward01`: execution trace, random horizon `T_ALG`, and
  raw (`[-1, 1/16]`) and rescaled (`[0, 1]`) oblivious reward sequences.
* `Papers.arxiv_2310_19647.massX`, `Papers.arxiv_2310_19647.massY`,
  `Papers.arxiv_2310_19647.massZ`, `Papers.arxiv_2310_19647.massM`: algorithm probability mass
  decompositions (`main.tex:996–1018`).

## Main results

* `Papers.arxiv_2310_19647.sum_massX_eq_sum_massM`: **Lemma `lem:alternative`** —
  `∑_i X_i = ∑_{ℓ < L} ∑_{a ∈ T_ℓ} M_a`.
* `Papers.arxiv_2310_19647.expect_hardSeqLen_eq`,
  `Papers.arxiv_2310_19647.expect_hardSeqLen_ge`: **Lemma `lem:basic-expecation`** —
  `E[T_ALG] = H * C_K^L ≥ 2^{-L} * K^L * H`.
-/

namespace Papers.arxiv_2310_19647

public section

open Finset Function Real
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### `K`-ary Tree Structure and Base-`K` Older-Sibling Partition -/

section TreeStructure

/-- Older-sibling action set `N^+(a)` for a node `a` at level `ℓ < L` (`main.tex:1011`):
actions whose leaf `b = i / 2` shares the same level-`(ℓ + 1)` parent as `a` and has a strictly
larger level-`ℓ` child index. -/
@[expose] def inOlderSibActions (K ℓ a : ℕ) {n : ℕ} (i : Fin n) : Prop :=
  (i.1 / 2) / K ^ (ℓ + 1) = a / K ∧ a % K < ((i.1 / 2) / K ^ ℓ) % K

instance (K ℓ a n : ℕ) (i : Fin n) : Decidable (inOlderSibActions K ℓ a i) := by
  unfold inOlderSibActions; infer_instance

/-- Base-`K` uniqueness lemma: for `b, b' < K^L`, `b < b'` holds iff there is a unique level
`ℓ : Fin L` where `b / K^(ℓ+1) = b' / K^(ℓ+1)` and `(b / K^ℓ) % K < (b' / K^ℓ) % K`. -/
theorem lt_iff_exists_unique_baseK_level {K L : ℕ} (hK : 2 ≤ K) {b b' : ℕ}
    (hb : b < K ^ L) (hb' : b' < K ^ L) :
    b < b' ↔
      ∃! ℓ : Fin L, b' / K ^ (ℓ.1 + 1) = b / K ^ (ℓ.1 + 1) ∧
        (b / K ^ ℓ.1) % K < (b' / K ^ ℓ.1) % K := by
  have hK0 : 0 < K := by omega
  constructor
  · intro hlt
    let S : Finset (Fin L) := univ.filter fun ℓ : Fin L ↦ b / K ^ ℓ.1 < b' / K ^ ℓ.1
    have hLpos : 0 < L := by
      by_contra hL0
      have h0 : L = 0 := by omega
      subst h0; simp at hb hb'; omega
    have hS_ne : S.Nonempty := ⟨⟨0, hLpos⟩, by simp [S, hlt]⟩
    let ℓmax : Fin L := S.max' hS_ne
    have hmax_mem : ℓmax ∈ S := S.max'_mem hS_ne
    have hdiv_lt : b / K ^ ℓmax.1 < b' / K ^ ℓmax.1 := (mem_filter.mp hmax_mem).2
    have hdiv_eq : b' / K ^ (ℓmax.1 + 1) = b / K ^ (ℓmax.1 + 1) := by
      by_cases htop : ℓmax.1 + 1 = L
      · rw [htop, Nat.div_eq_of_lt hb', Nat.div_eq_of_lt hb]
      · have hltL : ℓmax.1 + 1 < L := by omega
        let ℓnext : Fin L := ⟨ℓmax.1 + 1, hltL⟩
        have hnot : ℓnext ∉ S := fun hm ↦ by
          have hle := S.le_max' ℓnext hm
          have : ℓmax.1 + 1 ≤ ℓmax.1 := hle
          omega
        have hge : b' / K ^ (ℓmax.1 + 1) ≤ b / K ^ (ℓmax.1 + 1) := by
          simp only [S, mem_filter, mem_univ, true_and, not_lt, ℓnext] at hnot
          exact hnot
        have hle : b / K ^ (ℓmax.1 + 1) ≤ b' / K ^ (ℓmax.1 + 1) :=
          Nat.div_le_div_right hlt.le
        omega
    have hmod_lt : (b / K ^ ℓmax.1) % K < (b' / K ^ ℓmax.1) % K := by
      have h1 : b / K ^ ℓmax.1 = K * (b / K ^ (ℓmax.1 + 1)) + (b / K ^ ℓmax.1) % K := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
      have h2 : b' / K ^ ℓmax.1 = K * (b' / K ^ (ℓmax.1 + 1)) + (b' / K ^ ℓmax.1) % K := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
      rw [hdiv_eq] at h2
      omega
    refine ⟨ℓmax, ⟨hdiv_eq, hmod_lt⟩, fun ℓ' ⟨heq', hmod'⟩ ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · have hsub : ℓmax.1 = (ℓ'.1 + 1) + (ℓmax.1 - (ℓ'.1 + 1)) := by omega
      have hsame : b' / K ^ ℓmax.1 = b / K ^ ℓmax.1 := by
        rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq']
      omega
    · have hsub : ℓ'.1 = (ℓmax.1 + 1) + (ℓ'.1 - (ℓmax.1 + 1)) := by omega
      have hsame : b' / K ^ ℓ'.1 = b / K ^ ℓ'.1 := by
        rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
      rw [hsame] at hmod'
      exact lt_irrefl _ hmod'
  · rintro ⟨ℓ, ⟨heq, hmod⟩, _⟩
    have h1 : b / K ^ ℓ.1 = K * (b / K ^ (ℓ.1 + 1)) + (b / K ^ ℓ.1) % K := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    have h2 : b' / K ^ ℓ.1 = K * (b' / K ^ (ℓ.1 + 1)) + (b' / K ^ ℓ.1) % K := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    rw [heq] at h2
    have hdiv_lt : b / K ^ ℓ.1 < b' / K ^ ℓ.1 := by omega
    by_contra hge
    have : b' / K ^ ℓ.1 ≤ b / K ^ ℓ.1 := Nat.div_le_div_right (by omega)
    omega

/-- Specialization of `lt_iff_exists_unique_baseK_level` to `inOlderSibActions`. -/
theorem leaf_lt_iff_exists_unique_olderSib {K L : ℕ} (hK : 2 ≤ K)
    (c : Fin (K ^ L)) (i : Fin (2 * K ^ L)) :
    c.1 < i.1 / 2 ↔ ∃! ℓ : Fin L, inOlderSibActions K ℓ.1 (c.1 / K ^ ℓ.1) i := by
  have hi : i.1 / 2 < K ^ L := by omega
  have hbase := lt_iff_exists_unique_baseK_level hK c.2 hi
  refine hbase.trans (existsUnique_congr fun ℓ ↦ ?_)
  simp only [inOlderSibActions, pow_succ, Nat.div_div_eq_div_mul]

/-- Unique splitting level `ℓ < L` where `c` and `i / 2` diverge (valid when `c < i / 2`). -/
noncomputable def splitLevel {K L : ℕ} (c : Fin (K ^ L)) (i : Fin (2 * K ^ L)) : ℕ := by
  classical exact
    if h : ∃ ℓ : Fin L, inOlderSibActions K ℓ.1 (c.1 / K ^ ℓ.1) i then
      (Classical.choose h).1
    else L

theorem splitLevel_eq_of_olderSib {K L : ℕ} (hK : 2 ≤ K) {c : Fin (K ^ L)}
    {i : Fin (2 * K ^ L)} {ℓ : Fin L} (h : inOlderSibActions K ℓ.1 (c.1 / K ^ ℓ.1) i) :
    splitLevel c i = ℓ.1 := by
  classical
  have hex : ∃ ℓ' : Fin L, inOlderSibActions K ℓ'.1 (c.1 / K ^ ℓ'.1) i := ⟨ℓ, h⟩
  have hlt : c.1 < i.1 / 2 := by
    have h1 : (c.1 / K ^ ℓ.1) / K = c.1 / K ^ (ℓ.1 + 1) := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    exact (lt_iff_exists_unique_baseK_level hK c.2 (by omega)).mpr
      ⟨ℓ, ⟨by simpa [inOlderSibActions, h1] using h.1, h.2⟩, fun ℓ' ⟨h1', h2'⟩ ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
        · have hsub : ℓ.1 = (ℓ'.1 + 1) + (ℓ.1 - (ℓ'.1 + 1)) := by omega
          have hsame : (i.1 / 2) / K ^ ℓ.1 = c.1 / K ^ ℓ.1 := by
            rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1']
          have := h.2; rw [hsame] at this; exact lt_irrefl _ this
        · have hsub : ℓ'.1 = (ℓ.1 + 1) + (ℓ'.1 - (ℓ.1 + 1)) := by omega
          have hpar : (i.1 / 2) / K ^ (ℓ.1 + 1) = c.1 / K ^ (ℓ.1 + 1) := by
            simpa [inOlderSibActions, h1] using h.1
          have hsame : (i.1 / 2) / K ^ ℓ'.1 = c.1 / K ^ ℓ'.1 := by
            rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpar]
          rw [hsame] at h2'; exact lt_irrefl _ h2'⟩
  obtain ⟨ℓ₀, _, huniq⟩ := (leaf_lt_iff_exists_unique_olderSib hK c i).mp hlt
  have hch := Classical.choose_spec hex
  have heq : Classical.choose hex = ℓ := (huniq _ hch).trans (huniq ℓ h).symm
  simp only [splitLevel, dite_eq_left hex, heq]

theorem splitLevel_lt {K L : ℕ} (hK : 2 ≤ K) {c : Fin (K ^ L)} {i : Fin (2 * K ^ L)}
    (hlt : c.1 < i.1 / 2) : splitLevel c i < L := by
  obtain ⟨ℓ, hℓ, _⟩ := (leaf_lt_iff_exists_unique_olderSib hK c i).mp hlt
  rw [splitLevel_eq_of_olderSib hK hℓ]
  exact ℓ.2

end TreeStructure

/-! ### Algorithm 3 (`algo:hard-sequence-oblivious`): Randomness, Trace, and Rewards -/

section HardSeqDef

/-- Skip coin outcomes for all non-root nodes: `skip ℓ a = true` means after visiting node `a` at
level `ℓ < L`, Nature skips the remaining older siblings of `a` (Line `line:skip`, `q = 1/(2K)`).
-/
abbrev SkipConfig (K L : ℕ) := ∀ ℓ : Fin L, Fin (K ^ (L - ℓ.1)) → Bool

/-- Per-leaf two-coin outcomes: `leafCoins b = (iStar, flips)` gives the biased coin index and
`H` daily coin pairs for leaf `b : Fin (K^L)`. -/
abbrev LeafCoinConfig (K L H : ℕ) := Fin (K ^ L) → Fin 2 × (Fin H → Bool × Bool)

/-- Node `a` at level `ℓ ≤ L` is visited under `skip` iff no younger sibling of any ancestor of `a`
(at levels `ℓ' ≥ ℓ`) triggered a skip. -/
@[expose] def nodeVisited {K L : ℕ} (skip : SkipConfig K L) (ℓ a : ℕ) : Prop :=
  ∀ (ℓ' : Fin L), ℓ ≤ ℓ'.1 →
    ∀ k : Fin K, k.1 < (a / K ^ (ℓ'.1 - ℓ)) % K →
      ∀ hlt : ((a / K ^ (ℓ'.1 - ℓ)) / K) * K + k.1 < K ^ (L - ℓ'.1),
        skip ℓ' ⟨((a / K ^ (ℓ'.1 - ℓ)) / K) * K + k.1, hlt⟩ = false

instance {K L : ℕ} (skip : SkipConfig K L) (ℓ a : ℕ) : Decidable (nodeVisited skip ℓ a) := by
  unfold nodeVisited; infer_instance

/-- Leaf `b : Fin (K^L)` is visited under `skip`. -/
abbrev leafVisited {K L : ℕ} (skip : SkipConfig K L) (b : ℕ) : Prop :=
  nodeVisited skip 0 b

theorem nodeVisited_of_div {K L : ℕ} {skip : SkipConfig K L} {ℓ₁ ℓ₂ a : ℕ}
    (hle : ℓ₁ ≤ ℓ₂) (hv : nodeVisited skip ℓ₁ a) :
    nodeVisited skip ℓ₂ (a / K ^ (ℓ₂ - ℓ₁)) := by
  intro ℓ' hℓ' k hk hlt
  have hsub : ℓ₂ - ℓ₁ + (ℓ'.1 - ℓ₂) = ℓ'.1 - ℓ₁ := by omega
  have hdiv : (a / K ^ (ℓ₂ - ℓ₁)) / K ^ (ℓ'.1 - ℓ₂) = a / K ^ (ℓ'.1 - ℓ₁) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, hsub]
  have hk' : k.1 < (a / K ^ (ℓ'.1 - ℓ₁)) % K := by rwa [← hdiv]
  have hlt' : ((a / K ^ (ℓ'.1 - ℓ₁)) / K) * K + k.1 < K ^ (L - ℓ'.1) := by rwa [← hdiv]
  have h := hv ℓ' (by omega) k hk' hlt'
  simpa only [hdiv] using h

theorem leafVisited_iff_ancestors {K L : ℕ} (skip : SkipConfig K L)
    (b : Fin (K ^ L)) :
    leafVisited skip b.1 ↔
      ∀ (ℓ : Fin L) (k : Fin K), k.1 < (b.1 / K ^ ℓ.1) % K →
        ∀ hlt : ((b.1 / K ^ ℓ.1) / K) * K + k.1 < K ^ (L - ℓ.1),
          skip ℓ ⟨((b.1 / K ^ ℓ.1) / K) * K + k.1, hlt⟩ = false := by
  simp [leafVisited, nodeVisited]

/-- First leaf `a * K^ℓ` of a visited node `a` at level `ℓ` is always visited. -/
theorem firstLeaf_visited_of_nodeVisited {K L : ℕ} (hK : 2 ≤ K) {skip : SkipConfig K L}
    {ℓ : ℕ} {a : ℕ} (hv : nodeVisited skip ℓ a) :
    leafVisited skip (a * K ^ ℓ) := by
  have hKpos : 0 < K := by omega
  intro ℓ' _ k hk hlt
  by_cases hge : ℓ ≤ ℓ'.1
  · have hdiv : a * K ^ ℓ / K ^ ℓ'.1 = a / K ^ (ℓ'.1 - ℓ) := by
      have hpow : K ^ ℓ'.1 = K ^ ℓ * K ^ (ℓ'.1 - ℓ) := by
        rw [← pow_add, Nat.add_sub_cancel' hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (pow_pos hKpos ℓ)]
    have hk' : k.1 < (a / K ^ (ℓ'.1 - ℓ)) % K := by simpa only [Nat.sub_zero, hdiv] using hk
    have hlt' : ((a / K ^ (ℓ'.1 - ℓ)) / K) * K + k.1 < K ^ (L - ℓ'.1) := by
      simpa only [Nat.sub_zero, hdiv] using hlt
    simpa only [Nat.sub_zero, hdiv] using hv ℓ' hge k hk' hlt'
  · have hmod0 : (a * K ^ ℓ / K ^ ℓ'.1) % K = 0 := by
      have hpow : K ^ ℓ = K ^ ℓ'.1 * K ^ (ℓ - ℓ'.1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hsub_pos : 1 ≤ ℓ - ℓ'.1 := by omega
      have hpow2 : K ^ (ℓ - ℓ'.1) = K ^ (ℓ - ℓ'.1 - 1) * K := by
        rw [← pow_succ, Nat.sub_add_cancel hsub_pos]
      rw [hpow, ← mul_assoc, mul_comm (a) (K ^ ℓ'.1), mul_assoc,
        Nat.mul_div_cancel_left _ (pow_pos hKpos ℓ'.1), hpow2, ← mul_assoc,
        Nat.mul_mod_left]
    simp only [Nat.sub_zero, hmod0] at hk
    omega

/-- Key causal independence: whether leaf `c` with `c / K^ℓ ≤ a` is visited does NOT depend on
`skip ℓ a`! -/
theorem leafVisited_update_skip_eq {K L : ℕ} (skip : SkipConfig K L)
    (ℓ₀ : Fin L) (a₀ : Fin (K ^ (L - ℓ₀.1))) (v : Bool) {c : ℕ}
    (hle : c / K ^ ℓ₀.1 ≤ a₀.1) :
    leafVisited (update skip ℓ₀ (update (skip ℓ₀) a₀ v)) c ↔ leafVisited skip c := by
  simp only [leafVisited, nodeVisited, Nat.sub_zero]
  refine forall_congr' fun ℓ' ↦ forall_congr' fun _ ↦ forall_congr' fun k ↦
    forall_congr' fun hk ↦ forall_congr' fun hlt ↦ ?_
  by_cases hℓ : ℓ' = ℓ₀
  · subst hℓ
    rw [update_self]
    have hne : (⟨((c / K ^ ℓ'.1) / K) * K + k.1, hlt⟩ : Fin (K ^ (L - ℓ'.1))) ≠ a₀ := by
      intro heq
      have hval : ((c / K ^ ℓ'.1) / K) * K + k.1 = a₀.1 := congrArg Fin.val heq
      have hlt_a : ((c / K ^ ℓ'.1) / K) * K + k.1 < c / K ^ ℓ'.1 := by
        have hdm : ((c / K ^ ℓ'.1) / K) * K + (c / K ^ ℓ'.1) % K = c / K ^ ℓ'.1 := by
          rw [mul_comm]; exact Nat.div_add_mod _ _
        omega
      omega
    rw [update_of_ne hne]
  · rw [update_of_ne hℓ]

/-- Number of visited leaves strictly before `b`. -/
@[expose] def visitedLeavesBefore {K L : ℕ} (skip : SkipConfig K L) (b : ℕ) : ℕ :=
  (univ.filter fun c : Fin (K ^ L) ↦ c.1 < b ∧ leafVisited skip c.1).card

/-- Total number of visited leaves under `skip`. -/
@[expose] def totalVisitedLeaves {K L : ℕ} (skip : SkipConfig K L) : ℕ :=
  (univ.filter fun c : Fin (K ^ L) ↦ leafVisited skip c.1).card

/-- Total number of days `T_ALG` played by Algorithm 3 (`main.tex:980`). -/
@[expose] def hardSeqLen {K L : ℕ} (H : ℕ) (skip : SkipConfig K L) : ℕ :=
  H * totalVisitedLeaves skip

theorem totalVisitedLeaves_pos {K L : ℕ} (hK : 2 ≤ K) (skip : SkipConfig K L) :
    0 < totalVisitedLeaves skip := by
  have h0 : 0 < K ^ L := pow_pos (by omega) L
  refine Finset.card_pos.mpr ⟨⟨0, h0⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro ℓ' _ k hk _
  simp at hk

theorem hardSeqLen_le {K L : ℕ} (H : ℕ) (skip : SkipConfig K L) :
    hardSeqLen H skip ≤ H * K ^ L := by
  unfold hardSeqLen totalVisitedLeaves
  refine Nat.mul_le_mul_left H ?_
  calc (univ.filter fun c : Fin (K ^ L) ↦ leafVisited skip c.1).card
      ≤ (univ : Finset (Fin (K ^ L))).card := card_filter_le _ _
    _ = K ^ L := by simp

/-- Sorted list of visited leaves under `skip`. -/
@[expose] def visitedLeafList {K L : ℕ} (skip : SkipConfig K L) : List (Fin (K ^ L)) :=
  (List.finRange (K ^ L)).filter (fun c ↦ decide (leafVisited skip c.1))

theorem visitedLeafList_length {K L : ℕ} (skip : SkipConfig K L) :
    (visitedLeafList skip).length = totalVisitedLeaves skip := by
  unfold visitedLeafList totalVisitedLeaves
  have h1 : (List.finRange (K ^ L)).filter (fun c ↦ decide (leafVisited skip c.1)) =
      (List.finRange (K ^ L)).filter (fun c ↦ decide (leafVisited skip c.1)) := rfl
  have hnodup : ((List.finRange (K ^ L)).filter (fun c ↦ decide (leafVisited skip c.1))).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext c
  simp

theorem visitedLeafList_pairwise_lt {K L : ℕ} (skip : SkipConfig K L) :
    (visitedLeafList skip).Pairwise (fun c₁ c₂ ↦ c₁.1 < c₂.1) := by
  unfold visitedLeafList
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_finRange, hij]

/-- Active leaf being visited on day `t < hardSeqLen H skip` (defaults to `⟨0, _⟩` otherwise). -/
@[expose] def activeLeaf {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (t : ℕ) : Fin (K ^ L) :=
  if h : 0 < H ∧ t / H < (visitedLeafList skip).length then
    (visitedLeafList skip)[t / H]'(h.2)
  else ⟨0, pow_pos (by omega) L⟩

theorem activeLeaf_mem_visited {K L : ℕ} (hK : 2 ≤ K) {H : ℕ} (hH : 0 < H)
    (skip : SkipConfig K L) {t : ℕ} (ht : t < hardSeqLen H skip) :
    leafVisited skip (activeLeaf hK H skip t).1 := by
  have hdiv : t / H < (visitedLeafList skip).length := by
    rw [visitedLeafList_length]
    exact Nat.div_lt_of_lt_mul (by simpa [hardSeqLen, mul_comm] using ht)
  have hmem : (visitedLeafList skip)[t / H]'hdiv ∈ visitedLeafList skip := List.getElem_mem hdiv
  simp only [activeLeaf, dite_eq_left (And.intro hH hdiv)]
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem activeLeaf_eq_iff {K L : ℕ}
    (skip : SkipConfig K L) (c : Fin (K ^ L)) (hc : leafVisited skip c.1) :
    let idx := visitedLeavesBefore skip c.1
    idx < (visitedLeafList skip).length ∧
      (visitedLeafList skip)[idx]'(by
        rw [visitedLeafList_length]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
        · intro heq
          have : c ∈ univ.filter (fun x : Fin (K ^ L) ↦ x.1 < c.1 ∧ leafVisited skip x.1) := by
            rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hc⟩
          simp at this) = c := by
  have hidx_lt : visitedLeavesBefore skip c.1 < (visitedLeafList skip).length := by
    rw [visitedLeafList_length]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩
    · intro heq
      have : c ∈ univ.filter (fun x : Fin (K ^ L) ↦ x.1 < c.1 ∧ leafVisited skip x.1) := by
        rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hc⟩
      simp at this
  refine ⟨hidx_lt, ?_⟩
  have hcmem : c ∈ visitedLeafList skip := by
    simp [visitedLeafList, List.mem_finRange, hc]
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hcmem
  have hj_eq_idx : j = visitedLeavesBefore skip c.1 := by
    have hpw := visitedLeafList_pairwise_lt skip
    have hnd : (visitedLeafList skip).Nodup :=
      (List.nodup_finRange (K ^ L)).filter _
    have hcard_eq : (univ.filter fun x : Fin (K ^ L) ↦ x.1 < c.1 ∧ leafVisited skip x.1) =
        ((visitedLeafList skip).take j).toFinset := by
      ext x
      simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨hxlt, hxv⟩
        have hxmem : x ∈ visitedLeafList skip := by
          simp [visitedLeafList, List.mem_finRange, hxv]
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hxmem
        have hkj : k < j := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hjk
          · rw [hk_eq] at hj_eq; omega
          · have hlt := List.pairwise_iff_getElem.mp hpw j k hj hk hjk
            rw [hj_eq, hk_eq] at hlt; omega
        exact List.mem_iff_getElem.mpr ⟨k, by simp [hkj, Nat.lt_of_lt_of_le hkj hj.le], by
          simp [hk_eq]⟩
      · intro hxt
        obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hxt
        simp only [List.length_take, lt_min_iff] at hk
        rw [List.getElem_take] at hk_eq
        have hmem := List.getElem_mem hk.2
        rw [hk_eq] at hmem
        have hxv : leafVisited skip x.1 := by simpa [visitedLeafList] using hmem
        have hlt := List.pairwise_iff_getElem.mp hpw k j hk.2 hj hk.1
        rw [hk_eq, hj_eq] at hlt
        exact ⟨hlt, hxv⟩
    unfold visitedLeavesBefore
    rw [hcard_eq, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist j _)),
      List.length_take, min_eq_left hj.le]
  subst hj_eq_idx
  exact hj_eq

theorem activeLeaf_at_leafStart {K L : ℕ} (hK : 2 ≤ K) {H : ℕ} (hH : 0 < H)
    (skip : SkipConfig K L) {c : Fin (K ^ L)} (hc : leafVisited skip c.1) (h : Fin H) :
    activeLeaf hK H skip (H * visitedLeavesBefore skip c.1 + h.1) = c := by
  have hspec := activeLeaf_eq_iff skip c hc
  have hdiv : (H * visitedLeavesBefore skip c.1 + h.1) / H = visitedLeavesBefore skip c.1 := by
    rw [Nat.mul_add_div hH, Nat.div_eq_of_lt h.2, add_zero]
  simp only [activeLeaf, hdiv, dite_eq_left (And.intro hH hspec.1)]
  exact hspec.2

/-- Partition of `range (hardSeqLen H skip)` by visited leaves `c` and within-leaf days `h < H`. -/
theorem sum_range_hardSeqLen {K L : ℕ} (hK : 2 ≤ K) (H : ℕ)
    (skip : SkipConfig K L) (f : ℕ → ℝ) :
    ∑ t ∈ range (hardSeqLen H skip), f t =
      ∑ c : Fin (K ^ L), if leafVisited skip c.1 then
        ∑ h : Fin H, f (H * visitedLeavesBefore skip c.1 + h.1)
      else 0 := by
  let V : Finset (Fin (K ^ L)) := univ.filter fun c ↦ leafVisited skip c.1
  have hsum_V : (∑ c : Fin (K ^ L), if leafVisited skip c.1 then
        ∑ h : Fin H, f (H * visitedLeavesBefore skip c.1 + h.1) else 0) =
      ∑ c ∈ V, ∑ h : Fin H, f (H * visitedLeavesBefore skip c.1 + h.1) := by
    rw [sum_filter]
  rw [hsum_V]
  have hbi : ∑ t ∈ range (hardSeqLen H skip), f t =
      ∑ idx ∈ range (totalVisitedLeaves skip), ∑ h : Fin H, f (H * idx + h.1) := by
    unfold hardSeqLen
    have hmul : ∀ m, ∑ t ∈ range (H * m), f t =
        ∑ idx ∈ range m, ∑ h : Fin H, f (H * idx + h.1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
          congr 1
          exact (Fin.sum_univ_eq_sum_range (fun u ↦ f (H * m + u)) H).symm
    exact hmul (totalVisitedLeaves skip)
  rw [hbi]
  refine Finset.sum_nbij (fun idx ↦
      if h : idx < (visitedLeafList skip).length then (visitedLeafList skip)[idx]'h
      else ⟨0, pow_pos (by omega) L⟩) ?_ ?_ ?_ ?_
  · intro idx hidx
    have hlt : idx < (visitedLeafList skip).length := by
      rw [visitedLeafList_length]; exact mem_range.mp hidx
    simp only [dite_eq_left hlt, V, mem_filter, mem_univ, true_and]
    have hmem := List.getElem_mem hlt
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  · intro i hi j hj heq
    have hi' : i < (visitedLeafList skip).length := by
      rw [visitedLeafList_length]; exact mem_range.mp hi
    have hj' : j < (visitedLeafList skip).length := by
      rw [visitedLeafList_length]; exact mem_range.mp hj
    simp only [dite_eq_left hi', dite_eq_left hj'] at heq
    have hnd : (visitedLeafList skip).Nodup := (List.nodup_finRange _).filter _
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  · intro c hc
    have hcv : leafVisited skip c.1 := (mem_filter.mp hc).2
    have hspec := activeLeaf_eq_iff skip c hcv
    refine ⟨visitedLeavesBefore skip c.1, mem_range.mpr (by
      rw [← visitedLeafList_length]; exact hspec.1), ?_⟩
    simp only [dite_eq_left hspec.1, hspec.2]
  · intro idx hidx
    have hlt : idx < (visitedLeafList skip).length := by
      rw [visitedLeafList_length]; exact mem_range.mp hidx
    simp only [dite_eq_left hlt]
    set c := (visitedLeafList skip)[idx]'hlt
    have hcv : leafVisited skip c.1 :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hlt)).2
    have hspec := activeLeaf_eq_iff skip c hcv
    have hnd : (visitedLeafList skip).Nodup := (List.nodup_finRange _).filter _
    have hidx_eq : visitedLeavesBefore skip c.1 = idx :=
      (List.Nodup.getElem_inj_iff hnd).mp hspec.2
    rw [hidx_eq]

/-- Reward vector produced by Algorithm 3 (`algo:hard-sequence-oblivious`) at day `t` for action
`i : Fin (2 * K^L)`. Rewards lie in `[-1, 1/16]` during `t < T_ALG` and are `0` for `t ≥ T_ALG`. -/
@[expose] noncomputable def hardSeqReward {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) (t : ℕ) (i : Fin (2 * K ^ L)) : ℝ :=
  if t < hardSeqLen H skip then
    let c := activeLeaf hK H skip t
    if i.1 / 2 < c.1 then -1
    else if i.1 / 2 = c.1 then
      if hH : 0 < H then
        let pair := (coins c).2 ⟨t % H, Nat.mod_lt t hH⟩
        let bit := if i.1 % 2 = 0 then pair.1 else pair.2
        ((L : ℝ) + boolReward bit) / (16 * ((L : ℝ) + 1))
      else 0
    else
      ((L : ℝ) - ((splitLevel c i : ℝ) + 1)) / (16 * ((L : ℝ) + 1))
  else 0

theorem hardSeqReward_mem_Icc {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) (t : ℕ) (i : Fin (2 * K ^ L)) :
    hardSeqReward hK H skip coins t i ∈ Set.Icc (-1 : ℝ) (1 / 16) := by
  unfold hardSeqReward
  by_cases ht : t < hardSeqLen H skip
  · rw [ite_eq_left ht]
    dsimp only
    by_cases hlt : i.1 / 2 < (activeLeaf hK H skip t).1
    · rw [ite_eq_left hlt]; constructor <;> norm_num
    · rw [ite_eq_right hlt]
      by_cases heq : i.1 / 2 = (activeLeaf hK H skip t).1
      · rw [ite_eq_left heq]
        by_cases hH : 0 < H
        · rw [dite_eq_left hH]
          have hpos : (0 : ℝ) < 16 * ((L : ℝ) + 1) := by positivity
          set bit := if i.1 % 2 = 0 then
            ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t hH⟩).1
            else ((coins (activeLeaf hK H skip t)).2 ⟨t % H, Nat.mod_lt t hH⟩).2
          have hbr : boolReward bit ∈ Set.Icc (0 : ℝ) 1 := boolReward_mem_Icc bit
          constructor
          · exact le_trans (by norm_num) (div_nonneg (by linarith [hbr.1]) hpos.le)
          · rw [div_le_div_iff₀ hpos (by norm_num)]; linarith [hbr.2]
        · rw [dite_eq_right hH]; constructor <;> norm_num
      · rw [ite_eq_right heq]
        have hgt : (activeLeaf hK H skip t).1 < i.1 / 2 := by omega
        have hsl : splitLevel (activeLeaf hK H skip t) i < L := splitLevel_lt hK hgt
        have hslR : (splitLevel (activeLeaf hK H skip t) i : ℝ) + 1 ≤ (L : ℝ) := by
          exact_mod_cast hsl
        have hpos : (0 : ℝ) < 16 * ((L : ℝ) + 1) := by positivity
        constructor
        · exact le_trans (by norm_num) (div_nonneg (by linarith) hpos.le)
        · rw [div_le_div_iff₀ hpos (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) (splitLevel (activeLeaf hK H skip t) i)]
  · rw [ite_eq_right ht]; constructor <;> norm_num

/-- `[0, 1]`-rescaled reward sequence `r' = (r + 1) / 2` corresponding to `hardSeqReward`. -/
@[expose] noncomputable def hardSeqReward01 {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) (t : ℕ) (i : Fin (2 * K ^ L)) : ℝ :=
  (hardSeqReward hK H skip coins t i + 1) / 2

theorem hardSeqReward01_mem_Icc {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) (t : ℕ) (i : Fin (2 * K ^ L)) :
    hardSeqReward01 hK H skip coins t i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := hardSeqReward_mem_Icc hK H skip coins t i
  unfold hardSeqReward01
  constructor <;> linarith [h.1, h.2]

/-- Single-leaf joint `PMF` over `(iStar, flips)` for the two-coin game. -/
@[expose] noncomputable def leafCoinPMF (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (H : ℕ) :
    PMF (Fin 2 × (Fin H → Bool × Bool)) :=
  (uniformOfFintype (Fin 2)).bind fun iStar ↦
    (twoCoinSeqPMF Δ hΔ0 hΔ1 H iStar).map fun r ↦ (iStar, r)

/-- Independent skip-coin `PMF` with skip probability `q = 1 / (2K)` at every node of levels
`0, …, L - 1`. -/
@[expose] noncomputable def skipPMF (K L : ℕ) (hK : 2 ≤ K) : PMF (SkipConfig K L) :=
  have hq0 : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) := by positivity
  have hq1 : 1 / (2 * (K : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * K by omega)
  Cslib.Probability.PMF.pi fun ℓ : Fin L ↦
    Cslib.Probability.PMF.pi fun _ : Fin (K ^ (L - ℓ.1)) ↦
      coinPMF (1 / (2 * (K : ℝ))) hq0 hq1

/-- Independent product `PMF` over all leaves' two-coin realizations. -/
@[expose] noncomputable def leafCoinsPMF (K L : ℕ) (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    (H : ℕ) : PMF (LeafCoinConfig K L H) :=
  Cslib.Probability.PMF.pi fun _ : Fin (K ^ L) ↦ leafCoinPMF Δ hΔ0 hΔ1 H

/-- Full oblivious distribution of Algorithm 3 (`algo:hard-sequence-oblivious`): independent product
of `skipPMF` and `leafCoinsPMF`. -/
noncomputable def hardSeqPMF (K L : ℕ) (hK : 2 ≤ K) (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    (H : ℕ) : PMF (SkipConfig K L × LeafCoinConfig K L H) :=
  (skipPMF K L hK).bind fun skip ↦
    (leafCoinsPMF K L Δ hΔ0 hΔ1 H).map fun coins ↦ (skip, coins)

theorem hardSeqPMF_toReal {K L : ℕ} (hK : 2 ≤ K) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20)
    (H : ℕ) (skip : SkipConfig K L) (coins : LeafCoinConfig K L H) :
    (hardSeqPMF K L hK Δ hΔ0 hΔ1 H (skip, coins)).toReal =
      (skipPMF K L hK skip).toReal * (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal := by
  unfold hardSeqPMF
  rw [PMF.bind_apply, tsum_eq_single skip]
  · rw [PMF.map_apply, tsum_eq_single coins]
    · simp [ENNReal.toReal_mul]
    · intro c' hc'; rw [ite_eq_right fun h ↦ hc' (Prod.mk.inj h).2.symm]
  · intro s' hs'
    rw [PMF.map_apply, tsum_fintype, mul_eq_zero]
    right
    exact sum_eq_zero fun c' _ ↦ ite_eq_right fun h ↦ hs' (Prod.mk.inj h).1.symm

end HardSeqDef

/-! ### Lemma `lem:alternative` and Lemma `lem:basic-expecation` -/

section MassAndLength

/-- Probability mass `X_i` placed on action `i` strictly before visiting its leaf `i / 2`. -/
@[expose] def massX {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) (i : Fin (2 * K ^ L)) : ℝ :=
  ∑ t ∈ range (hardSeqLen H skip), if (activeLeaf hK H skip t).1 < i.1 / 2 then p t i else 0

/-- Probability mass `Y_i` placed on action `i` while visiting its leaf `i / 2`. -/
@[expose] def massY {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) (i : Fin (2 * K ^ L)) : ℝ :=
  ∑ t ∈ range (hardSeqLen H skip), if (activeLeaf hK H skip t).1 = i.1 / 2 then p t i else 0

/-- Probability mass `Z_i` placed on action `i` strictly after visiting its leaf `i / 2`. -/
@[expose] def massZ {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) (i : Fin (2 * K ^ L)) : ℝ :=
  ∑ t ∈ range (hardSeqLen H skip), if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0

/-- Older-sibling mass `M_a` placed on `N^+(a)` while visiting node `a` at level `ℓ < L`
(`eq:m-a`, `main.tex:1016`). -/
@[expose] def massM {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) (ℓ : Fin L) (a : Fin (K ^ (L - ℓ.1))) : ℝ :=
  ∑ t ∈ range (hardSeqLen H skip),
    if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then
      ∑ i : Fin (2 * K ^ L), if inOlderSibActions K ℓ.1 a.1 i then p t i else 0
    else 0

theorem sum_massXYZ_eq_hardSeqLen {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    {p : ℕ → Fin (2 * K ^ L) → ℝ} (hp1 : ∀ t < hardSeqLen H skip, ∑ i, p t i = 1) :
    (∑ i, massX hK H skip p i) + (∑ i, massY hK H skip p i) + (∑ i, massZ hK H skip p i) =
      (hardSeqLen H skip : ℝ) := by
  simp only [massX, massY, massZ, ← sum_add_distrib]
  rw [sum_comm]
  calc ∑ t ∈ range (hardSeqLen H skip), ∑ i : Fin (2 * K ^ L),
          ((if (activeLeaf hK H skip t).1 < i.1 / 2 then p t i else 0) +
            (if (activeLeaf hK H skip t).1 = i.1 / 2 then p t i else 0) +
            (if i.1 / 2 < (activeLeaf hK H skip t).1 then p t i else 0))
      = ∑ t ∈ range (hardSeqLen H skip), ∑ i : Fin (2 * K ^ L), p t i := by
        refine sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ ?_
        rcases lt_trichotomy (activeLeaf hK H skip t).1 (i.1 / 2) with h1 | h2 | h3
        · have hne : ¬ (activeLeaf hK H skip t).1 = i.1 / 2 := ne_of_lt h1
          have hgt : ¬ i.1 / 2 < (activeLeaf hK H skip t).1 := not_lt_of_gt h1
          simp [h1, hne, hgt]
        · simp [h2]
        · have hlt : ¬ (activeLeaf hK H skip t).1 < i.1 / 2 := not_lt_of_gt h3
          have hne : ¬ (activeLeaf hK H skip t).1 = i.1 / 2 := ne_of_gt h3
          simp [h3, hlt, hne]
    _ = ∑ _t ∈ range (hardSeqLen H skip), (1 : ℝ) :=
        sum_congr rfl fun t ht ↦ hp1 t (mem_range.mp ht)
    _ = (hardSeqLen H skip : ℝ) := by simp

/-- **Lemma `lem:alternative`** (`arXiv:2310.19647`, Section 5.2 & Appendix C, `main.tex:1024`):
`∑_{i ∈ [n]} X_i = ∑_{ℓ < L} ∑_{a ∈ T_ℓ} M_a`. -/
theorem sum_massX_eq_sum_massM {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) :
    ∑ i, massX hK H skip p i = ∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)), massM hK H skip p ℓ a := by
  have hKpos : 0 < K := by omega
  simp only [massX, massM]
  rw [sum_comm]
  have hrhs : (∑ ℓ : Fin L, ∑ a : Fin (K ^ (L - ℓ.1)), ∑ t ∈ range (hardSeqLen H skip),
        if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then
          ∑ i : Fin (2 * K ^ L), if inOlderSibActions K ℓ.1 a.1 i then p t i else 0
        else 0) =
      ∑ t ∈ range (hardSeqLen H skip), ∑ i : Fin (2 * K ^ L),
        ∑ ℓ : Fin L, if inOlderSibActions K ℓ.1 ((activeLeaf hK H skip t).1 / K ^ ℓ.1) i then
          p t i else 0 := by
    have h1 : ∀ ℓ : Fin L,
        (∑ a : Fin (K ^ (L - ℓ.1)), ∑ t ∈ range (hardSeqLen H skip),
          if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then
            ∑ i : Fin (2 * K ^ L), if inOlderSibActions K ℓ.1 a.1 i then p t i else 0
          else 0) =
        ∑ t ∈ range (hardSeqLen H skip), ∑ i : Fin (2 * K ^ L),
          if inOlderSibActions K ℓ.1 ((activeLeaf hK H skip t).1 / K ^ ℓ.1) i then p t i else 0 :=
      fun ℓ ↦ by
        rw [sum_comm]
        refine sum_congr rfl fun t _ ↦ ?_
        have hlt : (activeLeaf hK H skip t).1 / K ^ ℓ.1 < K ^ (L - ℓ.1) := by
          refine Nat.div_lt_of_lt_mul ?_
          rw [← pow_add, Nat.add_sub_cancel' ℓ.2.le]
          exact (activeLeaf hK H skip t).2
        let a₀ : Fin (K ^ (L - ℓ.1)) := ⟨(activeLeaf hK H skip t).1 / K ^ ℓ.1, hlt⟩
        rw [Finset.sum_eq_single a₀]
        · simp [a₀]
        · intro a _ hne
          rw [ite_eq_right fun heq ↦ hne (Fin.ext heq.symm)]
        · intro hnot; exact False.elim (hnot (mem_univ a₀))
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ sum_comm
  rw [hrhs]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : (activeLeaf hK H skip t).1 < i.1 / 2
  · rw [ite_eq_left hlt]
    obtain ⟨ℓ₀, hℓ₀, huniq⟩ :=
      (leaf_lt_iff_exists_unique_olderSib hK (activeLeaf hK H skip t) i).mp hlt
    rw [Finset.sum_eq_single ℓ₀]
    · exact (ite_eq_left hℓ₀).symm
    · intro ℓ _ hne
      exact ite_eq_right fun hℓ ↦ hne (huniq ℓ hℓ)
    · intro hnot; exact False.elim (hnot (mem_univ ℓ₀))
  · rw [ite_eq_right hlt]
    symm
    refine sum_eq_zero fun ℓ _ ↦ ite_eq_right fun hℓ ↦ ?_
    exact hlt ((leaf_lt_iff_exists_unique_olderSib hK (activeLeaf hK H skip t) i).mpr
      ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ by
        have h1 := splitLevel_eq_of_olderSib hK hℓ
        have h2 := splitLevel_eq_of_olderSib hK hℓ'
        exact Fin.ext (h2.symm.trans h1)⟩)

/-- Helper constant `C_K = ∑_{k < K} (1 - 1 / (2K))^k` from Lemma `lem:basic-expecation`
(`main.tex:1195`). -/
@[expose] noncomputable def skipFactor (K : ℕ) : ℝ :=
  ∑ k : Fin K, (1 - 1 / (2 * (K : ℝ))) ^ k.1

theorem skipFactor_ge {K : ℕ} (hK : 2 ≤ K) : (K : ℝ) / 2 ≤ skipFactor K := by
  unfold skipFactor
  have hq0 : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) := by positivity
  have hq1 : 1 / (2 * (K : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * K by omega)
  have hterm : ∀ k : Fin K, (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (K : ℝ))) ^ k.1 := fun k ↦ by
    have hbern : 1 - (k.1 : ℝ) * (1 / (2 * (K : ℝ))) ≤ (1 - 1 / (2 * (K : ℝ))) ^ k.1 := by
      have h := one_add_mul_le_pow (a := -(1 / (2 * (K : ℝ)))) (by linarith) k.1
      have h1 : 1 + -(1 / (2 * (K : ℝ))) = 1 - 1 / (2 * (K : ℝ)) := by ring
      rw [h1] at h; linarith
    have hk_le : (k.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.2.le
    have hmul : (k.1 : ℝ) * (1 / (2 * (K : ℝ))) ≤ 1 / 2 := by
      have hKpos : (0 : ℝ) < K := by positivity
      calc (k.1 : ℝ) * (1 / (2 * (K : ℝ))) ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_right hk_le hq0
        _ = 1 / 2 := by field_simp
    linarith
  calc (K : ℝ) / 2 = ∑ _k : Fin K, (1 / 2 : ℝ) := by simp; ring
    _ ≤ ∑ k : Fin K, (1 - 1 / (2 * (K : ℝ))) ^ k.1 := sum_le_sum fun k _ ↦ hterm k

/-- Exact probability that leaf `b : Fin (K^L)` is visited under `skipPMF K L hK`. -/
theorem prob_leafVisited_eq {K L : ℕ} (hK : 2 ≤ K) (b : Fin (K ^ L)) :
    ∑ skip : SkipConfig K L,
      (skipPMF K L hK skip).toReal * (if leafVisited skip b.1 then (1 : ℝ) else 0) =
      ∏ ℓ : Fin L, (1 - 1 / (2 * (K : ℝ))) ^ ((b.1 / K ^ ℓ.1) % K) := by
  have hq0 : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) := by positivity
  have hq1 : 1 / (2 * (K : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * K by omega)
  let cPMF := coinPMF (1 / (2 * (K : ℝ))) hq0 hq1
  have hchar : ∀ skip : SkipConfig K L,
      (skipPMF K L hK skip).toReal * (if leafVisited skip b.1 then (1 : ℝ) else 0) =
      ∏ ℓ : Fin L, ∏ a : Fin (K ^ (L - ℓ.1)),
        (cPMF (skip ℓ a)).toReal *
          if a.1 / K = (b.1 / K ^ ℓ.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ.1) % K then
            if skip ℓ a = false then (1 : ℝ) else 0
          else 1 := fun skip ↦ by
    have hpmf : (skipPMF K L hK skip).toReal =
        ∏ ℓ : Fin L, ∏ a : Fin (K ^ (L - ℓ.1)), (cPMF (skip ℓ a)).toReal := by
      simp only [skipPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, cPMF]
    rw [hpmf]
    have hprod_ind : (if leafVisited skip b.1 then (1 : ℝ) else 0) =
        ∏ ℓ : Fin L, ∏ a : Fin (K ^ (L - ℓ.1)),
          if a.1 / K = (b.1 / K ^ ℓ.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ.1) % K then
            if skip ℓ a = false then (1 : ℝ) else 0
          else 1 := by
      by_cases hv : leafVisited skip b.1
      · rw [ite_eq_left hv]
        symm
        refine prod_eq_one fun ℓ _ ↦ prod_eq_one fun a _ ↦ ?_
        split_ifs with hc hf
        · rfl
        · exfalso
          have ha_eq : ((b.1 / K ^ ℓ.1) / K) * K + a.1 % K = a.1 := by
            rw [← hc.1, mul_comm]; exact Nat.div_add_mod a.1 K
          have hklt : a.1 % K < K := Nat.mod_lt a.1 (by omega)
          have hfalse := hv ℓ (Nat.zero_le _) ⟨a.1 % K, hklt⟩
            (by simpa only [Nat.sub_zero] using hc.2)
            (by simpa only [Nat.sub_zero, ha_eq] using a.2)
          have hfin : (⟨((b.1 / K ^ (ℓ.1 - 0)) / K) * K + a.1 % K,
              by simpa only [Nat.sub_zero, ha_eq] using a.2⟩ : Fin (K ^ (L - ℓ.1))) = a :=
            Fin.ext (by simpa only [Nat.sub_zero] using ha_eq)
          rw [hfin] at hfalse
          exact hf hfalse
        · rfl
      · rw [ite_eq_right hv]
        simp only [leafVisited, nodeVisited, Nat.sub_zero, not_forall] at hv
        obtain ⟨ℓ₀, _, k₀, hk₀, hlt₀, hne⟩ := hv
        let a₀ : Fin (K ^ (L - ℓ₀.1)) := ⟨((b.1 / K ^ ℓ₀.1) / K) * K + k₀.1, hlt₀⟩
        have hzero_inner : (∏ a : Fin (K ^ (L - ℓ₀.1)),
            if a.1 / K = (b.1 / K ^ ℓ₀.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ₀.1) % K then
              if skip ℓ₀ a = false then (1 : ℝ) else 0
            else 1) = 0 := by
          refine prod_eq_zero (mem_univ a₀) ?_
          have hdiv : a₀.1 / K = (b.1 / K ^ ℓ₀.1) / K := by
            simp only [a₀]
            rw [mul_comm _ K, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt k₀.2, add_zero]
          have hmod : a₀.1 % K = k₀.1 := by
            simp only [a₀, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₀.2]
          rw [ite_eq_left ⟨hdiv, hmod ▸ hk₀⟩, ite_eq_right hne]
        exact (prod_eq_zero (mem_univ ℓ₀) hzero_inner).symm
    rw [hprod_ind, ← prod_mul_distrib]
    refine prod_congr rfl fun ℓ _ ↦ (prod_mul_distrib).symm
  simp_rw [hchar]
  rw [← Fintype.prod_sum (fun (ℓ : Fin L) (g : Fin (K ^ (L - ℓ.1)) → Bool) ↦
    ∏ a : Fin (K ^ (L - ℓ.1)), (cPMF (g a)).toReal *
      if a.1 / K = (b.1 / K ^ ℓ.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ.1) % K then
        if g a = false then (1 : ℝ) else 0
      else 1)]
  refine prod_congr rfl fun ℓ _ ↦ ?_
  rw [← Fintype.prod_sum (fun (a : Fin (K ^ (L - ℓ.1))) (x : Bool) ↦
    (cPMF x).toReal *
      if a.1 / K = (b.1 / K ^ ℓ.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ.1) % K then
        if x = false then (1 : ℝ) else 0
      else 1)]
  have hinner : ∀ a : Fin (K ^ (L - ℓ.1)),
      (∑ x : Bool, (cPMF x).toReal *
        if a.1 / K = (b.1 / K ^ ℓ.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ.1) % K then
          if x = false then (1 : ℝ) else 0
        else 1) =
      if a.1 / K = (b.1 / K ^ ℓ.1) / K ∧ a.1 % K < (b.1 / K ^ ℓ.1) % K then
        1 - 1 / (2 * (K : ℝ))
      else 1 := fun a ↦ by
    split_ifs with hc
    · simp [cPMF, coinPMF_false_toReal]
    · simp only [mul_one, cPMF, Fintype.sum_bool, coinPMF_true_toReal, coinPMF_false_toReal]
      ring
  simp_rw [hinner]
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  congr 1
  conv_rhs => rw [← Finset.card_range ((b.1 / K ^ ℓ.1) % K)]
  refine Finset.card_bij (fun (a : Fin (K ^ (L - ℓ.1))) _ ↦ a.1 % K) ?_ ?_ ?_
  · intro a ha; exact mem_range.mpr (mem_filter.mp ha).2.2
  · intro a₁ ha₁ a₂ ha₂ hmod
    have h1 := (mem_filter.mp ha₁).2.1
    have h2 := (mem_filter.mp ha₂).2.1
    refine Fin.ext ?_
    have e1 := Nat.div_add_mod a₁.1 K
    have e2 := Nat.div_add_mod a₂.1 K
    rw [h1, ← h2] at e1
    omega
  · intro r hr
    have hrlt : r < (b.1 / K ^ ℓ.1) % K := mem_range.mp hr
    have hrK : r < K := lt_trans hrlt (Nat.mod_lt _ (by omega))
    have halt : ((b.1 / K ^ ℓ.1) / K) * K + r < K ^ (L - ℓ.1) := by
      have h1 : ((b.1 / K ^ ℓ.1) / K) * K + r < b.1 / K ^ ℓ.1 := by
        have e := Nat.div_add_mod (b.1 / K ^ ℓ.1) K; rw [mul_comm] at e; omega
      have h2 : b.1 / K ^ ℓ.1 < K ^ (L - ℓ.1) := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← pow_add, Nat.add_sub_cancel' ℓ.2.le]; exact b.2
      omega
    refine ⟨⟨((b.1 / K ^ ℓ.1) / K) * K + r, halt⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [mul_comm _ K, Nat.mul_add_div (by omega : 0 < K), Nat.div_eq_of_lt hrK, add_zero]
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrK, hrlt]
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrK]

/-- **Lemma `lem:basic-expecation`** (`arXiv:2310.19647`, Section 5.2 & Appendix C,
`main.tex:1194–1199`):
`E[T_ALG] = H * C_K^L`, where `C_K = ∑_{k < K} (1 - 1 / (2K))^k`. -/
theorem expect_hardSeqLen_eq {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) :
    ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal * (hardSeqLen H skip : ℝ) =
      (H : ℝ) * (skipFactor K) ^ L := by
  have hlen : ∀ skip : SkipConfig K L,
      (hardSeqLen H skip : ℝ) =
        (H : ℝ) * ∑ b : Fin (K ^ L), if leafVisited skip b.1 then 1 else 0 :=
    fun skip ↦ by
      unfold hardSeqLen totalVisitedLeaves
      rw [Nat.cast_mul, Finset.card_filter, Nat.cast_sum]
      congr 1; refine sum_congr rfl fun b _ ↦ by split_ifs <;> simp
  simp_rw [hlen, ← mul_assoc, mul_comm _ (H : ℝ), mul_assoc, ← mul_sum]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [prob_leafVisited_eq hK]
  -- Reindex `b : Fin (K^L)` as base-`K` digit tuples `d : Fin L → Fin K`
  let baseKEquiv : (Fin L → Fin K) ≃ Fin (K ^ L) :=
    { toFun := fun d ↦ ⟨∑ ℓ : Fin L, d ℓ * K ^ ℓ.1, by
        have hbd : ∀ m (f : Fin m → Fin K), ∑ j : Fin m, (f j).1 * K ^ j.1 < K ^ m := by
          intro m f
          induction m with
          | zero => simp
          | succ m ih =>
              rw [Fin.sum_univ_castSucc]
              have h1 := ih (fun j ↦ f j.castSucc)
              have h2 : (f (Fin.last m)).1 + 1 ≤ K := (f (Fin.last m)).2
              have h3 : ((f (Fin.last m)).1 + 1) * K ^ m ≤ K ^ (m + 1) := by
                rw [pow_succ']; exact Nat.mul_le_mul_right _ h2
              simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
              nlinarith
        exact hbd L d⟩
      invFun := fun b ℓ ↦ ⟨(b.1 / K ^ ℓ.1) % K, Nat.mod_lt _ (by omega)⟩
      left_inv := fun d ↦ by
        funext ℓ
        refine Fin.ext ?_
        have hsplit : ∀ m (f : Fin m → Fin K) (j : Fin m),
            ((∑ i : Fin m, (f i).1 * K ^ i.1) / K ^ j.1) % K = (f j).1 := by
          intro m f j
          induction m with
          | zero => exact Fin.elim0 j
          | succ m ih =>
              rw [Fin.sum_univ_succ]
              cases j using Fin.cases with
              | zero =>
                  simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
                  have hdiv : K ∣ ∑ i : Fin m, (f i.succ).1 * K ^ (i.1 + 1) :=
                    Finset.dvd_sum fun i _ ↦ by
                      rw [pow_succ', ← mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_left K _) _
                  obtain ⟨q, hq⟩ := hdiv
                  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).2]
              | succ j =>
                  have hrew : ∑ i : Fin m, (f i.succ).1 * K ^ (i.1 + 1) =
                      (∑ i : Fin m, (f i.succ).1 * K ^ i.1) * K := by
                    rw [sum_mul]; refine sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
                  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
                  rw [pow_succ', ← Nat.div_div_eq_div_mul, hrew,
                    Nat.add_mul_div_right _ _ (by omega : 0 < K),
                    Nat.div_eq_of_lt (f 0).2, zero_add]
                  exact ih (fun i ↦ f i.succ) j
        exact hsplit L d ℓ
      right_inv := fun b ↦ by
        refine Fin.ext ?_
        have hrec : ∀ m (x : ℕ), x < K ^ m → ∑ j : Fin m, ((x / K ^ j.1) % K) * K ^ j.1 = x := by
          intro m
          induction m with
          | zero => intro x hx; simp at hx ⊢; omega
          | succ m ih =>
              intro x hx
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
              have hrew : ∑ j : Fin m, ((x / K ^ (j.1 + 1)) % K) * K ^ (j.1 + 1) =
                  (∑ j : Fin m, (((x / K) / K ^ j.1) % K) * K ^ j.1) * K := by
                rw [sum_mul]
                refine sum_congr rfl fun j _ ↦ by
                  rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_assoc, mul_comm K (K ^ j.1),
                    ← mul_assoc]
              rw [hrew, ih (x / K) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))]
              rw [mul_comm (x / K) K, add_comm]
              exact Nat.div_add_mod x K
        exact hrec L b.1 b.2 }
  rw [Fintype.sum_equiv baseKEquiv.symm
      (fun b : Fin (K ^ L) ↦ ∏ ℓ : Fin L, (1 - 1 / (2 * (K : ℝ))) ^ ((b.1 / K ^ ℓ.1) % K))
      (fun d : Fin L → Fin K ↦ ∏ ℓ : Fin L, (1 - 1 / (2 * (K : ℝ))) ^ (d ℓ).1) (fun _ ↦ rfl)]
  rw [← Fintype.prod_sum (fun (_ : Fin L) (k : Fin K) ↦ (1 - 1 / (2 * (K : ℝ))) ^ k.1)]
  simp [skipFactor]

/-- Lower bound of **Lemma `lem:basic-expecation`** (`main.tex:1198`):
`E[T_ALG] ≥ 2^{-L} * K^L * H`. -/
theorem expect_hardSeqLen_ge {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) :
    (2 : ℝ)⁻¹ ^ L * (K : ℝ) ^ L * (H : ℝ) ≤
      ∑ skip : SkipConfig K L, (skipPMF K L hK skip).toReal * (hardSeqLen H skip : ℝ) := by
  rw [expect_hardSeqLen_eq hK H]
  have hpow : ((K : ℝ) / 2) ^ L ≤ (skipFactor K) ^ L :=
    pow_le_pow_left₀ (by positivity) (skipFactor_ge hK) L
  have hrew : (2 : ℝ)⁻¹ ^ L * (K : ℝ) ^ L = ((K : ℝ) / 2) ^ L := by
    rw [div_eq_mul_inv, mul_pow, mul_comm]
  rw [hrew, mul_comm (((K : ℝ) / 2) ^ L)]
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg H)

/-- A causal online algorithm on `[-1, 1]`-bounded rewards (equivalently `IsCausalOnlineAlg 1`
under the affine rescaling `r01 ↦ 2 * r01 - 1`). -/
abbrev IsCausalOnlineAlgSigned {ι : Type*} [Fintype ι]
    (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ) : Prop :=
  IsCausalOnlineAlg 1 (fun r01 ↦ alg (fun s i ↦ 2 * r01 s i - 1))

theorem IsCausalOnlineAlgSigned.nonneg {ι : Type*} [Fintype ι]
    {alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (halg : IsCausalOnlineAlgSigned alg)
    {r : ℕ → ι → ℝ} {t : ℕ} (hr : ∀ s < t, ∀ i, r s i ∈ Set.Icc (-1 : ℝ) 1) (i : ι) :
    0 ≤ alg r t i := by
  have h := IsCausalOnlineAlg.nonneg halg (r := fun s j ↦ (r s j + 1) / 2) (t := t)
    (fun s hs j ↦ ⟨by linarith [(hr s hs j).1], by linarith [(hr s hs j).2]⟩) i
  have hreq : (fun s j ↦ 2 * ((r s j + 1) / 2) - 1) = r := by funext s j; ring
  rwa [hreq] at h

theorem IsCausalOnlineAlgSigned.sum_eq_one {ι : Type*} [Fintype ι]
    {alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (halg : IsCausalOnlineAlgSigned alg)
    {r : ℕ → ι → ℝ} {t : ℕ} (hr : ∀ s < t, ∀ i, r s i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i, alg r t i = 1 := by
  have h := IsCausalOnlineAlg.sum_eq_one halg (r := fun s j ↦ (r s j + 1) / 2) (t := t)
    (fun s hs j ↦ ⟨by linarith [(hr s hs j).1], by linarith [(hr s hs j).2]⟩)
  have hreq : (fun s j ↦ 2 * ((r s j + 1) / 2) - 1) = r := by funext s j; ring
  rwa [hreq] at h

theorem IsCausalOnlineAlgSigned.congr {ι : Type*} [Fintype ι]
    {alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (halg : IsCausalOnlineAlgSigned alg)
    {r r' : ℕ → ι → ℝ} {t : ℕ} (hr : ∀ s < t, ∀ i, r s i ∈ Set.Icc (-1 : ℝ) 1)
    (heq : ∀ s < t, r s = r' s) :
    alg r t = alg r' t := by
  have h := IsCausalOnlineAlg.congr halg (r := fun s j ↦ (r s j + 1) / 2)
    (r' := fun s j ↦ (r' s j + 1) / 2) (t := t)
    (fun s hs j ↦ ⟨by linarith [(hr s hs j).1], by linarith [(hr s hs j).2]⟩)
    (fun s hs ↦ by funext j; rw [heq s hs])
  have hreq : (fun s j ↦ 2 * ((r s j + 1) / 2) - 1) = r := by funext s j; ring
  have hreq' : (fun s j ↦ 2 * ((r' s j + 1) / 2) - 1) = r' := by funext s j; ring
  rwa [hreq, hreq'] at h

theorem isCausalOnlineAlgSigned_iff {ι : Type*} [Fintype ι]
    (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :
    IsCausalOnlineAlgSigned alg ↔
      IsCausalOnlineAlg 1 (fun r01 ↦ alg (fun s i ↦ 2 * r01 s i - 1)) := Iff.rfl

theorem inOlderSibActions_iff {K L : ℕ} (ℓ a : ℕ) (i : Fin (2 * K ^ L)) :
    inOlderSibActions K ℓ a i ↔
      (i.1 / 2) / K ^ (ℓ + 1) = a / K ∧ a % K < ((i.1 / 2) / K ^ ℓ) % K :=
  Iff.rfl

theorem visitedLeafList_eq_filter {K L : ℕ} (skip : SkipConfig K L) :
    visitedLeafList skip = (List.finRange (K ^ L)).filter (fun c ↦ decide (leafVisited skip c.1)) :=
  rfl

theorem visitedLeavesBefore_eq_card {K L : ℕ} (skip : SkipConfig K L) (c : ℕ) :
    visitedLeavesBefore skip c =
      (univ.filter fun b : Fin (K ^ L) ↦ b.1 < c ∧ leafVisited skip b.1).card := rfl

theorem visitedLeavesBefore_zero {K L : ℕ} (skip : SkipConfig K L) :
    visitedLeavesBefore skip 0 = 0 := by
  simp [visitedLeavesBefore]

theorem totalVisitedLeaves_eq_card {K L : ℕ} (skip : SkipConfig K L) :
    totalVisitedLeaves skip = (univ.filter fun c : Fin (K ^ L) ↦ leafVisited skip c.1).card := rfl

theorem hardSeqLen_eq_mul {K L : ℕ} (H : ℕ) (skip : SkipConfig K L) :
    hardSeqLen H skip = H * totalVisitedLeaves skip := rfl

theorem activeLeaf_eq_getElem {K L : ℕ} (hK : 2 ≤ K) {H : ℕ} (hH : 0 < H) (skip : SkipConfig K L)
    {t : ℕ} (hdiv : t / H < (visitedLeafList skip).length) :
    activeLeaf hK H skip t = (visitedLeafList skip)[t / H]'hdiv := by
  simp only [activeLeaf, dite_eq_left (And.intro hH hdiv)]

theorem hardSeqReward_of_ge {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) {t : ℕ} (ht : ¬ t < hardSeqLen H skip)
    (i : Fin (2 * K ^ L)) :
    hardSeqReward hK H skip coins t i = 0 := by
  simp only [hardSeqReward, ite_eq_right ht]

theorem hardSeqReward_of_lt_active {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) {t : ℕ} (ht : t < hardSeqLen H skip)
    {i : Fin (2 * K ^ L)} (hlt : i.1 / 2 < (activeLeaf hK H skip t).1) :
    hardSeqReward hK H skip coins t i = -1 := by
  simp only [hardSeqReward, ite_eq_left ht, ite_eq_left hlt]

theorem hardSeqReward_of_eq_active {K L : ℕ} (hK : 2 ≤ K) {H : ℕ} (hH : 0 < H)
    (skip : SkipConfig K L) (coins : LeafCoinConfig K L H) {t : ℕ} (ht : t < hardSeqLen H skip)
    {i : Fin (2 * K ^ L)} (heq : i.1 / 2 = (activeLeaf hK H skip t).1) :
    hardSeqReward hK H skip coins t i =
      let c := activeLeaf hK H skip t
      let pair := (coins c).2 ⟨t % H, Nat.mod_lt t hH⟩
      ((L : ℝ) + boolReward (if i.1 % 2 = 0 then pair.1 else pair.2)) / (16 * ((L : ℝ) + 1)) := by
  have hnot_lt : ¬ i.1 / 2 < (activeLeaf hK H skip t).1 := by omega
  simp only [hardSeqReward, ite_eq_left ht, ite_eq_right hnot_lt, ite_eq_left heq, dite_eq_left hH]

theorem hardSeqReward_of_gt_active {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) {t : ℕ} (ht : t < hardSeqLen H skip)
    {i : Fin (2 * K ^ L)} (hgt : (activeLeaf hK H skip t).1 < i.1 / 2) :
    hardSeqReward hK H skip coins t i =
      ((L : ℝ) - ((splitLevel (activeLeaf hK H skip t) i : ℝ) + 1)) / (16 * ((L : ℝ) + 1)) := by
  have hnot_lt : ¬ i.1 / 2 < (activeLeaf hK H skip t).1 := by omega
  have hne : i.1 / 2 ≠ (activeLeaf hK H skip t).1 := by omega
  simp only [hardSeqReward, ite_eq_left ht, ite_eq_right hnot_lt, ite_eq_right hne]

theorem hardSeqReward01_apply {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) (t : ℕ) (i : Fin (2 * K ^ L)) :
    hardSeqReward01 hK H skip coins t i = (hardSeqReward hK H skip coins t i + 1) / 2 := rfl

theorem hardSeqReward01_of_ge {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (coins : LeafCoinConfig K L H) {t : ℕ} (ht : ¬ t < hardSeqLen H skip)
    (i : Fin (2 * K ^ L)) :
    hardSeqReward01 hK H skip coins t i = 1 / 2 := by
  rw [hardSeqReward01_apply, hardSeqReward_of_ge hK H skip coins ht i]
  norm_num

theorem leafCoinPMF_toReal {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (H : ℕ)
    (c : Fin 2 × (Fin H → Bool × Bool)) :
    (leafCoinPMF Δ hΔ0 hΔ1 H c).toReal =
      (1 / 2 : ℝ) * (twoCoinSeqPMF Δ hΔ0 hΔ1 H c.1 c.2).toReal := by
  unfold leafCoinPMF
  rw [PMF.bind_apply, tsum_eq_single c.1]
  · rw [PMF.map_apply, tsum_eq_single c.2]
    · simp [uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
    · intro r' hr'; rw [ite_eq_right fun h ↦ hr' (Prod.mk.inj h).2.symm]
  · intro i' hi'
    rw [PMF.map_apply, tsum_fintype, mul_eq_zero]
    right
    exact sum_eq_zero fun r' _ ↦ ite_eq_right fun h ↦ hi' (Prod.mk.inj h).1.symm

theorem leafCoinsPMF_toReal {K L : ℕ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 20) (H : ℕ)
    (coins : LeafCoinConfig K L H) :
    (leafCoinsPMF K L Δ hΔ0 hΔ1 H coins).toReal =
      ∏ b : Fin (K ^ L), (leafCoinPMF Δ hΔ0 hΔ1 H (coins b)).toReal := by
  simp only [leafCoinsPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

theorem skipPMF_toReal {K L : ℕ} (hK : 2 ≤ K) (skip : SkipConfig K L) :
    (skipPMF K L hK skip).toReal =
      ∏ ℓ : Fin L, ∏ a : Fin (K ^ (L - ℓ.1)),
        (coinPMF (1 / (2 * (K : ℝ))) (by positivity)
          (by rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 2 * K by omega))
          (skip ℓ a)).toReal := by
  simp only [skipPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

theorem skipFactor_eq_sum (K : ℕ) :
    skipFactor K = ∑ d : Fin K, (1 - 1 / (2 * (K : ℝ))) ^ d.1 := rfl

theorem massY_eq_sum {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) (i : Fin (2 * K ^ L)) :
    massY hK H skip p i =
      ∑ t ∈ range (hardSeqLen H skip), if (activeLeaf hK H skip t).1 = i.1 / 2 then p t i else 0 :=
  rfl

theorem massM_eq_sum {K L : ℕ} (hK : 2 ≤ K) (H : ℕ) (skip : SkipConfig K L)
    (p : ℕ → Fin (2 * K ^ L) → ℝ) (ℓ : Fin L) (a : Fin (K ^ (L - ℓ.1))) :
    massM hK H skip p ℓ a =
      ∑ t ∈ range (hardSeqLen H skip),
        if (activeLeaf hK H skip t).1 / K ^ ℓ.1 = a.1 then
          ∑ i : Fin (2 * K ^ L), if inOlderSibActions K ℓ.1 a.1 i then p t i else 0
        else 0 := rfl

end MassAndLength

end

end Papers.arxiv_2310_19647
