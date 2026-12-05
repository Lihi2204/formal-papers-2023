module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12119.Defs
public import Papers.arxiv_2305_12119.LowerBoundTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Ω(log n)` Distortion Lower Bound for Deterministic and Randomized Mechanisms

Completes Section 4 (`sec:LBs`, `main.tex:324-396`) of Nima Anari, Moses Charikar, and
Prasanna Ramakrishnan, *Distortion in metric matching with ordinal preferences*
(`arXiv:2305.12119`), building on the binary-tree and hard-metric construction in
`LowerBoundTree.lean`.

## Main results

- `det_lower_bound_pow2`: every deterministic matching on `2^k` agents incurs cost at least
  `2k + 1` on some consistent metric with `optCost = 1` (`main.tex:367-389`).
- `rand_lower_bound_pow2`: every fractional/randomized matching on `2^k` agents incurs cost at
  least `k + 1` on some consistent metric with `optCost = 1` (`main.tex:391-396`).
- `rand_lower_bound` and `rand_lower_bound_log`: padded extension to every `n ≥ 1`, proving
  worst-case distortion `≥ ⌊log₂ n⌋ + 1 ≥ log n / log 2 = Ω(log n)` (Theorem in Section 4,
  `main.tex:326-328`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 4 (`sec:LBs`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset Matrix
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

private theorem escaping_weight_ge_one {k : ℕ} {p : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ}
    (hp : p ∈ doublyStochastic ℝ (Fin (2 ^ k))) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v < 2 ^ k) :
    (1 : ℝ) ≤ ∑ a ∈ subtreeAgents k v, ∑ b ∈ (subtreeItems k v)ᶜ, p a b := by
  rw [mem_doublyStochastic] at hp
  have hrow : ∀ a : Fin (2 ^ k), ∑ b : Fin (2 ^ k), p a b = 1 := by
    intro a; have h := congr_fun hp.2.1 a; simpa [Matrix.mulVec, dotProduct] using h
  have hcol : ∀ b : Fin (2 ^ k), ∑ a : Fin (2 ^ k), p a b = 1 := by
    intro b; have h := congr_fun hp.2.2 b; simpa [Matrix.vecMul, dotProduct] using h
  have htotal : ∑ a ∈ subtreeAgents k v, ∑ b : Fin (2 ^ k), p a b =
      ((subtreeAgents k v).card : ℝ) := by
    simp [hrow]
  have hinside : ∑ a ∈ subtreeAgents k v, ∑ b ∈ subtreeItems k v, p a b ≤
      ((subtreeItems k v).card : ℝ) := by
    have hcomm : ∑ a ∈ subtreeAgents k v, ∑ b ∈ subtreeItems k v, p a b =
        ∑ b ∈ subtreeItems k v, ∑ a ∈ subtreeAgents k v, p a b := Finset.sum_comm
    rw [hcomm]
    calc
      ∑ b ∈ subtreeItems k v, ∑ a ∈ subtreeAgents k v, p a b
          ≤ ∑ b ∈ subtreeItems k v, ∑ a : Fin (2 ^ k), p a b :=
            Finset.sum_le_sum fun b _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ hp.1 a b
      _ = ((subtreeItems k v).card : ℝ) := by simp [hcol]
  have hsplit : ∑ a ∈ subtreeAgents k v, ∑ b : Fin (2 ^ k), p a b =
      (∑ a ∈ subtreeAgents k v, ∑ b ∈ subtreeItems k v, p a b) +
        (∑ a ∈ subtreeAgents k v, ∑ b ∈ (subtreeItems k v)ᶜ, p a b) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦
      (Finset.sum_add_sum_compl (subtreeItems k v) (fun b ↦ p a b)).symm
  have hvk' : v < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
  have hdiff : ((subtreeItems k v).card : ℝ) + 1 = ((subtreeAgents k v).card : ℝ) := by
    rw [card_subtreeAgents k hv1 hvk', card_subtreeItems k hv1 hvk']
    exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2 ^ (k - Nat.log 2 v)))
  linarith

private theorem rand_walk_step_bound {k w : ℕ} {n : ℕ} (hm : 2 ^ k ≤ n)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp0 : ∀ a b, 0 ≤ p a b)
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {B : Finset (Fin n)}
    (hhalf : (1 / 2 : ℝ) ≤ ∑ a ∈ subtreeAgents k w, ∑ b ∈ B,
      p ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b)
    (h2 : ∀ a ∈ subtreeAgents k w, ∀ b ∈ B,
      abDist d ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b = 2) :
    (1 : ℝ) ≤ ∑ a ∈ subtreeAgents k w, ∑ b : Fin n,
      p ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b *
        abDist d ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b := by
  calc
    (1 : ℝ) ≤ 2 * ∑ a ∈ subtreeAgents k w, ∑ b ∈ B,
          p ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b := by linarith
    _ = ∑ a ∈ subtreeAgents k w, ∑ b ∈ B,
          p ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b * 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a ∈ subtreeAgents k w, ∑ b ∈ B,
          p ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b *
            abDist d ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b :=
          Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by rw [h2 a ha b hb]
    _ ≤ ∑ a ∈ subtreeAgents k w, ∑ b : Fin n,
          p ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b *
            abDist d ⟨a.val, lt_of_lt_of_le a.isLt hm⟩ b :=
          Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦
              mul_nonneg (hp0 _ _) (abDist_nonneg _ _ _)

private theorem exists_leaf_of_log_eq {k v : ℕ} (hv1 : 1 ≤ v) (hlogv : Nat.log 2 v = k) :
    ∃ i : Fin (2 ^ k), 2 ^ k + i.val = v ∧ i ∈ subtreeAgents k v := by
  have hvk_lo : 2 ^ k ≤ v := by
    have := Nat.pow_log_le_self 2 (by omega : v ≠ 0); rwa [hlogv] at this
  have hvk_hi : v < 2 ^ (k + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) v; rwa [hlogv] at this
  let i : Fin (2 ^ k) := ⟨v - 2 ^ k, by rw [pow_succ, mul_two] at hvk_hi; omega⟩
  have hi_eq : 2 ^ k + i.val = v := by dsimp [i]; omega
  refine ⟨i, hi_eq, ?_⟩
  rw [mem_subtreeAgents_iff, hi_eq]
  exact self_mem_rootPath hv1

private theorem rand_walk_induction {k : ℕ} {p : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ}
    (hp : p ∈ doublyStochastic ℝ (Fin (2 ^ k))) :
    ∀ (r : ℕ) (v : ℕ), 1 ≤ v → Nat.log 2 v + r = k →
      ∃ i ∈ subtreeAgents k v,
        (r : ℝ) + 1 ≤ ∑ a ∈ subtreeAgents k v, ∑ b : Fin (2 ^ k),
          p a b * abDist (hardMetric k i) a b := by
  intro r
  induction r with
  | zero =>
    intro v hv1 hlog
    obtain ⟨i, _, hi_mem⟩ := exists_leaf_of_log_eq hv1 (by omega)
    refine ⟨i, hi_mem, ?_⟩
    have hrow : ∑ b : Fin (2 ^ k), p i b = 1 := by
      have h := congr_fun (mem_doublyStochastic.1 hp).2.1 i
      simpa [Matrix.mulVec, dotProduct] using h
    have hi_cost : ∑ b : Fin (2 ^ k), p i b * abDist (hardMetric k i) i b = 1 := by
      have h1 : ∀ b : Fin (2 ^ k), abDist (hardMetric k i) i b = 1 := by
        intro b
        rw [hardMetric_abDist]
        have hne : b.val ≠ 2 ^ k + i.val := by omega
        simp [hardDist_eq, hardCluster_eq, hne]
      simp [h1, hrow]
    calc
      ((0 : ℕ) : ℝ) + 1 = ∑ b : Fin (2 ^ k), p i b * abDist (hardMetric k i) i b := by
        simp [hi_cost]
      _ ≤ ∑ a ∈ subtreeAgents k v, ∑ b : Fin (2 ^ k), p a b * abDist (hardMetric k i) a b :=
        Finset.single_le_sum (f := fun a ↦ ∑ b : Fin (2 ^ k), p a b * abDist (hardMetric k i) a b)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            mul_nonneg ((mem_doublyStochastic.1 hp).1 a b) (abDist_nonneg _ a b))
          hi_mem
  | succ r ih =>
    intro v hv1 hlog
    have hvk : v < 2 ^ k := Nat.lt_pow_of_log_lt (by norm_num) (by omega)
    have ⟨hunion, hdisj⟩ := subtreeAgents_split k hv1 hvk
    have hesc := escaping_weight_ge_one hp hv1 hvk
    rw [hunion, Finset.sum_union hdisj] at hesc
    have hlog2v : Nat.log 2 (2 * v) + r = k := by rw [log_two_mul hv1]; omega
    have hlog2v1 : Nat.log 2 (2 * v + 1) + r = k := by rw [log_two_mul_add_one hv1]; omega
    have hcases : (1 / 2 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v), ∑ b ∈ (subtreeItems k v)ᶜ, p a b ∨
        (1 / 2 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v + 1), ∑ b ∈ (subtreeItems k v)ᶜ, p a b := by
      by_contra h; push Not at h; linarith
    rcases hcases with hleft | hright
    · obtain ⟨i, hi_good, hih⟩ := ih (2 * v + 1) (by omega) hlog2v1
      have hi_v : i ∈ subtreeAgents k v := by rw [hunion]; exact Finset.mem_union_right _ hi_good
      refine ⟨i, hi_v, ?_⟩
      have hwi : 2 * v ∉ rootPath (2 ^ k + i.val) := fun hmem ↦
        children_disjoint_rootPath hmem ((mem_subtreeAgents_iff _ _ _).1 hi_good)
      have hvi : v ∈ rootPath (2 ^ k + i.val) := (mem_subtreeAgents_iff _ _ _).1 hi_v
      have hbad := rand_walk_step_bound (k := k) (w := 2 * v) le_rfl
        (mem_doublyStochastic.1 hp).1 (d := hardMetric k i) (B := (subtreeItems k v)ᶜ)
        hleft (fun a ha b hb ↦ hardDist_escaping_eq_two hv1 hvk (Or.inl rfl) hwi hvi
          ((mem_subtreeAgents_iff _ _ _).1 ha)
          (by simpa [Finset.mem_compl, mem_subtreeItems_iff] using hb))
      rw [hunion, Finset.sum_union hdisj]
      push_cast
      linarith
    · obtain ⟨i, hi_good, hih⟩ := ih (2 * v) (by omega) hlog2v
      have hi_v : i ∈ subtreeAgents k v := by rw [hunion]; exact Finset.mem_union_left _ hi_good
      refine ⟨i, hi_v, ?_⟩
      have hwi : 2 * v + 1 ∉ rootPath (2 ^ k + i.val) := fun hmem ↦
        children_disjoint_rootPath ((mem_subtreeAgents_iff _ _ _).1 hi_good) hmem
      have hvi : v ∈ rootPath (2 ^ k + i.val) := (mem_subtreeAgents_iff _ _ _).1 hi_v
      have hbad := rand_walk_step_bound (k := k) (w := 2 * v + 1) le_rfl
        (mem_doublyStochastic.1 hp).1 (d := hardMetric k i) (B := (subtreeItems k v)ᶜ)
        hright (fun a ha b hb ↦ hardDist_escaping_eq_two hv1 hvk (Or.inr rfl) hwi hvi
          ((mem_subtreeAgents_iff _ _ _).1 ha)
          (by simpa [Finset.mem_compl, mem_subtreeItems_iff] using hb))
      rw [hunion, Finset.sum_union hdisj]
      push_cast
      linarith

/-- Randomized lower bound on `n = 2^k` agents (`main.tex:391-396`): for every fractional matching
`p ∈ doublyStochastic ℝ (Fin (2 ^ k))`, there exists a consistent metric `hardMetric k i` with
`optCost = 1` and `fracCost ≥ k + 1`. -/
theorem rand_lower_bound_pow2 (k : ℕ) {p : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ}
    (hp : p ∈ doublyStochastic ℝ (Fin (2 ^ k))) :
    ∃ i : Fin (2 ^ k), ConsistentMetric (lbProfile k) (hardMetric k i) ∧
      optCost (hardMetric k i) = 1 ∧
      ((k : ℝ) + 1) * optCost (hardMetric k i) ≤ fracCost (hardMetric k i) p := by
  obtain ⟨i, _, hcost⟩ := rand_walk_induction hp k 1 (by norm_num) (by simp)
  have hall : subtreeAgents k 1 = Finset.univ := by
    ext a
    simp only [mem_subtreeAgents_iff, Finset.mem_univ, iff_true]
    exact one_mem_rootPath (by positivity)
  rw [hall] at hcost
  refine ⟨i, consistentMetric_lbProfile_hardMetric k i, optCost_hardMetric k i, ?_⟩
  rw [optCost_hardMetric, mul_one, fracCost_eq]
  exact hcost

private theorem det_walk_induction {k : ℕ} (M : Matching (2 ^ k)) :
    ∀ (r : ℕ) (v : ℕ), 1 ≤ v → Nat.log 2 v + r = k →
      ∃ i ∈ subtreeAgents k v,
        2 * (r : ℝ) + 1 ≤ ∑ a ∈ subtreeAgents k v, abDist (hardMetric k i) a (M a) := by
  intro r
  induction r with
  | zero =>
    intro v hv1 hlog
    obtain ⟨i, _, hi_mem⟩ := exists_leaf_of_log_eq hv1 (by omega)
    refine ⟨i, hi_mem, ?_⟩
    have hi_cost : abDist (hardMetric k i) i (M i) = 1 := by
      rw [hardMetric_abDist]
      have hne : (M i).val ≠ 2 ^ k + i.val := by omega
      simp [hardDist_eq, hardCluster_eq, hne]
    calc
      2 * ((0 : ℕ) : ℝ) + 1 = abDist (hardMetric k i) i (M i) := by simp [hi_cost]
      _ ≤ ∑ a ∈ subtreeAgents k v, abDist (hardMetric k i) a (M a) :=
            Finset.single_le_sum (f := fun a ↦ abDist (hardMetric k i) a (M a))
              (fun a _ ↦ abDist_nonneg _ a (M a)) hi_mem
  | succ r ih =>
    intro v hv1 hlog
    have hvk : v < 2 ^ k := Nat.lt_pow_of_log_lt (by norm_num) (by omega)
    have hvk' : v < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
    have hex_esc : ∃ a ∈ subtreeAgents k v, M a ∉ subtreeItems k v := by
      by_contra h
      push Not at h
      have hsub : (subtreeAgents k v).image M ⊆ subtreeItems k v := by
        intro b hb
        rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩
        exact h a ha
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ M.injective,
        card_subtreeAgents k hv1 hvk', card_subtreeItems k hv1 hvk'] at hle
      have hpos : 1 ≤ 2 ^ (k - Nat.log 2 v) := Nat.one_le_two_pow
      omega
    obtain ⟨a₀, ha₀_v, hMa₀⟩ := hex_esc
    have ⟨hunion, hdisj⟩ := subtreeAgents_split k hv1 hvk
    have hlog2v : Nat.log 2 (2 * v) + r = k := by rw [log_two_mul hv1]; omega
    have hlog2v1 : Nat.log 2 (2 * v + 1) + r = k := by rw [log_two_mul_add_one hv1]; omega
    rw [hunion, Finset.mem_union] at ha₀_v
    rcases ha₀_v with ha₀_l | ha₀_r
    · obtain ⟨i, hi_r, hih⟩ := ih (2 * v + 1) (by omega) hlog2v1
      have hi_v : i ∈ subtreeAgents k v := by rw [hunion]; exact Finset.mem_union_right _ hi_r
      refine ⟨i, hi_v, ?_⟩
      have hwi : 2 * v ∉ rootPath (2 ^ k + i.val) := fun hmem ↦
        children_disjoint_rootPath hmem ((mem_subtreeAgents_iff _ _ _).1 hi_r)
      have h2 := hardDist_escaping_eq_two hv1 hvk (Or.inl rfl) hwi
        ((mem_subtreeAgents_iff _ _ _).1 hi_v)
        ((mem_subtreeAgents_iff _ _ _).1 ha₀_l)
        (by rwa [mem_subtreeItems_iff] at hMa₀)
      have hbad : (2 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v), abDist (hardMetric k i) a (M a) := by
        rw [← h2]; exact Finset.single_le_sum (fun a _ ↦ abDist_nonneg _ a (M a)) ha₀_l
      rw [hunion, Finset.sum_union hdisj]
      push_cast
      linarith
    · obtain ⟨i, hi_l, hih⟩ := ih (2 * v) (by omega) hlog2v
      have hi_v : i ∈ subtreeAgents k v := by rw [hunion]; exact Finset.mem_union_left _ hi_l
      refine ⟨i, hi_v, ?_⟩
      have hwi : 2 * v + 1 ∉ rootPath (2 ^ k + i.val) := fun hmem ↦
        children_disjoint_rootPath ((mem_subtreeAgents_iff _ _ _).1 hi_l) hmem
      have h2 := hardDist_escaping_eq_two hv1 hvk (Or.inr rfl) hwi
        ((mem_subtreeAgents_iff _ _ _).1 hi_v)
        ((mem_subtreeAgents_iff _ _ _).1 ha₀_r)
        (by rwa [mem_subtreeItems_iff] at hMa₀)
      have hbad : (2 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v + 1), abDist (hardMetric k i) a (M a) := by
        rw [← h2]; exact Finset.single_le_sum (fun a _ ↦ abDist_nonneg _ a (M a)) ha₀_r
      rw [hunion, Finset.sum_union hdisj]
      push_cast
      linarith

/-- Deterministic lower bound on `n = 2^k` agents (`main.tex:367-389`): every deterministic
matching `M` incurs cost at least `2k + 1` on some consistent metric with `optCost = 1`. -/
theorem det_lower_bound_pow2 (k : ℕ) (M : Matching (2 ^ k)) :
    ∃ i : Fin (2 ^ k), ConsistentMetric (lbProfile k) (hardMetric k i) ∧
      optCost (hardMetric k i) = 1 ∧
      (2 * (k : ℝ) + 1) * optCost (hardMetric k i) ≤ matchingCost (hardMetric k i) M := by
  obtain ⟨i, _, hcost⟩ := det_walk_induction M k 1 (by norm_num) (by simp)
  have hall : subtreeAgents k 1 = Finset.univ := by
    ext a
    simp only [mem_subtreeAgents_iff, Finset.mem_univ, iff_true]
    exact one_mem_rootPath (by positivity)
  rw [hall] at hcost
  refine ⟨i, consistentMetric_lbProfile_hardMetric k i, optCost_hardMetric k i, ?_⟩
  rw [optCost_hardMetric, mul_one, matchingCost_eq]
  exact hcost

/-! ### Padding extension to arbitrary `n ≥ 1` -/

/-- Padded preference profile on any `n ≥ 1` agents extending `lbProfile (Nat.log 2 n)`. -/
noncomputable def paddedLbProfile (n : ℕ) : Profile n := by
  let k := Nat.log 2 n
  let m := 2 ^ k
  intro a
  by_cases hn : n = 0
  · exact Equiv.refl _
  · have hm : m ≤ n := Nat.pow_log_le_self 2 hn
    by_cases ha : a.val < m
    · exact
      { toFun := fun r ↦
          if hr : r.val < m then
            ⟨(lbProfile k ⟨a.val, ha⟩ ⟨r.val, hr⟩).val, lt_of_lt_of_le (lbProfile k _ _).isLt hm⟩
          else r
        invFun := fun b ↦
          if hb : b.val < m then
            ⟨((lbProfile k ⟨a.val, ha⟩).symm ⟨b.val, hb⟩).val,
              lt_of_lt_of_le ((lbProfile k _).symm _).isLt hm⟩
          else b
        left_inv := fun r ↦ by
          by_cases hr : r.val < m
          · have hlt : (lbProfile k ⟨a.val, ha⟩ ⟨r.val, hr⟩).val < m := (lbProfile k _ _).isLt
            simp only [hr, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
          · simp only [hr, ↓reduceDIte]
        right_inv := fun b ↦ by
          by_cases hb : b.val < m
          · have hlt : ((lbProfile k ⟨a.val, ha⟩).symm ⟨b.val, hb⟩).val < m :=
              ((lbProfile k _).symm _).isLt
            simp only [hb, hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
          · simp only [hb, ↓reduceDIte] }
    · exact
      { toFun := fun r ↦
          if hr : r.val < n - m then ⟨m + r.val, by omega⟩
          else ⟨r.val - (n - m), by omega⟩
        invFun := fun b ↦
          if hb : b.val < m then ⟨(n - m) + b.val, by omega⟩
          else ⟨b.val - m, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
        left_inv := fun r ↦ by
          by_cases hr : r.val < n - m
          · have h1 : ¬ (m + r.val < m) := by omega
            simp only [hr, ↓reduceDIte, h1]; exact Fin.ext (by dsimp only; omega)
          · have h1 : r.val - (n - m) < m := by omega
            simp only [hr, ↓reduceDIte, h1]; exact Fin.ext (by dsimp only; omega)
        right_inv := fun b ↦ by
          by_cases hb : b.val < m
          · have h1 : ¬ ((n - m) + b.val < n - m) := by omega
            simp only [hb, ↓reduceDIte, h1]; exact Fin.ext (by dsimp only; omega)
          · have h1 : b.val - m < n - m := by omega
            simp only [hb, ↓reduceDIte, h1]; exact Fin.ext (by dsimp only; omega) }

private def paddedCluster (n : ℕ) (i : Fin (2 ^ Nat.log 2 n)) : Fin n ⊕ Fin n → Option ℕ
  | .inl a =>
    if a.val < 2 ^ Nat.log 2 n then
      hardCluster (Nat.log 2 n) i (2 ^ Nat.log 2 n + a.val)
    else some (2 ^ (Nat.log 2 n + 1))
  | .inr b =>
    if b.val < 2 ^ Nat.log 2 n then
      hardCluster (Nat.log 2 n) i b.val
    else some (2 ^ (Nat.log 2 n + 1))

private def paddedHardDist (n : ℕ) (i : Fin (2 ^ Nat.log 2 n)) (x y : Fin n ⊕ Fin n) : ℝ :=
  if paddedCluster n i x = paddedCluster n i y then 0
  else if paddedCluster n i x = none ∨ paddedCluster n i y = none then 1
  else 2

/-- Padded hard pseudometric on `Fin n ⊕ Fin n` extending `hardMetric (Nat.log 2 n) i`. -/
@[instance_reducible]
noncomputable def paddedHardMetric (n : ℕ) (i : Fin (2 ^ Nat.log 2 n)) :
    PseudoMetricSpace (Fin n ⊕ Fin n) where
  dist := paddedHardDist n i
  dist_self x := by simp [paddedHardDist]
  dist_comm x y := by
    unfold paddedHardDist
    by_cases h : paddedCluster n i x = paddedCluster n i y
    · simp only [h, ↓reduceIte]
    · have h' : paddedCluster n i y ≠ paddedCluster n i x := Ne.symm h
      simp only [h, h', ↓reduceIte, or_comm]
  dist_triangle x y z :=
    starCluster_triangle (paddedCluster n i x) (paddedCluster n i y) (paddedCluster n i z)

private theorem paddedHardMetric_abDist (n : ℕ) (i : Fin (2 ^ Nat.log 2 n)) (a b : Fin n) :
    abDist (paddedHardMetric n i) a b = paddedHardDist n i (.inl a) (.inr b) := by
  rw [abDist_eq]; rfl

private theorem paddedCluster_inr_ne_none (n : ℕ) (i : Fin (2 ^ Nat.log 2 n)) (b : Fin n) :
    paddedCluster n i (.inr b) ≠ none := by
  dsimp only [paddedCluster]
  split_ifs with hb
  · rw [hardCluster_eq]
    have : b.val ≠ 2 ^ Nat.log 2 n + i.val := by omega
    simp [this]
  · simp

private theorem consistentMetric_padded (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 ^ Nat.log 2 n)) :
    ConsistentMetric (paddedLbProfile n) (paddedHardMetric n i) := by
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hn0 : n ≠ 0 := by omega
  have hm : m ≤ n := Nat.pow_log_le_self 2 hn0
  rw [consistentMetric_iff_rank_le]
  intro a b₁ b₂ hrank
  -- Work via `r₁ = prefRank`, `r₂ = prefRank` so we rewrite `b₁ = P a r₁`, `b₂ = P a r₂`.
  have hmono : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ →
      abDist (paddedHardMetric n i) a (paddedLbProfile n a r₁) ≤
        abDist (paddedHardMetric n i) a (paddedLbProfile n a r₂) := by
    intro r₁ r₂ hle
    by_cases ha : a.val < m
    · have hP : ∀ r : Fin n,
          paddedLbProfile n a r =
            if hr : r.val < m then
              ⟨(lbProfile k ⟨a.val, ha⟩ ⟨r.val, hr⟩).val,
                lt_of_lt_of_le (lbProfile k _ _).isLt hm⟩
            else r := fun r ↦ by simp [paddedLbProfile, hn0, ha, k, m]
      rw [hP r₁, hP r₂]
      by_cases hr1 : r₁.val < m <;> by_cases hr2 : r₂.val < m
      · simp only [hr1, hr2, ↓reduceDIte]
        have hcon := (consistentMetric_iff_rank_le _ _).1
          (consistentMetric_lbProfile_hardMetric k i) ⟨a.val, ha⟩
          (lbProfile k ⟨a.val, ha⟩ ⟨r₁.val, hr1⟩) (lbProfile k ⟨a.val, ha⟩ ⟨r₂.val, hr2⟩)
          (by simpa [prefRank_eq] using hle)
        rw [hardMetric_abDist, hardMetric_abDist] at hcon
        rw [paddedHardMetric_abDist, paddedHardMetric_abDist]
        simpa [paddedHardDist, paddedCluster, ha, hardDist_eq, k, m] using hcon
      · simp only [hr1, hr2, ↓reduceDIte]
        rw [paddedHardMetric_abDist, paddedHardMetric_abDist]
        have h2_ex : paddedCluster n i (.inr r₂) = some (2 ^ (k + 1)) := by
          simp [paddedCluster, hr2, k, m]
        have hcl_a : paddedCluster n i (.inl a) = hardCluster k i (m + a.val) := by
          simp [paddedCluster, ha, k, m]
        have ha_ne_ex :=
          hardCluster_ne_extra k i (x := m + a.val) (by rw [pow_succ, mul_two]; omega)
        by_cases hai : m + a.val = m + i.val
        · have ha_none : paddedCluster n i (.inl a) = none := by
            rw [hcl_a, hardCluster_eq]; simp [hai, m]
          have hb1_ne := paddedCluster_inr_ne_none n i
            ⟨(lbProfile k ⟨a.val, ha⟩ ⟨r₁.val, hr1⟩).val,
              lt_of_lt_of_le (lbProfile k _ _).isLt hm⟩
          simp [paddedHardDist, ha_none, h2_ex, Ne.symm hb1_ne]
        · have ha_ne_none : hardCluster k i (m + a.val) ≠ none := by
            rw [hardCluster_eq]
            have : m + a.val ≠ 2 ^ k + i.val := hai
            simp [this]
          have hrhs : paddedHardDist n i (.inl a) (.inr r₂) = 2 := by
            unfold paddedHardDist
            rw [h2_ex, hcl_a]
            simp [ha_ne_ex, ha_ne_none]
          rw [hrhs]
          unfold paddedHardDist
          split_ifs <;> norm_num
      · exact absurd (lt_of_le_of_lt (show r₁.val ≤ r₂.val from hle) hr2) hr1
      · simp only [hr1, hr2, ↓reduceDIte]
        rw [paddedHardMetric_abDist, paddedHardMetric_abDist]
        have h1 : paddedCluster n i (.inr r₁) = some (2 ^ (k + 1)) := by
          simp [paddedCluster, hr1, k, m]
        have h2 : paddedCluster n i (.inr r₂) = some (2 ^ (k + 1)) := by
          simp [paddedCluster, hr2, k, m]
        simp [paddedHardDist, h1, h2]
    · have hP : ∀ r : Fin n,
          paddedLbProfile n a r =
            if hr : r.val < n - m then ⟨m + r.val, by omega⟩
            else ⟨r.val - (n - m), by omega⟩ := fun r ↦ by simp [paddedLbProfile, hn0, ha, k, m]
      have hca : paddedCluster n i (.inl a) = some (2 ^ (k + 1)) := by
        simp [paddedCluster, ha, k, m]
      rw [hP r₁, hP r₂]
      by_cases hr1 : r₁.val < n - m
      · simp only [hr1, ↓reduceDIte]
        have hb1 : paddedCluster n i (.inr ⟨m + r₁.val, by omega⟩) = some (2 ^ (k + 1)) := by
          have hnot : ¬ (m + r₁.val < m) := by omega
          simp [paddedCluster, hnot, k, m]
        have hzero : abDist (paddedHardMetric n i) a ⟨m + r₁.val, by omega⟩ = 0 := by
          rw [paddedHardMetric_abDist]; simp [paddedHardDist, hca, hb1]
        rw [hzero]
        exact abDist_nonneg _ _ _
      · have hr2 : ¬ (r₂.val < n - m) := by have : r₁.val ≤ r₂.val := hle; omega
        simp only [hr1, hr2, ↓reduceDIte]
        rw [paddedHardMetric_abDist, paddedHardMetric_abDist]
        have hlt1 : r₁.val - (n - m) < m := by omega
        have hlt2 : r₂.val - (n - m) < m := by omega
        have hne1 :=
          hardCluster_ne_extra k i (x := r₁.val - (n - m)) (by rw [pow_succ, mul_two]; omega)
        have hne2 :=
          hardCluster_ne_extra k i (x := r₂.val - (n - m)) (by rw [pow_succ, mul_two]; omega)
        have hns1 : hardCluster k i (r₁.val - (n - m)) ≠ none := by
          rw [hardCluster_eq]
          have hne : r₁.val - (n - m) ≠ 2 ^ k + i.val := by omega
          simp [hne]
        have hns2 : hardCluster k i (r₂.val - (n - m)) ≠ none := by
          rw [hardCluster_eq]
          have hne : r₂.val - (n - m) ≠ 2 ^ k + i.val := by omega
          simp [hne]
        have hcb1 : paddedCluster n i (.inr ⟨r₁.val - (n - m), by omega⟩) =
            hardCluster k i (r₁.val - (n - m)) := by
          simp [paddedCluster, hlt1, k, m]
        have hcb2 : paddedCluster n i (.inr ⟨r₂.val - (n - m), by omega⟩) =
            hardCluster k i (r₂.val - (n - m)) := by
          simp [paddedCluster, hlt2, k, m]
        simp [paddedHardDist, hca, hcb1, hcb2, Ne.symm hne1, Ne.symm hne2, hns1, hns2]
  simpa [prefRank_eq] using hmono (prefRank (paddedLbProfile n) a b₁)
    (prefRank (paddedLbProfile n) a b₂) hrank

private theorem optCost_paddedHardMetric (n : ℕ) (hn : 1 ≤ n) (i : Fin (2 ^ Nat.log 2 n)) :
    optCost (paddedHardMetric n i) = 1 := by
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hm : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  apply le_antisymm
  · obtain ⟨M₀, hM₀⟩ := exists_optMatching (hardMetric k i)
    rw [optCost_hardMetric] at hM₀
    let M : Matching n :=
      { toFun := fun a ↦
          if ha : a.val < m then ⟨(M₀ ⟨a.val, ha⟩).val, lt_of_lt_of_le (M₀ _).isLt hm⟩
          else a
        invFun := fun b ↦
          if hb : b.val < m then ⟨(M₀.symm ⟨b.val, hb⟩).val, lt_of_lt_of_le (M₀.symm _).isLt hm⟩
          else b
        left_inv := fun a ↦ by
          by_cases ha : a.val < m
          · have hlt : (M₀ ⟨a.val, ha⟩).val < m := (M₀ _).isLt
            simp only [ha, hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
          · simp only [ha, ↓reduceDIte]
        right_inv := fun b ↦ by
          by_cases hb : b.val < m
          · have hlt : (M₀.symm ⟨b.val, hb⟩).val < m := (M₀.symm _).isLt
            simp only [hb, hlt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
          · simp only [hb, ↓reduceDIte] }
    refine le_trans (optCost_le (paddedHardMetric n i) M) ?_
    rw [matchingCost_eq]
    have hsplit : ∑ a : Fin n, abDist (paddedHardMetric n i) a (M a) =
        ∑ a ∈ (Finset.univ : Finset (Fin n)).filter (fun a ↦ a.val < m),
          abDist (paddedHardMetric n i) a (M a) +
        ∑ a ∈ (Finset.univ : Finset (Fin n)).filter (fun a ↦ ¬ a.val < m),
          abDist (paddedHardMetric n i) a (M a) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hextra : ∑ a ∈ (Finset.univ : Finset (Fin n)).filter (fun a ↦ ¬ a.val < m),
        abDist (paddedHardMetric n i) a (M a) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [paddedHardMetric_abDist]
      have hMa : M a = a := by simp [M, ha]
      rw [hMa]
      simp [paddedHardDist, paddedCluster, ha, k, m]
    have htree : ∑ a ∈ (Finset.univ : Finset (Fin n)).filter (fun a ↦ a.val < m),
        abDist (paddedHardMetric n i) a (M a) = matchingCost (hardMetric k i) M₀ := by
      rw [matchingCost_eq]
      refine Finset.sum_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.1 ha).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro a₀ _
        exact ⟨⟨a₀.val, lt_of_lt_of_le a₀.isLt hm⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, a₀.isLt⟩, rfl⟩
      · intro a ha
        have hlt : a.val < m := (Finset.mem_filter.1 ha).2
        rw [paddedHardMetric_abDist, hardMetric_abDist]
        simp [M, hlt, paddedHardDist, paddedCluster, hardDist_eq, k, m]
    rw [hextra, add_zero, htree, hM₀]
  · refine le_optCost (paddedHardMetric n i) fun M ↦ ?_
    let iN : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    have hi_dist : abDist (paddedHardMetric n i) iN (M iN) = 1 := by
      rw [paddedHardMetric_abDist]
      have hca : paddedCluster n i (.inl iN) = none := by
        simp [paddedCluster, hardCluster_eq, iN]
      have hcb := paddedCluster_inr_ne_none n i (M iN)
      simp [paddedHardDist, hca, Ne.symm hcb]
    rw [matchingCost_eq, ← hi_dist]
    exact Finset.single_le_sum (f := fun a ↦ abDist (paddedHardMetric n i) a (M a))
      (fun a _ ↦ abDist_nonneg _ a (M a)) (Finset.mem_univ iN)

/-- Theorem in Section 4 (`main.tex:326-328`): for every `n ≥ 1`, there exists an ordinal
matching instance such that every (possibly randomized) fractional matching `p` has distortion
at least `⌊log₂ n⌋ + 1` on some consistent metric with `optCost = 1`. -/
theorem rand_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : Profile n, ∀ p : Matrix (Fin n) (Fin n) ℝ, p ∈ doublyStochastic ℝ (Fin n) →
      ∃ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d ∧
        optCost d = 1 ∧ ((Nat.log 2 n : ℝ) + 1) * optCost d ≤ fracCost d p := by
  let k := Nat.log 2 n
  let m := 2 ^ k
  have hm : m ≤ n := Nat.pow_log_le_self 2 (by omega)
  let emb : Fin m ↪ Fin n :=
    ⟨fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt hm⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb : ∀ x : Fin m, (emb x).val = x.val := fun _ ↦ rfl
  refine ⟨paddedLbProfile n, fun p hp ↦ ?_⟩
  have hwalk : ∀ (r : ℕ) (v : ℕ), 1 ≤ v → Nat.log 2 v + r = k →
      ∃ i ∈ subtreeAgents k v,
        (r : ℝ) + 1 ≤ ∑ a ∈ subtreeAgents k v, ∑ b : Fin n,
          p (emb a) b * abDist (paddedHardMetric n i) (emb a) b := by
    intro r
    induction r with
    | zero =>
      intro v hv1 hlog
      obtain ⟨i, _, hi_mem⟩ := exists_leaf_of_log_eq hv1 (by omega)
      refine ⟨i, hi_mem, ?_⟩
      have hrow : ∑ b : Fin n, p (emb i) b = 1 := by
        have h := congr_fun (mem_doublyStochastic.1 hp).2.1 (emb i)
        simpa [Matrix.mulVec, dotProduct] using h
      have hdist1 : ∀ b : Fin n, abDist (paddedHardMetric n i) (emb i) b = 1 := by
        intro b
        rw [paddedHardMetric_abDist]
        have hca : paddedCluster n i (.inl (emb i)) = none := by
          simp [paddedCluster, hardCluster_eq, hemb, i.isLt, k]
        have hcb := paddedCluster_inr_ne_none n i b
        simp [paddedHardDist, hca, Ne.symm hcb]
      calc
        ((0 : ℕ) : ℝ) + 1 = ∑ b : Fin n, p (emb i) b * abDist (paddedHardMetric n i) (emb i) b := by
          simp [hdist1, hrow]
        _ ≤ ∑ a ∈ subtreeAgents k v, ∑ b : Fin n,
              p (emb a) b * abDist (paddedHardMetric n i) (emb a) b :=
          Finset.single_le_sum
            (f := fun a ↦ ∑ b : Fin n, p (emb a) b * abDist (paddedHardMetric n i) (emb a) b)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
              mul_nonneg ((mem_doublyStochastic.1 hp).1 _ _) (abDist_nonneg _ _ _))
            hi_mem
    | succ r ih =>
      intro v hv1 hlog
      have hvk : v < 2 ^ k := Nat.lt_pow_of_log_lt (by norm_num) (by omega)
      have hvk' : v < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
      let embItems : Finset (Fin n) := (subtreeItems k v).map emb
      have hesc : (1 : ℝ) ≤ ∑ a ∈ subtreeAgents k v, ∑ b ∈ embItemsᶜ, p (emb a) b := by
        rw [mem_doublyStochastic] at hp
        have hrow : ∀ a : Fin n, ∑ b : Fin n, p a b = 1 := by
          intro a; have h := congr_fun hp.2.1 a; simpa [Matrix.mulVec, dotProduct] using h
        have hcol : ∀ b : Fin n, ∑ a : Fin n, p a b = 1 := by
          intro b; have h := congr_fun hp.2.2 b; simpa [Matrix.vecMul, dotProduct] using h
        have htotal : ∑ a ∈ subtreeAgents k v, ∑ b : Fin n, p (emb a) b =
            ((subtreeAgents k v).card : ℝ) := by simp [hrow]
        have hinside : ∑ a ∈ subtreeAgents k v, ∑ b ∈ embItems, p (emb a) b ≤
            (embItems.card : ℝ) := by
          rw [Finset.sum_comm]
          calc
            ∑ b ∈ embItems, ∑ a ∈ subtreeAgents k v, p (emb a) b
                ≤ ∑ b ∈ embItems, ∑ a : Fin n, p a b := by
                  refine Finset.sum_le_sum fun b _ ↦ ?_
                  rw [← Finset.sum_map (subtreeAgents k v) emb (fun a ↦ p a b)]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun a _ _ ↦ hp.1 a b
            _ = (embItems.card : ℝ) := by simp [hcol]
        have hsplit : ∑ a ∈ subtreeAgents k v, ∑ b : Fin n, p (emb a) b =
            (∑ a ∈ subtreeAgents k v, ∑ b ∈ embItems, p (emb a) b) +
            (∑ a ∈ subtreeAgents k v, ∑ b ∈ embItemsᶜ, p (emb a) b) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦
            (Finset.sum_add_sum_compl embItems (fun b ↦ p (emb a) b)).symm
        have hdiff : ((subtreeItems k v).card : ℝ) + 1 = ((subtreeAgents k v).card : ℝ) := by
          rw [card_subtreeAgents k hv1 hvk', card_subtreeItems k hv1 hvk']
          exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2 ^ (k - Nat.log 2 v)))
        rw [Finset.card_map] at hinside
        linarith
      have ⟨hunion, hdisj⟩ := subtreeAgents_split k hv1 hvk
      rw [hunion, Finset.sum_union hdisj] at hesc
      have hlog2v : Nat.log 2 (2 * v) + r = k := by rw [log_two_mul hv1]; omega
      have hlog2v1 : Nat.log 2 (2 * v + 1) + r = k := by rw [log_two_mul_add_one hv1]; omega
      have hdist2 : ∀ {w : ℕ} {i a : Fin (2 ^ k)} {b : Fin n},
          (w = 2 * v ∨ w = 2 * v + 1) → w ∉ rootPath (2 ^ k + i.val) →
          v ∈ rootPath (2 ^ k + i.val) → w ∈ rootPath (2 ^ k + a.val) → b ∈ embItemsᶜ →
          abDist (paddedHardMetric n i) (emb a) b = 2 := by
        intro w i a b hw_child hwi hvi ha hb
        by_cases hbm : b.val < m
        · have hb_not : v ∉ rootPath b.val := by
            intro hvb
            have : b ∈ embItems := Finset.mem_map.2
              ⟨⟨b.val, hbm⟩, (mem_subtreeItems_iff _ _ _).2 hvb, Fin.ext rfl⟩
            exact (Finset.mem_compl.1 hb) this
          have h2 := hardDist_escaping_eq_two hv1 hvk hw_child hwi hvi ha hb_not
            (b := ⟨b.val, hbm⟩)
          rw [hardMetric_abDist] at h2
          rw [paddedHardMetric_abDist]
          simpa [paddedHardDist, paddedCluster, hbm, hardDist_eq, hemb, k, m] using h2
        · rw [paddedHardMetric_abDist]
          have hca : paddedCluster n i (.inl (emb a)) = hardCluster k i (m + a.val) := by
            simp [paddedCluster, hemb, k, m]
          have hcb : paddedCluster n i (.inr b) = some (2 ^ (k + 1)) := by
            simp [paddedCluster, hbm, k, m]
          have hne_ex :=
            hardCluster_ne_extra k i (x := m + a.val) (by rw [pow_succ, mul_two]; omega)
          have hne_none : hardCluster k i (m + a.val) ≠ none := by
            rw [hardCluster_eq]
            have : m + a.val ≠ 2 ^ k + i.val := fun h ↦ hwi (by simpa [m, h] using ha)
            simp [this]
          simp [paddedHardDist, hca, hcb, hne_ex, hne_none]
      have hcases : (1 / 2 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v), ∑ b ∈ embItemsᶜ, p (emb a) b ∨
          (1 / 2 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v + 1), ∑ b ∈ embItemsᶜ, p (emb a) b := by
        by_contra h; push Not at h; linarith
      rcases hcases with hleft | hright
      · obtain ⟨i, hi_good, hih⟩ := ih (2 * v + 1) (by omega) hlog2v1
        have hi_v : i ∈ subtreeAgents k v := by rw [hunion]; exact Finset.mem_union_right _ hi_good
        refine ⟨i, hi_v, ?_⟩
        have hwi : 2 * v ∉ rootPath (2 ^ k + i.val) := fun hmem ↦
          children_disjoint_rootPath hmem ((mem_subtreeAgents_iff _ _ _).1 hi_good)
        have hbad : (1 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v), ∑ b : Fin n,
            p (emb a) b * abDist (paddedHardMetric n i) (emb a) b :=
          rand_walk_step_bound (k := k) (w := 2 * v) hm
            (mem_doublyStochastic.1 hp).1 (d := paddedHardMetric n i) (B := embItemsᶜ) hleft
            (fun a ha b hb ↦ hdist2 (Or.inl rfl) hwi ((mem_subtreeAgents_iff _ _ _).1 hi_v)
              ((mem_subtreeAgents_iff _ _ _).1 ha) hb)
        rw [hunion, Finset.sum_union hdisj]
        push_cast
        linarith
      · obtain ⟨i, hi_good, hih⟩ := ih (2 * v) (by omega) hlog2v
        have hi_v : i ∈ subtreeAgents k v := by rw [hunion]; exact Finset.mem_union_left _ hi_good
        refine ⟨i, hi_v, ?_⟩
        have hwi : 2 * v + 1 ∉ rootPath (2 ^ k + i.val) := fun hmem ↦
          children_disjoint_rootPath ((mem_subtreeAgents_iff _ _ _).1 hi_good) hmem
        have hbad : (1 : ℝ) ≤ ∑ a ∈ subtreeAgents k (2 * v + 1), ∑ b : Fin n,
            p (emb a) b * abDist (paddedHardMetric n i) (emb a) b :=
          rand_walk_step_bound (k := k) (w := 2 * v + 1) hm
            (mem_doublyStochastic.1 hp).1 (d := paddedHardMetric n i) (B := embItemsᶜ) hright
            (fun a ha b hb ↦ hdist2 (Or.inr rfl) hwi ((mem_subtreeAgents_iff _ _ _).1 hi_v)
              ((mem_subtreeAgents_iff _ _ _).1 ha) hb)
        rw [hunion, Finset.sum_union hdisj]
        push_cast
        linarith
  obtain ⟨i, _, hcost⟩ := hwalk k 1 (by norm_num) (by simp)
  have hall : subtreeAgents k 1 = Finset.univ := by
    ext a
    simp only [mem_subtreeAgents_iff, Finset.mem_univ, iff_true]
    exact one_mem_rootPath (by positivity)
  rw [hall] at hcost
  refine ⟨paddedHardMetric n i, consistentMetric_padded n hn i,
    optCost_paddedHardMetric n hn i, ?_⟩
  rw [optCost_paddedHardMetric n hn i, mul_one, fracCost_eq]
  calc
    ((k : ℝ) + 1) ≤ ∑ a : Fin m, ∑ b : Fin n,
          p (emb a) b * abDist (paddedHardMetric n i) (emb a) b := hcost
    _ = ∑ a ∈ (Finset.univ : Finset (Fin m)).map emb,
          ∑ b : Fin n, p a b * abDist (paddedHardMetric n i) a b :=
          (Finset.sum_map (Finset.univ : Finset (Fin m)) emb
            (fun a ↦ ∑ b : Fin n, p a b * abDist (paddedHardMetric n i) a b)).symm
    _ ≤ ∑ a : Fin n, ∑ b : Fin n, p a b * abDist (paddedHardMetric n i) a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦
            Finset.sum_nonneg fun b _ ↦
              mul_nonneg ((mem_doublyStochastic.1 hp).1 a b) (abDist_nonneg _ a b)

/-- Asymptotic `Ω(log n)` corollary (`main.tex:326-328`): every randomized mechanism has worst-case
distortion at least `(1 / log 2) * log n` for every `n ≥ 1`. -/
theorem rand_lower_bound_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : Profile n, ∀ p : Matrix (Fin n) (Fin n) ℝ, p ∈ doublyStochastic ℝ (Fin n) →
      ∃ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d ∧
        0 < optCost d ∧ (Real.log n / Real.log 2) * optCost d ≤ fracCost d p := by
  obtain ⟨P, hP⟩ := rand_lower_bound n hn
  refine ⟨P, fun p hp ↦ ?_⟩
  obtain ⟨d, hcon, hopt, hcost⟩ := hP p hp
  refine ⟨d, hcon, by linarith, ?_⟩
  have hlt_pow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
  have hlog : Real.log n / Real.log 2 ≤ (Nat.log 2 n : ℝ) + 1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hlog2]
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log (by positivity) hlt_pow
    rw [Real.log_pow] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  calc
    (Real.log n / Real.log 2) * optCost d ≤ ((Nat.log 2 n : ℝ) + 1) * optCost d :=
      mul_le_mul_of_nonneg_right hlog (by linarith)
    _ ≤ fracCost d p := hcost

end Papers.arxiv_2305_12119

end
