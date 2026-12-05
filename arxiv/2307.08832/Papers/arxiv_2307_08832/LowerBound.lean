module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs,
   "Resource Augmentation Analysis of the Greedy Algorithm for the Online Transportation
   Problem", arXiv:2307.08832, https://arxiv.org/abs/2307.08832. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08832.UpperBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Lower Bound for `GREEDY_k` and Non-Vacuity Witnesses

This module formalizes Section 2.3 (Theorem 2.8 / `\label{thm:kweak_lowerbound}`) of Arndt,
Ascher, and Pruhs (`arXiv:2307.08832`), showing that the competitive ratio upper bound
`1 + 2 / (k - 2)` for `GREEDY_k` (`k ≥ 3`) is asymptotically tight on the real line `ℝ`.

To ensure the lower bound holds uniformly across **all** greedy tie-breaking rules, we perturb
the first server site from `-1` to `-1 - δ` for a small `δ > 0`; this strictly breaks every
distance tie so that the greedy assignment is unique, while keeping `OPT(I) = k^{m - 1} (1 + δ)`
exact and achieving competitive ratio approaching `1 + 2 / (k - 2)` as `m → ∞` and `δ → 0⁺`.

We also include concrete intended-domain non-vacuity witnesses on `ℝ` for the main upper bound,
branching response trees, tree decompositions, and the cycle-breaking lemma.

## Main definitions

* `Papers.arxiv_2307_08832.lowerBoundInstance`: the `m`-site real-line instance `I(k, m, δ)`.
* `Papers.arxiv_2307_08832.lowerBoundGreedy`: the unique `k`-augmented greedy assignment on
  `lowerBoundInstance k m δ`.

## Main results

* `Papers.arxiv_2307_08832.greedy_competitive_lower_bound`: Theorem `thm:kweak_lowerbound`,
  proving that for all `k ≥ 3` and `ε > 0`, there exists a feasible real-line instance `I`
  with positive server capacities and a greedy assignment such that every `k`-augmented greedy
  assignment `σ` satisfies `GREEDY_k(I) > (1 + 2 / (k - 2) - ε) * OPT(I)`.
* `Papers.arxiv_2307_08832.nonvacuity_upper_bound`: non-degenerate witness on `ℝ` for
  `greedy_competitive_ratio`.
* `Papers.arxiv_2307_08832.nonvacuity_branching_responseTree_and_cycle`: non-degenerate
  height-2 branching `ResponseTree`, `TreeDecomposition`, and cycle witness for `lemma:2.4`.
-/

public section

namespace Papers.arxiv_2307_08832

section LowerBoundConstruction

/-- Cumulative request offset before batch `b` (0-indexed): `∑_{i < b} k^{m - 1 - i}`. -/
def batchOffset (k m b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, k ^ (m - 1 - i)

private theorem batchOffset_zero (k m : ℕ) : batchOffset k m 0 = 0 := by
  simp [batchOffset]

private theorem batchOffset_succ (k m b : ℕ) :
    batchOffset k m (b + 1) = batchOffset k m b + k ^ (m - 1 - b) := by
  simp [batchOffset, Finset.sum_range_succ]

private theorem batchOffset_mono (k m : ℕ) : Monotone (batchOffset k m) := by
  intro a b hab
  unfold batchOffset
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem batchOffset_strictMono_of_pos {k m : ℕ} (hk : 0 < k) {a b : ℕ} (hab : a < b) :
    batchOffset k m a < batchOffset k m b := by
  have h1 : batchOffset k m a < batchOffset k m (a + 1) := by
    rw [batchOffset_succ]
    have hpow : 0 < k ^ (m - 1 - a) := pow_pos hk _
    omega
  exact lt_of_lt_of_le h1 (batchOffset_mono k m hab)

/-- Given `r < batchOffset k m m`, find the unique batch `b : Fin m` such that
`batchOffset k m b ≤ r < batchOffset k m (b + 1)`. -/
def batchOf (k m : ℕ) (r : Fin (batchOffset k m m)) : Fin m :=
  let rec aux : (b : ℕ) → b ≤ m → r.1 < batchOffset k m b → Fin m
    | 0, _, h => absurd h (by simp [batchOffset])
    | b + 1, hb, h =>
        if hlt : r.1 < batchOffset k m b then
          aux b (Nat.le_of_succ_le hb) hlt
        else
          ⟨b, hb⟩
  aux m le_rfl r.2

private theorem batchOf_spec_aux (k m : ℕ) (r : Fin (batchOffset k m m)) :
    ∀ (b : ℕ) (hb : b ≤ m) (h : r.1 < batchOffset k m b),
      let res := batchOf.aux k m r b hb h
      batchOffset k m res.1 ≤ r.1 ∧ r.1 < batchOffset k m (res.1 + 1)
  | 0, _, h => absurd h (by simp [batchOffset])
  | b + 1, hb, h => by
      dsimp only [batchOf.aux]
      split_ifs with hlt
      · exact batchOf_spec_aux k m r b (Nat.le_of_succ_le hb) hlt
      · exact ⟨Nat.le_of_not_lt hlt, h⟩

private theorem batchOf_spec (k m : ℕ) (r : Fin (batchOffset k m m)) :
    batchOffset k m (batchOf k m r).1 ≤ r.1 ∧
      r.1 < batchOffset k m ((batchOf k m r).1 + 1) :=
  batchOf_spec_aux k m r m le_rfl r.2

private theorem batchOf_eq_iff {k m : ℕ} (r : Fin (batchOffset k m m)) (b : Fin m) :
    batchOf k m r = b ↔ batchOffset k m b.1 ≤ r.1 ∧ r.1 < batchOffset k m (b.1 + 1) := by
  constructor
  · rintro rfl
    exact batchOf_spec k m r
  · rintro ⟨hlo, hhi⟩
    have hsp := batchOf_spec k m r
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have hle : batchOffset k m ((batchOf k m r).1 + 1) ≤ batchOffset k m b.1 :=
        batchOffset_mono k m hlt
      omega
    · have hle : batchOffset k m (b.1 + 1) ≤ batchOffset k m (batchOf k m r).1 :=
        batchOffset_mono k m hgt
      omega

private theorem lt_of_batchOf_lt {k m : ℕ} {p r : Fin (batchOffset k m m)}
    (h : batchOf k m p < batchOf k m r) : p < r := by
  have hp := batchOf_spec k m p
  have hr := batchOf_spec k m r
  have hle : batchOffset k m ((batchOf k m p).1 + 1) ≤ batchOffset k m (batchOf k m r).1 :=
    batchOffset_mono k m h
  exact Fin.lt_def.mpr (by omega)

private theorem batchOf_le_of_lt {k m : ℕ} {p r : Fin (batchOffset k m m)} (h : p < r) :
    batchOf k m p ≤ batchOf k m r := by
  by_contra hgt
  push Not at hgt
  exact absurd (lt_trans h (lt_of_batchOf_lt hgt)) (lt_irrefl _)

private theorem card_batch_eq (k m : ℕ) (b : Fin m) :
    (Finset.univ.filter fun r : Fin (batchOffset k m m) ↦ batchOf k m r = b).card =
      k ^ (m - 1 - b.1) := by
  have hle_m : batchOffset k m (b.1 + 1) ≤ batchOffset k m m :=
    batchOffset_mono k m b.2
  have hcard :
      (Finset.univ.filter fun r : Fin (batchOffset k m m) ↦ batchOf k m r = b).card =
        (Finset.univ : Finset (Fin (k ^ (m - 1 - b.1)))).card := by
    refine Finset.card_bij
      (fun (r : Fin (batchOffset k m m)) hr ↦ (⟨r.1 - batchOffset k m b.1, by
        have hsp := (batchOf_eq_iff r b).mp (Finset.mem_filter.mp hr).2
        rw [batchOffset_succ] at hsp
        omega⟩ : Fin (k ^ (m - 1 - b.1)))) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a ha b' hb' heq
      have ha_sp := (batchOf_eq_iff a b).mp (Finset.mem_filter.mp ha).2
      have hb_sp := (batchOf_eq_iff b' b).mp (Finset.mem_filter.mp hb').2
      have hval := congrArg Fin.val heq
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro t _
      have ht_lt : batchOffset k m b.1 + t.1 < batchOffset k m m := by
        have h1 : batchOffset k m b.1 + t.1 < batchOffset k m (b.1 + 1) := by
          rw [batchOffset_succ]
          omega
        exact lt_of_lt_of_le h1 hle_m
      refine ⟨⟨batchOffset k m b.1 + t.1, ht_lt⟩, ?_, Fin.ext (by simp)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [batchOf_eq_iff, batchOffset_succ]
      dsimp only
      exact ⟨Nat.le_add_right _ _, by omega⟩
  simpa using hcard

/-- The real-line lower-bound instance `I(k, m, δ)` (Section 2.3 of `arXiv:2307.08832`, with
`s_1 = -1 - δ` strictly breaking distance ties):
* `m` server sites: `s_0 = -1 - δ` and `s_j = 2^j - 1` for `1 ≤ j < m`, with offline capacities
  `a_j = k^{m - 1 - j}`.
* `m` request batches: batch `b` has `k^{m - 1 - b}` requests at location `2^b - 1` (`0` for
  `b = 0`). -/
abbrev lowerBoundInstance (k m : ℕ) (δ : ℝ) : TransportationInstance ℝ where
  numServers := m
  numRequests := batchOffset k m m
  serverLoc j := if j.1 = 0 then -1 - δ else (2 : ℝ) ^ j.1 - 1
  serverCap j := k ^ (m - 1 - j.1)
  reqLoc r := (2 : ℝ) ^ (batchOf k m r).1 - 1

/-- The intended greedy assignment on `lowerBoundInstance k m δ`: batch `b` (`0 ≤ b < m - 1`) is
assigned to server `b + 1`, and the final batch `m - 1` is assigned to server `0`. -/
def lowerBoundGreedy (k m : ℕ) (hm : 2 ≤ m) (r : Fin (batchOffset k m m)) : Fin m :=
  let b := batchOf k m r
  if h : b.1 + 1 < m then ⟨b.1 + 1, h⟩ else ⟨0, by omega⟩

/-- The offline optimal assignment on `lowerBoundInstance k m δ`: batch `b` is assigned to
server `b`. -/
def lowerBoundOpt (k m : ℕ) (r : Fin (batchOffset k m m)) : Fin m :=
  batchOf k m r

/-- Every server site in `lowerBoundInstance k m δ` has positive offline capacity when `k ≥ 1`. -/
theorem lowerBoundInstance_cap_pos {k m : ℕ} (hk : 1 ≤ k) (δ : ℝ) (j : Fin m) :
    0 < (lowerBoundInstance k m δ).serverCap j :=
  pow_pos (by omega) _

/-- `lowerBoundOpt` is a valid offline assignment on `lowerBoundInstance k m δ`. -/
theorem lowerBoundOpt_isValid (k m : ℕ) (δ : ℝ) :
    (lowerBoundInstance k m δ).IsValidAssignment 1 (lowerBoundOpt k m) := by
  refine ((lowerBoundInstance k m δ).isValidAssignment_iff 1 (lowerBoundOpt k m)).mpr fun j ↦ ?_
  rw [totalLoad_eq_card, one_mul]
  change (Finset.univ.filter fun r : Fin (batchOffset k m m) ↦ batchOf k m r = j).card ≤
    k ^ (m - 1 - j.1)
  rw [card_batch_eq]

/-- `lowerBoundInstance k m δ` is feasible. -/
theorem lowerBoundInstance_isFeasible (k m : ℕ) (δ : ℝ) :
    (lowerBoundInstance k m δ).IsFeasible := by
  rw [(lowerBoundInstance k m δ).isFeasible_iff]
  change batchOffset k m m ≤ ∑ j : Fin m, k ^ (m - 1 - j.1)
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ k ^ (m - 1 - i)) m]
  exact le_rfl

/-- Exact offline optimal cost `OPT(I(k, m, δ)) = k^{m - 1} * (1 + δ)` when `m ≥ 1` and `δ ≥ 0`. -/
theorem lowerBoundInstance_optCost {k m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    (lowerBoundInstance k m δ).optCost = (k : ℝ) ^ (m - 1) * (1 + δ) := by
  set I := lowerBoundInstance k m δ
  have hfeas : I.IsFeasible := lowerBoundInstance_isFeasible k m δ
  apply le_antisymm
  · -- Upper bound via `lowerBoundOpt`: batch 0 costs `k^{m-1} * (1 + δ)`, batches `≥ 1` cost `0`.
    refine le_trans (I.optCost_le (lowerBoundOpt_isValid k m δ)) ?_
    rw [I.cost_eq_sum (lowerBoundOpt k m)]
    have hsplit :
        ∑ r : Fin (batchOffset k m m), dist (I.serverLoc (lowerBoundOpt k m r)) (I.reqLoc r) =
          ∑ b : Fin m, ∑ r ∈ Finset.univ.filter (fun r ↦ batchOf k m r = b),
            dist (I.serverLoc b) (I.reqLoc r) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (batchOffset k m m))))
        (t := (Finset.univ : Finset (Fin m)))
        (g := batchOf k m) (fun _ _ ↦ Finset.mem_univ _)
        (fun r ↦ dist (I.serverLoc (lowerBoundOpt k m r)) (I.reqLoc r))
      rw [← hfib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hb : batchOf k m r = b := (Finset.mem_filter.mp hr).2
      simp [lowerBoundOpt, hb]
    rw [hsplit]
    let j0 : Fin m := ⟨0, hm⟩
    rw [Finset.sum_eq_single j0]
    · have hterm : ∀ r ∈ Finset.univ.filter (fun r ↦ batchOf k m r = j0),
          dist (I.serverLoc j0) (I.reqLoc r) = 1 + δ := by
        intro r hr
        have hb : batchOf k m r = j0 := (Finset.mem_filter.mp hr).2
        simp only [I, j0, hb, ↓reduceIte, pow_zero, sub_self, Real.dist_eq, sub_zero]
        rw [abs_of_neg (by linarith)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_batch_eq]
      simp only [j0, Nat.sub_zero, nsmul_eq_mul, Nat.cast_pow]
      exact le_rfl
    · intro b _ hne
      have hb_ne : b.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hb : batchOf k m r = b := (Finset.mem_filter.mp hr).2
      simp [I, hb, hb_ne]
    · intro hnot
      exact absurd (Finset.mem_univ j0) hnot
  · -- Lower bound: any valid offline assignment assigns at least `k^{m-1}` requests to server `0`,
    -- and every request has distance at least `1 + δ` from server `0`.
    refine I.le_optCost hfeas fun τ hτ ↦ ?_
    rw [I.cost_eq_sum τ]
    let j0 : Fin I.numServers := ⟨0, hm⟩
    have hcard0 : k ^ (m - 1) ≤ totalLoad τ j0 := by
      have htot : ∑ j : Fin I.numServers, totalLoad τ j = batchOffset k m m := sum_totalLoad τ
      have hother :
          ∑ j ∈ Finset.univ.erase j0, totalLoad τ j ≤
            ∑ j ∈ Finset.univ.erase j0, I.serverCap j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h := (I.isValidAssignment_iff 1 τ).mp hτ j
        simpa using h
      have hsum_cap : ∑ j : Fin I.numServers, I.serverCap j = batchOffset k m m := by
        change ∑ j : Fin m, k ^ (m - 1 - j.1) = ∑ i ∈ Finset.range m, k ^ (m - 1 - i)
        exact Fin.sum_univ_eq_sum_range (fun i ↦ k ^ (m - 1 - i)) m
      have hsplit_load := Finset.add_sum_erase (s := Finset.univ) (f := totalLoad τ)
        (Finset.mem_univ j0)
      have hsplit_cap := Finset.add_sum_erase (s := Finset.univ) (f := I.serverCap)
        (Finset.mem_univ j0)
      have hcap0 : I.serverCap j0 = k ^ (m - 1) := by simp [I, j0]
      rw [htot] at hsplit_load
      rw [hsum_cap, hcap0] at hsplit_cap
      omega
    have hdist0 : ∀ r ∈ Finset.univ.filter (fun r : Fin I.numRequests ↦ τ r = j0),
        1 + δ ≤ dist (I.serverLoc (τ r)) (I.reqLoc r) := by
      intro r hr
      have hτr : τ r = j0 := (Finset.mem_filter.mp hr).2
      rw [hτr]
      simp only [I, j0, ↓reduceIte, Real.dist_eq]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (batchOf k m r).1 :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [abs_of_neg (by linarith)]
      linarith
    calc
      (k : ℝ) ^ (m - 1) * (1 + δ)
          ≤ (totalLoad τ j0 : ℝ) * (1 + δ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by linarith)
      _ = ∑ _r ∈ Finset.univ.filter (fun r : Fin I.numRequests ↦ τ r = j0), (1 + δ) := by
            rw [totalLoad_eq_card, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin I.numRequests ↦ τ r = j0),
            dist (I.serverLoc (τ r)) (I.reqLoc r) :=
            Finset.sum_le_sum hdist0
      _ ≤ ∑ r : Fin I.numRequests, dist (I.serverLoc (τ r)) (I.reqLoc r) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg

private theorem lowerBoundGreedy_fiber {k m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    (Finset.univ.filter fun r : Fin (batchOffset k m m) ↦ lowerBoundGreedy k m hm r = j) =
      if h : j.1 = 0 then
        Finset.univ.filter fun r ↦ batchOf k m r = ⟨m - 1, by omega⟩
      else
        Finset.univ.filter fun r ↦ batchOf k m r = ⟨j.1 - 1, by omega⟩ := by
  split_ifs with hj0
  · ext r
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, lowerBoundGreedy]
    split_ifs with hlt
    · constructor
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
    · constructor
      · intro _
        have hb := (batchOf k m r).2
        exact Fin.ext (by dsimp only; omega)
      · intro _
        exact Fin.ext hj0.symm
  · ext r
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, lowerBoundGreedy]
    split_ifs with hlt
    · constructor
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by dsimp only; omega)
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by dsimp only; omega)
    · constructor
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        have hj2 := j.2
        omega

private theorem lowerBoundGreedy_totalLoad {k m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    totalLoad (lowerBoundGreedy k m hm) j =
      if j.1 = 0 then 1 else k * k ^ (m - 1 - j.1) := by
  rw [totalLoad_eq_card, lowerBoundGreedy_fiber hm j]
  split_ifs with hj0
  · rw [card_batch_eq]
    have hsub : m - 1 - (m - 1) = 0 := Nat.sub_self _
    simp
  · rw [card_batch_eq]
    have hsub : m - 1 - (j.1 - 1) = (m - 1 - j.1) + 1 := by omega
    rw [hsub, pow_succ']

/-- `lowerBoundGreedy` is a valid `k`-augmented assignment on `lowerBoundInstance k m δ`. -/
theorem lowerBoundGreedy_isValid {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (δ : ℝ) :
    (lowerBoundInstance k m δ).IsValidAssignment k (lowerBoundGreedy k m hm) := by
  refine ((lowerBoundInstance k m δ).isValidAssignment_iff k (lowerBoundGreedy k m hm)).mpr
    fun j ↦ ?_
  rw [lowerBoundGreedy_totalLoad hm j]
  dsimp only [lowerBoundInstance]
  split_ifs with hj0
  · exact Nat.mul_pos hk (pow_pos hk _)
  · exact le_rfl

/-- Compute `loadBefore` of `lowerBoundGreedy` at every site `j` and request `r`. -/
private theorem lowerBoundGreedy_loadBefore {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (j : Fin m)
    (r : Fin (batchOffset k m m)) :
    (j.1 = 0 → loadBefore (lowerBoundGreedy k m hm) j r = 0) ∧
    (1 ≤ j.1 → j.1 ≤ (batchOf k m r).1 →
      loadBefore (lowerBoundGreedy k m hm) j r = k * k ^ (m - 1 - j.1)) ∧
    ((batchOf k m r).1 < j.1 →
      loadBefore (lowerBoundGreedy k m hm) j r < k * k ^ (m - 1 - j.1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hj0
    rw [loadBefore_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hpr, hgp⟩
    have hp_mem : p ∈ Finset.univ.filter (fun q ↦ lowerBoundGreedy k m hm q = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp⟩
    rw [lowerBoundGreedy_fiber hm j] at hp_mem
    simp only [hj0, ↓reduceDIte] at hp_mem
    have hbp : batchOf k m p = ⟨m - 1, by omega⟩ := (Finset.mem_filter.mp hp_mem).2
    have hle := batchOf_le_of_lt hpr
    have hbr : batchOf k m r = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      have h1 : (batchOf k m p).1 ≤ (batchOf k m r).1 := hle
      rw [hbp] at h1
      dsimp only at h1 ⊢
      have h2 := (batchOf k m r).2
      omega
    -- Batch `m - 1` has size `1`, so `p = r`, contradicting `p < r`.
    have hp_sp := (batchOf_eq_iff p ⟨m - 1, by omega⟩).mp hbp
    have hr_sp := (batchOf_eq_iff r ⟨m - 1, by omega⟩).mp hbr
    rw [batchOffset_succ] at hp_sp hr_sp
    have hsub : m - 1 - (m - 1) = 0 := Nat.sub_self _
    rw [hsub, pow_zero] at hp_sp hr_sp
    have hlt : p.1 < r.1 := hpr
    omega
  · intro hj1 hjb
    have hj0 : j.1 ≠ 0 := by omega
    have hsub :
        (Finset.univ.filter fun p : Fin (batchOffset k m m) ↦
          p < r ∧ lowerBoundGreedy k m hm p = j) =
        (Finset.univ.filter fun p : Fin (batchOffset k m m) ↦
          lowerBoundGreedy k m hm p = j) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h ↦ h.2
      · intro hgp
        refine ⟨?_, hgp⟩
        have hp_mem : p ∈ Finset.univ.filter (fun q ↦ lowerBoundGreedy k m hm q = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp⟩
        rw [lowerBoundGreedy_fiber hm j] at hp_mem
        simp only [hj0, ↓reduceDIte] at hp_mem
        have hbp : batchOf k m p = ⟨j.1 - 1, by omega⟩ := (Finset.mem_filter.mp hp_mem).2
        refine lt_of_batchOf_lt ?_
        rw [hbp]
        exact Fin.lt_def.mpr (by dsimp only; omega)
    rw [loadBefore_eq_card, hsub, ← totalLoad_eq_card, lowerBoundGreedy_totalLoad hm j]
    simp only [hj0, ↓reduceIte]
  · intro hlt
    have hj0 : j.1 ≠ 0 := by omega
    by_cases hnext : j.1 = (batchOf k m r).1 + 1
    · have hgr : lowerBoundGreedy k m hm r = j := by
        simp only [lowerBoundGreedy]
        have hltm : (batchOf k m r).1 + 1 < m := by omega
        simp only [hltm, ↓reduceDIte]
        exact Fin.ext hnext.symm
      calc
        loadBefore (lowerBoundGreedy k m hm) j r
            = loadBefore (lowerBoundGreedy k m hm) (lowerBoundGreedy k m hm r) r := by rw [hgr]
        _ < totalLoad (lowerBoundGreedy k m hm) (lowerBoundGreedy k m hm r) :=
            loadBefore_lt_totalLoad _ r
        _ = totalLoad (lowerBoundGreedy k m hm) j := by rw [hgr]
        _ = k * k ^ (m - 1 - j.1) := by
            rw [lowerBoundGreedy_totalLoad hm j]
            simp only [hj0, ↓reduceIte]
    · -- No request `p < r` is assigned by `lowerBoundGreedy` to `j` when `j > batchOf r + 1`.
      have hzero : loadBefore (lowerBoundGreedy k m hm) j r = 0 := by
        rw [loadBefore_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨hpr, hgp⟩
        have hp_mem : p ∈ Finset.univ.filter (fun q ↦ lowerBoundGreedy k m hm q = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp⟩
        rw [lowerBoundGreedy_fiber hm j] at hp_mem
        simp only [hj0, ↓reduceDIte] at hp_mem
        have hbp : batchOf k m p = ⟨j.1 - 1, by omega⟩ := (Finset.mem_filter.mp hp_mem).2
        have hle : (batchOf k m p).1 ≤ (batchOf k m r).1 := batchOf_le_of_lt hpr
        rw [hbp] at hle
        dsimp only at hle
        omega
      rw [hzero]
      exact Nat.mul_pos hk (pow_pos hk _)

/-- Exact distance from each server site to a request in batch `b` on `lowerBoundInstance`. -/
private theorem lowerBound_dist_lt_of_ne {k m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (r : Fin (batchOffset k m m)) (hb : (batchOf k m r).1 + 1 < m) (j : Fin m)
    (hj0_or_gt : j.1 = 0 ∨ (batchOf k m r).1 + 1 < j.1) :
    dist ((lowerBoundInstance k m δ).serverLoc ⟨(batchOf k m r).1 + 1, hb⟩)
        ((lowerBoundInstance k m δ).reqLoc r) <
      dist ((lowerBoundInstance k m δ).serverLoc j)
        ((lowerBoundInstance k m δ).reqLoc r) := by
  set b := (batchOf k m r).1
  have hnext_dist :
      dist ((lowerBoundInstance k m δ).serverLoc ⟨b + 1, hb⟩)
          ((lowerBoundInstance k m δ).reqLoc r) = (2 : ℝ) ^ b := by
    simp only [Nat.succ_ne_zero, ↓reduceIte, Real.dist_eq, b]
    have hpow : (2 : ℝ) ^ (b + 1) - 1 - ((2 : ℝ) ^ b - 1) = (2 : ℝ) ^ b := by
      rw [pow_succ']
      ring
    rw [hpow, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) b)]
  rw [hnext_dist]
  rcases hj0_or_gt with hj0 | hgt
  · simp only [hj0, ↓reduceIte, Real.dist_eq, b]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos (by norm_num) b
    have hneg : -1 - δ - ((2 : ℝ) ^ b - 1) = -((2 : ℝ) ^ b + δ) := by ring
    rw [hneg, abs_neg, abs_of_pos (by linarith)]
    linarith
  · have hj_ne : j.1 ≠ 0 := by omega
    simp only [hj_ne, ↓reduceIte, Real.dist_eq, b]
    have hle : b + 2 ≤ j.1 := by omega
    have hpow_le : (2 : ℝ) ^ (b + 2) ≤ (2 : ℝ) ^ j.1 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos (by norm_num) b
    have h4 : (2 : ℝ) ^ (b + 2) = 4 * (2 : ℝ) ^ b := by
      rw [pow_succ', pow_succ']
      ring
    have hdiff_pos : 0 < (2 : ℝ) ^ j.1 - 1 - ((2 : ℝ) ^ b - 1) := by linarith
    rw [abs_of_pos hdiff_pos]
    linarith

/-- `lowerBoundGreedy` is a `k`-augmented greedy assignment on `lowerBoundInstance k m δ`. -/
theorem lowerBoundGreedy_isGreedy {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (lowerBoundInstance k m δ).IsGreedyAssignment k (lowerBoundGreedy k m hm) := by
  refine ((lowerBoundInstance k m δ).isGreedyAssignment_iff k (lowerBoundGreedy k m hm)).mpr
    ⟨lowerBoundGreedy_isValid hk hm δ, fun r j hj ↦ ?_⟩
  have hlb := lowerBoundGreedy_loadBefore hk hm j r
  by_cases hlt : (batchOf k m r).1 + 1 < m
  · have hgr : lowerBoundGreedy k m hm r = ⟨(batchOf k m r).1 + 1, hlt⟩ := by
      simp [lowerBoundGreedy, hlt]
    rw [hgr]
    by_cases hjeq : j = ⟨(batchOf k m r).1 + 1, hlt⟩
    · subst hjeq
      exact le_rfl
    · have hj_cases : j.1 = 0 ∨ (batchOf k m r).1 + 1 < j.1 := by
        by_contra hnot
        push Not at hnot
        have hj1 : 1 ≤ j.1 := by omega
        have hjb : j.1 ≤ (batchOf k m r).1 := by
          have hne_val : j.1 ≠ (batchOf k m r).1 + 1 := fun h ↦ hjeq (Fin.ext h)
          omega
        have hfull := hlb.2.1 hj1 hjb
        change loadBefore (lowerBoundGreedy k m hm) j r < k * k ^ (m - 1 - j.1) at hj
        omega
      exact (lowerBound_dist_lt_of_ne hδ r hlt j hj_cases).le
  · -- Last batch: every server `j ≥ 1` is full, so `j = 0 = lowerBoundGreedy r`.
    have hj0 : j.1 = 0 := by
      by_contra hne
      have hj1 : 1 ≤ j.1 := by omega
      have hjb : j.1 ≤ (batchOf k m r).1 := by
        have hj_lt : j.1 < m := j.2
        omega
      have hfull := hlb.2.1 hj1 hjb
      change loadBefore (lowerBoundGreedy k m hm) j r < k * k ^ (m - 1 - j.1) at hj
      omega
    have hgr : lowerBoundGreedy k m hm r = j := by
      simp only [lowerBoundGreedy, hlt, ↓reduceDIte]
      exact Fin.ext hj0.symm
    rw [hgr]

/-- Uniqueness of the greedy assignment on `lowerBoundInstance k m δ` for any `δ > 0`:
every `k`-augmented greedy assignment `σ` equals `lowerBoundGreedy`. -/
theorem eq_lowerBoundGreedy_of_isGreedy {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ)
    {σ : Fin (batchOffset k m m) → Fin m}
    (hσ : (lowerBoundInstance k m δ).IsGreedyAssignment k σ) :
    σ = lowerBoundGreedy k m hm := by
  funext r
  -- Strong induction on `r.1`.
  suffices ∀ (t : ℕ) (ht : t < batchOffset k m m),
      σ ⟨t, ht⟩ = lowerBoundGreedy k m hm ⟨t, ht⟩ from this r.1 r.2
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    let r₀ : Fin (batchOffset k m m) := ⟨t, ht⟩
    change σ r₀ = lowerBoundGreedy k m hm r₀
    have hload_eq : ∀ j : Fin m,
        loadBefore σ j r₀ = loadBefore (lowerBoundGreedy k m hm) j r₀ := by
      intro j
      rw [loadBefore_eq_card, loadBefore_eq_card]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hp, hpeq⟩
      · refine ⟨hp, ?_⟩
        rwa [← ih p.1 hp p.2]
      · refine ⟨hp, ?_⟩
        rwa [ih p.1 hp p.2]
    have hσ_val := ((lowerBoundInstance k m δ).isGreedyAssignment_iff k σ).mp hσ
    have hσr_unfull : loadBefore σ (σ r₀) r₀ < k * (lowerBoundInstance k m δ).serverCap (σ r₀) :=
      ((lowerBoundInstance k m δ).isValidAssignment_iff_loadBefore_lt k σ).mp hσ_val.1 r₀
    rw [hload_eq (σ r₀)] at hσr_unfull
    have hlb_σr := lowerBoundGreedy_loadBefore hk hm (σ r₀) r₀
    by_cases hlt : (batchOf k m r₀).1 + 1 < m
    · let jnext : Fin m := ⟨(batchOf k m r₀).1 + 1, hlt⟩
      have hgr_eq : lowerBoundGreedy k m hm r₀ = jnext := by
        simp [lowerBoundGreedy, jnext, hlt]
      rw [hgr_eq]
      by_contra hne
      have hj_cases : (σ r₀).1 = 0 ∨ (batchOf k m r₀).1 + 1 < (σ r₀).1 := by
        by_contra hnot
        push Not at hnot
        have hj1 : 1 ≤ (σ r₀).1 := by omega
        have hjb : (σ r₀).1 ≤ (batchOf k m r₀).1 := by
          have hne_val : (σ r₀).1 ≠ (batchOf k m r₀).1 + 1 := fun h ↦ hne (Fin.ext h)
          omega
        have hfull := hlb_σr.2.1 hj1 hjb
        dsimp only [lowerBoundInstance] at hσr_unfull
        omega
      have hjnext_unfull :
          loadBefore σ jnext r₀ < k * (lowerBoundInstance k m δ).serverCap jnext := by
        rw [hload_eq jnext]
        have hlb_next := lowerBoundGreedy_loadBefore hk hm jnext r₀
        have hlt_next : (batchOf k m r₀).1 < jnext.1 := by simp [jnext]
        exact hlb_next.2.2 hlt_next
      have hle_dist := hσ_val.2 r₀ jnext hjnext_unfull
      have hlt_dist := lowerBound_dist_lt_of_ne hδ r₀ hlt (σ r₀) hj_cases
      dsimp only [jnext] at hle_dist
      linarith
    · have hj0 : (σ r₀).1 = 0 := by
        by_contra hne
        have hj1 : 1 ≤ (σ r₀).1 := by omega
        have hjb : (σ r₀).1 ≤ (batchOf k m r₀).1 := by
          have := (σ r₀).2
          omega
        have hfull := hlb_σr.2.1 hj1 hjb
        dsimp only [lowerBoundInstance] at hσr_unfull
        omega
      simp only [lowerBoundGreedy, hlt, ↓reduceDIte]
      exact Fin.ext hj0

/-- Exact cost of `lowerBoundGreedy` on `lowerBoundInstance k m δ`:
`cost = δ + k^{m - 1} * (1 + 2 / (k - 2)) * (1 - (2 / k)^m)`. -/
theorem lowerBoundGreedy_cost {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (lowerBoundInstance k m δ).cost (lowerBoundGreedy k m hm) =
      δ + (k : ℝ) ^ (m - 1) * (1 + 2 / ((k : ℝ) - 2)) * (1 - (2 / (k : ℝ)) ^ m) := by
  set I := lowerBoundInstance k m δ
  rw [I.cost_eq_sum (lowerBoundGreedy k m hm)]
  -- Group requests by batch `b : Fin m`.
  have hfib :
      ∑ r : Fin (batchOffset k m m), dist (I.serverLoc (lowerBoundGreedy k m hm r)) (I.reqLoc r) =
        ∑ b : Fin m, ∑ r ∈ Finset.univ.filter (fun r ↦ batchOf k m r = b),
          dist (I.serverLoc (lowerBoundGreedy k m hm r)) (I.reqLoc r) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfib]
  have hbatch_cost : ∀ b : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r ↦ batchOf k m r = b),
        dist (I.serverLoc (lowerBoundGreedy k m hm r)) (I.reqLoc r) =
      (k : ℝ) ^ (m - 1 - b.1) * (2 : ℝ) ^ b.1 + if b.1 + 1 = m then δ else 0 := by
    intro b
    by_cases hlt : b.1 + 1 < m
    · have hterm : ∀ r ∈ Finset.univ.filter (fun r ↦ batchOf k m r = b),
          dist (I.serverLoc (lowerBoundGreedy k m hm r)) (I.reqLoc r) = (2 : ℝ) ^ b.1 := by
        intro r hr
        have hb : batchOf k m r = b := (Finset.mem_filter.mp hr).2
        simp only [I, lowerBoundGreedy, hb, hlt, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte,
          Real.dist_eq]
        have hpow : (2 : ℝ) ^ (b.1 + 1) - 1 - ((2 : ℝ) ^ b.1 - 1) = (2 : ℝ) ^ b.1 := by
          rw [pow_succ']
          ring
        rw [hpow, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) b.1)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_batch_eq, nsmul_eq_mul]
      have hne : b.1 + 1 ≠ m := ne_of_lt hlt
      simp [hne]
    · have hbe : b.1 + 1 = m := by
        have := b.2
        omega
      have hterm : ∀ r ∈ Finset.univ.filter (fun r ↦ batchOf k m r = b),
          dist (I.serverLoc (lowerBoundGreedy k m hm r)) (I.reqLoc r) = (2 : ℝ) ^ b.1 + δ := by
        intro r hr
        have hb : batchOf k m r = b := (Finset.mem_filter.mp hr).2
        simp only [I, lowerBoundGreedy, hb, hlt, ↓reduceDIte, ↓reduceIte, Real.dist_eq]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b.1 := pow_pos (by norm_num) b.1
        have hneg : -1 - δ - ((2 : ℝ) ^ b.1 - 1) = -((2 : ℝ) ^ b.1 + δ) := by ring
        rw [hneg, abs_neg, abs_of_pos (by linarith)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_batch_eq, nsmul_eq_mul]
      have hsub : m - 1 - b.1 = 0 := by omega
      simp [hsub, hbe]
  simp_rw [hbatch_cost]
  rw [Finset.sum_add_distrib]
  -- Evaluate the `δ` indicator sum (nonzero only at `b = m - 1`).
  have hδ_sum : ∑ b : Fin m, (if b.1 + 1 = m then δ else 0) = δ := by
    let blast : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single blast]
    · have h1 : blast.1 + 1 = m := by
        dsimp only [blast]
        omega
      simp [h1]
    · intro b _ hne
      have h1 : b.1 + 1 ≠ m := by
        intro h
        exact hne (Fin.ext (by dsimp only [blast]; omega))
      simp [h1]
    · intro hnot
      exact absurd (Finset.mem_univ blast) hnot
  rw [hδ_sum, add_comm]
  congr 1
  -- Evaluate the geometric sum `∑ b : Fin m, k^{m - 1 - b} * 2^b`.
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact ne_of_gt this
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by omega)
    linarith
  have hq_ne : (2 / (k : ℝ)) ≠ 1 := by
    intro h
    have : (2 : ℝ) = (k : ℝ) := by
      have := (div_eq_one_iff_eq hk_ne).mp h
      exact this
    have : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by omega)
    linarith
  have hfactor : ∀ b : Fin m,
      (k : ℝ) ^ (m - 1 - b.1) * (2 : ℝ) ^ b.1 = (k : ℝ) ^ (m - 1) * (2 / (k : ℝ)) ^ b.1 := by
    intro b
    have hle : b.1 ≤ m - 1 := by
      have := b.2
      omega
    rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero b.1 hk_ne)]
    calc
      (k : ℝ) ^ (m - 1 - b.1) * (2 : ℝ) ^ b.1 * (k : ℝ) ^ b.1
          = (k : ℝ) ^ (m - 1 - b.1) * (k : ℝ) ^ b.1 * (2 : ℝ) ^ b.1 := by ring
      _ = (k : ℝ) ^ (m - 1 - b.1 + b.1) * (2 : ℝ) ^ b.1 := by rw [← pow_add]
      _ = (k : ℝ) ^ (m - 1) * (2 : ℝ) ^ b.1 := by rw [Nat.sub_add_cancel hle]
  simp_rw [hfactor]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ (2 / (k : ℝ)) ^ i) m,
    geom_sum_eq hq_ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have h1mq_ne : 1 - 2 / (k : ℝ) ≠ 0 := by
    intro h
    exact hq_ne (by linarith)
  have hident : 1 / (1 - 2 / (k : ℝ)) = 1 + 2 / ((k : ℝ) - 2) := by
    field_simp
    ring
  calc
    (k : ℝ) ^ (m - 1) * ((1 - (2 / (k : ℝ)) ^ m) / (1 - 2 / (k : ℝ)))
        = (k : ℝ) ^ (m - 1) * (1 / (1 - 2 / (k : ℝ))) * (1 - (2 / (k : ℝ)) ^ m) := by ring
    _ = (k : ℝ) ^ (m - 1) * (1 + 2 / ((k : ℝ) - 2)) * (1 - (2 / (k : ℝ)) ^ m) := by rw [hident]

/-- Theorem 2.8 (`thm:kweak_lowerbound`): for every `k ≥ 3` and every `ε > 0`, there exists a
feasible real-line instance `I` with positive server capacities and a greedy assignment such that
**every** `k`-augmented greedy assignment `σ` on `I` satisfies
`GREEDY_k(I) > (1 + 2 / (k - 2) - ε) * OPT(I)`. -/
theorem greedy_competitive_lower_bound {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : TransportationInstance ℝ,
      I.IsFeasible ∧
      (∀ j, 0 < I.serverCap j) ∧
      (∃ σ, I.IsGreedyAssignment k σ) ∧
      ∀ σ, I.IsGreedyAssignment k σ →
        (1 + 2 / ((k : ℝ) - 2) - ε) * I.optCost < I.cost σ := by
  have hk_gt : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  let R : ℝ := 1 + 2 / ((k : ℝ) - 2)
  have hR_pos : 0 < R := by
    dsimp only [R]
    positivity
  let δ : ℝ := ε / (3 * R)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hq_nonneg : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
  have hq_lt : (2 / (k : ℝ)) < 1 := (div_lt_one hk_pos).mpr hk_gt
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < 2 * R)) hq_lt
  let m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right m₀ 2
  have hm0 : m₀ ≤ m := le_max_left m₀ 2
  have hpow_lt : (2 / (k : ℝ)) ^ m < ε / (2 * R) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hq_nonneg hq_lt.le hm0) hm₀
  have hRpow : R * (2 / (k : ℝ)) ^ m < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hpow_lt hR_pos
    have h2 : R * (ε / (2 * R)) = ε / 2 := by
      field_simp
    linarith
  have hRδ : R * δ = ε / 3 := by
    dsimp only [δ]
    field_simp
  have hratio : (R - ε) * (1 + δ) < R * (1 - (2 / (k : ℝ)) ^ m) := by
    have hεδ : 0 < ε * δ := mul_pos hε hδ_pos
    nlinarith
  refine ⟨lowerBoundInstance k m δ, lowerBoundInstance_isFeasible k m δ,
    lowerBoundInstance_cap_pos (by omega) δ,
    ⟨lowerBoundGreedy k m hm2, lowerBoundGreedy_isGreedy (by omega) hm2 hδ_pos⟩,
    fun σ hσ ↦ ?_⟩
  have hσ_eq : σ = lowerBoundGreedy k m hm2 :=
    eq_lowerBoundGreedy_of_isGreedy (by omega) hm2 hδ_pos hσ
  rw [hσ_eq, lowerBoundGreedy_cost hk hm2 hδ_pos,
    lowerBoundInstance_optCost (by omega) hδ_pos.le]
  have hkm_pos : (0 : ℝ) < (k : ℝ) ^ (m - 1) := pow_pos hk_pos (m - 1)
  have hmul :
      (R - ε) * ((k : ℝ) ^ (m - 1) * (1 + δ)) <
        (k : ℝ) ^ (m - 1) * R * (1 - (2 / (k : ℝ)) ^ m) := by
    have h1 := mul_lt_mul_of_pos_left hratio hkm_pos
    linarith
  dsimp only [R] at hmul
  linarith

end LowerBoundConstruction

/-! ### Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain non-vacuity witness on `ℝ` (`k = 3`, `m = 2` server sites with
capacities `3` and `1`, `4` requests) demonstrating that `greedy_competitive_ratio` and its
hypotheses are jointly inhabited with strictly positive optimal and greedy costs. -/
theorem nonvacuity_upper_bound :
    ∃ (I : TransportationInstance ℝ) (σ : Fin I.numRequests → Fin I.numServers),
      I.numServers = 2 ∧
      I.numRequests = 4 ∧
      (∀ j, 0 < I.serverCap j) ∧
      I.IsFeasible ∧
      I.IsGreedyAssignment 3 σ ∧
      0 < I.optCost ∧
      0 < I.cost σ ∧
      I.cost σ ≤ (1 + 2 / ((3 : ℝ) - 2)) * I.optCost := by
  let I := lowerBoundInstance 3 2 1
  let σ := lowerBoundGreedy 3 2 le_rfl
  have hfeas : I.IsFeasible := lowerBoundInstance_isFeasible 3 2 1
  have hgr : I.IsGreedyAssignment 3 σ := lowerBoundGreedy_isGreedy (by omega) le_rfl one_pos
  have hopt : I.optCost = (3 : ℝ) ^ (2 - 1) * (1 + 1) :=
    lowerBoundInstance_optCost (by omega) zero_le_one
  have hcost :
      I.cost σ =
        1 + (3 : ℝ) ^ (2 - 1) * (1 + 2 / ((3 : ℝ) - 2)) * (1 - (2 / (3 : ℝ)) ^ 2) :=
    lowerBoundGreedy_cost le_rfl le_rfl one_pos
  have hnum : I.numRequests = 4 := by
    change batchOffset 3 2 2 = 4
    decide
  refine ⟨I, σ, rfl, hnum, lowerBoundInstance_cap_pos (by omega) 1, hfeas, hgr, ?_, ?_,
    greedy_competitive_ratio le_rfl I hfeas hgr⟩
  · rw [hopt]
    norm_num
  · rw [hcost]
    norm_num

/-- Concrete unit-capacity non-vacuity witness (`k = 3`, `4` servers, `4` requests on `ℝ`)
simultaneously witnessing a height-2 branching valid `ResponseTree`, a `TreeDecomposition`,
and a nontrivial cycle in the response graph satisfying Lemma 2.2 (`lemma:2.4`). -/
theorem nonvacuity_branching_responseTree_and_cycle :
    ∃ (I : TransportationInstance ℝ)
      (τ σ : Fin I.numRequests → Fin I.numServers)
      (T : ResponseTree 3 I.numRequests),
      I.numServers = 4 ∧
      I.numRequests = 4 ∧
      (∀ j, I.serverCap j = 1) ∧
      I.IsValidAssignment 1 τ ∧
      I.IsGreedyAssignment 3 σ ∧
      T.IsValid τ σ ∧
      T.height = 2 ∧
      InCycle τ σ Set.univ (Sum.inr T.root) ∧
      ComponentIsTree τ σ (Set.univ \ {RespEdge.on T.root}) (Sum.inr T.root) := by
  let I : TransportationInstance ℝ :=
    { numServers := 4
      numRequests := 4
      serverLoc := fun j ↦ if j.1 = 0 then 0 else 10
      serverCap := fun _ ↦ 1
      reqLoc := fun i ↦ if i.1 < 3 then 0 else 10 }
  let τ : Fin 4 → Fin 4 := fun i ↦ ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
  let σ : Fin 4 → Fin 4 := fun i ↦ if i.1 < 3 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hτ_inj : Function.Injective τ := by
    intro a b h
    have hval := congrArg Fin.val h
    dsimp only [τ] at hval
    fin_cases a <;> fin_cases b <;> simp at hval ⊢
  have hτ_val : I.IsValidAssignment 1 τ :=
    (I.isValidAssignment_unitCap_iff_injective (fun _ ↦ rfl) τ).mpr hτ_inj
  have hσ_val : I.IsValidAssignment 3 σ := by
    rw [I.isValidAssignment_iff]
    intro j
    rw [totalLoad_eq_card]
    fin_cases j <;> decide
  have hσ_gr : I.IsGreedyAssignment 3 σ := by
    rw [I.isGreedyAssignment_iff]
    refine ⟨hσ_val, fun i j _ ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [I, σ]
  let T : ResponseTree 3 4 :=
    .branch ⟨3, by omega⟩ (fun p : Fin 3 ↦ .leaf ⟨p.1, by omega⟩)
  have hT_nd : T.requestList.Nodup := by
    rw [ResponseTree.requestList_branch]
    simp only [ResponseTree.requestList_leaf]
    decide
  have hT_par : T.HasValidParentEdges τ σ := by
    rw [ResponseTree.hasValidParentEdges_branch]
    intro p
    fin_cases p <;> exact ⟨by simp [τ, σ], ResponseTree.hasValidParentEdges_leaf _⟩
  have hT_leaf : ∀ j ∈ T.requests, ∀ q ∈ T.leafRequests, loadBefore σ (τ q) j < 3 := by
    intro j _ q hq
    have hq_lt : q.1 < 3 := by
      rw [ResponseTree.leafRequests_branch] at hq
      rcases Finset.mem_biUnion.mp hq with ⟨p, _, hp⟩
      simp only [ResponseTree.leafRequests_leaf, Finset.mem_singleton] at hp
      subst hp
      exact p.2
    have hle : loadBefore σ (τ q) j ≤ totalLoad σ (τ q) := loadBefore_le_totalLoad σ (τ q) j
    have htot : totalLoad σ (τ q) ≤ 1 := by
      rw [totalLoad_eq_card]
      fin_cases q
      · decide
      · decide
      · decide
      · exfalso
        exact absurd hq_lt (by decide)
    omega
  have hT_valid : T.IsValid τ σ := (T.isValid_iff).mpr ⟨hT_nd, hT_par, hT_leaf⟩
  have hT_height : T.height = 2 := by
    rw [ResponseTree.height_branch]
    simp only [ResponseTree.height_leaf]
    decide
  -- Explicit 4-edge cycle `r_3 --opt 3--> s_0 --on 0--> r_0 --opt 0--> s_1 --on 3--> r_3`.
  have hcyc : InCycle τ σ Set.univ (Sum.inr ⟨3, by omega⟩) := by
    refine inCycle_of_walk
      (RespWalk.cons (v := Sum.inl ⟨0, by omega⟩) (RespEdge.opt ⟨3, by omega⟩) trivial
        (Or.inl ⟨by simp, by simp [τ]⟩)
        (RespWalk.cons (v := Sum.inr ⟨0, by omega⟩) (RespEdge.on ⟨0, by omega⟩) trivial
          (Or.inl ⟨by simp [σ], by simp⟩)
          (RespWalk.cons (v := Sum.inl ⟨1, by omega⟩) (RespEdge.opt ⟨0, by omega⟩) trivial
            (Or.inl ⟨by simp, by simp [τ]⟩)
            (RespWalk.cons (v := Sum.inr ⟨3, by omega⟩) (RespEdge.on ⟨3, by omega⟩) trivial
              (Or.inl ⟨by simp [σ], by simp⟩)
              (RespWalk.nil _))))) ?_ ?_
    · simp
    · simp
  have hroot : T.root = ⟨3, by omega⟩ := ResponseTree.root_branch _ _
  refine ⟨I, τ, σ, T, rfl, rfl, fun _ ↦ rfl, hτ_val, hσ_gr, hT_valid, hT_height, ?_, ?_⟩
  · rwa [hroot]
  · rw [hroot]
    exact (component_eq_and_isTree_of_inCycle hτ_inj ⟨3, by omega⟩ hcyc).2

end NonVacuityWitnesses

end Papers.arxiv_2307_08832
