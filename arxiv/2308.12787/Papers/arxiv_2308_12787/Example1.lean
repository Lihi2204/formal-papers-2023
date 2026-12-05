/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marine Cases-Thomas, "On a question of Matt Baker regarding the dollar game", arXiv:2308.12787
(staged source 2023-08-24), https://arxiv.org/abs/2308.12787. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2308_12787.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example 1: Tightness of the $M_0 / (n - 1)$ Bound on the Star Graph

This module formalizes Example 1 of Marine Cases-Thomas, *On a question of Matt Baker regarding
the dollar game* (`arXiv:2308.12787`, `Main.tex` lines 343--411):

On the star graph $K_{1, n-1}$ (`SimpleGraph.starGraph r` on a vertex type `V` of cardinality
$n \ge 2$ centered at `r : V`), consider the initial divisor
`C(r) = -n k`, `C(i) = k` for `i ≠ r` (`k : ℕ`).

* The greedy chip-firing algorithm fires every leaf `i ≠ r` exactly `k` times (`M₀ = (n - 1) * k`),
  reaching the stable divisor `X₀` (`X₀(r) = -k`, `X₀(i) = 0` for `i ≠ r`).
* Borrowing `k` times at the center `r` (`v_min = -k • Pi.single r 1`) reaches the exact same
  stable divisor `X₀` in `k` moves, which matches the lower bound of Theorem 1:
  `M_min = k = M₀ / (n - 1)`.
* Via $C \mapsto K_G - C$, the dual dollar game also attains exact equality
  `M_min = k = M₀ / (n - 1)`.

## Main declarations

* `Papers.arxiv_2308_12787.example1Divisor`, `Papers.arxiv_2308_12787.example1Target`,
  `Papers.arxiv_2308_12787.example1GreedySeq`, `Papers.arxiv_2308_12787.example1OptVec`.
* `Papers.arxiv_2308_12787.example1GreedySeq_isGreedy`,
  `Papers.arxiv_2308_12787.example1GreedySeq_length`,
  `Papers.arxiv_2308_12787.example1GreedySeq_target`,
  `Papers.arxiv_2308_12787.example1OptVec_target`,
  `Papers.arxiv_2308_12787.example1_isClosestStableDivisor`,
  `Papers.arxiv_2308_12787.example1_minStableDist`,
  `Papers.arxiv_2308_12787.example1_tight_rat`,
  `Papers.arxiv_2308_12787.example1_tight_real`.
* `Papers.arxiv_2308_12787.example1DollarDivisor`,
  `Papers.arxiv_2308_12787.example1Dollar_isBorrowingBinge`,
  `Papers.arxiv_2308_12787.example1Dollar_minEffectiveDist`,
  `Papers.arxiv_2308_12787.example1Dollar_tight_real`.

## Source correspondence

Corresponds to `Main.tex`, Example 1 (lines 343--411).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_12787

open Finset SimpleGraph

section Example1NoFintype

variable {V : Type*} [DecidableEq V]

/-- Target stable divisor `X₀` on a star graph: `-k` at `r` and `0` at every leaf `i ≠ r`. -/
def example1Target (r : V) (k : ℕ) (i : V) : ℤ :=
  if i = r then -(k : ℤ) else 0

/-- Definitional equation for `Papers.arxiv_2308_12787.example1Target`. -/
theorem example1Target_def (r : V) (k : ℕ) :
    example1Target r k = fun i ↦ if i = r then -(k : ℤ) else 0 := rfl

/-- Optimal firing vector `v_min = -k • e_r` (borrowing `k` times at the center `r`). -/
def example1OptVec (r : V) (k : ℕ) : V → ℤ :=
  -(k : ℤ) • Pi.single r 1

/-- Definitional equation for `Papers.arxiv_2308_12787.example1OptVec`. -/
theorem example1OptVec_def (r : V) (k : ℕ) :
    example1OptVec r k = -(k : ℤ) • Pi.single r 1 := rfl

end Example1NoFintype

section Example1Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initial divisor on a star graph centered at `r`: `-n * k` at `r` and `k` at every leaf
`i ≠ r`, where `n = Fintype.card V`. -/
def example1Divisor (r : V) (k : ℕ) (i : V) : ℤ :=
  if i = r then -((Fintype.card V : ℤ) * (k : ℤ)) else (k : ℤ)

/-- Definitional equation for `Papers.arxiv_2308_12787.example1Divisor`. -/
theorem example1Divisor_def (r : V) (k : ℕ) :
    example1Divisor r k = fun i ↦ if i = r then -((Fintype.card V : ℤ) * (k : ℤ)) else (k : ℤ) :=
  rfl

/-- Explicit greedy lending sequence on a star graph, firing each leaf `i ≠ r` exactly `k`
times. -/
noncomputable def example1GreedySeq (r : V) (k : ℕ) : List V :=
  (List.replicate k (Finset.univ.erase r).toList).flatten

/-- Definitional equation for `Papers.arxiv_2308_12787.example1GreedySeq`. -/
theorem example1GreedySeq_def (r : V) (k : ℕ) :
    example1GreedySeq r k = (List.replicate k (Finset.univ.erase r).toList).flatten := rfl

end Example1Defs

section Example1Proofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private def starStepDivisor (r : V) (c : ℤ) (s : Finset V) (k : ℕ) (i : V) : ℤ :=
  if i = r then c else if i ∈ s then (k : ℤ) + 1 else (k : ℤ)

private lemma chipFire_starStepDivisor_single {r u : V} (hur : u ≠ r) (c : ℤ) (s : Finset V)
    (hus : u ∈ s) (k : ℕ) :
    (starGraph r).chipFire (starStepDivisor r c s k) (Pi.single u 1) =
      starStepDivisor r (c + 1) (s.erase u) k := by
  ext j
  rw [(starGraph r).chipFire_single_apply, degree_starGraph_of_ne_center hur]
  by_cases hju : j = u
  · rw [hju]
    simp [starStepDivisor, hur, hus]
  · by_cases hjr : j = r
    · rw [hjr]
      simp [starStepDivisor, hur, hur.symm]
    · simp [starStepDivisor, hju, hjr, hur]

private lemma isLegalLendingSeq_starStep_list (r : V) (c : ℤ) (k : ℕ) :
    ∀ (l : List V), l.Nodup → (∀ u ∈ l, u ≠ r) →
      (starGraph r).IsLegalLendingSeq (starStepDivisor r c l.toFinset k) l ∧
        (starGraph r).chipFire (starStepDivisor r c l.toFinset k) (firingVector l) =
          fun i ↦ if i = r then c + (l.length : ℤ) else (k : ℤ)
  | [], _, _ => by
    refine ⟨(starGraph r).isLegalLendingSeq_nil _, ?_⟩
    ext i
    simp [starStepDivisor]
  | u :: l, hnd, hne => by
    have hnodup_tail : l.Nodup := (List.nodup_cons.mp hnd).2
    have hu_not_mem : u ∉ l := (List.nodup_cons.mp hnd).1
    have hur : u ≠ r := hne u List.mem_cons_self
    have hne_tail : ∀ v ∈ l, v ≠ r := fun v hv ↦ hne v (List.mem_cons_of_mem u hv)
    have ih := isLegalLendingSeq_starStep_list r (c + 1) k l hnodup_tail hne_tail
    have hfin : (u :: l).toFinset.erase u = l.toFinset := by
      ext x
      simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1,
        fun hx ↦ ⟨fun heq ↦ hu_not_mem (heq ▸ hx), Or.inr hx⟩⟩
    have hstep : (starGraph r).chipFire (starStepDivisor r c (u :: l).toFinset k) (Pi.single u 1) =
        starStepDivisor r (c + 1) l.toFinset k := by
      rw [chipFire_starStepDivisor_single hur c (u :: l).toFinset
        (List.mem_toFinset.mpr List.mem_cons_self) k, hfin]
    have hdeg : ((starGraph r).degree u : ℤ) ≤ starStepDivisor r c (u :: l).toFinset k u := by
      rw [degree_starGraph_of_ne_center hur]
      simp [starStepDivisor, hur]
    refine ⟨?_, ?_⟩
    · rw [(starGraph r).isLegalLendingSeq_cons, hstep]
      exact ⟨hdeg, ih.1⟩
    · rw [firingVector_cons, ← (starGraph r).chipFire_chipFire, hstep, ih.2]
      ext i
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      split_ifs <;> ring

private lemma isLegalLendingSeq_star_rounds (r : V) (k : ℕ) :
    ∀ c : ℤ,
      (starGraph r).IsLegalLendingSeq (fun i ↦ if i = r then c else (k : ℤ))
          (example1GreedySeq r k) ∧
        (starGraph r).chipFire (fun i ↦ if i = r then c else (k : ℤ))
            (firingVector (example1GreedySeq r k)) =
          fun i ↦ if i = r then c + (k : ℤ) * ((Fintype.card V : ℤ) - 1) else 0 := by
  induction k with
  | zero =>
    intro c
    refine ⟨by simp [example1GreedySeq_def], ?_⟩
    ext i
    simp [example1GreedySeq_def]
  | succ k ih =>
    intro c
    let leaves := (Finset.univ.erase r).toList
    have hnd : leaves.Nodup := Finset.nodup_toList _
    have hne : ∀ u ∈ leaves, u ≠ r := fun u hu ↦ by
      rw [Finset.mem_toList, Finset.mem_erase] at hu
      exact hu.1
    have hround := isLegalLendingSeq_starStep_list r c k leaves hnd hne
    have hstart : starStepDivisor r c leaves.toFinset k =
        fun i ↦ if i = r then c else ((k + 1 : ℕ) : ℤ) := by
      ext i
      by_cases hir : i = r
      · rw [hir]; simp [starStepDivisor]
      · have him : i ∈ leaves.toFinset := by
          rw [List.mem_toFinset, Finset.mem_toList, Finset.mem_erase]
          exact ⟨hir, Finset.mem_univ i⟩
        simp [starStepDivisor, hir, him]
    have hlen : leaves.length = Fintype.card V - 1 := by
      rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    have hlen_cast : (leaves.length : ℤ) = (Fintype.card V : ℤ) - 1 := by
      rw [hlen, Nat.cast_sub hcard_pos, Nat.cast_one]
    have hround_cf :
        (starGraph r).chipFire (fun i ↦ if i = r then c else ((k + 1 : ℕ) : ℤ))
            (firingVector leaves) =
          fun i ↦ if i = r then c + ((Fintype.card V : ℤ) - 1) else (k : ℤ) := by
      rw [← hstart, hround.2, hlen_cast]
    have hseq : example1GreedySeq r (k + 1) = leaves ++ example1GreedySeq r k := by
      rw [example1GreedySeq_def, List.replicate_succ, List.flatten_cons, example1GreedySeq_def]
    have hih := ih (c + ((Fintype.card V : ℤ) - 1))
    rw [hseq, (starGraph r).isLegalLendingSeq_append, firingVector_append,
      ← (starGraph r).chipFire_chipFire, hround_cf]
    refine ⟨⟨?_, hih.1⟩, ?_⟩
    · rw [← hstart]
      exact hround.1
    · rw [hih.2]
      ext i
      split_ifs
      · push_cast; ring
      · rfl

/-- Length of `example1GreedySeq r k` equals `M₀ = (n - 1) * k`. -/
theorem example1GreedySeq_length (r : V) (k : ℕ) :
    (example1GreedySeq r k).length = (Fintype.card V - 1) * k := by
  rw [example1GreedySeq_def, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, mul_comm]

/-- Executing `example1GreedySeq r k` on `example1Divisor r k` yields `example1Target r k`. -/
theorem example1GreedySeq_target (r : V) (k : ℕ) :
    (starGraph r).chipFire (example1Divisor r k) (firingVector (example1GreedySeq r k)) =
      example1Target r k := by
  have h := (isLegalLendingSeq_star_rounds r k (-((Fintype.card V : ℤ) * (k : ℤ)))).2
  rw [show (fun i ↦ if i = r then -((Fintype.card V : ℤ) * (k : ℤ)) else (k : ℤ)) =
      example1Divisor r k from rfl] at h
  rw [h]
  ext i
  simp only [example1Target_def]
  split_ifs <;> ring

/-- `example1Target r k` is stable on `starGraph r` whenever `2 ≤ Fintype.card V`. -/
theorem example1Target_isStable (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    (starGraph r).IsStableDivisor (example1Target r k) := by
  rw [(starGraph r).isStableDivisor_iff]
  intro i
  rw [example1Target_def]
  dsimp only
  by_cases hir : i = r
  · rw [hir]
    simp only [↓reduceIte, degree_starGraph_center]
    omega
  · simp only [hir, ↓reduceIte, degree_starGraph_of_ne_center hir]
    omega

/-- Whenever `2 ≤ Fintype.card V`, `example1GreedySeq r k` is a greedy lending sequence from
`example1Divisor r k` on `starGraph r`. -/
theorem example1GreedySeq_isGreedy (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    (starGraph r).IsGreedyLendingSeq (example1Divisor r k) (example1GreedySeq r k) := by
  rw [(starGraph r).isGreedyLendingSeq_iff, example1GreedySeq_target]
  exact ⟨(isLegalLendingSeq_star_rounds r k (-((Fintype.card V : ℤ) * (k : ℤ)))).1,
    example1Target_isStable hn r k⟩

/-- Explicit firing vector `firingVector (example1GreedySeq r k)` equals `k` on leaves and `0` at
the center `r`. -/
theorem example1GreedySeq_firingVector (r : V) (k : ℕ) (i : V) :
    firingVector (example1GreedySeq r k) i = if i = r then 0 else (k : ℤ) := by
  rw [firingVector_apply, example1GreedySeq_def]
  have hmem : ∀ u : V, (Finset.univ.erase r).toList.count u = if u = r then 0 else 1 := by
    intro u
    by_cases hur : u = r
    · simp only [hur, ↓reduceIte]
      exact List.count_eq_zero.mpr (by simp)
    · simp only [hur, ↓reduceIte]
      rw [(Finset.nodup_toList _).count]
      simp [hur]
  have hflat : ∀ (m : ℕ) (l : List V),
      (List.replicate m l).flatten.count i = m * l.count i := by
    intro m l
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, List.count_append, ih]; ring
  rw [hflat, hmem i]
  split_ifs <;> simp

/-- `example1OptVec r k` has norm `k`. -/
@[simp]
theorem firingNorm_example1OptVec (r : V) (k : ℕ) :
    firingNorm (example1OptVec r k) = k := by
  rw [example1OptVec_def]
  zify
  rw [firingNorm_coe_int]
  have hsum : ∑ i : V, |(-(k : ℤ) • Pi.single r (1 : ℤ) : V → ℤ) i| =
      |-(k : ℤ)| := by
    rw [Finset.sum_eq_single r (fun j _ hjr ↦ by simp [Pi.single_eq_of_ne hjr])
      (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
    simp
  rw [hsum, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

/-- Firing `example1OptVec r k` (`-k • e_r`) transforms `example1Divisor r k` into the exact same
stable divisor `example1Target r k`. -/
theorem example1OptVec_target (r : V) (k : ℕ) :
    (starGraph r).chipFire (example1Divisor r k) (example1OptVec r k) = example1Target r k := by
  have heq : example1OptVec r k + (fun _ ↦ (k : ℤ)) = firingVector (example1GreedySeq r k) := by
    ext i
    rw [Pi.add_apply, example1OptVec_def, example1GreedySeq_firingVector]
    by_cases hir : i = r
    · rw [hir]; simp
    · simp [hir]
  rw [← (starGraph r).chipFire_add_const (example1Divisor r k) (example1OptVec r k) k, heq,
    example1GreedySeq_target]

/-- Whenever `2 ≤ Fintype.card V`, `example1Target r k` is a closest stable divisor to
`example1Divisor r k` on `starGraph r`. -/
theorem example1_isClosestStableDivisor (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    (starGraph r).IsClosestStableDivisor (example1Divisor r k) (example1Target r k) := by
  refine ⟨⟨example1OptVec r k, example1OptVec_target r k⟩, example1Target_isStable hn r k,
    fun X hCX hX ↦ ?_⟩
  have hbd := card_sub_one_mul_divisorDist_ge_of_isGreedy_of_isStable (connected_starGraph r)
    (example1GreedySeq_isGreedy hn r k) hCX hX
  rw [firingNorm_firingVector, example1GreedySeq_length] at hbd
  have hle : k ≤ (starGraph r).divisorDist (example1Divisor r k) X :=
    Nat.le_of_mul_le_mul_left hbd (by omega)
  exact ((starGraph r).divisorDist_le_firingNorm (example1OptVec_target r k)).trans
    ((firingNorm_example1OptVec r k).symm ▸ hle)

/-- On `starGraph r` with `2 ≤ Fintype.card V`, the minimum stable distance from
`example1Divisor r k` is `k`. -/
theorem example1_minStableDist (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    (starGraph r).minStableDist (example1Divisor r k) = k := by
  rw [← (example1_isClosestStableDivisor hn r k).divisorDist_eq_minStableDist]
  apply le_antisymm
  · exact ((starGraph r).divisorDist_le_firingNorm (example1OptVec_target r k)).trans
      (by simp)
  · have hbd := card_sub_one_mul_divisorDist_ge_of_isGreedy (connected_starGraph r)
      (example1GreedySeq_isGreedy hn r k) (example1_isClosestStableDivisor hn r k)
    rw [firingNorm_firingVector, example1GreedySeq_length] at hbd
    exact Nat.le_of_mul_le_mul_left hbd (by omega)

/-- Exact tightness equality in `ℚ` on `starGraph r` with `2 ≤ Fintype.card V`:
`minStableDist` equals `firingNorm (firingVector (example1GreedySeq r k)) / (n - 1)`. -/
theorem example1_tight_rat (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    ((starGraph r).minStableDist (example1Divisor r k) : ℚ) =
      (firingNorm (firingVector (example1GreedySeq r k)) : ℚ) /
        ((Fintype.card V : ℚ) - 1) := by
  rw [example1_minStableDist hn r k, firingNorm_firingVector, example1GreedySeq_length]
  have hpos : ((Fintype.card V : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  have hcard : ((Fintype.card V - 1 : ℕ) : ℚ) = (Fintype.card V : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Nat.cast_mul, hcard, mul_div_cancel_left₀ _ hpos]

/-- Exact tightness equality in `ℝ` on `starGraph r` with `2 ≤ Fintype.card V`:
`minStableDist` equals `firingNorm (firingVector (example1GreedySeq r k)) / (n - 1)`. -/
theorem example1_tight_real (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    ((starGraph r).minStableDist (example1Divisor r k) : ℝ) =
      (firingNorm (firingVector (example1GreedySeq r k)) : ℝ) /
        ((Fintype.card V : ℝ) - 1) := by
  have hr := congrArg (Rat.cast (K := ℝ)) (example1_tight_rat hn r k)
  simpa using hr

/-- Dollar-game dual divisor `K_G - C` for `example1Divisor r k` on `starGraph r`. -/
def example1DollarDivisor (r : V) (k : ℕ) : V → ℤ :=
  (starGraph r).canonicalStableDivisor - example1Divisor r k

/-- Definitional equation for `Papers.arxiv_2308_12787.example1DollarDivisor`. -/
theorem example1DollarDivisor_def (r : V) (k : ℕ) :
    example1DollarDivisor r k = (starGraph r).canonicalStableDivisor - example1Divisor r k := rfl

/-- Whenever `2 ≤ Fintype.card V`, `example1GreedySeq r k` is a borrowing binge sequence of
length `(Fintype.card V - 1) * k` for `example1DollarDivisor r k` on `starGraph r`. -/
theorem example1Dollar_isBorrowingBinge (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    (starGraph r).IsBorrowingBingeSeq (example1DollarDivisor r k) (example1GreedySeq r k) := by
  rw [(starGraph r).isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub,
    example1DollarDivisor_def, sub_sub_cancel]
  exact example1GreedySeq_isGreedy hn r k

/-- On `starGraph r` with `2 ≤ Fintype.card V`, the minimum effective distance from
`example1DollarDivisor r k` is `k`. -/
theorem example1Dollar_minEffectiveDist (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    (starGraph r).minEffectiveDist (example1DollarDivisor r k) = k := by
  rw [← (starGraph r).minStableDist_canonicalStableDivisor_sub, example1DollarDivisor_def,
    sub_sub_cancel]
  exact example1_minStableDist hn r k

/-- Dollar-game tightness equality in `ℝ` on `starGraph r` with `2 ≤ Fintype.card V`. -/
theorem example1Dollar_tight_real (hn : 2 ≤ Fintype.card V) (r : V) (k : ℕ) :
    ((starGraph r).minEffectiveDist (example1DollarDivisor r k) : ℝ) =
      (firingNorm (firingVector (example1GreedySeq r k)) : ℝ) /
        ((Fintype.card V : ℝ) - 1) := by
  rw [example1Dollar_minEffectiveDist hn r k]
  have h := example1_tight_real hn r k
  rwa [example1_minStableDist hn r k] at h

end Example1Proofs

end Papers.arxiv_2308_12787
