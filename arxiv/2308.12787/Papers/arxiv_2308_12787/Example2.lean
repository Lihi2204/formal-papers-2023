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

public import Papers.arxiv_2308_12787.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example 2: Linear Improvement via a Different Stable Divisor

This module formalizes Example 2 of Marine Cases-Thomas, *On a question of Matt Baker regarding
the dollar game* (`arXiv:2308.12787`, `Main.tex` lines 413--641):

For an even integer $n = 2m \ge 2$ (`1 ≤ m`), consider the connected graph `cliqueStarGraph m` on
`Option (Fin m ⊕ Fin m)` ($2m + 1 = n + 1$ vertices) consisting of:
* a central vertex `none` joined to every other vertex (degree `2m = n`),
* $m = n / 2$ blue leaves `some (Sum.inl i)` joined only to `none` (degree `1`), and
* a clique $K_m$ of $m = n / 2$ vertices `some (Sum.inr j)` (each joined to `none` and to the
  other clique vertices, degree `m`).

With initial divisor `C(none) = -2m k`, `C(some (Sum.inl i)) = k`, `C(some (Sum.inr j)) = 0`
(`k : ℕ`):
* The greedy algorithm fires each blue vertex `k` times (`M₀ = m k = (n / 2) k`), reaching
  `X₀` (`X₀(none) = -m k`, `0` elsewhere).
* `v₀` is already optimal among all vectors in `v₀ + ker Δ`: `IsShortestPath ... X₀ v₀` (so
  renormalizing within `ker Δ` achieves zero reduction!).
* Borrowing `k` times at the center (`v_min = -k • e_none`) reaches a different stable divisor
  `X₁` (`X₁(none) = 0`, `X₁(inl i) = 0`, `X₁(inr j) = -k`) in `k` moves, giving
  `M_min = k = M₀ / (n / 2)`.

## Main declarations

* `Papers.arxiv_2308_12787.cliqueStarGraph`,
  `Papers.arxiv_2308_12787.cliqueStarGraph_connected`,
  `Papers.arxiv_2308_12787.cliqueStarGraph_degree_none`,
  `Papers.arxiv_2308_12787.cliqueStarGraph_degree_inl`,
  `Papers.arxiv_2308_12787.cliqueStarGraph_degree_inr`.
* `Papers.arxiv_2308_12787.example2Divisor`, `Papers.arxiv_2308_12787.example2Target₀`,
  `Papers.arxiv_2308_12787.example2Target₀_def`, `Papers.arxiv_2308_12787.example2Target₁`,
  `Papers.arxiv_2308_12787.example2Target₁_def`, `Papers.arxiv_2308_12787.example2GreedySeq`,
  `Papers.arxiv_2308_12787.example2OptVec`.
* `Papers.arxiv_2308_12787.example2GreedySeq_isGreedy`,
  `Papers.arxiv_2308_12787.example2GreedySeq_isShortestPath`,
  `Papers.arxiv_2308_12787.example2OptVec_target`,
  `Papers.arxiv_2308_12787.example2Target₁_isStable`,
  `Papers.arxiv_2308_12787.example2Target₁_ne_target₀`,
  `Papers.arxiv_2308_12787.example2_isClosestStableDivisor`,
  `Papers.arxiv_2308_12787.example2_minStableDist`,
  `Papers.arxiv_2308_12787.example2_factor_rat`,
  `Papers.arxiv_2308_12787.example2_factor_real`.
* `Papers.arxiv_2308_12787.example2DollarDivisor`,
  `Papers.arxiv_2308_12787.example2Dollar_isBorrowingBinge`,
  `Papers.arxiv_2308_12787.example2Dollar_minEffectiveDist`.

## Source correspondence

Corresponds to `Main.tex`, Example 2 (lines 413--641).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_12787

open Finset SimpleGraph

section Example2Graph

/-- Adjacency predicate for the clique-star graph on `Option (Fin m ⊕ Fin m)`: `none` is joined
to every `some _`, and `some (Sum.inr j)` forms a clique `K_m`. -/
def cliqueStarAdj (m : ℕ) (u v : Option (Fin m ⊕ Fin m)) : Bool :=
  match u, v with
  | none, some _ => true
  | some _, none => true
  | some (Sum.inr j₁), some (Sum.inr j₂) => decide (j₁ ≠ j₂)
  | _, _ => false

/-- The connected clique-star graph on `2 * m + 1` vertices (`Option (Fin m ⊕ Fin m)`). -/
def cliqueStarGraph (m : ℕ) : SimpleGraph (Option (Fin m ⊕ Fin m)) where
  Adj u v := cliqueStarAdj m u v = true
  symm := ⟨fun u v h ↦ by
    cases u with
    | none => cases v with
      | none => simp [cliqueStarAdj] at h
      | some _ => simp [cliqueStarAdj]
    | some a => cases v with
      | none => simp [cliqueStarAdj]
      | some b => cases a <;> cases b <;> simp_all [cliqueStarAdj, ne_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => simp [cliqueStarAdj] at h
    | some a => cases a <;> simp [cliqueStarAdj] at h⟩

instance (m : ℕ) : DecidableRel (cliqueStarGraph m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cliqueStarAdj m u v = true))

/-- Characterization of adjacency in `cliqueStarGraph m`. -/
@[simp]
theorem cliqueStarGraph_adj (m : ℕ) (u v : Option (Fin m ⊕ Fin m)) :
    (cliqueStarGraph m).Adj u v ↔ cliqueStarAdj m u v = true := Iff.rfl

/-- `none` is adjacent to every other vertex in `cliqueStarGraph m`. -/
@[simp]
theorem isUniversal_cliqueStarGraph_none (m : ℕ) : (cliqueStarGraph m).IsUniversal none := by
  intro v hv
  cases v with
  | none => exact False.elim (hv rfl)
  | some _ => simp [cliqueStarAdj]

/-- `cliqueStarGraph m` is connected for all `m`. -/
theorem cliqueStarGraph_connected (m : ℕ) : (cliqueStarGraph m).Connected :=
  Connected.of_isUniversal (isUniversal_cliqueStarGraph_none m)

/-- The central vertex `none` of `cliqueStarGraph m` has degree `2 * m`. -/
@[simp]
theorem cliqueStarGraph_degree_none (m : ℕ) : (cliqueStarGraph m).degree none = 2 * m := by
  let emb : (Fin m ⊕ Fin m) ↪ Option (Fin m ⊕ Fin m) :=
    ⟨some, Option.some_injective _⟩
  have hnb : (cliqueStarGraph m).neighborFinset none = Finset.univ.map emb := by
    ext u
    cases u <;> simp [emb, cliqueStarAdj]
  rw [SimpleGraph.degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin]
  ring

/-- Every blue leaf `some (Sum.inl i)` of `cliqueStarGraph m` has degree `1`. -/
@[simp]
theorem cliqueStarGraph_degree_inl (m : ℕ) (i : Fin m) :
    (cliqueStarGraph m).degree (some (Sum.inl i)) = 1 := by
  have hnb : (cliqueStarGraph m).neighborFinset (some (Sum.inl i)) = {none} := by
    ext u
    cases u with
    | none => simp [cliqueStarAdj]
    | some a => cases a <;> simp [cliqueStarAdj]
  rw [SimpleGraph.degree, hnb, Finset.card_singleton]

/-- Every clique vertex `some (Sum.inr j)` of `cliqueStarGraph m` has degree `m`. -/
@[simp]
theorem cliqueStarGraph_degree_inr (m : ℕ) (j : Fin m) :
    (cliqueStarGraph m).degree (some (Sum.inr j)) = m := by
  let emb : Fin m ↪ Option (Fin m ⊕ Fin m) :=
    ⟨fun x ↦ some (Sum.inr x), fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)⟩
  have hemb : ∀ x, emb x = some (Sum.inr x) := fun _ ↦ rfl
  have hnb : (cliqueStarGraph m).neighborFinset (some (Sum.inr j)) =
      insert none ((Finset.univ.erase j).map emb) := by
    ext u
    cases u with
    | none => simp [cliqueStarAdj]
    | some a => cases a with
      | inl x =>
        simp [hemb, cliqueStarAdj]
      | inr x =>
        simp only [mem_neighborFinset, cliqueStarGraph_adj, cliqueStarAdj, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          reduceCtorEq, false_or, hemb]
        constructor
        · intro hne
          exact ⟨x, fun h ↦ hne h.symm, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          have hxy : y = x := Sum.inr.inj (Option.some.inj hyx)
          subst hxy
          exact fun h ↦ hy h.symm
  rw [SimpleGraph.degree, hnb, Finset.card_insert_of_notMem (by simp [hemb]), Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hj := j.isLt
  omega

end Example2Graph

section Example2Defs

/-- Initial divisor on `cliqueStarGraph m` (`n = 2 * m`): `-2m * k` at `none`, `k` at blue leaves,
and `0` on the clique `K_m`. -/
def example2Divisor (m k : ℕ) (u : Option (Fin m ⊕ Fin m)) : ℤ :=
  match u with
  | none => -((2 * m : ℤ) * (k : ℤ))
  | some (Sum.inl _) => (k : ℤ)
  | some (Sum.inr _) => 0

/-- Definitional equation for `Papers.arxiv_2308_12787.example2Divisor`. -/
theorem example2Divisor_def (m k : ℕ) :
    example2Divisor m k = fun u ↦ match u with
      | none => -((2 * m : ℤ) * (k : ℤ))
      | some (Sum.inl _) => (k : ℤ)
      | some (Sum.inr _) => 0 := rfl

/-- Greedy terminal stable divisor `X₀` on `cliqueStarGraph m`: `-m * k` at `none` and `0`
elsewhere. -/
def example2Target₀ (m k : ℕ) (u : Option (Fin m ⊕ Fin m)) : ℤ :=
  match u with
  | none => -((m : ℤ) * (k : ℤ))
  | some _ => 0

/-- Definitional equation for `Papers.arxiv_2308_12787.example2Target₀`. -/
theorem example2Target₀_def (m k : ℕ) :
    example2Target₀ m k = fun u ↦ match u with
      | none => -((m : ℤ) * (k : ℤ))
      | some _ => 0 := rfl

/-- Optimal alternative stable divisor `X₁` on `cliqueStarGraph m`: `0` at `none` and blue
leaves, `-k` on `K_m`. -/
def example2Target₁ (m k : ℕ) (u : Option (Fin m ⊕ Fin m)) : ℤ :=
  match u with
  | none => 0
  | some (Sum.inl _) => 0
  | some (Sum.inr _) => -(k : ℤ)

/-- Definitional equation for `Papers.arxiv_2308_12787.example2Target₁`. -/
theorem example2Target₁_def (m k : ℕ) :
    example2Target₁ m k = fun u ↦ match u with
      | none => 0
      | some (Sum.inl _) => 0
      | some (Sum.inr _) => -(k : ℤ) := rfl

/-- Explicit greedy lending sequence on `cliqueStarGraph m`, firing each blue leaf `k` times. -/
noncomputable def example2GreedySeq (m k : ℕ) : List (Option (Fin m ⊕ Fin m)) :=
  (List.replicate k
    ((Finset.univ : Finset (Fin m)).toList.map fun i ↦ some (Sum.inl i))).flatten

/-- Definitional equation for `Papers.arxiv_2308_12787.example2GreedySeq`. -/
theorem example2GreedySeq_def (m k : ℕ) :
    example2GreedySeq m k =
      (List.replicate k
        ((Finset.univ : Finset (Fin m)).toList.map fun i ↦ some (Sum.inl i))).flatten := rfl

/-- Optimal firing vector `v_min = -k • e_none` (borrowing `k` times at the pink vertex). -/
def example2OptVec (m k : ℕ) : Option (Fin m ⊕ Fin m) → ℤ :=
  -(k : ℤ) • Pi.single none 1

/-- Definitional equation for `Papers.arxiv_2308_12787.example2OptVec`. -/
theorem example2OptVec_def (m k : ℕ) :
    example2OptVec m k = -(k : ℤ) • Pi.single none 1 := rfl

end Example2Defs

section Example2Proofs

private def csStepDivisor (m : ℕ) (c : ℤ) (s : Finset (Fin m)) (k : ℕ)
    (u : Option (Fin m ⊕ Fin m)) : ℤ :=
  match u with
  | none => c
  | some (Sum.inl i) => if i ∈ s then (k : ℤ) + 1 else (k : ℤ)
  | some (Sum.inr _) => 0

private lemma chipFire_csStepDivisor_single (m : ℕ) (c : ℤ) (s : Finset (Fin m)) {i : Fin m}
    (his : i ∈ s) (k : ℕ) :
    (cliqueStarGraph m).chipFire (csStepDivisor m c s k) (Pi.single (some (Sum.inl i)) 1) =
      csStepDivisor m (c + 1) (s.erase i) k := by
  ext u
  rw [(cliqueStarGraph m).chipFire_single_apply, cliqueStarGraph_degree_inl]
  cases u with
  | none =>
    simp [csStepDivisor, cliqueStarAdj]
  | some a => cases a with
    | inl x =>
      by_cases hxi : x = i
      · rw [hxi]; simp [csStepDivisor, his]
      · simp [csStepDivisor, cliqueStarAdj, hxi]
    | inr y =>
      simp [csStepDivisor, cliqueStarAdj]

private lemma isLegalLendingSeq_csStep_list (m : ℕ) (c : ℤ) (k : ℕ) :
    ∀ (l : List (Fin m)), l.Nodup →
      (cliqueStarGraph m).IsLegalLendingSeq (csStepDivisor m c l.toFinset k)
          (l.map fun i ↦ some (Sum.inl i)) ∧
        (cliqueStarGraph m).chipFire (csStepDivisor m c l.toFinset k)
            (firingVector (l.map fun i ↦ some (Sum.inl i))) =
          fun u ↦ match u with
            | none => c + (l.length : ℤ)
            | some (Sum.inl _) => (k : ℤ)
            | some (Sum.inr _) => 0
  | [], _ => by
    refine ⟨(cliqueStarGraph m).isLegalLendingSeq_nil _, ?_⟩
    ext u
    cases u with
    | none => simp [csStepDivisor]
    | some a => cases a <;> simp [csStepDivisor]
  | i :: l, hnd => by
    have hnd_tail : l.Nodup := (List.nodup_cons.mp hnd).2
    have ih := isLegalLendingSeq_csStep_list m (c + 1) k l hnd_tail
    have hfin : (i :: l).toFinset.erase i = l.toFinset := by
      have hi_not_mem : i ∉ l := (List.nodup_cons.mp hnd).1
      ext x
      simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1,
        fun hx ↦ ⟨fun heq ↦ hi_not_mem (heq ▸ hx), Or.inr hx⟩⟩
    have hstep :
        (cliqueStarGraph m).chipFire (csStepDivisor m c (i :: l).toFinset k)
            (Pi.single (some (Sum.inl i)) 1) =
          csStepDivisor m (c + 1) l.toFinset k := by
      rw [chipFire_csStepDivisor_single m c (i :: l).toFinset
        (List.mem_toFinset.mpr List.mem_cons_self) k, hfin]
    have hdeg : ((cliqueStarGraph m).degree (some (Sum.inl i)) : ℤ) ≤
        csStepDivisor m c (i :: l).toFinset k (some (Sum.inl i)) := by
      rw [cliqueStarGraph_degree_inl]
      simp [csStepDivisor]
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, (cliqueStarGraph m).isLegalLendingSeq_cons, hstep]
      exact ⟨hdeg, ih.1⟩
    · rw [List.map_cons, firingVector_cons, ← (cliqueStarGraph m).chipFire_chipFire, hstep, ih.2]
      ext u
      cases u with
      | none => simp [List.length_cons]; ring
      | some a => cases a <;> simp

private lemma isLegalLendingSeq_cs_rounds (m k : ℕ) :
    ∀ c : ℤ,
      (cliqueStarGraph m).IsLegalLendingSeq
          (fun u ↦ match u with
            | none => c
            | some (Sum.inl _) => (k : ℤ)
            | some (Sum.inr _) => 0)
          (example2GreedySeq m k) ∧
        (cliqueStarGraph m).chipFire
            (fun u ↦ match u with
              | none => c
              | some (Sum.inl _) => (k : ℤ)
              | some (Sum.inr _) => 0)
            (firingVector (example2GreedySeq m k)) =
          fun u ↦ match u with
            | none => c + (k : ℤ) * (m : ℤ)
            | some _ => 0 := by
  induction k with
  | zero =>
    intro c
    refine ⟨by simp [example2GreedySeq_def], ?_⟩
    ext u
    cases u with
    | none => simp [example2GreedySeq_def]
    | some a => cases a <;> simp [example2GreedySeq_def]
  | succ k ih =>
    intro c
    let rawLeaves := (Finset.univ : Finset (Fin m)).toList
    have hnd : rawLeaves.Nodup := Finset.nodup_toList _
    have hround := isLegalLendingSeq_csStep_list m c k rawLeaves hnd
    have hstart : csStepDivisor m c rawLeaves.toFinset k =
        fun u ↦ match u with
          | none => c
          | some (Sum.inl _) => ((k + 1 : ℕ) : ℤ)
          | some (Sum.inr _) => 0 := by
      ext u
      cases u with
      | none => simp [csStepDivisor]
      | some a => cases a with
        | inl i =>
          have hi : i ∈ rawLeaves.toFinset := by
            rw [List.mem_toFinset, Finset.mem_toList]
            exact Finset.mem_univ i
          simp [csStepDivisor, hi]
        | inr _ => simp [csStepDivisor]
    have hlen : (rawLeaves.length : ℤ) = (m : ℤ) := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    have hround_cf :
        (cliqueStarGraph m).chipFire
            (fun u ↦ match u with
              | none => c
              | some (Sum.inl _) => ((k + 1 : ℕ) : ℤ)
              | some (Sum.inr _) => 0)
            (firingVector (rawLeaves.map fun i ↦ some (Sum.inl i))) =
          fun u ↦ match u with
            | none => c + (m : ℤ)
            | some (Sum.inl _) => (k : ℤ)
            | some (Sum.inr _) => 0 := by
      rw [← hstart, hround.2, hlen]
    have hseq : example2GreedySeq m (k + 1) =
        (rawLeaves.map fun i ↦ some (Sum.inl i)) ++ example2GreedySeq m k := by
      rw [example2GreedySeq_def, List.replicate_succ, List.flatten_cons, example2GreedySeq_def]
    have hih := ih (c + (m : ℤ))
    rw [hseq, (cliqueStarGraph m).isLegalLendingSeq_append, firingVector_append,
      ← (cliqueStarGraph m).chipFire_chipFire, hround_cf]
    refine ⟨⟨?_, hih.1⟩, ?_⟩
    · rw [← hstart]
      exact hround.1
    · rw [hih.2]
      ext u
      cases u with
      | none => simp; ring
      | some a => cases a <;> simp

/-- Length of `example2GreedySeq m k` equals `M₀ = m * k` (i.e. `(n / 2) * k`). -/
theorem example2GreedySeq_length (m k : ℕ) :
    (example2GreedySeq m k).length = m * k := by
  rw [example2GreedySeq_def, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fin,
    mul_comm]

/-- Executing `example2GreedySeq m k` on `example2Divisor m k` yields `example2Target₀ m k`. -/
theorem example2GreedySeq_target (m k : ℕ) :
    (cliqueStarGraph m).chipFire (example2Divisor m k) (firingVector (example2GreedySeq m k)) =
      example2Target₀ m k := by
  have h := (isLegalLendingSeq_cs_rounds m k (-((2 * m : ℤ) * (k : ℤ)))).2
  have hdiv : (fun u : Option (Fin m ⊕ Fin m) ↦ match u with
      | none => -((2 * m : ℤ) * (k : ℤ))
      | some (Sum.inl _) => (k : ℤ)
      | some (Sum.inr _) => 0) = example2Divisor m k := by
    ext u
    cases u with
    | none => rfl
    | some a => cases a <;> rfl
  rw [hdiv] at h
  rw [h]
  ext u
  cases u with
  | none => simp [example2Target₀_def]; ring
  | some _ => simp [example2Target₀_def]

/-- `example2Target₀ m k` is stable on `cliqueStarGraph m` whenever `1 ≤ m`. -/
theorem example2Target₀_isStable {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).IsStableDivisor (example2Target₀ m k) := by
  rw [(cliqueStarGraph m).isStableDivisor_iff]
  intro u
  rw [example2Target₀_def]
  cases u with
  | none =>
    rw [cliqueStarGraph_degree_none]
    dsimp only
    have hpos : (0 : ℤ) ≤ (m : ℤ) * (k : ℤ) := by positivity
    omega
  | some a => cases a with
    | inl i =>
      rw [cliqueStarGraph_degree_inl]
      dsimp only
      omega
    | inr j =>
      rw [cliqueStarGraph_degree_inr]
      dsimp only
      omega

/-- Whenever `1 ≤ m`, `example2GreedySeq m k` is a greedy lending sequence from
`example2Divisor m k` on `cliqueStarGraph m`. -/
theorem example2GreedySeq_isGreedy {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).IsGreedyLendingSeq (example2Divisor m k) (example2GreedySeq m k) := by
  rw [(cliqueStarGraph m).isGreedyLendingSeq_iff, example2GreedySeq_target]
  have h := (isLegalLendingSeq_cs_rounds m k (-((2 * m : ℤ) * (k : ℤ)))).1
  have hdiv : (fun u : Option (Fin m ⊕ Fin m) ↦ match u with
      | none => -((2 * m : ℤ) * (k : ℤ))
      | some (Sum.inl _) => (k : ℤ)
      | some (Sum.inr _) => 0) = example2Divisor m k := by
    ext u
    cases u with
    | none => rfl
    | some a => cases a <;> rfl
  rw [hdiv] at h
  exact ⟨h, example2Target₀_isStable hm k⟩

private lemma count_replicate_flatten {V : Type*} [DecidableEq V] (u : V) (r : ℕ) (l : List V) :
    (List.replicate r l).flatten.count u = r * l.count u := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, List.count_append, ih]; ring

private lemma count_eq_ite_of_nodup {V : Type*} [DecidableEq V] (u : V) {l : List V}
    (hnd : l.Nodup) : l.count u = if u ∈ l then 1 else 0 :=
  hnd.count

/-- Coordinatewise values of `firingVector (example2GreedySeq m k)`: `k` on blue leaves and `0`
at `none` and on `K_m`. -/
theorem example2GreedySeq_firingVector (m k : ℕ) (u : Option (Fin m ⊕ Fin m)) :
    firingVector (example2GreedySeq m k) u =
      match u with
      | none => 0
      | some (Sum.inl _) => (k : ℤ)
      | some (Sum.inr _) => 0 := by
  rw [firingVector_apply, example2GreedySeq_def]
  have hnd : ((Finset.univ : Finset (Fin m)).toList.map fun i ↦
      (some (Sum.inl i) : Option (Fin m ⊕ Fin m))).Nodup :=
    (Finset.nodup_toList _).map fun a b h ↦ Sum.inl.inj (Option.some.inj h)
  rw [count_replicate_flatten, count_eq_ite_of_nodup u hnd]
  cases u with
  | none => simp
  | some a => cases a with
    | inl i => simp
    | inr j => simp

private lemma firingNorm_example2Shift (m k : ℕ) (c : ℤ) :
    firingNorm (firingVector (example2GreedySeq m k) + fun _ ↦ c) =
      m * ((k : ℤ) + c).natAbs + (m + 1) * c.natAbs := by
  rw [firingNorm_def, Fintype.sum_option, Fintype.sum_sum_type]
  have h0 : (firingVector (example2GreedySeq m k) none + c).natAbs = c.natAbs := by
    rw [example2GreedySeq_firingVector]; simp
  have h1 : ∑ i : Fin m,
      (firingVector (example2GreedySeq m k) (some (Sum.inl i)) + c).natAbs =
      m * ((k : ℤ) + c).natAbs := by
    have hterm : ∀ i : Fin m,
        (firingVector (example2GreedySeq m k) (some (Sum.inl i)) + c).natAbs =
          ((k : ℤ) + c).natAbs := fun i ↦ by
      rw [example2GreedySeq_firingVector]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : ∑ j : Fin m,
      (firingVector (example2GreedySeq m k) (some (Sum.inr j)) + c).natAbs =
      m * c.natAbs := by
    have hterm : ∀ j : Fin m,
        (firingVector (example2GreedySeq m k) (some (Sum.inr j)) + c).natAbs = c.natAbs :=
      fun j ↦ by rw [example2GreedySeq_firingVector]; simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [Pi.add_apply]
  rw [h0, h1, h2]
  ring

/-- `firingVector (example2GreedySeq m k)` is already a shortest path from `example2Divisor m k`
to `example2Target₀ m k`: shifting by `ker Δ` yields no improvement. -/
theorem example2GreedySeq_isShortestPath (m k : ℕ) :
    (cliqueStarGraph m).IsShortestPath (example2Divisor m k) (example2Target₀ m k)
      (firingVector (example2GreedySeq m k)) := by
  rw [(cliqueStarGraph m).isShortestPath_iff]
  refine ⟨example2GreedySeq_target m k, fun w hw ↦ ?_⟩
  have heq : (cliqueStarGraph m).chipFire (example2Divisor m k) w =
      (cliqueStarGraph m).chipFire (example2Divisor m k)
        (firingVector (example2GreedySeq m k)) :=
    hw.trans (example2GreedySeq_target m k).symm
  obtain ⟨c, hc⟩ := (cliqueStarGraph_connected m).chipFire_eq_iff.mp heq
  rw [hc, firingNorm_example2Shift, firingNorm_firingVector, example2GreedySeq_length]
  zify
  by_cases hc0 : 0 ≤ c
  · have h1 : (k : ℤ) ≤ |(k : ℤ) + c| := by
      rw [abs_of_nonneg (by omega)]; omega
    have h2 : (0 : ℤ) ≤ |c| := abs_nonneg c
    nlinarith
  · by_cases hck : -(k : ℤ) ≤ c
    · have h1 : |(k : ℤ) + c| = (k : ℤ) + c := abs_of_nonneg (by omega)
      have h2 : |c| = -c := abs_of_neg (lt_of_not_ge hc0)
      rw [h1, h2]
      nlinarith
    · have h1 : (0 : ℤ) ≤ |(k : ℤ) + c| := abs_nonneg _
      have h2 : (k : ℤ) ≤ |c| := by
        rw [abs_of_neg (lt_of_not_ge hc0)]; omega
      nlinarith

/-- `example2OptVec m k` has norm `k`. -/
@[simp]
theorem firingNorm_example2OptVec (m k : ℕ) :
    firingNorm (example2OptVec m k) = k := by
  rw [example2OptVec_def]
  zify
  rw [firingNorm_coe_int]
  have hsum : ∑ u : Option (Fin m ⊕ Fin m), |(-(k : ℤ) • Pi.single none (1 : ℤ)) u| =
      |-(k : ℤ)| := by
    rw [Finset.sum_eq_single none (fun v _ hvn ↦ by simp [Pi.single_eq_of_ne hvn])
      (fun hn ↦ False.elim (hn (Finset.mem_univ none)))]
    simp
  rw [hsum, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

/-- Firing `example2OptVec m k` (`-k • e_none`) on `example2Divisor m k` reaches
`example2Target₁ m k`. -/
theorem example2OptVec_target (m k : ℕ) :
    (cliqueStarGraph m).chipFire (example2Divisor m k) (example2OptVec m k) =
      example2Target₁ m k := by
  ext u
  rw [(cliqueStarGraph m).chipFire_apply, example2OptVec_def]
  cases u with
  | none =>
    have hsum : ∑ v ∈ (cliqueStarGraph m).neighborFinset none,
        (-(k : ℤ) • Pi.single none (1 : ℤ)) v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvn : v ≠ none := ((cliqueStarGraph m).mem_neighborFinset none v).mp hv |>.ne.symm
      simp [Pi.single_eq_of_ne hvn]
    rw [hsum]
    simp [example2Divisor_def, example2Target₁_def]
  | some a => cases a with
    | inl i =>
      have hnb : (cliqueStarGraph m).neighborFinset (some (Sum.inl i)) = {none} := by
        ext v
        cases v with
        | none => simp [cliqueStarAdj]
        | some b => cases b <;> simp [cliqueStarAdj]
      rw [hnb, Finset.sum_singleton]
      simp [example2Divisor_def, example2Target₁_def]
    | inr j =>
      have hmem : none ∈ (cliqueStarGraph m).neighborFinset (some (Sum.inr j)) := by
        simp [cliqueStarAdj]
      have hsum : ∑ v ∈ (cliqueStarGraph m).neighborFinset (some (Sum.inr j)),
          (-(k : ℤ) • Pi.single none (1 : ℤ)) v = -(k : ℤ) := by
        rw [Finset.sum_eq_single none (fun v _ hvn ↦ by simp [Pi.single_eq_of_ne hvn])
          (fun h ↦ False.elim (h hmem))]
        simp
      rw [hsum]
      simp [example2Divisor_def, example2Target₁_def]

/-- `example2Target₁ m k` is stable on `cliqueStarGraph m` whenever `1 ≤ m`. -/
theorem example2Target₁_isStable {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).IsStableDivisor (example2Target₁ m k) := by
  rw [(cliqueStarGraph m).isStableDivisor_iff]
  intro u
  rw [example2Target₁_def]
  cases u with
  | none =>
    rw [cliqueStarGraph_degree_none]
    dsimp only
    omega
  | some a => cases a with
    | inl i =>
      rw [cliqueStarGraph_degree_inl]
      dsimp only
      omega
    | inr j =>
      rw [cliqueStarGraph_degree_inr]
      dsimp only
      omega

/-- When `1 ≤ m` and `1 ≤ k`, the optimal stable divisor `example2Target₁ m k` is distinct from
the greedy stable divisor `example2Target₀ m k`. -/
theorem example2Target₁_ne_target₀ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    example2Target₁ m k ≠ example2Target₀ m k := by
  intro h
  have := congrFun h none
  simp only [example2Target₁_def, example2Target₀_def] at this
  have hmk : (m : ℤ) * (k : ℤ) = 0 := by omega
  have hpos : (0 : ℤ) < (m : ℤ) * (k : ℤ) := by
    have : (0 : ℤ) < m := by exact_mod_cast hm
    have : (0 : ℤ) < k := by exact_mod_cast hk
    positivity
  linarith

private lemma example2_leaf_lower_bound {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {w X : Option (Fin m ⊕ Fin m) → ℤ}
    (hw : (cliqueStarGraph m).chipFire (example2Divisor m k) w = X)
    (hX : (cliqueStarGraph m).IsStableDivisor X) :
    k ≤ firingNorm w := by
  let i₀ : Fin m := ⟨0, hm⟩
  let u₀ : Option (Fin m ⊕ Fin m) := some (Sum.inl i₀)
  have hst := ((cliqueStarGraph m).isStableDivisor_iff X).mp hX u₀
  rw [cliqueStarGraph_degree_inl] at hst
  have hval := congrFun hw u₀
  rw [(cliqueStarGraph m).chipFire_apply, cliqueStarGraph_degree_inl] at hval
  have hnb : (cliqueStarGraph m).neighborFinset u₀ = {none} := by
    ext v
    cases v with
    | none => simp [u₀, cliqueStarAdj]
    | some b => cases b <;> simp [u₀, cliqueStarAdj]
  rw [hnb, Finset.sum_singleton] at hval
  have hdiv : example2Divisor m k u₀ = (k : ℤ) := rfl
  rw [hdiv] at hval
  have hdiff : (k : ℤ) ≤ w u₀ - w none := by omega
  have hnorm_ge : (w u₀).natAbs + (w none).natAbs ≤ firingNorm w := by
    rw [firingNorm_def]
    have hne : u₀ ≠ none := by simp [u₀]
    exact Finset.add_le_sum (f := fun v ↦ (w v).natAbs) (s := Finset.univ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₀) (Finset.mem_univ none) hne
  zify at hnorm_ge
  have hle_abs : w u₀ - w none ≤ |w u₀| + |w none| := by
    linarith [le_abs_self (w u₀), neg_le_abs (w none)]
  zify
  linarith

/-- Whenever `1 ≤ m`, `example2Target₁ m k` is a closest stable divisor to `example2Divisor m k`
on `cliqueStarGraph m`. -/
theorem example2_isClosestStableDivisor {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).IsClosestStableDivisor (example2Divisor m k) (example2Target₁ m k) := by
  refine ⟨⟨example2OptVec m k, example2OptVec_target m k⟩, example2Target₁_isStable hm k,
    fun X ⟨w, hw⟩ hX ↦ ?_⟩
  refine ((cliqueStarGraph m).divisorDist_le_firingNorm (example2OptVec_target m k)).trans ?_
  rw [firingNorm_example2OptVec]
  exact ((cliqueStarGraph m).divisorEquiv_iff _ _).mpr ⟨w, hw⟩ |>.le_divisorDist_iff.mpr
    fun v hv ↦ example2_leaf_lower_bound hm k hv hX

/-- On `cliqueStarGraph m` with `1 ≤ m`, the minimum stable distance from `example2Divisor m k`
is `k`. -/
theorem example2_minStableDist {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).minStableDist (example2Divisor m k) = k := by
  rw [← (example2_isClosestStableDivisor hm k).divisorDist_eq_minStableDist]
  apply le_antisymm
  · exact ((cliqueStarGraph m).divisorDist_le_firingNorm (example2OptVec_target m k)).trans
      (by simp)
  · exact ((cliqueStarGraph m).divisorEquiv_iff _ _).mpr
        ⟨example2OptVec m k, example2OptVec_target m k⟩ |>.le_divisorDist_iff.mpr
      fun v hv ↦ example2_leaf_lower_bound hm k hv (example2Target₁_isStable hm k)

/-- Linear improvement factor in `ℚ` on `cliqueStarGraph m` (`1 ≤ m`, `n = 2 * m`):
`minStableDist` equals `firingNorm (firingVector (example2GreedySeq m k)) / (n / 2)`. -/
theorem example2_factor_rat {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((cliqueStarGraph m).minStableDist (example2Divisor m k) : ℚ) =
      (firingNorm (firingVector (example2GreedySeq m k)) : ℚ) / (((2 * m : ℕ) : ℚ) / 2) := by
  rw [example2_minStableDist hm k, firingNorm_firingVector, example2GreedySeq_length]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hhalf : (((2 * m : ℕ) : ℚ) / 2) = (m : ℚ) := by
    push_cast
    ring
  rw [hhalf, Nat.cast_mul, mul_div_cancel_left₀ _ hm0]

/-- Linear improvement factor in `ℝ` on `cliqueStarGraph m` (`1 ≤ m`, `n = 2 * m`):
`minStableDist` equals `firingNorm (firingVector (example2GreedySeq m k)) / (n / 2)`. -/
theorem example2_factor_real {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((cliqueStarGraph m).minStableDist (example2Divisor m k) : ℝ) =
      (firingNorm (firingVector (example2GreedySeq m k)) : ℝ) / (((2 * m : ℕ) : ℝ) / 2) := by
  have hr := congrArg (Rat.cast (K := ℝ)) (example2_factor_rat hm k)
  simpa using hr

/-- Dollar-game dual divisor `K_G - C` for `example2Divisor m k` on `cliqueStarGraph m`. -/
noncomputable def example2DollarDivisor (m k : ℕ) : Option (Fin m ⊕ Fin m) → ℤ :=
  (cliqueStarGraph m).canonicalStableDivisor - example2Divisor m k

/-- Definitional equation for `Papers.arxiv_2308_12787.example2DollarDivisor`. -/
theorem example2DollarDivisor_def (m k : ℕ) :
    example2DollarDivisor m k =
      (cliqueStarGraph m).canonicalStableDivisor - example2Divisor m k := rfl

/-- Whenever `1 ≤ m`, `example2GreedySeq m k` is a borrowing binge sequence of length `m * k`
for `example2DollarDivisor m k` on `cliqueStarGraph m`. -/
theorem example2Dollar_isBorrowingBinge {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).IsBorrowingBingeSeq
      (example2DollarDivisor m k) (example2GreedySeq m k) := by
  rw [(cliqueStarGraph m).isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub,
    example2DollarDivisor_def, sub_sub_cancel]
  exact example2GreedySeq_isGreedy hm k

/-- On `cliqueStarGraph m` with `1 ≤ m`, the minimum effective distance from
`example2DollarDivisor m k` is `k`. -/
theorem example2Dollar_minEffectiveDist {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (cliqueStarGraph m).minEffectiveDist (example2DollarDivisor m k) = k := by
  rw [← (cliqueStarGraph m).minStableDist_canonicalStableDivisor_sub, example2DollarDivisor_def,
    sub_sub_cancel]
  exact example2_minStableDist hm k

end Example2Proofs

end Papers.arxiv_2308_12787
